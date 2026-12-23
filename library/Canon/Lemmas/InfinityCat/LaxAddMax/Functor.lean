import Canon.Lemmas.InfinityCat.OrderedActionFunctor

/-!
# A lax monoidal functor that is the identity on objects

The identity of the natural numbers is a lax monoidal functor from addition to maximum:
`max a b ≤ a + b`.  It gives a map of monoidal categories that does not preserve coCartesian edges.

## Main results

* `InfinityCat.LaxAddMax.proj`: the map of monoidal categories.
* `InfinityCat.LaxAddMax.not_isCoCartesianEdge_map`: it moves a coCartesian edge.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace LaxAddMax

open MonoidBar OrderedAction

/-- The natural numbers with the maximum as product. -/
@[ext]
structure MaxNat where
  /-- The number. -/
  val : ℕ

instance : PartialOrder MaxNat := PartialOrder.lift MaxNat.val fun _ _ => MaxNat.ext

instance : Monoid MaxNat where
  mul a b := ⟨max a.val b.val⟩
  one := ⟨0⟩
  mul_assoc a b c := MaxNat.ext (max_assoc a.val b.val c.val)
  one_mul a := MaxNat.ext (Nat.zero_max a.val)
  mul_one a := MaxNat.ext (Nat.max_zero a.val)

instance : MulLeftMono MaxNat :=
  ⟨fun a b c (h : b.val ≤ c.val) => show max a.val b.val ≤ max a.val c.val from
    max_le_max le_rfl h⟩

instance : MulRightMono MaxNat :=
  ⟨fun a b c (h : b.val ≤ c.val) => show max b.val a.val ≤ max c.val a.val from
    max_le_max h le_rfl⟩

/-- A number as one for the maximum. -/
def toMax (a : Multiplicative ℕ) : MaxNat := ⟨a.toAdd⟩

theorem monotone_toMax : Monotone toMax := fun _ _ h => h

theorem toMax_mul_le (a b : Multiplicative ℕ) : toMax a * toMax b ≤ toMax (a * b) :=
  show max a.toAdd b.toAdd ≤ a.toAdd + b.toAdd from
    max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)

theorem segProd_toMax_le {k : ℕ} (x : Fin k → Multiplicative ℕ) (i j : ℕ) (hij : i ≤ j)
    (hj : j ≤ k) : segProd (toMax ∘ x) i j ≤ toMax (segProd x i j) := by
  induction j, hij using Nat.le_induction with
  | base => rw [segProd_self, segProd_self]; exact le_rfl
  | succ j hij ih =>
    rw [← segProd_mul _ hij (Nat.le_succ j), ← segProd_mul x hij (Nat.le_succ j),
      segProd_succ _ j (by omega), segProd_succ _ j (by omega)]
    exact le_trans (mul_le_mul_left (ih (by omega)) _) (toMax_mul_le _ _)

/-- The functor of ordered elements. -/
def laxFunctor : OrderedElements (orderedBarFunctor.{0} (Multiplicative ℕ)) ⥤
    OrderedElements (orderedBarFunctor MaxNat) where
  obj x := ⟨x.base, toMax ∘ x.val⟩
  map {x _} f := ⟨f.1, fun i => (segProd_toMax_le x.val _ _
    (Fin.le_def.1 ((f.1.unop 0).toOrderHom.monotone (Fin.castSucc_lt_succ).le))
    (Fin.is_le _)).trans (monotone_toMax (f.2 i))⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The map of monoidal categories. -/
abbrev proj : nerve (OrderedElements (orderedBarFunctor.{0} (Multiplicative ℕ))) ⟶
    nerve (OrderedElements (orderedBarFunctor MaxNat)) :=
  nerveMap laxFunctor

/-- An isomorphism of the opposite of the simplex category carries families to families with
the same entries. -/
theorem map_isIso {b b' : (DeltaN.{0} 1)ᵒᵖ} (w : b ⟶ b') [IsIso w]
    (g : Fin (b.unop.shape 0).len → Multiplicative ℕ) :
    (orderedBarFunctor MaxNat).map w (toMax ∘ g) =
      toMax ∘ ((orderedBarFunctor (Multiplicative ℕ)).map w g : _) := by
  have h₁ : ∀ p, ((inv w).unop 0).toOrderHom ((w.unop 0).toOrderHom p) = p := fun p =>
    congrArg (fun f : b'.unop.shape 0 ⟶ b'.unop.shape 0 => f.toOrderHom p)
      (congrFun (congrArg Quiver.Hom.unop (IsIso.inv_hom_id w)) 0)
  have h₂ : ∀ p, (w.unop 0).toOrderHom (((inv w).unop 0).toOrderHom p) = p := fun p =>
    congrArg (fun f : b.unop.shape 0 ⟶ b.unop.shape 0 => f.toOrderHom p)
      (congrFun (congrArg Quiver.Hom.unop (IsIso.hom_inv_id w)) 0)
  let e : Fin ((b'.unop.shape 0).len + 1) ≃o Fin ((b.unop.shape 0).len + 1) :=
    Equiv.toOrderIso ⟨(w.unop 0).toOrderHom, ((inv w).unop 0).toOrderHom, h₁, h₂⟩
      (w.unop 0).toOrderHom.monotone ((inv w).unop 0).toOrderHom.monotone
  have hval : ∀ p, ((w.unop 0).toOrderHom p : ℕ) = p := fun p => Fin.coe_orderIso_apply e p
  funext i
  change segProd (toMax ∘ g) ((w.unop 0).toOrderHom i.castSucc) ((w.unop 0).toOrderHom i.succ) =
    toMax (segProd g ((w.unop 0).toOrderHom i.castSucc) ((w.unop 0).toOrderHom i.succ))
  have hlen : (i : ℕ) < (b.unop.shape 0).len := by
    have h := hval i.succ
    have hlt : ((w.unop 0).toOrderHom i.succ : ℕ) < (b.unop.shape 0).len + 1 :=
      ((w.unop 0).toOrderHom i.succ).isLt
    rw [Fin.val_succ] at h
    omega
  simp only [hval, Fin.val_castSucc, Fin.val_succ, segProd_succ _ _ hlen]
  rfl

/-- The map is an isofibration. -/
theorem isIsofibration_proj : IsIsofibration proj := by
  refine ⟨inferInstance, inferInstance, innerFibration_nerveMap _, fun x y f hf => ?_⟩
  obtain ⟨⟨b, g⟩, rfl⟩ := ComposableArrows.mk₀_surjective x
  obtain ⟨⟨b', g'⟩, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨w, hfw⟩ : ∃ w : (⟨b, toMax ∘ g⟩ : OrderedElements (orderedBarFunctor MaxNat)) ⟶
      ⟨b', g'⟩, f.edge = ComposableArrows.mk₁ w := by
    refine ⟨nerve.homEquiv (Edge.mk f.edge (f.src_eq.trans (ComposableArrows.ext₀ rfl))
      f.tgt_eq : (nerve _).Edge (nerveEquiv.symm _) (nerveEquiv.symm _)), ?_⟩
    exact (congrArg Edge.edge (nerve.homEquiv.symm_apply_apply _)).symm
  have hw : IsIso w := by
    have := (nerve.nonempty_invStruct_iff f).1 hf
    rwa [hfw] at this
  have hw' : IsIso w.1 := ⟨(inv w).1, congrArg Subtype.val (IsIso.hom_inv_id w),
    congrArg Subtype.val (IsIso.inv_hom_id w)⟩
  let z : OrderedElements (orderedBarFunctor.{0} (Multiplicative ℕ)) :=
    ⟨b', (orderedBarFunctor (Multiplicative ℕ)).map w.1 g⟩
  let e : (⟨b, g⟩ : OrderedElements (orderedBarFunctor.{0} (Multiplicative ℕ))) ⟶ z :=
    ⟨w.1, le_rfl⟩
  have he : IsIso e := by
    refine ⟨⟨inv w.1, ?_⟩, Subtype.ext (IsIso.hom_inv_id w.1),
      Subtype.ext (IsIso.inv_hom_id w.1)⟩
    refine le_of_eq ((OrderedElements.map_map_apply _ _ _ _).trans ?_)
    rw [IsIso.hom_inv_id, CategoryTheory.Functor.map_id]
    rfl
  refine ⟨nerveEquiv.symm z, nerve.edgeMk e, nerve.nonempty_invStruct_edgeMk e, ?_⟩
  rw [hfw]
  refine (nerveMap_app_mk₁ _ _).trans ?_
  have key : ∀ (c : (orderedBarFunctor MaxNat).obj b') (_ : c = g')
      (v : (⟨b, toMax ∘ g⟩ : OrderedElements (orderedBarFunctor MaxNat)) ⟶ ⟨b', c⟩),
      v.1 = w.1 → ComposableArrows.mk₁ v = ComposableArrows.mk₁ w := by
    rintro _ rfl v hv
    rw [Subtype.ext hv]
  exact key _ ((map_isIso w.1 g).symm.trans (OrderedAction.map_eq_of_isIso w)) _ rfl

/-- The composite to the base is a coCartesian fibration. -/
theorem isCoCartesianFibration_proj :
    IsCoCartesianFibration (proj ≫ orderedBarProj MaxNat) :=
  OrderedElements.isCoCartesianFibration_nerveMap_π (orderedBarFunctor.{0} (Multiplicative ℕ))

/-- The sum of two ones is coCartesian, and their maximum is not `2`. -/
theorem not_isCoCartesianEdge_map :
    ∃ e, IsCoCartesianEdge (proj ≫ orderedBarProj MaxNat) e ∧
      ¬ IsCoCartesianEdge (orderedBarProj MaxNat) (proj.app _ e) := by
  let g : level.{0} 2 ⟶ level 1 :=
    Quiver.Hom.op (X := DeltaN.of fun _ => ⦋1⦌) (Y := DeltaN.of fun _ => ⦋2⦌)
      fun _ => SimplexCategory.δ (1 : Fin 3)
  let a : (orderedBarFunctor.{0} (Multiplicative ℕ)).obj (level.{0} 2) :=
    fun _ => Multiplicative.ofAdd (1 : ℕ)
  let k : (⟨level 2, a⟩ : OrderedElements (orderedBarFunctor.{0} (Multiplicative ℕ))) ⟶
      ⟨level 1, (orderedBarFunctor (Multiplicative ℕ)).map g a⟩ := ⟨g, le_rfl⟩
  refine ⟨ComposableArrows.mk₁ k, (OrderedElements.isCoCartesianEdge_iff _ k).2 rfl, fun h => ?_⟩
  rw [nerveMap_app_mk₁] at h
  have h' := congrFun ((OrderedElements.isCoCartesianEdge_iff _ _).1 h) (0 : Fin 1)
  exact absurd (congrArg MaxNat.val h') (by decide)

end LaxAddMax

end InfinityCat
