/-
Edges of the monoidal infinity-category of a monoid, and its two actions on itself.
-/
import Canon.Lemmas.InfinityCat.MonoidNerveTensor
import Canon.Lemmas.InfinityCat.RightSelfTensored
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.NerveEquivalent
import Canon.Lemmas.InfinityCat.FreeLinear.FibrewiseBackwardLift

/-!
# Edges of the monoidal infinity-category of a monoid

An edge out of a family of elements of a monoid is determined by its image in the base: its
target is the family of ordered products.  So the marked edges of the actions of the monoid on
itself leave out the last or the first entry.  Naturally equivalent maps into this
infinity-category agree on objects, as its only isomorphisms are identities.

## Main results

* `InfinityCat.ihomEdge_curry_nerveHomotopy`: the edge of a natural transformation at an object.
* `InfinityCat.MonoidNerve.edge_target`: the target of an edge.
* `InfinityCat.MonoidNerve.unitMap`: the unit, as a section over the base.
* `InfinityCat.MonoidNerve.app_eq_of_areNaturallyEquivalent`: naturally equivalent maps agree
  on objects.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- The edge that the map into the edges given by a natural transformation sends an object to
is the component at that object. -/
theorem ihomEdge_curry_nerveHomotopy {J D : Type u} [Category.{0} J] [Category.{0} D]
    {F F' : J ⥤ D} (α : F ⟶ F') (j : J) :
    ihomEdge ((MonoidalClosed.curry
        (lift (snd _ _) (fst _ _) ≫ nerveHomotopy α) :
          nerve J ⟶ (ihom (Δ[1] : SSet.{u})).obj (nerve D)).app _ (nerveEquiv.symm j)) =
      ComposableArrows.mk₁ (α.app j) := by
  refine (ihomEdge_app _ _).trans ?_
  rw [MonoidalClosed.uncurry_curry]
  refine (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).symm.trans ?_)).trans
    (component_nerveHomotopy α j)
  rw [comp_lift, lift_snd, lift_fst]

/-- The edge classified by the image of an arrow is the image of its edge. -/
theorem ihomEdge_map_app {X Y : SSet.{u}} (g : X ⟶ Y)
    (v : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌) :
    ihomEdge (((ihom (Δ[1] : SSet.{u})).map g).app _ v) = g.app _ (ihomEdge v) := by
  rw [ihomEdge, ihomEdge, ← SSet.yonedaEquiv_comp, Category.assoc, ← ihom.ev_naturality,
    lift_whiskerLeft_assoc, const_comp]

namespace MonoidNerve

variable (M : Type u) [Monoid M]

/-- The vertex of a family of `n` elements, over `[n]`. -/
def vertex {n : ℕ} (z : Fin n → M) : (nerve (barFunctor.{u} M).Elements) _⦋0⦌ :=
  nerveEquiv.symm ((barFunctor.{u} M).elementsMk (op (DeltaN.of fun _ => ⦋n⦌)) z)

/-- The vertex of a family lies over its length. -/
theorem proj_vertex {n : ℕ} (z : Fin n → M) :
    (proj M).app _ (vertex M z) = NDelta.pt (fun _ => ⦋n⦌) :=
  nerveMap_app_mk₀ _ _

/-- The vertices over `[n]` are those of families of `n` elements. -/
theorem exists_eq_vertex {n : ℕ} {v : (nerve (barFunctor.{u} M).Elements) _⦋0⦌}
    (hv : (proj M).app _ v = NDelta.pt (fun _ => ⦋n⦌)) : ∃ z : Fin n → M, v = vertex M z := by
  obtain ⟨⟨X, a⟩, rfl⟩ := nerveEquiv.symm.surjective v
  obtain rfl : X = op (DeltaN.of fun _ => ⦋n⦌) :=
    nerveEquiv.symm.injective ((nerveMap_app_mk₀ _ _).symm.trans hv)
  exact ⟨a, rfl⟩

/-- Families with the same vertex are equal. -/
theorem vertex_injective {n : ℕ} : Function.Injective (vertex M (n := n)) := fun a b h => by
  have h' : (barFunctor.{u} M).elementsMk (op (DeltaN.of fun _ => ⦋n⦌)) a =
      (barFunctor.{u} M).elementsMk (op (DeltaN.of fun _ => ⦋n⦌)) b :=
    nerveEquiv.symm.injective h
  exact eq_of_heq (Sigma.mk.inj h').2

/-- The vertex of a family of one element is the object of that element. -/
theorem vertex_one (z : Fin 1 → M) : vertex M z = (object M (z 0)).1 := by
  refine Eq.trans ?_ (fibreElementsEquiv_symm_zero_val (barFunctor M) _ _).symm
  refine congrArg (vertex M) (funext fun i => ?_)
  exact congrArg z (Subsingleton.elim i 0)

/-- The target of an edge out of the vertex of a family is the vertex of the ordered products
along the map of the edge. -/
theorem edge_target {m n : ℕ} (φ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌)
    {e : (nerve (barFunctor.{u} M).Elements) _⦋1⦌} {z : Fin n → M}
    (he : (nerve (barFunctor.{u} M).Elements).δ 1 e = vertex M z)
    (hp : (proj M).app _ e = ComposableArrows.mk₁ (opHom.{u} φ)) :
    (nerve (barFunctor.{u} M).Elements).δ 0 e = vertex M (barMap φ.toOrderHom z) := by
  obtain ⟨⟨X, a⟩, ⟨Y, b⟩, g, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain ⟨h₁, h₂, hg⟩ := (mk₁_eq_mk₁_iff _ _).1 ((nerveMap_app_mk₁ _ g).symm.trans hp)
  change X = op (DeltaN.of fun _ => ⦋n⦌) at h₁
  change Y = op (DeltaN.of fun _ => ⦋m⦌) at h₂
  subst h₁ h₂
  have h0 : (barFunctor.{u} M).elementsMk (op (DeltaN.of fun _ => ⦋n⦌)) a =
      (barFunctor.{u} M).elementsMk (op (DeltaN.of fun _ => ⦋n⦌)) z := congrArg nerveEquiv he
  obtain rfl : a = z := eq_of_heq (Sigma.mk.inj h0).2
  have e₁ : g.1 = opHom.{u} φ := hg.trans ((Category.id_comp _).trans (Category.comp_id _))
  apply nerveEquiv.injective
  exact congrArg (Sigma.mk _) (g.2.symm.trans (by rw [e₁]; rfl))

/-- Naturally equivalent maps into the infinity-category of a monoid agree on objects. -/
theorem app_eq_of_areNaturallyEquivalent {K : SSet.{u}}
    {f g : K ⟶ nerve (barFunctor.{u} M).Elements} (h : AreNaturallyEquivalent f g)
    (k : K _⦋0⦌) : f.app _ k = g.app _ k := by
  obtain ⟨H, rfl, rfl, hH⟩ := h
  refine (δ_one_component H k).symm.trans (Eq.trans ?_ (δ_zero_component H k))
  obtain ⟨⟨X, a⟩, ⟨Y, b⟩, φ, hφ⟩ := ComposableArrows.mk₁_surjective
    (SSet.yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ H))
  have hiso : IsIso φ := isIso_of_isInvertibleEdge_edgeMk φ
    (isInvertibleEdge_of_edge_eq
      (f := Edge.mk' (SSet.yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ H)))
      (f' := nerve.edgeMk φ) (hφ.trans rfl) (hH k))
  have hval : IsIso φ.1 := Functor.map_isIso (CategoryOfElements.π (barFunctor M)) φ
  have h0 : IsIso (φ.1.unop 0) :=
    ⟨(inv φ.1).unop 0, congrFun (congrArg Quiver.Hom.unop (IsIso.inv_hom_id φ.1)) 0,
      congrFun (congrArg Quiver.Hom.unop (IsIso.hom_inv_id φ.1)) 0⟩
  obtain ⟨⟨I⟩⟩ := X
  obtain ⟨⟨J⟩⟩ := Y
  obtain rfl : I = J := funext fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact SimplexCategory.ext (le_antisymm (SimplexCategory.len_le_of_epi (φ.1.unop 0))
      (SimplexCategory.len_le_of_mono (φ.1.unop 0)))
  have hid : φ.1 = 𝟙 _ := Quiver.Hom.unop_inj (funext fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact SimplexCategory.eq_id_of_isIso (φ.1.unop 0))
  obtain rfl : a = b := ((Functor.map_id_apply (barFunctor M) _ a).symm.trans
    (congrArg (fun t => (barFunctor M).map t a) hid.symm)).trans φ.2
  rw [hφ]
  exact ComposableArrows.ext₀ rfl

/-- Leaving out the last marked entry. -/
theorem barMap_δ_last {n : ℕ} (z : Fin (n + 1) → M) :
    barMap (SimplexCategory.δ (Fin.last (n + 1))).toOrderHom z = fun i => z i.castSucc := by
  funext i
  change segProd z ((Fin.last (n + 1)).succAbove i.castSucc : Fin (n + 2))
    ((Fin.last (n + 1)).succAbove i.succ : Fin (n + 2)) = _
  rw [Fin.succAbove_last]
  exact segProd_succ z i (Nat.lt_succ_of_lt i.isLt)

/-- Leaving out the first marked entry. -/
theorem barMap_δ_zero {n : ℕ} (z : Fin (n + 1) → M) :
    barMap (SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom z = fun i => z i.succ := by
  funext i
  change segProd z ((0 : Fin (n + 2)).succAbove i.castSucc : Fin (n + 2))
    ((0 : Fin (n + 2)).succAbove i.succ : Fin (n + 2)) = _
  rw [Fin.succAbove_zero]
  simp only [Fin.val_succ, Fin.val_castSucc]
  exact segProd_succ z (i + 1) (Nat.succ_lt_succ i.isLt)

/-- An object of the action on itself from the left leaves out the last entry of its marked
family. -/
theorem selfTensored_target {n : ℕ}
    (x : (selfTensored (proj M) : SSet.{u}) _⦋0⦌) {z : Fin (n + 1) → M}
    (hx : (selfTensored.toBase (proj M)).app _ x = NDelta.pt (fun _ => ⦋n⦌))
    (hz : (selfTensored.source (proj M)).app _ x = vertex M z) :
    (selfTensored.toOperad (proj M)).app _ x = vertex M (fun i => z i.castSucc) := by
  have hp : (proj M).app _ (ihomEdge x.1) = ComposableArrows.mk₁
      (opHom.{u} (SimplexCategory.δ (Fin.last (n + 1)))) := by
    rw [← ihomEdge_map_app, show ((ihom (Δ[1] : SSet.{u})).map (proj M)).app _ x.1 =
      (NDelta.markedArrow.{u}).app _ ((selfTensored.toBase (proj M)).app _ x) from x.2.2, hx]
    exact ihomEdge_curry_nerveHomotopy _ _
  rw [← barMap_δ_last M z]
  exact (ihomEdge_δ_zero_eq x.1).symm.trans
    (edge_target M _ ((ihomEdge_δ_one_eq x.1).trans hz) hp)

/-- An edge out of a family over `[n + 1]` that forgets a marked vertex, in the action from the
left, and the two families at its ends: the one left out at its start, and its marked end. -/
theorem rightSelfTensored_target {n : ℕ}
    (t : (rightSelfTensored (selfTensored.toBase (proj M)) : SSet.{u}) _⦋0⦌)
    {z : Fin (n + 2) → M}
    (ht : (rightSelfTensored.toBase (selfTensored.toBase (proj M))).app _ t =
      NDelta.pt (fun _ => ⦋n⦌))
    (hz : (selfTensored.source (proj M)).app _
      ((rightSelfTensored.source (selfTensored.toBase (proj M))).app _ t) = vertex M z) :
    (selfTensored.toOperad (proj M)).app _
        ((rightSelfTensored.source (selfTensored.toBase (proj M))).app _ t) =
      vertex M (fun i => z i.castSucc) ∧
    (selfTensored.source (proj M)).app _
        ((rightSelfTensored.toOperad (selfTensored.toBase (proj M))).app _ t) =
      vertex M (fun i => z i.succ) := by
  refine ⟨selfTensored_target M _ ?_ hz, ?_⟩
  · refine (congrArg (fun φ => φ.app (op ⦋0⦌) t) rightSelfTensored.source_comp).trans ?_
    rw [NatTrans.comp_app_apply, ht]
    exact nerveMap_app_mk₀ _ _
  · have hp : (proj M).app _ ((selfTensored.source (proj M)).app _ (ihomEdge t.1)) =
        ComposableArrows.mk₁ (opHom.{u} (SimplexCategory.δ (0 : Fin (n + 3)))) := by
      rw [← NatTrans.comp_app_apply, selfTensored.source_comp, NatTrans.comp_app_apply,
        ← ihomEdge_map_app,
        show ((ihom (Δ[1] : SSet.{u})).map (selfTensored.toBase (proj M))).app _ t.1 =
          (NDelta.markedFirstArrow.{u}).app _
            ((rightSelfTensored.toBase (selfTensored.toBase (proj M))).app _ t) from t.2.2, ht]
      refine (congrArg ((NDelta.addMarked.{u}).app _)
        (ihomEdge_curry_nerveHomotopy _ _)).trans ((nerveMap_app_mk₁ _ _).trans ?_)
      refine congrArg ComposableArrows.mk₁ (Quiver.Hom.unop_inj (funext fun _ => ?_))
      ext i : 3
      refine Fin.lastCases ?_ (fun j => ?_) i
      · refine (SimplexCategory.addTop_map_apply_last _).trans ?_
        change _ = (0 : Fin (n + 3)).succAbove (Fin.last _)
        rw [Fin.succAbove_zero]
        exact (Fin.succ_last _).symm
      · refine (SimplexCategory.addTop_map_apply_castSucc _ j).trans ?_
        change ((0 : Fin (n + 2)).succAbove j).castSucc = (0 : Fin (n + 3)).succAbove j.castSucc
        rw [Fin.succAbove_zero, Fin.succAbove_zero]
        rfl
    rw [← barMap_δ_zero M z]
    exact (((δ_naturality_apply (selfTensored.source (proj M)) 0 (ihomEdge t.1)).symm.trans
      ((congrArg _ (ihomEdge_δ_zero_eq t.1)))).symm.trans
      (edge_target M (φ := SimplexCategory.δ (0 : Fin (n + 3)))
        (((δ_naturality_apply (selfTensored.source (proj M)) 1 (ihomEdge t.1)).symm.trans
          (congrArg _ (ihomEdge_δ_one_eq t.1))).trans hz) hp) :)

/-- The unit of the monoid, as a section over the base: the families of units. -/
def unitMap : NDelta.{u} 1 ⟶ nerve (barFunctor.{u} M).Elements :=
  nerveMap
    { obj := fun X => ⟨X, fun _ => 1⟩
      map := fun g => ⟨g, funext fun i => by
        change segProd (fun _ => (1 : M)) _ _ = 1
        simp [segProd]⟩
      map_id := fun _ => Subtype.ext rfl
      map_comp := fun _ _ => Subtype.ext rfl }

end MonoidNerve

end InfinityCat
