import Canon.InfinityCat.DeltaAlgebra
import Canon.Lemmas.InfinityCat.OrderedActionFunctor

/-!
# Algebras in an ordered monoid, as sections

The algebras in the monoidal category of an ordered monoid `G` are the constant families at the
elements `a` with `1 ≤ a` and `a * a ≤ a`.

## Main results

* `InfinityCat.OrderedAction.isDeltaAlg_algebraFunctor`: these families are algebras.
* `InfinityCat.OrderedAction.exists_eq_algebraSection`: there are no others.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace OrderedAction

open MonoidBar

variable {G : Type u} [Monoid G] [PartialOrder G] [MulLeftMono G] [MulRightMono G]

omit [MulLeftMono G] in
/-- Products of a constant family are below its value. -/
theorem segProd_const_le {a : G} (h₁ : 1 ≤ a) (h₂ : a * a ≤ a) {k : ℕ} (i j : ℕ) (hij : i ≤ j)
    (hj : j ≤ k) : segProd (fun _ : Fin k => a) i j ≤ a := by
  induction j, hij using Nat.le_induction with
  | base => rw [segProd_self]; exact h₁
  | succ j hij ih =>
    rw [← segProd_mul _ hij (Nat.le_succ j), segProd_succ _ j (by omega)]
    exact le_trans (mul_le_mul_left (ih (by omega)) a) h₂

omit [MulLeftMono G] in
/-- A constant family maps below a constant family. -/
theorem barMap_const_le {a : G} (h₁ : 1 ≤ a) (h₂ : a * a ≤ a) {m k : ℕ}
    (φ : Fin (m + 1) →o Fin (k + 1)) : barMap φ (fun _ : Fin k => a) ≤ fun _ => a :=
  fun _ => segProd_const_le h₁ h₂ _ _ (Fin.le_def.1 (φ.monotone (Fin.castSucc_lt_succ).le))
    (Fin.is_le _)

/-- The functor of the constant families. -/
def algebraFunctor (a : G) (h₁ : 1 ≤ a) (h₂ : a * a ≤ a) :
    (DeltaN.{u} 1)ᵒᵖ ⥤ OrderedElements (orderedBarFunctor G) where
  obj b := ⟨b, fun _ => a⟩
  map f := ⟨f, barMap_const_le h₁ h₂ _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

omit [PartialOrder G] [MulLeftMono G] [MulRightMono G] in
/-- An inert map carries a constant family to a constant family. -/
theorem barMap_const_of_isInertMap (a : G) {m k : SimplexCategory} (φ : m ⟶ k)
    (hφ : IsInertMap φ) : barMap φ.toOrderHom (fun _ : Fin k.len => a) = fun _ => a := by
  funext i
  have h₁ := hφ i.castSucc
  have h₂ := hφ i.succ
  have hlt : (φ.toOrderHom i.succ : ℕ) < k.len + 1 := Fin.is_lt _
  simp only [Fin.val_castSucc, Fin.val_succ] at h₁ h₂
  change segProd _ (φ.toOrderHom i.castSucc : ℕ) (φ.toOrderHom i.succ : ℕ) = a
  rw [h₁, h₂, ← add_assoc, segProd_succ _ _ (by omega)]

/-- The section of the constant families. -/
def algebraSection (a : G) (h₁ : 1 ≤ a) (h₂ : a * a ≤ a) :
    NDelta.{u} 1 ⟶ nerve (OrderedElements (orderedBarFunctor G)) :=
  nerveMap (algebraFunctor a h₁ h₂)

variable (G) in
/-- The algebra of an element `a` with `1 ≤ a` and `a * a ≤ a`. -/
theorem isDeltaAlg_algebraFunctor (a : G) (h₁ : 1 ≤ a) (h₂ : a * a ≤ a) :
    IsDeltaAlg (𝟙 (NDelta.{u} 1)) (orderedBarProj G) (algebraSection a h₁ h₂) := by
  refine ⟨rfl, fun e _ he => ?_⟩
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  refine (congrArg (IsCoCartesianEdge _) (nerveMap_app_mk₁ (algebraFunctor a h₁ h₂) f)).mpr ?_
  exact (OrderedElements.isCoCartesianEdge_iff _ _).2
    (barMap_const_of_isInertMap a (f.unop 0) (he 0))

/-! ### Sections of ordered elements -/

section Sections

variable {B : Type u} [Category.{0} B] {F : B ⥤ PartOrd.{u}}
  {A : nerve B ⟶ nerve (OrderedElements F)}

/-- A section is given by a family of elements that the maps move downwards, exactly onto the
next element on the coCartesian edges. -/
theorem section_values (hA : A ≫ nerveMap (OrderedElements.π F) = 𝟙 _) :
    ∃ t : ∀ b : B, F.obj b,
      (∀ b : B, A.app (op ⦋0⦌) (ComposableArrows.mk₀ b) =
        ComposableArrows.mk₀ (⟨b, t b⟩ : OrderedElements F)) ∧
      ∀ {b b' : B} (g : b ⟶ b'), F.map g (t b) ≤ t b' ∧
        (IsCoCartesianEdge (nerveMap (OrderedElements.π F))
          (A.app (op ⦋1⦌) (ComposableArrows.mk₁ g)) → F.map g (t b) = t b') := by
  have hv : ∀ b : B, ∃ t : F.obj b, A.app (op ⦋0⦌) (ComposableArrows.mk₀ b) =
      ComposableArrows.mk₀ (⟨b, t⟩ : OrderedElements F) := fun b => by
    obtain ⟨⟨c, t⟩, ht⟩ := ComposableArrows.mk₀_surjective
      (A.app (op ⦋0⦌) (ComposableArrows.mk₀ b))
    have hc : c = b := by
      have h := congrFun (congrArg (fun φ : nerve B ⟶ nerve B => ⇑(φ.app (op ⦋0⦌))) hA)
        (ComposableArrows.mk₀ b)
      have h' : ComposableArrows.mk₀ c = ComposableArrows.mk₀ b :=
        ((congrArg ((nerveMap (OrderedElements.π F)).app (op ⦋0⦌)) ht).trans
          (ComposableArrows.ext₀ rfl)).symm.trans h
      exact congrArg (fun s : ComposableArrows B 0 => s.obj 0) h'
    subst hc
    exact ⟨t, ht⟩
  choose t ht using hv
  refine ⟨t, ht, fun {b b'} g => ?_⟩
  have key : ∀ (x y : OrderedElements F) (k : x ⟶ y),
      A.app (op ⦋1⦌) (ComposableArrows.mk₁ g) = ComposableArrows.mk₁ k → x = ⟨b, t b⟩ →
        y = ⟨b', t b'⟩ → F.map g (t b) ≤ t b' ∧
          (IsCoCartesianEdge (nerveMap (OrderedElements.π F))
            (A.app (op ⦋1⦌) (ComposableArrows.mk₁ g)) → F.map g (t b) = t b') := by
    rintro x y k hk rfl rfl
    have hg : k.1 = g := by
      have h := congrFun (congrArg (fun φ : nerve B ⟶ nerve B => ⇑(φ.app (op ⦋1⦌))) hA)
        (ComposableArrows.mk₁ g)
      have h' : ComposableArrows.mk₁ k.1 = ComposableArrows.mk₁ g :=
        ((congrArg ((nerveMap (OrderedElements.π F)).app (op ⦋1⦌)) hk).trans
          (nerveMap_app_mk₁ _ _)).symm.trans h
      exact eq_of_heq (congr_arg_heq (fun s => ComposableArrows.hom s) h')
    subst hg
    exact ⟨k.2, fun hco => (OrderedElements.isCoCartesianEdge_iff F k).1 (hk ▸ hco)⟩
  obtain ⟨x, y, k, hk⟩ := ComposableArrows.mk₁_surjective
    (A.app (op ⦋1⦌) (ComposableArrows.mk₁ g))
  refine key x y k hk ?_ ?_
  · have e : ComposableArrows.mk₀ b =
        (nerve B).map (SimplexCategory.δ (1 : Fin 2)).op (ComposableArrows.mk₁ g) :=
      ComposableArrows.ext₀ rfl
    exact (congrArg (fun s : ComposableArrows (OrderedElements F) 0 => s.obj 0)
      ((ht b).symm.trans ((congrArg (A.app (op ⦋0⦌)) e).trans
        ((NatTrans.naturality_apply A (SimplexCategory.δ (1 : Fin 2)).op _).trans
          (congrArg ((nerve _).map (SimplexCategory.δ (1 : Fin 2)).op) hk)))) :).symm
  · have e : ComposableArrows.mk₀ b' =
        (nerve B).map (SimplexCategory.δ (0 : Fin 2)).op (ComposableArrows.mk₁ g) :=
      ComposableArrows.ext₀ rfl
    exact (congrArg (fun s : ComposableArrows (OrderedElements F) 0 => s.obj 0)
      ((ht b').symm.trans ((congrArg (A.app (op ⦋0⦌)) e).trans
        ((NatTrans.naturality_apply A (SimplexCategory.δ (0 : Fin 2)).op _).trans
          (congrArg ((nerve _).map (SimplexCategory.δ (0 : Fin 2)).op) hk)))) :).symm

/-- Sections with the same values on objects are equal. -/
theorem section_ext {A' : nerve B ⟶ nerve (OrderedElements F)}
    (hA : A ≫ nerveMap (OrderedElements.π F) = 𝟙 _)
    (hA' : A' ≫ nerveMap (OrderedElements.π F) = 𝟙 _)
    (h : ∀ b : B, A.app (op ⦋0⦌) (ComposableArrows.mk₀ b) =
      A'.app (op ⦋0⦌) (ComposableArrows.mk₀ b)) : A = A' := by
  ext Δ σ
  induction Δ using Opposite.rec with | _ Δ => ?_
  induction Δ using SimplexCategory.rec with | _ d => ?_
  have h₁ : A.app (op ⦋d⦌) σ ⋙ OrderedElements.π F = σ :=
    congrFun (congrArg (fun φ : nerve B ⟶ nerve B => ⇑(φ.app (op ⦋d⦌))) hA) σ
  have h₂ : A'.app (op ⦋d⦌) σ ⋙ OrderedElements.π F = σ :=
    congrFun (congrArg (fun φ : nerve B ⟶ nerve B => ⇑(φ.app (op ⦋d⦌))) hA') σ
  have hobj : ∀ i, (A.app (op ⦋d⦌) σ).obj i = (A'.app (op ⦋d⦌) σ).obj i := fun i => by
    have e : ComposableArrows.mk₀ (σ.obj i) =
        (nerve B).map (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op σ := ComposableArrows.ext₀ rfl
    exact (congrArg (fun s : ComposableArrows (OrderedElements F) 0 => s.obj 0)
      ((NatTrans.naturality_apply A (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op σ).symm.trans
        (((congrArg (A.app (op ⦋0⦌)) e).symm.trans ((h _).trans
          (congrArg (A'.app (op ⦋0⦌)) e))).trans
            (NatTrans.naturality_apply A' (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op σ))) :)
  refine CategoryTheory.Functor.ext hobj fun i j f => (OrderedElements.π F).map_injective ?_
  have hm := Functor.congr_hom (h₁.trans h₂.symm) f
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, eqToHom_map, eqToHom_map]
  exact hm

end Sections

/-! ### Classification of algebras -/

theorem isInertMap_mkOfSucc {n : ℕ} (i : Fin n) : IsInertMap (SimplexCategory.mkOfSucc i) := by
  intro (j : Fin 2)
  fin_cases j <;> rfl

theorem isInertMap_lastVertex (k : ℕ) :
    IsInertMap (SimplexCategory.const ⦋0⦌ ⦋k⦌ (Fin.last k)) := by
  intro (j : Fin 1)
  fin_cases j
  rfl

variable (G) in
/-- The values of an algebra section are constant families at an element `a` with `1 ≤ a` and
`a * a ≤ a`. -/
theorem exists_value_of_isDeltaAlg
    {A : NDelta.{u} 1 ⟶ nerve (OrderedElements (orderedBarFunctor G))}
    (hA : IsDeltaAlg (𝟙 (NDelta.{u} 1)) (orderedBarProj G) A) :
    ∃ a : G, 1 ≤ a ∧ a * a ≤ a ∧ ∀ b : (DeltaN.{u} 1)ᵒᵖ,
      A.app (op ⦋0⦌) (ComposableArrows.mk₀ b) =
        ComposableArrows.mk₀ (⟨b, fun _ => a⟩ : OrderedElements (orderedBarFunctor G)) := by
  obtain ⟨t, ht, hmap⟩ := section_values (F := orderedBarFunctor G) (A := A) hA.1
  let a : G := t (level.{u} 1) (0 : Fin 1)
  have hcell : ∀ (n : ℕ) (i : Fin n), t (level.{u} n) i = a := fun n i => by
    let g : level.{u} n ⟶ level 1 :=
      Quiver.Hom.op (X := DeltaN.of fun _ => ⦋1⦌) (Y := DeltaN.of fun _ => ⦋n⦌)
        fun _ => SimplexCategory.mkOfSucc i
    have h := congrFun ((hmap g).2 (hA.2 (ComposableArrows.mk₁ g) (isCoCartesianEdge_id _)
      fun _ => isInertMap_mkOfSucc i)) (0 : Fin 1)
    refine Eq.trans ?_ h
    exact (segProd_succ (t (level.{u} n)) i i.isLt).symm
  have hval : ∀ b, t b = fun _ => a := fun b => by
    obtain ⟨I, rfl⟩ : ∃ I, b = op (DeltaN.of.{u} I) := ⟨b.unop.shape, rfl⟩
    obtain ⟨n, rfl⟩ : ∃ n, I = fun _ : Fin 1 => ⦋n⦌ :=
      ⟨(I 0).len, funext fun j => by obtain rfl : j = 0 := Subsingleton.elim _ _; rfl⟩
    exact funext (hcell n)
  refine ⟨a, ?_, ?_, fun b => (ht b).trans (by rw [hval b])⟩
  · let g : level.{u} 0 ⟶ level 1 :=
      Quiver.Hom.op (X := DeltaN.of fun _ => ⦋1⦌) (Y := DeltaN.of fun _ => ⦋0⦌)
        fun _ => SimplexCategory.σ (0 : Fin 1)
    have h := (hmap g).1 (0 : Fin 1)
    refine le_trans (le_of_eq ?_) h
    exact (segProd_self (t (level.{u} 0)) 0).symm
  · let g : level.{u} 2 ⟶ level 1 :=
      Quiver.Hom.op (X := DeltaN.of fun _ => ⦋1⦌) (Y := DeltaN.of fun _ => ⦋2⦌)
        fun _ => SimplexCategory.δ (1 : Fin 3)
    have h := (hmap g).1 (0 : Fin 1)
    refine le_trans (le_of_eq ?_) h
    change a * a = segProd (t (level.{u} 2)) 0 2
    rw [← segProd_mul (t (level.{u} 2)) (show 0 ≤ 1 by omega) (show 1 ≤ 2 by omega)]
    exact congrArg₂ (· * ·) ((hcell 2 0).symm.trans (segProd_succ _ 0 (by decide)).symm)
      ((hcell 2 1).symm.trans (segProd_succ _ 1 (by decide)).symm)

/-- The algebras are the constant families at the elements `a` with `1 ≤ a` and `a * a ≤ a`. -/
theorem exists_eq_algebraSection {A : NDelta.{u} 1 ⟶ nerve (OrderedElements (orderedBarFunctor G))}
    (hA : IsDeltaAlg (𝟙 (NDelta.{u} 1)) (orderedBarProj G) A) :
    ∃ (a : G) (h₁ : 1 ≤ a) (h₂ : a * a ≤ a), A = algebraSection a h₁ h₂ := by
  obtain ⟨a, h₁, h₂, ha⟩ := exists_value_of_isDeltaAlg G hA
  exact ⟨a, h₁, h₂, section_ext (F := orderedBarFunctor G) hA.1
    (isDeltaAlg_algebraFunctor G a h₁ h₂).1 fun b => (ha b).trans (ComposableArrows.ext₀ rfl)⟩

end OrderedAction

end InfinityCat
