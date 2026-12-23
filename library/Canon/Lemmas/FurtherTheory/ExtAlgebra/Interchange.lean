/-
The two products of extension classes in an abelian monoidal category commute up to sign.
-/
import Canon.Lemmas.Algebra.Homology.ExtClassSquare
import Canon.Lemmas.Algebra.Homology.ExtNaturality
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# The interchange law for extension classes

In an abelian monoidal category with exact tensor product and enough projectives the classes
`α ⊗ Y` and `X ⊗ β`, for `α` of degree `i` and `β` of degree `j`, commute up to `(-1) ^ (i * j)`.

## Main results

* `FurtherTheory.tensor_interchange`: the interchange law.
* `FurtherTheory.unit_comp_comm`: classes of the unit object by itself commute up to sign.
-/

noncomputable section

universe w t v u

open CategoryTheory MonoidalCategory Abelian Limits

namespace FurtherTheory

section Squares

variable (k : Type t) [CommRing k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [HasExt.{w} C]

/-- Two squares of extension classes that commute up to scalars, side by side. -/
theorem ext_square_comp {P P' P'' Q Q' Q'' : C} {i j j' J n : ℕ} {r s : k} {a : Ext P Q i}
    {a' : Ext P' Q' i} {a'' : Ext P'' Q'' i} {b : Ext P P' j} {b' : Ext Q Q' j}
    {c : Ext P' P'' j'} {c' : Ext Q' Q'' j'}
    (h : a.comp b' rfl = r • b.comp a' (add_comm j i))
    (h' : a'.comp c' rfl = s • c.comp a'' (add_comm j' i)) (hJ : j + j' = J) (hn : i + J = n) :
    a.comp (b'.comp c' hJ) hn = (r * s) • (b.comp c hJ).comp a'' (by omega) := by
  subst hJ hn
  rw [← Ext.comp_assoc (a₁₂ := i + j) _ _ _ rfl rfl (by omega), h, Ext.smul_comp,
    Ext.comp_assoc (a₂₃ := i + j') _ _ _ _ rfl (by omega), h', Ext.comp_smul, smul_smul,
    ← Ext.comp_assoc (a₁₂ := j + j') _ _ _ rfl _ (by omega)]

/-- Two squares of extension classes that commute up to scalars, one above the other. -/
theorem ext_square_comp' {P P' P'' Q Q' Q'' : C} {i j j' J n : ℕ} {r s : k} {a : Ext P Q i}
    {a' : Ext P' Q' i} {a'' : Ext P'' Q'' i} {b : Ext P P' j} {b' : Ext Q Q' j}
    {c : Ext P' P'' j'} {c' : Ext Q' Q'' j'}
    (h : b.comp a' rfl = r • a.comp b' (add_comm i j))
    (h' : c.comp a'' rfl = s • a'.comp c' (add_comm i j')) (hJ : j + j' = J) (hn : J + i = n) :
    (b.comp c hJ).comp a'' hn = (r * s) • a.comp (b'.comp c' hJ) (by omega) := by
  subst hJ hn
  rw [Ext.comp_assoc (a₂₃ := j' + i) _ _ _ rfl rfl (by omega), h', Ext.comp_smul,
    ← Ext.comp_assoc (a₁₂ := j + i) _ _ _ rfl _ (by omega), h, Ext.smul_comp, smul_smul,
    Ext.comp_assoc (a₂₃ := j + j') _ _ _ _ rfl (by omega), mul_comm]

end Squares

section Monoidal

variable (k : Type t) [CommRing k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [HasExt.{w} C] [EnoughProjectives C]
  [∀ X : C, PreservesFiniteLimits (tensorRight X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]
  [∀ X : C, PreservesFiniteLimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]

omit [EnoughProjectives C] in
/-- The classes of two short exact sequences, tensored with the ends of each other, anticommute. -/
theorem tensor_extClass_anticomm {S T : ShortComplex C} (hS : S.ShortExact) (hT : T.ShortExact) :
    (hS.extClass.mapExactFunctor (tensorRight T.X₃)).comp
        (hT.extClass.mapExactFunctor (tensorLeft S.X₁)) (rfl : 1 + 1 = 2) =
      -(hT.extClass.mapExactFunctor (tensorLeft S.X₃)).comp
        (hS.extClass.mapExactFunctor (tensorRight T.X₁)) (rfl : 1 + 1 = 2) := by
  rw [Ext.mapExactFunctor_extClass, Ext.mapExactFunctor_extClass, Ext.mapExactFunctor_extClass,
    Ext.mapExactFunctor_extClass]
  exact ShortComplex.ShortExact.extClass_comp_extClass_eq_neg
    (r₁ := T.map (tensorLeft S.X₁)) (r₂ := T.map (tensorLeft S.X₂))
    (r₃ := T.map (tensorLeft S.X₃))
    { τ₁ := S.f ▷ T.X₁
      τ₂ := S.f ▷ T.X₂
      τ₃ := S.f ▷ T.X₃
      comm₁₂ := (whisker_exchange S.f T.f).symm
      comm₂₃ := (whisker_exchange S.f T.g).symm }
    { τ₁ := S.g ▷ T.X₁
      τ₂ := S.g ▷ T.X₂
      τ₃ := S.g ▷ T.X₃
      comm₁₂ := (whisker_exchange S.g T.f).symm
      comm₂₃ := (whisker_exchange S.g T.g).symm }
    (hT.map_of_exact _) (hT.map_of_exact _) (hT.map_of_exact _)
    (S.map (tensorRight T.X₁)).zero (S.map (tensorRight T.X₂)).zero
    (S.map (tensorRight T.X₃)).zero
    (hS.map_of_exact (tensorRight T.X₁)) (hS.map_of_exact (tensorRight T.X₃))

/-- **The interchange law.**  The classes `α ⊗ Y` and `X ⊗ β` commute up to `(-1) ^ (i * j)`, where
`i` and `j` are the degrees of `α` and `β`. -/
theorem tensor_interchange {X X' Y Y' : C} {i j n : ℕ} (α : Ext X X' i) (β : Ext Y Y' j)
    (h : i + j = n) :
    (α.mapExactFunctor (tensorRight Y)).comp (β.mapExactFunctor (tensorLeft X')) h =
      (-1 : k) ^ (i * j) • (β.mapExactFunctor (tensorLeft X)).comp
        (α.mapExactFunctor (tensorRight Y')) ((add_comm j i).trans h) := by
  subst h
  induction j generalizing Y with
  | zero =>
    obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective Y Y').2 β
    rw [mul_zero, pow_zero, one_smul, Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀]
    exact Ext.mapExactFunctor_natTrans (F := tensorRight Y) (G := tensorRight Y')
      { app := fun W => W ◁ g, naturality := fun _ _ f => (whisker_exchange f g).symm } α
  | succ j ih =>
    obtain ⟨L, P, f, g, w, hT, β', -, rfl⟩ := Ext.exists_extClass_comp β
    have key : ∀ {T : ShortComplex C} (hT : T.ShortExact) (β' : Ext T.X₁ Y' j),
        (α.mapExactFunctor (tensorRight T.X₃)).comp
            ((hT.extClass.comp β' (add_comm 1 j)).mapExactFunctor (tensorLeft X')) rfl =
          (-1 : k) ^ (i * (j + 1)) •
            ((hT.extClass.comp β' (add_comm 1 j)).mapExactFunctor (tensorLeft X)).comp
              (α.mapExactFunctor (tensorRight Y')) (add_comm (j + 1) i) := by
      intro T hT β'
      have h1 : ∀ {i : ℕ} {X : C} (α : Ext X X' i),
          (α.mapExactFunctor (tensorRight T.X₃)).comp
              (hT.extClass.mapExactFunctor (tensorLeft X')) rfl =
            (-1 : k) ^ i • (hT.extClass.mapExactFunctor (tensorLeft X)).comp
              (α.mapExactFunctor (tensorRight T.X₁)) (add_comm 1 i) := by
        intro i
        induction i with
        | zero =>
          intro X α
          obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective X X').2 α
          rw [pow_zero, one_smul, Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀]
          exact (Ext.mapExactFunctor_natTrans (F := tensorLeft X) (G := tensorLeft X')
            { app := fun W => f ▷ W, naturality := fun _ _ g => whisker_exchange f g }
            hT.extClass).symm
        | succ i ih =>
          intro X α
          obtain ⟨L, P, f, g, w, hS, α', -, rfl⟩ := Ext.exists_extClass_comp α
          rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, pow_succ']
          exact ext_square_comp' k
            ((tensor_extClass_anticomm hS hT).trans (neg_one_smul k _).symm) (ih α') _ _
      rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp,
        show (-1 : k) ^ (i * (j + 1)) = (-1) ^ i * (-1) ^ (i * j) by
          rw [← pow_add, Nat.mul_succ, add_comm]]
      exact ext_square_comp k (h1 α) (ih β') _ _
    exact key hT β'

/-- **The classes of the unit object are graded-commutative.**  Extension classes of degrees `i` and
`j` of the unit object by itself commute up to `(-1) ^ (i * j)`. -/
theorem unit_comp_comm {i j n : ℕ} (a : Ext (𝟙_ C) (𝟙_ C) i) (b : Ext (𝟙_ C) (𝟙_ C) j)
    (h : i + j = n) :
    a.comp b h = (-1 : k) ^ (i * j) • b.comp a ((add_comm j i).trans h) := by
  let e := λ_ (𝟙_ C)
  -- conjugation with the unitor keeps composites and can be undone
  have hc : ∀ {i j n : ℕ} (a : Ext (𝟙_ C) (𝟙_ C) i) (b : Ext (𝟙_ C) (𝟙_ C) j) (h : i + j = n),
      ((Ext.mk₀ e.hom).comp (a.comp (Ext.mk₀ e.inv) (add_zero i)) (zero_add i)).comp
          ((Ext.mk₀ e.hom).comp (b.comp (Ext.mk₀ e.inv) (add_zero j)) (zero_add j)) h =
        (Ext.mk₀ e.hom).comp ((a.comp b h).comp (Ext.mk₀ e.inv) (add_zero n)) (zero_add n) := by
    intro i j n a b h
    rw [Ext.comp_assoc (a₂₃ := n) _ _ _ (zero_add i) h (by omega),
      Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀_assoc, Iso.inv_hom_id, Ext.mk₀_id_comp,
      Ext.comp_assoc_of_third_deg_zero]
  have hi : ∀ {n : ℕ} (x : Ext (𝟙_ C) (𝟙_ C) n), (Ext.mk₀ e.inv).comp
      (((Ext.mk₀ e.hom).comp (x.comp (Ext.mk₀ e.inv) (add_zero n)) (zero_add n)).comp
        (Ext.mk₀ e.hom) (add_zero n)) (zero_add n) = x := by
    intro n x
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀_assoc,
      Ext.mk₀_comp_mk₀, Iso.inv_hom_id, Ext.mk₀_id_comp, Ext.comp_mk₀_id]
  -- both functors `- ⊗ 1` and `1 ⊗ -` are this conjugation on the classes of the unit object
  have hn : ∀ {F : C ⥤ C} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
      (τ : F ≅ 𝟭 C) {i : ℕ} (a : Ext (𝟙_ C) (𝟙_ C) i), a.mapExactFunctor F =
        (Ext.mk₀ (τ.hom.app _)).comp (a.comp (Ext.mk₀ (τ.inv.app _)) (add_zero i))
          (zero_add i) := by
    intro F _ _ _ τ i a
    have h := congrArg (fun x => x.comp (Ext.mk₀ (τ.inv.app (𝟙_ C))) (add_zero i))
      (Ext.mapExactFunctor_natTrans τ.hom a)
    rw [Ext.mapExactFunctor_id] at h
    simpa only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Iso.hom_inv_id_app,
      Ext.comp_mk₀_id] using h
  have hr : ∀ {i : ℕ} (a : Ext (𝟙_ C) (𝟙_ C) i), a.mapExactFunctor (tensorRight (𝟙_ C)) =
      (Ext.mk₀ (ρ_ (𝟙_ C)).hom).comp (a.comp (Ext.mk₀ (ρ_ (𝟙_ C)).inv) (add_zero i))
        (zero_add i) := fun a => hn (rightUnitorNatIso C) a
  have hl : ∀ {i : ℕ} (a : Ext (𝟙_ C) (𝟙_ C) i), a.mapExactFunctor (tensorLeft (𝟙_ C)) =
      (Ext.mk₀ e.hom).comp (a.comp (Ext.mk₀ e.inv) (add_zero i)) (zero_add i) := fun a =>
    hn (leftUnitorNatIso C) a
  rw [show ρ_ (𝟙_ C) = e from Iso.ext unitors_equal.symm] at hr
  have key := tensor_interchange k a b h
  rw [hr, hl, hc, hc] at key
  rw [← hi (a.comp b h), key, Ext.smul_comp, Ext.comp_smul, hi]

end Monoidal

end FurtherTheory
