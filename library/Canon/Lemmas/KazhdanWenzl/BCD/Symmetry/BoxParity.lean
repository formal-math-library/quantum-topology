/-
The parity of a category with a one-box labelling, and the transport of its braiding.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.BoxLevel
import Canon.Lemmas.KazhdanWenzl.BCD.Symmetry.ParityTwist
import Canon.Lemmas.KazhdanWenzl.BCD.Symmetry.ScalarChange
import Canon.Lemmas.KazhdanWenzl.PowerCalculus
import Canon.Lemmas.TensorCat.Grading
import Mathlib.Data.ZMod.Basic

/-!
# The parity of a category with a one-box labelling

Let the simple objects of a semisimple braided category be labelled, under the one-box rule, by a
set of Young diagrams connected below. The category is graded by the group
with two elements, the object of a diagram having as degree the parity of its number of boxes.
So, in a braided categorification, the eigenvalues of the braiding of the object of the one-box
diagram may be moved by an automorphism of the scalars and multiplied by a fourth root of unity.

* `TubaWenzl.hom_tensor_eq_zero_of_parity`: the product of two labelled objects has only
  constituents of the sum of their parities.
* `TubaWenzl.exists_parityGrading`: the grading.
* `TubaWenzl.BraidedCategorification.exists_moved`: the categorification with the eigenvalues
  moved.
-/

namespace TubaWenzl

open CategoryTheory MonoidalCategory Limits KazhdanWenzl

universe w' w v u

/-- The parity of a diagram, in the group with two elements. -/
def boxParity (μ : YoungDiagram) : Multiplicative (ZMod 2) :=
  Multiplicative.ofAdd (μ.card : ZMod 2)

section

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [HasKernels C] [∀ Y Z : C, FiniteDimensional k (Y ⟶ Z)] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalPreadditive C] {S : Set YoungDiagram} {X : YoungDiagram → C}

variable (k) in
include k in
/-- The product of two labelled objects has no constituent of a parity other than the sum of
their parities. -/
theorem hom_tensor_eq_zero_of_parity (h : IsBoxRuleLabelling S X)
    (hS : IsConnectedBelow S) {lam μ ν : YoungDiagram} (hl : lam ∈ S) (hμ : μ ∈ S)
    (hν : ν ∈ S) (hp : boxParity lam ≠ boxParity μ * boxParity ν) (f : X lam ⟶ X μ ⊗ X ν) :
    f = 0 := by
  have ret : ∀ {μ : YoungDiagram}, μ ∈ S →
      Nonempty (Retract (X μ) (lpow (X oneBox) μ.card)) := fun {μ} hμ => by
    obtain ⟨p⟩ := nonempty_boxPath hS μ.card ⟨μ, hμ, le_rfl, rfl⟩ rfl
    exact ⟨(boxPieri k h).retract p⟩
  obtain ⟨a⟩ := ret hl
  obtain ⟨b⟩ := ret hμ
  obtain ⟨c⟩ := ret hν
  have hne : ¬ lam.card ≡ μ.card + ν.card [MOD 2] := fun he => hp <| by
    show Multiplicative.ofAdd (lam.card : ZMod 2) =
      Multiplicative.ofAdd ((μ.card : ZMod 2) + (ν.card : ZMod 2))
    rw [← Nat.cast_add, (ZMod.natCast_eq_natCast_iff _ _ 2).2 he]
  have h0 : a.r ≫ f ≫ (b.i ⊗ₘ c.i) ≫ (lpowAdd (X oneBox) μ.card ν.card).hom = 0 :=
    hom_lpow_eq_zero_of_not_modEq k h hne _
  calc f = a.i ≫ (a.r ≫ f ≫ (b.i ⊗ₘ c.i) ≫ (lpowAdd (X oneBox) μ.card ν.card).hom) ≫
        (lpowAdd (X oneBox) μ.card ν.card).inv ≫ (b.r ⊗ₘ c.r) := by
        simp [tensorHom_comp_tensorHom]
    _ = 0 := by rw [h0, zero_comp, comp_zero]

variable (k) in
include k in
/-- A semisimple category with a one-box labelling by a set connected below
is graded by the parity of the diagrams. -/
theorem exists_parityGrading [TensorCat.IsSemisimple C] (h : IsBoxRuleLabelling S X)
    (hS : IsConnectedBelow S) :
    ∃ γ : TensorCat.Grading (Multiplicative (ZMod 2)) C,
      ∀ μ ∈ S, γ.component (boxParity μ) (X μ) := by
  classical
  let P : Multiplicative (ZMod 2) → ObjectProperty C := fun g Y =>
    ∀ μ ∈ S, boxParity μ ≠ g → ∀ f : X μ ⟶ Y, f = 0
  have hmem : ∀ μ ∈ S, P (boxParity μ) (X μ) := fun μ hμ ν hν hne f => by_contra fun hf => by
    have := h.2.2.2.1 μ hμ
    have := h.2.2.2.1 ν hν
    have := isIso_of_hom_simple hf
    obtain ⟨_, -, huniq⟩ := h.2.2.2.2.1 (X ν) inferInstance
    exact hne (congrArg boxParity
      ((huniq ν ⟨hν, ⟨Iso.refl _⟩⟩).trans (huniq μ ⟨hμ, ⟨asIso f⟩⟩).symm))
  have hiso : ∀ {g Y Z}, (Y ≅ Z) → P g Y → P g Z := fun {g Y Z} e hY μ hμ hne f => by
    rw [← Category.comp_id f, ← e.inv_hom_id, ← Category.assoc, hY μ hμ hne (f ≫ e.inv),
      zero_comp]
  have hdec : ∀ Y : C, ∃ (n : ℕ) (lab : Fin n → {μ // μ ∈ S})
      (i : ∀ j, X (lab j).1 ⟶ Y) (p : ∀ j, Y ⟶ X (lab j).1),
      (∀ j, i j ≫ p j = 𝟙 _) ∧ ∑ j, p j ≫ i j = 𝟙 Y := fun Y => by
    obtain ⟨n, T, b, hT, ⟨hb⟩, ⟨e⟩⟩ := TensorCat.IsSemisimple.isSemisimpleObject Y
    choose lab hlab _ using fun j => h.2.2.2.2.1 (T j) (hT j)
    refine ⟨n, fun j => ⟨lab j, (hlab j).1⟩, fun j => (hlab j).2.some.inv ≫ b.ι j ≫ e.inv,
      fun j => e.hom ≫ b.π j ≫ (hlab j).2.some.hom, fun j => by simp, ?_⟩
    calc ∑ j, (e.hom ≫ b.π j ≫ (hlab j).2.some.hom) ≫ (hlab j).2.some.inv ≫ b.ι j ≫ e.inv
        = e.hom ≫ (∑ j, b.π j ≫ b.ι j) ≫ e.inv := by
          simp [Preadditive.comp_sum, Preadditive.sum_comp]
      _ = 𝟙 Y := by rw [IsBilimit.total hb, Category.id_comp, Iso.hom_inv_id]
  refine ⟨TensorCat.Grading.ofTensorAdditive P ?_ ?_ ?_ ?_, hmem⟩
  · intro g g' Y Z hY hZ lam hl hne f
    obtain ⟨n, a, i, p, hip, hsum⟩ := hdec Y
    obtain ⟨n', a', i', p', hip', hsum'⟩ := hdec Z
    rw [← Category.comp_id f, ← id_tensorHom_id, ← hsum, ← hsum', sum_tensor,
      Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [tensor_sum, Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun j' _ => ?_
    by_cases hg : boxParity (a j).1 = g
    · by_cases hg' : boxParity (a' j').1 = g'
      · rw [← tensorHom_comp_tensorHom, ← Category.assoc,
          hom_tensor_eq_zero_of_parity k h hS hl (a j).2 (a' j').2 (by rwa [hg, hg'])
            (f ≫ (p j ⊗ₘ p' j')), zero_comp]
      · rw [hZ _ (a' j').2 hg' (i' j'), comp_zero, MonoidalPreadditive.tensor_zero, comp_zero]
    · rw [hY _ (a j).2 hg (i j), comp_zero, MonoidalPreadditive.zero_tensor, comp_zero]
  · intro g g' hne Y Z hY hZ f
    obtain ⟨n, a, i, p, hip, hsum⟩ := hdec Y
    rw [← Category.id_comp f, ← hsum, Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hg : boxParity (a j).1 = g
    · rw [Category.assoc, hZ _ (a j).2 (hg ▸ hne) (i j ≫ f), comp_zero]
    · rw [hY _ (a j).2 hg (i j), comp_zero, zero_comp]
  · intro Y
    obtain ⟨n, T, b, hT, hb, e⟩ := TensorCat.IsSemisimple.isSemisimpleObject Y
    choose lab hlab _ using fun j => h.2.2.2.2.1 (T j) (hT j)
    exact ⟨n, fun j => boxParity (lab j), T, b,
      fun j => hiso (hlab j).2.some.symm (hmem _ (hlab j).1), hb, e⟩
  · intro g n Y b hb hY μ hμ hne f
    rw [← Category.comp_id f, ← IsBilimit.total hb, Preadditive.comp_sum]
    exact Finset.sum_eq_zero fun j _ => by
      rw [← Category.assoc, hY j μ hμ hne (f ≫ b.π j), zero_comp]

end

namespace BraidedCategorification

variable {k : Type w'} [Field k] [IsAlgClosed k] {A : Type w} [Ring A] {B : Set A}

open TensorCat

/-- A braided categorification with a one-box labelling has a parity in which the object of the
one-box diagram is odd. -/
theorem exists_grading (𝒞 : BraidedCategorification.{w', w, v, u} k B) {S : Set YoungDiagram}
    {X : YoungDiagram → 𝒞.C} (h : IsBoxRuleLabelling S X) (hS : IsConnectedBelow S) :
    ∃ γ : Grading (Multiplicative (ZMod 2)) 𝒞.C,
      γ.component (Multiplicative.ofAdd 1) (X oneBox) := by
  have : ∀ Y Z : 𝒞.C, FiniteDimensional k (Y ⟶ Z) := 𝒞.isTensor.finite_hom
  have := 𝒞.isSemisimple
  obtain ⟨γ, hγ⟩ := exists_parityGrading k h hS
  refine ⟨γ, ?_⟩
  have hcard : boxParity oneBox = Multiplicative.ofAdd 1 := rfl
  exact hcard ▸ hγ _ h.2.1

/-- The categorification with the eigenvalues of the braiding of the object of the one-box
diagram moved by `σ.symm` and multiplied by `ξ`: objects correspond by `Φ`. -/
theorem exists_moved (𝒞 : BraidedCategorification.{w', w, v, u} k B) {S : Set YoungDiagram}
    {X : YoungDiagram → 𝒞.C} (h : IsBoxRuleLabelling S X) (hS : IsConnectedBelow S)
    (σ : k ≃+* k) {ξ : kˣ} (hξ : ξ ^ 4 = 1) :
    ∃ (𝒟 : BraidedCategorification.{w', w, v, u} k B) (Φ : 𝒞.C → 𝒟.C),
      Φ (𝟙_ 𝒞.C) = 𝟙_ 𝒟.C ∧ IsBoxRuleLabelling S (fun μ => Φ (X μ)) ∧
      (∀ x Y, 𝒞.iso.1 x = GrothendieckRing.mk Y → 𝒟.iso.1 x = GrothendieckRing.mk (Φ Y)) ∧
      ∀ (Y : 𝒞.C) (a : k), Nontrivial (Y ⟶ X oneBox ⊗ X oneBox) ∧
          rSymbol k (X oneBox) (X oneBox) Y = a • LinearMap.id →
        Nontrivial (Φ Y ⟶ Φ (X oneBox) ⊗ Φ (X oneBox)) ∧
          rSymbol k (Φ (X oneBox)) (Φ (X oneBox)) (Φ Y) =
            ((ξ : k) * σ.symm a) • LinearMap.id := by
  obtain ⟨γ, hγ⟩ := (𝒞.scalarTwist σ).exists_grading (X := X) h hS
  refine ⟨(𝒞.scalarTwist σ).parityTwist γ ξ hξ, fun Y => Y, rfl, h, fun x Y hY => hY, ?_⟩
  rintro Y a ⟨hne, ha⟩
  refine ⟨hne, ((𝒞.scalarTwist σ).rSymbol_parityTwist_iff γ ξ hξ (X oneBox) Y hγ _).2 ?_⟩
  exact (𝒞.rSymbol_scalarTwist_iff σ (X oneBox) Y _).2 (by rw [σ.apply_symm_apply]; exact ha)

end BraidedCategorification

end TubaWenzl
