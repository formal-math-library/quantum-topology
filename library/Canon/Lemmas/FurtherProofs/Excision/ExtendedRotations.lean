/-
Rotations of the frames of a bifold bundle, extended outside the domains of the charts.
-/
import Canon.Lemmas.GaugeAnalysis.Marking.Transport

/-!
# Extended rotations

An isomorphism of bifold bundles is given by rotations on the domains of the charts.  Extended by
the identity they are invertible everywhere, so that they act on all functions on the charts.

## Main definition

* `FarTopology.Excision.extendByOne`
-/

open scoped ContDiff
open Set Filter InstantonWeb GaugeAnalysis.Marking
open FarTopology.Excision.FrameHolonomy (isBundleIso_star)

noncomputable section

namespace FarTopology.Excision

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {P Q : BifoldBundle A}
  {τ τ' : FrameZeroForm A} {i : A.Index} {x : Coord n} {B B' : FrameOneForm A}

open Classical in
/-- The rotations `τ` of the frames, extended by the identity outside the domains. -/
def extendByOne (τ : FrameZeroForm A) : FrameZeroForm A :=
  fun i x => if x ∈ A.domain i then τ i x else 1

theorem extendByOne_of_mem (hx : x ∈ A.domain i) : extendByOne τ i x = τ i x :=
  if_pos hx

theorem extendByOne_of_notMem (hx : x ∉ A.domain i) : extendByOne τ i x = 1 :=
  if_neg hx

theorem star_extendByOne (τ : FrameZeroForm A) :
    (fun i x => star (extendByOne τ i x)) = extendByOne fun i x => star (τ i x) := by
  funext i x
  by_cases hx : x ∈ A.domain i
  · rw [extendByOne_of_mem hx, extendByOne_of_mem hx]
  · rw [extendByOne_of_notMem hx, extendByOne_of_notMem hx, star_one]

/-- Corresponding connections, for rotations with the same values on the domains. -/
theorem carries_congr (h : Carries τ B B') (hτ : ∀ i, ∀ x ∈ A.domain i, τ i x = τ' i x) :
    Carries τ' B B' := fun i x hx μ => by
  have h1 : τ i =ᶠ[nhds x] τ' i :=
    eventually_of_mem ((A.isOpen_domain i).mem_nhds hx) fun y hy => hτ i y hy
  have h2 := h i x hx μ
  rwa [pderiv, h1.fderiv_eq, hτ i x hx] at h2

theorem carriedForm_extendByOne (τ : FrameZeroForm A) (B : FrameOneForm A) :
    carriedForm (extendByOne τ) B = carriedForm τ B := by
  funext i x μ
  by_cases hx : x ∈ A.domain i
  · have h : extendByOne τ i =ᶠ[nhds x] τ i :=
      mem_of_superset ((A.isOpen_domain i).mem_nhds hx) fun y hy => extendByOne_of_mem hy
    simp only [carriedForm, if_pos hx, extendByOne_of_mem hx, pderiv, h.fderiv_eq]
  · simp [carriedForm, hx]

variable (hτ : P.IsBundleIso Q τ)
include hτ

/-- The extended rotations are an isomorphism of the same bundles. -/
theorem isBundleIso_extendByOne : P.IsBundleIso Q (extendByOne τ) :=
  ⟨fun i => (hτ.1 i).congr fun x hx => extendByOne_of_mem hx,
    fun i x hx => (extendByOne_of_mem hx).symm ▸ hτ.2.1 i x hx, fun i j x y hx hy h => by
      rw [extendByOne_of_mem hx.1, extendByOne_of_mem hy.1, hτ.2.2 i j x y hx hy h]⟩

/-- Conjugations by the extended rotations are invertible everywhere. -/
theorem star_extendByOne_conj (i : A.Index) (x : Coord n) (a : End3) :
    extendByOne (fun i x => star (τ i x)) i x *
        (extendByOne τ i x * a * star (extendByOne τ i x)) *
      star (extendByOne (fun i x => star (τ i x)) i x) = a := by
  by_cases hx : x ∈ A.domain i
  · rw [extendByOne_of_mem hx, extendByOne_of_mem hx]
    have h := (hτ.2.1 i x hx).1
    rw [star_star, mul_assoc, mul_assoc, h, mul_one, ← mul_assoc, h, one_mul]
  · simp [extendByOne_of_notMem hx]

theorem extendByOne_conj_star (i : A.Index) (x : Coord n) (a : End3) :
    extendByOne τ i x * (extendByOne (fun i x => star (τ i x)) i x * a *
        star (extendByOne (fun i x => star (τ i x)) i x)) * star (extendByOne τ i x) = a := by
  simpa only [star_star] using star_extendByOne_conj (isBundleIso_star hτ) i x a

end FarTopology.Excision
