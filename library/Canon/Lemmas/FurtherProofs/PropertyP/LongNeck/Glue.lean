/-
Connections on a manifold with a long neck, glued from connections on its halves.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Basic
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Basic

/-!
# Glued functions and connections

Functions on the halves of a manifold with a long neck which agree in the middle of the neck glue to
a function on the manifold.

## Main definitions

* `FurtherProofs.PropertyP.neckGlue i k σ f g`: the glued function.

## Main results

* `FurtherProofs.PropertyP.IsLongNeck.isConnection_neckGlue`: glued connections.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {L : Type*} [TopologicalSpace L] [ChartedSpace H L]
  {R : Type*} [TopologicalSpace R] [ChartedSpace H R]
  {G : Type*} [Group G] [MulAction G M] [MulAction G L] [MulAction G R]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x} {e' : ι → (x : L) → TangentSpace I x}
  {e'' : ι → (x : R) → TangentSpace I x} {i : OpenPartialHomeomorph L M}
  {k : OpenPartialHomeomorph R M} {s : L → ℝ} {s' : R → ℝ} {σ : M → ℝ} {T : ℝ}
  {V : Type*} {f : L → V} {g : R → V}

/-- The function which is `f` on the left half and `g` on the right half. -/
def neckGlue (i : OpenPartialHomeomorph L M) (k : OpenPartialHomeomorph R M) (σ : M → ℝ) (f : L → V)
    (g : R → V) (y : M) : V :=
  if σ y ≤ 0 then f (i.symm y) else g (k.symm y)

/-- The functions `f` and `g` agree in the middle of the neck. -/
def AgreeOnNeck (i : OpenPartialHomeomorph L M) (k : OpenPartialHomeomorph R M) (σ : M → ℝ)
    (f : L → V) (g : R → V) : Prop :=
  ∀ y, |σ y| < 1 → f (i.symm y) = g (k.symm y)

theorem AgreeOnNeck.neckGlue_eq_left (hfg : AgreeOnNeck i k σ f g) {y : M} (hy : σ y < 1) :
    neckGlue i k σ f g y = f (i.symm y) := by
  rw [neckGlue]
  split_ifs with h
  · rfl
  · exact (hfg y (abs_lt.2 ⟨by linarith, hy⟩)).symm

theorem AgreeOnNeck.neckGlue_eq_right (hfg : AgreeOnNeck i k σ f g) {y : M} (hy : -1 < σ y) :
    neckGlue i k σ f g y = g (k.symm y) := by
  rw [neckGlue]
  split_ifs with h
  · exact hfg y (abs_lt.2 ⟨hy, by linarith⟩)
  · rfl

namespace IsLongNeck

variable (h : IsLongNeck G e' e'' e i k s s' σ T)
include h

/-- The glued function on the left half. -/
theorem neckGlue_apply_left (hT : 1 ≤ T) (hfg : AgreeOnNeck i k σ f g) {x : L} (hx : s x < T + 1) :
    neckGlue i k σ f g (i x) = f x := by
  have h1 : s x < 2 * T := by linarith
  rw [hfg.neckGlue_eq_left (by rw [h.left.apply_eq x h1]; linarith),
    i.left_inv (by rwa [h.left.source_eq])]

/-- The glued function on the right half. -/
theorem neckGlue_apply_right (hT : 1 ≤ T) (hfg : AgreeOnNeck i k σ f g) {x : R}
    (hx : s' x < T + 1) : neckGlue i k σ f g (k x) = g x := by
  have h1 : s' x < 2 * T := by linarith
  have h2 := h.right.apply_eq x h1
  rw [hfg.neckGlue_eq_right (by linarith), k.left_inv (by rwa [h.right.source_eq])]

/-- **Glued functions are smooth.** -/
theorem contMDiff_neckGlue [NormedAddCommGroup V] [NormedSpace ℝ V] (hT : 1 ≤ T)
    (hfg : AgreeOnNeck i k σ f g) (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) (hg : ContMDiff I 𝓘(ℝ, V) ∞ g) :
    ContMDiff I 𝓘(ℝ, V) ∞ (neckGlue i k σ f g) := by
  have hσ := h.time.contMDiff.continuous
  intro y
  rcases lt_or_ge (σ y) 1 with hy | hy
  · have h1 : y ∈ i.target := by
      rw [h.left.target_eq]
      show σ y < T
      linarith
    refine (hf.contMDiffAt.comp y (h.left.identification.contMDiffOn_symm.contMDiffAt
      (i.open_target.mem_nhds h1))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt hσ continuous_const).mem_nhds hy] with z hz
    exact hfg.neckGlue_eq_left hz
  · have h1 : y ∈ k.target := by
      rw [h.right.target_eq]
      show -σ y < T
      linarith
    refine (hg.contMDiffAt.comp y (h.right.identification.contMDiffOn_symm.contMDiffAt
      (k.open_target.mem_nhds h1))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const hσ).mem_nhds (show -1 < σ y by linarith)] with z hz
    exact hfg.neckGlue_eq_right hz

/-- **Glued connections.** -/
theorem isConnection_neckGlue {q : G → ℍ[ℝ]} {A : ι → L → ℍ[ℝ]} {B : ι → R → ℍ[ℝ]} (hT : 1 ≤ T)
    (hAB : ∀ j, AgreeOnNeck i k σ (A j) (B j)) (hA : IsConnection I q A) (hB : IsConnection I q B) :
    IsConnection I q fun j => neckGlue i k σ (A j) (B j) := by
  refine fun j => ⟨h.contMDiff_neckGlue hT (hAB j) (hA j).1 (hB j).1, fun y => ?_, fun g y => ?_⟩
  · show (neckGlue i k σ (A j) (B j) y).re = 0
    rw [neckGlue]
    split_ifs
    · exact (hA j).2.1 _
    · exact (hB j).2.1 _
  · simp only [neckGlue, h.time.smul]
    split_ifs with h1
    · rw [h.left.symm_smul h.time_left g (by linarith), (hA j).2.2]
    · rw [h.right.symm_smul h.time_right g (by linarith), (hB j).2.2]

end IsLongNeck

end FurtherProofs.PropertyP
