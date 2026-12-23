/-
Sheets in a covering by square roots.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Coordinates
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Cover

/-!
# Sheets in a covering by square roots

Coordinates of an open part of a manifold `W` by the points of a sheet lift to the covering on which
given functions have square roots, when the functions have square roots in the coordinates.

## Main results

* `FurtherProofs.PropertyP.RootData.exists_isSheet`
-/

open scoped ContDiff Manifold Topology
open Set Function Filter

noncomputable section

namespace FurtherProofs.PropertyP.RootData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] {ι : Type*} [Finite ι] {a : RootData ι W}

/-- A continuous map to the covering over a local diffeomorphism is one. -/
theorem isLocalDiffeomorphAt_of_proj {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {P : Type*}
    [TopologicalSpace P] [ChartedSpace H' P] {p : P → a.Cover} {x : P} (hp : ContinuousAt p x)
    (h : IsLocalDiffeomorphAt J I ∞ (fun x => a.proj (p x)) x) :
    IsLocalDiffeomorphAt J I ∞ p x := by
  have hl := isLocalDiffeomorph_proj I ∞ (p x)
  refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
    (h.comp I a.Cover (hl.localInverse_isLocalDiffeomorphAt)) ?_
  exact hp.eventually hl.localInverse_eventuallyEq_left

/-- **Lifts of sheets.** -/
theorem exists_isSheet {B : ℝ × ℂ → W}
    (hB : ∀ x ∈ sheet, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) I ∞ B x)
    (hB1 : ∀ x ∈ sheet, ∀ y ∈ sheet, B x = B y ↔ ∃ m n k : ℤ, y = x + latticeVector m n k)
    {r : ι → ℝ × ℂ → ℂ} (hr : ∀ i, ContinuousOn (r i) sheet)
    (hra : ∀ i, ∀ x ∈ sheet, r i x ^ 2 = a.toFun i (B x)) {d : Fin 3 → ι → ℤˣ}
    (h0 : ∀ i, ∀ x ∈ sheet, r i (x + (1, 0)) = (d 0 i : ℤ) * r i x)
    (h1 : ∀ i, ∀ x ∈ sheet, r i (x + (0, 1)) = (d 1 i : ℤ) * r i x)
    (h2 : ∀ i, ∀ x ∈ sheet, r i (x + (0, Complex.I)) = (d 2 i : ℤ) * r i x) :
    ∃ p : ℝ × ℂ → a.Cover, IsSheet I d p ∧ (∀ x ∈ sheet, a.proj (p x) = B x) ∧
      ∀ i, ∀ x ∈ sheet, a.root i (p x) = r i x := by
  classical
  let p₀ : sheet → a.Cover := fun x => ⟨(B x, fun i => r i x), fun i => hra i x x.2⟩
  let p : ℝ × ℂ → a.Cover := fun x =>
    if hx : x ∈ sheet then p₀ ⟨x, hx⟩ else
      p₀ ⟨(0, sheetCenter), cross_subset_sheet (center_mem_cross 0)⟩
  have hp : ∀ x (hx : x ∈ sheet), p x = p₀ ⟨x, hx⟩ := fun x hx => dif_pos hx
  have hp1 : ∀ x ∈ sheet, a.proj (p x) = B x := fun x hx => congrArg a.proj (hp x hx)
  have hp2 : ∀ i, ∀ x ∈ sheet, a.root i (p x) = r i x := fun i x hx =>
    congrArg (a.root i) (hp x hx)
  have hs : ∀ x ∈ sheet, ∀ᶠ y in 𝓝 x, y ∈ sheet := fun x hx => isOpen_sheet.mem_nhds hx
  have hc : ∀ x ∈ sheet, ContinuousAt p x := fun x hx => by
    have h3 : ContinuousAt (fun x => (B x, fun i => r i x)) x :=
      (hB x hx).contMDiffAt.continuousAt.prodMk
        (continuousAt_pi.2 fun i => (hr i).continuousAt (hs x hx))
    refine isClosedEmbedding_val.isInducing.continuousAt_iff.2 (h3.congr ?_)
    filter_upwards [hs x hx] with y hy
    exact congrArg Subtype.val (hp y hy).symm
  have key : ∀ (τ : ℝ × ℂ) (g : ι → ℤˣ), (∀ x ∈ sheet, x + τ ∈ sheet) →
      (∀ x ∈ sheet, B (x + τ) = B x) → (∀ i, ∀ x ∈ sheet, r i (x + τ) = (g i : ℤ) * r i x) →
      ∀ x ∈ sheet, p (x + τ) = g • p x := fun τ g hτ hBτ hrτ x hx =>
    Cover.ext (by rw [hp1 _ (hτ x hx), proj_smul, hp1 x hx, hBτ x hx]) fun i => by
      rw [hp2 i _ (hτ x hx), root_smul, hp2 i x hx, hrτ i x hx]
  refine ⟨p, ⟨fun x hx => ?_, key _ _ (fun _ => add_time_mem_sheet.2) (fun x hx => ?_) h0,
    key _ _ (fun _ => add_one_mem_sheet.2) (fun x hx => ?_) h1,
    key _ _ (fun _ => add_I_mem_sheet.2) (fun x hx => ?_) h2, fun g x y hx hy h => ?_⟩, hp1, hp2⟩
  · refine isLocalDiffeomorphAt_of_proj (hc x hx)
      (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hB x hx) ?_)
    exact (hs x hx).mono fun y hy => (hp1 y hy).symm
  · exact ((hB1 x hx _ (add_time_mem_sheet.2 hx)).2
      ⟨1, 0, 0, by simp [latticeVector, Complex.ext_iff]⟩).symm
  · exact ((hB1 x hx _ (add_one_mem_sheet.2 hx)).2
      ⟨0, 1, 0, by simp [latticeVector, Complex.ext_iff]⟩).symm
  · exact ((hB1 x hx _ (add_I_mem_sheet.2 hx)).2
      ⟨0, 0, 1, by simp [latticeVector, Complex.ext_iff]⟩).symm
  · refine (hB1 x hx y hy).1 ?_
    rw [← hp1 x hx, ← hp1 y hy, ← h, proj_smul]

end FurtherProofs.PropertyP.RootData
