/-
Ends of framed manifolds which are invariant under translations of the time.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.Manifold.FrameIdentification
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductShift
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductTime

/-!
# Ends with translations

On the ends of a framed manifold the translations of the time may be identifications of the frame.
This holds for torus ends and for product ends.  Then the structure functions of the frame are
bounded, since every point far out is the translate of a point in a compact piece of the ends.

## Main definition

* `FurtherProofs.PropertyP.HasTranslations e τ`: the translations.

## Main results

* `FurtherProofs.PropertyP.HasTranslations.exists_structureFunction_le`: the bound.
* `FurtherProofs.PropertyP.IsProductEnd.hasTranslations`: the two kinds of ends.
-/

open scoped Manifold ContDiff
open Set Manifold

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  NormedSpace.toModule DivisionSemiring.toSemiring NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
  SeminormedAddCommGroup.toIsTopologicalAddGroup
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Where `τ` is positive the translations of the time `τ` are identifications of the frame. -/
def HasTranslations {ι : Type*} (e : ι → (x : M) → TangentSpace I x) (τ : M → ℝ) : Prop :=
  ∀ s : ℝ, 0 ≤ s → ∃ σ : OpenPartialHomeomorph M M, IsFrameIdentification e e σ ∧
    (∀ x, 0 < τ x → x ∈ σ.source ∧ τ (σ x) = τ x + s) ∧ ∀ x, s < τ x → ∃ z, 0 < τ z ∧ σ z = x

/-- **The structure functions of the frame are bounded** on manifolds whose ends have
translations. -/
theorem HasTranslations.exists_structureFunction_le [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x} {τ : M → ℝ}
    (h : HasTranslations e τ) (he : IsLocalFrameOn I E ∞ e univ) (hc : IsCompact {x | τ x ≤ 1}) :
    ∃ N, ∀ x i j k, |structureFunction he i j k x| ≤ N := by
  have h1 (i j k : ι) : ∃ N, ∀ x, |structureFunction he i j k x| ≤ N := by
    obtain ⟨N, hN⟩ := hc.exists_bound_of_continuousOn
      (contMDiff_structureFunction he i j k).continuous.continuousOn
    refine ⟨N, fun x => ?_⟩
    rcases le_or_gt (τ x) 1 with hx | hx
    · exact hN x hx
    obtain ⟨σ, hσ, hσs, hσt⟩ := h (τ x - 1) (by linarith)
    obtain ⟨z, hz, hzx⟩ := hσt x (by linarith)
    rw [← hzx, ← hσ.structureFunction_eq (he' := he) (hσs z hz).1]
    refine hN z ?_
    have h2 := (hσs z hz).2
    rw [hzx] at h2
    exact (by linarith : τ z ≤ 1)
  choose N hN using h1
  obtain ⟨B, hB⟩ := (finite_range fun p : ι × ι × ι => N p.1 p.2.1 p.2.2).bddAbove
  exact ⟨B, fun x i j k => (hN i j k x).trans (hB ⟨(i, j, k), rfl⟩)⟩

variable {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ} {G : Type*} [Group G] [MulAction G M]

/-- **Product ends have translations.** -/
theorem IsProductEnd.hasTranslations {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H' N] [MulAction G N]
    {f : Fin 3 → (y : N) → TangentSpace J y} {R : N → Matrix (Fin 4) (Fin 4) ℝ}
    {j : OpenPartialHomeomorph (ℝ × N) M} (h : IsProductEnd G f e τ R j) :
    HasTranslations e τ := fun s hs => by
  obtain ⟨σ, hσ, hσs, hσj⟩ := h.exists_translation s
  refine ⟨σ, hσ, fun x hx => ⟨(hσs x).2 ⟨hx, by linarith⟩, ?_⟩, fun x hx => ?_⟩
  · obtain ⟨y, hy⟩ := h.exists_eq hx
    have h1 := hσj (τ x, y) hx (by linarith)
    rw [hy] at h1
    rw [h1, h.height _ (by linarith)]
  · obtain ⟨y, hy⟩ := h.exists_eq (hs.trans_lt hx)
    refine ⟨j (τ x - s, y), ?_, ?_⟩
    · rw [h.height _ (by linarith)]
      linarith
    · rw [hσj (τ x - s, y) (by linarith) (by linarith), sub_add_cancel, hy]

end FurtherProofs.PropertyP
