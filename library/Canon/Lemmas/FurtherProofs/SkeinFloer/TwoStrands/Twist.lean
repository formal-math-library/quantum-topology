/-
Two strands turning around each other in a thickened torus, resolved at their two crossings.
-/
import Canon.Lemmas.FurtherProofs.SkeinFloer.TwoStrands.Moves
import Canon.Lemmas.FurtherProofs.SkeinFloer.TwoStrands.Resolution
import Canon.Lemmas.FurtherProofs.SkeinFloer.TwoStrands.Smoothed
import Canon.Lemmas.FurtherProofs.SkeinFloer.TwoStrands.Thin

/-!
# Resolving two turning strands

Let a framed link in an oriented three-manifold cross a thickened torus in two vertical strands,
and let the two strands turn around each other once in the first direction of the torus.  This
produces two crossings.  When both are resolved, three of the four terms miss one of the tori, and
the fourth term is the framed link with the vertical strands, with the coefficient `A²`.

## Main results

* `FurtherProofs.SkeinFloer.exists_sub_smul_mem_splitSpan`: the turning strands are `A²` times
  the vertical strands modulo framed links which miss one of the tori, up to a power of `-A³`.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.SkeinFloer

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **Resolving two turning strands.**  Let `L` be a framed link which crosses a thickened torus in
two vertical strands, and `T` a framed link with the same core points outside the slab whose strands
turn around each other once.  Then `[T]` is `A²` times a power of `-A³` times `[L]`, modulo the
framed links which miss one of the tori. -/
theorem exists_sub_smul_mem_splitSpan [T2Space M] {o : Manifold.Orientation I M}
    (hE : Module.finrank ℝ E = 3) (R : Type*) [CommRing R] (A : Rˣ)
    {π : EuclideanSpace ℝ (Fin 3) → M} (hπ : IsLatticeCover I π gridLattice)
    (ho : (Manifold.Orientation.euclidean 3).Preserves o π) {S : Set M} {n : ℕ}
    {c : Fin n → ℝ → M} {i₁ i₂ : Fin n} {t₁ v₁ t₂ v₂ : ℝ}
    (h : IsStrandPair I π S c i₁ i₂ t₁ v₁ t₂ v₂ (fun _ => (0, 0)) fun _ => (1 / 2, 1 / 2))
    {L T : FramedLink I M}
    (hL : HasCoreSet L (pairSet π S (fun _ => (0, 0)) fun _ => (1 / 2, 1 / 2)))
    (hT : HasCoreSet T (pairSet π S (fun z => (turn z, dent z))
      fun z => (1 / 2 - turn z, 1 / 2 - dent z))) :
    ∃ k : ℤ, SkeinModule.mk o R A T -
      ((A ^ 2 * (-(A ^ 3)) ^ k : Rˣ) : R) • SkeinModule.mk o R A L ∈ splitSpan o R A π := by
  obtain ⟨c', h'⟩ := h.exists_turn hπ (r := 1) (by norm_num)
  simp only [one_mul] at h'
  obtain ⟨b, hb, hbc⟩ := h'.core.exists_isBandFamily hE
  -- the two crossings
  have h₁ := h'.isCrossing hπ (x₀ := 1 / 4) (z₀ := -(1 / 4)) (by norm_num [abs_of_pos])
    (fun z hz => ⟨0, 0, by
      obtain ⟨h1, h2⟩ := abs_le.1 hz
      rw [sub_neg_eq_add] at hz ⊢
      rw [turn_of_le (abs_le.2 ⟨by linarith, by linarith⟩), dent_of_near_neg hz]
      ext <;> simp
      ring⟩)
    (fun z hz => ⟨0, 0, by
      obtain ⟨h1, h2⟩ := abs_le.1 hz
      rw [sub_neg_eq_add] at hz ⊢
      rw [turn_of_le (abs_le.2 ⟨by linarith, by linarith⟩), dent_of_near_neg hz]
      ext <;> simp
      ring⟩)
  have h₂ := h'.isCrossing hπ (x₀ := 3 / 4) (z₀ := 1 / 4) (by norm_num [abs_of_pos])
    (fun z hz => ⟨0, 0, by
      obtain ⟨h1, h2⟩ := abs_le.1 hz
      rw [turn_of_le (abs_le.2 ⟨by linarith, by linarith⟩), dent_of_near hz]
      ext <;> simp
      ring⟩)
    (fun z hz => ⟨-1, 0, by
      obtain ⟨h1, h2⟩ := abs_le.1 hz
      rw [turn_of_le (abs_le.2 ⟨by linarith, by linarith⟩), dent_of_near hz]
      ext <;> simp <;> ring⟩)
  obtain ⟨L₀₀, L₀₁, L₁, h₀₀, h₀₁, h₁₁, hres⟩ := exists_two_smoothings
    (contMDiff_comp_crossChart hπ _ _) (injective_comp_crossChart hπ _ _)
    (preserves_comp_crossChart hπ ho _ _) (contMDiff_comp_crossChart hπ _ _)
    (injective_comp_crossChart hπ _ _) (preserves_comp_crossChart hπ ho _ _)
    (disjoint_crossChart hπ (by norm_num [abs_of_neg])) R A h₁ h₂ hb hbc
    (L := ⟨_, n, b, hb, rfl⟩) rfl
  rw [h'.setOf_eq hπ] at h₀₀ h₀₁ h₁₁
  rw [smoothed_smoothed_pairSet hπ] at h₀₀
  obtain ⟨k, hk⟩ := exists_zpow_smul_mk_eq_sway h hπ o hE R A hL h₀₀
  obtain ⟨l, hl⟩ := exists_zpow_smul_mk_eq_of_hasCoreSet o hE R A (L := ⟨_, n, b, hb, rfl⟩)
    ⟨n, b, hb, rfl, fun x => by simp only [hbc]; exact h'.exists_eq_iff hπ x⟩ hT
  have hs₁ := mk_mem_splitSpan_of_hasCoreSet o R A hπ h₁₁ fun p hp => notMem_smoothed_infty hπ S hp
  have hs₂ := mk_mem_splitSpan_of_hasCoreSet o R A hπ h₀₁ fun p hp =>
    notMem_smoothed_zero_infty hπ S hp
  refine ⟨l + k, ?_⟩
  have hcomb := Submodule.smul_mem _ (((-(A ^ 3)) ^ l : Rˣ) : R)
    (Submodule.add_mem _ hs₂ (Submodule.smul_mem _ ((A⁻¹ : Rˣ) : R) hs₁))
  convert hcomb using 1
  rw [hl, hres, hk, zpow_add]
  push_cast
  module

end FurtherProofs.SkeinFloer
