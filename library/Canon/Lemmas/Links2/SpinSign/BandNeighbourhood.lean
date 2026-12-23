/-
A band in an oriented 3-manifold has a parallelizable neighbourhood.
-/
import Canon.Lemmas.Links2.SpinSign.Neighbourhood
import Canon.Lemmas.Links2.SpinSign.StripFrames
import Canon.Lemmas.Skein.BandAnnulus

/-!
# Parallelizable neighbourhoods of bands

A band in an oriented 3-manifold is a strip whose ends are glued.  Frames over the strip which agree
at the two ends give a parallelization of a neighbourhood of the band.

## Main result

* `Published2.Links.FrameSign.exists_opens_band`
-/

open Module Set TopologicalSpace Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Links.FrameSign

open Skein.FrameSign

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

/-- **Parallelizable neighbourhoods of bands.**  A band in an oriented 3-manifold lies in a
connected open subset with a parallelization. -/
theorem exists_opens_band (o : Manifold.Orientation I M) (h : 3 = finrank ℝ E) {β : ℝ × ℝ → M}
    (hβ : Skein.IsBandFamily I fun _ : Fin 1 => β) :
    ∃ (V : Opens M) (τ : TangentBundle I V → Fin 3 → ℝ), (∀ s t, |t| ≤ 1 → β (s, t) ∈ V) ∧
      ConnectedSpace V ∧ IsParallelization I τ := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (h ▸ three_pos)
  have hper : ∀ s t, β (s + 1, t) = β (s, t) := hβ.2.1 0
  have ht : ∀ t : unitInterval, |2 * (t : ℝ) - 1| ≤ 1 := fun t =>
    abs_le.2 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  -- frames over the strip which agree at its ends
  let Λ : C(unitInterval × unitInterval, M) :=
    ⟨fun z => β (z.1, 2 * z.2 - 1), (hβ.1 0).continuous.comp (by fun_prop)⟩
  obtain ⟨p, hp⟩ := OrientedFrameBundle.exists_proj_eq o (h ▸ three_pos) (Λ (0, 0))
  obtain ⟨e, -, he⟩ :=
    OrientedFrameBundle.exists_lift o (Λ.comp ⟨fun t => (0, t), by fun_prop⟩) p hp
  have hΛ : ∀ t, Λ (1, t) = Λ (0, t) := fun t => by simpa [Λ] using hper 0 (2 * t - 1)
  obtain ⟨S, hS, hS0, hS1⟩ := exists_frames_of_sides Λ e e he fun t => (he t).trans (hΛ t).symm
  have hpS : OrientedFrameBundle.proj ∘ S = Λ := funext hS
  have hinj : InjOn OrientedFrameBundle.proj (range S) := by
    rintro _ ⟨⟨a, t⟩, rfl⟩ _ ⟨⟨b, u⟩, rfl⟩ hab
    rw [hS, hS] at hab
    obtain ⟨-, h2, k, hk⟩ := hβ.2.2.2.1 0 0 _ _ _ _ (ht t) (ht u) hab
    obtain rfl : t = u := Subtype.ext (by linarith)
    have hS01 : S (0, t) = S (1, t) := (hS0 t).trans (hS1 t).symm
    rcases lt_trichotomy k 0 with h0 | rfl | h0
    · have h1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h0
      obtain rfl : a = 1 := Subtype.ext (le_antisymm a.2.2 (by simp; linarith [b.2.1]))
      obtain rfl : b = 0 := Subtype.ext (le_antisymm (by simp at hk ⊢; linarith) b.2.1)
      exact hS01.symm
    · obtain rfl : b = a := Subtype.ext (hk.trans (by simp))
      rfl
    · have h1 : (1 : ℝ) ≤ k := by exact_mod_cast h0
      obtain rfl : a = 0 := Subtype.ext (le_antisymm (by simp; linarith [b.2.2]) a.2.1)
      obtain rfl : b = 1 := Subtype.ext (le_antisymm b.2.2 (by simp at hk ⊢; linarith))
      exact hS01
  obtain ⟨V, τ, hV, hc, hτ⟩ := exists_opens_isParallelization h (isCompact_range S.continuous) hinj
    (by
      rw [← range_comp, hpS]
      exact isConnected_range Λ.continuous) (by
      rw [← range_comp, hpS]
      rintro _ ⟨z, rfl⟩
      exact hβ.2.2.2.2 0 _ _ (ht z.2))
  refine ⟨V, τ, fun s t hst => ?_, hc, hτ⟩
  rw [← range_comp, hpS] at hV
  rw [abs_le] at hst
  refine hV ⟨(⟨Int.fract s, Int.fract_nonneg s, (Int.fract_lt_one s).le⟩,
    ⟨(t + 1) / 2, by linarith, by linarith⟩), ?_⟩
  have h1 := hβ.apply_add_int 0 (Int.fract s) t ⌊s⌋
  rw [Int.fract_add_floor] at h1
  rw [h1]
  exact congrArg (fun t => β (Int.fract s, t)) (by ring)

end Published2.Links.FrameSign
