/-
Parts of a filling away from the tip of a fold.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Fold.Box
import Canon.Lemmas.Lasagna.TwoHandle.Fold.Transport

/-!
# Away from the tip of a fold

A filling whose surface is part of that of a filling with a fold box, without the tip of the fold,
is transverse to all the discs over the line of the box; so if its balls miss those between two
heights, it has the same values for cocores at these heights.

## Main results

* `Lasagna.HandleChart.IsFoldBox.hasValue_shift_iff_of_notMem`: equal values.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set

noncomputable section

namespace Lasagna

universe v w

variable {R : Type w} [CommRing R] {N : ℕ} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L} {W : Type}
  [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W} {g : EuclideanSpace ℝ (Fin 4) → W}
  {η : Fin m → ℂ × ℂ → W}

namespace HandleChart

variable {H : HandleChart o g η T} {ι ι' : Type} [Finite ι] [Fintype ι'] [LinearOrder ι']
  {Ls : ι → SphereLink} {Ls' : ι' → SphereLink}
  {F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls}
  {F' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls'} {i : Fin m}
  {A : Theory.{v} R N} {d : ι' → ℤ × ℤ} {v : ∀ j, A.space (Ls' j) (d j)}
  {P P' : Fin m → ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ} {hP : ∀ j w, 1 ≤ ‖w‖ → P j w = w}
  {hP' : ∀ j w, 1 ≤ ‖w‖ → P' j w = w}

/-- **Values away from the tip.**  A filling whose surface is part of that of a filling with a
fold box, without the tip, and whose balls miss the discs between two heights has the same values
for cocores at these heights. -/
theorem IsFoldBox.hasValue_shift_iff_of_notMem {pos : ℝ → ℂ} {r R' : ℝ}
    {K : FoldModel.Space → ℂ × ℂ} (h : H.IsFoldBox i F pos r R' K)
    (hg : IsOpen (g '' ball (0 : EuclideanSpace ℝ (Fin 4)) 1)) {c₀ c₁ : ℝ} (hc₀ : |c₀| ≤ R')
    (hc₁ : |c₁| ≤ R') (hfr : F'.surface.frames ⊆ F.surface.frames)
    (htip : H i (K (EuclideanSpace.single 0 (13 / 5))) ∉ F'.surface.carrier)
    (hball : ∀ c ∈ uIcc c₀ c₁, ∀ z : ℂ, ‖z‖ < 1 → ∀ j, H i (pos c, z) ∉ (F'.ball j).image)
    (hi : P i 0 = pos c₀) (hi' : P' i 0 = pos c₁) (hne : ∀ j ≠ i, P' j 0 = P j 0)
    (x : ⨁ α : Fin m → ℤ, CabledHomology A T α) :
    (H.shift P hP).HasValue A F' d v x ↔ (H.shift P' hP').HasValue A F' d v x := by
  have hseg : segment ℝ (pos c₀) (pos c₁) ⊆ pos '' uIcc c₀ c₁ := by
    rintro y ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨a * c₀ + b * c₁,
      segment_eq_uIcc c₀ c₁ ▸ ⟨a, b, ha, hb, hab, by simp [smul_eq_mul]⟩, ?_⟩
    rw [h.affine, h.affine c₀, h.affine c₁, Complex.real_smul, Complex.real_smul]
    have hab' : (a : ℂ) + b = 1 := by exact_mod_cast hab
    push_cast
    linear_combination (-(pos 0)) * hab'
  have htr : ∀ w ∈ segment ℝ (pos c₀) (pos c₁), H.TransverseAt i w F'.surface.frames := by
    intro w hw Q hQ z hz e
    obtain ⟨c, hc, rfl⟩ := hseg hw
    have hcR : |c| ≤ R' := abs_le.2 ⟨by
      rcases le_total c₀ c₁ with hle | hle
      · rw [uIcc_of_le hle] at hc; linarith [(abs_le.1 hc₀).1, hc.1]
      · rw [uIcc_of_ge hle] at hc; linarith [(abs_le.1 hc₁).1, hc.1], by
      rcases le_total c₀ c₁ with hle | hle
      · rw [uIcc_of_le hle] at hc; linarith [(abs_le.1 hc₁).2, hc.2]
      · rw [uIcc_of_ge hle] at hc; linarith [(abs_le.1 hc₀).2, hc.2]⟩
    by_cases hcc : c = 13 / 5
    · subst hcc
      refine h.transversePoint z hz (fun e' => htip ?_) Q (hfr hQ) e
      rw [← e', ← e]
      exact (F'.surface.proj_mem_carrier_of_mem_frames hQ).1
    · exact h.transverseAt c hcR hcc Q (hfr hQ) z hz e
  have hb : ∀ j, ∀ y ∈ segment ℝ (pos c₀) (pos c₁) ×ˢ ball (0 : ℂ) 1,
      H i y ∉ (F'.ball j).image := by
    rintro j ⟨w, z⟩ ⟨hw, hz⟩
    obtain ⟨c, hc, rfl⟩ := hseg hw
    exact hball c hc z (mem_ball_zero_iff.1 hz) j
  constructor <;> intro hv
  · exact hv.transport hg hi hi' hne htr hb
  · refine hv.transport hg hi' hi (fun j hj => (hne j hj).symm) (fun w hw => htr w ?_)
      fun j y hy => hb j y ⟨?_, hy.2⟩
    · rwa [segment_symm]
    · rw [segment_symm]; exact hy.1

end HandleChart

end Lasagna

end
