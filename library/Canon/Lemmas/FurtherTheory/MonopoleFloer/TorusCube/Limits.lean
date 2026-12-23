/-
Limits of energies of paths of spinors on the flat three-torus.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Flow
import Canon.Lemmas.MonopoleFloer.FlatTorusFlow
import Canon.Lemmas.SeibergWitten.FrameForm

/-!
# Limits of energies

## Main result

* `TorusCube.tendsto_energy`: the energies `∫ ⟨φ, D φ⟩` of smoothly convergent spinors converge.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open MonopoleFloer Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten Filter

noncomputable section

namespace FurtherTheory.TorusCube

variable {l : Filter ℝ} [l.IsCountablyGenerated] {f : ℝ → FlatTorus 3 → ℍ[ℝ]}
  {g : FlatTorus 3 → ℍ[ℝ]}

/-- Pairings of uniformly convergent functions converge. -/
theorem tendsto_integral_inner {f' : ℝ → FlatTorus 3 → ℍ[ℝ]} {g' : FlatTorus 3 → ℍ[ℝ]}
    (hf : ∀ t, Continuous (f t)) (hf' : ∀ t, Continuous (f' t)) (hg : Continuous g)
    (hg' : Continuous g') (h : ∀ ε > 0, ∀ᶠ t in l, ∀ y, ‖f t y - g y‖ < ε)
    (h' : ∀ ε > 0, ∀ᶠ t in l, ∀ y, ‖f' t y - g' y‖ < ε) :
    Tendsto (fun t => ∫ y, ⟪f t y, f' t y⟫ ∂haar 3) l (𝓝 (∫ y, ⟪g y, g' y⟫ ∂haar 3)) := by
  obtain ⟨C, hC⟩ := exists_norm_le_of_continuous hg
  obtain ⟨C', hC'⟩ := exists_norm_le_of_continuous hg'
  have hp {x : ℝ → FlatTorus 3 → ℍ[ℝ]} {z : FlatTorus 3 → ℍ[ℝ]}
      (h : ∀ ε > 0, ∀ᶠ t in l, ∀ y, ‖x t y - z y‖ < ε) (y : FlatTorus 3) :
      Tendsto (fun t => x t y) l (𝓝 (z y)) :=
    Metric.tendsto_nhds.2 fun ε hε => (h ε hε).mono fun t ht => (dist_eq_norm _ _).trans_lt (ht y)
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (C + 1) * (C' + 1))
    (.of_forall fun t => ((hf t).inner (hf' t)).aestronglyMeasurable) ?_ (integrable_const _)
    (.of_forall fun y => (hp h y).inner (hp h' y))
  filter_upwards [h 1 one_pos, h' 1 one_pos] with t h1 h2
  refine .of_forall fun y => (norm_inner_le_norm _ _).trans ?_
  have h3 := (norm_le_norm_add_norm_sub' (f t y) (g y)).trans (add_le_add (hC y) (h1 y).le)
  have h4 := (norm_le_norm_add_norm_sub' (f' t y) (g' y)).trans (add_le_add (hC' y) (h2 y).le)
  exact mul_le_mul h3 h4 (norm_nonneg _) ((norm_nonneg _).trans h3)

omit [l.IsCountablyGenerated] in
/-- The Dirac operator is continuous along smoothly convergent spinors. -/
theorem eventually_norm_flatDirac_sub_lt (h : TendsSmoothly (torusFrame (d := 3)) l f g) :
    ∀ ε > 0, ∀ᶠ t in l, ∀ y, ‖flatDirac (f t) y - flatDirac g y‖ < ε := by
  intro ε hε
  have h1 : ∀ᶠ t in l, ∀ i, ∀ y,
      ‖frameDeriv torusFrame i (f t) y - frameDeriv torusFrame i g y‖ < ε / 4 :=
    eventually_all.2 fun i => h [i] (ε / 4) (by positivity)
  filter_upwards [h1] with t ht y
  have h2 : flatDirac (f t) y - flatDirac g y =
      -∑ i, imQ (Pi.single i 1) *
        (frameDeriv torusFrame i (f t) y - frameDeriv torusFrame i g y) := by
    simp only [flatDirac, mul_sub, Finset.sum_sub_distrib]
    abel
  rw [h2, norm_neg]
  refine (norm_sum_le _ _).trans_lt ?_
  have h3 (i : Fin 3) : ‖imQ (Pi.single i 1) *
      (frameDeriv torusFrame i (f t) y - frameDeriv torusFrame i g y)‖ ≤ ε / 4 := by
    rw [norm_mul, norm_imQ_single, one_mul]
    exact (ht i y).le
  calc ∑ i, ‖imQ (Pi.single i 1) *
      (frameDeriv torusFrame i (f t) y - frameDeriv torusFrame i g y)‖ ≤ ∑ _i : Fin 3, ε / 4 :=
        Finset.sum_le_sum fun i _ => h3 i
    _ < ε := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      linarith

/-- **Energies converge** along smoothly convergent spinors. -/
theorem tendsto_energy (h : TendsSmoothly (torusFrame (d := 3)) l f g)
    (hf : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (f t)) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g) :
    Tendsto (fun t => ∫ y, ⟪f t y, flatDirac (f t) y⟫ ∂haar 3) l
      (𝓝 (∫ y, ⟪g y, flatDirac g y⟫ ∂haar 3)) :=
  tendsto_integral_inner (fun t => (hf t).continuous)
    (fun t => (contMDiff_flatDirac (hf t)).continuous) hg.continuous
    (contMDiff_flatDirac hg).continuous (h []) (eventually_norm_flatDirac_sub_lt h)

end FurtherTheory.TorusCube
