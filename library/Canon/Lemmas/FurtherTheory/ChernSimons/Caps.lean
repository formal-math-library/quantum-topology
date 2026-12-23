/-
Low-dimensional cycles of the universal total space bound.
-/
import Canon.Lemmas.FurtherTheory.ChernSimons.TotalSpace
import Canon.Lemmas.FurtherTheory.ChernSimons.TwoCycles
import Canon.Lemmas.Geometry.Manifold.ChainHomotopy

/-!
# Cycles of the universal total space

The total space of a universal bundle with connection is not empty, simply connected and without
second homology: images of one-cycles and all two-cycles bound.

## Main results

* `ChernSimons.UniversalData.nonempty_total`
* `ChernSimons.UniversalData.exists_chainBoundary_eq_push_one`
* `ChernSimons.UniversalData.exists_chainBoundary_eq_two`
-/

open Bundle MulOpposite Manifold
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.UniversalData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} (D : UniversalData I G ξ lam)

/-- The universal total space is not empty. -/
theorem nonempty_total : Nonempty D.bundle.E := by
  let M := EuclideanSpace ℝ (Fin 0)
  let _ := PrincipalBundle.trivialChartedSpace (HB := M) (H := H) M G
  have := PrincipalBundle.isManifold_trivial (𝓡 0) I M G
  have hP := PrincipalBundle.isSmooth_trivial (𝓡 0) I M G
  have hτ : ContMDiff ((𝓡 0).prod I) I ∞ fun p : (PrincipalBundle.trivial M G).E =>
      (show M × G from p).2 := contMDiff_snd
  obtain ⟨F, -⟩ := D.exists_connectionMap (𝓡 0)
    (show Module.finrank ℝ (EuclideanSpace ℝ (Fin 0)) ≤ 4 by simp) ((𝓡 0).prod I) _ hP _
    (PrincipalBundle.isConnection_trivializationForm hP hτ fun g p => rfl)
  exact ⟨F (show M × G from (0, 1))⟩

/-- The universal total space has smooth extensions. -/
theorem hasSmoothExtensions : HasSmoothExtensions D.IP D.bundle.E :=
  fun _ _ _ _ hX _ _ hW hK hKW _ hg => D.exists_extension hX hW hK hKW hg

/-- Two-cycles of the universal total space bound. -/
theorem exists_chainBoundary_eq_two {c : SmoothSimplex D.IP D.bundle.E 2 →₀ ℤ}
    (hc : chainBoundary 1 c = 0) :
    ∃ e : SmoothSimplex D.IP D.bundle.E 3 →₀ ℤ, chainBoundary 2 e = c := by
  rcases isEmpty_or_nonempty D.bundle.E with hE | ⟨⟨e₀⟩⟩
  · exact ⟨0, by rw [smoothChain_eq_zero c, map_zero]⟩
  · exact Manifold.exists_chainBoundary_eq_two D.hasSmoothExtensions e₀ hc

variable {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace HM M]
  [IsManifold IM ∞ M]

/-- The image of a one-cycle of a manifold of dimension at most three bounds. -/
theorem exists_chainBoundary_eq_push_one (hdim : Module.finrank ℝ EM ≤ 3) {g : M → D.bundle.E}
    (hg : ContMDiff IM D.IP ∞ g) {z : SmoothSimplex IM M 1 →₀ ℤ} (hz : chainBoundary 0 z = 0) :
    ∃ d : SmoothSimplex D.IP D.bundle.E 2 →₀ ℤ, chainBoundary 1 d = pushChain hg 1 z := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨m₀⟩⟩
  · exact ⟨0, by rw [smoothChain_eq_zero z, map_zero, map_zero]⟩
  obtain ⟨K, hK, hK0, hK1⟩ := D.exists_nullHomotopy hdim hg (g m₀)
  have h := chainBoundary_pushChain_crossOne_one hK z
  rw [hz, map_zero, map_zero, add_zero, pushChain_congr _ hg hK0 1 z,
    pushChain_congr _ contMDiff_const hK1 1 z] at h
  have hc : ∀ x : SmoothSimplex IM M 1 →₀ ℤ, ∃ n : ℤ,
      pushChain (f := fun _ : M => g m₀) (J := D.IP) contMDiff_const 1 x =
        chainBoundary 1 (Finsupp.single (SmoothSimplex.const D.IP D.bundle.E 2 (g m₀)) n) :=
    fun x => by
      induction x using Finsupp.induction_linear with
      | zero => exact ⟨0, by simp⟩
      | add a b ha hb =>
        obtain ⟨m, hm⟩ := ha
        obtain ⟨n, hn⟩ := hb
        exact ⟨m + n, by rw [map_add, hm, hn, Finsupp.single_add, map_add]⟩
      | single σ n =>
        refine ⟨n, ?_⟩
        rw [pushChain_single, ← mul_one n, ← smul_eq_mul, ← Finsupp.smul_single,
          ← Finsupp.smul_single, map_smul, chainBoundary_single, Fin.sum_univ_three]
        refine congrArg (n • ·) ?_
        have hf : ∀ i : Fin 3, (SmoothSimplex.const D.IP D.bundle.E 2 (g m₀)).comap i.succAbove =
            σ.map (f := fun _ : M => g m₀) (J := D.IP) contMDiff_const := fun i => rfl
        rw [hf, hf, hf]
        simp
  obtain ⟨n, hn⟩ := hc z
  refine ⟨Finsupp.single (SmoothSimplex.const D.IP D.bundle.E 2 (g m₀)) n -
    pushChain hK 2 (crossOne 1 (Finsupp.single SmoothSimplex.unitPath 1) z), ?_⟩
  rw [map_sub, h, ← hn, sub_sub_cancel]

end ChernSimons.UniversalData
