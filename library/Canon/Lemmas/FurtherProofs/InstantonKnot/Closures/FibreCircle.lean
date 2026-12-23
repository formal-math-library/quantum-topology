/-
Connected regular fibres of maps from a closed surface to the circle.
-/
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.RegularLevelTopology
import Canon.Lemmas.FurtherProofs.PropertyP.Double.Fold
import Canon.Lemmas.Topology.LineOrCircle

/-!
# Connected fibres in surfaces

A connected regular fibre of a smooth map from a closed surface to the circle is a circle.

## Main results

* `InstantonKnot.nonempty_homeomorph_circle_of_fibre`
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Each point in the domain of a chart to the line lies in an open arc. -/
theorem exists_arc_of_mem_source {X : Type*} [TopologicalSpace X]
    (Φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 1))) {x : X} (hx : x ∈ Φ.source) :
    ∃ g : ℝ → X, IsOpenEmbedding g ∧ x ∈ range g := by
  obtain ⟨r, hr, hrT⟩ := Metric.isOpen_iff.1 Φ.open_target _ (Φ.map_source hx)
  let b := OpenPartialHomeomorph.univBall (Φ x) r
  have hb : (b.trans Φ.symm).source = univ := by
    refine eq_univ_of_forall fun t => ⟨by simp [b], hrT ?_⟩
    rw [← OpenPartialHomeomorph.univBall_target _ hr]
    exact b.map_source (by simp [b])
  let l : ℝ ≃ₜ EuclideanSpace ℝ (Fin 1) :=
    (Homeomorph.funUnique (Fin 1) ℝ).symm.trans (PiLp.homeomorph 2 fun _ : Fin 1 => ℝ).symm
  refine ⟨b.trans Φ.symm ∘ l, ((b.trans Φ.symm).isOpenEmbedding hb).comp l.isOpenEmbedding,
    l.symm 0, ?_⟩
  simp [b, Φ.left_inv hx]

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [T2Space S] {e : S → ℂ}

/-- **Connected regular fibres are circles.** -/
theorem nonempty_homeomorph_circle_of_fibre (he : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ e)
    (hn : ∀ p, ‖e p‖ = 1) (hr : ∀ p, e p = 1 → mfderiv (𝓡 2) 𝓘(ℝ, ℂ) e p ≠ 0)
    (hc : IsConnected {p | e p = 1}) : Nonempty ({p | e p = 1} ≃ₜ Circle) := by
  -- the fibre is the zero set of the imaginary part where the real part is positive
  let U : TopologicalSpace.Opens S :=
    ⟨{p | 0 < (e p).re}, isOpen_lt continuous_const (Complex.continuous_re.comp he.continuous)⟩
  have h1 : ∀ p, (0 < (e p).re ∧ (e p).im = 0) ↔ e p = 1 := fun p => by
    refine ⟨fun h => Complex.ext ?_ h.2, fun h => by simp [h]⟩
    have h2 := hn p
    rwa [Complex.norm_def, Complex.normSq_apply, h.2, mul_zero, add_zero,
      Real.sqrt_mul_self h.1.le] at h2
  have hH : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ fun p : U => (e p).im :=
    Complex.imCLM.contDiff.contMDiff.comp (he.comp contMDiff_subtype_val)
  have hreg : ∀ p : U, (e p).im = 0 →
      mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun p : U => (e p).im) p ≠ 0 := fun p hp h0 => by
    have h3 : e p = 1 := (h1 p).1 ⟨p.2, hp⟩
    have h4 : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℂ) e p (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) e p) :=
      (he.mdifferentiableAt (by simp)).hasMFDerivAt
    refine hr p h3 (ContinuousLinearMap.ext fun v => Complex.ext ?_ ?_)
    · have h5 := PropertyP.re_conj_mul_eq_zero hn h4 v
      rwa [h3, map_one, one_mul] at h5
    · have h5 := ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp) :
        MDifferentiableAt (𝓡 2) (𝓡 2) (Subtype.val : U → S) p).hasMFDerivAt
      rw [Manifold.mfderiv_opens_subtype_val] at h5
      exact DFunLike.congr_fun
        ((Complex.imCLM.hasFDerivAt.hasMFDerivAt.comp p (h4.comp p h5)).mfderiv.symm.trans h0) v
  let k : {p | e p = 1} ≃ₜ {p : U | (e p).im = 0} :=
    { toFun := fun p => ⟨⟨p, ((h1 p).2 p.2).1⟩, ((h1 p).2 p.2).2⟩
      invFun := fun p => ⟨p.1.1, (h1 p.1.1).1 ⟨p.1.2, p.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) S
  have : CompactSpace {p | e p = 1} :=
    isCompact_iff_compactSpace.1 (isClosed_eq he.continuous continuous_const).isCompact
  have : ConnectedSpace {p | e p = 1} := isConnected_iff_connectedSpace.1 hc
  exact (OpenArc.nonempty_homeomorph_real_or_circle fun p =>
    have ⟨Φ, hΦ⟩ := Manifold.exists_chart_regularLevel hH hreg (k p)
    exists_arc_of_mem_source (k.toOpenPartialHomeomorph.trans Φ) ⟨trivial, hΦ⟩).resolve_left
      fun ⟨φ⟩ => not_compactSpace_iff.2 (inferInstanceAs (NoncompactSpace ℝ)) φ.compactSpace

end FurtherProofs.InstantonKnot
