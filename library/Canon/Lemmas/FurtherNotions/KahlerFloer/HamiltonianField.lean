/-
Hamiltonian fields of Kähler submanifolds extend to the ambient space.
-/
import Canon.Lemmas.Bordism.Higher.EmbeddedImage
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.FibreField
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.KahlerPhases

/-!
# Hamiltonian fields of Kähler submanifolds

The tangent spaces of a Kähler submanifold of a Hermitian space are complex subspaces, so a function
has one Hamiltonian vector at each of its points.  These vectors are the values of a smooth vector
field of the ambient space.

## Main results

* `FurtherNotions.KahlerFloer.eq_of_hamiltonian`: there is at most one Hamiltonian vector.
* `FurtherNotions.KahlerFloer.isSymplecticSubmanifold_range`: the submanifold is symplectic.
* `FurtherNotions.KahlerFloer.exists_hamiltonianField`: the field of the ambient space.
-/

open Set Function Topology Filter EmbeddedKahler SeidelSmith
open scoped ContDiff Manifold InnerProductSpace

noncomputable section

namespace FurtherNotions.KahlerFloer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {ι : M → E} (hι : IsKahlerEmbedding (d := d) ι)
include hι

/-- The tangent spaces of a Kähler submanifold are complex subspaces. -/
theorem I_smul_mem_tangent {y v : E} (hy : y ∈ range ι) (hv : v ∈ tangent (range ι) y) :
    Complex.I • v ∈ tangent (range ι) y := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  obtain ⟨p, rfl⟩ := hy
  obtain ⟨a, rfl⟩ := (mem_tangent_range_iff hι).1 hv
  exact (mem_tangent_range_iff hι).2 ⟨Complex.I • a, hι.2.2 p a⟩

/-- A tangent vector is determined by its products with the tangent vectors. -/
theorem eq_of_hamiltonian {y v v' : E} (hy : y ∈ range ι) (hv : v ∈ tangent (range ι) y)
    (hv' : v' ∈ tangent (range ι) y)
    (h : ∀ w ∈ tangent (range ι) y, symplecticForm v w = symplecticForm v' w) : v = v' := by
  rw [← sub_eq_zero]
  have h1 := h _ (I_smul_mem_tangent hι hy (sub_mem hv hv'))
  refine eq_zero_of_im_inner_I ?_
  rw [inner_sub_left, Complex.sub_im]
  exact sub_eq_zero.2 h1

/-- **Kähler submanifolds are symplectic submanifolds.** -/
theorem isSymplecticSubmanifold_range : IsSymplecticSubmanifold (range ι) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  exact ⟨inferInstance, ⟨_, HigherBord.isSubmanifold_range_of_isClosedEmbedding hι.1.contMDiff
    ⟨hι.1.isEmbedding, hι.2.1⟩ (injective_mfderiv_of_isKahlerEmbedding hι)⟩, fun y hy v hv h =>
      eq_of_hamiltonian hι hy hv (zero_mem _) fun w hw => by rw [h w hw]; simp [symplecticForm]⟩

/-- **The Hamiltonian field near a point** of the submanifold. -/
theorem exists_local_hamiltonianField {H : ℝ → E → ℝ} (hH : ContDiff ℝ ∞ (uncurry H)) (p₀ : M) :
    ∃ (U : Set E) (X : ℝ × E → E), IsOpen U ∧ ι p₀ ∈ U ∧ ContDiffOn ℝ ∞ X (univ ×ˢ U) ∧
      ∀ s, ∀ y ∈ U, y ∈ range ι → X (s, y) ∈ tangent (range ι) y ∧
        ∀ w ∈ tangent (range ι) y, symplecticForm (X (s, y)) w = fderiv ℝ (H s) y w := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  set e := extChartAt 𝓘(ℝ, Fin d → ℂ) p₀ with he
  have heo : IsOpen e.target := isOpen_extChartAt_target p₀
  have hes : p₀ ∈ e.source := mem_extChartAt_source p₀
  set c : (Fin d → ℂ) → E := ι ∘ e.symm with hc
  have hcs : ContDiffOn ℝ ∞ c e.target := (contDiffOn_comp_extChartAt_symm hι p₀).1
  let A : (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] E := fderiv ℝ c
  have hA : ContDiffOn ℝ ∞ A e.target := hcs.fderiv_of_isOpen heo (by simp)
  -- the form in the chart
  let B : (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ := fun a =>
    (imInner E).bilinearComp (A a) (A a)
  have hB : ContDiffOn ℝ ∞ B e.target := by
    refine contDiffOn_clm_apply.2 fun v => contDiffOn_clm_apply.2 fun w => ?_
    have h : ∀ v, ContDiffOn ℝ ∞ (fun a => A a v) e.target := fun v =>
      hA.clm_apply contDiffOn_const
    exact ((contDiffOn_const (c := imInner E)).clm_apply (h v)).clm_apply (h w)
  obtain ⟨ρ, W, hW, hpW, hρ, hρι⟩ := exists_chart_leftInverse hι.1.contMDiff
    (injective_mfderiv_of_isKahlerEmbedding hι) p₀
  replace hρι : ∀ᶠ p in 𝓝 p₀, ι p ∈ W ∧ ρ (ι p) = e p := hρι
  -- the derivative in the chart is injective near the point
  have hinj : ∀ᶠ p in 𝓝 p₀, Injective (A (e p)) := by
    have h1 : ∀ᶠ a in 𝓝 (e p₀), c a ∈ W ∧ ρ (c a) = a := by
      have h2 := (continuousAt_extChartAt_symm (I := 𝓘(ℝ, Fin d → ℂ)) p₀).eventually
        (by rw [← he, e.left_inv hes]; exact hρι)
      filter_upwards [h2, heo.mem_nhds (e.map_source hes)] with a ha hae
      exact ⟨ha.1, ha.2.trans (e.right_inv hae)⟩
    have h3 := (continuousAt_extChartAt (I := 𝓘(ℝ, Fin d → ℂ)) p₀).eventually
      (eventually_eventually_nhds.2 h1)
    filter_upwards [h3, (isOpen_extChartAt_source (I := 𝓘(ℝ, Fin d → ℂ)) p₀).mem_nhds hes]
      with p hp hps
    have hpt : e p ∈ e.target := e.map_source hps
    have h4 : HasFDerivAt c (A (e p)) (e p) :=
      ((hcs.contDiffAt (heo.mem_nhds hpt)).differentiableAt (by simp)).hasFDerivAt
    have h5 : HasFDerivAt ρ (fderiv ℝ ρ (c (e p))) (c (e p)) :=
      ((hρ.contDiffAt (hW.mem_nhds hp.self_of_nhds.1)).differentiableAt (by simp)).hasFDerivAt
    have h6 := (h5.comp (e p) h4).unique
      ((hasFDerivAt_id (e p)).congr_of_eventuallyEq (hp.mono fun a ha => ha.2))
    exact LeftInverse.injective (g := fderiv ℝ ρ (c (e p))) fun v =>
      congrArg (fun T : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => T v) h6
  -- its values are the tangent vectors
  have htan : ∀ p ∈ e.source, ∀ w ∈ tangent (range ι) (ι p), ∃ v, A (e p) v = w := by
    intro p hp w hw
    obtain ⟨v, rfl⟩ := (mem_tangent_range_iff hι).1 hw
    rw [differentialAt_eq_fderiv hι hp]
    exact ⟨_, rfl⟩
  have hmem : ∀ p ∈ e.source, ∀ v, A (e p) v ∈ tangent (range ι) (ι p) := by
    intro p hp v
    have h := fderiv_mem_tangent_range hι (e.map_source hp) v
    rwa [← he, e.left_inv hp] at h
  have hinv : ∀ p ∈ e.source, Injective (A (e p)) → (B (e p)).IsInvertible := by
    intro p hp hi
    have h1 : Injective (B (e p)) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      obtain ⟨w, hw⟩ := htan p hp _ (I_smul_mem_tangent hι ⟨p, rfl⟩ (hmem p hp v))
      have h2 : (⟪A (e p) v, A (e p) w⟫_ℂ).im = 0 :=
        congrArg (fun T : (Fin d → ℂ) →L[ℝ] ℝ => T w) hv
      rw [hw] at h2
      exact hi ((eq_zero_of_im_inner_I h2).trans (map_zero _).symm)
    have h2 : Module.finrank ℝ (Fin d → ℂ) = Module.finrank ℝ ((Fin d → ℂ) →L[ℝ] ℝ) := by
      rw [← Subspace.dual_finrank_eq (K := ℝ) (V := Fin d → ℂ)]
      exact LinearEquiv.finrank_eq LinearMap.toContinuousLinearMap
    exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq
      (B (e p) : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ) →L[ℝ] ℝ) h1 h2).toContinuousLinearEquiv, rfl⟩
  have hev := hρι.and (hinj.and ((isOpen_extChartAt_source (I := 𝓘(ℝ, Fin d → ℂ)) p₀).mem_nhds hes))
  rw [hι.1.isEmbedding.isInducing.nhds_eq_comap, eventually_comap] at hev
  obtain ⟨N, hN, hNo, hpN⟩ := eventually_nhds_iff.1 hev
  -- the points where the form in the chart is invertible
  let O : Set E := W ∩ ρ ⁻¹' e.target
  have hO : IsOpen O := hρ.continuousOn.isOpen_inter_preimage hW heo
  have hBρ : ContDiffOn ℝ ∞ (fun y => B (ρ y)) O :=
    hB.comp (hρ.mono inter_subset_left) fun y hy => hy.2
  let U : Set E := N ∩ (O ∩ (fun y => B (ρ y)) ⁻¹' {T | T.IsInvertible})
  have hU : IsOpen U := hNo.inter (hBρ.continuousOn.isOpen_inter_preimage hO
    ContinuousLinearEquiv.isOpen)
  let X : ℝ × E → E := fun q =>
    A (ρ q.2) ((B (ρ q.2)).inverse ((fderiv ℝ (H q.1) q.2).comp (A (ρ q.2))))
  refine ⟨U, X, hU, ⟨hpN, ⟨hρι.self_of_nhds.1, ?_⟩, ?_⟩, ?_, fun s y hy hyr => ?_⟩
  · rw [mem_preimage, hρι.self_of_nhds.2]
    exact e.map_source hes
  · show (B (ρ (ι p₀))).IsInvertible
    rw [hρι.self_of_nhds.2]
    exact hinv p₀ hes hinj.self_of_nhds
  · intro q hq
    have hqU : q.2 ∈ U := hq.2
    have hqO : q.2 ∈ O := hqU.2.1
    have h1 : ContDiffAt ℝ ∞ ρ q.2 := hρ.contDiffAt (hW.mem_nhds hqO.1)
    have h2 : ContDiffAt ℝ ∞ (fun q : ℝ × E => A (ρ q.2)) q :=
      (hA.contDiffAt (heo.mem_nhds hqO.2)).comp q (h1.comp q contDiffAt_snd)
    have h3 : ContDiffAt ℝ ∞ (fun q : ℝ × E => (B (ρ q.2)).inverse) q := by
      have h4 : ContDiffAt ℝ ∞ (fun q : ℝ × E => B (ρ q.2)) q :=
        (hBρ.contDiffAt (hO.mem_nhds hqO)).comp q contDiffAt_snd
      exact (ContinuousLinearMap.IsInvertible.contDiffAt_map_inverse hqU.2.2).comp q h4
    have h4 : ContDiffAt ℝ ∞ (fun q : ℝ × E => fderiv ℝ (H q.1) q.2) q :=
      (ContDiff.fderiv (f := fun q : ℝ × E => H q.1) (g := fun q : ℝ × E => q.2)
        (hH.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)) contDiff_snd
        (by simp)).contDiffAt
    exact (h2.clm_apply (h3.clm_apply (h4.clm_comp h2))).contDiffWithinAt
  · obtain ⟨p, rfl⟩ := hyr
    obtain ⟨⟨-, hρp⟩, hi, hps⟩ := hN _ hy.1 p rfl
    have h1 : X (s, ι p) = A (e p) ((B (e p)).inverse ((fderiv ℝ (H s) (ι p)).comp (A (e p)))) := by
      simp only [X, hρp]
    rw [h1]
    refine ⟨hmem p hps _, fun w hw => ?_⟩
    obtain ⟨v, rfl⟩ := htan p hps w hw
    have h2 := (hinv p hps hi).self_apply_inverse ((fderiv ℝ (H s) (ι p)).comp (A (e p)))
    exact congrArg (fun T : (Fin d → ℂ) →L[ℝ] ℝ => T v) h2

/-- **The Hamiltonian field** of a time-dependent function on a Kähler submanifold is the
restriction of a smooth field of the ambient space. -/
theorem exists_hamiltonianField {H : ℝ → E → ℝ} (hH : ContDiff ℝ ∞ (uncurry H)) :
    ∃ X : ℝ × E → E, ContDiff ℝ ∞ X ∧ ∀ s, ∀ y ∈ range ι, X (s, y) ∈ tangent (range ι) y ∧
      ∀ w ∈ tangent (range ι) y, symplecticForm (X (s, y)) w = fderiv ℝ (H s) y w := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have hc : ∀ q : ℝ × E, Convex ℝ {v : E | q.2 ∈ range ι → v ∈ tangent (range ι) q.2 ∧
      ∀ w ∈ tangent (range ι) q.2, symplecticForm v w = fderiv ℝ (H q.1) q.2 w} := by
    intro q v hv v' hv' a b _ _ hab hq
    refine ⟨add_mem (Submodule.smul_mem _ a (hv hq).1) (Submodule.smul_mem _ b (hv' hq).1),
      fun w hw => ?_⟩
    have h1 := (hv hq).2 w hw
    have h2 := (hv' hq).2 w hw
    have h3 : symplecticForm (a • v + b • v') w =
        a * symplecticForm v w + b * symplecticForm v' w := by
      have h4 := map_add (imInner E) (a • v) (b • v')
      rw [map_smul, map_smul] at h4
      exact congrArg (fun T : E →L[ℝ] ℝ => T w) h4
    rw [h3, h1, h2, ← add_mul, hab, one_mul]
  obtain ⟨X, hX⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, ℝ × E) (n := ⊤) hc
    fun q => by
      by_cases hq : q.2 ∈ range ι
      · obtain ⟨p, hp⟩ := hq
        obtain ⟨U, X, hU, hpU, hX, h⟩ := exists_local_hamiltonianField hι hH p
        exact ⟨univ ×ˢ U, (isOpen_univ.prod hU).mem_nhds ⟨trivial, hp ▸ hpU⟩, X, hX.contMDiffOn,
          fun z hz hzr => h z.1 z.2 hz.2 hzr⟩
      · exact ⟨univ ×ˢ (range ι)ᶜ, (isOpen_univ.prod hι.2.1.isOpen_compl).mem_nhds ⟨trivial, hq⟩, 0,
          contMDiffOn_const, fun z hz hzr => (hz.2 hzr).elim⟩
  exact ⟨X, X.contMDiff.contDiff, fun s y hy => hX (s, y) hy⟩

end FurtherNotions.KahlerFloer
