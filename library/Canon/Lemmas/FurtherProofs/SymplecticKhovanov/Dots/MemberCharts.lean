/-
The discs with a condition on the centre are manifolds.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Compactness.RegularDiscs
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.Condition

/-!
# Charts of the discs with a condition

Where the condition on the centre is cut out transversally at a regular disc, the discs with the
condition are a manifold near it, of dimension two less than the index.

## Main results

* `SeidelSmith.PointCondition.contDiffAt_section`: the function of the condition at a point of the
  sections of a chart family is smooth, with the expected derivative.
* `SeidelSmith.PointCondition.exists_chart`: the chart.
* `SeidelSmith.PointCondition.two_le`: a disc with the condition has index at least two.
-/

open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath)
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf stripMap stripDomain chartLead
  chartZero linearisation)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace SeidelSmith

/-- More equations lower the dimension of the solutions by their number. -/
theorem finrank_ker_prod_add {V L W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup L]
    [Module ℝ L] [AddCommGroup W] [Module ℝ W] (A : V →ₗ[ℝ] L) (f : V →ₗ[ℝ] W)
    [FiniteDimensional ℝ A.ker] (hs : Function.Surjective (A.prod f)) :
    FiniteDimensional ℝ (A.prod f).ker ∧
      Module.finrank ℝ (A.prod f).ker + Module.finrank ℝ W = Module.finrank ℝ A.ker := by
  have hr : (f.domRestrict A.ker).range = ⊤ := by
    refine LinearMap.range_eq_top.2 fun w => ?_
    obtain ⟨v, hv⟩ := hs (0, w)
    exact ⟨⟨v, congrArg Prod.fst hv⟩, congrArg Prod.snd hv⟩
  have hk : (A.prod f).ker = (f.domRestrict A.ker).ker.map A.ker.subtype := by
    rw [LinearMap.ker_prod, LinearMap.ker_domRestrict, Submodule.map_comap_subtype]
  have h1 := (f.domRestrict A.ker).finrank_range_add_finrank_ker
  rw [hr, finrank_top] at h1
  rw [hk]
  refine ⟨inferInstance, ?_⟩
  rw [Submodule.finrank_map_subtype_eq, add_comm, h1]

/-- Two more equations lower the dimension of the solutions by two. -/
theorem finrank_ker_prod_add_two {V L : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup L]
    [Module ℝ L] (A : V →ₗ[ℝ] L) (f : V →ₗ[ℝ] ℂ) [FiniteDimensional ℝ A.ker]
    (hs : Function.Surjective (A.prod f)) : FiniteDimensional ℝ (A.prod f).ker ∧
      Module.finrank ℝ (A.prod f).ker + 2 = Module.finrank ℝ A.ker :=
  Complex.finrank_real_complex ▸ finrank_ker_prod_add A f hs

namespace PointCondition

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] (h : PointCondition d X) {c : ℂ} {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {x y : X} {u : C(closedBall (0 : ℂ) 1, X)}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ} {q : ℝ × ℝ}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- In a chart family the function is smooth, and its derivative is that of the function after
that of the chart. -/
theorem contDiffAt_fibre (hΦ : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {v : Fin d → ℂ}
    (hv : (q, v) ∈ V) (hs : Φ (q, v) ∈ h.source) :
    ContDiffAt ℝ ∞ (fun v => h.toFun (Φ (q, v))) v ∧
      HasFDerivAt (fun v => h.toFun (Φ (q, v)))
        ((h.form (Φ (q, v))).comp (GLUB.fibreDeriv Φ (q, v))) v := by
  have h1 : ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (fun v => Φ (q, v)) v :=
    (hΦ.contMDiffOn.contMDiffAt (hΦ.isOpen_source.mem_nhds hv)).comp v
      (contMDiffAt_iff_contDiffAt.2 (contDiffAt_const.prodMk contDiffAt_id))
  have h2 := h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds hs)
  refine ⟨contMDiffAt_iff_contDiffAt.1 (h2.comp v h1), ?_⟩
  have h3 := (h2.mdifferentiableAt (by simp)).hasMFDerivAt.comp v
    (h1.mdifferentiableAt (by simp)).hasMFDerivAt
  rw [FarFloer.Signs.mfderiv_fibre hΦ hv] at h3
  exact h3.hasFDerivAt

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- **The function at a point of the sections** is smooth, with the expected derivative. -/
theorem contDiffAt_section (hp : 2 < p) (hp' : p ≠ ⊤) (hΦ : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hq : q ∈ HeegaardFloer.strip) {ξ : StripSections d p} (hξ : ‖CR.rep ξ q‖ < ρ)
    (hs : Φ (q, CR.rep ξ q) ∈ h.source) :
    ContDiffAt ℝ ∞ (fun ξ : StripSections d p => h.toFun (Φ (q, CR.rep ξ q))) ξ ∧
      ∀ v, fderiv ℝ (fun ξ : StripSections d p => h.toFun (Φ (q, CR.rep ξ q))) ξ v =
        h.form (Φ (q, CR.rep ξ q)) (GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep v q)) := by
  let e : StripSections d p →L[ℝ] Fin d → ℂ :=
    (BoundedContinuousFunction.evalCLM ℝ (⟨q, hq⟩ : HeegaardFloer.strip)).comp
      (TR.repBounded hp hp')
  obtain ⟨h1, h2⟩ := h.contDiffAt_fibre hΦ (hΦ.subset_source ⟨hq, mem_ball_zero_iff.2 hξ⟩) hs
  exact ⟨ContDiffAt.comp (g := fun v => h.toFun (Φ (q, v))) (f := e) ξ h1 e.contDiff.contDiffAt,
    DFunLike.congr_fun
      (HasFDerivAt.comp (g := fun v => h.toFun (Φ (q, v))) (f := e) ξ h2 e.hasFDerivAt).fderiv⟩

/-- The centre lies on the strip. -/
theorem centre_mem : centre ∈ HeegaardFloer.strip :=
  ⟨by norm_num [centre], mem_univ _⟩

/-- A disc with the condition, cut out transversally, has index at least two. -/
theorem two_le [T2Space X] (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J) {n : ℕ}
    (hu : IsDiscBetween Tα Tβ J x y u) (hreg : IsRegularOfIndex p Tα Tβ J x y u n)
    (hr : h.IsRegularAt p Tα Tβ J x y u) : 2 ≤ n := by
  obtain ⟨Φ, Ψ, V, W, ρ, R, hΦ, ξ, hξ⟩ := hT.exists_sectionChart hJ p hu.left_mem hu.right_mem
    hu.isWhitneyDisk hu.isHolomorphicDisk
  obtain ⟨-, hfin, rfl⟩ := hreg Φ Ψ V W ρ R hΦ ξ hξ
  have := (finrank_ker_prod_add_two (linearisation Φ J ξ).toLinearMap
    ((h.form (stripForm u centre)).toLinearMap ∘ₗ
      (GLUB.fibreDeriv Φ (centre, CR.rep ξ centre)).toLinearMap ∘ₗ
        LinearMap.proj (φ := fun _ => Fin d → ℂ) centre ∘ₗ CR.rep) (hr Φ Ψ V W ρ R hΦ ξ hξ)).2
  omega

/-- **The chart of the discs with the condition** at a regular one. -/
theorem exists_chart [T2Space X] (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
    (hp : 2 < p) (hp' : p ≠ ⊤) (hfred : HasFredholmDiscs p Tα Tβ J) {n : ℕ}
    (u : {u | IsDiscBetween Tα Tβ J x y u ∧ stripForm u centre ∈ h.fibre c})
    (hreg : IsRegularOfIndex p Tα Tβ J x y u.1 (n + 2)) (hr : h.IsRegularAt p Tα Tβ J x y u.1) :
    ∃ e : OpenPartialHomeomorph {u | IsDiscBetween Tα Tβ J x y u ∧ stripForm u centre ∈ h.fibre c}
      (EuclideanSpace ℝ (Fin n)), u ∈ e.source := by
  obtain ⟨Φ, Ψ, V, W, ρ, R, hΦ, ξ₀, hξ₀⟩ := hT.exists_sectionChart hJ p u.2.1.left_mem
    u.2.1.right_mem u.2.1.isWhitneyDisk u.2.1.isHolomorphicDisk
  obtain ⟨hsurj, hfin, hn⟩ := hreg Φ Ψ V W ρ R hΦ ξ₀ hξ₀
  let P := EuclideanSpace ℝ (Fin 0)
  have hab := hT.isStripCoeff_const hJ hΦ P
  set F₀ : StripSections d p → Lp (Fin d → ℂ) p (volume.restrict strip) :=
    fun η => stripMap (p := p) (chartLead Φ fun _ : P => J) (chartZero Φ fun _ : P => J) (0, η)
  set f : StripSections d p → ℂ := fun η => h.toFun (Φ (centre, CR.rep η centre))
  set F : StripSections d p → Lp (Fin d → ℂ) p (volume.restrict strip) × ℂ :=
    fun η => (F₀ η, f η - c)
  set U₀ : Set (StripSections d p) :=
    {η | ((0 : P), η) ∈ stripDomain (d := d) (p := p) (univ : Set P) ρ}
  set U : Set (StripSections d p) := {η ∈ U₀ | Φ (centre, CR.rep η centre) ∈ h.source}
  have hdom := TR.isOpen_stripDomain (d := d) hp hp' (isOpen_univ : IsOpen (univ : Set P)) ρ
  have hU₀ : IsOpen U₀ := hdom.preimage (by fun_prop)
  have hball {η : StripSections d p} (hη : η ∈ U₀) : ‖CR.rep η centre‖ < ρ :=
    let ⟨_, _, hr, hle⟩ := hη; (hle _).trans_lt hr
  have hU : IsOpen U := by
    let e : StripSections d p →L[ℝ] Fin d → ℂ :=
      (BoundedContinuousFunction.evalCLM ℝ (⟨centre, centre_mem⟩ : HeegaardFloer.strip)).comp
        (TR.repBounded hp hp')
    have hc : ContinuousOn (fun η : StripSections d p => Φ (centre, CR.rep η centre)) U₀ :=
      hΦ.contMDiffOn.continuousOn.comp (f := fun η => (centre, e η)) (by fun_prop) fun η hη =>
        hΦ.subset_source ⟨centre_mem, mem_ball_zero_iff.2 (hball hη)⟩
    exact hc.isOpen_inter_preimage hU₀ h.isOpen_source
  have hsm := TR.contDiffOn_stripMap (p := p) hp hp' hab
  have hF₀ : ContDiffOn ℝ ∞ F₀ U₀ :=
    hsm.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun η hη => hη
  have hf {η : StripSections d p} (hη : η ∈ U) := h.contDiffAt_section hp hp' hΦ centre_mem
    (hball hη.1) hη.2
  have hF : ContDiffOn ℝ ∞ F U := (hF₀.mono fun η hη => hη.1).prodMk
    fun η hη => ((hf hη).1.sub contDiffAt_const).contDiffWithinAt
  have hsec {v : C(closedBall (0 : ℂ) 1, X)} {η : StripSections d p} (hη : IsSectionOf Φ ρ η v) :
      Φ (centre, CR.rep η centre) = stripForm v centre := (hη.2 centre centre_mem).symm
  have hξU : ξ₀ ∈ U := ⟨⟨mem_univ _, hξ₀.1⟩, by rw [hsec hξ₀]; exact u.2.2.1⟩
  have hder : fderiv ℝ F₀ ξ₀ = linearisation Φ J ξ₀ :=
    (((hsm.contDiffAt (hdom.mem_nhds (show ((0 : P), ξ₀) ∈ _ from
      ⟨mem_univ _, hξ₀.1⟩))).differentiableAt (by simp)).hasFDerivAt.comp ξ₀
        (hasFDerivAt_prodMk_right (0 : P) ξ₀)).fderiv
  have hderF : fderiv ℝ F ξ₀ = (linearisation Φ J ξ₀).prod (fderiv ℝ f ξ₀) := by
    rw [← hder]
    exact ((((hF₀.contDiffAt (hU₀.mem_nhds hξU.1)).differentiableAt (by simp)).hasFDerivAt).prodMk
      (((hf hξU).1.differentiableAt (by simp)).hasFDerivAt.sub_const c)).fderiv
  have hsF : Function.Surjective (fderiv ℝ F ξ₀) := fun w => by
    obtain ⟨v, hv⟩ := hr Φ Ψ V W ρ R hΦ ξ₀ hξ₀ w
    refine ⟨v, ?_⟩
    rw [hderF, ← hv]
    refine Prod.ext rfl (((hf hξU).2 v).trans ?_)
    rw [hsec hξ₀]
  obtain ⟨h1, h2⟩ := finrank_ker_prod_add_two (linearisation Φ J ξ₀).toLinearMap
    (fderiv ℝ f ξ₀).toLinearMap (by rw [hderF] at hsF; exact hsF)
  have := completeSpace_stripBoundarySpace (V := Fin d → ℂ) hp hp'
    (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d)
  have hk : (fderiv ℝ F ξ₀).ker = ((linearisation Φ J ξ₀).toLinearMap.prod
      (fderiv ℝ f ξ₀).toLinearMap).ker := by rw [hderF]; rfl
  have : FiniteDimensional ℝ (fderiv ℝ F ξ₀).ker := by rwa [hk]
  refine exists_chart_of_sections (r := ∞) (by simp) hU hF
    (fun v ξ => IsSectionOf Φ ρ ξ v.1) hξ₀ (fun v ξ hξ => ⟨⟨⟨mem_univ _, hξ.1⟩, ?_⟩, ?_⟩)
    (fun v ξ η hξ hη => TR.eq_of_isSectionOf (u := v.1) hΦ hp hp' hξ hη)
    (fun v w ξ hv hw => Subtype.ext (hv.disc_unique v.2.1.isWhitneyDisk w.2.1.isWhitneyDisk hw))
    isOpen_univ (mem_univ _) ?_ ?_ ?_ hsF (by rw [hk]; omega)
  · rw [hsec hξ]
    exact v.2.2.1
  · refine Prod.ext (IsDiscBetween.stripMap_eq_zero (F := fun _ : P => J) hΦ hJ.1 v.2.1 hξ) ?_
    exact sub_eq_zero.2 ((congrArg h.toFun (hsec hξ)).trans v.2.2.2)
  · intro ξ _ hξU hzero
    obtain ⟨v, hv, hvh, hvξ⟩ := TR.exists_disc_of_stripMap_eq_zero (J := fun _ : P => J) hp
      hp' hΦ (c := 0) hJ.1 u.2.1.left_mem u.2.1.right_mem hξU.1.2 (congrArg Prod.fst hzero)
    refine ⟨⟨v, ⟨u.2.1.left_mem, u.2.1.right_mem, hv, hvh⟩, ?_⟩, hvξ⟩
    rw [← hsec hvξ]
    exact ⟨hξU.2, sub_eq_zero.1 (congrArg Prod.snd hzero)⟩
  · intro v ξ hξ _ O hO
    filter_upwards [((continuous_const.prodMk continuous_subtype_val).tendsto v).eventually
      (hT.eventually_exists_section_mem hJ hfred hΦ hp hp' v.2.1 hξ hO)] with w hw
    obtain ⟨⟨η, hη⟩, hall⟩ := hw hJ w.2.1
    exact ⟨η, hall η hη, hη⟩
  · intro v ξ hξ _ O hO
    obtain ⟨O', hO', hsub⟩ := (mem_nhds_subtype _ v O).1 hO
    filter_upwards [TR.eventually_forall_disc_mem hΦ hp hp' v.2.1.isWhitneyDisk hξ hO']
      with η hη w hwη
    exact hsub (hη w.1 w.2.1.isWhitneyDisk hwη)

end PointCondition

end SeidelSmith
