/-
Parallel frames near the branch set of the double cover of the three-sphere.
-/
import Canon.Lemmas.Covering.CodimensionTwo
import Canon.Lemmas.InstantonFloer.Admissible
import Canon.Lemmas.InstantonFloer.CylinderData
import Canon.Lemmas.InstantonFloer.SingularModel
import Canon.Lemmas.Manifold.AdaptedChart
import Canon.Lemmas.Manifold.SubmersiveLevelSet.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.Basic
import Canon.Lemmas.FurtherProofs.SingularForms.FrameCircle

/-!
# Parallel frames near the link

A singular connection is flat near the link, and its holonomy around a small circle about the link
has the square `-1`.  In the double cover which is branched along the link a small circle about the
branch set goes twice around the link, so the adjoint bundle has a parallel frame near each point of
the branch set, off the link and the arc.

## Main results

* `FurtherProofs.Orbifold.SimpleFunction.exists_coordinates`: coordinates of the quaternions at a
  point of the link.
* `FurtherProofs.Orbifold.DoubleCover.exists_chart`: the chart of the double cover.
* `FurtherProofs.Orbifold.exists_holonomyAround_mul_self`: the holonomy around the link.
* `FurtherProofs.Orbifold.DoubleCover.exists_isAdjointFrameNear_link`: the parallel frames.
-/

open scoped Manifold ContDiff Quaternion Topology Real
open Set Filter Metric SingularInstanton FurtherProofs.InstantonKnot
open GaugeAnalysis.HopfFlat (radialForm)

noncomputable section

namespace FurtherProofs.Orbifold

/-- **Coordinates at a zero** of a function with simple zeros: a linear coordinate, the size and the
function. -/
theorem SimpleFunction.exists_coordinates (ζ : SimpleFunction) {x : ℍ[ℝ]} (hx : ‖x‖ = 1)
    (h0 : ζ.toFun x = 0) : ∃ (η : ℍ[ℝ] →L[ℝ] EuclideanSpace ℝ (Fin 1))
      (Ψ : OpenPartialHomeomorph ℍ[ℝ] (EuclideanSpace ℝ (Fin 1) × ℝ × ℂ)), x ∈ Ψ.source ∧
        (∀ q, Ψ q = (η q, ‖q‖ ^ 2 - 1, ζ.extension q)) ∧ ContDiffOn ℝ ∞ Ψ.symm Ψ.target := by
  have hg : ContDiff ℝ ∞ fun q : ℍ[ℝ] => (‖q‖ ^ 2 - 1, ζ.extension q) :=
    ((contDiff_norm_sq ℝ).sub contDiff_const).prodMk ζ.contDiff_extension
  have hd : HasFDerivAt (fun q : ℍ[ℝ] => (‖q‖ ^ 2 - 1, ζ.extension q))
      ((2 • innerSL ℝ x).prod (fderiv ℝ ζ.extension x)) x :=
    ((hasFDerivAt_id x).norm_sq.sub_const 1).prodMk
      (ζ.contDiff_extension.differentiable (by simp) x).hasFDerivAt
  have hsurj : Function.Surjective ((2 • innerSL ℝ x).prod (fderiv ℝ ζ.extension x)) := by
    rintro ⟨r, z⟩
    have hm : (x, (0 : ℂ)) ∈ ζ.rootSet := ⟨hx, by rw [h0, zero_pow two_ne_zero]⟩
    obtain ⟨v, hv⟩ := ζ.isSubmersiveLevelSet.surjective_fderiv _ hm (r, -z)
    rw [(ζ.hasFDerivAt_equation _).fderiv] at hv
    have h1 := congrArg Prod.fst hv
    have h2 := congrArg Prod.snd hv
    refine ⟨v.1, Prod.ext h1 (neg_injective ?_)⟩
    simpa using h2
  obtain ⟨η, T, hT⟩ := Manifold.exists_continuousLinearEquiv_prod_of_surjective (n := 1)
    (by simp [Complex.finrank_real_complex, Quaternion.finrank_eq_four]) hsurj
  obtain ⟨Ψ, h1, -, h2, -, h3⟩ := Manifold.exists_openPartialHomeomorph_contDiffOn isOpen_univ
    (mem_univ x) (η.contDiff.prodMk hg).contDiffOn (A := T) (hT ▸ η.hasFDerivAt.prodMk hd)
  exact ⟨η, Ψ, h1, h2, h3⟩

variable {η : ℍ[ℝ] →L[ℝ] EuclideanSpace ℝ (Fin 1)}
  {Ψ : OpenPartialHomeomorph ℍ[ℝ] (EuclideanSpace ℝ (Fin 1) × ℝ × ℂ)}

/-- The points of the sphere with given coordinates. -/
private theorem SimpleFunction.symm_apply {ζ : SimpleFunction}
    (hΨ : ∀ q, Ψ q = (η q, ‖q‖ ^ 2 - 1, ζ.extension q)) {t : EuclideanSpace ℝ (Fin 1)} {z : ℂ}
    (hz : (t, 0, z) ∈ Ψ.target) : η (Ψ.symm (t, 0, z)) = t ∧ ‖Ψ.symm (t, 0, z)‖ = 1 ∧
      ζ.toFun (Ψ.symm (t, 0, z)) = z := by
  have h := (hΨ _).symm.trans (Ψ.right_inv hz)
  simp only [Prod.mk.injEq] at h
  have h1 : ‖Ψ.symm (t, 0, z)‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, ← sub_eq_zero, h.2.1]
  exact ⟨h.1, h1, (ζ.extension_apply h1).symm.trans h.2.2⟩

/-- **The chart at a branch point**: a coordinate along the branch set and the square root. -/
theorem DoubleCover.exists_chart {ζ : SimpleFunction}
    (hΨ : ∀ q, Ψ q = (η q, ‖q‖ ^ 2 - 1, ζ.extension q)) (y : DoubleCover ζ) :
    ∃ e : OpenPartialHomeomorph (DoubleCover ζ) (EuclideanSpace ℝ (Fin 1) × ℂ),
      e.source = point ⁻¹' Ψ.source ∧ (∀ z, e z = (η z.point, z.root)) ∧
        ∀ q ∈ e.target, (q.1, 0, q.2 ^ 2) ∈ Ψ.target ∧
          (e.symm q).point = Ψ.symm (q.1, 0, q.2 ^ 2) := by
  have hΨp (z : DoubleCover ζ) : Ψ z.point = (η z.point, 0, z.root ^ 2) := by
    rw [hΨ, z.norm_point, one_pow, sub_self, ζ.extension_apply z.norm_point, z.root_sq]
  have hinv (q : EuclideanSpace ℝ (Fin 1) × ℂ) : ∃ z : DoubleCover ζ,
      (q.1, 0, q.2 ^ 2) ∈ Ψ.target → z.point = Ψ.symm (q.1, 0, q.2 ^ 2) ∧ z.root = q.2 := by
    by_cases hq : (q.1, 0, q.2 ^ 2) ∈ Ψ.target
    · obtain ⟨-, h1, h2⟩ := SimpleFunction.symm_apply hΨ hq
      exact ⟨⟨(Ψ.symm (q.1, 0, q.2 ^ 2), q.2), h1, h2.symm⟩, fun _ => ⟨rfl, rfl⟩⟩
    · exact ⟨y, fun h => absurd h hq⟩
  choose inv hinv using hinv
  have hpair : Topology.IsInducing (pair (ζ := ζ)) := Topology.IsInducing.subtypeVal
  have hcont : ContinuousOn inv {q | (q.1, 0, q.2 ^ 2) ∈ Ψ.target} := by
    rw [hpair.continuousOn_iff]
    have h : ContinuousOn (fun q : EuclideanSpace ℝ (Fin 1) × ℂ => Ψ.symm (q.1, 0, q.2 ^ 2))
        {q | (q.1, 0, q.2 ^ 2) ∈ Ψ.target} :=
      Ψ.continuousOn_symm.comp (by fun_prop) fun q hq => hq
    exact (h.prodMk continuousOn_snd).congr fun q hq => Prod.ext (hinv q hq).1 (hinv q hq).2
  refine ⟨{ toFun z := (η z.point, z.root), invFun := inv, source := point ⁻¹' Ψ.source
            target := {q | (q.1, 0, q.2 ^ 2) ∈ Ψ.target}
            map_source' z hz := ?_, map_target' q hq := ?_, left_inv' z hz := ?_
            right_inv' q hq := ?_
            open_source := Ψ.open_source.preimage contMDiff_point.continuous
            open_target := Ψ.open_target.preimage (by fun_prop)
            continuousOn_toFun := ?_, continuousOn_invFun := hcont }, rfl,
    fun _ => rfl, fun q hq => ⟨hq, (hinv q hq).1⟩⟩
  · rw [mem_ofPred_eq, ← hΨp]
    exact Ψ.map_source hz
  · rw [mem_preimage, (hinv q hq).1]
    exact Ψ.map_target hq
  · obtain ⟨h1, h2⟩ := hinv (η z.point, z.root) (hΨp z ▸ Ψ.map_source hz :)
    refine Subtype.ext (Prod.ext (h1.trans ?_) h2)
    rw [← hΨp, Ψ.left_inv hz]
    rfl
  · rw [(hinv q hq).1, (hinv q hq).2]
    exact congrArg (·, q.2) (SimpleFunction.symm_apply hΨ hq).1
  · exact ((η.continuous.comp contMDiff_point.continuous).prodMk
      contMDiff_root.continuous).continuousOn

/-- A smooth map of the plane to the unit disc which is the identity on the circle. -/
private def squeeze (z : ℂ) : ℂ := (2 / (1 + ‖z‖ ^ 2) : ℝ) • z

private theorem contDiff_squeeze : ContDiff ℝ ∞ squeeze :=
  (contDiff_const.div (contDiff_const.add (contDiff_norm_sq ℝ)) fun z => by positivity).smul
    contDiff_id

private theorem norm_squeeze_le (z : ℂ) : ‖squeeze z‖ ≤ 1 := by
  rw [squeeze, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
    div_le_one (by positivity)]
  nlinarith [sq_nonneg (‖z‖ - 1)]

private theorem squeeze_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : squeeze z = z := by
  rw [squeeze, hz]
  norm_num

private theorem squeeze_ne_zero {z : ℂ} (hz : z ≠ 0) : squeeze z ≠ 0 :=
  smul_ne_zero (by positivity) hz

private theorem hasFDerivAt_squeeze :
    HasFDerivAt squeeze ((2 : ℝ) • ContinuousLinearMap.id ℝ ℂ) 0 := by
  have h : DifferentiableAt ℝ (fun z : ℂ => 2 / (1 + ‖z‖ ^ 2)) 0 :=
    (contDiff_const.div (contDiff_const.add (contDiff_norm_sq ℝ)) fun z => by
      positivity).differentiable one_ne_zero 0
  exact (h.hasFDerivAt.smul (hasFDerivAt_id 0)).congr_fderiv (by ext v; simp)

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {A : Form}
  {ζ : ℍ[ℝ] → ℂ}

/-- A disc on which a defining function of the link has an injective derivative is transverse to the
link. -/
private theorem linearIndependent_disc (hζ : IsDefiningFunction Γ ζ)
    {δ : EuclideanSpace ℝ (Fin 2) → ℍ[ℝ]} (hδ : DifferentiableAt ℝ δ 0) (h1 : ∀ y, ‖δ y‖ = 1)
    {f : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ} (hf : HasFDerivAt (fun y => ζ (δ y)) f 0)
    (hinj : Function.Injective f) {i : Fin n} {u : ℝ} (h0 : δ 0 = toQuaternion (Γ.link i u)) :
    LinearIndependent ℝ ![fderiv ℝ δ 0 (EuclideanSpace.single 0 1),
      fderiv ℝ δ 0 (EuclideanSpace.single 1 1),
      toQuaternion (deriv (fun u => (Γ.link i u : EuclideanSpace ℝ (Fin 4))) u)] := by
  have hv : toQuaternion (deriv (fun u => (Γ.link i u : EuclideanSpace ℝ (Fin 4))) u) ≠ 0 := by
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    exact fun e => Manifold.deriv_coe_ne_zero_of_mfderiv_sphere_ne_zero
      ((Γ.link.contMDiff i).mdifferentiableAt (by simp)) (Γ.link.mfderiv_ne_zero i u)
      (Quaternion.linearIsometryEquivTuple.symm.injective
        (e.trans (map_zero Quaternion.linearIsometryEquivTuple.symm).symm))
  set Z := fderiv ℝ (fun y => ζ (‖y‖⁻¹ • y)) (δ 0) with hZ
  have hZv := ArcLink.fderiv_link_eq_zero hζ i u
  rw [← h0, ← hZ] at hZv
  have hZδ : Z.comp (fderiv ℝ δ 0) = f := by
    refine HasFDerivAt.unique (f := fun y => ζ (δ y)) ?_ hf
    have h2 := (ArcLink.differentiableAt_of_isDefiningFunction hζ (h1 0)).hasFDerivAt.comp 0
      hδ.hasFDerivAt
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    simp [h1]
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_three] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ← map_smul,
    ← map_add] at hg
  have h2 : g 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + g 1 • EuclideanSpace.single 1 1 = 0 :=
    hinj (by
      rw [← hZδ]
      simpa [hZv] using congrArg Z hg)
  rw [h2, map_zero, zero_add, smul_eq_zero_iff_left hv] at hg
  have e0 := congrArg (fun v => v 0) h2
  have e1 := congrArg (fun v => v 1) h2
  simp at e0 e1
  intro k
  fin_cases k <;> simp [e0, e1, hg]

/-- **Small circles around the link**: the square of the holonomy is `-1`. -/
theorem exists_holonomyAround_mul_self (hA : IsSingularModel Γ A) (hζ : IsDefiningFunction Γ ζ)
    (hΨ : ∀ q, Ψ q = (η q, ‖q‖ ^ 2 - 1, hζ.simpleFunction.extension q))
    (hs : ContDiffOn ℝ ∞ Ψ.symm Ψ.target) {t : EuclideanSpace ℝ (Fin 1)}
    (ht : (t, 0, 0) ∈ Ψ.target)
    (hne : ∀ s ∈ Icc (0 : ℝ) 1, Ψ.symm (t, 0, 0) ≠ toQuaternion (Γ.arcCoe s)) :
    ∃ ε > 0, ∀ r : ℝ, 0 < r → r < ε →
      (∀ z : ℂ, ‖z‖ = r → (t, 0, z) ∈ Ψ.target ∧ Ψ.symm (t, 0, z) ∈ Γ.complement) ∧
      (ContDiff ℝ ∞ fun τ : ℝ => Ψ.symm (t, 0, r * Complex.exp (τ * Complex.I))) ∧
      (holonomyAround A fun τ : ℝ => Ψ.symm (t, 0, r * Complex.exp (τ * Complex.I))) *
        (holonomyAround A fun τ : ℝ => Ψ.symm (t, 0, r * Complex.exp (τ * Complex.I))) = -1 := by
  have hA' := hA
  obtain ⟨-, -, ε₀, hε₀, -, hdisc⟩ := hA
  have hval (z : ℂ) (hz : (t, 0, z) ∈ Ψ.target) : ‖Ψ.symm (t, 0, z)‖ = 1 ∧
      ζ (Ψ.symm (t, 0, z)) = z := (SimpleFunction.symm_apply hΨ hz).2
  obtain ⟨i, u, hiu⟩ := (hζ.2.1 _ (hval 0 ht).1).1 (hval 0 ht).2
  have hK : IsClosed ((fun s => toQuaternion (Γ.arcCoe s)) '' Icc 0 1) :=
    (isCompact_Icc.image (continuous_toQuaternion.comp Γ.contDiff_arcCoe.continuous)).isClosed
  have hW : ∀ᶠ z in 𝓝 (0 : ℂ), (t, 0, z) ∈ Ψ.target ∧
      Ψ.symm (t, 0, z) ∈ thickening ε₀ Γ.singularSet ∧
        Ψ.symm (t, 0, z) ∉ (fun s => toQuaternion (Γ.arcCoe s)) '' Icc 0 1 := by
    have h1 : Tendsto (fun z : ℂ => (t, (0 : ℝ), z)) (𝓝 0) (𝓝 (t, 0, 0)) :=
      Continuous.tendsto (by fun_prop) _
    have h2 := (Ψ.continuousAt_symm ht).tendsto.comp h1
    refine (h1.eventually (Ψ.open_target.mem_nhds ht)).and ((h2.eventually
      (isOpen_thickening.mem_nhds ?_)).and (h2.eventually (hK.isOpen_compl.mem_nhds ?_)))
    · exact self_subset_thickening hε₀ _ (Or.inl ⟨i, u, hiu⟩)
    · rintro ⟨s, hs, h⟩
      exact hne s hs h.symm
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hW
  refine ⟨ε, hε, fun r hr hrε => ?_⟩
  have hmem (z : ℂ) (hz : ‖z‖ < ε) (hz0 : z ≠ 0) : Ψ.symm (t, 0, z) ∉ Γ.singularSet := by
    obtain ⟨h1, -, h2⟩ := hball z (mem_ball_zero_iff.2 hz)
    rintro (h | ⟨s, hs, h⟩)
    · exact hz0 ((hval z h1).2.symm.trans ((hζ.2.1 _ (hval z h1).1).2 h))
    · exact h2 ⟨s, hs, h.symm⟩
  let κ := Complex.orthonormalBasisOneI.repr.symm
  have hκ (τ : ℝ) : κ !₂[Real.cos τ, Real.sin τ] = Complex.exp (τ * Complex.I) := by
    rw [Complex.exp_mul_I]
    simp [κ, Complex.orthonormalBasisOneI]
  let f (y : EuclideanSpace ℝ (Fin 2)) : ℂ := r • squeeze (κ y)
  have hf (y) : ‖f y‖ < ε := by
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    exact (mul_le_of_le_one_right hr.le (norm_squeeze_le _)).trans_lt hrε
  have hfs : ContDiff ℝ ∞ f := (contDiff_squeeze.comp κ.contDiff).const_smul r
  let δ (y : EuclideanSpace ℝ (Fin 2)) : ℍ[ℝ] := Ψ.symm (t, 0, f y)
  have hδ : ContDiff ℝ ∞ δ := hs.comp_contDiff (contDiff_const.prodMk (contDiff_const.prodMk hfs))
    fun y => (hball _ (mem_ball_zero_iff.2 (hf y))).1
  have hδc (τ : ℝ) : δ !₂[Real.cos τ, Real.sin τ] =
      Ψ.symm (t, 0, r * Complex.exp (τ * Complex.I)) := by
    simp only [δ, f]
    rw [hκ, squeeze_of_norm_eq_one (Complex.norm_exp_ofReal_mul_I τ), Complex.real_smul]
  have hcompl (z : ℂ) (hz : ‖z‖ = r) : Ψ.symm (t, 0, z) ∈ Γ.complement :=
    ⟨(hval z (hball z (mem_ball_zero_iff.2 (hz.trans_lt hrε))).1).1,
      hmem z (hz.trans_lt hrε) (norm_pos_iff.1 (hz ▸ hr))⟩
  have hexp (τ : ℝ) : ‖r * Complex.exp (τ * Complex.I)‖ = r := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hr.le]
  refine ⟨fun z hz => ⟨(hball z (mem_ball_zero_iff.2 (hz.trans_lt hrε))).1, hcompl z hz⟩, ?_, ?_⟩
  · exact hs.comp_contDiff (contDiff_const.prodMk (contDiff_const.prodMk
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp)))
      fun τ => (hball _ (mem_ball_zero_iff.2 ((hexp τ).trans_lt hrε))).1
  refine mul_self_eq_neg_one_of_re_eq_zero ?_ (hA'.norm_holonomyAround fun τ _ => hcompl _ (hexp τ))
  rw [← funext hδc]
  have hδv (y) := hval _ (hball _ (mem_ball_zero_iff.2 (hf y))).1
  have hδ0 : δ 0 = toQuaternion (Γ.link i u) := by
    rw [← hiu]
    simp [δ, f, squeeze]
  refine (hdisc δ hδ fun y _ => ⟨(hδv y).1, (hball _ (mem_ball_zero_iff.2 (hf y))).2.1,
    fun hy => hmem _ (hf y) (smul_ne_zero hr.ne' (squeeze_ne_zero fun h => hy
      (κ.map_eq_zero_iff.1 h)))⟩).1 i u hδ0 (linearIndependent_disc hζ
        (hδ.differentiable (by simp) 0) (fun y => (hδv y).1)
        (f := r • (2 : ℝ) • κ.toContinuousLinearEquiv.toContinuousLinearMap) ?_ (fun y y' h => ?_)
        hδ0)
  · rw [funext fun y => (hδv y).2]
    have h1 : HasFDerivAt squeeze ((2 : ℝ) • ContinuousLinearMap.id ℝ ℂ) (κ 0) := by
      rw [map_zero]
      exact hasFDerivAt_squeeze
    exact (h1.comp (0 : EuclideanSpace ℝ (Fin 2))
      κ.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).const_smul r
  · simpa [hr.ne'] using h

namespace DoubleCover

/-- **Small circles around a branch point**: once around, a parallel frame returns to itself. -/
private theorem exists_circle (hA : IsSingularModel Γ A) (hζ : IsDefiningFunction Γ ζ)
    (hΨ : ∀ q, Ψ q = (η q, ‖q‖ ^ 2 - 1, hζ.simpleFunction.extension q))
    (hs : ContDiffOn ℝ ∞ Ψ.symm Ψ.target)
    {e : OpenPartialHomeomorph (DoubleCover hζ.simpleFunction) (EuclideanSpace ℝ (Fin 1) × ℂ)}
    (he : ∀ q ∈ e.target, (q.1, 0, q.2 ^ 2) ∈ Ψ.target ∧
      (e.symm q).point = Ψ.symm (q.1, 0, q.2 ^ 2)) {t₀ : EuclideanSpace ℝ (Fin 1)}
    (ht₀ : (t₀, 0) ∈ e.target) {ε : ℝ} (hε : 0 < ε) :
    ∃ t, ∃ ρ : ℝ, ‖t - t₀‖ < ε ∧ 0 < ρ ∧ ρ < ε ∧
      (∀ τ : ℝ, (t, ρ * Complex.exp (τ * Complex.I)) ∈ e.target ∧
        (e.symm (t, ρ * Complex.exp (τ * Complex.I))).point ∈ Γ.complement) ∧
      ∀ R : ℝ → automorphisms, (∀ τ : ℝ, ∃ r,
        IsAdjointFrameNear (radialForm A) point {z | z.point ∈ Γ.complement} r
          (e.symm (t, ρ * Complex.exp (τ * Complex.I))) ∧
          ∀ᶠ σ in 𝓝 τ, R σ = r (e.symm (t, ρ * Complex.exp (σ * Complex.I)))) →
            R (2 * π) = R 0 := by
  obtain ⟨ε₁, hε₁, hb⟩ := Metric.isOpen_iff.1 e.open_target _ ht₀
  obtain ⟨t, ht, htne⟩ := ((infinite_of_mem_nhds t₀ (ball_mem_nhds t₀ (lt_min hε hε₁))).sdiff
    (toFinite {η (toQuaternion (Γ.arcCoe 0)), η (toQuaternion (Γ.arcCoe 1))})).nonempty
  have hbt (z : ℂ) (hz : ‖z‖ < ε₁) : (t, z) ∈ e.target := hb <| by
    rw [← ball_prod_same]
    exact ⟨ball_subset_ball (min_le_right _ _) ht, mem_ball_zero_iff.2 hz⟩
  have ht0 : (t, 0, 0) ∈ Ψ.target := by simpa using (he _ (hbt 0 (by simpa))).1
  have hne (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : Ψ.symm (t, 0, 0) ≠ toQuaternion (Γ.arcCoe s) := by
    intro h
    obtain ⟨h2, h3, h4⟩ := h ▸ SimpleFunction.symm_apply hΨ ht0
    rcases eq_or_ne s 0 with rfl | h0
    · exact htne (Or.inl h2.symm)
    rcases eq_or_ne s 1 with rfl | h1
    · exact htne (Or.inr h2.symm)
    obtain ⟨i, u, h5⟩ := (hζ.2.1 _ h3).1 h4
    exact Γ.arcCoe_ne_link ⟨hs.1.lt_of_ne' h0, hs.2.lt_of_ne h1⟩ i u
      (Quaternion.linearIsometryEquivTuple.symm.injective h5)
  obtain ⟨ε₂, hε₂, hr⟩ := exists_holonomyAround_mul_self hA hζ hΨ hs ht0 hne
  obtain ⟨ρ, hρ0, hρ, hρ1, hρ2⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < ε ∧ ρ < ε₁ ∧ ρ ^ 2 < ε₂ := by
    have h : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < ε ∧ ρ < ε₁ ∧ ρ ^ 2 < ε₂ := by
      refine nhdsWithin_le_nhds ((gt_mem_nhds hε).and ((gt_mem_nhds hε₁).and ?_))
      exact (continuous_pow 2).continuousAt.eventually (gt_mem_nhds (by simpa))
    exact (h.and self_mem_nhdsWithin).exists.imp fun ρ h => ⟨h.2, h.1⟩
  obtain ⟨h1, h2, h3⟩ := hr (ρ ^ 2) (by positivity) hρ2
  have hexp (τ : ℝ) : ‖ρ * Complex.exp (τ * Complex.I)‖ = ρ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hρ0.le]
  have hmem (τ : ℝ) := hbt _ ((hexp τ).trans_lt hρ1)
  have hD (τ : ℝ) : (e.symm (t, ρ * Complex.exp (τ * Complex.I))).point ∈ Γ.complement := by
    rw [(he _ (hmem τ)).2]
    exact (h1 _ (by rw [norm_pow, hexp])).2
  refine ⟨t, ρ, mem_ball_iff_norm.1 (ball_subset_ball (min_le_left _ _) ht), hρ0, hρ,
    fun τ => ⟨hmem τ, hD τ⟩, fun R hR => ?_⟩
  have hfc (σ : ℝ) : (e.symm (t, ρ * Complex.exp ((σ / 2 : ℝ) * Complex.I))).point =
      Ψ.symm (t, 0, (ρ ^ 2 : ℝ) * Complex.exp (σ * Complex.I)) := by
    rw [(he _ (hmem _)).2, mul_pow, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  have hR' (σ : ℝ) : IsAdjointFrame (radialForm A) (fun σ : ℝ =>
      Ψ.symm (t, 0, (ρ ^ 2 : ℝ) * Complex.exp (σ * Complex.I))) (fun σ => R (σ / 2)) σ := by
    obtain ⟨r, hr1, hr2⟩ := hR (σ / 2)
    let f (σ : ℝ) := e.symm (t, ρ * Complex.exp ((σ / 2 : ℝ) * Complex.I))
    have hf : ContinuousAt f σ := ContinuousAt.comp (g := e.symm)
      (f := fun σ : ℝ => (t, ρ * Complex.exp ((σ / 2 : ℝ) * Complex.I)))
      (e.continuousAt_symm (hmem _)) (by fun_prop)
    have h5 := IsAdjointFrame.comp (f := f) (hr1.self_of_nhds (hD _)) hf
    simp only [f, hfc] at h5
    exact h5.congr ((continuous_id.div_const 2).continuousAt.eventually hr2)
  refine Subtype.ext (LinearIsometryEquiv.ext fun q => ?_)
  have h6 := IsAdjointFrame.apply_mul_two_pi_radialForm h2 (fun τ => ?_) (fun τ => ?_) hR' 2 q
  · rw [sq, h3] at h6
    simpa [mul_div_cancel_left₀] using h6
  · exact (h1 _ (by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_of_nonneg (by positivity)])).2.1
  · rw [Complex.ofReal_add, add_mul, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.exp_periodic]

/-- **Parallel frames near the link**, in the double cover and off the link and the arc, if they
exist near the other points close by. -/
theorem exists_isAdjointFrameNear_link (hA : IsSingularModel Γ A) (hζ : IsDefiningFunction Γ ζ)
    {y : DoubleCover hζ.simpleFunction} (hy : y.root = 0)
    (hd : Dense {z : DoubleCover hζ.simpleFunction | z.point ∈ Γ.complement})
    (hD : ∀ z, ∀ U ∈ 𝓝 z, ∃ O ∈ 𝓝 z, O ⊆ U ∧
      IsPreconnected (O ∩ {z : DoubleCover hζ.simpleFunction | z.point ∈ Γ.complement}))
    (h : ∀ᶠ z in 𝓝 y, z.root ≠ 0 →
      ∃ r, IsAdjointFrameNear (radialForm A) point {z | z.point ∈ Γ.complement} r z) :
    ∃ r, IsAdjointFrameNear (radialForm A) point {z | z.point ∈ Γ.complement} r y := by
  set D := {z : DoubleCover hζ.simpleFunction | z.point ∈ Γ.complement}
  have hp : Continuous (point (ζ := hζ.simpleFunction)) := contMDiff_point.continuous
  have hDo : IsOpen D := by
    have h1 : D = (point ⁻¹' Γ.singularSet)ᶜ :=
      ext fun z => ⟨fun h => h.2, fun h => ⟨z.norm_point, h⟩⟩
    rw [h1]
    exact (Γ.isClosed_singularSet.preimage hp).isOpen_compl
  have hD0 (z) (hz : z ∈ D) : z.root ≠ 0 := fun h0 => hz.2 (Or.inl ((hζ.2.1 _ z.norm_point).1 (by
    have h1 := z.root_sq
    rw [h0, zero_pow two_ne_zero] at h1
    exact h1.symm)))
  obtain ⟨η, Ψ, hyΨ, hΨ, hs⟩ := hζ.simpleFunction.exists_coordinates y.norm_point
    (by rw [← y.root_sq, hy, zero_pow two_ne_zero])
  obtain ⟨e₀, hes, hev, het⟩ := exists_chart hΨ y
  obtain ⟨U, hU, hUo, hyU⟩ := eventually_nhds_iff.1 h
  set e := e₀.restrOpen U hUo
  have hye : y ∈ e.source := ⟨hes ▸ hyΨ, hyU⟩
  have hey (z) : e z = (η z.point, z.root) := hev z
  obtain ⟨r, hr⟩ := exists_frame_of_codimension_two (D := D)
    (P := IsAdjointFrameNear (radialForm A) point D) (fun _ _ h => h.eventually_nhds)
    (fun r s x h1 h2 => by
      have h3 := eventually_eventually_nhds.2 (eventually_nhdsWithin_iff.1 h2)
      filter_upwards [h1, h3] with z h4 h5 hz
      refine (h4 hz).congr ?_
      filter_upwards [h5, hDo.mem_nhds hz] with w hw hw' using hw hw')
    (fun r x g h1 => h1.mono fun z h2 hz => (h2 hz).mul_const g) hye (by rw [hey, hy])
    (fun z _ => hd z) (fun z _ _ r s h1 h2 => h1.exists_eventually_eq_mul h2 hp (hD z))
    (fun z hz hz0 => hU z hz.2 (by rwa [hey] at hz0))
    fun ε hε => exists_circle hA hζ hΨ hs (e := e) (fun q hq => het q hq.1)
      (by simpa [hey, hy] using e.map_source hye) hε
  refine ⟨r, ?_⟩
  filter_upwards [hr] with z hz hzD
  exact (hz (by rw [hey]; exact hD0 z hzD)).self_of_nhds hzD

end DoubleCover

end FurtherProofs.Orbifold
