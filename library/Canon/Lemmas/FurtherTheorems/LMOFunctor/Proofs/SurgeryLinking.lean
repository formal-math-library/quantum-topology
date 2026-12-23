/-
Linking numbers after a surgery in space which gives space back.
-/
import Canon.Bridge.Proofs.Clasper.GluingRegluing
import Canon.Lemmas.Knot.MeridianLinking
import Canon.Lemmas.Manifold.Orientation.SphereFrame
import Canon.Lemmas.FurtherTheorems.LMOFunctor.Proofs.CurveMaps
import Canon.Lemmas.FurtherTheorems.LMOFunctor.Proofs.SurgeryParallels

/-!
# Linking numbers after a surgery which gives space back

Surgery on a framed link in space may give space again.  Let the class of a closed curve off the
link be a sum of parallels of the components.  After the surgery these parallels are meridians, so
their numbers are the linking numbers of the curve with the new cores.  A second curve, which is
contractible off the first curve and off all but one component, is a multiple of the meridian of
this component, and the surgery makes this meridian run along the new core.

## Main results

* `FurtherTheorems.LMOFunctor.loopLinking_newCore`: the linking number with a new core.
* `FurtherTheorems.LMOFunctor.linkingIntegral_gluing`: the linking number of two curves after surgery.
* `FurtherTheorems.LMOFunctor.linkingIntegral_gluing_mul`: the same for two components, in terms of
  linking numbers before the surgery.
-/

open Set Metric Topology Filter AlgebraicTopology SingularHomology FiniteTypeFoundations
open Canon (coreCircle IsFramedLinkTubes IsFramedSurgeryGluing exchangeCircles standardOrientation)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.LMOFunctor

/-- A meridian of a positive solid torus links its core once, positively. -/
theorem loopLinking_meridian {F : ℝ × ℂ → Space} (hF : ContDiff ℝ ∞ F)
    (hinj : ∀ p q, F p = F q ↔ p.2 = q.2 ∧ Circle.exp p.1 = Circle.exp q.1)
    (hpos : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt (Manifold.Orientation.euclidean 3) F (0, 0))
    {r : ℝ} (hr : 0 < r) {K : ℝ → Space} (hK : ContDiff ℝ 1 K)
    (hp : Function.Periodic K (2 * Real.pi)) (hKF : ∀ t, K t = F (t, 0))
    (μ : C(Circle, ↥(range K)ᶜ)) (hμ : ∀ z : Circle, (μ z : Space) = F (0, r * z)) :
    Knot.loopLinking hK hp μ = 1 := by
  obtain rfl : K = fun t => F (t, 0) := funext hKF
  have hdet : 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      ![fderiv ℝ F (0, 0) (1, 0), fderiv ℝ F (0, 0) (0, 1), fderiv ℝ F (0, 0) (0, Complex.I)] := by
    refine lt_of_lt_of_eq ((Manifold.Orientation.preservesAt_euclidean_iff_det_pos
      Manifold3.finrank_real_prod_complex (Manifold3.realComplexBasis.reindex
        (finCongr Manifold3.finrank_real_prod_complex.symm))
      (show _ = (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex).toFun (0, 0) from
          Manifold3.stdOrientationRealComplex_eq.symm)).1 hpos) (congrArg _ (funext fun i => ?_))
    rw [mfderiv_eq_fderiv]
    fin_cases i <;>
      refine congrArg (fderiv ℝ F (0, 0)) ((Module.Basis.reindex_apply _ _ _).trans ?_)
    exacts [Manifold3.realComplexBasis_zero, Manifold3.realComplexBasis_one,
      Manifold3.realComplexBasis_two]
  let S : ℝ × ℂ →L[ℝ] ℝ × ℂ := .prodMap (.id ℝ ℝ) (r • .id ℝ ℂ)
  have hS : fderiv ℝ (fun p => F (S p)) (0, 0) = (fderiv ℝ F (0, 0)).comp S := by
    have h := (hF.differentiable (by simp) (S (0, 0))).hasFDerivAt.comp (0, 0) S.hasFDerivAt
    rw [show S (0, 0) = (0, 0) from map_zero S] at h
    exact h.fderiv
  have hD : 0 < GaussLinking.det3 (Knot.coords3 (fderiv ℝ (fun p => F (S p)) (0, 0) (1, 0)))
      (Knot.coords3 (fderiv ℝ (fun p => F (S p)) (0, 0) (0, 1)))
      (Knot.coords3 (fderiv ℝ (fun p => F (S p)) (0, 0) (0, Complex.I))) := by
    rw [hS]
    have e : ∀ w : ℂ, S (0, w) = r • ((0 : ℝ), w) := fun w => Prod.ext (smul_zero r).symm rfl
    have e' : S (1, 0) = (1, 0) := Prod.ext rfl (smul_zero r)
    simp only [ContinuousLinearMap.comp_apply, e, e', map_smul]
    refine lt_of_lt_of_eq (mul_pos (mul_pos hr hr) hdet) ?_
    simp [Module.Basis.det_apply, Matrix.det_fin_three, Module.Basis.toMatrix_apply,
      GaussLinking.det3, Knot.coords3_apply]
    ring
  have key := Knot.linkingIntegral_core_meridian (F := fun p => F (S p))
    ((hF.comp S.contDiff).of_le ENat.LEInfty.out)
    (fun t w => (hinj _ _).2 ⟨rfl, Circle.periodic_exp t⟩) (fun s t w w' e => by
      obtain ⟨h, h'⟩ := (hinj _ _).1 e
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h'
      exact ⟨smul_right_injective ℂ hr.ne' h, k, sub_eq_iff_eq_add'.2 hk⟩) hD.ne'
  have hμF : ∀ θ : ℝ, (μ (Circle.exp θ) : Space) = F (S (0, Complex.exp (θ * Complex.I))) :=
    fun θ => by
      rw [hμ, Circle.coe_exp]
      rfl
  have hγ : ContDiff ℝ 1 fun θ : ℝ => F (S (0, Complex.exp (θ * Complex.I))) :=
    ((hF.comp S.contDiff).of_le ENat.LEInfty.out).comp
      (contDiff_const.prodMk (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp)
  have h := (Knot.loopLinking_mul_eq_linkingIntegral hK hp hγ
    (fun u t e => (μ (Circle.exp t)).2 ⟨u, e.trans (hμF t).symm⟩) μ fun _ => hμF _)
  rw [Real.sign_of_pos hD, mul_one] at key
  simp [S] at key h
  rw [key] at h
  exact_mod_cast mul_right_cancel₀ (by positivity) (h.trans (one_mul _).symm)

/-- The exchange of the circles in polar coordinates. -/
theorem exchangeCircles_mul {r : ℝ} (hr : 0 < r) (z w : Circle) :
    exchangeCircles (z, (r : ℂ) * w) = (w, (r : ℂ) * z) := by
  refine Prod.ext ?_ ?_
  · show Circle.exp (Complex.arg (r * (w : ℂ))) = w
    rw [Complex.arg_real_mul _ hr, Circle.exp_arg]
  · show ((‖(r : ℂ) * (w : ℂ)‖ : ℝ) : ℂ) * (z : ℂ) = r * z
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]

section Gluing

variable {ι : Type} [Fintype ι] {τ σ : ι → Circle × ℂ → Space} {φ : Space → Space}
  (h : IsFramedSurgeryGluing (standardOrientation 3) (standardOrientation 3) τ σ φ)

include h

omit [Fintype ι] in
/-- The gluing in polar coordinates. -/
theorem gluing_mul (i : ι) {r : ℝ} (hr : 0 < r) (z w : Circle) :
    φ (τ i (z, r * w)) = σ i (w, r * z) :=
  (h.gluing i z _ (mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') w.coe_ne_zero)).trans
    (congrArg (σ i) (exchangeCircles_mul hr z w))

omit [Fintype ι] in
/-- The surgery read on `ℝ × ℂ`. -/
theorem isFramedSurgery_cover : Clasper.IsFramedSurgery (Manifold.Orientation.euclidean 3)
    (fun i => Canon.solidTorusCover (τ i)) (Manifold.Orientation.euclidean 3) φ
      fun i => Manifold3.reversedCover (σ i) := by
  refine Canon.IsFramedSurgeryGluing.isFramedSurgery ?_
  rwa [Manifold.Orientation.toOther_euclidean]

variable {A : Set Space} (hA : A = (⋃ i, coreCircle (τ i))ᶜ) (ℓ : C(Circle, A))
  {P : ι → C(Circle, A)} (hP : ∀ i z, (P i z : Space) = τ i (z, 1 / 2)) {n : ι → ℤ}
  (hn : circuit ℓ = ∑ i, n i • circuit (P i)) (i : ι)

include hP hn

/-- The linking number of a loop with a new core, run backwards, is the number of parallels. -/
theorem loopLinking_newCore {e : ℝ → Space} (he : ContDiff ℝ 1 e)
    (hep : Function.Periodic e (2 * Real.pi))
    (heσ : ∀ t, e t = Manifold3.reversedCover (σ i) (t, 0))
    (Ψ : C(A, ↥(range e)ᶜ)) (hΨ : ∀ a, (Ψ a : Space) = φ a) :
    Knot.loopLinking he hep (Ψ.comp ℓ) = n i := by
  classical
  obtain ⟨-, -, -, -, -, hσo, hσinj, -⟩ := isFramedSurgery_cover h
  have h1 : ∀ j, Knot.loopLinking he hep (Ψ.comp (P j)) = if j = i then 1 else 0 := fun j => by
    have hPj : ∀ z, ((Ψ.comp (P j)) z : Space) = σ j (1, (1 / 2 : ℝ) * z) := fun z =>
      (hΨ _).trans ((congrArg φ ((hP j z).trans (by simp))).trans (gluing_mul h j one_half_pos z 1))
    split_ifs with hj
    · subst hj
      refine loopLinking_meridian (show IsLocalDiffeomorph _ (𝓡 3) ∞ _ from
        Manifold3.isLocalDiffeomorphAt_reversedCover
          (h.newTube_isLocalDiffeomorph j)).contMDiff.contDiff (fun p q => by
            simp [Manifold3.reversedCover, (h.newTube_isOpenEmbedding j).injective.eq_iff,
              Circle.exp_neg, and_comm]) (hσo j _ ⟨trivial, mem_ball_self one_pos⟩) one_half_pos he
        hep heσ _ fun z => (hPj z).trans ?_
      simp [Manifold3.reversedCover]
    · have hoff : ∀ q : unitInterval × Circle, σ j (1, ((1 - q.1) / 2 : ℝ) * q.2) ∉ range e := by
        rintro q ⟨t, ht⟩
        refine hj ((hσinj i j (t, 0) ⟨trivial, mem_ball_self one_pos⟩
          (0, ((1 - q.1) / 2 : ℝ) * q.2) ⟨trivial, mem_ball_zero_iff.2 ?_⟩).1
            ((heσ t).symm.trans (ht.trans ?_))).1.symm
        · rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
            Real.norm_of_nonneg (div_nonneg (sub_nonneg.2 q.1.2.2) zero_le_two)]
          linarith [q.1.2.1]
        · simp [Manifold3.reversedCover]
      refine (Knot.loopLinking_eq_of_homotopic he hep (ℓ' := ContinuousMap.const Circle
        ⟨_, hoff (1, 1)⟩) ⟨⟨⟨fun q => ⟨_, hoff q⟩, ?_⟩, fun z => Subtype.ext ?_,
          fun z => Subtype.ext ?_⟩⟩).trans (Circle.degree_const (Knot.solidAngleCircle he hep
            ⟨_, hoff (1, 1)⟩))
      · exact ((h.newTube_isOpenEmbedding j).continuous.comp (by fun_prop)).subtype_mk _
      · exact Eq.trans (by simp) (hPj z).symm
      · simp
  rw [loopLinking_eq_sum he hep (m := fun j => Ψ.comp (P j)) (n := n)]
  · simp [h1]
  · rw [← map_circuit, hn, map_sum]
    simp only [map_zsmul, map_circuit]

include hA in
/-- **Linking numbers after a surgery which gives space back.** -/
theorem linkingIntegral_gluing (hℓ : ContDiff ℝ 1 fun t : ℝ => (ℓ (Circle.exp t) : Space))
    {S : Set Space} (hS : IsOpen S) (hSℓ : ∀ z, (ℓ z : Space) ∉ S) (hSi : coreCircle (τ i) ⊆ S)
    (hSj : ∀ j ≠ i, Disjoint (coreCircle (τ j)) S) (m : C(Circle, S)) {y : S}
    (hm : m.Homotopic (ContinuousMap.const Circle y)) (hmi : ∀ z, (m z : Space) ∉ coreCircle (τ i))
    (hms : ContDiff ℝ 1 fun t : ℝ => (m (Circle.exp t) : Space)) :
    Knot.linkingIntegral (fun t => φ (ℓ (Circle.exp t))) (fun t => φ (m (Circle.exp t))) =
      -n i * Knot.linkingIntegral (fun t => τ i (Circle.exp t, 0)) fun t => m (Circle.exp t) := by
  obtain ⟨⟨-, -, hτo, -⟩, -, -, -, -, -, -, hcore, -, -⟩ := isFramedSurgery_cover h
  rw [Canon.tubeCores_solidTorusCover, ← hA] at hcore
  have hτ := h.link.tube i
  have hper : ∀ {k : Circle → Space}, Function.Periodic (fun t => k (Circle.exp t)) (2 * Real.pi) :=
    fun {k} t => congrArg k (Circle.periodic_exp t)
  have hφ : ContDiffOn ℝ 1 φ A := (contMDiffOn_iff_contDiffOn.1 (hA ▸ h.contMDiffOn)).of_le
    ENat.LEInfty.out
  have hSA : ∀ {a}, a ∈ S → a ∉ coreCircle (τ i) → a ∈ A := fun {a} ha hai => by
    rw [hA]
    intro ha'
    obtain ⟨j, hj⟩ := mem_iUnion.1 ha'
    rcases eq_or_ne j i with rfl | hji
    · exact hai hj
    · exact disjoint_left.1 (hSj j hji) hj ha
  -- a thin tube about the old core
  obtain ⟨δ, hδ, hδS⟩ : ∃ δ > 0, ∀ w : ℂ, ‖w‖ < δ → ∀ z, τ i (z, w) ∈ S := by
    have hw := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (0 : ℂ))
      (P := fun w z => τ i (z, w) ∈ S) fun z _ => (hτ.isOpenEmbedding.continuous.comp
        continuous_swap).continuousAt.eventually_mem (hS.mem_nhds (hSi ⟨z, rfl⟩))
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff_ball.1 hw
    exact ⟨δ, hδ, fun w hw z => h w (mem_ball_zero_iff.2 hw) z trivial⟩
  let d : Circle × ball (0 : ℂ) 1 → Space := fun p => τ i (p.1, (δ : ℂ) * p.2)
  have hδ' : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.ne'
  have hd : ∀ p, d p ∈ coreCircle (τ i) ↔ (p.2 : ℂ) = 0 := fun p =>
    ⟨not_imp_not.1 fun hp => notMem_coreCircle h.link i i (mul_ne_zero hδ' hp),
      fun hp => ⟨p.1, congrArg (τ i) (Prod.ext rfl (by rw [hp, mul_zero]))⟩⟩
  have hdS : range d ⊆ S := range_subset_iff.2 fun p => hδS _ (by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
    exact mul_lt_of_lt_one_right hδ (mem_ball_zero_iff.1 p.2.2)) _
  let μ : C(Circle, ↥(S \ coreCircle (τ i))) :=
    ⟨fun z => ⟨d (1, halfCircle z), hdS (mem_range_self _), fun hz =>
      halfCircle_ne_zero z ((hd _).1 hz)⟩,
      (hτ.isOpenEmbedding.continuous.comp (by fun_prop)).subtype_mk _⟩
  have hμ : ∀ z, (μ z : Space) = τ i (1, (δ / 2 : ℝ) * z) := fun z =>
    congrArg (fun w => τ i (1, w)) (by simp [halfCircle]; ring)
  let m' : C(Circle, ↥(S \ coreCircle (τ i))) := ⟨fun z => ⟨m z, (m z).2, hmi z⟩,
    (continuous_subtype_val.comp m.continuous).subtype_mk _⟩
  obtain ⟨k, hk⟩ := exists_eq_zsmul_meridian (K := coreCircle (τ i)) hS
    (isCompact_range (hτ.isOpenEmbedding.continuous.comp
      (by fun_prop : Continuous fun z : Circle => (z, (0 : ℂ))))).isClosed
    (hτ.isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap
      ((Homeomorph.mulLeft₀ (δ : ℂ) hδ').isOpenEmbedding.comp
        isOpen_ball.isOpenEmbedding_subtypeVal))) hdS hd
    (range_subset_iff.2 fun z => ⟨(z, ⟨0, mem_ball_self one_pos⟩), by simp⟩) μ (fun _ => rfl)
    (circuit m') (by
      rw [map_circuit]
      exact circuit_eq_zero y hm)
  have hlk : ∀ {K : ℝ → Space} (hK : ContDiff ℝ 1 K) (hKp : Function.Periodic K (2 * Real.pi))
      (J : C(↥(S \ coreCircle (τ i)), ↥(range K)ᶜ)),
      Knot.loopLinking hK hKp (J.comp m') = k * Knot.loopLinking hK hKp (J.comp μ) :=
    fun hK hKp J => by
      simpa using loopLinking_eq_sum hK hKp (ι := Unit) (m := fun _ => J.comp μ) (n := fun _ => k)
        (by rw [Fintype.sum_unique, ← map_circuit, hk, map_zsmul, map_circuit])
  -- the old core
  let F : ℝ × ℂ → Space := fun p => τ i (Circle.exp p.1, p.2)
  have hF : ContDiff ℝ ∞ F := (isLocalDiffeomorph_comp_exp hτ.isLocalDiffeomorph).contMDiff.contDiff
  have hc : ContDiff ℝ 1 fun t : ℝ => τ i (Circle.exp t, 0) :=
    (hF.of_le ENat.LEInfty.out).comp (contDiff_id.prodMk contDiff_const)
  have hcp := hper (k := fun z => τ i (z, 0))
  let Jc : C(↥(S \ coreCircle (τ i)), ↥(range fun t : ℝ => τ i (Circle.exp t, 0))ᶜ) :=
    ⟨fun a => ⟨a, fun ⟨t, ht⟩ => a.2.2 ⟨Circle.exp t, ht⟩⟩, continuous_subtype_val.subtype_mk _⟩
  have h1 := Knot.loopLinking_mul_eq_linkingIntegral hc hcp hms
    (fun s t e => hmi _ ⟨Circle.exp s, e⟩) (Jc.comp m') fun _ => rfl
  rw [hlk, loopLinking_meridian hF (fun p q => by
    simp [F, hτ.isOpenEmbedding.injective.eq_iff, and_comm])
      (hτo i _ ⟨trivial, mem_ball_self one_pos⟩) (half_pos hδ) hc hcp (fun _ => rfl) _
        fun z => (hμ z).trans (by simp [F])] at h1
  -- the image of the meridian slides to the new core
  have hx : ContDiff ℝ 1 fun t : ℝ => φ (ℓ (Circle.exp t)) := hφ.comp_contDiff hℓ fun t => (ℓ _).2
  have hxp := hper (k := fun z => φ (ℓ z))
  let Jx : C(↥(S \ coreCircle (τ i)), ↥(range fun t : ℝ => φ (ℓ (Circle.exp t)))ᶜ) :=
    ⟨fun a => ⟨φ a, fun ⟨t, ht⟩ => hSℓ (Circle.exp t)
      ((hA ▸ h.injOn) (ℓ (Circle.exp t)).2 (hSA a.2.1 a.2.2) ht ▸ a.2.1)⟩,
      (hφ.continuousOn.comp_continuous continuous_subtype_val
        fun a => hSA a.2.1 a.2.2).subtype_mk _⟩
  have h2 := Knot.loopLinking_mul_eq_linkingIntegral hx hxp
    (γ := fun t => φ (m (Circle.exp t))) (hφ.comp_contDiff hms fun t => hSA (m _).2 (hmi _))
    (fun s t e => (Jx (m' _)).2 ⟨s, e⟩) (Jx.comp m') fun _ => rfl
  let e : ℝ → Space := fun t => Manifold3.reversedCover (σ i) (t, 0)
  have he : ContDiff ℝ 1 e := ((show IsLocalDiffeomorph _ (𝓡 3) ∞ _ from
    Manifold3.isLocalDiffeomorphAt_reversedCover
      (h.newTube_isLocalDiffeomorph i)).contMDiff.contDiff.of_le ENat.LEInfty.out).comp
        (contDiff_id.prodMk contDiff_const)
  have hep : Function.Periodic e (2 * Real.pi) := fun t => by simp [e, Manifold3.reversedCover]
  let Ψ : C(A, ↥(range e)ᶜ) := ⟨fun a => ⟨φ a, fun ⟨t, ht⟩ => hcore i t ⟨a, a.2, ht.symm⟩⟩,
    hφ.continuousOn.domRestrict.subtype_mk _⟩
  have hoff : ∀ r ∈ Icc 0 (δ / 2), ∀ z : Circle,
      σ i (z, (r : ℂ)) ∉ range fun t : ℝ => φ (ℓ (Circle.exp t)) := by
    rintro r ⟨hr, hr'⟩ z
    rcases hr.eq_or_lt with rfl | hr
    · rintro ⟨t, ht⟩
      refine hcore i (-Complex.arg z) ⟨_, (ℓ (Circle.exp t)).2, ht.trans ?_⟩
      simp [Manifold3.reversedCover, Circle.exp_arg]
    · have hrz := gluing_mul h i hr 1 z
      rw [Circle.coe_one, mul_one] at hrz
      rw [← hrz]
      exact (Jx ⟨_, hδS _ (by
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
        linarith) 1, notMem_coreCircle h.link i i
          (mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') z.coe_ne_zero)⟩).2
  have hoff₀ : ∀ z : Circle, σ i (z, 0) ∉ range fun t : ℝ => φ (ℓ (Circle.exp t)) := fun z => by
    simpa using hoff 0 ⟨le_rfl, (half_pos hδ).le⟩ z
  let E : C(Circle, ↥(range fun t : ℝ => φ (ℓ (Circle.exp t)))ᶜ) :=
    ⟨fun z => ⟨σ i (z⁻¹, 0), hoff₀ _⟩,
      ((h.newTube_isOpenEmbedding i).continuous.comp (by fun_prop)).subtype_mk fun _ => hoff₀ _⟩
  have h3 : (Jx.comp μ).Homotopic (E.comp (Circle.zpowMap (-1))) := by
    refine ⟨⟨⟨fun q => ⟨σ i (q.2, ((1 - q.1) * (δ / 2) : ℝ)), hoff _ ⟨?_, ?_⟩ _⟩,
      ((h.newTube_isOpenEmbedding i).continuous.comp (by fun_prop)).subtype_mk _⟩,
      fun z => Subtype.ext ?_, fun z => Subtype.ext ?_⟩⟩
    · exact mul_nonneg (sub_nonneg.2 q.1.2.2) (half_pos hδ).le
    · exact mul_le_of_le_one_left (half_pos hδ).le (by linarith [q.1.2.1])
    · refine Eq.trans ?_ ((gluing_mul h i (half_pos hδ) 1 z).symm.trans (congrArg φ (hμ z).symm))
      simp
    · show _ = σ i ((z ^ (-1 : ℤ))⁻¹, 0)
      simp
  rw [hlk, Knot.loopLinking_eq_of_homotopic hx hxp h3, Knot.loopLinking_comp,
    show Circle.degree (Circle.zpowMap (-1)) = -1 from Circle.degree_zpow (-1),
    loopLinking_symm hx hxp he hep (k := fun z => φ (ℓ z)) (k' := fun z => σ i (z⁻¹, 0))
      (fun _ => rfl) (fun t => by simp [e, Manifold3.reversedCover, Circle.exp_neg]) E
      (fun _ => rfl) (Ψ.comp ℓ) fun _ => rfl,
    loopLinking_newCore h ℓ hP hn i he hep (fun _ => rfl) Ψ fun _ => rfl] at h2
  rw [← h2, ← h1]
  push_cast
  ring

end Gluing

/-- **Linking numbers after a surgery on two components which gives space back.**  If a parallel of
the first component does not link it, the linking number of the two images is determined by those
with closed curves `k` in the two components. -/
theorem linkingIntegral_gluing_mul {τ σ : Bool → Circle × ℂ → Space} {φ : Space → Space}
    (h : IsFramedSurgeryGluing (standardOrientation 3) (standardOrientation 3) τ σ φ)
    {k : Bool → Circle → Space} (hk : ∀ b, Continuous (k b))
    (hks : ∀ b, ContDiff ℝ 1 fun t : ℝ => k b (Circle.exp t))
    (hkτ : ∀ b z, k b z ∈ coreCircle (τ b))
    (hP : ∀ hp, ∀ E : C(Circle, ↥(range fun t : ℝ => k false (Circle.exp t))ᶜ),
      (∀ z, (E z : Space) = τ false (z, 1 / 2)) → Knot.loopLinking (hks false) hp E = 0)
    (x : C(Circle, ↥(⋃ b, coreCircle (τ b))ᶜ))
    (hx : ContDiff ℝ 1 fun t : ℝ => (x (Circle.exp t) : Space))
    (m : C(Circle, ↥(coreCircle (τ false) ∪ range fun z => (x z : Space))ᶜ))
    {y : ↥(coreCircle (τ false) ∪ range fun z => (x z : Space))ᶜ}
    (hm : m.Homotopic (ContinuousMap.const Circle y))
    (hmi : ∀ z, (m z : Space) ∉ coreCircle (τ true))
    (hms : ContDiff ℝ 1 fun t : ℝ => (m (Circle.exp t) : Space)) :
    Knot.linkingIntegral (fun t => φ (x (Circle.exp t))) (fun t => φ (m (Circle.exp t))) *
        Knot.linkingIntegral (fun t => k false (Circle.exp t)) (fun t => k true (Circle.exp t)) =
      -(Knot.linkingIntegral (fun t => k false (Circle.exp t)) (fun t => x (Circle.exp t)) *
        Knot.linkingIntegral (fun t => k true (Circle.exp t)) fun t => m (Circle.exp t)) := by
  have hτ := h.link.tube
  have hτc : ∀ b (w : ℂ), Continuous fun z => τ b (z, w) := fun b w =>
    (hτ b).isOpenEmbedding.continuous.comp (by fun_prop)
  have hτs : ContDiff ℝ 1 fun t : ℝ => τ true (Circle.exp t, 0) :=
    ((isLocalDiffeomorph_comp_exp (hτ true).isLocalDiffeomorph).contMDiff.contDiff.of_le
      ENat.LEInfty.out).comp (contDiff_id.prodMk contDiff_const)
  have hp : Function.Periodic (fun t => k false (Circle.exp t)) (2 * Real.pi) := fun t =>
    congrArg (k false) (Circle.periodic_exp t)
  let P : Bool → C(Circle, ↥(⋃ b, coreCircle (τ b))ᶜ) := fun b =>
    ⟨fun z => ⟨τ b (z, 1 / 2), fun hm => by
      obtain ⟨c, hc⟩ := mem_iUnion.1 hm
      exact notMem_coreCircle h.link b c (by norm_num) hc⟩, (hτc b _).subtype_mk _⟩
  obtain ⟨n, hn⟩ := exists_eq_sum_parallels h rfl x P fun _ _ => rfl
  have hoff : ∀ q, τ true q ∉ range fun t : ℝ => k false (Circle.exp t) := by
    rintro q ⟨t, ht⟩
    exact disjoint_left.1 (h.link.disjoint (show true ≠ false by decide)) ⟨q, rfl⟩
      (ht ▸ Canon.coreCircle_subset_range _ (hkτ false _))
  have key := linkingIntegral_gluing h rfl x (fun _ _ => rfl) hn true hx
    (S := (coreCircle (τ false) ∪ range fun z => (x z : Space))ᶜ)
    ((isCompact_range (hτc false 0)).union (isCompact_range
      (continuous_subtype_val.comp x.continuous))).isClosed.isOpen_compl
    (fun z hz => hz (Or.inr ⟨z, rfl⟩)) (fun a ha hz => hz.elim (fun hz => disjoint_left.1
      (h.link.disjoint (show true ≠ false by decide)) (Canon.coreCircle_subset_range _ ha)
        (Canon.coreCircle_subset_range _ hz))
      fun ⟨z, hz⟩ => (x z).2 (mem_iUnion.2 ⟨true, (congrArg (· ∈ _) hz).mpr ha⟩)) (fun j hj => by
      obtain rfl := Bool.eq_false_iff.2 hj
      exact disjoint_compl_right.mono_left subset_union_left) m hm hmi hms
  obtain ⟨β, hβ⟩ := exists_circleMap (f := k true) (p := fun _ _ => True) (hτc true 0)
    (fun z w e => congrArg Prod.fst ((hτ true).isOpenEmbedding.injective e)) (hk true) fun z => by
      obtain ⟨w, hw⟩ := hkτ true z
      exact ⟨w, hw, trivial⟩
  have h1 := linkingIntegral_comp_circleMap (k' := k true) (ℓ := fun z => (m z : Space))
    (ℓ' := fun z => (m z : Space)) (hτc true 0) (continuous_subtype_val.comp m.continuous) hτs
    (hks true) hms hms (fun z w e => hmi w ⟨z, e⟩) β (.id _) (fun z => (hβ z).1) fun _ => rfl
  have h2 := linkingIntegral_comp_circleMap (k' := k false) (ℓ' := k true) (hk false) (hτc true 0)
    (hks false) (hks false) hτs (hks true) (fun z w e => by
      obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      exact hoff _ ⟨t, e⟩) (.id _) β (fun _ => rfl) fun z => (hβ z).1
  let J : C(↥(⋃ b, coreCircle (τ b))ᶜ, ↥(range fun t : ℝ => k false (Circle.exp t))ᶜ) :=
    ⟨fun a => ⟨a, fun ⟨t, ht⟩ => a.2 (mem_iUnion.2 ⟨false, ht ▸ hkτ false _⟩)⟩,
      continuous_subtype_val.subtype_mk _⟩
  let E : C(Circle, ↥(range fun t : ℝ => k false (Circle.exp t))ᶜ) :=
    ⟨fun z => ⟨τ true (z, 0), hoff _⟩, (hτc true 0).subtype_mk fun _ => hoff _⟩
  have h3 : (J.comp (P true)).Homotopic E :=
    ⟨⟨⟨fun q => ⟨τ true (q.2, ((1 - q.1) / 2 : ℝ)), hoff _⟩,
      ((hτ true).isOpenEmbedding.continuous.comp (by fun_prop)).subtype_mk _⟩,
      fun z => Subtype.ext (by simp [J, P]), fun z => Subtype.ext (by simp [E])⟩⟩
  have h4 := Knot.loopLinking_mul_eq_linkingIntegral (hks false) hp hx
    (fun s t e => (J (x _)).2 ⟨s, e⟩) (J.comp x) fun _ => rfl
  have h5 := Knot.loopLinking_mul_eq_linkingIntegral (hks false) hp hτs
    (fun s t e => hoff _ ⟨s, e⟩) E fun _ => rfl
  rw [loopLinking_eq_sum (hks false) hp (m := fun b => J.comp (P b)) (n := n) (by
      rw [← map_circuit, hn, map_sum]
      simp only [map_zsmul, map_circuit]), Fintype.sum_bool, hP hp (J.comp (P false)) fun _ => rfl,
    Knot.loopLinking_eq_of_homotopic _ hp h3] at h4
  rw [Circle.degree_id] at h1 h2
  rw [key, h1, h2, ← h4, ← h5]
  push_cast
  ring

end FurtherTheorems.LMOFunctor

end
