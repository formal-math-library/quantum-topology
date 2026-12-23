/-
The parallels of a surgery in space which gives space back, and linking numbers with its cores.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Cutting.PieceLink
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.FiniteTypeFoundations.Topology.TubeFirstHomology
import Canon.Lemmas.Knot.LoopLinking
import Canon.Lemmas.Manifold.CircleExp

/-!
# Linking numbers in a surgery which gives space back

If surgery on a framed link in space gives space again, the parallels of its components become
meridians.  So they generate the first homology of the complement of the link.  Linking numbers
with a curve are read on these classes.

## Main results

* `FurtherTheorems.LMOFunctor.loopLinking_eq_sum`: linking numbers are additive on classes.
* `FurtherTheorems.LMOFunctor.loopLinking_symm`: they are symmetric.
* `FurtherTheorems.LMOFunctor.exists_eq_sum_parallels`: the parallels generate.
-/

open Set Metric Topology AlgebraicTopology SingularHomology FiniteTypeFoundations
open Canon (coreCircle IsFramedLinkTubes IsFramedSurgeryGluing exchangeCircles standardOrientation)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.LMOFunctor

section Classes

variable {K : ℝ → Space} (hK : ContDiff ℝ 1 K) (hp : Function.Periodic K (2 * Real.pi))

/-- The linking number with a curve is additive on homology classes. -/
theorem loopLinking_eq_sum {ι : Type*} [Fintype ι] {ℓ : C(Circle, ↥(range K)ᶜ)}
    {m : ι → C(Circle, ↥(range K)ᶜ)} {n : ι → ℤ} (h : circuit ℓ = ∑ i, n i • circuit (m i)) :
    Knot.loopLinking hK hp ℓ = ∑ i, n i * Knot.loopLinking hK hp (m i) := by
  let E : integralH1 Circle ≃ₗ[ℤ] ℤ :=
    Hurewicz.circleHomologyOneEquiv (ULift.moduleEquiv (R := ℤ) (M := ℤ))
  have hE : ∀ ℓ, E (integralH1.map (Knot.solidAngleCircle hK hp) (circuit ℓ)) =
      Knot.loopLinking hK hp ℓ := fun ℓ => by
    rw [map_circuit]
    exact circleHomologyOneEquiv_circuit _
  rw [← hE, h, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, map_zsmul, hE, smul_eq_mul]

end Classes

/-- Linking numbers are symmetric. -/
theorem loopLinking_symm {k k' : Circle → Space} {c c' : ℝ → Space} (hc : ContDiff ℝ 1 c)
    (hp : Function.Periodic c (2 * Real.pi)) (hc' : ContDiff ℝ 1 c')
    (hp' : Function.Periodic c' (2 * Real.pi)) (hk : ∀ t, c t = k (Circle.exp t))
    (hk' : ∀ t, c' t = k' (Circle.exp t)) (ℓ' : C(Circle, ↥(range c)ᶜ))
    (hℓ' : ∀ z, (ℓ' z : Space) = k' z) (ℓ : C(Circle, ↥(range c')ᶜ))
    (hℓ : ∀ z, (ℓ z : Space) = k z) :
    Knot.loopLinking hc hp ℓ' = Knot.loopLinking hc' hp' ℓ := by
  have hne : ∀ s t, c s ≠ c' t := fun s t e =>
    (ℓ' (Circle.exp t)).2 ⟨s, e.trans ((hk' t).trans (hℓ' _).symm)⟩
  have h := Knot.loopLinking_mul_eq_linkingIntegral hc hp hc' hne ℓ'
    fun s => (hℓ' _).trans (hk' _).symm
  have h' := Knot.loopLinking_mul_eq_linkingIntegral hc' hp' hc (fun s t e => hne t s e.symm) ℓ
    fun s => (hℓ _).trans (hk _).symm
  rw [← Knot.linkingIntegral_symm hc hc' hne, ← h] at h'
  exact_mod_cast (mul_right_cancel₀ (by positivity) h').symm

/-- A tube read along the line which covers its core is a local diffeomorphism. -/
theorem isLocalDiffeomorph_comp_exp {τ : Circle × ℂ → Space}
    (hτ : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ τ) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ fun p : ℝ × ℂ => τ (Circle.exp p.1, p.2) := by
  have h : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
      (Prod.map Circle.exp (id : ℂ → ℂ)) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact Manifold.isLocalDiffeomorph_circleExp.prodMap
      (Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph
  exact fun p => (h p).comp _ _ (hτ _)

/-- Off their cores the tubes of a framed link do not meet the link. -/
theorem notMem_coreCircle {ι : Type} {τ : ι → Circle × ℂ → Space}
    (h : IsFramedLinkTubes (standardOrientation 3) τ) (i j : ι) {q : Circle × ℂ} (hq : q.2 ≠ 0) :
    τ i q ∉ coreCircle (τ j) := by
  rintro ⟨z, hz⟩
  rcases eq_or_ne i j with rfl | hij
  · exact hq (congrArg Prod.snd ((h.tube i).isOpenEmbedding.injective hz)).symm
  · exact disjoint_left.1 (h.disjoint hij) (mem_range_self q) ⟨_, hz⟩

/-- Off the core of the solid torus, exchanging the circles twice does nothing. -/
theorem exchangeCircles_exchangeCircles {q : Circle × ℂ} (hq : q.2 ≠ 0) :
    exchangeCircles (exchangeCircles q) = q := by
  refine Prod.ext ?_ ?_
  · show Circle.exp (Complex.arg (‖q.2‖ * (q.1 : ℂ))) = q.1
    rw [Complex.arg_real_mul _ (norm_pos_iff.2 hq), Circle.exp_arg]
  · show (‖(‖q.2‖ : ℂ) * (q.1 : ℂ)‖ : ℂ) * (Circle.exp q.2.arg : ℂ) = q.2
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_norm, Circle.coe_exp,
      Complex.norm_mul_exp_arg_mul_I]

/-- **The parallels generate.**  After a surgery in space whose result is again space, the parallels
of the tubes generate the first homology of the complement of the cores. -/
theorem exists_eq_sum_parallels {ι : Type} [Fintype ι] {τ σ : ι → Circle × ℂ → Space}
    {φ : Space → Space}
    (h : IsFramedSurgeryGluing (standardOrientation 3) (standardOrientation 3) τ σ φ)
    {A : Set Space} (hA : A = (⋃ i, coreCircle (τ i))ᶜ) (μ : C(Circle, A)) (P : ι → C(Circle, A))
    (hP : ∀ i z, (P i z : Space) = τ i (z, 1 / 2)) :
    ∃ n : ι → ℤ, circuit μ = ∑ i, n i • circuit (P i) := by
  let A' := (⋃ i, coreCircle (σ i))ᶜ
  have hA' : IsOpen A := hA ▸ (isClosed_iUnion_of_finite fun i => (isCompact_range
    ((h.link.tube i).isOpenEmbedding.continuous.comp (by fun_prop : Continuous fun z : Circle =>
      (z, (0 : ℂ))))).isClosed).isOpen_compl
  have hc : ContinuousOn φ A := hA ▸ h.contMDiffOn.continuousOn
  have hinj : InjOn φ A := hA ▸ h.injOn
  have him : φ '' A = A' := hA ▸ h.image_compl
  let Φ : C(A, A') := ⟨fun x => ⟨φ x, him.subset (mem_image_of_mem φ x.2)⟩,
    hc.domRestrict.subtype_mk _⟩
  have hbij : Function.Bijective Φ := by
    refine ⟨fun x y e => Subtype.ext (hinj x.2 y.2 (congrArg Subtype.val e)), fun y => ?_⟩
    obtain ⟨x, hx, e⟩ := him.ge y.2
    exact ⟨⟨x, hx⟩, Subtype.ext e⟩
  have hopen : IsOpenMap Φ := fun U hU => by
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hU
    refine isOpen_induced_iff.2 ⟨φ '' (A ∩ W), ?_, ?_⟩
    · exact Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl (hA'.inter hW)
        (hc.mono inter_subset_left) (hinj.mono inter_subset_left)
    · ext y
      constructor
      · rintro ⟨x, hx, e⟩
        exact ⟨⟨x, hx.1⟩, hx.2, Subtype.ext e⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, ⟨x.2, hx⟩, rfl⟩
  let e : A ≃ₜ A' := (Equiv.ofBijective Φ hbij).toHomeomorphOfContinuousOpen Φ.continuous hopen
  have hoff : ∀ i (q : Circle × ℂ), q.2 ≠ 0 →
      τ i (exchangeCircles q) ∈ (⋃ i, coreCircle (τ i))ᶜ ∧ φ (τ i (exchangeCircles q)) = σ i q := by
    intro i q hq
    have hq' : (exchangeCircles q).2 ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hq)) q.1.coe_ne_zero
    refine ⟨fun hm => ?_, (h.gluing i _ _ hq').trans
      (congrArg (σ i) (exchangeCircles_exchangeCircles hq))⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hm
    exact notMem_coreCircle h.link i j hq' hj
  have hcore : ∀ i (q : Circle × ℂ), σ i q ∈ coreCircle (σ i) ↔ q.2 = 0 := fun i q =>
    ⟨fun ⟨z, hz⟩ => by rw [← (h.newTube_isOpenEmbedding i).injective hz],
      fun hq => ⟨q.1, congrArg (σ i) (Prod.ext rfl hq.symm)⟩⟩
  have hnew : ∀ i j (q : Circle × ℂ), q.2 ≠ 0 → σ i q ∉ coreCircle (σ j) := fun i j q hq hm => by
    rw [← (hoff i q hq).2] at hm
    exact (h.image_compl.subset (mem_image_of_mem φ (hoff i q hq).1)) (mem_iUnion.2 ⟨j, hm⟩)
  have hdisj : ∀ i j, i ≠ j → ∀ q q', σ i q ≠ σ j q' := fun i j hij q q' e' => by
    rcases eq_or_ne q.2 0 with hq | hq
    · rcases eq_or_ne q'.2 0 with hq' | hq'
      · exact disjoint_left.1 (h.newTube_disjoint hij) ((hcore i q).2 hq)
          (e' ▸ (hcore j q').2 hq')
      · exact hnew j i q' hq' (e' ▸ (hcore i q).2 hq)
    · rcases eq_or_ne q'.2 0 with hq' | hq'
      · exact hnew i j q hq (e' ▸ (hcore j q').2 hq')
      · rw [← (hoff i q hq).2, ← (hoff j q' hq').2] at e'
        exact disjoint_left.1 (h.link.disjoint hij) (mem_range_self _)
          ⟨_, (h.injOn (hoff i q hq).1 (hoff j q' hq').1 e').symm⟩
  obtain ⟨n, hn⟩ := exists_eq_sum_meridians (T := univ) (L := fun i => coreCircle (σ i))
    (d := fun i (p : Circle × ball (0 : ℂ) 1) => σ i (p.1, (p.2 : ℂ))) isOpen_univ
    (fun i => (isCompact_range ((h.newTube_isOpenEmbedding i).continuous.comp
      (by fun_prop : Continuous fun z : Circle => (z, (0 : ℂ))))).isClosed)
    (fun i => (h.newTube_isOpenEmbedding i).comp
      (IsOpenEmbedding.id.prodMap isOpen_ball.isOpenEmbedding_subtypeVal))
    (fun i j hij => disjoint_left.2 fun _ ⟨p, hp⟩ ⟨q, hq⟩ => hdisj i j hij _ _ (hp.trans hq.symm))
    (fun _ => subset_univ _) (fun i p => hcore i _)
    (fun i => range_subset_iff.2 fun z => ⟨(z, ⟨0, mem_ball_self one_pos⟩), rfl⟩)
    (compl_eq_univ_sdiff _) (fun _ _ => trivial) (fun i => Φ.comp (P i)) (fun i z => by
      show φ (P i z) = σ i (1, (1 / 2 : ℂ) * z)
      rw [hP, h.gluing i z _ (by norm_num)]
      refine congrArg (σ i) (Prod.ext ?_ ?_)
      · simpa [exchangeCircles] using
          congrArg Circle.exp (Complex.arg_ofReal_of_nonneg (x := 1 / 2) (by norm_num))
      · simp [exchangeCircles]) (integralH1.map Φ (circuit μ)) (by
      rw [map_circuit, map_circuit]
      refine circuit_eq_zero ⟨0, trivial⟩ ⟨⟨⟨fun p => ⟨(1 - (p.1 : ℝ)) • φ (μ p.2), trivial⟩,
        Continuous.subtype_mk ((by fun_prop : Continuous fun p : unitInterval × Circle =>
          1 - (p.1 : ℝ)).smul
            (continuous_subtype_val.comp ((Φ.comp μ).continuous.comp continuous_snd))) _⟩,
        fun z => Subtype.ext ?_, fun z => Subtype.ext ?_⟩⟩
      · simp
        rfl
      · simp)
  refine ⟨n, ?_⟩
  have hinv : ∀ x, integralH1.map (e.symm : C(A', A)) (integralH1.map Φ x) = x := fun x => by
    rw [← integralH1.map_comp_apply, show (e.symm : C(A', A)).comp Φ = ContinuousMap.id _ from
      ContinuousMap.ext e.symm_apply_apply, integralH1.map_id, LinearMap.id_apply]
  rw [← hinv (circuit μ), hn, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, ← map_circuit, hinv]

end FurtherTheorems.LMOFunctor

end
