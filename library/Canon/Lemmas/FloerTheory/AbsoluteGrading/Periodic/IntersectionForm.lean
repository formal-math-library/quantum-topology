/-
The intersection form on the rational homology classes of a surface, read on maps to the circle.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.DualClass
import Canon.Lemmas.FloerTheory.GradingAgreement.DualSpan
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The intersection form of a surface

For a field `K` of characteristic zero the first homology of a closed surface with coefficients
in `K` is the space of functionals on the classes of maps to the circle, a closed curve going to
its degrees.  If the surface has a dual pair of attaching systems, the classes of their circles
form a basis, and there is one alternating nondegenerate form on this space with the value
`deg_δ u` on the classes of `γ`, `δ` whenever `u` is dual to `γ`; on crossing embedded circles it
is the algebraic intersection number.  The circles of each of the systems span a Lagrangian.

## Main definitions

* `FloerTheory.AbsoluteGrading.circleClass`: the class of a closed curve.
* `FloerTheory.AbsoluteGrading.IsIntersectionForm`: the defining property of the form.

## Main results

* `FloerTheory.AbsoluteGrading.exists_intersectionForm`: existence.
* `FloerTheory.AbsoluteGrading.IsIntersectionForm.apply_eq_algebraicIntersection`: crossing circles.
* `FloerTheory.AbsoluteGrading.IsIntersectionForm.orthogonal_span_eq`: systems span Lagrangians.
-/

open scoped Manifold ContDiff
open Set Function Module Bruschlinsky HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerTheory.GradingAgreement

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] (K : Type*) [Field K]

/-- The class of a closed curve: the functional of its degrees. -/
def circleClass (γ : C(Circle, S)) : H1 S →ₗ[ℤ] K :=
  (Int.castAddHom K).toIntLinearMap ∘ₗ degree γ

omit [ChartedSpace ℂ S] in
/-- The value of the class of a closed curve. -/
@[simp]
theorem circleClass_apply (γ : C(Circle, S)) (u : H1 S) : circleClass K γ u = (degree γ u : K) :=
  rfl

/-- The form `Q` is the intersection form: the classes of embedded circles `γ`, `δ` have as
product the degree along `δ` of each class dual to `γ`. -/
def IsIntersectionForm (Q : LinearMap.BilinForm K (H1 S →ₗ[ℤ] K)) : Prop :=
  ∀ γ δ (hγ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ)
    (hδ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ δ) (u : H1 S), IsDualClass γ u →
      Q (circleClass K (circleMap hγ)) (circleClass K (circleMap hδ)) =
        (degree (circleMap hδ) u : K)

variable [RiemannSurface S] [CompactSpace S] [CharZero K] {d : ℕ} {b c : Fin d → Circle → S}
  {z : S}

omit [RiemannSurface S] [CompactSpace S] in
/-- Two circles with one crossing, which is transverse, have intersection number `±1`. -/
theorem algebraicIntersection_mul_self_of_meet_once {γ δ : Circle → S}
    (hγ : Function.Injective γ) (hδ : Function.Injective δ) {p : S}
    (hp : range γ ∩ range δ = {p}) (htr : ∀ s t, γ s = δ t → crossingSign γ δ s t ≠ 0) :
    algebraicIntersection γ δ * algebraicIntersection γ δ = 1 := by
  obtain ⟨⟨s, hs⟩, t, ht⟩ : p ∈ range γ ∩ range δ := hp ▸ rfl
  have hset : {q : Circle × Circle | γ q.1 = δ q.2} = {(s, t)} := by
    ext q
    refine ⟨fun (h : γ q.1 = δ q.2) => ?_, fun h => by rw [mem_singleton_iff.1 h]; exact hs.trans ht.symm⟩
    have h' : γ q.1 ∈ ({p} : Set S) := hp ▸ ⟨mem_range_self _, q.2, h.symm⟩
    exact Prod.ext (hγ (h'.trans hs.symm)) (hδ ((h.symm.trans h').trans ht.symm))
  rw [algebraicIntersection, hset, finsum_mem_singleton]
  have := htr s t (hs.trans ht.symm)
  rcases lt_or_gt_of_ne (show (starRingEnd ℂ (velocity γ s) * velocity δ t).im ≠ 0 from
    fun h0 => this (by simp [crossingSign, h0])) with h | h
  · rw [crossingSign, sign_neg h]; rfl
  · rw [crossingSign, sign_pos h]; rfl

omit [RiemannSurface S] [CompactSpace S] in
/-- Disjoint circles have intersection number zero. -/
theorem algebraicIntersection_eq_zero_of_disjoint {γ δ : Circle → S}
    (h : Disjoint (range γ) (range δ)) : algebraicIntersection γ δ = 0 := by
  rw [algebraicIntersection, show {q : Circle × Circle | γ q.1 = δ q.2} = ∅ from
    eq_empty_of_forall_notMem fun q hq => disjoint_left.1 h (mem_range_self q.1) ⟨q.2, hq.symm⟩,
    finsum_mem_empty]

/-- **The intersection form exists** on a surface with a dual pair of attaching systems, and the
space of classes has the dimension twice the genus. -/
theorem exists_intersectionForm (hS : Surface.IsOfType S d 0 0) (h : IsDualPair b c)
    (hb : IsAttachingFamily b z) (hc : IsAttachingFamily c z) :
    ∃ Q : LinearMap.BilinForm K (H1 S →ₗ[ℤ] K), IsIntersectionForm K Q ∧ Q.IsAlt ∧
      Q.Nondegenerate ∧ FiniteDimensional K (H1 S →ₗ[ℤ] K) ∧
        finrank K (H1 S →ₗ[ℤ] K) = 2 * d := by
  classical
  obtain ⟨v, hvb, hvc⟩ := h.exists_dual_classes hb hc
  obtain ⟨w, hwc, hwb⟩ := h.symm.exists_dual_classes hc hb
  obtain ⟨hfin, -, hrk⟩ := hS.finrank_H1
  set e : Fin d ⊕ Fin d → Circle → S := Sum.elim b c
  have he : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (e k) := by
    rintro (k | k); exacts [hb.1 k, hc.1 k]
  set x : Fin d ⊕ Fin d → H1 S := Sum.elim v w
  have hex : ∀ k l, degree (circleMap (he k)) (x l) = if k = l then 1 else 0 := by
    rintro (k | k) (l | l) <;> simp [e, x, circleMap, hvb, hvc, hwb, hwc]
  choose u hu hu0 using fun k => exists_isDualClass (he k)
  -- every functional is the combination of the circles with its values at the dual classes
  have hdec : ∀ φ : H1 S →ₗ[ℤ] K, φ = ∑ k, φ (x k) • circleClass K (circleMap (he k)) := by
    intro φ
    set E : H1 S →ₗ[ℤ] Fin d ⊕ Fin d → ℤ := LinearMap.pi fun k => degree (circleMap (he k))
    set R : (Fin d ⊕ Fin d → ℤ) →ₗ[ℤ] H1 S := Fintype.linearCombination ℤ x
    have hER : ∀ n, E (R n) = n := fun n => funext fun k => by
      simp only [E, R, LinearMap.pi_apply, Fintype.linearCombination_apply, map_sum, map_zsmul,
        hex, smul_eq_mul, mul_ite, mul_one, mul_zero]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have hker : finrank ℤ (LinearMap.ker E) = 0 := by
      have h := Submodule.finrank_quotient_add_finrank (LinearMap.ker E)
      rw [(E.quotKerEquivOfSurjective fun n => ⟨R n, hER n⟩).finrank_eq, hrk rfl,
        Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at h
      omega
    refine LinearMap.ext fun y => ?_
    obtain ⟨m, hm, hmy⟩ := finrank_eq_zero_iff.1 hker
      ⟨y - R (E y), by simp [hER]⟩
    have h0 : φ (y - R (E y)) = 0 := by
      have h1 : m • (y - R (E y)) = 0 := congrArg Subtype.val hmy
      exact (smul_eq_zero.1 ((map_zsmul φ m _).symm.trans (by rw [h1, map_zero]))).resolve_left hm
    rw [map_sub, sub_eq_zero] at h0
    rw [h0]
    simp [R, E, Fintype.linearCombination_apply, map_sum, LinearMap.sum_apply, zsmul_eq_mul,
      mul_comm]
  let B : (Fin d ⊕ Fin d → K) ≃ₗ[K] (H1 S →ₗ[ℤ] K) :=
    { toFun := fun n => ∑ k, n k • circleClass K (circleMap (he k))
      invFun := fun φ k => φ (x k)
      map_add' := fun n n' => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r n => by simp [Finset.smul_sum, smul_smul]
      left_inv := fun n => funext fun l => by
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, circleClass_apply, hex, smul_eq_mul,
          apply_ite (Int.cast : ℤ → K), Int.cast_one, Int.cast_zero, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, if_true]
      right_inv := fun φ => (hdec φ).symm }
  have hfd : FiniteDimensional K (H1 S →ₗ[ℤ] K) := B.finiteDimensional
  let Q : LinearMap.BilinForm K (H1 S →ₗ[ℤ] K) := LinearMap.mk₂ K
    (fun φ ψ => ∑ k, φ (x k) * ψ (u k))
    (fun φ φ' ψ => by simp [add_mul, Finset.sum_add_distrib])
    (fun r φ ψ => by simp [Finset.mul_sum, mul_assoc, mul_add])
    (fun φ ψ ψ' => by simp [mul_add, Finset.sum_add_distrib])
    fun r φ ψ => by simp [Finset.mul_sum, mul_left_comm, mul_add]
  have hQ : ∀ φ ψ, Q φ ψ = ∑ k, φ (x k) * ψ (u k) := fun φ ψ => rfl
  have hskew : ∀ k l, degree (circleMap (he l)) (u k) = -degree (circleMap (he k)) (u l) :=
    fun k l => (hu k).degree_eq_neg (hu l) (he k) (he l)
  have halt : Q.IsAlt := fun φ => by
    have hsum : ∀ y, φ y = ∑ l, φ (x l) * (degree (circleMap (he l)) y : K) := fun y => by
      have := LinearMap.congr_fun (hdec φ) y
      simpa [LinearMap.sum_apply] using this
    have h1 : Q φ φ = ∑ k, ∑ l, φ (x k) * φ (x l) * (degree (circleMap (he l)) (u k) : K) := by
      rw [hQ]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hsum (u k), Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => (mul_assoc _ _ _).symm
    have h2 : Q φ φ = -Q φ φ := by
      conv_rhs => rw [h1, Finset.sum_comm]
      rw [h1, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hskew k l]
      push_cast
      ring
    linear_combination (1 / 2 : K) * h2
  refine ⟨Q, fun γ δ hγ hδ t ht => ?_, halt, ?_, hfd, ?_⟩
  · obtain ⟨s, hs, -⟩ := exists_isDualClass hδ
    have h1 : (degree (circleMap hγ) s : K) =
        ∑ k, circleClass K (circleMap hγ) (x k) * (degree (circleMap (he k)) s : K) := by
      have := LinearMap.congr_fun (hdec (circleClass K (circleMap hγ))) s
      simpa [LinearMap.sum_apply] using this
    rw [hQ, ht.degree_eq_neg hs hγ hδ, Int.cast_neg, h1, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [circleClass_apply K (circleMap hδ), (hu k).degree_eq_neg hs (he k) hδ]
    push_cast
    ring
  · -- the circles of the pair cross their partners once
    refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
      (LinearMap.BilinForm.IsAlt.isRefl halt)).2 fun φ hφ => ?_
    rw [hdec φ]
    refine Finset.sum_eq_zero fun k _ => ?_
    suffices φ (x k) = 0 by rw [this, zero_smul]
    have hz : ∀ k l, Disjoint (range (e k)) (range (e l)) → degree (circleMap (he l)) (u k) = 0 :=
      fun k l hkl => by
        rw [hu k (e l) (he l) fun s t hst =>
          absurd ⟨t, hst.symm⟩ (disjoint_left.1 hkl (mem_range_self s))]
        exact algebraicIntersection_eq_zero_of_disjoint hkl
    have hM : ∀ k l, degree (circleMap (he l)) (u k) ≠ 0 → l = k.swap := by
      rintro (k | k) (l | l) hne
      · exfalso
        refine hne ?_
        rcases eq_or_ne k l with rfl | hkl
        exacts [hu0 _, hz _ _ (hb.isCurveFamily.disjoint hkl)]
      · by_contra hne'
        exact hne (hz _ _ (h.disjoint k l fun e => hne' (by subst e; rfl)))
      · by_contra hne'
        exact hne (hz _ _ (h.symm.disjoint k l fun e => hne' (by subst e; rfl)))
      · exfalso
        refine hne ?_
        rcases eq_or_ne k l with rfl | hkl
        exacts [hu0 _, hz _ _ (hc.isCurveFamily.disjoint hkl)]
    have hunit : ∀ k, degree (circleMap (he k.swap)) (u k) ≠ 0 := by
      rintro (k | k) h0
      · obtain ⟨p, hp⟩ := h.meet_once k
        have h1 := algebraicIntersection_mul_self_of_meet_once (hb.isCurveFamily.injective k)
          (hc.isCurveFamily.injective k) hp (h.transverse k k)
        rw [show algebraicIntersection (b k) (c k) = degree (circleMap (he (Sum.inr k)))
          (u (Sum.inl k)) from (hu (Sum.inl k) (c k) (he (Sum.inr k)) (h.transverse k k)).symm] at h1
        simp only [Sum.swap_inl] at h0
        simp [h0] at h1
      · obtain ⟨p, hp⟩ := h.symm.meet_once k
        have h1 := algebraicIntersection_mul_self_of_meet_once (hc.isCurveFamily.injective k)
          (hb.isCurveFamily.injective k) hp (h.symm.transverse k k)
        rw [show algebraicIntersection (c k) (b k) = degree (circleMap (he (Sum.inl k)))
          (u (Sum.inr k)) from (hu (Sum.inr k) (b k) (he (Sum.inl k)) (h.symm.transverse k k)).symm]
          at h1
        simp only [Sum.swap_inr] at h0
        simp [h0] at h1
    have hk := hφ (circleClass K (circleMap (he k.swap)))
    rw [hQ, Finset.sum_eq_single k ?_ (fun hk => absurd (Finset.mem_univ k) hk)] at hk
    · rw [circleClass_apply] at hk
      exact (mul_eq_zero.1 hk).resolve_right (Int.cast_ne_zero.2 (hunit k))
    · intro l _ hlk
      have : degree (circleMap (he k.swap)) (u l) = 0 := by
        by_contra hne
        exact hlk (Sum.swap_leftInverse.injective (hM l k.swap hne).symm)
      rw [circleClass_apply, this, Int.cast_zero, mul_zero]
  · rw [← B.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin]
    omega

variable {K}

omit [CharZero K] in
/-- On crossing embedded circles the form is the intersection number. -/
theorem IsIntersectionForm.apply_eq_algebraicIntersection
    {Q : LinearMap.BilinForm K (H1 S →ₗ[ℤ] K)} (hQ : IsIntersectionForm K Q) {γ δ : Circle → S}
    (hγ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ)
    (hδ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ δ)
    (htr : ∀ s t, γ s = δ t → crossingSign γ δ s t ≠ 0) :
    Q (circleClass K (circleMap hγ)) (circleClass K (circleMap hδ)) =
      (algebraicIntersection γ δ : K) := by
  obtain ⟨u, hu, -⟩ := exists_isDualClass hγ
  rw [hQ γ δ hγ hδ u hu, hu δ hδ htr]

/-- The span of the classes of an attaching system. -/
def systemSpan (K : Type*) [Field K] {g : Fin d → Circle → S} (hg : IsAttachingFamily g z) :
    Submodule K (H1 S →ₗ[ℤ] K) :=
  Submodule.span K (range fun i => circleClass K (circleMap (hg.1 i)))

omit [CharZero K] in
/-- A system spans an isotropic subspace. -/
theorem IsIntersectionForm.systemSpan_isotropic {Q : LinearMap.BilinForm K (H1 S →ₗ[ℤ] K)}
    (hQ : IsIntersectionForm K Q) {g : Fin d → Circle → S} (hg : IsAttachingFamily g z) :
    ∀ φ ∈ systemSpan K hg, ∀ ψ ∈ systemSpan K hg, Q φ ψ = 0 := by
  have hgen : ∀ i j, Q (circleClass K (circleMap (hg.1 i))) (circleClass K (circleMap (hg.1 j))) =
      0 := fun i j => by
    obtain ⟨u, hu, hu0⟩ := exists_isDualClass (hg.1 i)
    rw [hQ _ _ (hg.1 i) (hg.1 j) u hu]
    rcases eq_or_ne i j with rfl | hij
    · rw [hu0, Int.cast_zero]
    · have hdis := hg.isCurveFamily.disjoint hij
      rw [hu _ (hg.1 j) fun s t e => absurd ⟨t, e.symm⟩
          (disjoint_left.1 hdis (mem_range_self s)),
        algebraicIntersection_eq_zero_of_disjoint hdis, Int.cast_zero]
  intro φ hφ ψ hψ
  obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hφ
  obtain ⟨r', rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hψ
  simp [map_sum, LinearMap.sum_apply, hgen]

omit [CharZero K] in
/-- A system with a dual system spans a Lagrangian. -/
theorem IsIntersectionForm.orthogonal_span_eq {Q : LinearMap.BilinForm K (H1 S →ₗ[ℤ] K)}
    (hQ : IsIntersectionForm K Q) (hn : Q.Nondegenerate)
    [FiniteDimensional K (H1 S →ₗ[ℤ] K)] (hdim : finrank K (H1 S →ₗ[ℤ] K) = 2 * d)
    (h : IsDualPair b c) (hb : IsAttachingFamily b z) (hc : IsAttachingFamily c z) :
    Q.orthogonal (systemSpan K hb) = systemSpan K hb := by
  classical
  obtain ⟨v, hv, -⟩ := h.exists_dual_classes hb hc
  have hli : LinearIndependent K fun i => circleClass K (circleMap (hb.1 i)) := by
    rw [Fintype.linearIndependent_iff]
    intro r hr i
    have := LinearMap.congr_fun hr (v i)
    simpa [LinearMap.sum_apply, circleMap, hv, apply_ite (Int.cast : ℤ → K)] using this
  refine (Submodule.eq_of_le_of_finrank_le ?_ ?_).symm
  · exact fun φ hφ ψ hψ => hQ.systemSpan_isotropic hb ψ hψ φ hφ
  · rw [LinearMap.BilinForm.finrank_orthogonal hn, hdim,
      systemSpan, finrank_span_eq_card hli, Fintype.card_fin]
    omega

end FloerTheory.AbsoluteGrading
