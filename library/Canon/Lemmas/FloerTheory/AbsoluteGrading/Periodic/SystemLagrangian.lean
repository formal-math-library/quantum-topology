/-
Every attaching system of a closed surface spans a Lagrangian of the intersection form.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Handles.BandDualCircle
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.IntersectionForm
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.FrameExists.DualBands
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.Components

/-!
# Attaching systems as Lagrangians

An attaching circle does not separate the complement of the others, so there is a circle that
crosses it once and misses the others.  Hence the classes of the circles of a system are linearly
independent and form, with the classes of the crossing circles, a basis of the first homology.  So
the intersection form exists as soon as the surface has one attaching system, and the circles of
each system span a Lagrangian.

## Main results

* `FloerTheory.AbsoluteGrading.exists_circle_crossing_once`: the crossing circles.
* `FloerTheory.AbsoluteGrading.linearIndependent_circleClass`: the independence.
* `FloerTheory.AbsoluteGrading.exists_intersectionForm_of_system`: the form.
* `FloerTheory.AbsoluteGrading.IsIntersectionForm.orthogonal_systemSpan`: the Lagrangians.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter Module Bruschlinsky HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.Isotopy (IsBand bandDeriv)

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- An embedded circle that meets the middle of a band in a fibre alone crosses the core
transversally. -/
theorem crossingSign_ne_zero_of_fibre {G : ℝ × ℝ → S} (hG : IsBand G) {a c : Circle → S}
    (ha : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ a)
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) (hcore : ∀ s, G (s, 0) = a (Circle.exp s))
    (hfib : range c ∩ G '' {p | |p.2| ≤ 1 / 2} ⊆ G '' ({π / 2} ×ˢ Icc (-(1 / 2)) (1 / 2)))
    {s t : Circle} (hst : a s = c t) : crossingSign a c s t ≠ 0 := by
  have := SmoothEmbedding.isManifold_real S
  obtain ⟨σ, rfl⟩ := Circle.exp_surjective s
  obtain ⟨τ, rfl⟩ := Circle.exp_surjective t
  have hcf := Diag.isCurveFamily_of_isSmoothEmbedding (c := fun _ : Fin 1 => c) (fun _ => hc)
    fun i j h => absurd (Subsingleton.elim i j) h
  have h0 : |((σ, 0) : ℝ × ℝ).2| < 1 := by simp
  have hu : c (Circle.exp τ) = G (σ, 0) := hst.symm.trans (hcore σ).symm
  have hloc := hG.isLocalDiffeomorphAt (σ, 0) h0
  have hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun φ : ℝ => c (Circle.exp φ) :=
    hc.contMDiff.comp contMDiff_circleExp
  set L : ℝ → ℝ × ℝ := fun φ => hloc.localInverse (c (Circle.exp φ)) with hLdef
  have hsrc : c (Circle.exp τ) ∈ hloc.localInverse.source := hu ▸ hloc.localInverse_mem_source
  have hd : HasDerivAt L (deriv L τ) τ :=
    ((contMDiffAt_iff_contDiffAt.1 ((hloc.contmdiffOn_localInverse.contMDiffAt
      (hloc.localInverse_open_source.mem_nhds hsrc)).comp τ (hsm τ))).differentiableAt
        (by simp)).hasDerivAt
  have hL : L τ = (σ, 0) := by
    simp only [hLdef, hu]
    exact hloc.localInverse_eqOn_left hloc.localInverse_mem_target
  have hnear : ∀ᶠ φ in 𝓝 τ, c (Circle.exp φ) = G (L φ) := by
    filter_upwards [hsm.continuous.continuousAt.preimage_mem_nhds
      (hloc.localInverse_open_source.mem_nhds hsrc)] with φ hφ
    exact (hloc.localInverse_right_inv hφ).symm
  -- the first coordinate is constant
  have hang : ∀ p : ℝ × ℝ, |p.2| < 1 / 2 → G p ∈ range c → ∃ k : ℤ, p.1 - π / 2 = k * (2 * π) := by
    intro p hp hpc
    obtain ⟨q, ⟨hq1, hq2⟩, e⟩ := hfib ⟨hpc, p, hp.le, rfl⟩
    obtain ⟨-, k, hk⟩ := hG.injective p q (hp.trans (by norm_num))
      ((abs_le.2 hq2).trans_lt (by norm_num)) e.symm
    exact ⟨k, by rw [← hk, show q.1 = π / 2 from hq1]⟩
  have hconst : (fun φ => (L φ).1) =ᶠ[𝓝 τ] fun _ => σ := by
    obtain ⟨k₀, hk₀⟩ := hang (σ, 0) (by norm_num) ⟨_, hu⟩
    have h1 : ∀ᶠ φ in 𝓝 τ, |(L φ).2| < 1 / 2 := by
      refine (hd.continuousAt.snd.abs).eventually_lt_const ?_
      simp [hL]
    have h2 : ∀ᶠ φ in 𝓝 τ, |(L φ).1 - σ| < 2 * π := by
      refine ((hd.continuousAt.fst.sub continuousAt_const).abs).eventually_lt_const ?_
      simpa [hL] using Real.two_pi_pos
    filter_upwards [hnear, h1, h2] with φ e h1 h2
    obtain ⟨k, hk⟩ := hang (L φ) h1 (e ▸ mem_range_self _)
    have h3 : (L φ).1 - σ = ((k - k₀ : ℤ) : ℝ) * (2 * π) := by
      push_cast
      simp only at hk₀
      linarith
    rw [h3, abs_mul, abs_of_pos Real.two_pi_pos] at h2
    have h4 : |((k - k₀ : ℤ) : ℝ)| < 1 := by
      by_contra h4
      linarith [le_mul_of_one_le_left Real.two_pi_pos.le (not_lt.1 h4)]
    have h5 : k - k₀ = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h4)
    rw [h5, Int.cast_zero, zero_mul] at h3
    linarith
  have hv1 : (deriv L τ).1 = 0 :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ hd).unique
      ((hasDerivAt_const τ σ).congr_of_eventuallyEq hconst)
  have hvel : velocity c (Circle.exp τ) = bandDeriv G (σ, 0) (deriv L τ) :=
    hL ▸ hG.velocity_eq (hsm.of_le (by simp)) hd hnear
  have hv2 : (deriv L τ).2 ≠ 0 := fun h => hcf.velocity_ne_zero 0 (Circle.exp τ) (by
    rw [hvel, show deriv L τ = 0 from Prod.ext hv1 h, map_zero])
  have hva : velocity a (Circle.exp σ) = bandDeriv G (σ, 0) (1, 0) :=
    hG.velocity_eq (q := fun s => (s, (0 : ℝ))) ((ha.contMDiff.comp contMDiff_circleExp).of_le
      (by simp)) ((hasDerivAt_id σ).prodMk (hasDerivAt_const σ (0 : ℝ)))
      (Eventually.of_forall fun s => (hcore s).symm)
  have h := hG.im_conj_mul_ne_zero h0 (v := (1, 0)) (w := deriv L τ) (by simpa using hv2)
  rw [← hva, ← hvel] at h
  rw [crossingSign]
  rcases lt_or_gt_of_ne h with h' | h'
  · rw [sign_neg h']; decide
  · rw [sign_pos h']; decide

variable [CompactSpace S] {d : ℕ} {a : Fin d → Circle → S} {z : S}

/-- **A crossing circle.**  For each circle of a system an embedded circle crosses it once and
misses the others. -/
theorem exists_circle_crossing_once (ha : IsAttachingFamily a z) (i : Fin d) :
    ∃ c : Circle → S, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c ∧
      (∃ p, range (a i) ∩ range c = {p}) ∧ (∀ j, j ≠ i → Disjoint (range (a j)) (range c)) ∧
      ∀ j s t, a j s = c t → crossingSign (a j) c s t ≠ 0 := by
  have hfam := ha.isCurveFamily
  set K : Set S := ⋃ (j : Fin d) (_ : j ≠ i), range (a j)
  have hK : IsClosed K := isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ =>
    (isCompact_range (hfam.continuous j)).isClosed
  obtain ⟨G, hG, hG0, hGK, -⟩ := TorsionNonvanishing.exists_familyBands ha
    (⟨fun _ : Fin 1 => i, fun _ _ _ => Subsingleton.elim _ _⟩ : Fin 1 ↪ Fin d) hK fun _ =>
      disjoint_iUnion₂_right.2 fun j hj => ha.2.1 hj.symm
  have hcore : range (fun s => G 0 (s, (0 : ℝ))) = range (a i) := by
    rw [show (fun s => G 0 (s, (0 : ℝ))) = a i ∘ Circle.exp from funext fun s => hG0 0 s,
      Circle.exp_surjective.range_comp]
  have hcompl : Kᶜ \ range (fun s => G 0 (s, (0 : ℝ))) = (Manifold3.circleSet a)ᶜ := by
    rw [hcore]
    ext p
    simp only [K, Manifold3.circleSet, Set.mem_sdiff, mem_compl_iff, mem_iUnion, not_exists]
    exact ⟨fun h j => by
      rcases eq_or_ne j i with rfl | hj
      exacts [h.2, h.1 j hj], fun h => ⟨fun j _ => h j, h i⟩⟩
  obtain ⟨c, hc, hcK, hfib⟩ := exists_circle_through_band (hG 0) hK.isOpen_compl (hGK 0)
    (hcompl ▸ ha.2.2.1)
  have hdis : ∀ j, j ≠ i → Disjoint (range (a j)) (range c) := fun j hj =>
    disjoint_left.2 fun p hp hpc => hcK hpc (mem_iUnion₂.2 ⟨j, hj, hp⟩)
  refine ⟨c, hc, ⟨G 0 (π / 2, 0), Subset.antisymm ?_ (singleton_subset_iff.2
    ⟨hcore ▸ ⟨π / 2, rfl⟩, (hfib.ge ⟨(π / 2, 0), ⟨rfl, by norm_num⟩, rfl⟩).1⟩)⟩, hdis,
    fun j s t hst => ?_⟩
  · rintro p ⟨hpa, hpc⟩
    rw [← hcore] at hpa
    obtain ⟨s, rfl⟩ := hpa
    obtain ⟨q, ⟨hq1, hq2⟩, hq⟩ := hfib.le ⟨hpc, (s, 0), show |(0 : ℝ)| ≤ 1 / 2 by norm_num, rfl⟩
    obtain ⟨h2, -⟩ := (hG 0).injective q (s, 0) ((abs_le.2 hq2).trans_lt (by norm_num))
      (by norm_num) hq
    rw [mem_singleton_iff, ← hq, show q = (π / 2, 0) from Prod.ext hq1 h2]
  · rcases eq_or_ne j i with rfl | hj
    · exact crossingSign_ne_zero_of_fibre (hG 0) (ha.1 j) hc (hG0 0) hfib.le hst
    · exact absurd ⟨t, hst.symm⟩ (disjoint_left.1 (hdis j hj) (mem_range_self s))

variable (K : Type*) [Field K] [CharZero K]

/-- The degrees of the circles `e` on classes dual to them, for a system and circles that cross its
circles once, form a non-singular matrix. -/
theorem exists_dual_basis (ha : IsAttachingFamily a z) :
    ∃ (e : Fin d ⊕ Fin d → Circle → S)
      (he : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (e k)) (u : Fin d ⊕ Fin d → H1 S),
      (∀ i, e (Sum.inl i) = a i) ∧ (∀ k, IsDualClass (e k) (u k)) ∧
        ∀ r : Fin d ⊕ Fin d → K, (∀ k, ∑ l, r l * (degree (circleMap (he l)) (u k) : K) = 0) →
          r = 0 := by
  classical
  choose c hc hone hdis htr using exists_circle_crossing_once ha
  set e : Fin d ⊕ Fin d → Circle → S := Sum.elim a c
  have he : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (e k) := by
    rintro (k | k)
    exacts [ha.1 k, hc k]
  choose u hu hu0 using fun k => exists_isDualClass (he k)
  have haa : ∀ i j, degree (circleMap (he (Sum.inl i))) (u (Sum.inl j)) = 0 := fun i j => by
    rcases eq_or_ne j i with rfl | hij
    · exact hu0 _
    · have hd : Disjoint (range (a j)) (range (a i)) := ha.2.1 hij
      exact (hu (Sum.inl j) (a i) (he (Sum.inl i)) fun s t e =>
        absurd ⟨t, e.symm⟩ (disjoint_left.1 hd (mem_range_self s))).trans
          (algebraicIntersection_eq_zero_of_disjoint hd)
  have hca : ∀ i j, degree (circleMap (he (Sum.inr i))) (u (Sum.inl j)) =
      algebraicIntersection (a j) (c i) := fun i j =>
    hu (Sum.inl j) (c i) (he (Sum.inr i)) (htr i j)
  have hoff : ∀ i j, j ≠ i → algebraicIntersection (a j) (c i) = 0 := fun i j hij =>
    algebraicIntersection_eq_zero_of_disjoint (hdis i j hij)
  have hne : ∀ i, (algebraicIntersection (a i) (c i) : K) ≠ 0 := fun i => by
    obtain ⟨p, hp⟩ := hone i
    have h := algebraicIntersection_mul_self_of_meet_once (ha.isCurveFamily.injective i)
      (hc i).isEmbedding.injective hp (htr i i)
    exact Int.cast_ne_zero.2 (left_ne_zero_of_mul_eq_one h)
  refine ⟨e, he, u, fun _ => rfl, hu, fun r hr => ?_⟩
  have h2 : ∀ i, r (Sum.inr i) = 0 := fun i => by
    have h := hr (Sum.inl i)
    rw [Fintype.sum_sum_type, Finset.sum_eq_zero fun j _ => by rw [haa, Int.cast_zero, mul_zero],
      zero_add, Finset.sum_eq_single i (fun j _ hij => by
        rw [hca, hoff j i hij.symm, Int.cast_zero, mul_zero])
        fun h => absurd (Finset.mem_univ i) h, hca] at h
    exact (mul_eq_zero.1 h).resolve_right (hne i)
  have h1 : ∀ i, r (Sum.inl i) = 0 := fun i => by
    have h := hr (Sum.inr i)
    rw [Fintype.sum_sum_type, add_comm, Finset.sum_eq_zero fun j _ => by rw [h2, zero_mul],
      zero_add, Finset.sum_eq_single i (fun j _ hij => by
        rw [(hu (Sum.inr i)).degree_eq_neg (hu (Sum.inl j)) (he _) (he _), hca, hoff i j hij]
        simp) fun h => absurd (Finset.mem_univ i) h,
      (hu (Sum.inr i)).degree_eq_neg (hu (Sum.inl i)) (he _) (he _), hca, Int.cast_neg] at h
    exact (mul_eq_zero.1 h).resolve_right (neg_ne_zero.2 (hne i))
  exact funext fun k => by
    rcases k with k | k
    exacts [h1 k, h2 k]

/-- **The classes of the circles of a system are linearly independent.** -/
theorem linearIndependent_circleClass (ha : IsAttachingFamily a z) :
    LinearIndependent K fun i => circleClass K (circleMap (ha.1 i)) := by
  obtain ⟨e, he, u, hea, -, h⟩ := exists_dual_basis K ha
  refine Fintype.linearIndependent_iff.2 fun r hr i => ?_
  have hz := h (Sum.elim r 0) fun k => by
    have := LinearMap.congr_fun hr (u k)
    simpa [LinearMap.sum_apply, hea, circleMap] using this
  exact congrFun hz (Sum.inl i)

/-- **The intersection form exists** on a closed surface with an attaching system. -/
theorem exists_intersectionForm_of_system (hS : Surface.IsOfType S d 0 0)
    (ha : IsAttachingFamily a z) :
    ∃ Q : LinearMap.BilinForm K (H1 S →ₗ[ℤ] K), IsIntersectionForm K Q ∧ Q.IsAlt ∧
      Q.Nondegenerate ∧ FiniteDimensional K (H1 S →ₗ[ℤ] K) ∧
        finrank K (H1 S →ₗ[ℤ] K) = 2 * d := by
  obtain ⟨e, he, u, -, hu, h⟩ := exists_dual_basis K ha
  obtain ⟨hfin, -, hrk⟩ := hS.finrank_H1
  have := StableMappingClass.Moduli.isTorsionFree_H1 S
  have hfree : Module.Free ℤ (H1 S) := Module.free_of_finite_type_torsion_free'
  have hdim : finrank K (H1 S →ₗ[ℤ] K) = 2 * d := by
    rw [Module.finrank_linearMap, finrank_self, mul_one, hrk rfl]
  have hli : LinearIndependent K fun k => circleClass K (circleMap (he k)) :=
    Fintype.linearIndependent_iff.2 fun r hr k => congrFun (h r fun k => by
      simpa [LinearMap.sum_apply] using LinearMap.congr_fun hr (u k)) k
  let B : Basis (Fin d ⊕ Fin d) K (H1 S →ₗ[ℤ] K) := Basis.mk hli
    (hli.span_eq_top_of_card_eq_finrank' (by simp [hdim, two_mul])).ge
  have hB : ∀ k, B k = circleClass K (circleMap (he k)) := fun k => Basis.mk_apply _ _ _
  let Q : LinearMap.BilinForm K (H1 S →ₗ[ℤ] K) :=
    B.constr K fun k => LinearMap.applyₗ' K (u k)
  have hQ : ∀ k ψ, Q (B k) ψ = ψ (u k) := fun k ψ =>
    congrArg (fun f : (H1 S →ₗ[ℤ] K) →ₗ[K] K => f ψ) (B.constr_basis K _ k)
  -- the value on the class of an embedded circle
  have hval : ∀ δ (hδ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ δ) (s : H1 S),
      IsDualClass δ s → ∀ φ, Q φ (circleClass K (circleMap hδ)) = -φ s := by
    intro δ hδ s hs φ
    refine LinearMap.congr_fun (f := Q.flip (circleClass K (circleMap hδ)))
      (g := -LinearMap.applyₗ' K s) (B.ext fun k => ?_) φ
    show Q (B k) (circleClass K (circleMap hδ)) = -B k s
    rw [hQ, hB, circleClass_apply, circleClass_apply, (hu k).degree_eq_neg hs (he k) hδ,
      Int.cast_neg]
  have hskew : ∀ φ ψ, Q φ ψ = -Q ψ φ := fun φ ψ => by
    refine LinearMap.congr_fun (f := Q φ) (g := -Q.flip φ) (B.ext fun k => ?_) ψ
    show Q φ (B k) = -Q (B k) φ
    rw [hQ, hB, hval _ (he k) (u k) (hu k)]
  have halt : Q.IsAlt := fun φ => by
    linear_combination (1 / 2 : K) * hskew φ φ
  refine ⟨Q, fun γ δ hγ hδ t ht => ?_, halt, ?_, inferInstance, hdim⟩
  · obtain ⟨s, hs, -⟩ := exists_isDualClass hδ
    rw [hval δ hδ s hs, circleClass_apply, ht.degree_eq_neg hs hγ hδ, Int.cast_neg]
  · refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
      (LinearMap.BilinForm.IsAlt.isRefl halt)).2 fun φ hφ => ?_
    refine (LinearEquiv.map_eq_zero_iff B.equivFun).1 (h _ fun k => ?_)
    have h1 : φ (u k) = 0 := by
      have := hφ (circleClass K (circleMap (he k)))
      rwa [hval _ (he k) (u k) (hu k), neg_eq_zero] at this
    have h2 := LinearMap.congr_fun (B.sum_equivFun φ) (u k)
    simpa [LinearMap.sum_apply, hB, h1] using h2

variable {K}

/-- **The circles of every system span a Lagrangian.** -/
theorem IsIntersectionForm.orthogonal_systemSpan {Q : LinearMap.BilinForm K (H1 S →ₗ[ℤ] K)}
    (hQ : IsIntersectionForm K Q) (hn : Q.Nondegenerate)
    [FiniteDimensional K (H1 S →ₗ[ℤ] K)] (hdim : finrank K (H1 S →ₗ[ℤ] K) = 2 * d)
    (ha : IsAttachingFamily a z) : Q.orthogonal (systemSpan K ha) = systemSpan K ha := by
  refine (Submodule.eq_of_le_of_finrank_le ?_ ?_).symm
  · exact fun φ hφ ψ hψ => hQ.systemSpan_isotropic ha ψ hψ φ hφ
  rw [LinearMap.BilinForm.finrank_orthogonal hn, hdim, systemSpan,
    finrank_span_eq_card (linearIndependent_circleClass K ha), Fintype.card_fin]
  omega

end FloerTheory.AbsoluteGrading
