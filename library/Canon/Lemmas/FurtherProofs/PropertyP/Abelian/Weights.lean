/-
Weights for paths along which maps to the circle turn by given angles.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Abelian.Reach
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Weights on a covering

A function on the covering of the angles of finitely many maps to the circle is given by weights for
finitely many systems of paths: sums over the paths to a point are sums over its angles.

## Main results

* `FurtherProofs.PropertyP.exists_angleWeights`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter Complex

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [T2Space M] [CompactSpace M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {x₀ : M} {O : Set M}
  {κ : Type*} [Fintype κ] {c : κ → M → ℂ}

/-- Finitely many systems of paths, with a partition of unity on the part of the covering with
bounded angles. -/
theorem exists_anglePartition (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q)
    (hc : ∀ i, ContMDiff I 𝓘(ℝ, ℂ) ∞ (c i)) (hc1 : ∀ i x, ‖c i x‖ = 1) (hx₀ : x₀ ∈ O)
    (hOc : IsClopen O) (hO : IsPreconnected (angleCover O c x₀)) {K : Set (κ → ℝ)}
    (hK : IsCompact K) :
    ∃ (n : ℕ) (γ : Fin n → PathSystem e G x₀) (a : Fin n → M → κ → ℝ)
      (χ : Fin n → (κ → ℝ) × M → ℝ), (∀ k, (γ k).HasTurn c (a k) ∧
        ContMDiff (𝓘(ℝ, κ → ℝ).prod I) 𝓘(ℝ) ∞ (χ k) ∧ HasCompactSupport (χ k) ∧
        ∀ z ∈ tsupport (χ k), z.2 ∈ (γ k).source ∩ O ∧ ∀ i, |z.1 i - a k z.2 i| < 1) ∧
      ∀ z ∈ angleCover O c x₀, z.1 ∈ K → ∑ k, χ k z = 1 := by
  set L := {z ∈ angleCover O c x₀ | z.1 ∈ K} with hL
  have hLc : IsCompact L := by
    refine (hK.prod isCompact_univ).of_isClosed_subset ?_ fun z hz => ⟨hz.2, mem_univ z.2⟩
    have h1 : IsClosed (angleCover O c x₀) := by
      simp only [angleCover, ofPred_and, ofPred_forall]
      refine (hOc.1.preimage continuous_snd).inter (isClosed_iInter fun i =>
        isClosed_eq ((hc i).continuous.comp continuous_snd) ?_)
      fun_prop
    exact h1.inter (hK.isClosed.preimage continuous_fst)
  obtain ⟨r, hr⟩ := hK.isBounded.subset_ball (0 : κ → ℝ)
  choose γ a ha hx hax using fun z : L => exists_hasTurn he ht hc hc1 hx₀ hO z.2.1
  let V : L → Set ((κ → ℝ) × M) := fun z => {w | w.2 ∈ (γ z).source ∩ O ∧ w.1 ∈ Metric.ball 0 r ∧
    ∀ i, |w.1 i - a z w.2 i| < 1}
  have hV : ∀ z, IsOpen (V z) := fun z => by
    refine isOpen_iff_mem_nhds.2 fun w ⟨h1, h2, h3⟩ => ?_
    have h4 : ∀ i, ContinuousAt (fun w : (κ → ℝ) × M => |w.1 i - a z w.2 i|) w := fun i =>
      (((continuous_apply i).comp continuous_fst).continuousAt.sub (ContinuousAt.comp
        (f := fun w : (κ → ℝ) × M => w.2) (g := fun x => a z x i)
          (((contMDiffOn_pi_space.1 (ha z).contMDiffOn i).continuousOn).continuousAt
            ((γ z).isOpen_source.mem_nhds h1.1)) continuousAt_snd)).abs
    filter_upwards [continuousAt_snd.eventually_mem (((γ z).isOpen_source.inter hOc.2).mem_nhds h1),
      continuousAt_fst.eventually_mem (Metric.isOpen_ball.mem_nhds h2),
      eventually_all.2 fun i => (h4 i).eventually (gt_mem_nhds (h3 i))] with w h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hLV : ∀ z : L, z.1 ∈ V z := fun z => ⟨⟨hx z, z.2.1.1⟩, hr z.2.2, fun i => by simp [hax]⟩
  obtain ⟨t, ht⟩ := hLc.elim_finite_subcover V hV fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, hLV ⟨z, hz⟩⟩
  obtain ⟨θ, hθ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, κ → ℝ).prod I) hLc.isClosed
    (fun z : t => V z) (fun z => hV z) fun z hz => by
      obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (ht hz)
      exact mem_iUnion.2 ⟨⟨y, hy⟩, hzy⟩
  let ε := (Fintype.equivFin t).symm
  refine ⟨Fintype.card t, fun k => γ (ε k), fun k => a (ε k), fun k => θ (ε k), fun k =>
    ⟨ha _, (θ (ε k)).contMDiff, ?_, fun z hz => ⟨(hθ _ hz).1, (hθ _ hz).2.2⟩⟩, fun z hz hzK => ?_⟩
  · exact ((isCompact_closedBall (0 : κ → ℝ) r).prod (isCompact_univ (X := M))).of_isClosed_subset
      (isClosed_tsupport _) fun z hz => ⟨Metric.ball_subset_closedBall (hθ _ hz).2.1, mem_univ _⟩
  · rw [ε.sum_comp fun k => θ k z, ← finsum_eq_sum_of_fintype]
    exact θ.sum_eq_one ⟨hz, hzK⟩

/-- **Weights on the covering.**  Let `C` be a smooth function of the angles, with bounded support,
and of a parameter.  There are finitely many systems of paths, along which the maps turn by angles
`a k`, and weights `w k` such that sums over the paths to `x` are sums over the angles of `x`. -/
theorem exists_angleWeights (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q)
    (hc : ∀ i, ContMDiff I 𝓘(ℝ, ℂ) ∞ (c i)) (hc1 : ∀ i x, ‖c i x‖ = 1) (hx₀ : x₀ ∈ O)
    (hOc : IsClopen O) (hO : IsPreconnected (angleCover O c x₀)) {K : Set (κ → ℝ)}
    (hK : IsCompact K) {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {C : (κ → ℝ) × P → ℝ}
    (hC : ContDiff ℝ ∞ C) (hCK : ∀ z, z.1 ∉ K → C z = 0) :
    ∃ (n : ℕ) (γ : Fin n → PathSystem e G x₀) (a : Fin n → M → κ → ℝ) (w : Fin n → P × M → ℝ)
      (L : Fin n → Set M), (∀ k, (γ k).HasTurn c (a k) ∧ IsCompact (L k) ∧
        L k ⊆ (γ k).source ∩ O ∧ ContMDiff (𝓘(ℝ, P).prod I) 𝓘(ℝ) ∞ (w k) ∧
        ∀ z, z.2 ∉ L k → w k z = 0) ∧
      ∀ (p : P), ∀ x ∈ O, ∀ (f : (κ → ℝ) → ℂ) {J : Type} [Fintype J] (b : J → κ → ℝ),
        Function.Injective b → (∀ j, (b j, x) ∈ angleCover O c x₀) →
        (∀ y, (y, x) ∈ angleCover O c x₀ → C (y, p) ≠ 0 → y ∈ range b) →
        ∑ k, w k (p, x) • f (a k x) = ∑ j, C (b j, p) • f (b j) := by
  classical
  obtain ⟨n, γ, a, χ, h1, h2⟩ := exists_anglePartition he ht hc hc1 hx₀ hOc hO hK
  let L : Fin n → Set M := fun k => Prod.snd '' tsupport (χ k)
  have hL : ∀ k, IsCompact (L k) := fun k => (h1 k).2.2.1.isCompact.image continuous_snd
  have hLs : ∀ k, L k ⊆ (γ k).source ∩ O := fun k => by
    rintro _ ⟨z, hz, rfl⟩
    exact ((h1 k).2.2.2 z hz).1
  have hχ : ∀ k {y : κ → ℝ} {x}, x ∉ L k → χ k (y, x) = 0 := fun k {y x} hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx ⟨_, h, rfl⟩
  refine ⟨n, γ, a, fun k z => C (a k z.2, z.1) * χ k (a k z.2, z.2), L, fun k =>
    ⟨(h1 k).1, hL k, hLs k, fun z => ?_, fun z hz => mul_eq_zero_of_right _ (hχ k hz)⟩,
    fun p x hx f J _ b hb hbx hbC => ?_⟩
  · by_cases hz : z.2 ∈ L k
    · have h3 : ContMDiffAt (𝓘(ℝ, P).prod I) 𝓘(ℝ, κ → ℝ) ∞ (fun z : P × M => a k z.2) z :=
        ((h1 k).1.contMDiffOn.contMDiffAt ((γ k).isOpen_source.mem_nhds (hLs k hz).1)).comp z
          contMDiffAt_snd
      exact (hC.contMDiff.contMDiffAt.comp z (h3.prodMk_space contMDiffAt_fst)).mul
        ((h1 k).2.1.contMDiffAt.comp z (h3.prodMk contMDiffAt_snd))
    · refine contMDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd.eventually_mem ((hL k).isClosed.isOpen_compl.mem_nhds hz)]
        with w hw
      rw [hχ k hw, mul_zero]
  · have hpi : (1 : ℝ) < 2 * Real.pi := by linarith [Real.two_le_pi]
    have hc0 : ∀ i, c i x₀ ≠ 0 := fun i => norm_ne_zero_iff.1 (by simp [hc1])
    have h3 : ∀ k j, χ k (b j, x) ≠ 0 → a k x = b j := fun k j h => by
      obtain ⟨h4, h5⟩ := (h1 k).2.2.2 _ (subset_tsupport _ h)
      exact funext fun i => (eq_of_exp_eq (mul_left_cancel₀ (hc0 i) (((hbx j).2 i).symm.trans
        ((h1 k).1.apply_eq h4.1 i))) ((h5 i).trans hpi)).symm
    have h4 : ∀ k, (C (a k x, p) * χ k (a k x, x)) • f (a k x) =
        ∑ j, (C (b j, p) * χ k (b j, x)) • f (b j) := fun k => by
      by_cases h : ∃ j, b j = a k x
      · obtain ⟨j, hj⟩ := h
        rw [Finset.sum_eq_single j (fun i _ hij => ?_) fun h => absurd (Finset.mem_univ j) h, hj]
        rw [not_not.1 fun h => hij (hb ((h3 k i h).symm.trans hj.symm)), mul_zero, zero_smul]
      · rw [Finset.sum_eq_zero fun j _ => ?_]
        · refine smul_eq_zero_of_left (by_contra fun h5 => ?_) _
          obtain ⟨h6, h7⟩ := mul_ne_zero_iff.1 h5
          exact h (hbC _ ⟨hx, (h1 k).1.apply_eq ((h1 k).2.2.2 _ (subset_tsupport _ h7)).1.1⟩ h6)
        · rw [not_not.1 fun h5 => h ⟨j, (h3 k j h5).symm⟩, mul_zero, zero_smul]
    refine (Finset.sum_congr rfl fun k _ => h4 k).trans (Finset.sum_comm.trans
      (Finset.sum_congr rfl fun j _ => ?_))
    rw [← Finset.sum_smul, ← Finset.mul_sum]
    by_cases h5 : b j ∈ K
    · rw [h2 _ (hbx j) h5, mul_one]
    · rw [hCK _ h5, zero_mul]

end FurtherProofs.PropertyP
