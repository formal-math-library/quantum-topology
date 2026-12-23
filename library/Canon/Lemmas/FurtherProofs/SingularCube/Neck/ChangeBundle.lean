/-
The bundle of the changes of a crossing, over the place in which they happen.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.CoveredAt
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.HostForms

/-!
# The bundle of the changes of a crossing

In the solid torus the bundle of the changes is always that of the two coordinates.  In the ball and
the tongue it is always that of the functions and self-dual two-forms.

## Main results

* `FurtherProofs.SingularCube.IsHostChange.exists_isCoveredAt`
* `FurtherProofs.SingularCube.IsHostChange.exists_isCoveredAt_selfDualAlgebra`
-/

open scoped Manifold ContDiff Quaternion Topology
open Filter Function Manifold Metric Set

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace

/-- The part of the ball and of its tongue which the neck meets. -/
private def tongueRegion (ε K : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | -1 ≤ ε * p 1 ∧ p 0 ^ 2 + p 2 ^ 2 + K * p 1 ≤ 3 + K ^ 2 / 8}

private theorem isCompact_tongueRegion {ε K : ℝ} (hε : 0 < ε) (hK : 0 < K) :
    IsCompact (tongueRegion ε K) := by
  have hc (i : Fin 3) : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p i := by fun_prop
  have h0 : IsClosed (tongueRegion ε K) :=
    (isClosed_le continuous_const (continuous_const.mul (hc 1))).inter
      (isClosed_le ((((hc 0).pow 2).add ((hc 2).pow 2)).add (continuous_const.mul (hc 1)))
        continuous_const)
  refine isCompact_of_isClosed_isBounded h0 (isBounded_iff_forall_norm_le.2
    ⟨√(3 + K ^ 2 / 8 + K / ε + (1 / ε + (3 + K ^ 2 / 8) / K) ^ 2), fun p ⟨h1, h2⟩ =>
      Real.le_sqrt_of_sq_le ?_⟩)
  have h3 : -(1 / ε) ≤ p 1 := by
    rw [← neg_div]
    exact (div_le_iff₀' hε).2 h1
  have h4 : p 1 ≤ (3 + K ^ 2 / 8) / K :=
    (le_div_iff₀' hK).2 (by linarith [sq_nonneg (p 0), sq_nonneg (p 2)])
  have h5 : p 1 ^ 2 ≤ (1 / ε + (3 + K ^ 2 / 8) / K) ^ 2 := sq_le_sq' (by
    have : 0 < (3 + K ^ 2 / 8) / K := by positivity
    linarith) (by
    have : 0 < 1 / ε := by positivity
    linarith)
  have h6 : K * -(1 / ε) ≤ K * p 1 := mul_le_mul_of_nonneg_left h3 hK.le
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have h7 : K * -(1 / ε) = -(K / ε) := by ring
  linarith

private theorem convex_tongueRegion {ε K : ℝ} : Convex ℝ (tongueRegion ε K) := by
  rintro p ⟨hp1, hp2⟩ q ⟨hq1, hq2⟩ s t hs ht hst
  obtain rfl : t = 1 - s := by linarith
  have h (i : Fin 3) : (s • p + (1 - s) • q) i = s * p i + (1 - s) * q i := rfl
  refine ⟨?_, ?_⟩
  · rw [h]
    nlinarith
  · rw [h, h, h]
    nlinarith [mul_nonneg (mul_nonneg hs ht) (sq_nonneg (p 0 - q 0)),
      mul_nonneg (mul_nonneg hs ht) (sq_nonneg (p 2 - q 2))]

variable {ε K m : ℝ} {p : EuclideanSpace ℝ (Fin 3)}

/-- In the ball the region is small. -/
private theorem norm_lt_of_mem (hK : 0 < K) (hK' : K ≤ 1 / 3) (hm : 0 ≤ m)
    (hKm : 9 / K ^ 2 + 6 ≤ m ^ 2) (hp : p ∈ tongueRegion ε K) (h1 : -3 ≤ p 1) : ‖p‖ < m := by
  obtain ⟨B, hB⟩ : ∃ B, K * B = 3 + K ^ 2 / 8 := ⟨(3 + K ^ 2 / 8) / K, mul_div_cancel₀ _ hK.ne'⟩
  have hB' : B ^ 2 < m ^ 2 := by
    refine lt_of_lt_of_le ?_ hKm
    have h2 : (K * B) ^ 2 < 9 + 6 * K ^ 2 := by
      rw [hB]
      nlinarith [pow_pos hK 2, pow_le_pow_left₀ hK.le hK' 2]
    have h3 : 9 / K ^ 2 + 6 = (9 + 6 * K ^ 2) / K ^ 2 := by field_simp
    rw [h3, lt_div_iff₀ (by positivity)]
    linarith [mul_pow K B 2]
  have h2 : p 1 ≤ B := le_of_mul_le_mul_left (by
    linarith [hp.2, sq_nonneg (p 0), sq_nonneg (p 2)]) hK
  have h3 : 4 ≤ B := le_of_mul_le_mul_left (by linarith [sq_nonneg K]) hK
  refine (sq_lt_sq₀ (norm_nonneg _) hm).1 (lt_of_le_of_lt ?_ hB')
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have h4 := hp.2
  nlinarith [mul_nonneg (sub_nonneg.2 h2) (show 0 ≤ p 1 + 3 by linarith),
    mul_nonneg (sub_nonneg.2 h2) (show 0 ≤ B - 3 - K by linarith)]

/-- The region lies in the place of the changes. -/
private theorem mem_place (hε : 0 < ε) (hK : 0 < K) (hK' : K ≤ 1 / 3) (hm : 5 ≤ m)
    (hKm : 9 / K ^ 2 + 6 ≤ m ^ 2) (hp : p ∈ tongueRegion ε K) : tonguePoint ε p ∈ place ε m := by
  rcases le_or_gt (-3) (p 1) with h1 | h1
  · exact .inr ⟨p, .inl (norm_lt_of_mem hK hK' (by linarith) hKm hp h1).le, rfl⟩
  rcases le_or_gt (-1) (2 * ε * p 1) with h2 | h2
  · refine .inr ⟨p, .inr ⟨by linarith, h2, ?_⟩, rfl⟩
    rw [abs_of_neg (by linarith)]
    nlinarith [hp.2]
  · refine .inl ?_
    show ‖(tonguePoint ε p).2‖ ≤ 1
    rw [← tonguePoint_smul, norm_tonguePoint]
    exact Real.exp_le_one_iff.2 (show 1 / 2 + ε * p 1 ≤ 0 by linarith)

/-- The angles in the region are small. -/
private theorem abs_lt_of_mem (hε : 0 < ε) (hε' : ε ≤ 1) (hK : 0 < K) (hK' : K ≤ 1 / 3)
    (hp : p ∈ tongueRegion ε K) : |ε * p 0| < Real.pi ∧ |ε * p 2| < Real.pi := by
  have h1 : (ε * p 0) ^ 2 + (ε * p 2) ^ 2 < 3 ^ 2 := by
    have h1 : ε ^ 2 * (p 0 ^ 2 + p 2 ^ 2) ≤ ε ^ 2 * (3 + K ^ 2 / 8) - ε * K * (ε * p 1) := by
      have := mul_le_mul_of_nonneg_left hp.2 (sq_nonneg ε)
      linarith
    have h2 : -(ε * K * (ε * p 1)) ≤ ε * K := by
      have := mul_le_mul_of_nonneg_left hp.1 (mul_pos hε hK).le
      linarith
    have h3 : ε * K ≤ 1 := (mul_le_mul hε' hK' hK.le zero_le_one).trans (by norm_num)
    have h4 : ε ^ 2 * (3 + K ^ 2 / 8) ≤ 1 * 4 :=
      mul_le_mul (pow_le_one₀ hε.le hε') (by nlinarith) (by positivity) zero_le_one
    linarith [mul_pow ε (p 0) 2, mul_pow ε (p 2) 2]
  exact ⟨(abs_lt_of_sq_lt_sq (by linarith [sq_nonneg (ε * p 2)]) (by norm_num)).trans
    Real.pi_gt_three, (abs_lt_of_sq_lt_sq (by linarith [sq_nonneg (ε * p 0)]) (by norm_num)).trans
      Real.pi_gt_three⟩

/-- The coordinates are injective on the region and the ball. -/
private theorem eq_of_mem (hε : 0 < ε) (hε' : ε ≤ 1) (hK : 0 < K) (hK' : K ≤ 1 / 3)
    (hp : p ∈ tongueRegion ε K) {q : EuclideanSpace ℝ (Fin 3)} (hq : ε * ‖q‖ ≤ 1)
    (h : tonguePoint ε q = tonguePoint ε p) : q = p := by
  have h1 (i : Fin 3) : |ε * q i| < Real.pi := by
    rw [abs_mul, abs_of_pos hε]
    exact ((mul_le_mul_of_nonneg_left (PiLp.norm_apply_le q i) hε.le).trans hq).trans_lt
      (by linarith [Real.pi_gt_three])
  rw [← tonguePoint_smul ε q, ← tonguePoint_smul ε p] at h
  exact smul_right_injective _ hε.ne'
    (injOn_tonguePoint_of_abs_lt ⟨h1 0, h1 2⟩ (abs_lt_of_mem hε hε' hK hK' hp) h)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [SigmaCompactSpace Y] {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace (𝓡 3) X] {T : MetricFrame (𝓡 3) X 3} {F : QuaternionBundle T}
  {S : InstantonKnot.MetricFrame (𝓡 3) Y 3} {C : ConeStructure (𝓡 3) Y} {q : X ≃ₜ Y}
  {a b : ℝ} {Ψ : Circle × ℂ → Y} {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y)}
  {R : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4} {G : QuaternionBundle R}

/-- **The bundle near the core of the solid torus** does not change. -/
theorem IsHostChange.exists_isCoveredAt (hε : 0 < ε) (hε' : ε < 1 / 2) (hΨ : IsHost F S C q ε m Ψ)
    (hG : IsHostChange F G S q ε m Ψ a b)
    {o : Manifold.Orientation ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)}
    (ho : (Orientation.euclidean 3).Preserves o (tonguePoint 1)) :
    ∃ (_ : OrbifoldSpace ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ))
      (T' : MetricFrame ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ) 3) (F' : QuaternionBundle T')
      (U V : Circle × ℂ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), F'.IsHopfOver o (fun x => (x.2, x.1)) U ∧
        (∀ x p q, V x (p * q) = V x p * V x q) ∧ ∀ t ∈ Ioo (a - 4) (b + 4), ∀ x : Circle × ℂ,
          ‖x.2‖ ≤ 1 → F'.cylinder.toMetricBundle.IsCoveredAt G.toMetricBundle
            (fun p => (p.1, Ψ p.2)) (fun p => V p.2) (t, x) := by
  obtain ⟨j, hj, hjq, hF⟩ := hΨ.exists_isHopfAlong
  obtain ⟨_, T', F', U, V, hU, hT', hV, hV'⟩ := hF o ho
  obtain ⟨i, hi, his, -, hi'⟩ := hG.exists_isIdentification
  refine ⟨_, T', F', U, V, hU, hV, fun t ht x hx => ?_⟩
  have h1 : j x = q.symm (Ψ x) := (q.eq_symm_apply).2 (hjq x (hj x hx))
  have h2 : (t, j x) ∈ i.source := by
    rw [h1]
    refine his t ht x (.inl hx) fun _ ⟨p, hp, hpx⟩ => ?_
    have h3 : ‖x.2‖ = Real.exp (1 / 2 + ε * p 1) := by
      rw [← hpx, ← tonguePoint_smul, norm_tonguePoint]
      rfl
    have h4 := (abs_le.1 ((PiLp.norm_apply_le p 1).trans (mem_closedBall_zero_iff.1 hp))).1
    have h5 := Real.exp_lt_exp.2 (show 0 < 1 / 2 + ε * p 1 by nlinarith)
    rw [Real.exp_zero, ← h3] at h5
    exact h5.not_ge hx
  have h3 := (hi'.isCovered.isCoveredAt hi'.isPositive h2).trans
    ((hV'.isCoveredAt hT' (hj x hx)).prodMap t) rfl
  refine (h3.of_eventuallyEq (.of_forall fun _ => rfl)).congr ?_
  have h4 : ContinuousAt (fun p : ℝ × (Circle × ℂ) => (p.1, j p.2)) (t, x) :=
    continuousAt_fst.prodMk (ContinuousAt.comp (f := Prod.snd) (j.continuousAt (hj x hx))
      continuousAt_snd)
  filter_upwards [h4.eventually (i.open_source.mem_nhds h2),
    continuousAt_snd.eventually (j.open_source.mem_nhds (hj x hx))] with p hp hp'
  exact ((hi _ hp).trans (congrArg (Prod.mk p.1) (hjq _ hp'))).symm

/-- **The bundle over the ball and the tongue** is always that of the functions and self-dual
two-forms. -/
theorem IsHostChange.exists_isCoveredAt_selfDualAlgebra (hε : 0 < ε) (hK : 0 < K) (hK' : K ≤ 1 / 3)
    (hm : 5 ≤ m) (hKm : 9 / K ^ 2 + 6 ≤ m ^ 2) (hεm : 2 * ε * m < 1) (hΨ : IsHost F S C q ε m Ψ)
    (hG : IsHostChange F G S q ε m Ψ a b) (hC : ∀ p : EuclideanSpace ℝ (Fin 3), 1 ≤ ‖p‖ → ‖p‖ ≤ m →
      Ψ (tonguePoint ε p) ∈ C.zeros → p 1 ^ 2 ≤ p 0 ^ 2 + p 2 ^ 2) :
    ∃ W : ConeManifold D → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ x p q, W x (p * q) = W x p * W x q) ∧
      ∀ t ∈ Ioo (a - 4) (b + 4), ∀ p : EuclideanSpace ℝ (Fin 3), -1 ≤ ε * p 1 →
        p 0 ^ 2 + p 2 ^ 2 + K * p 1 ≤ 3 + K ^ 2 / 8 →
          R.selfDualAlgebra.toMetricBundle.IsCoveredAt G.toMetricBundle id W
            (t, Ψ (tonguePoint ε p)) := by
  have hε' : ε ≤ 1 := by nlinarith
  have hball {p p' : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ tongueRegion ε K) {r : ℝ} (hr : r ≤ m)
      (hp' : p' ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) r)
      (h : tonguePoint ε p' = tonguePoint ε p) : ‖p‖ ≤ r := by
    rw [mem_closedBall_zero_iff] at hp'
    rwa [← eq_of_mem hε hε' hK hK' hp (by nlinarith) h]
  obtain ⟨A, hA, V, hVA, hV, hVF, hV1⟩ := hΨ.exists_isCovered_formAlgebra hε
    (isCompact_tongueRegion hε hK) convex_tongueRegion
    (fun p hp => abs_lt_of_mem hε hε' hK hK' hp) (a := -3) (b := -2) (by norm_num)
    (fun p hp h1 => norm_lt_of_mem hK hK' (by linarith) hKm hp h1)
    (fun p hp h1 h2 => by
      rcases hΨ.eq_zero_or (mem_place hε hK hK' hm hKm hp) h2 with h3 | ⟨p', hp', h3⟩
      · exact neg_ne_zero.2 (Complex.exp_ne_zero _) h3
      have h4 : 1 ≤ ‖p‖ := by
        have := PiLp.norm_apply_le p 1
        rw [Real.norm_eq_abs, abs_of_neg (by linarith)] at this
        linarith
      have h5 := hC p h4 (hball hp le_rfl hp' h3) h2
      nlinarith [hp.2])
    ⟨0, ⟨by simp, by simpa using by positivity⟩, by simp⟩
  refine ⟨fun z => V (q.symm (z : ℝ × Y).2), fun x => hV _, fun t ht p hp1 hp2 => ?_⟩
  have hp : p ∈ tongueRegion ε K := ⟨hp1, hp2⟩
  rcases le_or_gt (-2) (p 1) with h1 | h1
  · obtain ⟨O, hO, hOm, hO'⟩ := hG.exists_agreesAlong
    have h2 := hO'.isCovered.isCoveredAt hO'.isPositive
      (hOm t ht p (norm_lt_of_mem hK hK' (by linarith) hKm hp (by linarith)).le)
    refine h2.of_eventuallyEq ?_
    have h3 : ∀ᶠ y in 𝓝 (Ψ (tonguePoint ε p)), V (q.symm y) = .refl ℝ ℍ[ℝ] := by
      rw [← (hΨ.isLocalDiffeomorph_tongue hε.ne').isLocalHomeomorph.map_nhds_eq p, eventually_map]
      exact hV1.filter_mono (nhds_le_nhdsSet (show p ∈ tongueRegion ε K ∩ {p | -2 ≤ p 1} from
        ⟨hp, h1⟩))
    exact (continuous_snd (X := ℝ).tendsto (t, Ψ (tonguePoint ε p))).eventually h3
  · obtain ⟨i, hi, his, hiR, hi'⟩ := hG.exists_isIdentification
    have h2 : (t, q.symm (Ψ (tonguePoint ε p))) ∈ i.source := by
      refine his t ht _ (mem_place hε hK hK' hm hKm hp) fun _ ⟨p', hp', h3⟩ => ?_
      have h4 := hball hp (by linarith) hp' h3
      have := (PiLp.norm_apply_le p 1).trans h4
      rw [Real.norm_eq_abs, abs_of_neg (by linarith)] at this
      linarith
    have h3 : i (t, q.symm (Ψ (tonguePoint ε p))) = (t, Ψ (tonguePoint ε p)) :=
      (hi _ h2).trans (congrArg (Prod.mk t) (q.apply_symm_apply _))
    have h4 := hiR.selfDualAlgebra.symm.trans T.agreesAlong_cylinder.symm
    have h5 : T.IsPositive T (.ofSet A hA) :=
      ((MetricBundle.AgreesAlong.refl T.formAlgebra.toMetricBundle).of_eqOn (j' := .ofSet A hA)
        (subset_univ _) fun _ _ => rfl).isPositive
    have h6 := (hi'.isCovered.isCoveredAt hi'.isPositive h2).trans
      ((hVF.isCoveredAt h5 (hVA p hp)).prodMap t) rfl
    rw [← h3]
    have h7 := h6.trans (h4.isCovered.isCoveredAt h4.isPositive ⟨i.map_source h2, mem_univ _⟩)
      (i.left_inv h2)
    have h8 := i.open_target.mem_nhds (i.map_source h2)
    refine (h7.of_eventuallyEq ?_).congr ?_
    · filter_upwards [h8] with z hz
      have h9 : q (i.symm z).2 = (z : ℝ × Y).2 :=
        congrArg Prod.snd ((hi _ (i.map_target hz)).symm.trans (i.right_inv hz))
      rw [← h9, q.symm_apply_apply]
      rfl
    · filter_upwards [h8] with z hz
      exact (i.right_inv hz).symm

end FurtherProofs.SingularCube
