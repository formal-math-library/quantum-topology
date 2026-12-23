/-
Solid tori round a circle with a tongue that reaches a ball.
-/
import Canon.Lemmas.Manifold.AvoidCurves
import Canon.Lemmas.Manifold.BallStretch
import Canon.Lemmas.Manifold.DiscTheoremLarge
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Skein.PreservesLocalDiffeo
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Tongues

An open solid torus round a circle of a link reaches any ball off the link, by a thin tongue which
leaves the torus opposite to a given arc.

## Main definition

* `FurtherProofs.SingularCube.tonguePoint`: coordinates of the solid torus near the tongue.

## Main results

* `FurtherProofs.SingularCube.isPreconnected_compl_tube`: the complement of a closed tube is
  connected if that of its core is.
* `FurtherProofs.SingularCube.exists_tongue`: the solid torus with the tongue.
-/

open Set Function Metric Manifold Module Filter
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.SingularCube

/-- Coordinates of the solid torus near the radius opposite to the arc. -/
def tonguePoint (ε : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : Circle × ℂ :=
  (Circle.exp (ε * p 0), -Complex.exp (1 / 2 + ε * (p 1 + p 2 * Complex.I)))

/-- The coordinates at another scale. -/
theorem tonguePoint_smul (ε : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    tonguePoint 1 (ε • p) = tonguePoint ε p := by
  simp [tonguePoint, mul_add, mul_assoc]

/-- The distance of a point of the tongue from the core of the solid torus. -/
theorem norm_tonguePoint (p : EuclideanSpace ℝ (Fin 3)) :
    ‖(tonguePoint 1 p).2‖ = Real.exp (1 / 2 + p 1) := by
  simp [tonguePoint, Complex.norm_exp]

/-- The coordinates near the tongue are smooth. -/
theorem contMDiff_tonguePoint : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (tonguePoint 1) := by
  have h (i : Fin 3) : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i := by fun_prop
  have hc (i : Fin 3) : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => (p i : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (h i)
  exact (contMDiff_circleExp.comp (contDiff_const.mul (h 0)).contMDiff).prodMk
    (contDiff_const.add (contDiff_const.mul
      ((hc 1).add ((hc 2).mul contDiff_const)))).cexp.neg.contMDiff

private theorem abs_apply_lt {p : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hp : ‖p‖ < r) (i : Fin 3) :
    |p i| < r :=
  (PiLp.norm_apply_le p i).trans_lt hp

/-- The coordinates near the tongue are injective, as long as the two angles are small. -/
theorem injOn_tonguePoint_of_abs_lt :
    InjOn (tonguePoint 1) {p | |p 0| < Real.pi ∧ |p 2| < Real.pi} := fun p hp q hq h => by
  obtain ⟨hp0, hp2⟩ := hp.imp abs_lt.1 abs_lt.1
  obtain ⟨hq0, hq2⟩ := hq.imp abs_lt.1 abs_lt.1
  obtain ⟨h0, h1⟩ := Prod.ext_iff.1 h
  have h2 := congrArg (fun z : Circle => Complex.arg z) h0
  simp only [tonguePoint, one_mul] at h2
  rw [Circle.arg_exp hp0.1 hp0.2.le, Circle.arg_exp hq0.1 hq0.2.le] at h2
  have h3 := Complex.exp_inj_of_neg_pi_lt_of_le_pi (by simpa using hp2.1) (by simpa using hp2.2.le)
    (by simpa using hq2.1) (by simpa using hq2.2.le) (neg_injective h1)
  have h4 := congrArg Complex.re h3
  have h5 := congrArg Complex.im h3
  simp at h4 h5
  ext i
  fin_cases i
  · exact h2
  · exact h4
  · exact h5

/-- The coordinates near the tongue are injective. -/
theorem injOn_tonguePoint : InjOn (tonguePoint 1) (ball 0 1) :=
  injOn_tonguePoint_of_abs_lt.mono fun p hp => by
    have h (i : Fin 3) : |p i| < Real.pi := (abs_apply_lt (mem_ball_zero_iff.1 hp) i).trans
      (by linarith [Real.two_le_pi])
    exact ⟨h 0, h 2⟩

/-- The points near the radius opposite to the arc do not lie on the arc. -/
private theorem tonguePoint_ne {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ < 1) {r : ℝ} (hr : 0 ≤ r) :
    (tonguePoint 1 p).2 ≠ r := fun h => by
  have h1 := congrArg Complex.re h
  have h2 := abs_lt.1 (abs_apply_lt hp 2)
  have h3 := Real.cos_pos_of_mem_Ioo (x := p 2) ⟨by linarith [Real.one_le_pi_div_two],
    by linarith [Real.one_le_pi_div_two]⟩
  have h4 := mul_pos (Real.exp_pos (1 / 2 + p 1)) h3
  simp [tonguePoint, Complex.exp_re] at h1
  norm_num at h1 h4
  linarith

/-- The complement of a tube in an open solid torus is connected if that of its core is. -/
theorem isPreconnected_compl_tube {Y : Type*} [TopologicalSpace Y] [T2Space Y] {C : Set Y}
    {τ : Circle × ℂ → Y} (hτ : Topology.IsOpenEmbedding τ)
    (hτC : ∀ x, τ x ∈ C ↔ x.1 = 1 ∧ ∃ r : ℝ, 0 ≤ r ∧ x.2 = r)
    (hW : IsPreconnected (C ∪ range fun a => τ (a, 0))ᶜ) :
    IsPreconnected (C ∪ τ '' {x | ‖x.2‖ ≤ 1})ᶜ := by
  let s : Circle × ℂ → Circle × ℂ := fun x => (x.1, max 1 (‖x.2‖⁻¹ + 1 / 2) • x.2)
  have hs (x : Circle × ℂ) (hx : 2 ≤ ‖x.2‖) : s x = x := by
    have h1 : max 1 (‖x.2‖⁻¹ + 1 / 2) = 1 := max_eq_left (by
      have := inv_anti₀ two_pos hx
      linarith)
    simp only [s, h1, one_smul]
  have hsC {a : Circle} {z : ℂ} {k : ℝ} (hk : 0 < k) : τ (a, k • z) ∈ C ↔ τ (a, z) ∈ C := by
    rw [hτC, hτC]
    refine and_congr_right fun _ => ⟨fun ⟨r, hr, h⟩ => ⟨k⁻¹ * r, by positivity, ?_⟩,
      fun ⟨r, hr, h⟩ => ⟨k * r, by positivity, ?_⟩⟩
    · rw [Complex.ofReal_mul, ← h, ← Complex.real_smul, inv_smul_smul₀ hk.ne']
    · rw [Complex.ofReal_mul, ← Complex.real_smul]
      exact congrArg (k • ·) h
  have hP (x : Circle × ℂ) : implantOn τ univ s (τ x) = τ (s x) :=
    implantOn_apply hτ.injective.injOn s (mem_univ x)
  have hP' {y : Y} (hy : y ∉ range τ) : implantOn τ univ s y = y :=
    implantOn_of_notMem s (by rwa [image_univ])
  have hc : ContinuousOn (implantOn τ univ s) (C ∪ range fun a => τ (a, 0))ᶜ := fun y hy => by
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hyτ : y ∈ range τ
    · obtain ⟨x, rfl⟩ := hyτ
      have hx : x.2 ≠ 0 := fun h => hy (.inr ⟨x.1, congrArg τ (Prod.ext rfl h.symm)⟩)
      rw [← hτ.continuousAt_iff]
      refine (hτ.continuous.continuousAt.comp (f := s) ?_).congr (.of_forall fun x => (hP x).symm)
      exact continuousAt_fst.prodMk ((continuousAt_const.max (((continuousAt_snd.norm).inv₀
        (norm_ne_zero_iff.2 hx)).add continuousAt_const)).smul continuousAt_snd)
    · have h1 : IsClosed (τ '' univ ×ˢ closedBall 0 2) :=
        ((isCompact_univ.prod (isCompact_closedBall 0 2)).image hτ.continuous).isClosed
      refine continuousAt_id.congr ?_
      filter_upwards [h1.isOpen_compl.mem_nhds (x := y) fun ⟨x, _, hx⟩ => hyτ ⟨x, hx⟩] with y' hy'
      by_cases hy'τ : y' ∈ range τ
      · obtain ⟨x, rfl⟩ := hy'τ
        have h2 : ¬ ‖x.2‖ ≤ 2 := fun h => hy' ⟨x, ⟨mem_univ _, mem_closedBall_zero_iff.2 h⟩, rfl⟩
        rw [hP, hs x (not_le.1 h2).le, id]
      · exact (hP' hy'τ).symm
  have h := hW.image _ hc
  convert h using 1
  ext y
  constructor
  · intro hy
    by_cases hyτ : y ∈ range τ
    · obtain ⟨⟨a, z⟩, rfl⟩ := hyτ
      have hz : 1 < ‖z‖ := not_le.1 fun h => hy (.inr ⟨(a, z), h, rfl⟩)
      have hz0 : 0 < ‖z‖ := one_pos.trans hz
      obtain ⟨k, hk, hks⟩ : ∃ k : ℝ, 0 < k ∧ s (a, k • z) = (a, z) := by
        by_cases h2 : 2 ≤ ‖z‖
        · exact ⟨1, one_pos, by rw [one_smul]; exact hs (a, z) h2⟩
        · have hk : 0 < 2 * (‖z‖ - 1) / ‖z‖ := by
            have := sub_pos.2 hz
            positivity
          refine ⟨_, hk, ?_⟩
          have h3 : ‖(2 * (‖z‖ - 1) / ‖z‖) • z‖ = 2 * (‖z‖ - 1) := by
            rw [norm_smul, Real.norm_of_nonneg hk.le, div_mul_cancel₀ _ hz0.ne']
          have h4 : (2 * (‖z‖ - 1))⁻¹ + 1 / 2 = ‖z‖ / (2 * (‖z‖ - 1)) := by
            have := (sub_pos.2 hz).ne'
            field_simp
            ring
          have h5 : 1 ≤ ‖z‖ / (2 * (‖z‖ - 1)) := by
            rw [le_div_iff₀ (by linarith)]
            linarith
          simp only [s, h3, h4, max_eq_right h5, smul_smul]
          rw [div_mul_div_cancel₀ (by linarith), div_self hz0.ne', one_smul]
      refine ⟨τ (a, k • z), ?_, by rw [hP, hks]⟩
      rintro (h' | ⟨b, hb⟩)
      · exact hy (.inl ((hsC hk).1 h'))
      · have h3 := congrArg Prod.snd (hτ.injective hb)
        exact hz0.ne' (norm_eq_zero.2 ((smul_eq_zero.1 h3.symm).resolve_left hk.ne'))
    · refine ⟨y, ?_, hP' hyτ⟩
      rintro (h' | ⟨b, hb⟩)
      · exact hy (.inl h')
      · exact hyτ ⟨_, hb⟩
  · rintro ⟨y, hy, rfl⟩
    by_cases hyτ : y ∈ range τ
    · obtain ⟨⟨a, z⟩, rfl⟩ := hyτ
      have hz : 0 < ‖z‖ := norm_pos_iff.2 fun h => hy (.inr ⟨a, congrArg τ (Prod.ext rfl h.symm)⟩)
      have hk : 0 < max 1 (‖z‖⁻¹ + 1 / 2) := one_pos.trans_le (le_max_left _ _)
      rw [hP]
      rintro (h' | ⟨b, hb, hb'⟩)
      · exact hy (.inl ((hsC hk).1 h'))
      · rw [hτ.injective hb'] at hb
        have h1 : max 1 (‖z‖⁻¹ + 1 / 2) * ‖z‖ ≤ 1 := by
          have h2 : ‖max 1 (‖z‖⁻¹ + 1 / 2) • z‖ ≤ 1 := hb
          rwa [norm_smul, Real.norm_of_nonneg hk.le] at h2
        have h2 := (mul_le_mul_of_nonneg_right (le_max_right 1 (‖z‖⁻¹ + 1 / 2)) hz.le).trans h1
        rw [add_mul, inv_mul_cancel₀ hz.ne'] at h2
        linarith
    · rw [hP' hyτ]
      rintro (h' | ⟨b, -, hb⟩)
      · exact hy (.inl h')
      · exact hyτ ⟨_, hb⟩

variable {Y : Type*} {C Γ : Set Y} {τ : Circle × ℂ → Y}

/-- Points of the tongue do not lie in the tube or on the arc. -/
private theorem tongue_notMem (hτi : Injective τ)
    (hτC : ∀ x, τ x ∈ C ↔ x.1 = 1 ∧ ∃ r : ℝ, 0 ≤ r ∧ x.2 = r) {u : EuclideanSpace ℝ (Fin 3)}
    (hu : ‖u‖ < 1) (hu1 : -(1 / 2) < u 1) :
    τ (tonguePoint 1 u) ∉ C ∪ τ '' {x | ‖x.2‖ ≤ 1} := by
  rintro (h | ⟨x, hx, h⟩)
  · obtain ⟨-, r, hr, h1⟩ := (hτC _).1 h
    exact tonguePoint_ne hu hr h1
  · rw [hτi h, mem_ofPred_eq, norm_tonguePoint] at hx
    have h1 := Real.exp_le_one_iff.1 hx
    linarith

variable [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [T2Space Y]

/-- **The tongue reaches the ball.** -/
private theorem exists_diffeomorph_tongue (o : Manifold.Orientation (𝓡 3) Y) (hC : IsClosed C)
    (hτ : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ τ) (hτi : Injective τ)
    (hτo : (Orientation.euclidean 3).Preserves o fun p => τ (tonguePoint 1 p))
    (hτC : ∀ x, τ x ∈ C ↔ x.1 = 1 ∧ ∃ r : ℝ, 0 ≤ r ∧ x.2 = r)
    {Q : EuclideanSpace ℝ (Fin 3) → Y}
    (hQ : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ Q)
    (hQi : InjOn Q (closedBall 0 2)) (hQo : (Orientation.euclidean 3).Preserves o Q)
    (hQC : Disjoint (Q '' closedBall 0 2) C) (hQτ : Disjoint (Q '' closedBall 0 2) (range τ))
    (hW : IsPreconnected (C ∪ range fun a => τ (a, 0))ᶜ) :
    ∃ g : Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y, (∀ᶠ y in 𝓝ˢ (C ∪ τ '' {x | ‖x.2‖ ≤ 1}), g y = y) ∧
      ∀ v, ‖v‖ ≤ 7 / 4 → g (τ (tonguePoint 1 ((1 / 20 : ℝ) • v))) = Q v := by
  have hemb : Topology.IsOpenEmbedding τ :=
    hτ.isLocalHomeomorph.isOpenEmbedding_of_injective hτi
  have hj : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ fun p =>
      τ (tonguePoint 1 p) :=
    Skein.isLocalDiffeomorph_of_preserves (hτ.contMDiff.comp contMDiff_tonguePoint) hτo
  have hcl : IsClosed (C ∪ τ '' {x | ‖x.2‖ ≤ 1}) := by
    refine hC.union (IsCompact.isClosed ?_)
    have h1 : {x : Circle × ℂ | ‖x.2‖ ≤ 1} = univ ×ˢ closedBall 0 1 := by
      ext x
      simp
    rw [h1]
    exact (isCompact_univ.prod (isCompact_closedBall 0 1)).image hemb.continuous
  let S : EuclideanSpace ℝ (Fin 3) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (1 / 20 : ℝ) (by norm_num))).toDiffeomorph
  have hball {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ ball 0 2) : ‖S v‖ < 1 / 10 := by
    rw [mem_ball_zero_iff] at hv
    have h1 : ‖(1 / 20 : ℝ) • v‖ = 1 / 20 * ‖v‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have h2 : ‖S v‖ = 1 / 20 * ‖v‖ := h1
    linarith
  obtain ⟨g, -, ⟨K, hK, hKW, hgK⟩, hgf⟩ := exists_diffeomorph_eqOn_closedBall_of_isPreconnected o
    hcl.isOpen_compl (isPreconnected_compl_tube hemb hτC hW)
    (fun _ _ => BoundarylessManifold.isInteriorPoint) (r := 7 / 4) (b := 2) (by norm_num)
    (by norm_num) (f := (fun p => τ (tonguePoint 1 p)) ∘ S) (f' := Q)
    (fun v => IsLocalDiffeomorphAt.comp _ _ (S.isLocalDiffeomorph v) (hj (S v)))
    (fun u hu v hv h => S.injective (injOn_tonguePoint
      (mem_ball_zero_iff.2 ((hball hu).trans (by norm_num)))
      (mem_ball_zero_iff.2 ((hball hv).trans (by norm_num))) (hτi h)))
    (fun v => Orientation.PreservesAt.comp (hτo (S v)) (Orientation.preservesAt_ofModel_of_det_pos _
      (by
        have h1 : fderiv ℝ S v = (1 / 20 : ℝ) • .id ℝ _ :=
          ((hasFDerivAt_id v).const_smul (1 / 20 : ℝ)).fderiv
        rw [h1, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
          ContinuousLinearMap.coe_id, LinearMap.det_smul, LinearMap.det_id]
        positivity)) (hj.mdifferentiable (by simp) _) (S.mdifferentiable (by simp) v))
    (fun v hv => tongue_notMem hτi hτC ((hball hv).trans (by norm_num)) (by
      have := abs_lt.1 (abs_apply_lt (hball hv) 1)
      linarith)) hQ (hQi.mono ball_subset_closedBall) hQo
    (fun v hv => by
      have h1 := mem_image_of_mem Q (ball_subset_closedBall hv)
      rintro (h | ⟨x, -, h⟩)
      · exact disjoint_left.1 hQC h1 h
      · exact disjoint_left.1 hQτ h1 ⟨x, h⟩)
  exact ⟨g, eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhdsSet.2
    (subset_compl_comm.1 hKW)) hgK, fun v hv => hgf v (mem_closedBall_zero_iff.2 hv)⟩

/-- The axis of the tongue. -/
private def axis (s : ℝ) : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 (-s)

private theorem norm_axis {s : ℝ} (hs : 0 ≤ s) : ‖axis s‖ = s := by
  rw [axis, PiLp.norm_single, norm_neg, Real.norm_of_nonneg hs]

private theorem contDiff_axis : ContDiff ℝ ∞ axis := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [axis] <;> fun_prop

/-- **The tongue reaches the ball off the link.** -/
private theorem exists_diffeomorph_tongue_avoid (o : Manifold.Orientation (𝓡 3) Y)
    (hΓ : IsClosed Γ)
    {ι : Type*} [Countable ι] {c : ι → ℝ → Y} {D : ι → Set ℝ} (hD : ∀ i, IsOpen (D i))
    (hc : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) ∞ (c i) (D i)) (hΓc : Γ ⊆ ⋃ i, c i '' D i)
    (hC : IsClosed C)
    (hτ : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ τ) (hτi : Injective τ)
    (hτo : (Orientation.euclidean 3).Preserves o fun p => τ (tonguePoint 1 p))
    (hτΓ : ∀ x, τ x ∈ Γ ↔ x.2 = 0)
    (hτC : ∀ x, τ x ∈ C ↔ x.1 = 1 ∧ ∃ r : ℝ, 0 ≤ r ∧ x.2 = r)
    {Q : EuclideanSpace ℝ (Fin 3) → Y}
    (hQ : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ Q)
    (hQi : InjOn Q (closedBall 0 2)) (hQo : (Orientation.euclidean 3).Preserves o Q)
    (hQC : Disjoint (Q '' closedBall 0 2) C) (hQτ : Disjoint (Q '' closedBall 0 2) (range τ))
    (hQΓ : ∀ q, 1 ≤ ‖q‖ → ‖q‖ ≤ 2 → Q q ∈ Γ → q 1 ^ 2 ≤ q 0 ^ 2 + q 2 ^ 2)
    (hW : IsPreconnected (C ∪ range fun a => τ (a, 0))ᶜ) :
    ∃ g : Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y, (∀ y ∈ C, g y = y) ∧
      (∀ᶠ x in 𝓝ˢ {x : Circle × ℂ | ‖x.2‖ ≤ 1}, g (τ x) = τ x) ∧
      (∀ v, ‖v‖ ≤ 5 / 4 → g (τ (tonguePoint 1 ((1 / 20 : ℝ) • v))) = Q v) ∧
      ∀ s ∈ Icc (1 / 20 : ℝ) (1 / 2), g (τ (tonguePoint 1 (axis s))) ∉ Γ := by
  obtain ⟨g, hgZ, hgQ⟩ := exists_diffeomorph_tongue o hC hτ hτi hτo hτC hQ hQi hQo hQC hQτ hW
  let q : EuclideanSpace ℝ (Fin 3) → Y := fun u => g (τ (tonguePoint 1 u))
  have hq : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ q := fun u =>
    IsLocalDiffeomorphAt.comp _ _ ((Skein.isLocalDiffeomorph_of_preserves
      (hτ.contMDiff.comp contMDiff_tonguePoint) hτo) u) (g.isLocalDiffeomorph _)
  have hqi : InjOn q (ball 0 1) := fun u hu v hv h =>
    injOn_tonguePoint hu hv (hτi (g.injective h))
  have hqs : Continuous fun s => q (axis s) := hq.contMDiff.continuous.comp contDiff_axis.continuous
  have hstart (s : ℝ) (hs : s ∈ Icc (1 / 20 : ℝ) (3 / 40)) : q (axis s) ∉ Γ := fun h => by
    have h1 : ‖(20 : ℝ) • axis s‖ = 20 * s := by
      rw [norm_smul, norm_axis (by linarith [hs.1]), Real.norm_of_nonneg (by norm_num)]
    have h2 : q (axis s) = Q ((20 : ℝ) • axis s) := by
      rw [← hgQ _ (by rw [h1]; linarith [hs.2]), smul_smul]
      norm_num [q]
    have h3 := hQΓ _ (by rw [h1]; linarith [hs.1]) (by rw [h1]; linarith [hs.2]) (h2 ▸ h)
    simp [axis] at h3
    nlinarith [hs.1]
  have hend : q (axis (1 / 2)) ∉ Γ := fun h => by
    have h1 : ‖(tonguePoint 1 (axis (1 / 2))).2‖ = 1 := by
      rw [norm_tonguePoint]
      simp [axis]
    have h2 : q (axis (1 / 2)) = _ := hgZ.self_of_nhdsSet _ (.inr ⟨_, h1.le, rfl⟩)
    rw [h2, hτΓ] at h
    rw [h, norm_zero] at h1
    exact zero_ne_one h1
  obtain ⟨η, hη, hηΓ⟩ := Metric.isOpen_iff.1 (hΓ.isOpen_compl.preimage hqs) (1 / 2) hend
  obtain ⟨t, ht, ht2, htη⟩ : ∃ t, 3 / 40 ≤ t ∧ t < 1 / 2 ∧ 1 / 2 - η < t :=
    ⟨max (3 / 40) (1 / 2 - η / 2), le_max_left _ _, max_lt (by norm_num) (by linarith),
      (by linarith : 1 / 2 - η < 1 / 2 - η / 2).trans_le (le_max_right _ _)⟩
  let W : Set (EuclideanSpace ℝ (Fin 3)) := {u | ‖u‖ < 1 ∧ 1 / 16 < ‖u‖ ∧ -(t / 2 + 1 / 4) < u 1}
  have hWo : IsOpen W := (isOpen_lt continuous_norm continuous_const).inter
    ((isOpen_lt continuous_const continuous_norm).inter (isOpen_Ioi.preimage
      (f := fun u : EuclideanSpace ℝ (Fin 3) => u 1) (by fun_prop)))
  have hWb : W ⊆ ball 0 1 := fun u hu => mem_ball_zero_iff.2 hu.1
  obtain ⟨T, -, -, hTW, hT⟩ := exists_push_avoid (I := 𝓡 3) (M := Y) (q := q) (W := W)
    (L := axis '' Icc (3 / 40) t) (by simp) hWo (fun z _ => hq z) (hqi.mono hWb)
    (isCompact_Icc.image contDiff_axis.continuous) (by
      rintro _ ⟨s, hs, rfl⟩
      have h1 := norm_axis (s := s) (by linarith [hs.1])
      refine ⟨by rw [h1]; linarith [hs.2], by rw [h1]; linarith [hs.1], ?_⟩
      simp [axis]
      linarith [hs.2]) contDiff_axis (image_subset_range _ _) hΓ hD hc
    (inter_subset_left.trans hΓc)
    (K := (fun s => q (axis s)) '' (Icc (1 / 20) (3 / 40) ∪ Icc t (1 / 2)))
    ((isCompact_Icc.union isCompact_Icc).image hqs) (disjoint_left.2 (by
      rintro _ ⟨s, hs | hs, rfl⟩
      · exact hstart s hs
      · refine hηΓ ?_
        rw [mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hs.1, hs.2]))
  refine ⟨g.trans (T 1), fun y hy => ?_, ?_, fun v hv => ?_, fun s hs => ?_⟩
  · show T 1 (g y) = y
    have h0 := hgZ.self_of_nhdsSet y (.inl hy)
    rw [h0]
    refine hTW y ?_ 1
    rintro ⟨u, hu, huy⟩
    have h1 : g (τ (tonguePoint 1 u)) = g y := huy.trans h0.symm
    exact tongue_notMem hτi hτC hu.1 (by linarith [hu.2.2]) (g.injective h1 ▸ .inl hy)
  · have h0 : IsOpen {x : Circle × ℂ | ‖x.2‖ < Real.exp (1 / 4 - t / 2)} :=
      isOpen_lt (by fun_prop) continuous_const
    filter_upwards [(hτ.contMDiff.continuous.tendsto_nhdsSet fun x hx =>
      .inr (mem_image_of_mem τ hx)).eventually hgZ, h0.mem_nhdsSet.2 fun x hx =>
        lt_of_le_of_lt hx (Real.one_lt_exp_iff.2 (by linarith))] with x hx hx'
    show T 1 (g (τ x)) = τ x
    rw [hx]
    refine hTW _ ?_ 1
    rintro ⟨u, hu, hux⟩
    have h1 : g (τ (tonguePoint 1 u)) = g (τ x) := hux.trans hx.symm
    rw [← hτi (g.injective h1), norm_tonguePoint, Real.exp_lt_exp] at hx'
    linarith [hu.2.2]
  · show T 1 (g _) = _
    rw [hgQ v (by linarith)]
    refine hTW _ ?_ 1
    rintro ⟨u, hu, huy⟩
    have h1 : ‖(1 / 20 : ℝ) • v‖ = 1 / 20 * ‖v‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have h2 : u = (1 / 20 : ℝ) • v := hqi (hWb hu) (mem_ball_zero_iff.2 (by rw [h1]; linarith))
      (huy.trans (hgQ v (by linarith)).symm)
    have h3 := hu.2.1
    rw [h2, h1] at h3
    linarith
  · show T 1 (q (axis s)) ∉ Γ
    refine hT _ ?_
    rcases le_total s (3 / 40) with h | h
    · exact .inr ⟨s, .inl ⟨hs.1, h⟩, rfl⟩
    · rcases le_total s t with h' | h'
      · exact .inl ⟨_, ⟨s, ⟨h, h'⟩, rfl⟩, rfl⟩
      · exact .inr ⟨s, .inr ⟨h', hs.2⟩, rfl⟩

private theorem norm_sq_three (p : EuclideanSpace ℝ (Fin 3)) :
    ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]

/-- **A tongue to a ball.**  The solid torus `τ` lies round a circle of the link `Γ`, and the ball
`Q` meets `Γ` near no point of the axis of the tongue, off the unit ball.  Then the solid torus can
be changed off a neighbourhood of the circle and off `C`, so that it reaches the ball by a thin
tongue of any small width, which does not meet `Γ`, and so that the ball lies at its end. -/
theorem exists_tongue (o : Manifold.Orientation (𝓡 3) Y) (hΓ : IsClosed Γ)
    {ι : Type*} [Countable ι] {c : ι → ℝ → Y} {D : ι → Set ℝ} (hD : ∀ i, IsOpen (D i))
    (hc : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) ∞ (c i) (D i)) (hΓc : Γ ⊆ ⋃ i, c i '' D i)
    (hC : IsClosed C)
    (hτ : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ τ) (hτi : Injective τ)
    (hτo : (Orientation.euclidean 3).Preserves o fun p => τ (tonguePoint 1 p))
    (hτΓ : ∀ x, τ x ∈ Γ ↔ x.2 = 0)
    (hτC : ∀ x, τ x ∈ C ↔ x.1 = 1 ∧ ∃ r : ℝ, 0 ≤ r ∧ x.2 = r)
    {Q : EuclideanSpace ℝ (Fin 3) → Y}
    (hQ : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ Q)
    (hQi : InjOn Q (closedBall 0 2)) (hQo : (Orientation.euclidean 3).Preserves o Q)
    (hQC : Disjoint (Q '' closedBall 0 2) C) (hQτ : Disjoint (Q '' closedBall 0 2) (range τ))
    (hQΓ : ∀ q, 1 ≤ ‖q‖ → ‖q‖ ≤ 2 → Q q ∈ Γ → q 1 ^ 2 ≤ q 0 ^ 2 + q 2 ^ 2)
    (hW : IsPreconnected (C ∪ range fun a => τ (a, 0))ᶜ) {m : ℝ} (hm : 5 ≤ m) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ (Ψ : Circle × ℂ → Y) (r : EuclideanSpace ℝ (Fin 3) → ℝ),
      IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ Ψ ∧ Injective Ψ ∧
      ((Orientation.euclidean 3).Preserves o fun p => Ψ (tonguePoint 1 p)) ∧
      (∀ᶠ x in 𝓝ˢ {x | ‖x.2‖ ≤ 1}, Ψ x = τ x) ∧ (∀ x, Ψ x ∈ C ↔ τ x ∈ C) ∧
      (∀ p, 0 < r p ∧ ‖r p • p‖ < 3 / 2 ∧ (‖p‖ ≤ 1 → r p = 1) ∧ (1 ≤ ‖p‖ → 1 ≤ ‖r p • p‖)) ∧
      (∀ p, ‖p‖ ≤ m → Ψ (tonguePoint ε p) = Q (r p • p)) ∧
      ∀ p, m ≤ ‖p‖ → p 1 ≤ 0 → -1 ≤ 2 * ε * p 1 → p 0 ^ 2 + p 2 ^ 2 ≤ m + |p 1| →
        Ψ (tonguePoint ε p) ∉ Γ := by
  obtain ⟨g, hgC, hgτ, hgQ, hgΓ⟩ := exists_diffeomorph_tongue_avoid o hΓ hD hc hΓc hC hτ hτi hτo
    hτΓ hτC hQ hQi hQo hQC hQτ hQΓ hW
  have hj : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ fun p =>
      τ (tonguePoint 1 p) :=
    Skein.isLocalDiffeomorph_of_preserves (hτ.contMDiff.comp contMDiff_tonguePoint) hτo
  have hji : InjOn (fun p => τ (tonguePoint 1 p)) (ball 0 1) := fun u hu v hv h =>
    injOn_tonguePoint hu hv (hτi h)
  obtain ⟨δ, hδ, hδΓ⟩ := (isCompact_Icc.image
    contDiff_axis.continuous).exists_thickening_subset_open
    (hΓ.isOpen_compl.preimage (g.continuous.comp hj.contMDiff.continuous))
    (by rintro _ ⟨s, hs, rfl⟩; exact hgΓ s hs)
  have hm0 : 0 < m := by linarith
  refine ⟨min (1 / 16 / m) (min (δ ^ 2) (1 / 1000)), by positivity, fun ε hε hεε₀ => ?_⟩
  have hεm : ε * m ≤ 1 / 16 := (le_div_iff₀ hm0).1 (hεε₀.trans (min_le_left _ _))
  have hεδ : ε ≤ δ ^ 2 := hεε₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε3 : ε ≤ 1 / 1000 := hεε₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨R, hRs, hRε, hRb, hRb', hRa⟩ := exists_radialStretch (E := EuclideanSpace ℝ (Fin 3)) hε
    (a := 1 / 20) (b := 1 / 16) (by linarith) (by norm_num)
  have hRW : MapsTo R (ball 0 1) (ball 0 1) := fun u hu => by
    rcases le_total ‖u‖ (1 / 16) with h | h
    · exact mem_ball_zero_iff.2 ((hRb' u h).trans_lt (by norm_num))
    · rwa [hRb u h]
  have hRC (u : EuclideanSpace ℝ (Fin 3)) (hu : u ∉ closedBall 0 (1 / 16)) : R u = u :=
    hRb u (not_le.1 fun h => hu (mem_closedBall_zero_iff.2 h)).le
  let Φ : Y → Y := implantOn (fun p => τ (tonguePoint 1 p)) (ball 0 1) R
  have hΦ (u : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ < 1) :
      Φ (τ (tonguePoint 1 u)) = τ (tonguePoint 1 (R u)) :=
    implantOn_apply hji R (mem_ball_zero_iff.2 hu)
  have hΦl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ Φ := fun y =>
    isLocalDiffeomorphAt_implantOn isOpen_ball (fun z _ => hj z) hji
      (isCompact_closedBall 0 (1 / 16)) (closedBall_subset_ball (by norm_num))
      R.isLocalDiffeomorph hRC hRW y
  have hΦi : Injective Φ := injective_implantOn hji R.injective hRW
  have hu1 {u : EuclideanSpace ℝ (Fin 3)} (hu : u ∈ closedBall 0 (1 / 16)) : -(1 / 4) < u 1 :=
    (abs_lt.1 (abs_apply_lt ((mem_closedBall_zero_iff.1 hu).trans_lt (by norm_num)) 1)).1
  have hΦC (y : Y) (hy : y ∈ C) : g (Φ y) = y := by
    have h1 : Φ y = y := implantOn_of_notMem_image hji hRC fun ⟨u, hu, huy⟩ =>
      tongue_notMem hτi hτC ((mem_closedBall_zero_iff.1 hu).trans_lt (by norm_num))
        (by linarith [hu1 hu]) (.inl (by rwa [show τ (tonguePoint 1 u) = y from huy]))
    rw [h1, hgC y hy]
  have hΦτ : ∀ᶠ x in 𝓝ˢ {x : Circle × ℂ | ‖x.2‖ ≤ 1}, g (Φ (τ x)) = τ x := by
    have h0 : IsOpen {x : Circle × ℂ | ‖x.2‖ < Real.exp (1 / 4)} :=
      isOpen_lt (by fun_prop) continuous_const
    filter_upwards [hgτ, h0.mem_nhdsSet.2 fun x hx =>
      lt_of_le_of_lt hx (Real.one_lt_exp_iff.2 (by norm_num))] with x hx hx'
    have h1 : Φ (τ x) = τ x := implantOn_of_notMem_image hji hRC fun ⟨u, hu, hux⟩ => by
      rw [← hτi hux, norm_tonguePoint, Real.exp_lt_exp] at hx'
      linarith [hu1 hu]
    rw [h1, hx]
  have hball (p : EuclideanSpace ℝ (Fin 3)) (hp : ‖ε • p‖ ≤ 1 / 16) : ∃ r : ℝ, 0 < r ∧
      r • p = (20 : ℝ) • R (ε • p) ∧ ‖r • p‖ ≤ 5 / 4 ∧ g (Φ (τ (tonguePoint ε p))) = Q (r • p) := by
    obtain ⟨c, hc, hcR⟩ := hRs (ε • p)
    have h1 : (20 * (c * ε)) • p = (20 : ℝ) • R (ε • p) := by
      rw [hcR, smul_smul, smul_smul, mul_assoc]
    have h2 : ‖(20 * (c * ε)) • p‖ ≤ 5 / 4 := by
      rw [h1, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [hRb' _ hp]
    refine ⟨20 * (c * ε), by positivity, h1, h2, ?_⟩
    rw [← hgQ _ h2, h1, smul_smul, ← tonguePoint_smul, hΦ _ (hp.trans_lt (by norm_num))]
    norm_num
  have hR1 (p : EuclideanSpace ℝ (Fin 3)) (hp : 1 ≤ ‖p‖) : 1 ≤ ‖(20 : ℝ) • R (ε • p)‖ := by
    have h2 := hRa (ε • p) (by
      rw [norm_smul, Real.norm_of_nonneg hε.le]
      exact le_mul_of_one_le_right hε.le hp)
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  have hr (p : EuclideanSpace ℝ (Fin 3)) : ∃ r : ℝ,
      (0 < r ∧ ‖r • p‖ < 3 / 2 ∧ (‖p‖ ≤ 1 → r = 1) ∧ (1 ≤ ‖p‖ → 1 ≤ ‖r • p‖)) ∧
        (‖p‖ ≤ m → g (Φ (τ (tonguePoint ε p))) = Q (r • p)) := by
    by_cases hp : ‖p‖ ≤ m
    · have h1 : ‖ε • p‖ ≤ 1 / 16 := by
        rw [norm_smul, Real.norm_of_nonneg hε.le]
        exact (mul_le_mul_of_nonneg_left hp hε.le).trans hεm
      obtain ⟨r, hr, hrp, hr2, hrQ⟩ := hball p h1
      by_cases hp1 : ‖p‖ ≤ 1
      · have h2 : r • p = (1 : ℝ) • p := by
          rw [hrp, hRε _ (by
            rw [norm_smul, Real.norm_of_nonneg hε.le]
            exact mul_le_of_le_one_right hε.le hp1), smul_smul, smul_smul]
          congr 1
          field_simp
        exact ⟨1, ⟨one_pos, by rw [one_smul]; linarith, fun _ => rfl, fun h => by rwa [one_smul]⟩,
          fun _ => h2 ▸ hrQ⟩
      · exact ⟨r, ⟨hr, by linarith, fun h => absurd h hp1, fun h => hrp ▸ hR1 p h⟩, fun _ => hrQ⟩
    · have h1 : 0 < ‖p‖ := by linarith [not_le.1 hp]
      have h2 : ‖‖p‖⁻¹ • p‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h1.ne']
      exact ⟨‖p‖⁻¹, ⟨inv_pos.2 h1, by rw [h2]; norm_num, fun h => by linarith [not_le.1 hp],
        fun _ => h2.ge⟩, fun h => absurd h hp⟩
  choose r hr hrQ using hr
  refine ⟨fun x => g (Φ (τ x)), r, fun x => IsLocalDiffeomorphAt.comp _ _
    (IsLocalDiffeomorphAt.comp _ _ (hτ x) (hΦl (τ x))) (g.isLocalDiffeomorph _),
    fun x y h => hτi (hΦi (g.injective h)), fun p => ?_, hΦτ, fun x => ?_, hr, hrQ,
    fun p hp hp1 hpε hp2 => ?_⟩
  · have h1 (p : EuclideanSpace ℝ (Fin 3)) := IsLocalDiffeomorphAt.comp _ _
      (IsLocalDiffeomorphAt.comp _ _ (hj p) (hΦl _)) (g.isLocalDiffeomorph _)
    refine Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
      isPreconnected_univ (fun p _ => h1 p) (mem_univ (axis 1))
        ((hτo _).congr_of_eventuallyEq ?_) (mem_univ p)
    have h2 : tonguePoint 1 (axis 1) ∈ {x | ‖x.2‖ ≤ 1} := by
      rw [mem_ofPred_eq, norm_tonguePoint, Real.exp_le_one_iff]
      norm_num [axis]
    exact (contMDiff_tonguePoint.continuous.continuousAt.eventually
      (hΦτ.filter_mono (nhds_le_nhdsSet h2))).mono fun _ h => h.symm
  · refine ⟨fun h => ?_, fun h => show g (Φ (τ x)) ∈ C by rwa [hΦC _ h]⟩
    have h1 : g (Φ (τ x)) = τ x := hΦi (g.injective (hΦC _ h))
    exact h1 ▸ h
  have hp' := norm_sq_three p
  have habs : |p 1| = -p 1 := abs_of_nonpos hp1
  rw [habs] at hp2
  have hmp : m ^ 2 ≤ ‖p‖ ^ 2 := pow_le_pow_left₀ (by linarith) hp 2
  by_cases hpb : ‖ε • p‖ ≤ 1 / 16
  · obtain ⟨c, hc, hcp, hc2, hcQ⟩ := hball p hpb
    intro h
    have h1 : 1 ≤ ‖c • p‖ := hcp ▸ hR1 p (by linarith)
    have h2 := hQΓ _ h1 (by linarith) (hcQ ▸ h)
    have h3 : p 1 ^ 2 ≤ p 0 ^ 2 + p 2 ^ 2 := by
      have h4 : c ^ 2 * p 1 ^ 2 ≤ c ^ 2 * (p 0 ^ 2 + p 2 ^ 2) := by
        simp only [PiLp.smul_apply, smul_eq_mul] at h2
        linarith
      exact le_of_mul_le_mul_left h4 (by positivity)
    have h4 : m - 1 ≤ -p 1 := by nlinarith
    nlinarith
  · have h1 : ε ^ 2 * (p 0 ^ 2 + p 2 ^ 2) < ε := by
      have h2 : ε ^ 2 * (p 0 ^ 2 + p 2 ^ 2) ≤ ε ^ 2 * (m + -p 1) :=
        mul_le_mul_of_nonneg_left hp2 (by positivity)
      nlinarith
    have h2 : ‖ε • p‖ ^ 2 = ε ^ 2 * (p 0 ^ 2 + p 2 ^ 2) + (ε * p 1) ^ 2 := by
      rw [norm_smul, mul_pow, hp', Real.norm_of_nonneg hε.le]
      ring
    have h3 : (1 / 16) ^ 2 < ‖ε • p‖ ^ 2 :=
      pow_lt_pow_left₀ (not_le.1 hpb) (by norm_num) two_ne_zero
    have h5 : ε * p 1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε.le hp1
    have h4 : ‖ε • p‖ < 1 := by
      refine lt_of_pow_lt_pow_left₀ 2 zero_le_one ?_
      have h6 : (ε * p 1) ^ 2 ≤ (1 / 2) ^ 2 := sq_le_sq' (by linarith) (by linarith)
      linarith
    show g (Φ (τ (tonguePoint ε p))) ∉ Γ
    rw [← tonguePoint_smul, hΦ _ h4, hRb _ (not_le.1 hpb).le]
    refine hδΓ (mem_thickening_iff.2 ⟨_, ⟨-(ε * p 1), ⟨?_, ?_⟩, rfl⟩, ?_⟩)
    · refine le_of_lt (lt_of_pow_lt_pow_left₀ 2 (neg_nonneg.2 h5) ?_)
      linarith [neg_sq (ε * p 1)]
    · linarith
    · rw [dist_eq_norm]
      refine lt_of_pow_lt_pow_left₀ 2 hδ.le ?_
      rw [norm_sq_three]
      simp [axis]
      linarith

end FurtherProofs.SingularCube
