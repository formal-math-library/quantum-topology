/-
The flat cone at a tetrahedral point is a cone over the link.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.IsometryMatrix
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.RotatedFrames
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Cone
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.FlatFrame
import Canon.Lemmas.FurtherProofs.Orbifold.TetrahedralEnd.FlatQuotient
import Canon.Lemmas.FurtherProofs.Orbifold.TetrahedralEnd.Slice

/-!
# The cone over the link of a tetrahedral point

The quotient of the quaternions by the even sign changes is a cone over the quotient of the unit
quaternions, and the flat bundles correspond.

## Main result

* `FurtherProofs.Orbifold.TetrahedralEnd.exists_isConeAt`
-/

open scoped Manifold ContDiff Quaternion Matrix Topology
open Set Filter Manifold
open StatementNotions.Berger (S3)
open FurtherProofs.InstantonKnot (sum_mul_smul transpose_mul_of_mem transpose_mem cylinderTurn)

noncomputable section

namespace FurtherProofs.Orbifold.TetrahedralEnd

open IsFiniteQuotient

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one action linearAction

variable {Y : Type*} [TopologicalSpace Y] {π : ℍ[ℝ] → Y}
  (h₀ : IsFiniteQuotient 𝓘(ℝ, ℍ[ℝ]) (ℤˣ × ℤˣ × ℤˣ) π) [MeasurableSpace ℍ[ℝ]] [BorelSpace ℍ[ℝ]]
  {X : Type} [TopologicalSpace X] {p : S3 → X} (h : IsFiniteQuotient (𝓡 3) (ℤˣ × ℤˣ × ℤˣ) p)
  [MeasurableSpace S3] [BorelSpace S3]

/-- The derivatives of the polar coordinates between the frames of the orbifolds. -/
private theorem exists_derivMatrix_eq {r : ℝ} (hr : 0 < r) (g : ℤˣ × ℤˣ × ℤˣ) (u : ℝ × S3) :
    ∃ R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ,
      (coverFrame (isIsometry_move h)).cylinder.derivMatrix (coverFrame (isIsometry_signs h₀))
        (polar hr ≫ₕ h₀.move g) u = (r * Real.exp (-u.1)) • R := by
  obtain ⟨R, hR, h1⟩ := exists_derivMatrix_polar hr u
  obtain ⟨Q, hQ, h2⟩ := (isIsometry_signs h₀ g).exists_turn (polar hr u) (mem_univ _)
  have h3 : roundFrame.cylinder.derivMatrix flatFrame (polar hr ≫ₕ h₀.move g) u =
      (r * Real.exp (-u.1)) • (R * Q) := by
    refine (InstantonKnot.MetricFrame.derivMatrix_comp (T' := flatFrame)
      ((h₀.contMDiff_smul g).mdifferentiableAt (by simp))
      ((contMDiff_polar hr).mdifferentiableAt (by simp))).trans ?_
    rw [h1, Matrix.smul_mul]
    congr 2
    exact flatFrame.eq_of_sum_smul_frame_eq (x := g • polar hr u) fun i =>
      (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum flatFrame flatFrame (g • ·) _ i).symm.trans
        (h2 i)
  have hS := spin_mem (isIsometry_signs h₀) (h₀.base (g • polar hr u)) (g • polar hr u)
  refine ⟨cylinderTurn (spin (isIsometry_move h) (h.base u.2) u.2) * (R * Q) *
    (spin (isIsometry_signs h₀) (h₀.base (g • polar hr u)) (g • polar hr u))ᵀ,
      mul_mem (mul_mem (InstantonKnot.cylinderTurn_mem (spin_mem _ _ _)) (mul_mem hR hQ))
        (transpose_mem hS), ?_⟩
  have h4 := InstantonKnot.MetricFrame.derivMatrix_mul_of_frame_eq
    (T := roundFrame.cylinder) (T₁ := (coverFrame (isIsometry_move h)).cylinder) (T' := flatFrame)
    (T₁' := coverFrame (isIsometry_signs h₀)) (f := polar hr ≫ₕ h₀.move g) (x := u)
    (R := cylinderTurn (spin (isIsometry_move h) (h.base u.2) u.2))
    (R' := spin (isIsometry_signs h₀) (h₀.base (g • polar hr u)) (g • polar hr u)) (fun i => by
      refine Eq.trans ?_ (InstantonKnot.sum_smul_cylinderFrame _ u).symm
      refine Fin.cases (Prod.ext rfl ?_) (fun i => rfl) i
      show (0 : EuclideanSpace ℝ (Fin 3)) =
        ∑ l, (0 : ℝ) • (roundFrame.frame l u.2 : EuclideanSpace ℝ (Fin 3))
      exact (Finset.sum_eq_zero fun l _ => zero_smul ℝ _).symm) fun i => rfl
  rw [h3] at h4
  have h5 := congrArg (· * (spin (isIsometry_signs h₀) (h₀.base (g • polar hr u))
    (g • polar hr u))ᵀ) h4
  beta_reduce at h5
  rw [Matrix.mul_assoc, mul_eq_one_comm.1 (transpose_mul_of_mem hS), mul_one] at h5
  rw [h5, Matrix.mul_smul, Matrix.smul_mul]

omit [MeasurableSpace ℍ[ℝ]] [BorelSpace ℍ[ℝ]] [MeasurableSpace S3] [BorelSpace S3] in
private theorem smul_polar {r : ℝ} (hr : 0 < r) (g : ℤˣ × ℤˣ × ℤˣ) (u : ℝ × S3) :
    g • polar hr u = polar hr (u.1, g • u.2) :=
  map_smul (signs g) (r * Real.exp (-u.1)) (u.2 : ℍ[ℝ])

variable [CompactSpace X] [T2Space X]

/-- **The flat cone is a cone over the link** of a tetrahedral point. -/
theorem exists_isConeAt [T2Space Y] {r : ℝ} (hr : 0 < r) : letI := h₀.orbifoldSpace
    ∃ c : OpenPartialHomeomorph (ℝ × (slice h).Slice) Y, c.target ⊆ π '' Metric.ball 0 r ∧
      (flatBundle h₀).IsConeAt (slice h) (π 0) c r := by
  let _ := h₀.orbifoldSpace
  -- the polar coordinates, moved such that they keep a chosen point
  let g := (h₀.base (polar hr (1, h.lift (p 1))))⁻¹
  let φ := polar hr ≫ₕ h₀.move g
  have hφ (u : ℝ × S3) : φ u = g • polar hr u := rfl
  have hφs (u : ℝ × S3) : u ∈ φ.source ↔ 0 < u.1 := by
    simp [φ, polar, IsFiniteQuotient.move]
  have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ φ φ.source :=
    ((h₀.contMDiff_smul g).comp (contMDiff_polar hr)).contMDiffOn
  have h2 : ContMDiffOn 𝓘(ℝ, ℍ[ℝ]) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ φ.symm φ.target :=
    (contMDiffOn_polar_symm hr).comp (h₀.contMDiff_smul g⁻¹).contMDiffOn fun q hq => hq.2
  have hπ (k : ℤˣ × ℤˣ × ℤˣ) (q : ℍ[ℝ]) : π (k • q) = π q := (h₀.eq_iff.2 ⟨k, rfl⟩).symm
  have h3 (u : ℝ × S3) (hu : u ∈ φ.source) (v : ℝ × S3) (hv : v ∈ φ.source) :
      π (φ u) = π (φ v) ↔ (u.1, p u.2) = (v.1, p v.2) := by
    rw [hφ, hφ, hπ, hπ, h₀.eq_iff, Prod.mk.injEq, h.eq_iff]
    simp only [smul_polar]
    constructor
    · rintro ⟨k, hk⟩
      have h4 := (polar hr).injOn (x₁ := (u.1, k • u.2)) (x₂ := v) ((hφs u).1 hu) ((hφs v).1 hv) hk
      exact h4 ▸ ⟨rfl, k, rfl⟩
    · rintro ⟨h4, k, h5⟩
      exact ⟨k, by rw [h4, h5]⟩
  have h4 (u : ℝ × S3) (hu : u ∈ φ.source) (v : ℝ × S3)
      (hur : ∀ l : ℤˣ × ℤˣ × ℤˣ, l • u.2 = u.2 → l = 1) (huv : (u.1, p u.2) = (v.1, p v.2))
      (q : ℍ[ℝ]) : (signTurn (h₀.base (φ u)).2.1 (h₀.base (φ u)).2.2).symm
        (signTurn (h.base u.2).2.1 (h.base u.2).2.2 q) =
          (signTurn (h₀.base (φ v)).2.1 (h₀.base (φ v)).2.2).symm
            (signTurn (h.base v.2).2.1 (h.base v.2).2.2 q) := by
    obtain ⟨k, hk⟩ := h.eq_iff.1 (congrArg Prod.snd huv)
    have h5 : φ v = k • φ u := by
      rw [hφ, hφ, ← mul_smul, mul_comm, mul_smul, smul_polar hr k, hk, congrArg Prod.fst huv]
    have h6 : h.base v.2 = k * h.base u.2 := hk ▸ base_smul (.inl hur)
    have h7 : h₀.base (φ v) = k * h₀.base (φ u) := h5 ▸ base_smul (.inl fun l hl => hur l (by
      rw [hφ, ← mul_smul, mul_comm, mul_smul] at hl
      have h8 := smul_left_cancel g hl
      rw [smul_polar] at h8
      exact congrArg Prod.snd ((polar hr).injOn (x₁ := (u.1, l • u.2))
        ((hφs u).1 hu) ((hφs u).1 hu) h8)))
    rw [LinearIsometryEquiv.eq_symm_apply, h6, h7]
    simp only [Prod.snd_mul, Prod.fst_mul, ← signTurn_signTurn,
      LinearIsometryEquiv.apply_symm_apply]
  have hF : (slice h).bundle.IsFlatFrame fun y : S3 => signTurn (h.base y).2.1 (h.base y).2.2 :=
    isFlatFrame (isAction_signTurn h) fun g => signTurn_map_mul g.2.1 g.2.2
  have hF' : (flatBundle h₀).IsFlatFrame fun q => signTurn (h₀.base q).2.1 (h₀.base q).2.2 :=
    isFlatFrame (isAction_flat h₀) fun g => signTurn_map_mul g.2.1 g.2.2
  have hX : OrbifoldSpace.IsSharp (𝓡 3) (slice h).Slice := h.isSharp
  have hg : φ (1, h.lift (p 1)) = h₀.lift (π (polar hr (1, h.lift (p 1)))) :=
    inv_base_smul (h := h₀) (polar hr (1, h.lift (p 1)))
  let φ' : OpenPartialHomeomorph (OrbifoldSpace.Cover (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × (slice h).Slice))
    (OrbifoldSpace.Cover 𝓘(ℝ, ℍ[ℝ]) Y) := φ
  obtain ⟨c, U, B, b, hc, hcp, hpos, hb, hB⟩ := hF.cylinder.exists_isBundleMap hF' (φ := φ')
    hX.prod h₀.isSharp h1 h2 h3 (x₀ := (1, p 1)) ((hφs _).2 one_pos)
    (hg.trans (congrArg h₀.lift (hπ g _).symm)) (fun u _ => by
      obtain ⟨R, hR, h5⟩ := exists_derivMatrix_eq h₀ h hr g u
      refine (congrArg (fun A => 0 < Matrix.det A) h5).mpr ?_
      rw [Matrix.det_smul, (Matrix.mem_specialOrthogonalGroup_iff.1 hR).2]
      positivity) fun u hu v hv hur huv q => h4 u hu v hur.2 huv q
  have hcs (q : ℝ × X) : q ∈ c.source ↔ 0 < q.1 := by
    rw [hc]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact (hφs u).1 hu
    · intro hq
      obtain ⟨x, hx⟩ := h.surjective q.2
      exact ⟨(q.1, x), (hφs _).2 hq, Prod.ext rfl hx⟩
  have hcq (q : ℝ × X) (hq : 0 < q.1) : c q = π (polar hr (q.1, h.lift q.2)) := by
    refine Eq.trans ?_ ((hcp (q.1, h.lift q.2) ((hφs _).2 hq)).trans (hπ g _))
    exact congrArg c (Prod.ext rfl (h.proj_lift q.2).symm)
  have hct {y : Y} (hy : y ∈ c.target) : ∃ q : ℝ × X, 0 < q.1 ∧ c q = y :=
    ⟨c.symm y, (hcs _).1 (c.map_target hy), c.right_inv hy⟩
  have hn (q : ℝ × X) := norm_smul_coe hr q.1 (h.lift q.2)
  refine ⟨c, fun y hy => ?_, ?_⟩
  · obtain ⟨q, hq, rfl⟩ := hct hy
    refine ⟨_, mem_ball_zero_iff.2 ?_, (hcq q hq).symm⟩
    exact (hn q).trans_lt (mul_lt_of_lt_one_right hr (Real.exp_lt_one_iff.2 (neg_neg_of_pos hq)))
  · refine ⟨Set.ext hcs, fun h0 => ?_, fun R => ?_, ?_, hpos, hr, ?_, U, B, b, hb, fun q hq => ?_,
      0, 0, ?_, fun q hq => ?_⟩
    · obtain ⟨q, hq, h5⟩ := hct h0
      rw [hcq q hq, h₀.eq_iff] at h5
      obtain ⟨k, hk⟩ := h5
      rw [smul_polar] at hk
      have h6 := (norm_smul_coe hr q.1 (k • h.lift q.2)).symm.trans (norm_eq_zero.2 hk)
      exact (mul_pos hr (Real.exp_pos _)).ne' h6
    · refine Filter.mem_of_superset ((h₀.isOpenMap _ (Metric.isOpen_ball (x := 0)
        (ε := r * Real.exp (-max R 0)))).mem_nhds (mem_image_of_mem π
          (Metric.mem_ball_self (mul_pos hr (Real.exp_pos _))))) ?_
      rintro _ ⟨q, hq, rfl⟩
      rw [mem_ball_zero_iff] at hq
      by_cases h0 : q = 0
      · exact .inl (congrArg π h0)
      have hqr : q ∈ (polar hr).target := ⟨h0, hq.trans_le (mul_le_of_le_one_right hr.le
        (Real.exp_le_one_iff.2 (neg_nonpos.2 (le_max_right R 0))))⟩
      obtain ⟨u, hu, rfl⟩ : ∃ u ∈ (polar hr).source, polar hr u = q :=
        ⟨_, (polar hr).map_target hqr, (polar hr).right_inv hqr⟩
      have h5 : max R 0 < u.1 := by
        have h6 := (norm_smul_coe hr u.1 u.2).symm.trans_lt hq
        simpa using lt_of_mul_lt_mul_left h6 hr.le
      exact .inr ⟨(u.1, p u.2), (le_max_left R 0).trans_lt h5,
        (hcp u ((hφs u).2 hu)).trans (hπ g _)⟩
    · have h5 : Tendsto (fun q : ℝ × X => polar hr (q.1, h.lift q.2)) (comap Prod.fst atTop)
          (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
        have h6 := (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul r).comp
          (tendsto_comap (f := (Prod.fst : ℝ × X → ℝ)))
        rw [mul_zero] at h6
        exact h6.congr fun q => (hn q).symm
      refine ((h₀.continuous.tendsto 0).comp h5).congr' ?_
      filter_upwards [preimage_mem_comap (Ioi_mem_atTop 0)] with q hq using (hcq q hq).symm
    · let P := Quaternion.linearIsometryEquivTuple.symm
      refine ⟨P, P.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph 0, fun θ hθ => ?_⟩
      have h5 : ‖P θ‖ = 1 := (P.norm_map θ).trans hθ
      refine ⟨p ⟨P θ, mem_sphere_zero_iff_norm.2 h5⟩, fun t ht => ?_⟩
      rw [map_smul]
      exact (hπ g _).symm.trans (hcp (t, ⟨P θ, mem_sphere_zero_iff_norm.2 h5⟩) ((hφs _).2 ht)).symm
    · obtain ⟨u, hu, rfl, hBu⟩ := (hB q ((hcs q).2 hq)).2
      obtain ⟨R, hR, h5⟩ := exists_derivMatrix_eq h₀ h hr g u
      rw [hBu]
      refine (congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A * Aᵀ) h5).trans ?_
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
        mul_eq_one_comm.1 (transpose_mul_of_mem hR), smul_smul, ← sq]
      rfl
    · exact QuaternionBundle.isConnection_zero
    · rw [(hB q ((hcs q).2 hq)).1, add_zero]
      refine (map_zero _).trans ?_
      exact PiLp.ext fun i => Fin.cases rfl (fun _ => rfl) i

end FurtherProofs.Orbifold.TetrahedralEnd
