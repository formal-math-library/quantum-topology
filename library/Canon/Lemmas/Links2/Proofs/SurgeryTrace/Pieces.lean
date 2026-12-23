import Canon.Lemmas.Topology.ThreeManifold.TraceHausdorff
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The trace of surgery, made of the closed four-ball and of handles

The official trace of surgery on a framed link in `ℝ³` is made of the half-space `ℝ³ × (-∞, 0]`,
of handles and of a point at infinity. An inversion turns the half-space with the point at infinity
into the closed unit ball of `ℝ⁴`. So every compact Hausdorff space that is made of the closed ball
and of handles glued to it in the same way is homeomorphic to the trace.

## Main statements

* `Published2.Links.SurgeryTrace.exists_homeomorph_of_pieces`
-/

open Set Topology Filter unitInterval Metric

noncomputable section

namespace Published2.Links.SurgeryTrace

/-- The squared distance of a point of the half-space from the centre `(0, 1)` of the inversion. -/
def sqDist (p : (ℝ × ℝ × ℝ) × ℝ) : ℝ := p.1.1 ^ 2 + p.1.2.1 ^ 2 + p.1.2.2 ^ 2 + (1 - p.2) ^ 2

/-- The inversion that turns the half-space `ℝ³ × (-∞, 0]` into the closed unit ball less the point
`(0, 0, 0, 1)`, and that is the inverse stereographic projection on the boundary. -/
def invert (p : (ℝ × ℝ × ℝ) × ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[2 * p.1.1 / sqDist p, 2 * p.1.2.1 / sqDist p, 2 * p.1.2.2 / sqDist p,
    1 - 2 * (1 - p.2) / sqDist p]

/-- The half-space has at least the distance one from the centre. -/
theorem one_le_sqDist {p : (ℝ × ℝ × ℝ) × ℝ} (hp : p.2 ≤ 0) : 1 ≤ sqDist p := by
  unfold sqDist
  nlinarith [sq_nonneg p.1.1, sq_nonneg p.1.2.1, sq_nonneg p.1.2.2]

/-- The squared norm of the inverted point. -/
theorem sq_norm_invert {p : (ℝ × ℝ × ℝ) × ℝ} (hp : p.2 ≤ 0) :
    ‖invert p‖ ^ 2 = 1 + 4 * p.2 / sqDist p := by
  have h := (zero_lt_one.trans_le (one_le_sqDist hp)).ne'
  rw [EuclideanSpace.norm_sq_eq]
  simp only [invert, Fin.sum_univ_four, Real.norm_eq_abs, sq_abs, Matrix.cons_val]
  field_simp
  simp only [sqDist]
  ring

/-- The inversion maps the half-space into the ball. -/
theorem invert_mem {p : (ℝ × ℝ × ℝ) × ℝ} (hp : p.2 ≤ 0) :
    invert p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  have h : ‖invert p‖ ^ 2 ≤ 1 := by
    rw [sq_norm_invert hp, add_le_iff_nonpos_right]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith)
      (zero_le_one.trans (one_le_sqDist hp))
  exact mem_closedBall_zero_iff.2 (by nlinarith [norm_nonneg (invert p)])

/-- The point of the unit sphere that the inversion leaves out. -/
def north : EuclideanSpace ℝ (Fin 4) := !₂[0, 0, 0, 1]

/-- The point left out lies in the closed ball. -/
theorem north_mem : north ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
  simp [north, Fin.sum_univ_four]

/-- The distance of a point from the point left out. -/
theorem sq_norm_sub_north (q : EuclideanSpace ℝ (Fin 4)) :
    ‖q - north‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + (1 - q 3) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [north, Fin.sum_univ_four, Real.norm_eq_abs, sq_abs, PiLp.sub_apply, Matrix.cons_val]
  ring

/-- The distance of an inverted point from the point left out. -/
theorem sq_norm_invert_sub_north {p : (ℝ × ℝ × ℝ) × ℝ} (hp : p.2 ≤ 0) :
    ‖invert p - north‖ ^ 2 = 4 / sqDist p := by
  have h := (zero_lt_one.trans_le (one_le_sqDist hp)).ne'
  rw [sq_norm_sub_north]
  simp only [invert, Matrix.cons_val]
  field_simp
  simp only [sqDist]
  ring

/-- No point goes to the point left out. -/
theorem invert_ne_north {p : (ℝ × ℝ × ℝ) × ℝ} (hp : p.2 ≤ 0) : invert p ≠ north := fun h => by
  have h1 := sq_norm_invert_sub_north hp
  rw [h, sub_self, norm_zero, zero_pow two_ne_zero] at h1
  exact (div_pos four_pos (zero_lt_one.trans_le (one_le_sqDist hp))).ne h1

/-- The inversion is injective on the half-space. -/
theorem invert_inj {p q : (ℝ × ℝ × ℝ) × ℝ} (hp : p.2 ≤ 0) (hq : q.2 ≤ 0)
    (h : invert p = invert q) : p = q := by
  have hr := (zero_lt_one.trans_le (one_le_sqDist hp)).ne'
  have h1 : sqDist p = sqDist q := by
    have h2 := (sq_norm_invert_sub_north hp).symm.trans (h ▸ sq_norm_invert_sub_north hq)
    have hr' := (zero_lt_one.trans_le (one_le_sqDist hq)).ne'
    field_simp at h2
    exact h2.symm
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 0) h
  have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 1) h
  have h3 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 2) h
  have h4 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 3) h
  simp only [invert, Matrix.cons_val, ← h1] at h0 h2 h3 h4
  field_simp at h0 h2 h3 h4
  exact Prod.ext (Prod.ext (by linarith) (Prod.ext (by linarith) (by linarith))) (by linarith)

/-- Every other point of the ball is an inverted point of the half-space. -/
theorem exists_invert_eq {q : EuclideanSpace ℝ (Fin 4)} (hq : q ∈ closedBall 0 1)
    (hn : q ≠ north) : ∃ p : (ℝ × ℝ × ℝ) × ℝ, p.2 ≤ 0 ∧ invert p = q := by
  have hd : 0 < q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + (1 - q 3) ^ 2 := by
    rw [← sq_norm_sub_north]
    exact pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hn)) 2
  have h1 : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 ≤ 1 := by
    have h := pow_le_one₀ (n := 2) (norm_nonneg q) (mem_closedBall_zero_iff.1 hq)
    rw [EuclideanSpace.norm_sq_eq] at h
    simpa only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs] using h
  set d := q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + (1 - q 3) ^ 2 with hd'
  let p : (ℝ × ℝ × ℝ) × ℝ := ((2 * q 0 / d, 2 * q 1 / d, 2 * q 2 / d), 1 - 2 * (1 - q 3) / d)
  have hp : sqDist p = 4 / d := by
    simp only [sqDist, p]
    field_simp
    rw [hd']
    ring
  refine ⟨p, ?_, ?_⟩
  · have : 1 ≤ 2 * (1 - q 3) / d := (one_le_div hd).2 (by nlinarith)
    exact sub_nonpos.2 this
  · ext i
    fin_cases i <;> simp only [invert, hp, p] <;> simp <;> field_simp <;> ring

/-- Points far out have a large distance from the centre. -/
theorem norm_le_sqDist {p : (ℝ × ℝ × ℝ) × ℝ} (hp : p.2 ≤ 0) : ‖p‖ ≤ 1 + sqDist p := by
  have h := one_le_sqDist hp
  have key : ∀ x : ℝ, x ^ 2 ≤ sqDist p → |x| ≤ sqDist p := fun x hx => by
    rw [← sq_abs] at hx
    nlinarith [abs_nonneg x]
  have h0 := key p.1.1 (by unfold sqDist; nlinarith [sq_nonneg p.1.2.1, sq_nonneg p.1.2.2])
  have h1 := key p.1.2.1 (by unfold sqDist; nlinarith [sq_nonneg p.1.1, sq_nonneg p.1.2.2])
  have h2 := key p.1.2.2 (by unfold sqDist; nlinarith [sq_nonneg p.1.1, sq_nonneg p.1.2.1])
  have h3 := key (1 - p.2) (by
    unfold sqDist; nlinarith [sq_nonneg p.1.1, sq_nonneg p.1.2.1, sq_nonneg p.1.2.2])
  have h4 : |p.2| ≤ 1 + sqDist p := by
    rw [abs_of_nonpos hp]
    linarith [le_abs_self (1 - p.2)]
  simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff]
  exact ⟨⟨by linarith, by linarith, by linarith⟩, h4⟩

/-- The half-space inside the closed unit ball. -/
def halfSpaceMap (p : (ℝ × ℝ × ℝ) × Iic (0 : ℝ)) : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨invert (p.1, p.2), invert_mem p.2.2⟩

/-- The half-space is embedded in the ball. -/
theorem halfSpaceMap_injective : Function.Injective halfSpaceMap := fun p q h => by
  obtain ⟨h1, h2⟩ := Prod.mk.inj
    (invert_inj (p := (p.1, p.2)) (q := (q.1, q.2)) p.2.2 q.2.2 (congrArg Subtype.val h))
  exact Prod.ext h1 (Subtype.ext h2)

/-- Every point of the ball but one comes from the half-space. -/
theorem eq_north_or_exists (b : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    b = ⟨north, north_mem⟩ ∨ ∃ p, halfSpaceMap p = b := by
  by_cases hb : (b : EuclideanSpace ℝ (Fin 4)) = north
  · exact .inl (Subtype.ext hb)
  · obtain ⟨p, hp, he⟩ := exists_invert_eq b.2 hb
    exact .inr ⟨(p.1, ⟨p.2, hp⟩), Subtype.ext he⟩

/-- The map of the half-space is continuous. -/
theorem continuous_halfSpaceMap : Continuous halfSpaceMap := by
  have h : Continuous fun p : (ℝ × ℝ × ℝ) × Iic (0 : ℝ) => sqDist (p.1, p.2) := by
    unfold sqDist
    fun_prop
  have h0 (p : (ℝ × ℝ × ℝ) × Iic (0 : ℝ)) : sqDist (p.1, p.2) ≠ 0 :=
    (zero_lt_one.trans_le (one_le_sqDist (p := (p.1, p.2)) p.2.2)).ne'
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  fin_cases i <;> simp <;> fun_prop (disch := exact h0 _)

/-- Points of the half-space that go to infinity go to the point left out. -/
theorem tendsto_halfSpaceMap :
    Tendsto halfSpaceMap (cocompact _) (𝓝 ⟨north, north_mem⟩) := by
  have hc : Tendsto (fun p : (ℝ × ℝ × ℝ) × Iic (0 : ℝ) => sqDist (p.1, p.2)) (cocompact _)
      atTop := by
    have he : IsClosedEmbedding fun p : (ℝ × ℝ × ℝ) × Iic (0 : ℝ) => (p.1, (p.2 : ℝ)) :=
      IsClosedEmbedding.id.prodMap isClosed_Iic.isClosedEmbedding_subtypeVal
    refine tendsto_atTop_mono (fun p => ?_) (tendsto_atTop_add_const_left _ (-1)
      ((tendsto_norm_cocompact_atTop).comp he.tendsto_cocompact))
    have := norm_le_sqDist (p := (p.1, p.2)) p.2.2
    simp only [Function.comp_apply]
    linarith
  refine tendsto_subtype_rng.2 (tendsto_iff_norm_sub_tendsto_zero.2 ?_)
  have h := (hc.const_div_atTop 4).sqrt
  rw [Real.sqrt_zero] at h
  refine h.congr fun p => ?_
  rw [← sq_norm_invert_sub_north (p := (p.1, p.2)) p.2.2, Real.sqrt_sq (norm_nonneg _)]
  rfl

/-- **A space made of a closed ball and handles is the trace.** Let `β` embed the closed unit ball
in a Hausdorff space, and let handles `η k` be attached to it along the tubes of a framed link `F`
in `ℝ³`, seen in the unit sphere by stereographic projection. If this is the whole space, then the
official trace of `F` is homeomorphic to it, piece by piece. -/
theorem exists_homeomorph_of_pieces (F : FramedLink (ℝ × ℝ × ℝ)) {K : Type*} [TopologicalSpace K]
    [T2Space K] {β : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 → K}
    {η : F.ι → closedBall (0 : ℂ) 1 × I × I → K} (hβ : Continuous β) (hη : ∀ k, Continuous (η k))
    (hβi : Function.Injective β) (hηi : ∀ k l p q, η k p = η l q → k = l ∧ p = q)
    (hglue : ∀ k (ζ : Circle) q, η k (⟨ζ, mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le⟩, q) =
      β (halfSpaceMap (F.tubularNbhd.toFun k (ζ, q), ⟨0, self_mem_Iic⟩)))
    (hdisj : ∀ k (w : closedBall (0 : ℂ) 1) q, ‖(w : ℂ)‖ < 1 → η k (w, q) ∉ range β)
    (hcover : ∀ y, y ∈ range β ∨ ∃ k, y ∈ range (η k)) :
    ∃ Φ : F.Trace ≃ₜ K, (∀ p, Φ (OnePoint.some (Quot.mk _ (.inl p))) = β (halfSpaceMap p)) ∧
      Φ OnePoint.infty = β ⟨north, north_mem⟩ ∧
      ∀ k p, Φ (OnePoint.some (Quot.mk _ (.inr ⟨k, p⟩))) = η k p := by
  let f : F.TracePieces → K := Sum.elim (fun p => β (halfSpaceMap p)) fun p => η p.1 p.2
  have hf : Continuous f := (hβ.comp continuous_halfSpaceMap).sumElim (continuous_sigma hη)
  have hrel : ∀ a b, F.TraceGlue a b → f a = f b := by
    rintro _ _ ⟨k, ζ, q, rfl, rfl⟩
    exact hglue k ζ q
  let g : Quot F.TraceGlue → K := Quot.lift f hrel
  have hg : Continuous g := continuous_quot_lift hrel hf
  have := F.t2Space_trace
  have : T2Space (Quot F.TraceGlue) :=
    (OnePoint.isOpenEmbedding_coe (X := Quot F.TraceGlue)).isEmbedding.t2Space
  have hlim : Tendsto g (coclosedCompact _) (𝓝 (β ⟨north, north_mem⟩)) := by
    rw [coclosedCompact_eq_cocompact]
    intro U hU
    obtain ⟨C, hC, hCU⟩ := mem_cocompact.1 ((hβ.continuousAt.tendsto.comp tendsto_halfSpaceMap) hU)
    have : CompactSpace (closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    refine mem_cocompact.2 ⟨Quot.mk _ '' (Sum.inl '' C ∪ range Sum.inr),
      ((hC.image continuous_inl).union (isCompact_range continuous_inr)).image continuous_quot_mk,
      ?_⟩
    rintro ⟨p | p⟩ hp
    · exact hCU fun h => hp ⟨_, .inl ⟨p, h, rfl⟩, rfl⟩
    · exact absurd ⟨_, .inr ⟨p, rfl⟩, rfl⟩ hp
  let Ψ : C(F.Trace, K) := OnePoint.continuousMapMk ⟨g, hg⟩ _ hlim
  -- the points of the ball, as points of the trace
  let J : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 → F.Trace := Function.extend halfSpaceMap
    (fun p => OnePoint.some (Quot.mk _ (.inl p))) fun _ => OnePoint.infty
  have hJ (p) : J (halfSpaceMap p) = OnePoint.some (Quot.mk _ (.inl p)) :=
    halfSpaceMap_injective.extend_apply _ _ p
  have hJn : J ⟨north, north_mem⟩ = OnePoint.infty := Function.extend_apply' _ _ _ fun ⟨p, hp⟩ =>
    invert_ne_north (p := (p.1, p.2)) p.2.2 (congrArg Subtype.val hp)
  have hΨ (b) : Ψ (J b) = β b := by
    obtain rfl | ⟨p, rfl⟩ := eq_north_or_exists b
    · rw [hJn]
      rfl
    · rw [hJ]
      rfl
  have hcases (x : F.Trace) : (∃ b, J b = x) ∨ ∃ (k : F.ι) (w : closedBall (0 : ℂ) 1) (q : I × I),
      ‖(w : ℂ)‖ < 1 ∧ OnePoint.some (Quot.mk _ (.inr ⟨k, w, q⟩)) = x := by
    induction x using OnePoint.rec with
    | infty => exact .inl ⟨_, hJn⟩
    | coe x =>
      obtain ⟨p | ⟨k, w, q⟩, rfl⟩ := Quot.exists_rep x
      · exact .inl ⟨_, hJ p⟩
      · rcases (mem_closedBall_zero_iff.1 w.2).lt_or_eq with hw | hw
        · exact .inr ⟨k, w, q, hw, rfl⟩
        · exact .inl ⟨_, (hJ _).trans (congrArg OnePoint.some
            (Quot.sound ⟨k, ⟨w, mem_sphere_zero_iff_norm.2 hw⟩, q, rfl, rfl⟩).symm)⟩
  have hbij : Function.Bijective Ψ := by
    refine ⟨fun x y hxy => ?_, fun y => ?_⟩
    · obtain ⟨b, rfl⟩ | ⟨k, w, q, hw, rfl⟩ := hcases x <;>
        obtain ⟨c, rfl⟩ | ⟨l, v, r, hv, rfl⟩ := hcases y
      · rw [hΨ, hΨ] at hxy
        rw [hβi hxy]
      · exact absurd ⟨b, (hΨ b).symm.trans hxy⟩ (hdisj l v r hv)
      · exact absurd ⟨c, (hΨ c).symm.trans hxy.symm⟩ (hdisj k w q hw)
      · obtain ⟨rfl, h⟩ := hηi k l (w, q) (v, r) hxy
        rw [h]
    · obtain ⟨b, rfl⟩ | ⟨k, p, rfl⟩ := hcover y
      · exact ⟨J b, hΨ b⟩
      · exact ⟨OnePoint.some (Quot.mk _ (.inr ⟨k, p⟩)), rfl⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Ψ hbij) Ψ.continuous,
    fun _ => rfl, rfl, fun _ _ => rfl⟩

end Published2.Links.SurgeryTrace
