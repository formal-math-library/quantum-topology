/-
The Dehn twist along the boundary of the holed torus.
-/
import Canon.Lemmas.HomologyCylinder.DiscModel
import Canon.Lemmas.HomologyCylinder.HoledTorusTwist
import Canon.Lemmas.HomologyCylinder.JohnsonHom
import Canon.Lemmas.Surface.OneBoundaryType
import Canon.Lemmas.Surface.PointPush.Centre
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# The twist along the boundary

Turning the collar `1 ≤ ‖v‖ ≤ 2` of the holed torus by the angle `2 π (2 - ‖v‖)` gives a
homeomorphism fixing the circle, the end of an isotopy which carries a point of the circle once
round it.  So it acts on the fundamental group by conjugation with the class `[a, b]` of the
circle.  It is the identity modulo the third term of the lower central series and is not modulo
the fourth, as one sees in the dihedral group with sixteen elements.

## Main results

* `HomologyCylinder.HoledTorus.boundaryTwist`: the twist.
* `Surface.OneBoundary.exists_piMap_eq_conj_surfaceRelator`: it acts by conjugation.
* `Surface.OneBoundary.exists_inJohnsonTerm_two`: it lies in the term with `k = 2` and not in the
  next, and its Johnson homomorphism is not zero.
-/

open CategoryTheory Set Metric Topology AlgebraicTopology TopManifold
open scoped unitInterval commutatorElement

noncomputable section

namespace HomologyCylinder.HoledTorus

open HomologyCylinder.Disc (rotVec rotVec_zero rotVec_rotVec norm_rotVec continuous_rotVec)

/-- The turning of the torus by the angle `a (2 - ‖v‖)` at the point `v` of the chart, for
`‖v‖ ≤ 2`, and by nothing elsewhere. -/
def turnTorus (a : ℝ) : Circle × Circle → Circle × Circle :=
  Function.extend chart (fun v => chart (rotVec (a * max 0 (2 - ‖v‖)) v)) id

/-- The turning at a point of the chart. -/
theorem turnTorus_chart (a : ℝ) (v : Plane) :
    turnTorus a (chart v) = chart (rotVec (a * max 0 (2 - ‖v‖)) v) :=
  isOpenEmbedding_chart.injective.extend_apply _ _ _

/-- Outside the chart nothing moves. -/
theorem turnTorus_of_notMem (a : ℝ) {p : Circle × Circle} (hp : p ∉ range chart) :
    turnTorus a p = p :=
  Function.extend_apply' _ _ _ hp

/-- Turnings add their parameters. -/
theorem turnTorus_turnTorus (a b : ℝ) (p : Circle × Circle) :
    turnTorus a (turnTorus b p) = turnTorus (a + b) p := by
  by_cases hp : p ∈ range chart
  · obtain ⟨v, rfl⟩ := hp
    rw [turnTorus_chart, turnTorus_chart, turnTorus_chart, norm_rotVec, rotVec_rotVec, add_mul]
  · rw [turnTorus_of_notMem b hp, turnTorus_of_notMem a hp, turnTorus_of_notMem (a + b) hp]

/-- The turning by zero is the identity. -/
theorem turnTorus_zero (p : Circle × Circle) : turnTorus 0 p = p := by
  by_cases hp : p ∈ range chart
  · obtain ⟨v, rfl⟩ := hp
    rw [turnTorus_chart, zero_mul, rotVec_zero]
  · exact turnTorus_of_notMem 0 hp

/-- Outside the closed disc of radius two nothing moves. -/
theorem turnTorus_eq_self (a : ℝ) {p : Circle × Circle} (hp : p ∉ chart '' closedBall 0 2) :
    turnTorus a p = p := by
  by_cases hr : p ∈ range chart
  · obtain ⟨v, rfl⟩ := hr
    have hv : 2 ≤ ‖v‖ := (not_le.1 fun h => hp ⟨v, mem_closedBall_zero_iff.2 h, rfl⟩).le
    rw [turnTorus_chart, max_eq_left (by linarith), mul_zero, rotVec_zero]
  · exact turnTorus_of_notMem a hr

/-- The turnings are continuous in the parameter and the point together. -/
theorem continuous_turnTorus : Continuous fun q : ℝ × (Circle × Circle) => turnTorus q.1 q.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨a, p⟩
  by_cases hp : p ∈ range chart
  · obtain ⟨v, rfl⟩ := hp
    have ho : IsOpenEmbedding (Prod.map (id : ℝ → ℝ) chart) :=
      IsOpenEmbedding.id.prodMap isOpenEmbedding_chart
    refine (ho.continuousAt_iff (x := (a, v))).1 ?_
    have e : (fun q : ℝ × (Circle × Circle) => turnTorus q.1 q.2) ∘ Prod.map id chart =
        fun q : ℝ × Plane => chart (rotVec (q.1 * max 0 (2 - ‖q.2‖)) q.2) :=
      funext fun q => turnTorus_chart q.1 q.2
    rw [e]
    exact (isOpenEmbedding_chart.continuous.comp (continuous_rotVec.comp
      ((continuous_fst.mul (continuous_const.max (continuous_const.sub
        (continuous_norm.comp continuous_snd)))).prodMk continuous_snd))).continuousAt
  · have ho : IsOpen (chart '' closedBall 0 2)ᶜ :=
      ((isCompact_closedBall (0 : Plane) 2).image
        isOpenEmbedding_chart.continuous).isClosed.isOpen_compl
    refine continuousAt_snd.congr (Filter.eventually_of_mem
      ((ho.preimage continuous_snd).mem_nhds
        (show p ∈ (chart '' closedBall 0 2)ᶜ from fun h => hp (image_subset_range _ _ h)))
      fun q hq => (turnTorus_eq_self q.1 hq).symm)

/-- The turnings preserve the holed torus. -/
theorem turnTorus_mem (a : ℝ) {p : Circle × Circle} (hp : p ∈ holed) : turnTorus a p ∈ holed := by
  rw [mem_holed_iff] at hp ⊢
  rintro ⟨w, hw, e⟩
  by_cases hr : p ∈ range chart
  · obtain ⟨v, rfl⟩ := hr
    rw [turnTorus_chart] at e
    rw [isOpenEmbedding_chart.injective e, mem_ball_zero_iff, norm_rotVec] at hw
    exact hp ⟨v, mem_ball_zero_iff.2 hw, rfl⟩
  · exact hr ⟨w, e.trans (turnTorus_of_notMem a hr)⟩

/-- The turning of the collar of the holed torus, by the angle `a` on the circle. -/
def collarTurn (a : ℝ) : ↥holed ≃ₜ ↥holed where
  toFun p := ⟨turnTorus a p, turnTorus_mem a p.2⟩
  invFun p := ⟨turnTorus (-a) p, turnTorus_mem (-a) p.2⟩
  left_inv p := Subtype.ext (by simp [turnTorus_turnTorus, turnTorus_zero])
  right_inv p := Subtype.ext (by simp [turnTorus_turnTorus, turnTorus_zero])
  continuous_toFun :=
    (continuous_turnTorus.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _
  continuous_invFun :=
    (continuous_turnTorus.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _

/-- The turnings form a continuous family. -/
theorem continuous_collarTurn :
    Continuous fun q : ℝ × ↥holed => collarTurn (2 * Real.pi * q.1) q.2 :=
  (continuous_turnTorus.comp ((continuous_const.mul continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd))).subtype_mk _

/-- The twist along the boundary. -/
def boundaryTwist : ↥holed ≃ₜ ↥holed := collarTurn (2 * Real.pi)

/-- The twist along the boundary fixes the circle pointwise. -/
theorem boundaryTwist_mem_fixing :
    boundaryTwist ∈ Homeomorph.fixing (manifoldBoundary 2 ↥holed) := by
  rw [manifoldBoundary_holed]
  rintro p ⟨v, hv, hvp⟩
  refine Subtype.ext ?_
  change turnTorus (2 * Real.pi) p.1 = p.1
  rw [← hvp, turnTorus_chart, mem_sphere_zero_iff_norm.1 hv, max_eq_right (by norm_num)]
  congr 1
  refine PiLp.ext fun i => ?_
  norm_num
  fin_cases i <;> simp [rotVec]

/-- The circle of the holed torus, run anticlockwise in the chart. -/
def rimLoop : C(Circle, ↥holed) :=
  ⟨fun z => ⟨chart (Surface.circlePlane z),
      rim_subset ⟨_, mem_sphere_zero_iff_norm.2 (Surface.norm_circlePlane z), rfl⟩⟩,
    (isOpenEmbedding_chart.continuous.comp Surface.continuous_circlePlane).subtype_mk _⟩

/-- The loop round the circle lies on the boundary. -/
theorem rimLoop_mem (z : Circle) : rimLoop z ∈ manifoldBoundary 2 ↥holed :=
  (Set.ext_iff.1 manifoldBoundary_holed _).2
    ⟨_, mem_sphere_zero_iff_norm.2 (Surface.norm_circlePlane z), rfl⟩

/-- The turnings carry the first point of the circle round it. -/
theorem collarTurn_rimLoop (θ : ℝ) : collarTurn θ (rimLoop 1) = rimLoop (Circle.exp θ) := by
  refine Subtype.ext ?_
  change turnTorus θ (chart (Surface.circlePlane 1)) = chart (Surface.circlePlane (Circle.exp θ))
  rw [turnTorus_chart, Surface.norm_circlePlane, max_eq_right (by norm_num)]
  congr 1
  refine PiLp.ext fun i => ?_
  norm_num
  fin_cases i <;> simp [rotVec, Surface.circlePlane, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

/-- The twist along the boundary acts on the fundamental group as conjugation by the class of
the circle. -/
theorem mapOfEq_boundaryTwist (h : boundaryTwist (rimLoop 1) = rimLoop 1)
    (x : FundamentalGroup ↥holed (rimLoop 1)) :
    FundamentalGroup.mapOfEq (boundaryTwist : C(↥holed, ↥holed)) h x =
      FundamentalGroup.circleClass rimLoop * x * (FundamentalGroup.circleClass rimLoop)⁻¹ := by
  let F : ℝ → ↥holed ≃ₜ ↥holed := fun t => collarTurn (2 * Real.pi * t)
  have hF1 : F 1 = boundaryTwist := by simp [F, boundaryTwist]
  have hF0 : F 0 = 1 := by
    ext1 p
    exact Subtype.ext (by simp [F, collarTurn, turnTorus_zero])
  have hx : F 1 (rimLoop 1) = rimLoop 1 := hF1 ▸ h
  have key := Surface.PointPush.mapOfEq_eq_conj_of_isotopy (F := F) continuous_collarTurn hF0
    (p := FundamentalGroup.circleLoop rimLoop)
    (fun t => (collarTurn_rimLoop _).symm) hx x
  simp only [hF1] at key
  exact key

end HomologyCylinder.HoledTorus

namespace DihedralGroup

/-- The fourth term of the lower central series of the dihedral group with sixteen elements is
trivial. -/
theorem lowerCentralSeries_three_eight :
    (⊤ : Subgroup (DihedralGroup 8)).lowerCentralSeries 3 = ⊥ := by
  have mem : ∀ (i : ℕ) (c : ZMod 8),
      r (c * 2 ^ i) ∈ Subgroup.zpowers ((r 1 : DihedralGroup 8) ^ 2 ^ i) := fun i c =>
    Subgroup.mem_zpowers_iff.2 ⟨c.val, by simp [r_pow, r_zpow, mul_comm]⟩
  have step : ∀ i, (⊤ : Subgroup (DihedralGroup 8)).lowerCentralSeries (i + 1) ≤
      Subgroup.zpowers ((r 1 : DihedralGroup 8) ^ 2 ^ (i + 1)) := by
    intro i
    induction i with
    | zero =>
      refine Subgroup.commutator_le.2 fun g _ h _ => ?_
      obtain ⟨c, hc⟩ : ∃ c : ZMod 8, ⁅g, h⁆ = r (c * 2 ^ 1) := by
        clear * - g h
        revert g h
        decide
      exact hc ▸ mem 1 c
    | succ i ih =>
      refine Subgroup.commutator_le.2 fun g hg h _ => ?_
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 (ih hg)
      rcases h with b | b
      · simp [commutatorElement_def, r_pow, r_zpow]
      · convert mem (i + 1 + 1) k using 1
        simp [commutatorElement_def, r_pow, r_zpow]
        ring
  refine eq_bot_iff.2 ((step 2).trans ?_)
  rw [r_pow, Subgroup.zpowers_le, Subgroup.mem_bot]
  decide

end DihedralGroup

namespace Surface.OneBoundary

open HomologyCylinder.HoledTorus

/-- A surface of genus one with a mapping class that acts on the fundamental group as conjugation
by the commutator of two free generators. -/
theorem exists_piMap_eq_conj_surfaceRelator :
    ∃ (S : OneBoundary 1) (φ : S.homeoGroup)
      (e : FundamentalGroup S.carrier S.basepoint ≃* FreeGroup (Fin 1 ⊕ Fin 1)),
      ∀ x, (S.piMap (QuotientGroup.mk φ)).1 x =
        e.symm (surfaceRelator 1) * x * (e.symm (surfaceRelator 1))⁻¹ := by
  obtain ⟨z, μ, hμ⟩ := exists_rOrientation
  have hγi : Function.Injective rimLoop := fun a b h => injective_circlePlane
    (isOpenEmbedding_chart.injective (congrArg Subtype.val h))
  have hb : ∀ w, ¬IsPlanarAt (rimLoop w) := fun w => by
    have h : rimLoop w ∈ TopManifold.boundary 2 ↥holed := rimLoop_mem w
    rwa [isOfType_holed.topManifold_boundary_eq_setOf_not_isPlanarAt] at h
  obtain ⟨e, he⟩ := isOfType_holed.exists_mulEquiv_circleClass rimLoop hγi hb
  let S : OneBoundary 1 :=
    { carrier := ↥holed
      isOfType := isOfType_holed
      fundamentalClass := z
      exists_orientation := ⟨μ, hμ⟩
      basepoint := rimLoop 1
      basepoint_mem := rimLoop_mem 1 }
  have hfix : boundaryTwist ∈ Homeomorph.fixing S.boundary :=
    fun y hy => boundaryTwist_mem_fixing y hy
  refine ⟨S, ⟨boundaryTwist, hfix,
    map_apply_eq_self_of_mem_fixing boundaryTwist_mem_fixing z (S.mapsTo_boundary hfix)⟩, e,
    fun x => ?_⟩
  rw [← he, e.symm_apply_apply]
  exact mapOfEq_boundaryTwist (hfix (rimLoop 1) (rimLoop_mem 1)) x

/-- A mapping class acts trivially modulo the third term of the lower central series, not modulo
the fourth, and has a Johnson homomorphism other than zero. -/
theorem exists_inJohnsonTerm_two :
    ∃ (S : OneBoundary 1) (φ : S.homeoGroup), S.InJohnsonTerm 1 φ ∧ S.InJohnsonTerm 2 φ ∧
      ¬S.InJohnsonTerm 3 φ ∧
      ∃ τ, S.IsJohnsonPair (MonoidHom.id (FundamentalGroup S.carrier S.basepoint))
        (S.piMap (QuotientGroup.mk φ)).1.toMonoidHom 2 τ ∧ τ ≠ 0 := by
  obtain ⟨S, φ, e, hφ⟩ := exists_piMap_eq_conj_surfaceRelator
  set ℓ := e.symm (surfaceRelator 1) with hℓ
  have hid : ∀ k, QuotientGroup.map _ _ (MonoidHom.id (FundamentalGroup S.carrier S.basepoint))
      (Group.lowerCentralSeries_le_comap _ k) = MonoidHom.id _ := fun k =>
    QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun _ => rfl)
  have hmem : ℓ ∈ (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries 1 := by
    have h : ℓ = ⁅e.symm (FreeGroup.of (Sum.inl 0)), e.symm (FreeGroup.of (Sum.inr 0))⁆ := by
      rw [← map_commutatorElement, hℓ]
      simp [surfaceRelator, commutatorElement_def]
    rw [h]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have h2 : S.InJohnsonTerm 2 φ := by
    refine QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun x => ?_)
    refine QuotientGroup.eq_iff_div_mem.2 ?_
    change (S.piMap (QuotientGroup.mk φ)).1 x / x ∈ _
    rw [hφ, div_eq_mul_inv]
    exact Subgroup.commutator_mem_commutator hmem (Subgroup.mem_top x)
  have h1 : S.InJohnsonTerm 1 φ :=
    (Group.map_lowerCentralQuotient_eq_of_le one_le_two (h2.trans (hid 2).symm)).trans (hid 1)
  have h3 : ¬S.InJohnsonTerm 3 φ := by
    intro h
    let x := e.symm (FreeGroup.of (Sum.inl 0))
    let f : FundamentalGroup S.carrier S.basepoint →* DihedralGroup 8 :=
      (FreeGroup.lift (Sum.elim (fun _ => .sr 0) fun _ => .r 1)).comp e.toMonoidHom
    have hx := DFunLike.congr_fun h (QuotientGroup.mk x)
    rw [QuotientGroup.map_mk, MonoidHom.id_apply, QuotientGroup.eq] at hx
    have hf := Subgroup.mem_map_of_mem f hx
    rw [Subgroup.map_lowerCentralSeries] at hf
    have := Subgroup.lowerCentralSeries_mono 3 (le_top : Subgroup.map f ⊤ ≤ ⊤) hf
    simp only [DihedralGroup.lowerCentralSeries_three_eight, Subgroup.mem_bot] at this
    change f (((S.piMap (QuotientGroup.mk φ)).1 x)⁻¹ * x) = 1 at this
    rw [hφ] at this
    have hfe : ∀ w, f (e.symm w) = FreeGroup.lift
        (Sum.elim (fun _ => DihedralGroup.sr 0) fun _ => DihedralGroup.r 1) w := fun w =>
      congrArg _ (e.apply_symm_apply w)
    simp only [map_mul, map_inv, hℓ, x, hfe] at this
    simp [surfaceRelator] at this
    revert this
    decide
  refine ⟨S, φ, h1, h2, h3, ?_⟩
  have hb : ∀ k, Function.Bijective (QuotientGroup.map _ _
      (MonoidHom.id (FundamentalGroup S.carrier S.basepoint))
      (Group.lowerCentralSeries_le_comap _ k)) := fun k => by
    rw [hid k]
    exact Function.bijective_id
  obtain ⟨τ, hτ⟩ := exists_isJohnsonPair (k := 2) (hb 2).1 (hb 3) ((hid 2).trans h2.symm)
  refine ⟨τ, hτ, fun h0 => h3 ?_⟩
  exact ((hτ.eq_zero_iff (hb 3).1).1 h0).symm.trans (hid 3)

end Surface.OneBoundary

end
