/-
Renamings of the model of two saddles.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.Loops.Sections

/-!
# Renamings of two saddles

The charts may be turned by half a turn, the slab turned over with a quarter turn of both charts,
and the saddles exchanged with the slab turned over.  Each leaves the band balls with opposite
relative heights, up to the sign of the height, and moves the four vertices around.

## Main definitions

* `HandleCalculus.Gamma4.SaddlePair.flipNode`, `turnOver`, `exchange`.
* `HandleCalculus.Gamma4.SaddlePair.IsRenaming`: the relation kept by these.
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff

namespace HandleCalculus.Gamma4

/-- Multiplication by a non-zero number, as a diffeomorphism of the plane. -/
def turnPlane (u : ℂ) (hu : u ≠ 0) : ℂ ≃ₘ[ℝ] ℂ where
  toEquiv :=
    { toFun := fun w => u * w
      invFun := fun w => u⁻¹ * w
      left_inv := fun w => inv_mul_cancel_left₀ hu w
      right_inv := fun w => mul_inv_cancel_left₀ hu w }
  contMDiff_toFun := (contDiff_const.mul contDiff_id).contMDiff
  contMDiff_invFun := (contDiff_const.mul contDiff_id).contMDiff

@[simp] theorem turnPlane_apply (u : ℂ) (hu : u ≠ 0) (w : ℂ) : turnPlane u hu w = u * w := rfl

theorem image_turnPlane_closedBall {u : ℂ} (hu : u ≠ 0) (hu1 : ‖u‖ = 1) (r : ℝ) :
    turnPlane u hu '' closedBall 0 r = closedBall 0 r := by
  ext w
  rw [mem_closedBall_zero_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa [hu1] using hz
  · intro hw
    exact ⟨u⁻¹ * w, by simpa [hu1] using hw, mul_inv_cancel_left₀ hu w⟩

theorem saddleWeight_neg_eq (t : ℝ) : saddleWeight (-t) = -saddleWeight t := by
  have h := Real.smoothTransition_one_sub (t + 1 / 2)
  rw [saddleWeight, saddleWeight, show -t + 1 / 2 = 1 - (t + 1 / 2) by ring, h]
  ring

namespace SaddlePair

variable (X : SaddlePair)

/-- The model with the chart at one saddle turned by half a turn. -/
def flipNode (i : Fin 2) : SaddlePair where
  side := X.side
  level := X.level
  unit := X.unit
  planeFun := X.planeFun
  chart j := if j = i then (turnPlane (-1) (by norm_num)).trans (X.chart j) else X.chart j
  factor := X.factor
  side_ne_zero := X.side_ne_zero
  unit_ne_zero := X.unit_ne_zero
  factor_pos := X.factor_pos
  contDiff_planeFun := X.contDiff_planeFun
  planeFun_chart j w hw := by
    split_ifs
    · rw [Diffeomorph.coe_trans, comp_apply, turnPlane_apply,
        X.planeFun_chart j _ (by simpa using hw), saddleForm_mul_of_sq (e := 1) (by norm_num),
        one_mul]
    · exact X.planeFun_chart j w hw
  disjoint_chart := by
    convert X.disjoint_chart using 1 <;> split_ifs <;>
      simp only [Diffeomorph.coe_trans, image_comp,
        image_turnPlane_closedBall (neg_ne_zero.2 one_ne_zero) (norm_neg (1 : ℂ) ▸ norm_one)]
  eq_centre_of_critical v h h' := by
    have := X.eq_centre_of_critical v h h'
    split_ifs <;> simpa using this
  exists_outside := X.exists_outside

/-- The model with the slab turned over, the function negated and both charts turned by a quarter
turn. -/
def turnOver : SaddlePair where
  side := -X.side
  level := X.level
  unit := -X.unit
  planeFun v := -X.planeFun v
  chart j := (turnPlane Complex.I Complex.I_ne_zero).trans (X.chart j)
  factor := X.factor
  side_ne_zero := neg_ne_zero.2 X.side_ne_zero
  unit_ne_zero := neg_ne_zero.2 X.unit_ne_zero
  factor_pos := X.factor_pos
  contDiff_planeFun := X.contDiff_planeFun.neg
  planeFun_chart j w hw := by
    rw [Diffeomorph.coe_trans, comp_apply, turnPlane_apply,
      X.planeFun_chart j _ (by simpa using hw), saddleForm_mul_of_sq (e := -1) (by simp)]
    ring
  disjoint_chart := by
    simpa [Diffeomorph.coe_trans, image_comp,
      image_turnPlane_closedBall Complex.I_ne_zero Complex.norm_I] using X.disjoint_chart
  eq_centre_of_critical v h h' := by
    simp only [fderiv_fun_neg, neg_eq_zero] at h h'
    simpa using X.eq_centre_of_critical v h h'
  exists_outside := X.exists_outside.imp fun R hR v hv => by simpa using hR v hv

/-- The model with the saddles exchanged and the slab turned over. -/
def exchange : SaddlePair where
  side := X.side
  level := X.level
  unit := -X.unit
  planeFun := X.planeFun
  chart j := X.chart j.rev
  factor j := X.factor j.rev
  side_ne_zero := X.side_ne_zero
  unit_ne_zero := neg_ne_zero.2 X.unit_ne_zero
  factor_pos j := X.factor_pos j.rev
  contDiff_planeFun := X.contDiff_planeFun
  planeFun_chart j := X.planeFun_chart j.rev
  disjoint_chart := X.disjoint_chart.symm
  eq_centre_of_critical v h h' := (X.eq_centre_of_critical v h h').symm
  exists_outside := X.exists_outside

theorem box_flipNode (i j : Fin 2) : (X.flipNode i).box j = X.box j := by
  simp only [box, flipNode]
  split_ifs
  · rw [Diffeomorph.coe_trans, image_comp,
      image_turnPlane_closedBall (neg_ne_zero.2 one_ne_zero) (norm_neg (1 : ℂ) ▸ norm_one)]
  · rfl

theorem box_turnOver (j : Fin 2) : X.turnOver.box j = X.box j := by
  simp only [box, turnOver, Diffeomorph.coe_trans, image_comp,
    image_turnPlane_closedBall Complex.I_ne_zero Complex.norm_I]

theorem vertex_flipNode_self (i : Fin 2) (u : ℂ) :
    (X.flipNode i).vertex i u = X.vertex i (-u) := by
  simp [vertex, flipNode, neg_div]

theorem vertex_flipNode_ne {i j : Fin 2} (h : j ≠ i) (u : ℂ) :
    (X.flipNode i).vertex j u = X.vertex j u := by
  simp [vertex, flipNode, h]

theorem vertex_turnOver (j : Fin 2) (u : ℂ) :
    X.turnOver.vertex j u = X.vertex j (Complex.I * u) := by
  simp [vertex, turnOver, mul_div_assoc]

theorem sectionFun_flipNode (i : Fin 2) (s t : ℝ) :
    (X.flipNode i).sectionFun s t = X.sectionFun s t := by
  funext v
  have hb : ∀ j, saddleBump (((X.flipNode i).chart j).symm v) =
      saddleBump ((X.chart j).symm v) := fun j => by
    simp only [flipNode]
    split_ifs
    · exact saddleBump_mul_of_norm_eq_one (by simp) _
    · rfl
  simp only [sectionFun, hb]
  rfl

theorem sectionFun_turnOver (s t : ℝ) (v : ℂ) :
    X.turnOver.sectionFun s t v = -X.sectionFun (-s) (-t) v := by
  have hb : ∀ j, saddleBump ((X.turnOver.chart j).symm v) = saddleBump ((X.chart j).symm v) :=
    fun j => saddleBump_mul_of_norm_eq_one (by simp) _
  simp only [sectionFun, hb]
  simp only [turnOver]
  ring

theorem sectionFun_exchange (s t : ℝ) (v : ℂ) :
    X.exchange.sectionFun s t v = X.sectionFun t s v := by
  simp only [sectionFun, exchange, show Fin.rev (0 : Fin 2) = 1 from rfl,
    show Fin.rev (1 : Fin 2) = 0 from rfl]
  ring

theorem sectionZeros_flipNode (i : Fin 2) (c : Fin 2 → ℝ) :
    (X.flipNode i).sectionZeros c = X.sectionZeros c := by
  simp only [sectionZeros, sectionFun_flipNode]

theorem sectionZeros_turnOver (c : Fin 2 → ℝ) :
    X.turnOver.sectionZeros c = X.sectionZeros ![-c 0, -c 1] := by
  simp [sectionZeros, sectionFun_turnOver]

theorem sectionZeros_exchange (c : Fin 2 → ℝ) :
    X.exchange.sectionZeros c = X.sectionZeros ![c 1, c 0] := by
  simp [sectionZeros, sectionFun_exchange]

/-- The band balls with opposite relative heights are the same, up to the sign of the height, the
zeros of the plane function are the same and saddles on one component stay so. -/
def IsRenaming (X Y : SaddlePair) : Prop :=
  Y.level = X.level ∧ (Y.unit = X.unit ∨ Y.unit = -X.unit) ∧
    (∀ v, Y.planeFun v = 0 ↔ X.planeFun v = 0) ∧
    (X.chart 1 0 ∈ connectedComponentIn {v | X.planeFun v = 0} (X.chart 0 0) →
      Y.chart 1 0 ∈ connectedComponentIn {v | Y.planeFun v = 0} (Y.chart 0 0)) ∧
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
      ∀ (a : ℝ) (B : Set (ℂ × ℝ)), X.IsBandBall a (-a) B ↔ Y.IsBandBall (e * a) (-(e * a)) B

theorem IsRenaming.refl : X.IsRenaming X :=
  ⟨rfl, Or.inl rfl, fun _ => Iff.rfl, id, 1, Or.inl rfl, fun a B => by rw [one_mul]⟩

theorem IsRenaming.trans {X Y Z : SaddlePair} (h : X.IsRenaming Y) (h' : Y.IsRenaming Z) :
    X.IsRenaming Z := by
  obtain ⟨hl, hu, hz, hj, e, he, hB⟩ := h
  obtain ⟨hl', hu', hz', hj', e', he', hB'⟩ := h'
  refine ⟨hl'.trans hl, ?_, fun v => (hz' v).trans (hz v), hj' ∘ hj, e' * e, ?_, fun a B => ?_⟩
  · rcases hu with hu | hu <;> rcases hu' with hu' | hu' <;> simp [hu, hu']
  · rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> simp
  · rw [hB, hB', mul_assoc]

theorem isRenaming_flipNode (i : Fin 2) : X.IsRenaming (X.flipNode i) := by
  refine ⟨rfl, Or.inl rfl, fun _ => Iff.rfl, fun h => ?_, 1, Or.inl rfl, fun a B => ?_⟩
  · simp only [flipNode]
    split_ifs <;> simpa using h
  · rw [one_mul, IsBandBall, IsBandBall]
    simp only [slabFun, sectionFun_flipNode, relHeight]
    rfl

theorem isRenaming_turnOver : X.IsRenaming X.turnOver := by
  refine ⟨rfl, Or.inr rfl, fun _ => neg_eq_zero, fun h => ?_, -1, Or.inr rfl, fun a B => ?_⟩
  · simpa [turnOver] using h
  · have hr : ∀ p, X.turnOver.relHeight p = -X.relHeight p := fun p => by
      simp [relHeight, turnOver, div_neg]
    have hs : ∀ p, X.turnOver.slabFun (-1 * a) (-(-1 * a)) p = X.slabFun a (-a) p := fun p => by
      rw [slabFun, slabFun, sectionFun_turnOver, hr, show X.turnOver.side = -X.side from rfl,
        neg_mul_neg]
      simp only [neg_mul, one_mul, neg_neg, sub_neg_eq_add]
      rw [show -X.relHeight p + a = -(X.relHeight p - a) by ring,
        show -X.relHeight p - a = -(X.relHeight p + a) by ring, saddleWeight_neg_eq,
        saddleWeight_neg_eq]
      simp only [neg_neg]
    simp only [IsBandBall, hs, hr, abs_neg]

theorem isRenaming_exchange : X.IsRenaming X.exchange := by
  refine ⟨rfl, Or.inr rfl, fun _ => Iff.rfl, fun h => ?_, 1, Or.inl rfl, fun a B => ?_⟩
  · simp only [exchange, show Fin.rev (0 : Fin 2) = 1 from rfl,
      show Fin.rev (1 : Fin 2) = 0 from rfl]
    rw [← connectedComponentIn_eq h]
    have hmem : X.chart 0 0 ∈ {v | X.planeFun v = 0} := by
      show X.planeFun (X.chart 0 0) = 0
      rw [X.planeFun_chart 0 0 (by norm_num)]
      simp [saddleForm]
    exact mem_connectedComponentIn hmem
  · have hr : ∀ p, X.exchange.relHeight p = -X.relHeight p := fun p => by
      simp [relHeight, exchange, div_neg]
    have hs : ∀ p, X.exchange.slabFun (1 * a) (-(1 * a)) p = X.slabFun a (-a) p := fun p => by
      simp only [slabFun, sectionFun_exchange, hr, one_mul, sub_neg_eq_add]
      rw [show -X.relHeight p - a = -(X.relHeight p + a) by ring,
        show -X.relHeight p + a = -(X.relHeight p - a) by ring, saddleWeight_neg_eq,
        saddleWeight_neg_eq, neg_neg]
      rfl
    simp only [IsBandBall, hs, hr, abs_neg]

end SaddlePair

end HandleCalculus.Gamma4

end
