import Canon.DefectTQFT.AGS.FatGraph
import Canon.Lemmas.FurtherTheory.FatGraph.Plaquette
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Surface.PlaneCylinderType
import Canon.Lemmas.Surface.Puncture
import Canon.Lemmas.Surface.PuncturedClassification

/-!
# A fat graph with a loop round a marked point

The plane is the sphere less one marked point.  It carries the fat graph of one annulus: the
surface of the pattern, a strip with one band, is mapped onto the annulus `1 < ‖x‖ < 3`, which
leaves out a closed disc and, around the marked point, a closed disc less its centre.

The homeomorphism: the strip is squeezed to the width of the band, which turns the surface into
an open rectangle less a concentric closed rectangle of a third of its size, and rays from the
centre do the rest.  Classification makes it a diffeomorphism of either sense.

## Main results

* `FurtherTheory.FatGraph.exists_fatGraphEmbedding_annulus`
-/

open Set Function Metric Topology FactorizationHomology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.FatGraph

open DefectTQFT.AGS

namespace Annulus

namespace Squeeze

/-- The factor that squeezes the strip, at the abscissa `u` and the height `y`. -/
def factor (u y : ℝ) : ℝ :=
  (1 + |u| + Real.sqrt ((|u| - 1) ^ 2 + 4 * max y 0)) / 2

/-- The factor that stretches it back. -/
def unfactor (v y : ℝ) : ℝ :=
  (1 + Real.sqrt (1 + 4 * max y 0 / (1 - |v|))) / 2

theorem factor_spec {u y : ℝ} (h : |u| < 1 ∨ 0 < y) :
    1 ≤ factor u y ∧ |u| < factor u y ∧
      (factor u y - 1) * (factor u y - |u|) = max y 0 := by
  have hy : (0 : ℝ) ≤ max y 0 := le_max_right _ _
  have hq : 0 ≤ (|u| - 1) ^ 2 + 4 * max y 0 := by positivity
  have hs := Real.sq_sqrt hq
  have h0 := Real.sqrt_nonneg ((|u| - 1) ^ 2 + 4 * max y 0)
  have h1 : |(|u| - 1)| ≤ Real.sqrt ((|u| - 1) ^ 2 + 4 * max y 0) := Real.abs_le_sqrt (by linarith)
  obtain ⟨h2, h3⟩ := abs_le.1 h1
  refine ⟨?_, ?_, ?_⟩ <;> unfold factor
  · linarith
  · rcases h with h | h
    · linarith
    · have : 0 < max y 0 := lt_max_of_lt_left h
      nlinarith
  · linear_combination (1 / 4 : ℝ) * hs

theorem unfactor_spec {v y : ℝ} (h : |v| < 1) :
    1 ≤ unfactor v y ∧ (unfactor v y - 1) * unfactor v y * (1 - |v|) = max y 0 := by
  have hq : 0 ≤ 1 + 4 * max y 0 / (1 - |v|) :=
    add_nonneg zero_le_one (div_nonneg (by positivity) (by linarith))
  have hs := Real.sq_sqrt hq
  have h1 : 1 ≤ Real.sqrt (1 + 4 * max y 0 / (1 - |v|)) := by
    rw [Real.one_le_sqrt]
    linarith [div_nonneg (by positivity : (0 : ℝ) ≤ 4 * max y 0) (by linarith : 0 ≤ 1 - |v|)]
  refine ⟨by unfold unfactor; linarith, ?_⟩
  have hd : max y 0 / (1 - |v|) * (1 - |v|) = max y 0 := div_mul_cancel₀ _ (by linarith)
  unfold unfactor
  rw [mul_div_assoc] at hs ⊢
  linear_combination ((1 - |v|) / 4) * hs + hd

theorem abs_div_factor {u y : ℝ} (h : |u| < 1 ∨ 0 < y) :
    |u / factor u y| = |u| / factor u y ∧ |u / factor u y| < 1 := by
  obtain ⟨h1, h2, -⟩ := factor_spec h
  have hpos : 0 < factor u y := by linarith
  have : |u / factor u y| = |u| / factor u y := by rw [abs_div, abs_of_pos hpos]
  exact ⟨this, by rw [this, div_lt_one hpos]; exact h2⟩

theorem unfactor_factor {u y : ℝ} (h : |u| < 1 ∨ 0 < y) :
    unfactor (u / factor u y) y = factor u y := by
  obtain ⟨h1, h2, h3⟩ := factor_spec h
  obtain ⟨ha, -⟩ := abs_div_factor h
  have hpos : 0 < factor u y := by linarith
  have hd : (0 : ℝ) < factor u y - |u| := by linarith
  have e : 1 + 4 * max y 0 / (1 - |u / factor u y|) = (2 * factor u y - 1) ^ 2 := by
    rw [ha, ← h3, one_sub_div hpos.ne']
    field_simp
    ring
  rw [unfactor, e, Real.sqrt_sq (by linarith)]
  ring

theorem factor_unfactor {v y : ℝ} (h : |v| < 1) :
    factor (v * unfactor v y) y = unfactor v y := by
  obtain ⟨h1, h2⟩ := unfactor_spec (y := y) h
  have hu : |v * unfactor v y| = |v| * unfactor v y := by
    rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ unfactor v y by linarith)]
  have e : (|v * unfactor v y| - 1) ^ 2 + 4 * max y 0 =
      (2 * unfactor v y - 1 - |v| * unfactor v y) ^ 2 := by
    rw [hu]
    linear_combination -4 * h2
  have hpos : 0 ≤ 2 * unfactor v y - 1 - |v| * unfactor v y := by nlinarith
  rw [factor, e, Real.sqrt_sq hpos, hu]
  ring

theorem factor_of_nonpos {u y : ℝ} (hu : |u| < 1) (hy : y ≤ 0) : factor u y = 1 := by
  rw [factor, max_eq_right hy, mul_zero, add_zero, Real.sqrt_sq_eq_abs,
    abs_of_neg (show |u| - 1 < 0 by linarith)]
  ring

theorem unfactor_of_nonpos {v y : ℝ} (hy : y ≤ 0) : unfactor v y = 1 := by
  simp [unfactor, max_eq_right hy]

end Squeeze

open Squeeze

/-- The pattern of one annulus. -/
abbrev annulusPattern : Surface.GluingPattern (2 * 0 + 1) := standardPattern 0 1

/-- The surface of one annulus in the plane, in the coordinates `u` from `-1` to `1` across the
band and `w` from `-1` at the bottom of the band to `1` at the upper edge of the strip. -/
def planar : Set (ℝ × ℝ) :=
  {p | -1 < p.2 ∧ p.2 < 1 ∧ (1 / 3 < p.2 ∨ |p.1| < 1 ∧ (p.2 < -1 / 3 ∨ 1 / 3 < |p.1|))}

/-- The square frame: the squeezed surface. -/
def frame : Set (ℝ × ℝ) :=
  {p | 1 / 3 < max |p.1| |p.2| ∧ max |p.1| |p.2| < 1}

theorem foot_annulus :
    (annulusPattern.toEquiv (.inl (0 : Fin (2 * 0 + 1))) : ℕ) = 0 ∧
      (annulusPattern.toEquiv (.inr (0 : Fin (2 * 0 + 1))) : ℕ) = 1 := by decide

theorem mem_sheetSet_annulus (q : EuclideanSpace ℝ (Fin 2)) :
    q ∈ sheetSet annulusPattern (0 : Fin (2 * 0 + 1)) ↔
      ((4 * (q 0 - 1) / 3, (2 * q 1 + 1) / 3) : ℝ × ℝ) ∈ planar := by
  obtain ⟨h0, h1⟩ := foot_annulus
  show (0 < q 1 ∧ q 1 < 1) ∨ (-2 < q 1 ∧
    ((q 1 < 1 ∧ (q 0 ∈ Ioo _ _ ∨ q 0 ∈ Ioo _ _)) ∨ (q 1 < -1 ∧ q 0 ∈ Ioo _ _))) ↔ _
  rw [h0, h1]
  simp only [planar, mem_Ioo, mem_ofPred_eq, Nat.cast_zero, Nat.cast_one, abs_lt, lt_abs]
  constructor
  · rintro (⟨a, b⟩ | ⟨a, ⟨b, ⟨c, d⟩ | ⟨c, d⟩⟩ | ⟨b, c, d⟩⟩)
    · exact ⟨by linarith, by linarith, Or.inl (by linarith)⟩
    · exact ⟨by linarith, by linarith, Or.inr ⟨⟨by linarith, by linarith⟩,
        Or.inr (Or.inr (by linarith))⟩⟩
    · exact ⟨by linarith, by linarith, Or.inr ⟨⟨by linarith, by linarith⟩,
        Or.inr (Or.inl (by linarith))⟩⟩
    · exact ⟨by linarith, by linarith, Or.inr ⟨⟨by linarith, by linarith⟩,
        Or.inl (by linarith)⟩⟩
  · rintro ⟨a, b, c | ⟨⟨c, d⟩, e | e | e⟩⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, Or.inr ⟨by linarith, by linarith, by linarith⟩⟩
    · exact Or.inr ⟨by linarith, Or.inl ⟨by linarith, Or.inr ⟨by linarith, by linarith⟩⟩⟩
    · exact Or.inr ⟨by linarith, Or.inl ⟨by linarith, Or.inl ⟨by linarith, by linarith⟩⟩⟩

theorem planar_cases {p : ℝ × ℝ} (h : p ∈ planar) : |p.1| < 1 ∨ 0 < p.2 - 1 / 3 := by
  rcases h with ⟨-, -, h | h⟩
  exacts [Or.inr (by linarith), Or.inl h.1]

/-- Squeezing the strip, as a homeomorphism onto the frame. -/
def squeezeHomeo : planar ≃ₜ frame where
  toFun p := ⟨(p.1.1 / factor p.1.1 (p.1.2 - 1 / 3), p.1.2), by
    obtain ⟨⟨u, w⟩, a, b, h⟩ := p
    dsimp only at *
    obtain ⟨-, hlt⟩ := abs_div_factor (planar_cases (p := (u, w)) ⟨a, b, h⟩)
    refine ⟨?_, max_lt hlt (abs_lt.2 ⟨a, b⟩)⟩
    rcases h with h | ⟨hu, h⟩
    · exact lt_max_of_lt_right (lt_abs.2 (Or.inl h))
    · rcases le_or_gt w (1 / 3) with hw | hw
      · rw [factor_of_nonpos hu (by linarith), div_one]
        rcases h with h | h
        · exact lt_max_of_lt_right (lt_abs.2 (Or.inr (by linarith)))
        · exact lt_max_of_lt_left h
      · exact lt_max_of_lt_right (lt_abs.2 (Or.inl hw))⟩
  invFun p := ⟨(p.1.1 * unfactor p.1.1 (p.1.2 - 1 / 3), p.1.2), by
    obtain ⟨⟨v, w⟩, h, h'⟩ := p
    obtain ⟨hv, hw⟩ := max_lt_iff.1 h'
    obtain ⟨hw1, hw2⟩ := abs_lt.1 hw
    refine ⟨hw1, hw2, ?_⟩
    rcases le_or_gt w (1 / 3) with hy | hy
    · refine Or.inr ?_
      dsimp only
      rw [unfactor_of_nonpos (by linarith), mul_one]
      refine ⟨hv, ?_⟩
      rcases lt_max_iff.1 h with h | h
      · exact Or.inr h
      · rcases lt_abs.1 h with h | h
        · exact absurd h (by dsimp only; linarith)
        · exact Or.inl (by dsimp only at h; linarith)
    · exact Or.inl hy⟩
  left_inv p := by
    obtain ⟨⟨u, w⟩, hp⟩ := p
    obtain ⟨h1, -, -⟩ := factor_spec (planar_cases hp)
    refine Subtype.ext (Prod.ext ?_ rfl)
    show u / factor u (w - 1 / 3) * unfactor (u / factor u (w - 1 / 3)) (w - 1 / 3) = u
    rw [unfactor_factor (planar_cases hp), div_mul_cancel₀]
    exact (zero_lt_one.trans_le h1).ne'
  right_inv p := by
    obtain ⟨⟨v, w⟩, h, h'⟩ := p
    have hv : |v| < 1 := (max_lt_iff.1 h').1
    refine Subtype.ext (Prod.ext ?_ rfl)
    show v * unfactor v (w - 1 / 3) / factor (v * unfactor v (w - 1 / 3)) (w - 1 / 3) = v
    rw [factor_unfactor hv, mul_div_assoc, div_self, mul_one]
    exact (zero_lt_one.trans_le (unfactor_spec hv).1).ne'
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk (Continuous.div (by fun_prop)
      (by unfold factor; fun_prop) fun p => ?_) (by fun_prop)) _
    exact (zero_lt_one.trans_le (factor_spec (planar_cases p.2)).1).ne'
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.prodMk (Continuous.mul (by fun_prop) ?_)
      (by fun_prop)) _
    unfold unfactor
    have hne : ∀ p : frame, 1 - |p.1.1| ≠ 0 := fun p =>
      (sub_pos.2 (max_lt_iff.1 p.2.2).1).ne'
    fun_prop (disch := exact hne)

/-- The annulus `1 < ‖x‖ < 3` of the plane. -/
def ring3 : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨ball 0 3 \ closedBall 0 1, isOpen_ball.sdiff isClosed_closedBall⟩

theorem mem_ring3 {v : EuclideanSpace ℝ (Fin 2)} : v ∈ ring3 ↔ ‖v‖ < 3 ∧ 1 < ‖v‖ := by
  show v ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 3 \ closedBall 0 1 ↔ _
  simp

theorem eq_zero_of_max_eq_zero {v : EuclideanSpace ℝ (Fin 2)} (h : max |v 0| |v 1| = 0) :
    v = 0 := by
  have h0 : |v 0| ≤ 0 := h ▸ le_max_left _ _
  have h1 : |v 1| ≤ 0 := h ▸ le_max_right _ _
  refine PiLp.ext fun j => ?_
  fin_cases j
  exacts [abs_nonpos_iff.1 h0, abs_nonpos_iff.1 h1]

/-- Rays from the centre carry the frame to the round annulus. -/
def radialHomeo : frame ≃ₜ ring3 where
  toFun p := ⟨(3 * max |p.1.1| |p.1.2| / ‖(!₂[p.1.1, p.1.2] : EuclideanSpace ℝ (Fin 2))‖) •
      !₂[p.1.1, p.1.2], mem_ring3.2 <| by
    have hne : ‖(!₂[p.1.1, p.1.2] : EuclideanSpace ℝ (Fin 2))‖ ≠ 0 := fun h => by
      have h' := norm_eq_zero.1 h
      have e0 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 0) h'
      have e1 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 1) h'
      have := p.2.1
      simp at e0 e1
      rw [e0, e1] at this
      simp at this
      linarith
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by positivity) (norm_nonneg _)),
      div_mul_cancel₀ _ hne]
    exact ⟨by linarith [p.2.2], by linarith [p.2.1]⟩⟩
  invFun v := ⟨(‖(v.1)‖ / (3 * max |v.1 0| |v.1 1|) * v.1 0,
      ‖(v.1)‖ / (3 * max |v.1 0| |v.1 1|) * v.1 1), by
    obtain ⟨h3, h1⟩ := mem_ring3.1 v.2
    have hm : 0 < max |v.1 0| |v.1 1| := lt_of_le_of_ne (by positivity) fun h => by
      rw [eq_zero_of_max_eq_zero h.symm, norm_zero] at h1
      linarith
    have e : max |‖(v.1)‖ / (3 * max |v.1 0| |v.1 1|) * v.1 0|
        |‖(v.1)‖ / (3 * max |v.1 0| |v.1 1|) * v.1 1| = ‖(v.1)‖ / 3 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg (norm_nonneg _) (by positivity)),
        ← mul_max_of_nonneg _ _ (div_nonneg (norm_nonneg _) (by positivity))]
      field_simp
    exact ⟨by rw [e]; linarith, by rw [e]; linarith⟩⟩
  left_inv := fun ⟨⟨a, b⟩, h, h'⟩ => by
    have hm : 0 < max |a| |b| := lt_trans (by norm_num) h
    have hn : 0 < ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2))‖ := norm_pos_iff.2 fun h0 => by
      have e0 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 0) h0
      have e1 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 1) h0
      simp at e0 e1
      simp [e0, e1] at hm
    have hc : 0 < 3 * max |a| |b| / ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2))‖ := by positivity
    refine Subtype.ext (Prod.ext ?_ ?_) <;>
      simp [norm_smul, abs_mul, abs_of_pos hc, ← mul_max_of_nonneg _ _ hc.le,
        abs_of_pos hm] <;> field_simp
  right_inv := fun ⟨v, hv⟩ => by
    obtain ⟨-, h1⟩ := mem_ring3.1 hv
    have hm : 0 < max |v 0| |v 1| := lt_of_le_of_ne (by positivity) fun h => by
      rw [eq_zero_of_max_eq_zero h.symm, norm_zero] at h1
      linarith
    have hc : 0 < ‖v‖ / (3 * max |v 0| |v 1|) := by positivity
    have e : (!₂[‖v‖ / (3 * max |v 0| |v 1|) * v 0, ‖v‖ / (3 * max |v 0| |v 1|) * v 1] :
        EuclideanSpace ℝ (Fin 2)) = (‖v‖ / (3 * max |v 0| |v 1|)) • v :=
      PiLp.ext fun j => by fin_cases j <;> simp
    refine Subtype.ext ?_
    show (3 * max |_ * v 0| |_ * v 1| / _) • _ = v
    rw [e, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hc,
      ← mul_max_of_nonneg _ _ hc.le, smul_smul]
    have hv0 : ‖v‖ ≠ 0 := by linarith
    convert one_smul ℝ v using 2
    field_simp
  continuous_toFun := by
    have hne : ∀ p : frame, ‖(!₂[p.1.1, p.1.2] : EuclideanSpace ℝ (Fin 2))‖ ≠ 0 := fun p h => by
      have h' := norm_eq_zero.1 h
      have e0 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 0) h'
      have e1 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 1) h'
      have := p.2.1
      simp at e0 e1
      rw [e0, e1] at this
      simp at this
      linarith
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_const.mul (by fun_prop)).div (by fun_prop) hne).smul (by fun_prop)
  continuous_invFun := by
    have hne : ∀ v : ring3, 3 * max |v.1 0| |v.1 1| ≠ 0 := fun v h => by
      have h1 := (mem_ring3.1 v.2).2
      rw [eq_zero_of_max_eq_zero (v := v.1) (by linarith), norm_zero] at h1
      linarith
    refine Continuous.subtype_mk ?_ _
    exact ((((continuous_norm.comp continuous_subtype_val).div (by fun_prop) hne).mul
      (by fun_prop))).prodMk ((((continuous_norm.comp continuous_subtype_val).div (by fun_prop)
        hne).mul (by fun_prop)))

/-- The coordinates of the plane in which the surface of one annulus is `planar`. -/
def planarCoord : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ where
  toFun q := (4 * (q 0 - 1) / 3, (2 * q 1 + 1) / 3)
  invFun p := !₂[3 * p.1 / 4 + 1, (3 * p.2 - 1) / 2]
  left_inv q := PiLp.ext fun j => by fin_cases j <;> simp <;> ring
  right_inv p := Prod.ext (by simp; ring) (by simp; ring)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The surface of one annulus, seen in the plane. -/
def carrierHomeo :
    GluingPattern.Carrier.{0} annulusPattern ≃ₜ sheetSet annulusPattern (0 : Fin (2 * 0 + 1)) where
  toFun m := ⟨m.down.1.1, by
    rcases m.down.2 with h | ⟨i, hi, -⟩
    · exact Or.inl ⟨h.1, h.2.1⟩
    · obtain rfl : i = (0 : Fin (2 * 0 + 1)) := Fin.ext (by omega)
      exact Or.inr hi⟩
  invFun := sheet annulusPattern (0 : Fin (2 * 0 + 1))
  left_inv m := by
    refine ULift.ext _ _ (Subtype.ext (Prod.ext rfl ?_))
    show _ * min (m.down.1.1 1) 0 = m.down.1.2
    rcases m.down.2 with h | ⟨i, -, h⟩
    · rw [h.2.2, min_eq_right h.1.le, mul_zero]
    · obtain rfl : i = (0 : Fin (2 * 0 + 1)) := Fin.ext (by omega)
      exact h.symm
  right_inv q := rfl
  continuous_toFun :=
    (continuous_fst.comp (continuous_subtype_val.comp continuous_uliftDown)).subtype_mk fun m => by
      rcases m.down.2 with h | ⟨i, hi, -⟩
      · exact Or.inl ⟨h.1, h.2.1⟩
      · obtain rfl : i = (0 : Fin (2 * 0 + 1)) := Fin.ext (by omega)
        exact Or.inr hi
  continuous_invFun := (sheet annulusPattern (0 : Fin (2 * 0 + 1))).continuous

/-- The surface of one annulus is homeomorphic to the round annulus. -/
def annulusHomeo : GluingPattern.Carrier.{0} annulusPattern ≃ₜ ring3 :=
  (carrierHomeo.trans (planarCoord.subtype fun q => mem_sheetSet_annulus q)).trans
    (squeezeHomeo.trans radialHomeo)

/-- The round annulus is homeomorphic to the plane less its origin. -/
def ringHomeo : ring3 ≃ₜ {v : EuclideanSpace ℝ (Fin 2) // v ∉ ({0} : Finset _)} where
  toFun v := ⟨((‖(v.1)‖ - 1) / (3 - ‖(v.1)‖) / ‖(v.1)‖) • v.1, by
    obtain ⟨h3, h1⟩ := mem_ring3.1 v.2
    simp only [Finset.mem_singleton, smul_eq_zero, not_or]
    exact ⟨(div_pos (div_pos (by linarith) (by linarith)) (by linarith)).ne',
      norm_ne_zero_iff.1 (by linarith)⟩⟩
  invFun v := ⟨((1 + 3 * ‖v.1‖) / (1 + ‖v.1‖) / ‖v.1‖) • v.1, mem_ring3.2 <| by
    have h : 0 < ‖v.1‖ := norm_pos_iff.2 fun h => v.2 (Finset.mem_singleton.2 h)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_cancel₀ _ h.ne']
    constructor
    · rw [div_lt_iff₀ (by linarith)]; linarith
    · rw [one_lt_div (by linarith)]; linarith⟩
  left_inv := fun ⟨v, hv⟩ => by
    obtain ⟨h3, h1⟩ := mem_ring3.1 hv
    have hc : 0 < (‖v‖ - 1) / (3 - ‖v‖) / ‖v‖ :=
      div_pos (div_pos (by linarith) (by linarith)) (by linarith)
    refine Subtype.ext ?_
    show (_ / _ / ‖_ • v‖) • _ • v = v
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, smul_smul]
    convert one_smul ℝ v using 2
    have : 3 - ‖v‖ ≠ 0 := by linarith
    have : ‖v‖ - 1 ≠ 0 := by linarith
    have : ‖v‖ ≠ 0 := by linarith
    field_simp
    ring
  right_inv := fun ⟨v, hv⟩ => by
    have h : 0 < ‖v‖ := norm_pos_iff.2 fun h => hv (Finset.mem_singleton.2 h)
    have hc : 0 < (1 + 3 * ‖v‖) / (1 + ‖v‖) / ‖v‖ := by positivity
    refine Subtype.ext ?_
    show (_ / _ / ‖_ • v‖) • _ • v = v
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, smul_smul]
    convert one_smul ℝ v using 2
    field_simp
    ring
  continuous_toFun := by
    have hA : ∀ v : ring3, 3 - ‖(v.1)‖ ≠ 0 := fun v => by linarith [(mem_ring3.1 v.2).1]
    have hB : ∀ v : ring3, ‖(v.1)‖ ≠ 0 := fun v => by linarith [(mem_ring3.1 v.2).2]
    exact Continuous.subtype_mk (((Continuous.div (by fun_prop) (by fun_prop) hA).div
      (by fun_prop) hB).smul continuous_subtype_val) _
  continuous_invFun := by
    have hA : ∀ v : {v : EuclideanSpace ℝ (Fin 2) // v ∉ ({0} : Finset _)}, 1 + ‖v.1‖ ≠ 0 :=
      fun v => by linarith [norm_nonneg v.1]
    have hB : ∀ v : {v : EuclideanSpace ℝ (Fin 2) // v ∉ ({0} : Finset _)}, ‖v.1‖ ≠ 0 :=
      fun v => norm_ne_zero_iff.2 fun h => v.2 (Finset.mem_singleton.2 h)
    exact Continuous.subtype_mk (((Continuous.div (by fun_prop) (by fun_prop) hA).div
      (by fun_prop) hB).smul continuous_subtype_val) _

theorem isOfType_ring3 : Surface.IsOfType ring3 0 0 2 := by
  classical
  have h := Surface.isOfType_plane.compl_finset ({0} : Finset (EuclideanSpace ℝ (Fin 2)))
  rw [Finset.card_singleton] at h
  exact h.of_homeomorph ringHomeo.symm

/-- The inversion in the circle of radius `√3` carries what lies outside the annulus to a closed
disc less its centre. -/
def outerHomeo :
    {v : EuclideanSpace ℝ (Fin 2) | 3 ≤ ‖v‖} ≃ₜ
      ↥(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \ {0}) where
  toFun v := ⟨(3 / ‖v.1‖ ^ 2) • v.1, by
    have h : (3 : ℝ) ≤ ‖v.1‖ := v.2
    refine ⟨?_, fun h0 => ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [div_mul_eq_mul_div, div_le_one (by positivity)]
      nlinarith
    · simp only [mem_singleton_iff, smul_eq_zero, div_eq_zero_iff] at h0
      rcases h0 with (h0 | h0) | h0
      · norm_num at h0
      · simp at h0; rw [h0, norm_zero] at h; linarith
      · rw [h0, norm_zero] at h; linarith⟩
  invFun v := ⟨(3 / ‖v.1‖ ^ 2) • v.1, by
    have h1 : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.1 v.2.1
    have h : 0 < ‖v.1‖ := norm_pos_iff.2 v.2.2
    show 3 ≤ ‖_‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_mul_eq_mul_div,
      le_div_iff₀ (by positivity)]
    nlinarith⟩
  left_inv := fun ⟨v, (hv : 3 ≤ ‖v‖)⟩ => by
    refine Subtype.ext ?_
    show (3 / ‖(3 / ‖v‖ ^ 2) • v‖ ^ 2) • (3 / ‖v‖ ^ 2) • v = v
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), smul_smul]
    convert one_smul ℝ v using 2
    have : ‖v‖ ≠ 0 := by linarith
    field_simp
  right_inv := fun ⟨v, hv⟩ => by
    refine Subtype.ext ?_
    show (3 / ‖(3 / ‖v‖ ^ 2) • v‖ ^ 2) • (3 / ‖v‖ ^ 2) • v = v
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), smul_smul]
    convert one_smul ℝ v using 2
    have : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv.2
    field_simp
  continuous_toFun := by
    have hne : ∀ v : {v : EuclideanSpace ℝ (Fin 2) | 3 ≤ ‖v‖}, ‖v.1‖ ^ 2 ≠ 0 := fun v => by
      have h : (3 : ℝ) ≤ ‖v.1‖ := v.2
      positivity
    exact Continuous.subtype_mk
      ((Continuous.div (by fun_prop) (by fun_prop) hne).smul continuous_subtype_val) _
  continuous_invFun := by
    have hne : ∀ v : ↥(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \ {0}), ‖v.1‖ ^ 2 ≠ 0 :=
      fun v => pow_ne_zero 2 (norm_ne_zero_iff.2 v.2.2)
    exact Continuous.subtype_mk
      ((Continuous.div (by fun_prop) (by fun_prop) hne).smul continuous_subtype_val) _

end Annulus

open Annulus in
/-- **The fat graph of one annulus in the plane**, the sphere less one marked point, in either
orientation: its range is the round annulus, and the plaquette outside holds the marked point. -/
theorem exists_fatGraphEmbedding_annulus
    (o : Manifold.Orientation (𝓡 2) (EuclideanSpace ℝ (Fin 2))) :
    ∃ e : FatGraph (standardPattern 0 1) o, range e.toMap = ball 0 3 \ closedBall 0 1 ∧
      ∃ x ∈ (range e.toMap)ᶜ, ¬ IsCompact (connectedComponentIn (range e.toMap)ᶜ x) := by
  have : IsManifold (orthantCorners ∅) 1 (GluingPattern.Carrier.{0} annulusPattern) :=
    IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨Φ, hΦ⟩ := Surface.exists_diffeomorph_of_isOfType_punctured
    (Manifold.orientationOfAtlasEq (I := orthantCorners ∅)
      (GluingPattern.atlas_eq_proj.{0} annulusPattern)
      ((Manifold.Orientation.euclidean 2).toFun 0)) ((-o).restrictOpens ring3)
    (isOfType_ring3.of_homeomorph annulusHomeo.symm) isOfType_ring3
  have hval : ContMDiff (𝓡 2) (𝓡 2) ∞ (Subtype.val : ring3 → EuclideanSpace ℝ (Fin 2)) :=
    contMDiff_subtype_val
  let e : C(GluingPattern.Carrier.{0} annulusPattern, EuclideanSpace ℝ (Fin 2)) :=
    ⟨fun c => (Φ c : EuclideanSpace ℝ (Fin 2)), continuous_subtype_val.comp Φ.continuous⟩
  have hr : range e = ball 0 3 \ closedBall 0 1 := by
    refine (range_comp Subtype.val Φ).trans ?_
    rw [show range Φ = univ from Φ.toHomeomorph.surjective.range_eq, image_univ,
      Subtype.range_coe_subtype]
    rfl
  have hcompl : (range e)ᶜ = closedBall 0 1 ∪ {v | 3 ≤ ‖v‖} := by
    rw [hr]
    ext v
    simp only [mem_compl_iff, Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, mem_union,
      mem_ofPred_eq, not_and, not_not]
    exact ⟨fun h => (lt_or_ge ‖v‖ 3).imp h id, fun h h3 => h.resolve_right (not_le.2 h3)⟩
  -- the two plaquettes
  have hin : IsPreconnected (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (convex_closedBall 0 1).isPreconnected
  have hout : IsPreconnected {v : EuclideanSpace ℝ (Fin 2) | 3 ≤ ‖v‖} :=
    isPreconnected_norm_mem isPreconnected_Ici fun x (hx : 3 ≤ x) => show (0 : ℝ) < x by linarith
  have hdisj : Disjoint (ball (0 : EuclideanSpace ℝ (Fin 2)) 2) (closedBall 0 2)ᶜ :=
    Set.disjoint_left.2 fun v hv h => h (ball_subset_closedBall hv)
  have hcomp : ∀ v ∈ (range e)ᶜ,
      connectedComponentIn (range e)ᶜ v = closedBall 0 1 ∨
        connectedComponentIn (range e)ᶜ v = {v | 3 ≤ ‖v‖} := by
    intro v hv
    have hsub := connectedComponentIn_subset (range e)ᶜ v
    have hcov : connectedComponentIn (range e)ᶜ v ⊆
        ball 0 2 ∪ (closedBall 0 2)ᶜ := fun w hw => by
      rcases hcompl ▸ hsub hw with h | h
      · exact Or.inl (closedBall_subset_ball (by norm_num) h)
      · exact Or.inr fun h' => by
          have : (3 : ℝ) ≤ ‖w‖ := h
          linarith [mem_closedBall_zero_iff.1 h']
    have hmem := mem_connectedComponentIn hv
    rcases isPreconnected_connectedComponentIn.subset_or_subset isOpen_ball
      isClosed_closedBall.isOpen_compl hdisj hcov with h | h
    · refine Or.inl (Subset.antisymm (fun w hw => ?_) ?_)
      · rcases hcompl ▸ hsub hw with h' | h'
        · exact h'
        · have : (3 : ℝ) ≤ ‖w‖ := h'
          linarith [mem_ball_zero_iff.1 (h hw)]
      · refine hin.subset_connectedComponentIn ?_ (hcompl ▸ subset_union_left)
        rcases hcompl ▸ hv with h' | h'
        · exact h'
        · have : (3 : ℝ) ≤ ‖v‖ := h'
          linarith [mem_ball_zero_iff.1 (h hmem)]
    · refine Or.inr (Subset.antisymm (fun w hw => ?_) ?_)
      · rcases hcompl ▸ hsub hw with h' | h'
        · exact absurd (closedBall_subset_closedBall (by norm_num) h') (h hw)
        · exact h'
      · refine hout.subset_connectedComponentIn ?_ (hcompl ▸ subset_union_right)
        rcases hcompl ▸ hv with h' | h'
        · exact absurd (closedBall_subset_closedBall (by norm_num) h') (h hmem)
        · exact h'
  have hfat : IsFatGraphEmbedding o e := by
    refine ⟨ring3.2.isOpenEmbedding_subtypeVal.comp Φ.toHomeomorph.isOpenEmbedding,
      fun c => IsLocalDiffeomorphAt.comp (𝓡 2) _ (Φ.isLocalDiffeomorph c)
        (Manifold.isLocalDiffeomorph_subtype_val ring3 _), fun x => ?_, ?_, fun v hv => ?_⟩
    · exact Manifold.Orientation.PreservesAt.comp (f := ⇑Φ)
        (g := (Subtype.val : ring3 → EuclideanSpace ℝ (Fin 2)))
        ((-o).restrictOpens_preserves ring3 _) (hΦ x) (hval.mdifferentiable (by simp) _)
        (Φ.mdifferentiable (by simp) _)
    · rw [hr]
      exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3).of_isClosed_subset
        isClosed_closure (closure_minimal (fun w hw => ball_subset_closedBall hw.1)
          isClosed_closedBall)
    · rcases hcomp v hv with h | h <;> rw [h]
      · exact Or.inl ⟨Homeomorph.refl _⟩
      · exact Or.inr ⟨outerHomeo⟩
  refine ⟨⟨e, hfat⟩, hr, !₂[4, 0], ?_, fun hc => ?_⟩
  · show !₂[4, 0] ∈ (range e)ᶜ
    rw [hcompl]
    refine Or.inr ?_
    show (3 : ℝ) ≤ ‖_‖
    rw [EuclideanSpace.norm_eq, Real.le_sqrt (by norm_num) (by positivity)]
    simp [Fin.sum_univ_two]
    norm_num
  · change IsCompact (connectedComponentIn (range e)ᶜ _) at hc
    have hmem : (!₂[4, 0] : EuclideanSpace ℝ (Fin 2)) ∈ (range e)ᶜ := by
      rw [hcompl]
      refine Or.inr ?_
      show (3 : ℝ) ≤ ‖_‖
      rw [EuclideanSpace.norm_eq, Real.le_sqrt (by norm_num) (by positivity)]
      simp [Fin.sum_univ_two]
      norm_num
    rcases hcomp _ hmem with h | h
    · have h' := mem_connectedComponentIn hmem
      rw [h, mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_one] at h'
      simp [Fin.sum_univ_two] at h'
    · rw [h] at hc
      have := isCompact_iff_compactSpace.1 hc
      exact isEmpty_homeomorph_puncturedDisc.false outerHomeo

end FurtherTheory.FatGraph
