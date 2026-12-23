/-
The cusps of a group of isometries of the plane with finite area.
-/
import Canon.Lemmas.Kleinian.FiniteArea.Escape

/-!
# Cusps

A chart of a cusp of a discrete subgroup of `SL(2, ℝ)` puts the cusp at `∞` and makes its least
translation the unit one.  By the inequality of Shimizu the horodiscs above height `2` of two
charts are equal or disjoint, so in finite area there are finitely many cusps up to the group.

## Main definitions and results

* `Kleinian.FiniteArea.IsCuspChart`: charts of cusps.
* `Kleinian.FiniteArea.horodisc`: the horodisc of a chart.
* `Kleinian.FiniteArea.IsCuspChart.apply_one_zero_eq_zero`: horodiscs that meet have one centre.
* `Kleinian.FiniteArea.exists_isCuspChart_of_translation`: translations give charts.
* `Kleinian.FiniteArea.exists_finset_isCuspChart`: finitely many cusps.
-/

open Matrix Filter Topology UpperHalfPlane MeasureTheory Set
open scoped MatrixGroups ENNReal

noncomputable section

namespace Kleinian.FiniteArea

/-- The subgroup `Γ` in the coordinates `g`. -/
def inCoords (Γ : Subgroup SL(2, ℝ)) (g : SL(2, ℝ)) : Subgroup SL(2, ℝ) :=
  Γ.comap (MulAut.conj g).toMonoidHom

/-- Membership in the group in other coordinates. -/
theorem mem_inCoords {Γ : Subgroup SL(2, ℝ)} {g x : SL(2, ℝ)} :
    x ∈ inCoords Γ g ↔ g * x * g⁻¹ ∈ Γ :=
  Iff.rfl

instance (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] (g : SL(2, ℝ)) :
    DiscreteTopology (inCoords Γ g) :=
  discreteTopology_comap_conj Γ g

/-- Coordinates compose. -/
theorem inCoords_inCoords (Γ : Subgroup SL(2, ℝ)) (g h : SL(2, ℝ)) :
    inCoords (inCoords Γ g) h = inCoords Γ (g * h) := by
  ext x
  simp [mem_inCoords, mul_assoc]

/-- Elements of the group do not change the group. -/
theorem inCoords_mul_of_mem {Γ : Subgroup SL(2, ℝ)} {γ : SL(2, ℝ)} (hγ : γ ∈ Γ) (g : SL(2, ℝ)) :
    inCoords Γ (γ * g) = inCoords Γ g := by
  ext x
  rw [mem_inCoords, mem_inCoords, show γ * g * x * (γ * g)⁻¹ = γ * (g * x * g⁻¹) * γ⁻¹ by group,
    Γ.mul_mem_cancel_right (inv_mem hγ), Γ.mul_mem_cancel_left hγ]

/-- The unit translation, up to sign, belongs to the group and generates its translations. -/
structure HasUnitTranslation (Γ : Subgroup SL(2, ℝ)) : Prop where
  /-- The unit translation is there. -/
  mem : slTranslation 1 ∈ Γ ∨ -slTranslation 1 ∈ Γ
  /-- The translations are integral. -/
  integral : ∀ x ∈ Γ, x 1 0 = 0 → x 0 0 = x 1 1 → ∃ n : ℤ, x 0 1 = n

/-- A chart of a cusp of `Γ`: coordinates in which the unit translation, up to sign, generates
the translations of the group. -/
def IsCuspChart (Γ : Subgroup SL(2, ℝ)) (g : SL(2, ℝ)) : Prop :=
  HasUnitTranslation (inCoords Γ g)

/-- The horodisc of a chart: the points above height `2` in the chart. -/
def horodisc (g : SL(2, ℝ)) : Set ℍ :=
  {z | 2 < (g⁻¹ • z).im}

/-- Charts move with the group. -/
theorem IsCuspChart.mul_left {Γ : Subgroup SL(2, ℝ)} {g γ : SL(2, ℝ)} (h : IsCuspChart Γ g)
    (hγ : γ ∈ Γ) : IsCuspChart Γ (γ * g) := by
  rwa [IsCuspChart, inCoords_mul_of_mem hγ]

/-- The height of an image. -/
theorem im_smul_sl (g : SL(2, ℝ)) (z : ℍ) :
    (g • z).im = z.im / ((g 1 0 * z.re + g 1 1) ^ 2 + (g 1 0 * z.im) ^ 2) := by
  have h : (g • z).im = ((g : GL (Fin 2) ℝ) • z).im := rfl
  rw [h, UpperHalfPlane.im_smul_eq_div_normSq]
  simp [denom, Complex.normSq_apply]
  ring

/-- An upper triangular element with equal diagonal entries is a translation up to sign. -/
theorem sq_apply_zero_zero_of_translation {x : SL(2, ℝ)} (h10 : x 1 0 = 0)
    (hd : x 0 0 = x 1 1) : x 0 0 ^ 2 = 1 := by
  have h := det_eq_one x
  rw [h10, ← hd, mul_zero, sub_zero] at h
  rw [sq, h]

/-- The action of a translation up to sign. -/
theorem smul_of_translation {x : SL(2, ℝ)} (h10 : x 1 0 = 0) (hd : x 0 0 = x 1 1) (z : ℍ) :
    (x • z).re = z.re + x 0 1 * x 0 0 ∧ (x • z).im = z.im := by
  have hsq := sq_apply_zero_zero_of_translation h10 hd
  have hne : x 0 0 ≠ 0 := fun h => by simp [h] at hsq
  have e : ((x • z : ℍ) : ℂ) = z + (x 0 1 * x 0 0 : ℝ) := by
    rw [coe_specialLinearGroup_apply]
    simp [h10, ← hd]
    have : (x 0 0 : ℂ) ≠ 0 := by exact_mod_cast hne
    field_simp
    have hC : (x 0 0 : ℂ) ^ 2 = 1 := by exact_mod_cast hsq
    linear_combination (-(x 0 1 : ℂ)) * hC
  exact ⟨by simpa using congrArg Complex.re e, by simpa using congrArg Complex.im e⟩

/-- The entries of a translation. -/
theorem val_slTranslation (b : ℝ) : (slTranslation b).val = !![1, b; 0, 1] :=
  rfl

namespace HasUnitTranslation

variable {Γ : Subgroup SL(2, ℝ)}

/-- The group contains a unit translation up to sign. -/
theorem exists_mem (h : HasUnitTranslation Γ) :
    ∃ t ∈ Γ, t 1 0 = 0 ∧ t 0 0 = t 1 1 ∧ (t 0 1 = 1 ∨ t 0 1 = -1) := by
  rcases h.mem with h | h
  · exact ⟨_, h, by simp [val_slTranslation], by simp [val_slTranslation], by simp [val_slTranslation]⟩
  · exact ⟨_, h, by simp [val_slTranslation], by simp [val_slTranslation],
      by simp [val_slTranslation]⟩

/-- The translation by two is there. -/
theorem two_mem (h : HasUnitTranslation Γ) : slTranslation 2 ∈ Γ := by
  have e : slTranslation 1 * slTranslation 1 = slTranslation 2 := by
    refine sl_ext ?_ ?_ ?_ ?_ <;> simp [val_slTranslation]; norm_num
  rcases h.mem with hm | hm
  · exact e ▸ mul_mem hm hm
  · have := mul_mem hm hm
    rwa [neg_mul_neg, e] at this

/-- The coordinate change `x` takes the least translation to an integral one. -/
theorem exists_int_sq_apply_zero_zero (h : HasUnitTranslation Γ) {Γ' : Subgroup SL(2, ℝ)}
    (h' : HasUnitTranslation Γ') {x : SL(2, ℝ)} (hc : x 1 0 = 0)
    (hmap : ∀ t ∈ Γ', x * t * x⁻¹ ∈ Γ) : ∃ n : ℤ, x 0 0 ^ 2 = n := by
  obtain ⟨t, ht, t10, td, t01⟩ := h'.exists_mem
  obtain ⟨n, hn⟩ := h.integral _ (hmap t ht)
    (by simp [Matrix.adjugate_fin_two, Matrix.mul_apply, hc, t10])
    (by
      simp [Matrix.adjugate_fin_two, Matrix.mul_apply, hc, t10, ← td]
      ring)
  simp [Matrix.adjugate_fin_two, Matrix.mul_apply, hc, t10, ← td] at hn
  rcases t01 with e | e <;> rw [e] at hn
  · exact ⟨n, by linear_combination hn⟩
  · refine ⟨-n, ?_⟩
    push_cast
    linear_combination -hn

/-- Coordinate changes fixing `∞` between charts are isometries of the boundary. -/
theorem sq_apply_zero_zero_eq_one (h : HasUnitTranslation Γ) {x : SL(2, ℝ)}
    (h' : HasUnitTranslation (inCoords Γ x)) (hc : x 1 0 = 0) :
    x 0 0 ^ 2 = 1 ∧ x 0 0 = x 1 1 := by
  obtain ⟨n, hn⟩ := h.exists_int_sq_apply_zero_zero h' hc fun t ht => mem_inCoords.1 ht
  obtain ⟨m, hm⟩ := h'.exists_int_sq_apply_zero_zero h (x := x⁻¹)
    (by simp [Matrix.adjugate_fin_two, hc]) fun t ht => by
      rw [mem_inCoords]; simpa [mul_assoc] using ht
  rw [show x⁻¹ 0 0 = x 1 1 by simp [Matrix.adjugate_fin_two]] at hm
  have hdet := det_eq_one x
  rw [hc, mul_zero, sub_zero] at hdet
  have hnm : n * m = 1 := by
    have : (n : ℝ) * m = 1 := by rw [← hn, ← hm, ← mul_pow, hdet, one_pow]
    exact_mod_cast this
  have hn0 : (0 : ℤ) ≤ n := by exact_mod_cast hn ▸ sq_nonneg (x 0 0)
  have hn1 : n = 1 := Int.eq_one_of_mul_eq_one_right hn0 hnm
  have hsq : x 0 0 ^ 2 = 1 := by rw [hn, hn1, Int.cast_one]
  exact ⟨hsq, by linear_combination x 1 1 * hsq - x 0 0 * hdet⟩

/-- Elements fixing `∞` are translations up to sign. -/
theorem apply_zero_zero_eq (h : HasUnitTranslation Γ) {x : SL(2, ℝ)} (hx : x ∈ Γ)
    (hc : x 1 0 = 0) : x 0 0 = x 1 1 := by
  refine (h.sq_apply_zero_zero_eq_one (x := x) ?_ hc).2
  rwa [show inCoords Γ x = Γ by rw [← mul_one x, inCoords_mul_of_mem hx]; ext y; simp [mem_inCoords]]

/-- **Horodiscs that meet have one centre**, in one of the charts. -/
theorem apply_one_zero_eq_zero [DiscreteTopology Γ] (h : HasUnitTranslation Γ) {x : SL(2, ℝ)}
    (h' : HasUnitTranslation (inCoords Γ x)) {z : ℍ} (hz : 2 < z.im) (hxz : 2 < (x • z).im) :
    x 1 0 = 0 := by
  by_contra hc
  have hA : (slTranslation 2) 1 0 = 0 := by simp [val_slTranslation]
  have hy : (x * slTranslation 2 * x⁻¹) 1 0 = -2 * x 1 0 ^ 2 := by
    simp [val_slTranslation, Matrix.adjugate_fin_two, Matrix.mul_apply]
    ring
  have hS := Gluing.one_le_abs_mul_apply_one_zero h.two_mem (mem_inCoords.1 h'.two_mem) hA
    (by simp [val_slTranslation]; norm_num) (by simp [val_slTranslation]) (by rw [hy]; simpa using hc)
  rw [hy, show (slTranslation 2) 0 1 = 2 by simp [val_slTranslation],
    show 2 * (-2 * x 1 0 ^ 2) = -(4 * x 1 0 ^ 2) by ring, abs_neg,
    abs_of_nonneg (by positivity)] at hS
  have hy0 := z.im_pos
  rw [im_smul_sl, lt_div_iff₀ (by positivity)] at hxz
  nlinarith [sq_nonneg (x 1 0 * z.re + x 1 1), mul_le_mul_of_nonneg_right hS (sq_nonneg z.im)]

end HasUnitTranslation

variable {Γ : Subgroup SL(2, ℝ)}

/-- Charts with meeting horodiscs have one centre. -/
theorem IsCuspChart.apply_one_zero_eq_zero [DiscreteTopology Γ] {g h : SL(2, ℝ)}
    (hg : IsCuspChart Γ g) (hh : IsCuspChart Γ h) {z : ℍ} (hzg : z ∈ horodisc g)
    (hzh : z ∈ horodisc h) : (g⁻¹ * h) 1 0 = 0 := by
  refine HasUnitTranslation.apply_one_zero_eq_zero hg ?_ (z := h⁻¹ • z) hzh ?_
  · rwa [inCoords_inCoords, mul_inv_cancel_left]
  · rwa [← mul_smul, mul_assoc, mul_inv_cancel, mul_one]

/-- Charts with one centre have one horodisc. -/
theorem IsCuspChart.horodisc_eq {g h : SL(2, ℝ)} (hg : IsCuspChart Γ g) (hh : IsCuspChart Γ h)
    (hc : (g⁻¹ * h) 1 0 = 0) : horodisc g = horodisc h := by
  have h' : HasUnitTranslation (inCoords (inCoords Γ g) (g⁻¹ * h)) := by
    rwa [inCoords_inCoords, mul_inv_cancel_left]
  obtain ⟨-, hd⟩ := HasUnitTranslation.sq_apply_zero_zero_eq_one hg h' hc
  ext z
  have e := (smul_of_translation hc hd (h⁻¹ • z)).2
  rw [← mul_smul, mul_assoc, mul_inv_cancel, mul_one] at e
  rw [horodisc, horodisc, mem_ofPred_eq, mem_ofPred_eq, e]

/-- **A translation gives a chart of a cusp**: one fixing `∞`. -/
theorem exists_isCuspChart_of_translation (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    {t : SL(2, ℝ)} (ht : t ∈ Γ) (h10 : t 1 0 = 0) (hd : t 0 0 = t 1 1) (h01 : t 0 1 ≠ 0) :
    ∃ a : ℝ, ∃ ha : a ≠ 0, IsCuspChart Γ (slDilation a ha) := by
  classical
  let A : AddSubgroup ℝ :=
    { carrier := {b | ∃ x ∈ Γ, x 1 0 = 0 ∧ x 0 0 = x 1 1 ∧ x 0 1 = b * x 0 0}
      zero_mem' := ⟨1, one_mem _, by simp, by simp, by simp⟩
      add_mem' := by
        rintro b c ⟨x, hx, x10, xd, x01⟩ ⟨y, hy, y10, yd, y01⟩
        refine ⟨x * y, mul_mem hx hy, ?_, ?_, ?_⟩
        · simp [Matrix.mul_apply, x10, y10]
        · simp [Matrix.mul_apply, x10, y10, ← xd, ← yd]
        · simp [Matrix.mul_apply, y10, ← yd, x01, y01]
          ring
      neg_mem' := by
        rintro b ⟨x, hx, x10, xd, x01⟩
        exact ⟨x⁻¹, inv_mem hx, by simp [Matrix.adjugate_fin_two, x10],
          by simp [Matrix.adjugate_fin_two, xd],
          by simp [Matrix.adjugate_fin_two, x01, ← xd]⟩ }
  have hfin : ∀ R : ℝ, {b | b ∈ A ∧ |b| ≤ R}.Finite := by
    intro R
    refine ((Gluing.finite_setOf_dist_le Γ I (1 + R ^ 2 / 2)).image
      fun x : SL(2, ℝ) => x 0 1 * x 0 0).subset ?_
    rintro b ⟨⟨x, hx, x10, xd, x01⟩, hb⟩
    have hsq := sq_apply_zero_zero_of_translation x10 xd
    refine ⟨x, ⟨hx, ?_⟩, by linear_combination x 0 0 * x01 + b * hsq⟩
    have e := cosh_dist_smul_I x
    rw [x10, ← xd, x01, mul_pow, hsq] at e
    have hb2 := sq_le_sq' (abs_le.1 hb).1 (abs_le.1 hb).2
    have hlin : dist I (x • I) ≤ Real.cosh (dist I (x • I)) :=
      (Real.self_le_sinh_iff.2 dist_nonneg).trans (Real.sinh_lt_cosh _).le
    linarith
  have hsq := sq_apply_zero_zero_of_translation h10 hd
  have ht0 : t 0 0 ≠ 0 := fun h => by simp [h] at hsq
  have hmem : |t 0 1 * t 0 0| ∈ A := by
    have h : t 0 1 * t 0 0 ∈ A := ⟨t, ht, h10, hd, by linear_combination (-(t 0 1)) * hsq⟩
    rcases abs_choice (t 0 1 * t 0 0) with e | e <;> rw [e]
    exacts [h, A.neg_mem h]
  have hne : ({b | b ∈ A ∧ |b| ≤ |t 0 1 * t 0 0|} ∩ Ioi 0).Nonempty :=
    ⟨_, ⟨hmem, (abs_abs _).le⟩, abs_pos.2 (mul_ne_zero h01 ht0)⟩
  obtain ⟨b, ⟨⟨hbA, hbT⟩, hb0⟩, hbmin⟩ :=
    ((hfin _).inter_of_left (Ioi 0)).exists_minimalFor id _ hne
  have hleast : IsLeast {g : ℝ | g ∈ A ∧ 0 < g} b := by
    refine ⟨⟨hbA, hb0⟩, fun c ⟨hcA, hc0⟩ => ?_⟩
    by_contra hlt
    have hcb := not_le.1 hlt
    refine hlt (hbmin (j := c) ⟨⟨hcA, ?_⟩, hc0⟩ hcb.le)
    rw [abs_of_pos (mem_Ioi.1 hb0)] at hbT
    rw [abs_of_pos hc0]
    linarith
  have hcyc := AddSubgroup.cyclic_of_min hleast
  have ha : Real.sqrt b ≠ 0 := (Real.sqrt_pos.2 (mem_Ioi.1 hb0)).ne'
  have hbb : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt (mem_Ioi.1 hb0).le
  set g := slDilation (Real.sqrt b) ha with hg
  have hgval : g.val = !![Real.sqrt b, 0; 0, (Real.sqrt b)⁻¹] := rfl
  have hconj : ∀ x : SL(2, ℝ), (g * x * g⁻¹) 0 0 = x 0 0 ∧ (g * x * g⁻¹) 0 1 = b * x 0 1 ∧
      (g * x * g⁻¹) 1 0 = x 1 0 / b ∧ (g * x * g⁻¹) 1 1 = x 1 1 := fun x => by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [hgval, Matrix.adjugate_fin_two, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_two] <;>
      field_simp
    · linear_combination x 0 1 * hbb
    · rw [eq_div_iff (mem_Ioi.1 hb0).ne']
      linear_combination (-(x 1 0)) * hbb
  refine ⟨_, ha, ⟨?_, fun x hx x10 xd => ?_⟩⟩
  · obtain ⟨x, hx, x10, xd, x01⟩ := hbA
    have e : ∀ s : SL(2, ℝ), s 0 0 = x 0 0 → s 0 1 = x 0 0 → s 1 0 = 0 → s 1 1 = x 0 0 →
        g * s * g⁻¹ = x := fun s s00 s01 s10 s11 => by
      obtain ⟨a00, a01, a10, a11⟩ := hconj s
      refine sl_ext (a00.trans s00) (by rw [a01, s01, x01]) (by rw [a10, s10, zero_div, x10])
        (by rw [a11, s11, xd])
    rcases sq_eq_one_iff.1 (sq_apply_zero_zero_of_translation x10 xd) with h | h
    · refine Or.inl ?_
      rw [mem_inCoords, e] <;> first | exact hx | simp [val_slTranslation, h]
    · refine Or.inr ?_
      rw [mem_inCoords, e] <;> first | exact hx | simp [val_slTranslation, h]
  · obtain ⟨a00, a01, a10, a11⟩ := hconj x
    have hs := sq_apply_zero_zero_of_translation x10 xd
    have hA : b * x 0 1 * x 0 0 ∈ A :=
      ⟨g * x * g⁻¹, hx, by rw [a10, x10, zero_div], by rw [a00, a11, xd],
        by rw [a01, a00]; linear_combination (-(b * x 0 1)) * hs⟩
    rw [hcyc, AddSubgroup.mem_closure_singleton] at hA
    obtain ⟨n, hn⟩ := hA
    rw [zsmul_eq_mul] at hn
    have hx01 : x 0 1 * x 0 0 = n := mul_left_cancel₀ (mem_Ioi.1 hb0).ne' (by linear_combination -hn)
    rcases sq_eq_one_iff.1 hs with h | h
    · exact ⟨n, by rw [← hx01, h, mul_one]⟩
    · exact ⟨-n, by push_cast; rw [← hx01, h]; ring⟩

/-- **Finitely many cusps** up to the group. -/
theorem exists_finset_isCuspChart (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] {D : Set ℍ}
    (hD : MeasurableSet D) (hfin : volume D ≠ ⊤) (hmeet : ∀ z, ∃ γ ∈ Γ, γ • z ∈ D) :
    ∃ T : Finset SL(2, ℝ), (∀ g ∈ T, IsCuspChart Γ g) ∧
      ∀ h, IsCuspChart Γ h → ∃ g ∈ T, ∃ γ ∈ Γ, ((γ * g)⁻¹ * h) 1 0 = 0 := by
  classical
  by_contra hcon
  have := Gluing.countable_subgroup_of_discrete Γ
  have hT : ∀ n : ℕ, ∃ T : Finset SL(2, ℝ), T.card = n ∧ (∀ g ∈ T, IsCuspChart Γ g) ∧
      ∀ g ∈ T, ∀ h ∈ T, g ≠ h → ∀ γ ∈ Γ, ((γ * g)⁻¹ * h) 1 0 ≠ 0 := by
    intro n
    induction n with
    | zero => exact ⟨∅, by simp⟩
    | succ n ih =>
      obtain ⟨T, hcard, hch, hsep⟩ := ih
      obtain ⟨h, hh, hnew⟩ : ∃ h, IsCuspChart Γ h ∧ ∀ g ∈ T, ∀ γ ∈ Γ,
          ((γ * g)⁻¹ * h) 1 0 ≠ 0 := by
        by_contra hall
        refine hcon ⟨T, hch, fun h hh => ?_⟩
        by_contra hno
        exact hall ⟨h, hh, fun g hg γ hγ he => hno ⟨g, hg, γ, hγ, he⟩⟩
      have hnot : h ∉ T := fun hm => hnew h hm 1 (one_mem _) (by simp)
      refine ⟨insert h T, by rw [Finset.card_insert_of_notMem hnot, hcard],
        (Finset.forall_mem_insert _ _ _).2 ⟨hh, hch⟩, ?_⟩
      intro a ha b hb hab γ hγ
      rcases Finset.mem_insert.1 ha with rfl | ha' <;> rcases Finset.mem_insert.1 hb with rfl | hb'
      · exact absurd rfl hab
      · intro he
        refine hnew b hb' γ⁻¹ (inv_mem hγ) ?_
        have e : ∀ u : SL(2, ℝ), u⁻¹ 1 0 = -u 1 0 := fun u => by
          simp [Matrix.adjugate_fin_two]
        rw [show (γ⁻¹ * b)⁻¹ * a = ((γ * a)⁻¹ * b)⁻¹ by group, e, he, neg_zero]
      · exact hnew a ha' γ hγ
      · exact hsep a ha' b hb' hab γ hγ
  set S₀ : Set ℍ := {z | 0 < z.re ∧ z.re < 1 ∧ 2 < z.im} with hS₀
  have hopen : IsOpen S₀ := by
    refine (isOpen_lt continuous_const UpperHalfPlane.continuous_re).inter
      ((isOpen_lt UpperHalfPlane.continuous_re continuous_const).inter
        (isOpen_lt continuous_const UpperHalfPlane.continuous_im))
  have hv : 0 < volume S₀ := by
    obtain ⟨r, hr, hr'⟩ := Metric.isOpen_iff.1 hopen ⟨⟨1 / 2, 3⟩, by norm_num⟩
      ⟨by norm_num, by norm_num, by norm_num⟩
    exact (Gluing.volume_ball_pos _ hr).trans_le (measure_mono hr')
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt hv.ne' (ENNReal.mul_ne_top (by norm_num) hfin :
    (2 : ℕ) * volume D ≠ ⊤)
  obtain ⟨T, hcard, hch, hsep⟩ := hT N
  have hvol : ∀ g : SL(2, ℝ), volume ((g⁻¹ • ·) ⁻¹' S₀) = volume S₀ := fun g =>
    SMulInvariantMeasure.measure_preimage_smul ((g⁻¹ : SL(2, ℝ)) : GL (Fin 2) ℝ) hopen.measurableSet
  have hsum := sum_measure_le_mul (G := Γ) (μ := (volume : Measure ℍ)) hD
    (fun z => by obtain ⟨γ, hγ, h⟩ := hmeet z; exact ⟨⟨γ, hγ⟩, h⟩) (T := T)
    (S := fun g => (g⁻¹ • ·) ⁻¹' S₀)
    (fun g _ => (hopen.preimage (continuous_const_smul _)).measurableSet) (k := 2)
    (fun g hg => ⟨({1, -1} : Finset SL(2, ℝ)).subtype (· ∈ Γ), ?_, fun γ x hx hγx => ?_⟩)
    (fun g hg h hh γ x hx hγx => ?_)
  · simp only [hvol, Finset.sum_const, hcard, nsmul_eq_mul] at hsum
    exact absurd hsum (not_le.2 hN)
  · rw [Finset.card_subtype]
    exact (Finset.card_filter_le _ _).trans Finset.card_le_two
  · set y : SL(2, ℝ) := g⁻¹ * γ * g with hy
    have hym : y ∈ inCoords Γ g := by simp [mem_inCoords, hy, mul_assoc, γ.2]
    have e : y • (g⁻¹ • x) = g⁻¹ • ((γ : SL(2, ℝ)) • x) := by
      rw [hy, ← mul_smul, mul_assoc, mul_inv_cancel, mul_one, mul_smul]
    have hg' := hch g hg
    obtain ⟨hx1, hx2, hx3⟩ := hx
    obtain ⟨hy1, hy2, hy3⟩ : y • (g⁻¹ • x) ∈ S₀ := by rw [e]; exact hγx
    have hc := HasUnitTranslation.apply_one_zero_eq_zero hg' (x := y)
      (by rwa [inCoords_inCoords, show g * y = (γ : SL(2, ℝ)) * g by simp [hy, mul_assoc],
        inCoords_mul_of_mem γ.2]) hx3 hy3
    have hd := HasUnitTranslation.apply_zero_zero_eq hg' hym hc
    have hsq := sq_apply_zero_zero_of_translation hc hd
    obtain ⟨n, hn⟩ := hg'.integral y hym hc hd
    rw [(smul_of_translation hc hd _).1] at hy1 hy2
    have hn0 : n = 0 := by
      have h1 : |y 0 1 * y 0 0| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
      rw [abs_mul, show |y 0 0| = 1 by rcases sq_eq_one_iff.1 hsq with h | h <;> simp [h], mul_one, hn]
        at h1
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
    rw [hn0, Int.cast_zero] at hn
    rw [Finset.mem_subtype, Finset.mem_insert, Finset.mem_singleton]
    have hγ : (γ : SL(2, ℝ)) = g * y * g⁻¹ := by simp [hy, mul_assoc]
    rcases sq_eq_one_iff.1 hsq with h | h
    · left
      rw [hγ, show y = 1 from sl_ext (by simpa using h) (by simpa using hn) (by simpa using hc)
        (by simpa using hd.symm.trans h)]
      group
    · right
      rw [hγ, show y = -1 from sl_ext (by simpa using h) (by simpa using hn) (by simpa using hc)
        (by simpa using hd.symm.trans h)]
      simp
  · by_contra hne
    refine hsep g hg h hh hne γ γ.2 (((hch g hg).mul_left γ.2).apply_one_zero_eq_zero (hch h hh)
      (z := (γ : SL(2, ℝ)) • x) ?_ hγx.2.2)
    simpa [horodisc, mul_smul] using hx.2.2

end Kleinian.FiniteArea
