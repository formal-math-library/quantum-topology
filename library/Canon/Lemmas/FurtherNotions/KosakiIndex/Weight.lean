/-
The inverse of a conditional expectation, by contractive rows.
-/
import Canon.Lemmas.FurtherNotions.KosakiIndex.Form
import Canon.Lemmas.FurtherNotions.KosakiIndex.Gram
import Canon.Lemmas.VonNeumann.Functional
import Canon.FurtherNotions.KosakiIndex

/-!
# The inverse of a conditional expectation

For a conditional expectation `E` of `M` onto `N` and a positive element `x` of the commutant of
`N` let `E⁻¹ x` be the supremum of the operators `∑ bᵢ x bᵢ⋆` over all finite families `b` in `M`
with a Gram matrix `(E (bᵢ⋆ bⱼ)) ≤ 1`.  The family of these sums is directed up to factors `t < 1`,
hence `E⁻¹` is a normal operator-valued weight of the commutant of `N` to that of `M`.

## Main results

* `FurtherNotions.kosakiIndex.inverseWeight M E`: the weight.
* `FurtherNotions.kosakiIndex.inverseWeight_add_inverseWeight`: sums of values are suprema over one
  family.
* `FurtherNotions.kosakiIndex.isExtendedPositive_inverseWeight`,
  `FurtherNotions.kosakiIndex.isNormalWeight_inverseWeight`,
  `FurtherNotions.kosakiIndex.inverseWeight_conj`: the laws of an operator-valued weight.
-/

open scoped InnerProductSpace ENNReal NNReal
open Filter Topology VonNeumannAlgebra

noncomputable section

namespace FurtherNotions.kosakiIndex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {E : (H →L[ℂ] H) → (H →L[ℂ] H)}
  {ι κ : Type*} [Fintype ι] [Fintype κ]

namespace IsNormalWeight

variable {φ : (H →L[ℂ] H) → ℝ≥0∞} (hφ : IsNormalWeight M φ)
include hφ

/-- A weight is additive. -/
theorem map_add {x y : H →L[ℂ] H} (hx : x ∈ M) (hy : y ∈ M) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) :
    φ (x + y) = φ x + φ y := hφ.1 x hx y hy hx0 hy0

/-- A weight is positively homogeneous. -/
theorem map_smul (r : ℝ≥0) {x : H →L[ℂ] H} (hx : x ∈ M) (hx0 : 0 ≤ x) :
    φ ((r : ℂ) • x) = r * φ x := hφ.2.1 r x hx hx0

/-- A normal weight preserves suprema. -/
theorem map_isLUB {s : Set (H →L[ℂ] H)} (hs : s ⊆ M) (h0 : ∀ x ∈ s, 0 ≤ x) (hne : s.Nonempty)
    (hdir : DirectedOn (· ≤ ·) s) {x : H →L[ℂ] H} (hx : IsLUB s x) : φ x = ⨆ y ∈ s, φ y :=
  hφ.2.2 s hs h0 hne hdir x hx

end IsNormalWeight

/-- A sum of squares is its own absolute value. -/
private theorem norm_sum_sq (f : ι → ℝ) : ‖∑ i, ((f i ^ 2 : ℝ) : ℂ)‖ = ∑ i, f i ^ 2 := by
  rw [← Complex.ofReal_sum, Complex.norm_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)]

/-- Two contractive rows are dominated by a third one, up to a factor `t < 1`. -/
theorem exists_mul_rowForm_le (hE : Subfactor.IsExpectation N M E) {b : ι → H →L[ℂ] H}
    {c : κ → H →L[ℂ] H} (hb : IsContractiveRow M E b) (hc : IsContractiveRow M E c) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : t < 1) : ∃ d : ι ⊕ κ → H →L[ℂ] H, IsContractiveRow M E d ∧
      ∀ x ∈ N.commutant, 0 ≤ x → ∀ ζ, t * rowForm b x ζ ≤ rowForm d x ζ ∧
        t * rowForm c x ζ ≤ rowForm d x ζ := by
  obtain ⟨d, hd, h⟩ := exists_isContractiveRow hE (x := Sum.elim b c)
    (fun i => i.casesOn hb.mem hc.mem) (sub_pos.2 ht)
  refine ⟨d, hd, fun x hxN hx ζ => ?_⟩
  set s := CFC.sqrt x
  have hs : star s = s := (CFC.sqrt_nonneg x).isSelfAdjoint
  have hsN : s ∈ N.commutant := sqrt_mem _ hxN
  have hss : star s * s = x := by rw [hs]; exact CFC.sqrt_mul_sqrt_self x hx
  rw [← hss, rowForm_star_mul_self, rowForm_star_mul_self, rowForm_star_mul_self]
  -- the inequality for a family `w` with these properties
  have key : ∀ (w : ι ⊕ κ → H) (W : ℝ), ∑ i, ‖w i‖ ^ 2 = W →
      ‖∑ i, ⟪ζ, Sum.elim b c i (s (w i))⟫_ℂ‖ = W →
      (∑ i, ∑ j, ⟪w i, E (star (Sum.elim b c i) * Sum.elim b c j) (w j)⟫_ℂ).re ≤ W →
      t * W ≤ ∑ j, ‖s (star (d j) ζ)‖ ^ 2 := by
    intro w W h1 h2 h3
    have h4 := h s hsN ζ w
    rw [h2, h1, hs] at h4
    have hW : 0 ≤ W := h1 ▸ Finset.sum_nonneg fun i _ => sq_nonneg _
    have hR : 0 ≤ ∑ j, ‖s (star (d j) ζ)‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    rcases hW.eq_or_lt with h0 | h0
    · rwa [← h0, mul_zero]
    · have h5 : W ≤ (∑ j, ‖s (star (d j) ζ)‖ ^ 2) * (2 - t) := by
        refine le_of_mul_le_mul_right ?_ h0
        nlinarith
      nlinarith [sq_nonneg (1 - t)]
  have hnorm : ∀ u : H →L[ℂ] H, ⟪ζ, u (s (s (star u ζ)))⟫_ℂ = ((‖s (star u ζ)‖ ^ 2 : ℝ) : ℂ) := by
    intro u
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint, hs,
      inner_self_eq_norm_sq_to_K]
    norm_cast
  constructor
  · refine key (Sum.elim (fun i => s (star (b i) ζ)) 0) _ (by simp) ?_ ?_
    · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, map_zero,
        inner_zero_right, Finset.sum_const_zero, add_zero, hnorm]
      exact norm_sum_sq _
    · simpa using hb.le fun i => s (star (b i) ζ)
  · refine key (Sum.elim 0 fun i => s (star (c i) ζ)) _ (by simp) ?_ ?_
    · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, map_zero,
        inner_zero_right, Finset.sum_const_zero, zero_add, hnorm]
      exact norm_sum_sq _
    · simpa using hc.le fun i => s (star (c i) ζ)

/-- The contractive rows in `M`. -/
abbrev ContractiveRow (M : VonNeumannAlgebra H) (E : (H →L[ℂ] H) → (H →L[ℂ] H)) : Type _ :=
  Σ n : ℕ, {b : Fin n → H →L[ℂ] H // IsContractiveRow M E b}

/-- The empty row. -/
instance : Nonempty (ContractiveRow M E) := ⟨⟨0, Fin.elim0, fun i => i.elim0, by simp⟩⟩

/-- The supremum of the forms of `∑ bᵢ x bᵢ⋆` over the contractive rows `b` in `M`. -/
def inverseWeight (M : VonNeumannAlgebra H) (E : (H →L[ℂ] H) → (H →L[ℂ] H)) (x : H →L[ℂ] H)
    (ζ : H) : ℝ≥0∞ :=
  ⨆ b : ContractiveRow M E, ENNReal.ofReal (rowForm b.2.1 x ζ)

/-- A contractive row may be indexed by every finite type. -/
theorem IsContractiveRow.comp_equiv {b : ι → H →L[ℂ] H} (hb : IsContractiveRow M E b)
    (e : κ ≃ ι) : IsContractiveRow M E (b ∘ e) where
  mem i := hb.mem (e i)
  le v := by
    have h := hb.le (v ∘ e.symm)
    rw [← e.sum_comp (fun i => ∑ j, _), ← e.sum_comp (fun i => ‖_‖ ^ 2)] at h
    simp only [← e.sum_comp (fun j => ⟪(v ∘ e.symm) (e _), E (star (b (e _)) * b j) _⟫_ℂ)] at h
    simpa using h

/-- A contractive row over a finite type as one of the rows of the supremum. -/
theorem IsContractiveRow.exists_rowForm_eq {b : ι → H →L[ℂ] H} (hb : IsContractiveRow M E b) :
    ∃ c : ContractiveRow M E, ∀ x ζ, rowForm b x ζ = rowForm c.2.1 x ζ := by
  have e := (Fintype.equivFin ι).symm
  exact ⟨⟨_, b ∘ e, hb.comp_equiv e⟩, fun x ζ => (e.sum_comp _).symm⟩

/-- Every contractive row bounds the inverse from below. -/
theorem IsContractiveRow.ofReal_rowForm_le {b : ι → H →L[ℂ] H} (hb : IsContractiveRow M E b)
    (x : H →L[ℂ] H) (ζ : H) : ENNReal.ofReal (rowForm b x ζ) ≤ inverseWeight M E x ζ := by
  obtain ⟨c, hc⟩ := hb.exists_rowForm_eq
  rw [hc]
  exact le_iSup (fun b : ContractiveRow M E => ENNReal.ofReal (rowForm b.2.1 x ζ)) c

/-- Sums of two values are suprema over one family of rows. -/
theorem inverseWeight_add_inverseWeight (hE : Subfactor.IsExpectation N M E) {x y : H →L[ℂ] H}
    (hxN : x ∈ N.commutant) (hx : 0 ≤ x) (hyN : y ∈ N.commutant) (hy : 0 ≤ y) (ζ η : H) :
    inverseWeight M E x ζ + inverseWeight M E y η =
      ⨆ b : ContractiveRow M E, ENNReal.ofReal (rowForm b.2.1 x ζ + rowForm b.2.1 y η) := by
  refine le_antisymm (ENNReal.iSup_add_iSup_le fun b c => ?_) (iSup_le fun b => ?_)
  · refine ENNReal.le_of_forall_lt_one_mul_le fun t ht => ?_
    lift t to ℝ≥0 using ht.ne_top
    obtain ⟨d, hd, h⟩ := exists_mul_rowForm_le hE b.2.2 c.2.2 t.2 (by exact_mod_cast ht)
    obtain ⟨d', hd'⟩ := hd.exists_rowForm_eq
    refine le_iSup_of_le d' ?_
    rw [← ENNReal.ofReal_add (rowForm_nonneg _ hx _) (rowForm_nonneg _ hy _),
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul t.coe_nonneg, mul_add, ← hd', ← hd']
    exact ENNReal.ofReal_le_ofReal (add_le_add (h x hxN hx ζ).1 (h y hyN hy η).2)
  · rw [ENNReal.ofReal_add (rowForm_nonneg _ hx _) (rowForm_nonneg _ hy _)]
    exact add_le_add (le_iSup (fun b : ContractiveRow M E => ENNReal.ofReal (rowForm b.2.1 x ζ)) b)
      (le_iSup (fun b : ContractiveRow M E => ENNReal.ofReal (rowForm b.2.1 y η)) b)

/-- The number of a row is a normal weight. -/
theorem isNormalWeight_rowForm (P : VonNeumannAlgebra H) (b : ι → H →L[ℂ] H) (ζ : H) :
    IsNormalWeight P fun x => ENNReal.ofReal (rowForm b x ζ) :=
  ⟨fun _ _ _ _ hx hy => ofReal_rowForm_add b hx hy ζ, fun r x _ _ => ofReal_rowForm_smul b r x ζ,
    fun _ _ _ hne hdir _ hx => ofReal_rowForm_eq_iSup b hne hdir hx ζ⟩

/-- **The inverse is a normal weight** at every vector. -/
theorem isNormalWeight_inverseWeight (hE : Subfactor.IsExpectation N M E) (ζ : H) :
    IsNormalWeight N.commutant fun x => inverseWeight M E x ζ := by
  refine ⟨fun x hxN y hyN hx hy => ?_, fun r x hxN hx => ?_,
    fun s hs hpos hne hdir x hx => ?_⟩ <;> beta_reduce
  · rw [inverseWeight_add_inverseWeight hE hxN hx hyN hy]
    simp only [← rowForm_add]
    rfl
  · simp only [inverseWeight, ENNReal.mul_iSup]
    exact iSup_congr fun b => (isNormalWeight_rowForm N.commutant b.2.1 ζ).map_smul r hxN hx
  · simp only [inverseWeight]
    rw [iSup_congr fun b : ContractiveRow M E =>
      (isNormalWeight_rowForm N.commutant b.2.1 ζ).map_isLUB hs hpos hne hdir hx]
    rw [iSup_comm]
    exact iSup_congr fun y => iSup_comm

/-- **The inverse is a bimodule map** over the commutant of `M`. -/
theorem inverseWeight_conj {a : H →L[ℂ] H} (ha : a ∈ M.commutant) (x : H →L[ℂ] H) (ζ : H) :
    inverseWeight M E (star a * x * a) ζ = inverseWeight M E x (a ζ) := by
  refine iSup_congr fun b => congrArg ENNReal.ofReal (Finset.sum_congr rfl fun i _ => ?_)
  have h : star (b.2.1 i) (a ζ) = a (star (b.2.1 i) ζ) :=
    congrArg (fun u : H →L[ℂ] H => u ζ) (mem_commutant_iff.1 ha _ (star_mem (b.2.2.mem i)))
  rw [h, ContinuousLinearMap.reApplyInnerSelf_apply, ContinuousLinearMap.reApplyInnerSelf_apply,
    mul_apply_eq_comp, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint a,
    ContinuousLinearMap.adjoint_inner_left]

/-- A contractive row times a unitary of `M` is a contractive row. -/
theorem IsContractiveRow.mul_left {b : ι → H →L[ℂ] H} (hb : IsContractiveRow M E b)
    {u : H →L[ℂ] H} (hu : u ∈ M) (hu1 : star u * u = 1) :
    IsContractiveRow M E fun i => u * b i where
  mem i := mul_mem hu (hb.mem i)
  le v := by
    have h : ∀ i j, star (u * b i) * (u * b j) = star (b i) * b j := fun i j => by
      rw [star_mul, mul_assoc, ← mul_assoc (star u), hu1, one_mul]
    simpa only [h] using hb.le v

/-- The inverse decreases under the unitaries of `M`. -/
private theorem inverseWeight_unitary_le {u : H →L[ℂ] H} (hu : u ∈ M)
    (hu' : u ∈ unitary (H →L[ℂ] H)) (x : H →L[ℂ] H) (ζ : H) :
    inverseWeight M E x (u ζ) ≤ inverseWeight M E x ζ := by
  refine iSup_le fun b => ?_
  refine le_iSup_of_le ⟨b.1, fun i => star u * b.2.1 i, b.2.2.mul_left (star_mem hu) ?_⟩
    (ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun i _ => le_of_eq ?_))
  · rw [star_star]
    exact Unitary.mul_star_self_of_mem hu'
  · rw [star_mul, star_star]
    rfl

/-- **The values of the inverse** are in the extended positive part of the commutant of `M`. -/
theorem isExtendedPositive_inverseWeight (hE : Subfactor.IsExpectation N M E) {x : H →L[ℂ] H}
    (hxN : x ∈ N.commutant) (hx : 0 ≤ x) :
    IsExtendedPositive M.commutant (inverseWeight M E x) := by
  refine ⟨fun c ζ => ?_, fun ζ η => ?_, lowerSemicontinuous_iSup fun b =>
    (ENNReal.continuous_ofReal.comp (continuous_rowForm _ _)).lowerSemicontinuous,
    fun u hu hu' ζ => ?_⟩
  · simp only [inverseWeight, ENNReal.mul_iSup]
    refine iSup_congr fun b => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg c), ← ENNReal.ofReal_mul (sq_nonneg _),
      rowForm, rowForm, Finset.mul_sum]
    exact congrArg ENNReal.ofReal (Finset.sum_congr rfl fun i _ => by
      rw [map_smul, ContinuousLinearMap.reApplyInnerSelf_smul])
  · rw [← mul_add, inverseWeight_add_inverseWeight hE hxN hx hxN hx,
      inverseWeight_add_inverseWeight hE hxN hx hxN hx, ENNReal.mul_iSup]
    refine iSup_congr fun b => ?_
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
    simp only [rowForm, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine congrArg ENNReal.ofReal (Finset.sum_congr rfl fun i _ => ?_)
    simp only [ContinuousLinearMap.reApplyInnerSelf_apply, map_add, map_sub, inner_add_left,
      inner_add_right, inner_sub_left, inner_sub_right]
    ring
  · rw [commutant_commutant] at hu
    refine le_antisymm (inverseWeight_unitary_le hu hu' x ζ) ?_
    have h := inverseWeight_unitary_le (E := E) (star_mem hu) (Unitary.star_mem hu') x (u ζ)
    rwa [← mul_apply_eq_comp, Unitary.star_mul_self_of_mem hu', one_apply_eq_self] at h

end FurtherNotions.kosakiIndex

end
