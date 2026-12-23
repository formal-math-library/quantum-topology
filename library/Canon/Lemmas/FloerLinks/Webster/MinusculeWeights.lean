import Canon.FoamCategories.Webster.Decategorification
import Canon.Lemmas.FoamCategories.Webster.LongestWords
import Canon.Lemmas.QuantumGroup.IdempotentedCommutation
import Canon.Lemmas.QuantumGroup.RestrictedRelations
import Canon.Lemmas.RootSystem.TensorMultiplicityOne

/-!
# The weights of a minuscule colour

A weight is minuscule when every weight of its orbit under the Weyl group takes only the values
`-1`, `0`, `1` on the simple coroots. The colours that are minuscule in the sense of
`FoamCat.Webster.Colouring.IsMinuscule` and the dual weights of such colours are minuscule.

## Main statements

* `FloerLinks.Webster.IsMinusculeWeight.of_colouring`: minuscule colours are minuscule weights.
* `FloerLinks.Webster.IsMinusculeWeight.dualWeight`: so are their duals.
* `FloerLinks.Webster.isMinusculeWeight_labels`: so are the labels of rows of such colours.
-/

open scoped LaurentPolynomial

noncomputable section

universe u

namespace FloerLinks.Webster

open QuantumGroup FoamCat.Webster

variable {I : Type u} (C : CartanDatum I)

/-- Every weight in the orbit of `x` takes only the values `-1`, `0`, `1` on the simple
coroots. -/
def IsMinusculeWeight (x : I → ℤ) : Prop :=
  ∀ g ∈ C.weylGroup, ∀ j, -1 ≤ g x j ∧ g x j ≤ 1

variable {C}

/-- A weight is in its orbit. -/
theorem IsMinusculeWeight.bounds {x : I → ℤ} (hx : IsMinusculeWeight C x) (j : I) :
    -1 ≤ x j ∧ x j ≤ 1 :=
  hx 1 (one_mem _) j

/-- The orbit of a minuscule weight consists of minuscule weights. -/
theorem IsMinusculeWeight.apply {x : I → ℤ} (hx : IsMinusculeWeight C x)
    {g : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hg : g ∈ C.weylGroup) : IsMinusculeWeight C (g x) :=
  fun h hh j => hx (h * g) (mul_mem hh hg) j

/-- Where a minuscule weight takes the value `1`, lowering by the simple root keeps it
minuscule. -/
theorem IsMinusculeWeight.sub_simpleRoot {x : I → ℤ} (hx : IsMinusculeWeight C x) {i : I}
    (hi : x i = 1) : IsMinusculeWeight C (x - C.simpleRoot i) := by
  have h := hx.apply (C.simpleReflectionEquiv_mem i)
  rwa [CartanDatum.simpleReflectionEquiv_apply, CartanDatum.simpleReflection, hi, one_smul] at h

/-- The negative of a minuscule weight is minuscule. -/
theorem IsMinusculeWeight.neg {x : I → ℤ} (hx : IsMinusculeWeight C x) :
    IsMinusculeWeight C (-x) := fun g hg j => by
  have := hx g hg j
  rw [map_neg, Pi.neg_apply]
  omega

/-- The word of simple reflections acts as an element of the Weyl group. -/
theorem exists_mem_weylGroup_eq_weightWord (w : List I) :
    ∃ g ∈ C.weylGroup, ∀ x, g x = C.weightWord w x := by
  induction w with
  | nil => exact ⟨1, one_mem _, fun _ => rfl⟩
  | cons i w ih =>
    obtain ⟨g, hg, hgx⟩ := ih
    exact ⟨C.simpleReflectionEquiv i * g, mul_mem (C.simpleReflectionEquiv_mem i) hg, fun x => by
      rw [LinearEquiv.mul_apply, hgx, CartanDatum.simpleReflectionEquiv_apply,
        CartanDatum.weightWord_cons]⟩

/-- The dual of a minuscule weight is minuscule. -/
theorem IsMinusculeWeight.dualWeight [Fintype I] [DecidableEq I] {w : List I}
    (hw : C.IsLongestWord w) {μ : I → ℕ} (hμ : IsMinusculeWeight C fun i => (μ i : ℤ)) :
    IsMinusculeWeight C fun i => (KLR.CupCap.dualWeight C w μ i : ℤ) := by
  obtain ⟨g, hg, hgx⟩ := exists_mem_weylGroup_eq_weightWord (C := C) w.reverse
  have he : (fun i => (KLR.CupCap.dualWeight C w μ i : ℤ)) = -g fun i => (μ i : ℤ) := by
    funext i
    rw [natCast_dualWeight C hw, Pi.neg_apply, hgx]
  exact he ▸ (hμ.apply hg).neg

/-- A quantum integer of an exponent that is not zero is not zero. -/
theorem qInt_ne_zero (v : ℤ[T;T⁻¹]ˣ) {n : ℤ} (hn : n ≠ 0) : qInt v n ≠ 0 := by
  intro h
  have h0 := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1) h
  simp only [qInt, map_mul, map_intCast, map_sum, map_zero] at h0
  set φ := LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 with hφ
  have hv : ∀ k : ℤ, φ ((v ^ k : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
      ((Units.map φ.toMonoidHom v ^ k : ℤˣ) : ℤ) := fun k => by
    rw [← map_zpow]
    rfl
  rcases Int.units_eq_one_or (Units.map φ.toMonoidHom v) with hu | hu
  · simp only [hv, hu, one_zpow, Units.val_one, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one] at h0
    exact hn (Int.sign_mul_natAbs n ▸ h0)
  · have hc : ∀ k ∈ Finset.range n.natAbs,
        ((((-1 : ℤˣ)) ^ ((n.natAbs : ℤ) - 1 - 2 * (k : ℤ)) : ℤˣ) : ℤ) =
          (((-1 : ℤˣ) ^ ((n.natAbs : ℤ) - 1) : ℤˣ) : ℤ) := fun k _ => by
      rw [zpow_sub, zpow_mul, zpow_two, neg_one_mul, neg_neg, one_zpow, inv_one, mul_one]
    simp only [hv, hu, Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← mul_assoc] at h0
    rw [Int.cast_eq, Int.sign_mul_natAbs] at h0
    exact hn ((mul_eq_zero.1 h0).resolve_right (Units.ne_zero _))

variable [Fintype I] [DecidableEq I] {hC : C.IsFiniteType} {hN : C.IsNormalized}
  {q : ℤ[T;T⁻¹]ˣ}

omit [DecidableEq I] in
/-- In the commutation of `E` and `F` on a vector of weight `x` the scalar is `[x i]`. -/
theorem E_F_apply_sub
    (X : LusztigRep (ReductiveDatum.simplyConnected C hC hN) ℤ[T;T⁻¹] q) (i : I) {x : I → ℤ}
    {v : X.V} (hv : v ∈ X.weight x) :
    X.ρ (RestrictedUq.E (ReductiveDatum.simplyConnected C hC hN).latticeDatum ℤ[T;T⁻¹] q i 1)
        (X.ρ (RestrictedUq.F (ReductiveDatum.simplyConnected C hC hN).latticeDatum
          ℤ[T;T⁻¹] q i 1) v) -
      X.ρ (RestrictedUq.F (ReductiveDatum.simplyConnected C hC hN).latticeDatum ℤ[T;T⁻¹] q i 1)
        (X.ρ (RestrictedUq.E (ReductiveDatum.simplyConnected C hC hN).latticeDatum
          ℤ[T;T⁻¹] q i 1) v) =
      qInt (q ^ C.d i) (x i) • v := by
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul,
    ← LinearMap.sub_apply, ← map_sub, RestrictedUq.E_mul_F_sub, X.kBinomial_apply i 0 1 x v hv,
    (qBinomialInt_zero_and_one _ _).2, add_zero]
  rfl

variable {w : List I} (col : Colouring C hC hN q w)

/-- The weights of a minuscule colour take only the values `-1`, `0`, `1` on the simple coroots,
and the nonzero weight spaces are stable under the simple reflections. -/
theorem weight_values_of_isMinuscule {μ : I → ℕ} (hμ : col.IsMinuscule μ) {x : I → ℤ}
    (hx : (col.obj μ).obj.weight x ≠ ⊥) (i : I) :
    (-1 ≤ x i ∧ x i ≤ 1) ∧ (col.obj μ).obj.weight (C.simpleReflection i x) ≠ ⊥ := by
  set X := (col.obj μ).obj with hX
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hx
  have : Module.Free ℤ[T;T⁻¹] X.V := (col.obj μ).property.2
  have norm : ∀ y, X.weight y ≠ ⊥ →
      C.scaledWeightForm y y = C.scaledWeightForm x x := fun y hy => by
    obtain ⟨g, hg, rfl⟩ := hμ y hy
    obtain ⟨g', hg', rfl⟩ := hμ x hx
    rw [C.scaledWeightForm_apply_apply hg, C.scaledWeightForm_apply_apply hg']
  have hd : (C.index * (C.d i : ℤ)) ≠ 0 :=
    mul_ne_zero (C.index_ne_zero hC) (Int.natCast_ne_zero.2 (C.d_pos i).ne')
  have hroot : C.scaledWeightForm (C.simpleRoot i) (C.simpleRoot i) =
      C.index * ((C.d i : ℤ) * 2) := by
    rw [C.scaledWeightForm_simpleRoot_left, CartanDatum.simpleRoot, C.cartan_diag]
  have up : X.weight (x + C.simpleRoot i) ≠ ⊥ → x i = -1 := fun h => by
    have h1 := norm _ h
    rw [CartanDatum.scaledWeightForm_add_left, CartanDatum.scaledWeightForm_add_right,
      CartanDatum.scaledWeightForm_add_right, C.scaledWeightForm_simpleRoot_left,
      C.scaledWeightForm_simpleRoot_right, hroot] at h1
    have h2 : C.index * (C.d i : ℤ) * (x i + 1) = 0 := by linarith
    linarith [(mul_eq_zero.1 h2).resolve_left hd]
  have down : X.weight (x - C.simpleRoot i) ≠ ⊥ → x i = 1 := fun h => by
    have h1 := norm _ h
    rw [sub_eq_add_neg, CartanDatum.scaledWeightForm_add_left,
      CartanDatum.scaledWeightForm_add_right, CartanDatum.scaledWeightForm_add_right,
      C.scaledWeightForm_neg_left, C.scaledWeightForm_neg_left,
      C.scaledWeightForm_comm x (-C.simpleRoot i), C.scaledWeightForm_neg_left,
      C.scaledWeightForm_simpleRoot_left, C.scaledWeightForm_comm (C.simpleRoot i)
      (-C.simpleRoot i), C.scaledWeightForm_neg_left, hroot] at h1
    have h2 : C.index * (C.d i : ℤ) * (x i - 1) = 0 := by linarith
    linarith [(mul_eq_zero.1 h2).resolve_left hd]
  by_cases h0 : x i = 0
  · refine ⟨by omega, ?_⟩
    rw [CartanDatum.simpleReflection, h0, zero_smul, sub_zero]
    exact hx
  have hne : qInt (q ^ C.d i) (x i) • v ≠ 0 := fun h =>
    (smul_eq_zero.1 h).elim (qInt_ne_zero _ h0) hv0
  by_cases hF : X.weight (x - C.simpleRoot i) = ⊥
  · by_cases hE : X.weight (x + C.simpleRoot i) = ⊥
    · refine absurd ?_ hne
      rw [← E_F_apply_sub X i hv]
      have hFv := X.F_mem i 1 x v hv
      have hEv := X.E_mem i 1 x v hv
      rw [one_smul] at hFv hEv
      rw [(Submodule.eq_bot_iff _).1 hF _ hFv, (Submodule.eq_bot_iff _).1 hE _ hEv,
        map_zero, map_zero, sub_zero]
    · have := up hE
      refine ⟨by omega, ?_⟩
      rw [CartanDatum.simpleReflection, this, neg_one_smul, sub_neg_eq_add]
      exact hE
  · have := down hF
    refine ⟨by omega, ?_⟩
    rw [CartanDatum.simpleReflection, this, one_smul]
    exact hF

/-- A minuscule colour is a minuscule weight. -/
theorem IsMinusculeWeight.of_colouring {μ : I → ℕ} (hμ : col.IsMinuscule μ) :
    IsMinusculeWeight C fun i => (μ i : ℤ) := by
  have key : ∀ g ∈ C.weylGroup, (col.obj μ).obj.weight (g fun i => (μ i : ℤ)) ≠ ⊥ :=
    fun g hg => by
      refine C.weylGroup_induction (p := fun g => (col.obj μ).obj.weight (g _) ≠ ⊥)
        ?_ ?_ hg
      · exact fun h => col.vec_ne_zero μ ((Submodule.eq_bot_iff _).1 h _ (col.vec_mem μ))
      · intro i g _ ih
        rw [LinearEquiv.mul_apply, CartanDatum.simpleReflectionEquiv_apply]
        exact (weight_values_of_isMinuscule col hμ ih i).2
  exact fun g hg j => (weight_values_of_isMinuscule col hμ (key g hg) j).1

/-- The labels of a row of minuscule colours are minuscule weights. -/
theorem isMinusculeWeight_labels (hw : C.IsLongestWord w) {n : ℕ}
    (r : Fin n → (I → ℕ) × Bool) (hr : ∀ p, col.IsMinuscule (r p).1) (p : Fin n) :
    IsMinusculeWeight C fun i => (labels C w r p i : ℤ) := by
  unfold labels
  split
  · exact .of_colouring col (hr p)
  · exact (IsMinusculeWeight.of_colouring col (hr p)).dualWeight hw

end FloerLinks.Webster
