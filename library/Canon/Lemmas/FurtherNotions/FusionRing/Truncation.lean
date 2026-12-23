/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.FusionRing.AlternantTruncation
import Canon.Lemmas.FurtherNotions.FusionRing.FusionBound
import Canon.Lemmas.FurtherProofs.LevelVacua.Dimension.Vacua
import Canon.Lemmas.FurtherProofs.LevelVacua.Glueing.VacuaFunctor
import Canon.Lemmas.FurtherProofs.LevelVacua.ModularMatrix
import Canon.Lemmas.FurtherProofs.LevelVacua.OfDatum
import Canon.Lemmas.FurtherProofs.LevelVacua.SmallFusionLabel

/-!
# Fusion rules of small weights

For a simple Lie algebra and a level `k` let `N a x y` be the number of the fusion forms of the
weights `x` and `y` on the representation of highest weight `a`.  If the levels of `a` and `x` add
up to at most `k + 2`, then `∑ y, N a x y [y] = [a] [x]` for the classes of the Verlinde ring.

The product `χ_a χ_x` of the characters is a sum of characters `χ_z`.  The classes of the `z` of
level `k + 1` are zero, and those of level `k + 2` are `-[z - θ]`.  So `[a] [x] = ∑ y, p y [y]` with
`p y` the number of the `z = y` minus that of the `z = y + θ` of level `k + 2`.  There are at least
`p y` fusion forms.  The products of sines are a positive eigenvector on both sides, and so
`N a x y = p y`.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open BordismB LieAlgebra LieAlgebra.AffineDatum Module QuantumGroup LevelVacua Verlinde
open FarTopology.ConformalBlocks
open ModularFunctor (LabelSet)

namespace FurtherNotions.FusionRing

section Characters

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- The coefficients of the characters are natural numbers. -/
theorem coeff_weylCharacter_nonneg (hC : C.IsFiniteType) {x : I → ℤ} (hx : C.IsDominant x)
    (μ : I → ℤ) : 0 ≤ (C.weylCharacter x).coeff μ := by
  have hq : ∀ n : ℕ, n ≠ 0 → Units.mk0 (2 : ℚ) two_ne_zero ^ n ≠ 1 := fun n hn h => by
    have h1 := congrArg Units.val h
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] at h1
    exact (one_lt_pow₀ one_lt_two hn).ne' h1
  rw [hC.coeff_weylCharacter hq hx]
  exact Int.natCast_nonneg _

/-- The summands of a product of characters are below the sum of the weights. -/
theorem exists_eq_add_sub_toWeight (hC : C.IsFiniteType) {n : ℕ} {z : Fin n → I → ℤ}
    {a x : I → ℤ} (ha : C.IsDominant a) (hx : C.IsDominant x) (hz : ∀ j, C.IsDominant (z j))
    (hchar : C.weylCharacter a * C.weylCharacter x = ∑ j, C.weylCharacter (z j)) (j : Fin n) :
    ∃ b : I → ℤ, 0 ≤ b ∧ z j = a + x - C.toWeight b := by
  have h : (C.weylCharacter a * C.weylCharacter x).coeff (z j) ≠ 0 := by
    rw [hchar, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine (Finset.sum_pos' (fun i _ => coeff_weylCharacter_nonneg hC (hz i) _)
      ⟨j, Finset.mem_univ j, ?_⟩).ne'
    rw [hC.coeff_weylCharacter_self (hz j)]
    exact one_pos
  obtain ⟨μ, hμ, ν, hν, hj⟩ := Finset.mem_add.1
    (AddMonoidAlgebra.support_coeff_mul_subset _ _ (Finsupp.mem_support_iff.2 h))
  obtain ⟨b, hb, rfl⟩ :=
    hC.exists_of_coeff_weylCharacter_ne_zero ha (Finsupp.mem_support_iff.1 hμ)
  obtain ⟨c, hc, rfl⟩ :=
    hC.exists_of_coeff_weylCharacter_ne_zero hx (Finsupp.mem_support_iff.1 hν)
  exact ⟨b + c, add_nonneg hb hc, by rw [← hj, C.toWeight_add]; abel⟩

/-- The levels of the summands of a product of characters. -/
theorem corootPairing_highestRoot_le_add (hC : C.IsSimple) {n : ℕ} {z : Fin n → I → ℤ}
    {a x : I → ℤ} (ha : C.IsDominant a) (hx : C.IsDominant x) (hz : ∀ j, C.IsDominant (z j))
    (hchar : C.weylCharacter a * C.weylCharacter x = ∑ j, C.weylCharacter (z j)) (j : Fin n) :
    C.corootPairing C.highestRoot (z j) ≤
      C.corootPairing C.highestRoot a + C.corootPairing C.highestRoot x := by
  obtain ⟨b, hb, h⟩ := exists_eq_add_sub_toWeight hC.1 ha hx hz hchar j
  have h1 := FurtherProofs.LevelVacua.corootPairing_highestRoot_toWeight_nonneg hC hb
  have h2 := C.corootPairing_highestRoot_add (z j) (C.toWeight b)
  rw [h, sub_add_cancel, C.corootPairing_highestRoot_add, ← h] at h2
  omega

end Characters

variable {D : LevelData} {C : CartanDatum D.index}

/-- The products of sines of the labels. -/
def labelSine (D : LevelData) (C : CartanDatum D.index) (z : D.index → ℤ) : ℝ :=
  C.sinWeylProduct (C.lacingNumber * (D.level + C.dualCoxeterNumber)) (z + C.rho)

section Sines

variable (hC : C.IsSimple)

include hC

/-- The alternants at `ρ` are the products of sines, up to a common factor. -/
theorem alternant_rho_eq_labelSine (z : D.index → ℤ) :
    AlcoveComplex.alternant C (D.level + C.dualCoxeterNumber) (z + C.rho) C.rho =
      (2 * Complex.I) ^ hC.1.finite_positiveRoots.toFinset.card * (labelSine D C z : ℂ) :=
  (AlcoveComplex.alternant_comm _ _ _).trans <|
    alternant_rho_eq_sinWeylProduct hC (Nat.add_pos_right D.level (Nat.succ_pos _)) _

variable (hcm : D.datum.comark = C.comark)

include hcm

/-- The product of sines of a label is positive. -/
theorem labelSine_pos (y : D.Label) : 0 < labelSine D C fun i => y.1 i := by
  obtain ⟨E, hE⟩ := LevelData.exists_labelEquiv hC hcm
  have hE' : (E y).1 = fun i => (y.1 i : ℤ) := funext (hE y)
  rw [labelSine, ← hE']
  exact hC.sinWeylProduct_add_rho_pos (AlcoveComplex.d_dvd_lacingNumber_mul hC)
    ((mem_levelWeights_iff_mem_alcove hC (E y).1).1 (E y).2)

/-- **The products of sines** are an eigenvector of the fusion rules. -/
theorem sum_finrank_fusionForms_mul_labelSine [Fintype D.Label]
    (hA : ∀ i j, D.datum.gen.A i j = C.cartan j i) (a x : D.Label) :
    (∑ y : D.Label, (finrank ℂ (fusionForms (topAction (D.rep a)) x y) : ℝ) *
      labelSine D C fun i => y.1 i) * labelSine D C 0 =
        labelSine D C (fun i => a.1 i) * labelSine D C fun i => x.1 i := by
  classical
  obtain ⟨V, e, -⟩ := exists_isVacuaIdentification_level D
  obtain ⟨E, hE⟩ := LevelData.exists_labelEquiv hC hcm
  have hE' (x : D.Label) : (E x).1 = fun i => (x.1 i : ℤ) := funext (hE x)
  have h := FurtherProofs.LevelVacua.sum_mul_sinWeylProduct_mul hC E LabelSet.dual_dual
    (fusionMatrix_one_apply V) (fusionMatrix_apply_one V)
    (fun a b => (commute_fusionMatrix V a b).eq) (fun A hA' => by
      obtain ⟨a, ha⟩ := LevelData.exists_finrank_fusionForms_eq hC hA hcm hA'
      exact ⟨a, fun x y => by
        rw [fusionMatrix_eq_finrank_fusionForms e, ha x y _ _ (hE x) (hE y)]⟩)
    (w := fun x => labelSine D C fun i => x.1 i) (fun x => by rw [hE']; rfl) a x
  simp only [fusionMatrix_eq_finrank_fusionForms e] at h
  exact h

end Sines

/-- The number of the weights `y` of a family, minus that of the weights `y + m` if `y` has the
level of the data. -/
def truncation (D : LevelData) (m : D.index → ℕ) {n : ℕ} (z : Fin n → D.index → ℤ) (y : D.Label) :
    ℤ :=
  Nat.card {j // z j = fun i => (y.1 i : ℤ)} - if ∑ i, D.datum.comark i * y.1 i = D.level then
    (Nat.card {j // z j = fun i => ((y.1 + m) i : ℤ)} : ℤ) else 0

section Alternants

variable (hC : C.IsSimple) (hA : ∀ i j, D.datum.gen.A i j = C.cartan j i)
  (hcm : D.datum.comark = C.comark) {m : D.index → ℕ} (hm : ∀ i, D.datum.mark i = m i)

include hC hA hcm hm

/-- The alternant of a weight of level at most `k + 2` as a combination of those of the labels. -/
theorem alternant_eq_sum_label [Fintype D.Label] {w : D.index → ℕ}
    (hk : ∑ i, D.datum.comark i * w i ≤ D.level + 2) (t : D.index → ℤ) :
    AlcoveComplex.alternant C (D.level + C.dualCoxeterNumber) ((fun i => (w i : ℤ)) + C.rho) t =
      ∑ y : D.Label, ((if w = y.1 then 1 else 0) -
        if ∑ i, D.datum.comark i * y.1 i = D.level ∧ w = y.1 + m then 1 else 0 : ℂ) *
          AlcoveComplex.alternant C (D.level + C.dualCoxeterNumber)
            ((fun i => (y.1 i : ℤ)) + C.rho) t := by
  classical
  have hlev (u : D.index → ℕ) : C.corootPairing C.highestRoot (fun i => (u i : ℤ)) =
      (∑ i, D.datum.comark i * u i : ℕ) := by
    rw [C.corootPairing_highestRoot_eq_sum_comark, ← hcm]
    push_cast
    rfl
  have hθ : C.toWeight C.highestRoot = fun i => (m i : ℤ) := by
    rw [← mark_eq_toWeight hC.1 hC.2.1 hA hcm]
    exact funext hm
  have hm2 (u : D.index → ℕ) : ∑ i, D.datum.comark i * (u + m) i =
      ∑ i, D.datum.comark i * u i + 2 := by
    have h := D.datum.sum_comark_mul_mark
    simp only [hm] at h
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    congr 1
    exact_mod_cast h
  rcases le_or_gt (∑ i, D.datum.comark i * w i) D.level with h | h
  · rw [Finset.sum_eq_single (⟨w, h⟩ : D.Label), if_pos rfl, if_neg, sub_zero, one_mul]
    · rintro ⟨h1, h2⟩
      have h3 := hm2 w
      rw [← h2] at h3
      omega
    · intro y _ hy
      rw [if_neg fun h => hy (Subtype.ext h.symm), if_neg, sub_zero, zero_mul]
      rintro ⟨h1, h2⟩
      rw [h2, hm2] at h
      omega
    · exact fun h => absurd (Finset.mem_univ _) h
  have hne (y : D.Label) : w ≠ y.1 := fun h1 => by
    have h2 := y.2
    rw [← h1] at h2
    omega
  simp only [if_neg (hne _), zero_sub]
  rcases (show D.level + 1 = ∑ i, D.datum.comark i * w i ∨
    D.level + 2 = ∑ i, D.datum.comark i * w i by omega) with h1 | h1
  · have hℓ : D.level + C.dualCoxeterNumber ≠ 0 := (Nat.add_pos_right _ (Nat.succ_pos _)).ne'
    rw [alternant_eq_zero_of_wallValue_eq_zero hC hℓ (i := none), Finset.sum_eq_zero]
    · intro y _
      rw [if_neg, neg_zero, zero_mul]
      rintro ⟨h2, h3⟩
      rw [h3, hm2] at h1
      omega
    · rw [wallValue_none_add_rho, hlev, ← h1]
      push_cast
      ring
  rcases alternant_add_rho_of_level_eq hC (fun i => Int.natCast_nonneg (w i))
    (by rw [hlev, ← h1]; push_cast; rfl) t with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · obtain ⟨u, hu⟩ : ∃ u : D.index → ℕ, w = u + m := ⟨fun i => w i - m i, funext fun i => by
      have h4 := h2 i
      rw [hθ, Pi.sub_apply] at h4
      exact (Nat.sub_add_cancel (by omega)).symm⟩
    have hu' : ∑ i, D.datum.comark i * u i = D.level := by
      rw [hu, hm2] at h1
      omega
    rw [Finset.sum_eq_single (⟨u, hu'.le⟩ : D.Label), if_pos ⟨hu', hu⟩, h3, neg_one_mul, hθ]
    · refine congrArg (fun ν => -AlcoveComplex.alternant C _ (ν + C.rho) t) (funext fun i => ?_)
      rw [hu, Pi.sub_apply, Pi.add_apply]
      push_cast
      ring
    · intro y _ hy
      rw [if_neg, neg_zero, zero_mul]
      rintro ⟨-, h4⟩
      exact hy (Subtype.ext (add_right_cancel (h4.symm.trans hu)))
    · exact fun h => absurd (Finset.mem_univ _) h
  · rw [h3, Finset.sum_eq_zero]
    intro y _
    rw [if_neg, neg_zero, zero_mul]
    rintro ⟨-, h4⟩
    refine h2 fun i => ?_
    rw [hθ, h4, Pi.sub_apply, Pi.add_apply]
    push_cast
    omega

variable {n : ℕ} {z : Fin n → D.index → ℤ} (hz : ∀ j, C.IsDominant (z j))

include hz

/-- The alternants of a family of weights of level at most `k + 2`. -/
theorem sum_alternant_eq [Fintype D.Label]
    (hk : ∀ j, C.corootPairing C.highestRoot (z j) ≤ D.level + 2) (t : D.index → ℤ) :
    ∑ j, AlcoveComplex.alternant C (D.level + C.dualCoxeterNumber) (z j + C.rho) t =
      ∑ y : D.Label, (truncation D m z y : ℂ) * AlcoveComplex.alternant C
        (D.level + C.dualCoxeterNumber) ((fun i => (y.1 i : ℤ)) + C.rho) t := by
  classical
  choose w hw using fun j => (⟨fun i => (z j i).toNat, funext fun i => (Int.toNat_of_nonneg
    (hz j i)).symm⟩ : ∃ w : D.index → ℕ, z j = fun i => (w i : ℤ))
  have hcard (u : D.index → ℕ) : (Nat.card {j // z j = fun i => (u i : ℤ)} : ℂ) =
      ∑ j, if w j = u then 1 else 0 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h : (z j = fun i => (u i : ℤ)) ↔ w j = u := by
      rw [hw]
      simp only [funext_iff, Nat.cast_inj]
    simp only [h]
    split_ifs <;> simp
  have h (j : Fin n) := alternant_eq_sum_label hC hA hcm hm (w := w j) (by
    have h : ∑ i, (D.datum.comark i : ℤ) * (w j i : ℤ) ≤ (D.level : ℤ) + 2 := by
      rw [hcm, ← C.corootPairing_highestRoot_eq_sum_comark fun i => (w j i : ℤ), ← hw]
      exact hk j
    exact_mod_cast h) t
  simp only [← hw] at h
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, truncation, Int.cast_sub, Int.cast_natCast, hcard]
  congr 2
  split_ifs with hy
  · rw [Int.cast_natCast, hcard]
    simp only [hy, true_and]
  · simp [hy]

end Alternants

/-- The alternants of the weights of a product of characters. -/
theorem sum_alternant_mul (hC : C.IsSimple) {n : ℕ} {z : Fin n → D.index → ℤ} {a x : D.index → ℤ}
    (hchar : C.weylCharacter a * C.weylCharacter x = ∑ j, C.weylCharacter (z j)) (ℓ : ℕ)
    (t : D.index → ℤ) :
    (∑ j, AlcoveComplex.alternant C ℓ (z j + C.rho) t) * AlcoveComplex.alternant C ℓ C.rho t =
      AlcoveComplex.alternant C ℓ (a + C.rho) t * AlcoveComplex.alternant C ℓ (x + C.rho) t := by
  simp only [← AlcoveComplex.lift_weylAlternant hC, ← hC.1.weylAlternant_rho_mul_weylCharacter,
    map_mul, ← Finset.mul_sum]
  have h := congrArg (AddMonoidAlgebra.lift ℤ ℂ (D.index → ℤ) (AlcoveComplex.evalCharacter C ℓ t))
    hchar
  rw [map_mul, map_sum] at h
  rw [← h]
  ring

section Fusion

variable (hC : C.IsSimple) (hA : ∀ i j, D.datum.gen.A i j = C.cartan j i)
  (hcm : D.datum.comark = C.comark)

include hC hcm in
/-- The levels of the summands of a product of characters of labels. -/
theorem corootPairing_le_of_label {a x : D.Label} {K : ℕ}
    (h : ∑ i, D.datum.comark i * a.1 i + ∑ i, D.datum.comark i * x.1 i ≤ K) {n : ℕ}
    {z : Fin n → D.index → ℤ} (hz : ∀ j, C.IsDominant (z j))
    (hchar : C.weylCharacter (fun i => a.1 i) * C.weylCharacter (fun i => x.1 i) =
      ∑ j, C.weylCharacter (z j)) (j : Fin n) :
    C.corootPairing C.highestRoot (z j) ≤ K := by
  refine (corootPairing_highestRoot_le_add hC (fun i => Int.natCast_nonneg (a.1 i))
    (fun i => Int.natCast_nonneg (x.1 i)) hz hchar j).trans ?_
  rw [C.corootPairing_highestRoot_eq_sum_comark, C.corootPairing_highestRoot_eq_sum_comark, ← hcm]
  exact_mod_cast h

include hC hA hcm

/-- **A lower bound for the numbers of fusion forms is their value**, since the products of sines
are a positive eigenvector of both. -/
theorem finrank_fusionForms_eq_truncation {m : D.index → ℕ} (hm : ∀ i, D.datum.mark i = m i)
    {a x : D.Label}
    (hlev : ∑ i, D.datum.comark i * a.1 i + ∑ i, D.datum.comark i * x.1 i ≤ D.level + 2) {n : ℕ}
    {z : Fin n → D.index → ℤ} (hz : ∀ j, C.IsDominant (z j))
    (hchar : C.weylCharacter (fun i => a.1 i) * C.weylCharacter (fun i => x.1 i) =
      ∑ j, C.weylCharacter (z j))
    (h : ∀ y : D.Label, truncation D m z y ≤ finrank ℂ (fusionForms (topAction (D.rep a)) x y))
    (y : D.Label) :
    (finrank ℂ (fusionForms (topAction (D.rep a)) x y) : ℤ) = truncation D m z y := by
  have := Fintype.ofFinite D.Label
  have h0 : ((2 * Complex.I) ^ hC.1.finite_positiveRoots.toFinset.card : ℂ) ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  have h1 := sum_alternant_mul hC hchar (D.level + C.dualCoxeterNumber) C.rho
  rw [sum_alternant_eq hC hA hcm hm hz (corootPairing_le_of_label hC hcm hlev hz hchar)] at h1
  have h2 := alternant_rho_eq_labelSine (D := D) hC 0
  rw [zero_add] at h2
  simp only [alternant_rho_eq_labelSine hC, h2, mul_left_comm _ (_ ^ _ : ℂ), ← Finset.mul_sum,
    mul_assoc (_ ^ _ : ℂ)] at h1
  have h3 := mul_left_cancel₀ h0 (mul_left_cancel₀ h0 h1)
  have h4 := sum_finrank_fusionForms_mul_labelSine hC hcm hA a x
  have h5 : (∑ y : D.Label, (truncation D m z y : ℝ) * labelSine D C fun i => y.1 i) *
      labelSine D C 0 = labelSine D C (fun i => a.1 i) * labelSine D C fun i => x.1 i := by
    exact_mod_cast h3
  have h6 := labelSine_pos hC hcm (⟨0, by simp⟩ : D.Label)
  have h7 := mul_right_cancel₀ (b := labelSine D C 0) h6.ne' (h5.trans h4.symm)
  have h8 := (Finset.sum_eq_sum_iff_of_le fun y _ => mul_le_mul_of_nonneg_right
    (by exact_mod_cast h y) (labelSine_pos hC hcm y).le).1 h7 y (Finset.mem_univ y)
  exact_mod_cast (mul_right_cancel₀ (labelSine_pos hC hcm y).ne' h8).symm

omit hC hA hcm in
/-- The forms of the tensor product are the same for isomorphic representations. -/
theorem finrank_tensorForms_congr {ι g : Type*} [Fintype ι] [LieRing g] [LieAlgebra ℂ g]
    {H : LieSubalgebra ℂ g} {b : LieAlgebra.Basis ι H} {V V' : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup V'] [Module ℂ V'] {R : g →ₗ⁅ℂ⁆ Module.End ℂ V} {R' : g →ₗ⁅ℂ⁆ Module.End ℂ V'}
    (T : V ≃ₗ[ℂ] V') (hT : ∀ a u, T (R a u) = R' a (T u)) (x y : ι → ℕ) :
    finrank ℂ (tensorForms b R' x y) = finrank ℂ (tensorForms b R x y) := by
  have hpow (a : g) (n : ℕ) (u : V) : T ((R a ^ n) u) = (R' a ^ n) (T u) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, hT, ih]
  have h : tensorForms b R' x y = (tensorForms b R x y).comap T.dualMap.toLinearMap := by
    refine SetLike.ext fun ζ => and_congr (forall_congr' fun i => ?_) (forall_congr' fun i => ?_)
    · refine ⟨fun h z => ?_, fun h z => ?_⟩
      · exact (congrArg ζ (hT _ z)).trans (h (T z))
      · obtain ⟨z, rfl⟩ := T.surjective z
        exact (congrArg ζ (hT _ z)).symm.trans (h z)
    · refine ⟨fun h z => ?_, fun h z => ?_⟩
      · exact (congrArg ζ (hpow _ _ z)).trans (h (T z))
      · obtain ⟨z, rfl⟩ := T.surjective z
        exact (congrArg ζ (hpow _ _ z)).symm.trans (h z)
  rw [h]
  exact (T.dualMap.ofSubmodule' _).finrank_eq

omit hC hA hcm in
/-- The top space of the module of a label is irreducible. -/
theorem topSpace_eq_bot_or_top (a : D.Label) (S : Submodule ℂ (topSpace (D.rep a)))
    (hS : ∀ x, ∀ u ∈ S, topAction (D.rep a) x u ∈ S) : S = ⊥ ∨ S = ⊤ :=
  or_iff_not_imp_left.2 fun h => LevelData.topSpace_eq_top a h hS

omit hC hA hcm in
/-- The vector of highest weight of a label is nonzero. -/
theorem topVector_ne_zero (a : D.Label) : D.topVector a ≠ 0 := fun h =>
  (D.isIntegrable a).ne_zero (congrArg Subtype.val h)

/-- The number of the forms of the tensor product, for weights whose levels are small. -/
theorem finrank_tensorForms_eq_of_le {a x y : D.Label}
    (hlev : ∑ i, D.datum.comark i * a.1 i + ∑ i, D.datum.comark i * x.1 i ≤ D.level) {n : ℕ}
    {z : Fin n → D.index → ℤ} (hz : ∀ j, C.IsDominant (z j))
    (hchar : C.weylCharacter (fun i => a.1 i) * C.weylCharacter (fun i => x.1 i) =
      ∑ j, C.weylCharacter (z j))
    (hcard : ∀ y : D.index → ℕ, Nat.card {j // z j = fun i => (y i : ℤ)} ≤
      finrank ℂ (tensorForms D.datum.gen (topAction (D.rep a)) x.1 y)) :
    finrank ℂ (tensorForms D.datum.gen (topAction (D.rep a)) x.1 y.1) =
      Nat.card {j // z j = fun i => (y.1 i : ℤ)} := by
  obtain ⟨m, hm, -⟩ := exists_nat_mark D.datum
  have := LevelData.finite_topSpace a
  have hx : x.coord none = D.level - ∑ i, D.datum.comark i * x.1 i := rfl
  have hle (w : D.Label) : finrank ℂ (tensorForms D.datum.gen (topAction (D.rep a)) x.1 w.1) ≤
      finrank ℂ (fusionForms (topAction (D.rep a)) x w) :=
    finrank_tensorForms_le_of_lt hC hA hcm (topSpace_eq_bot_or_top a) (topVector_ne_zero a)
      (LevelData.topAction_e_topVector a) (LevelData.topVector_mem_weightVectors a) (by omega)
      (by omega)
  have h := finrank_fusionForms_eq_truncation hC hA hcm hm (hlev.trans (Nat.le_add_right _ 2)) hz
    hchar (fun w => (sub_le_self _ (by split_ifs <;> positivity)).trans
      (by exact_mod_cast (hcard w.1).trans (hle w))) y
  have h2 : truncation D m z y ≤ Nat.card {j // z j = fun i => (y.1 i : ℤ)} :=
    sub_le_self _ (by split_ifs <;> positivity)
  have h3 := hle y
  have h4 := hcard y.1
  omega

/-- **The number of the forms of the tensor product.** -/
theorem finrank_tensorForms_eq {a x : D.Label} {n : ℕ} {z : Fin n → D.index → ℤ}
    (hz : ∀ j, C.IsDominant (z j))
    (hchar : C.weylCharacter (fun i => a.1 i) * C.weylCharacter (fun i => x.1 i) =
      ∑ j, C.weylCharacter (z j))
    (hcard : ∀ y : D.index → ℕ, Nat.card {j // z j = fun i => (y i : ℤ)} ≤
      finrank ℂ (tensorForms D.datum.gen (topAction (D.rep a)) x.1 y)) (y : D.index → ℕ) :
    finrank ℂ (tensorForms D.datum.gen (topAction (D.rep a)) x.1 y) =
      Nat.card {j // z j = fun i => (y i : ℤ)} := by
  have hD : ∀ i, 0 < D.datum.comark i := by
    rw [hcm]
    exact C.comark_pos (hC.1.exists_isGreatest_roots hC.2.1)
  let lev (w : D.index → ℕ) : ℕ := ∑ i, D.datum.comark i * w i
  let D' := D.datum.levelData (lev a.1 + lev x.1 + lev y) hD
  let a' : D'.Label := ⟨a.1, (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)⟩
  let x' : D'.Label := ⟨x.1, (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)⟩
  let y' : D'.Label := ⟨y, Nat.le_add_left _ _⟩
  have hw := Basis.mem_weightVectors.1 (LevelData.topVector_mem_weightVectors a)
  have hw' := Basis.mem_weightVectors.1 (LevelData.topVector_mem_weightVectors (D := D') a')
  obtain ⟨T, hT⟩ := D.datum.gen.exists_equiv_of_highest (topSpace_eq_bot_or_top a)
    (topSpace_eq_bot_or_top (D := D') a') (topVector_ne_zero a) (topVector_ne_zero (D := D') a')
    (LevelData.topAction_e_topVector a) (LevelData.topAction_e_topVector (D := D') a') hw hw'
  have hT' (w : D.index → ℕ) := finrank_tensorForms_congr (b := D.datum.gen) T hT x.1 w
  exact (hT' y).symm.trans (finrank_tensorForms_eq_of_le (D := D') (a := a') (x := x') (y := y')
    hC hA hcm (Nat.le_add_right _ _) hz hchar fun w => (hcard w).trans_eq (hT' w).symm)

/-- **The fusion rules of small weights.**  If the levels of `a` and `x` add up to at most `k + 2`,
the numbers of fusion forms are the structure constants of the Verlinde ring. -/
theorem sum_finrank_fusionForms_smul_simpleClass [Fintype D.Label] {a x : D.Label}
    (hlev : ∑ i, D.datum.comark i * a.1 i + ∑ i, D.datum.comark i * x.1 i ≤ D.level + 2) :
    ∑ y : D.Label, (finrank ℂ (fusionForms (topAction (D.rep a)) x y) : ℤ) •
        simpleClass C D.level (fun i => (y.1 i : ℤ)) =
      simpleClass C D.level (fun i => (a.1 i : ℤ)) *
        simpleClass C D.level (fun i => (x.1 i : ℤ)) := by
  obtain ⟨m, hm, hm'⟩ := exists_nat_mark D.datum
  have := LevelData.finite_topSpace a
  have := LevelData.finite_topSpace x
  obtain ⟨n, z, hz, hchar, hcard⟩ := exists_weights_tensor hC.1 hA (topSpace_eq_bot_or_top a)
    (topVector_ne_zero a) (LevelData.topAction_e_topVector a)
    (LevelData.topVector_mem_weightVectors a) (topSpace_eq_bot_or_top x) (topVector_ne_zero x)
    (LevelData.topAction_e_topVector x) (LevelData.topVector_mem_weightVectors x)
  have htensor := finrank_tensorForms_eq hC hA hcm hz hchar hcard
  have hx : x.coord none = D.level - ∑ i, D.datum.comark i * x.1 i := rfl
  have hN := finrank_fusionForms_eq_truncation hC hA hcm hm hlev hz hchar fun y => by
    have hy : y.coord none = D.level - ∑ i, D.datum.comark i * y.1 i := rfl
    have hy2 := y.2
    rw [truncation, ← htensor, ← htensor]
    split_ifs with h
    · have h1 := finrank_tensorForms_le (x := x) (y := y) hC hA hcm (topSpace_eq_bot_or_top a)
        (topVector_ne_zero a) (LevelData.topAction_e_topVector a)
        (LevelData.topVector_mem_weightVectors a) hm hm' (by omega)
      omega
    · have h1 := finrank_tensorForms_le_of_lt (x := x) (y := y) hC hA hcm
        (topSpace_eq_bot_or_top a) (topVector_ne_zero a) (LevelData.topAction_e_topVector a)
        (LevelData.topVector_mem_weightVectors a) (by omega) (by omega)
      omega
  refine funext fun σ => ?_
  have hne := AlcoveComplex.alternant_rho_ne_zero hC
    ((AlcoveComplex.mem_alcove_iff_forall_wallValue_pos hC _).1
      ((mem_levelWeights_iff_mem_alcove hC _).1 σ.2))
  have h1 := sum_alternant_mul hC hchar (D.level + C.dualCoxeterNumber) (σ.1 + C.rho)
  rw [sum_alternant_eq hC hA hcm hm hz (corootPairing_le_of_label hC hcm hlev hz hchar)] at h1
  simp only [← simpleClass_mul_alternant hC _ σ, ← hN, ← mul_assoc, ← Finset.sum_mul] at h1
  exact ((Finset.sum_apply σ Finset.univ _).trans
    (Finset.sum_congr rfl fun _ _ => zsmul_eq_mul _ _)).trans (mul_right_cancel₀ hne
      (mul_right_cancel₀ hne (h1.trans (congrArg (· * _) (mul_right_comm _ _ _)))))

end Fusion

end FurtherNotions.FusionRing
