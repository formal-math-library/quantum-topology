/-
Models of the braided categories with the fusion rules of a given Kauffman quotient.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.FusionRegimes
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.OrthogonalTwo
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.RowBounds
import Canon.TensorCat.GrothendieckEquivalence

/-!
# Categories with the Grothendieck ring of a finite quotient

* `TubaWenzl.IsKauffmanQuotient.exists_hasBoundModel`: a braided category with the Grothendieck ring
  of a finite quotient of the Kauffman category at the parameters of an orthogonal or symplectic
  group is, up to the twist along a parity, such a quotient for the same group.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat KazhdanWenzl

universe v u

namespace TubaWenzl

/-- A number whose square is a root of unity of positive order has finite order. -/
private theorem isOfFinOrder_of_sq {q : ℂ} {l : ℕ} (hl : IsPrimitiveRoot (q ^ 2) l) (h0 : 0 < l) :
    IsOfFinOrder q :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨2 * l, by omega, by rw [pow_mul, hl.pow_eq_one]⟩

section

variable {D : Type u} [Category.{v} D] [Abelian D] [Linear ℂ D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear ℂ D] [BraidedCategory D] [IsSemisimple D] [IsTensor ℂ D]
  {V : D} {q r : ℂ} {l N : ℕ}

/-- An orthogonal bound of a quotient with finitely many classes of simple objects is at least
three. -/
private theorem three_le_of_orthogonal (hl : IsPrimitiveRoot (q ^ 2) l) (hb : Bound true l N q r)
    (hK : IsKauffmanQuotient ℂ V (q - q⁻¹) r (1 + (r - r⁻¹) / (q - q⁻¹)))
    (hfin : (GrothendieckRing.simpleClasses D).Finite) : 3 ≤ N := by
  obtain ⟨h1, h2, h3⟩ := hb
  by_contra hlt
  obtain rfl : N = 2 := by omega
  obtain rfl : r = q := by
    rcases h3 with h | ⟨h, -⟩
    · simpa using h
    · exact absurd h (by decide)
  exact hK.not_finite_of_orthogonal_two (isOfFinOrder_of_sq hl (by omega)) (hl.ne_one (by omega))
    hfin

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [IsSemisimple C] [IsTensor ℂ C]
  (i : GrothendieckRing D ≃+* GrothendieckRing C)
  (hi : i '' GrothendieckRing.simpleClasses D = GrothendieckRing.simpleClasses C)

omit [MonoidalPreadditive D] [MonoidalLinear ℂ D] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] in
include hi in
/-- The labels of a quotient are labels of the categories with its ring. -/
private theorem exists_labelling_of_iso {S : Set YoungDiagram} {Y : YoungDiagram → D}
    (hY : IsBoxRuleLabelling S Y) : ∃ X : YoungDiagram → C, IsBoxRuleLabelling S X := by
  obtain ⟨X, hX, -⟩ := (BraidedCategorification.self ℂ D).exists_labelling
    ({ C := C, iso := ⟨i, hi⟩ } :
      BraidedCategorification.{0, u, v, u} ℂ (GrothendieckRing.simpleClasses D)) hY
  exact ⟨X, hX⟩

include hi in
/-- The models with a symplectic bound on the rows. -/
private theorem hasBoundModel_of_symplecticRows {o : Bool} {M : ℕ}
    (hl : IsPrimitiveRoot (q ^ 2) l) (hb : Bound o l N q r) (hb' : Bound false l M q (-r⁻¹))
    (hd : 1 + (r - r⁻¹) / (q - q⁻¹) ≠ 0)
    (hK : IsKauffmanQuotient ℂ V (q - q⁻¹) r (1 + (r - r⁻¹) / (q - q⁻¹)))
    (hN : 2 ≤ N) (ho : o = true → 3 ≤ N) (hM : 2 ≤ M) (hNM : M = 2 ∨ 3 ≤ N) :
    HasBoundModel C o false N M := by
  obtain ⟨Y, hY⟩ := hK.exists_labelling_labelSet hd hl hb hb' hN hM
  obtain ⟨X, hX⟩ := exists_labelling_of_iso i hi hY
  rcases eq_or_lt_of_le hM with rfl | hM3
  · exact hasBoundModel_twoColumns hN ho hX
  · exact hasBoundModel_fusion (hNM.resolve_left (by omega)) (by omega) hX

include hi in
/-- A category with the ring of a finite quotient with two bounds has a model with these
bounds. -/
private theorem hasBoundModel_of_bounds {o o' : Bool} {M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (hl : IsPrimitiveRoot (q ^ 2) l) (hb : Bound o l N q r) (hb' : Bound o' l M q (-r⁻¹))
    (hd : 1 + (r - r⁻¹) / (q - q⁻¹) ≠ 0)
    (hK : IsKauffmanQuotient ℂ V (q - q⁻¹) r (1 + (r - r⁻¹) / (q - q⁻¹)))
    (hfin : (GrothendieckRing.simpleClasses D).Finite) : HasBoundModel C o o' N M := by
  obtain ⟨htb, htb', -⟩ := isFusionParameter_transpose hl (by rwa [add_comm]) hb hb'
  have htl := isPrimitiveRoot_neg_inv_sq hl
  have hz : -q⁻¹ - (-q⁻¹)⁻¹ = q - q⁻¹ := by rw [inv_neg, inv_inv]; ring
  have htd : 1 + (r - r⁻¹) / (-q⁻¹ - (-q⁻¹)⁻¹) ≠ 0 := by rwa [hz]
  have htK : IsKauffmanQuotient ℂ V (-q⁻¹ - (-q⁻¹)⁻¹) r
      (1 + (r - r⁻¹) / (-q⁻¹ - (-q⁻¹)⁻¹)) := by rwa [hz]
  have ho : o = true → 3 ≤ N := by
    rintro rfl
    exact three_le_of_orthogonal hl hb hK hfin
  have ho' : o' = true → 3 ≤ M := by
    rintro rfl
    exact three_le_of_orthogonal htl htb htK hfin
  by_cases hN1 : o = false ∧ N = 1
  · obtain ⟨rfl, rfl⟩ := hN1
    exact hasBoundModel_symplecticOne hl hb hb' hd hK hfin i hi
  by_cases hM1 : o' = false ∧ M = 1
  · obtain ⟨rfl, rfl⟩ := hM1
    exact (hasBoundModel_symplecticOne htl htb htb' htd htK hfin i hi).transpose
  have hN2 : 2 ≤ N := by
    cases o
    · exact Nat.succ_le_of_lt (lt_of_le_of_ne hN fun e => hN1 ⟨rfl, e.symm⟩)
    · exact le_trans (by norm_num) (ho rfl)
  have hM2 : 2 ≤ M := by
    cases o'
    · exact Nat.succ_le_of_lt (lt_of_le_of_ne hM fun e => hM1 ⟨rfl, e.symm⟩)
    · exact le_trans (by norm_num) (ho' rfl)
  cases o'
  · by_cases h : M = 2 ∨ 3 ≤ N
    · exact hasBoundModel_of_symplecticRows i hi hl hb hb' hd hK hN2 ho hM2 h
    · obtain rfl : N = 2 := by omega
      cases o
      · exact (hasBoundModel_of_symplecticRows i hi htl htb htb' htd htK hM2 ho' le_rfl
          (Or.inl rfl)).transpose
      · exact absurd (ho rfl) (by norm_num)
  · cases o
    · exact (hasBoundModel_of_symplecticRows i hi htl htb htb' htd htK hM2 ho' hN2
        (Or.inr (ho' rfl))).transpose
    · obtain ⟨Y, hY⟩ :=
        hK.exists_labelling_completedLabels hd hl hb hb' (ho rfl) (ho' rfl)
      obtain ⟨X, hX⟩ := exists_labelling_of_iso i hi hY
      exact hasBoundModel_completed (ho rfl) (ho' rfl) hX

/-- **Categories with the ring of a finite quotient.** A braided category with the Grothendieck ring
of a finite quotient at the parameters of a group has a model for the same group. -/
theorem IsKauffmanQuotient.exists_hasBoundModel {o : Bool} (hN : 0 < N)
    (hl : IsPrimitiveRoot (q ^ 2) l) (hb : Bound o l N q r)
    (hd : 1 + (r - r⁻¹) / (q - q⁻¹) ≠ 0)
    (hK : IsKauffmanQuotient ℂ V (q - q⁻¹) r (1 + (r - r⁻¹) / (q - q⁻¹)))
    (hfin : (GrothendieckRing.simpleClasses D).Finite) (h : IsGrothendieckEquivalent D C) :
    ∃ (o' : Bool) (M : ℕ), HasBoundModel C o o' N M := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨o', M, hM, hb', -⟩ := exists_second_bound hl (by rwa [add_comm]) hb
  exact ⟨o', M, hasBoundModel_of_bounds i hi hN hM hl hb hb' hd hK hfin⟩

end

end TubaWenzl
