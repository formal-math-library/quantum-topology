/-
The label sets of the fusion quotients for all pairs of bounds.
-/
import Canon.Lemmas.FurtherTheory.AssociatedFusionRanks
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.QuotientExistence

/-!
# The label set of each pair of bounds

* `FurtherTheory.AssociatedFusion.sectionLabels`: the four label sets, the doubly orthogonal one
  completed by its missing diagram.
* `FurtherTheory.AssociatedFusion.exists_marked`: every finite quotient with two bounds is labelled
  by their set, with the generator at the one box.
* `FurtherTheory.AssociatedFusion.exists_completed_quotient`: a quotient with two given orthogonal
  bounds.
* `FurtherTheory.AssociatedFusion.exists_isFusionParameter_iff`: the parameter pairs. Each of them
  belongs to one set of diagrams only (`FurtherTheory.AssociatedFusion.eq_of_isFusionParameter`).
* `FurtherTheory.AssociatedFusion.exists_isBoxRuleLabelling_of_isFusionParameter`: the set of a
  parameter pair labels the simple objects of its fusion category.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat KazhdanWenzl TubaWenzl

namespace FurtherTheory.AssociatedFusion

universe v u

/-- The label set of two bounds: orthogonal (`true`) or symplectic (`false`), on the columns and
on the rows. -/
def sectionLabels (o o' : Bool) (N M : ℕ) : Set YoungDiagram :=
  if o = true ∧ o' = true then completedLabels N M else labelSet o o' N M

/-- With a symplectic bound on the rows the set is the uncompleted one. -/
theorem sectionLabels_false (o : Bool) (N M : ℕ) :
    sectionLabels o false N M = labelSet o false N M :=
  if_neg fun h => Bool.noConfusion h.2

/-- With a symplectic bound on the columns the set is the uncompleted one. -/
theorem sectionLabels_false_left (o' : Bool) (N M : ℕ) :
    sectionLabels false o' N M = labelSet false o' N M :=
  if_neg fun h => Bool.noConfusion h.1

/-- Transposing exchanges the bounds of a label set. -/
theorem preimage_transpose_labelSet (o o' : Bool) (N M : ℕ) :
    YoungDiagram.transpose ⁻¹' labelSet o o' N M = labelSet o' o M N :=
  Set.ext fun μ => transpose_mem_labelSet_iff o o' N M μ

/-- These label sets are finite. -/
theorem finite_sectionLabels {o o' : Bool} {N M : ℕ} (hN : o = true → 3 ≤ N)
    (hM : o' = true → 3 ≤ M) : (sectionLabels o o' N M).Finite := by
  have key : (labelSet o o' N M).Finite :=
    (YoungDiagram.finite_setOf_cells_subset (Finset.range N ×ˢ Finset.range M)).subset
      fun μ hμ => YoungDiagram.cells_subset_of_colLen_le_of_rowLen_le
        ((Nat.le_add_right _ _).trans hμ.1) ((Nat.le_add_right _ _).trans hμ.2)
  unfold sectionLabels
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [completedLabels_eq_insert (hN rfl) (hM rfl), ← labelSet_true_true]
    exact key.insert _
  · exact key

section Quotient

variable {D : Type u} [Category.{v} D] [Abelian D] [Linear ℂ D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear ℂ D] [BraidedCategory D] [IsSemisimple D]
  {V : D} {q r : ℂ} {o o' : Bool} {l N M : ℕ}

omit [IsSemisimple D] in
/-- Replacing `q` by `-q⁻¹` keeps the skein parameter. -/
theorem transpose_quotient
    (hK : IsKauffmanQuotient ℂ V (q - q⁻¹) r (1 + (r - r⁻¹) / (q - q⁻¹)))
    (hd : 1 + (r - r⁻¹) / (q - q⁻¹) ≠ 0) :
    IsKauffmanQuotient ℂ V (-q⁻¹ - (-q⁻¹)⁻¹) r (1 + (r - r⁻¹) / (-q⁻¹ - (-q⁻¹)⁻¹)) ∧
      1 + (r - r⁻¹) / (-q⁻¹ - (-q⁻¹)⁻¹) ≠ 0 := by
  rw [show -q⁻¹ - (-q⁻¹)⁻¹ = q - q⁻¹ by rw [inv_neg, inv_inv]; ring]
  exact ⟨hK, hd⟩

/-- The relation of an orthogonal bound up to a common sign of `q` and `r`. -/
theorem exists_sign_of_orthogonal (hb : Bound true l N q r) :
    ∃ γ : ℂ, γ ^ 2 = 1 ∧ γ * r = (γ * q) ^ (N - 1) := by
  rcases hb.2.2 with rfl | ⟨⟨j, rfl⟩, rfl⟩
  · exact ⟨1, one_pow 2, by rw [one_mul, one_mul]⟩
  · exact ⟨-1, by norm_num, by
      rw [Nat.add_sub_cancel, neg_mul_neg, one_mul, neg_one_mul, (even_two_mul j).neg_pow]⟩

/-- An orthogonal bound of a finite quotient is at least three. -/
theorem three_le_of_orthogonal (hl : IsPrimitiveRoot (q ^ 2) l) (hb : Bound true l N q r)
    (hK : IsKauffmanQuotient ℂ V (q - q⁻¹) r (1 + (r - r⁻¹) / (q - q⁻¹)))
    (hfin : (GrothendieckRing.simpleClasses D).Finite) : 3 ≤ N := by
  obtain ⟨h1, h2, h3⟩ := hb
  by_contra hlt
  obtain rfl : N = 2 := by omega
  obtain rfl : r = q := h3.elim (fun e => by simpa using e) fun e => absurd e.1 (by decide)
  exact infinite_simpleClasses hK.kink_ne_zero (hl.ne_one (by omega)) hK hfin

/-- The labels for an orthogonal bound on the columns and a symplectic one on the rows. -/
theorem exists_marked_true_false
    (hK : IsKauffmanQuotient ℂ V (q - q⁻¹) r (1 + (r - r⁻¹) / (q - q⁻¹)))
    (hd : 1 + (r - r⁻¹) / (q - q⁻¹) ≠ 0) (hl : IsPrimitiveRoot (q ^ 2) l)
    (hb : Bound true l N q r) (hb' : Bound false l M q (-r⁻¹)) :
    HasMarkedLabels (labelSet true false N M) V := by
  have hlM := order_eq_exponent_add hl hb hb'
  have hN := hb.1
  simp only [exponent] at hlM
  obtain ⟨γ, hγ, hγr⟩ := exists_sign_of_orthogonal hb
  have h1 : (γ * q) ^ l = 1 := by
    rw [show l = N - 1 + (2 * M + 1) by omega, pow_add, ← hγr, mul_pow, ← neg_inj.1 hb'.2,
      pow_succ, pow_mul, hγ, one_pow, one_mul]
    linear_combination r * r⁻¹ * hγ + mul_inv_cancel₀ hK.kink_ne_zero
  rw [labelSet_true_false]
  refine exists_marked_orthoSymplectic hK hd hγ ?_ hγr (hb.odd_of_symplectic hl hb')
    (pos_of_symplecticBound hl (by rwa [add_comm]) (Or.inr hb'))
  rw [show N + 2 * M = l by omega]
  exact isPrimitiveRoot_of_pow_eq_one (by rwa [mul_pow, hγ, one_mul]) h1

/-- The labels for two orthogonal bounds. -/
theorem exists_marked_completed
    (hK : IsKauffmanQuotient ℂ V (q - q⁻¹) r (1 + (r - r⁻¹) / (q - q⁻¹)))
    (hd : 1 + (r - r⁻¹) / (q - q⁻¹) ≠ 0) (hl : IsPrimitiveRoot (q ^ 2) l)
    (hb : Bound true l N q r) (hb' : Bound true l M q (-r⁻¹)) (hN : 3 ≤ N) (hM : 3 ≤ M) :
    HasMarkedLabels (completedLabels N M) V := by
  have hlM := order_eq_exponent_add hl hb hb'
  simp only [exponent] at hlM
  obtain ⟨γ, hγ, hγr⟩ := exists_sign_of_orthogonal hb
  have hs : Even M → (γ * q) ^ (N + M - 2) = -1 := fun ⟨j, hj⟩ => by
    have e : -r⁻¹ = q ^ (M - 1) :=
      hb'.2.2.resolve_right fun h => Nat.not_even_iff_odd.2 h.1 ⟨j, hj⟩
    rw [show N + M - 2 = N - 1 + (2 * (j - 1) + 1) by omega, pow_add, ← hγr, mul_pow,
      show q ^ (2 * (j - 1) + 1) = -r⁻¹ by rw [e]; congr 1; omega, pow_succ, pow_mul, hγ, one_pow,
      one_mul]
    linear_combination -(r * r⁻¹) * hγ - mul_inv_cancel₀ hK.kink_ne_zero
  exact exists_marked_orthogonal hK hd hγ
    (by rwa [show N + M - 2 = l by omega, mul_pow, hγ, one_mul]) hγr hs hN hM

/-- **The labels of a finite quotient.** With bounds `N` and `M` of any kinds the simple objects are
labelled by the set of these bounds, the generator by the one box. -/
theorem exists_marked
    (hK : IsKauffmanQuotient ℂ V (q - q⁻¹) r (1 + (r - r⁻¹) / (q - q⁻¹)))
    (hd : 1 + (r - r⁻¹) / (q - q⁻¹) ≠ 0) (hl : IsPrimitiveRoot (q ^ 2) l)
    (hb : Bound o l N q r) (hb' : Bound o' l M q (-r⁻¹))
    (hfin : (GrothendieckRing.simpleClasses D).Finite) :
    HasMarkedLabels (sectionLabels o o' N M) V := by
  obtain ⟨htK, htd⟩ := transpose_quotient hK hd
  obtain ⟨htb, htb', -⟩ := isFusionParameter_transpose hl (by rwa [add_comm]) hb hb'
  have htl := isPrimitiveRoot_neg_inv_sq hl
  have hlM := order_eq_exponent_add hl hb hb'
  cases o <;> cases o'
  · rw [sectionLabels_false, labelSet_false_false]
    simp only [exponent] at hlM
    exact exists_marked_symplectic hK hd (by rwa [show 2 * (N + M + 1) = l by omega]) hb.2
      (pos_of_symplecticBound hl (by rwa [add_comm]) (Or.inl hb))
      (pos_of_symplecticBound hl (by rwa [add_comm]) (Or.inr hb'))
  · rw [sectionLabels_false_left, ← preimage_transpose_labelSet]
    exact (exists_marked_true_false htK htd htl htb htb').transpose
  · rw [sectionLabels_false]
    exact exists_marked_true_false hK hd hl hb hb'
  · rw [sectionLabels, if_pos ⟨rfl, rfl⟩]
    exact exists_marked_completed hK hd hl hb hb' (three_le_of_orthogonal hl hb hK hfin)
      (three_le_of_orthogonal htl htb htK hfin)

end Quotient

/-- **A quotient with two orthogonal bounds.** For `N, M ≥ 3` some category is the quotient at
`r = q ^ (N - 1)`, `q ^ 2` of order `N + M - 2`, with finitely many classes of simple objects,
labelled by the completed set. -/
theorem exists_completed_quotient {N M : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M) :
    ∃ (C : Type u) (_ : Category.{v} C) (_ : Abelian C) (_ : Linear ℂ C) (_ : MonoidalCategory C)
      (_ : MonoidalPreadditive C) (_ : MonoidalLinear ℂ C) (_ : BraidedCategory C)
      (_ : IsSemisimple C) (_ : IsTensor ℂ C) (V : C) (q : ℂ),
      IsPrimitiveRoot (q ^ 2) (N + M - 2) ∧
      1 + (q ^ (N - 1) - (q ^ (N - 1))⁻¹) / (q - q⁻¹) ≠ 0 ∧
      IsKauffmanQuotient ℂ V (q - q⁻¹) (q ^ (N - 1))
        (1 + (q ^ (N - 1) - (q ^ (N - 1))⁻¹) / (q - q⁻¹)) ∧
      (GrothendieckRing.simpleClasses C).Finite ∧ HasMarkedLabels (completedLabels N M) V := by
  obtain ⟨q, -, hp⟩ := exists_isFusionTriple_orthogonalLabels hN hM
  rw [← labelSet_true_true] at hp
  obtain ⟨l, hl, hb, hb'⟩ := exists_bounds_of_isFusionParameter hN hM hp
  have hlv : l = N + M - 2 := by
    rw [order_eq_exponent_add hl hb hb']; simp only [exponent]; omega
  obtain ⟨-, -, -, -, -, -, hd, -⟩ := isFusionParameter_iff.1 hp
  rw [add_comm] at hd
  obtain ⟨C, _, _, _, _, _, _, _, _, _, V, hK⟩ :=
    exists_isKauffmanQuotient_family.{v, u} (o := true) hl (by omega) (by omega : 1 ≤ N) hd
  have h := exists_marked_completed hK hd hl hb hb' hN hM
  have hS := finite_sectionLabels (o := true) (o' := true) (fun _ => hN) fun _ => hM
  exact ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, V, q, hlv ▸ hl, hd, hK,
    h.finite_simpleClasses hS, h⟩

/-- The numbers `q` and `r` determine the kind and the value of a bound. -/
theorem eq_of_bound {q r : ℂ} {l N N' : ℕ} {o o' : Bool} (hl : IsPrimitiveRoot (q ^ 2) l)
    (h : Bound o l N q r) (h' : Bound o' l N' q r) : o = o' ∧ N = N' := by
  obtain ⟨h0, h1, h2, -⟩ := h.eq_pow
  obtain ⟨h0', h1', h2', -⟩ := h'.eq_pow
  have hq : q ≠ 0 := fun e => by
    have h3 := hl.pow_eq_one
    rw [e, zero_pow two_ne_zero, zero_pow (by omega)] at h3
    exact zero_ne_one h3
  have he : exponent o N = exponent o' N' := hl.pow_inj h1 h1' (by
    rw [← pow_mul, ← pow_mul, mul_comm 2, mul_comm 2, pow_mul, pow_mul]
    exact sq_eq_sq_iff_eq_or_eq_neg.2 (by grind))
  have hne (n : ℕ) : q ^ n ≠ -q ^ n := fun e => pow_ne_zero n hq (self_eq_neg.1 e)
  cases o <;> cases o' <;> simp only [exponent] at he
  · exact ⟨rfl, by omega⟩
  · rcases h'.2.2 with e | ⟨⟨j, hj⟩, -⟩
    · exact absurd (e.symm.trans (by rw [h.2, he])) (hne _)
    · omega
  · rcases h.2.2 with e | ⟨⟨j, hj⟩, -⟩
    · exact absurd (e.symm.trans (by rw [h'.2, he])) (hne _)
    · omega
  · have := h.1
    have := h'.1
    exact ⟨rfl, by omega⟩

/-- **The set of a parameter pair** is unique. -/
theorem eq_of_isFusionParameter {S S' : Set YoungDiagram} {q r : ℂ}
    (h : IsFusionParameter S q r) (h' : IsFusionParameter S' q r) : S = S' := by
  obtain ⟨l, N, M, o, p, hl, -, rfl, hb, hc⟩ := isFusionParameter_iff.1 h
  obtain ⟨l', N', M', o', p', hl', -, rfl, hb', hc'⟩ := isFusionParameter_iff.1 h'
  obtain rfl := hl.unique hl'
  obtain ⟨rfl, rfl⟩ := eq_of_bound hl hb hb'
  obtain ⟨rfl, rfl⟩ := eq_of_bound hl hc hc'
  rfl

/-- **Parameter pairs.** The pair `(q, r)` is a parameter pair, of some set of diagrams, if and only
if `q ^ 2` is a primitive root of unity of some order `l`, `r` is up to sign a power of `q` with a
positive exponent less than `l`, and the number `d(X)` is not zero. -/
theorem exists_isFusionParameter_iff {q r : ℂ} :
    (∃ S, IsFusionParameter S q r) ↔ (r - r⁻¹) / (q - q⁻¹) + 1 ≠ 0 ∧
      ∃ l n : ℕ, IsPrimitiveRoot (q ^ 2) l ∧ 0 < n ∧ n < l ∧ (r = q ^ n ∨ r = -q ^ n) := by
  constructor
  · rintro ⟨S, h⟩
    obtain ⟨l, N, M, o, o', hl, hd, -, hb, -⟩ := isFusionParameter_iff.1 h
    obtain ⟨h0, h1, h2, -⟩ := hb.eq_pow
    exact ⟨hd, l, _, hl, h0, h1, h2⟩
  · rintro ⟨hd, l, n, hl, h0, h1, hr⟩
    obtain ⟨o, N, hb⟩ : ∃ o N, Bound o l N q r := by
      rcases hr with hr | hr
      · exact ⟨true, n + 1, by omega, by omega, Or.inl hr⟩
      · rcases n.even_or_odd with hn | ⟨j, rfl⟩
        · exact ⟨true, n + 1, by omega, by omega, Or.inr ⟨hn.add_one, hr⟩⟩
        · exact ⟨false, j, by omega, hr⟩
    obtain ⟨o', M, -, -, h⟩ := exists_second_bound hl hd hb
    exact ⟨_, h⟩

/-- **The labels of a fusion category.** Let `(q, r)` be a parameter pair of the set `S`. Let its
fusion category, the quotient of the category of tangles by the Kauffman relations at `q` and `r`,
have finitely many simple objects. By the rule of one box they are labelled by the diagrams of `S`,
or of `completedLabels N M` if `S` is `orthogonalLabels N M`, and the generator has the label of one
box. -/
theorem exists_isBoxRuleLabelling_of_isFusionParameter {D : Type u} [Category.{v} D] [Abelian D]
    [Linear ℂ D] [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear ℂ D]
    [BraidedCategory D] [IsSemisimple D] {V : D} {S : Set YoungDiagram} {q r : ℂ}
    (hS : IsFusionParameter S q r)
    (hV : IsKauffmanQuotient ℂ V (q - q⁻¹) r (1 + (r - r⁻¹) / (q - q⁻¹)))
    (hD : (GrothendieckRing.simpleClasses D).Finite) :
    ∃ Y : YoungDiagram → D, Nonempty (Y oneBox ≅ V) ∧
      (IsBoxRuleLabelling S Y ∨
        ∃ N M, S = orthogonalLabels N M ∧ IsBoxRuleLabelling (completedLabels N M) Y) := by
  obtain ⟨l, N, M, o, o', hl, hd, rfl, hb, hb'⟩ := isFusionParameter_iff.1 hS
  obtain ⟨Y, hY, hYV⟩ := exists_marked hV (by rwa [add_comm]) hl hb hb' hD
  refine ⟨Y, hYV, ?_⟩
  rw [sectionLabels] at hY
  split_ifs at hY with ho
  · exact Or.inr ⟨N, M, by rw [ho.1, ho.2, labelSet_true_true], hY⟩
  · exact Or.inl hY

end FurtherTheory.AssociatedFusion
