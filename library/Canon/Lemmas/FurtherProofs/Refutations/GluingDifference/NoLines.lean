/-
Fibre integrals between spaces of residual fields of one size.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Closed
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.LaplacianFrame
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Pushforward
import Canon.FieldTheoryResults.BVBFV.StateSpace

/-!
# Fibre integrals without lines

A fibre integral between spaces with equally many residual coordinates has no lines: it is the
substitution of the coordinates.  On boundary fields alone it is the given functional, and as the
substitution keeps the pairing, it keeps the Laplacian of the residual fields.

## Main results

* `FurtherProofs.sum_pairingSign_congruence`: the sum over conjugate pairs.
* `FurtherProofs.fibreIntegral_fields`: the value on boundary fields.
* `FurtherProofs.fibreIntegral_laplacian`: the Laplacian on boundary fields.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical
open BVBFV QuantisationTheory.BVBFV
open FieldTheoryResults.BVBFV hiding pairingSign

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs

variable {ι ρ ρ' : Type} [Fintype ι] [Fintype ρ] [Fintype ρ'] {n : ℕ} {deg : ρ → ℕ} {deg' : ρ' → ℕ}
  {M : Bool × ι × ρ' → Bool × ι × ρ → ℝ}

/-- **The sum over conjugate pairs** of coordinates is the same after a substitution that keeps
the pairing. -/
theorem sum_pairingSign_congruence
    (hdeg : ∀ x y, coordinateDegree deg y ≠ coordinateDegree deg' x → M x y = 0)
    (hpair : ∀ x x', coordinatePairing n deg (M x) (M x') = pairingMatrix n deg' x x')
    (σ : Bool × ι × ρ' ≃ Bool × ι × ρ) {A : Type} [AddCommGroup A] [Module ℝ A]
    (Φ : Bool × ι × ρ → Bool × ι × ρ → A)
    (hΦ : ∀ y z, coordinateDegree deg y + coordinateDegree deg z = -1 → Φ y z = Φ z y) :
    ∑ i, ∑ t, pairingSign n (deg' t) •
        ∑ y, ∑ z, (M (false, i, t) y * M (true, i, t) z) • Φ y z =
      ∑ i, ∑ r, pairingSign n (deg r) • Φ (false, i, r) (true, i, r) := by
  have hsum : ∀ {p : Type} (d : p → ℕ) (i : ι) (t : p),
      coordinateDegree d (true, i, t) + coordinateDegree d (false, i, t) = -1 := fun d i t => by
    simp [coordinateDegree]
  let B : Matrix (Bool × ι × ρ') (Bool × ι × ρ) ℝ := Matrix.of M
  let T : Matrix (Bool × ι × ρ) (Bool × ι × ρ') ℝ := pairingMatrix (ι := ι) n deg * B.transpose
  have h1 : B * T = pairingMatrix (ι := ι) n deg' := by
    ext x x'
    rw [← hpair, ← pairingMatrix_apply_pairing]
    simp only [T, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, B, Matrix.of_apply]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring
  let X : Matrix (Bool × ι × ρ) (Bool × ι × ρ') ℝ := T * pairingMatrix (ι := ι) n deg'
  have h2 : B * X = 1 := by
    rw [← Matrix.mul_assoc, h1, pairingMatrix_mul_self]
  rw [Matrix.mul_eq_one_comm_of_equiv σ] at h2
  have hP : pairingMatrix (ι := ι) n deg = B.transpose * pairingMatrix (ι := ι) n deg' * B := by
    rw [← Matrix.one_mul (B.transpose * pairingMatrix (ι := ι) n deg' * B),
      ← pairingMatrix_mul_self (ι := ι) n deg]
    simp only [X, T, Matrix.mul_assoc] at h2 ⊢
    rw [h2, Matrix.mul_one]
  rw [sum_pairingSign_smul n deg Φ fun i r => hΦ _ _ (hsum deg i r), hP, sum_smul_congruence,
    ← sum_pairingSign_smul n deg' (fun a b => ∑ y, ∑ z, (B a y * B b z) • Φ y z) fun i t => ?_]
  · rfl
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    by_cases hy : coordinateDegree deg y = coordinateDegree deg' (false, i, t)
    swap; · simp [B, hdeg _ _ hy]
    by_cases hz : coordinateDegree deg z = coordinateDegree deg' (true, i, t)
    swap; · simp [B, hdeg _ _ hz]
    rw [mul_comm, hΦ z y (by rw [hy, hz, hsum])]

section Fibre

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {aPart : Set N}
  {F : List (compositeSpace n N ι ρ aPart deg).Point → StateRing}
  {Ψ₀ : List (compositeSpace n N ι ρ' aPart deg').Point → StateRing} {κ : LaurentSeries ℂ}

/-- A boundary field as a variable beside residual coordinates. -/
def fieldPoint {τ : Type} (d : τ → ℕ) (a : Σ c : FieldKind ι, KindForms n N aPart c) :
    (compositeSpace n N ι τ aPart d).Point :=
  ⟨Sum.inr a.1, a.2⟩

/-- The unit vector of a residual coordinate. -/
def unitPoint {τ : Type} (d : τ → ℕ) (y : Bool × ι × τ) : (compositeSpace n N ι τ aPart d).Point :=
  ⟨Sum.inl y, (1 : ℝ)⟩

/-- **A fibre integral between spaces of one size** has no lines. -/
theorem exists_eq_of_isFibreIntegral
    (hcard : Fintype.card (Bool × ι × ρ') = Fintype.card (Bool × ι × ρ))
    (h : ∃ L, IsFibreIntegral n aPart deg deg' M L F Ψ₀ κ) :
    Nonempty (Bool × ι × ρ' ≃ Bool × ι × ρ) ∧
      ∃ (de : Fin 0 → ℤ) (e : Fin 0 → Bool × ι × ρ → ℝ), ∀ l, Ψ₀ l =
        comap (fibreMap n aPart deg deg' de e M) F (l.map fun x => ⟨Sum.inl x.1, x.2⟩) := by
  obtain ⟨_, m, de, e, f, σ, q, g, -, -, -, -, -, -, -, -, -, -, -, hFg, hΨ, -⟩ := h
  obtain rfl : m = 0 := by
    have h := Fintype.card_congr σ
    rw [Fintype.card_sum, Fintype.card_sum, hcard] at h
    simpa using h
  refine ⟨Fintype.card_eq.1 hcard, de, e, fun l => ?_⟩
  have hq0 : seriesQuadratic de q (compositeSpace n N ι ρ' aPart deg') = 0 := by
    funext l
    unfold seriesQuadratic
    split
    next r _ _ _ => exact r.elim0
    next => rfl
  rw [hq0, exp_zero', one_mul'] at hFg
  refine PowerSeries.ext fun K => ?_
  obtain ⟨M, hM⟩ := (eventually_coeff_truncatedExpectation hΨ l K).and
    (Filter.eventually_ge_atTop 1) |>.exists
  rw [hM.1, truncatedExpectation, map_sum, Finset.sum_eq_single 0]
  · rw [hFg]
    simp [wickCoefficient, constantCoefficient, hbarMonomial]
  · intro j _ hj
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [Function.iterate_succ_apply']
    simp [seriesContraction]
  · exact fun h0 => absurd (Finset.mem_range.2 hM.2) h0

section Substitution

variable {m : ℕ} {de : Fin m → ℤ} {e : Fin m → Bool × ι × ρ → ℝ}

omit [Fintype ρ'] in
/-- The substitution does not change boundary fields. -/
theorem comap_fibreMap_fields (F : List (compositeSpace n N ι ρ aPart deg).Point → StateRing)
    (k : List (Σ c : FieldKind ι, KindForms n N aPart c)) :
    comap (fibreMap n aPart deg deg' de e M) F
        ((k.map (fieldPoint deg')).map fun x => ⟨Sum.inl x.1, x.2⟩) =
      F (k.map (fieldPoint deg)) := by
  induction k generalizing F with
  | nil => simp
  | cons a k ih =>
    simp only [List.map_cons, comap_cons]
    rw [show (fibreMap n aPart deg deg' de e M).apply ⟨Sum.inl (fieldPoint deg' a).1,
      (fieldPoint deg' a).2⟩ = [fieldPoint deg a] from rfl, List.map_singleton,
      List.sum_singleton, ih]
    rfl

omit [Fintype ρ'] in
/-- The substitution of a residual unit vector. -/
theorem comap_fibreMap_unitPoint (hF : F ∈ formalFunctionals _ StateRing)
    (hdeg : ∀ x y, coordinateDegree deg y ≠ coordinateDegree deg' x → M x y = 0)
    (x : Bool × ι × ρ')
    (l : List ((compositeSpace n N ι ρ' aPart deg').prod (lineSpace de)).Point) :
    comap (fibreMap n aPart deg deg' de e M) F
        (⟨Sum.inl (unitPoint deg' x : (compositeSpace n N ι ρ' aPart deg').Point).1,
          (unitPoint deg' x : (compositeSpace n N ι ρ' aPart deg').Point).2⟩ :: l) =
      ∑ y, M x y • comap (fibreMap n aPart deg deg' de e M) (insertion (unitPoint deg y) F) l := by
  set L := fibreMap n aPart deg deg' de e M
  have h : ∀ y, comap L (insertion (⟨Sum.inl y, M x y • (1 : ℝ)⟩ :
      (compositeSpace n N ι ρ aPart deg).Point) F) l =
        M x y • comap L (insertion (unitPoint deg y) F) l := fun y => by
    rw [show insertion (⟨Sum.inl y, M x y • (1 : ℝ)⟩ : (compositeSpace n N ι ρ aPart deg).Point) F =
      algebraMap ℝ StateRing (M x y) • insertion (unitPoint deg y) F from funext fun k =>
        (hF.2.1 [] k (Sum.inl y) (M x y) (1 : ℝ)).trans (Algebra.smul_def _ _), comap_smul]
    exact (Algebra.smul_def _ _).symm
  rw [comap_cons, show L.apply ⟨Sum.inl (unitPoint deg' x :
      (compositeSpace n N ι ρ' aPart deg').Point).1, (unitPoint deg' x :
        (compositeSpace n N ι ρ' aPart deg').Point).2⟩ =
      ((Finset.univ.filter fun y => coordinateDegree deg y = coordinateDegree deg' x).toList).map
        fun y => ⟨Sum.inl y, M x y • (1 : ℝ)⟩ from List.map_map, List.map_map]
  simp only [Function.comp_def, h, Finset.sum_map_toList]
  exact Finset.sum_filter_of_ne fun y _ hy =>
    by_contra fun h0 => hy (by rw [hdeg x y h0, zero_smul])

end Substitution

variable (hcard : Fintype.card (Bool × ι × ρ') = Fintype.card (Bool × ι × ρ))
  (h : ∃ L, IsFibreIntegral n aPart deg deg' M L F Ψ₀ κ)
  (k : List (Σ c : FieldKind ι, KindForms n N aPart c))
include hcard h

/-- **On boundary fields** a fibre integral between spaces of one size is the given functional. -/
theorem fibreIntegral_fields : Ψ₀ (k.map (fieldPoint deg')) = F (k.map (fieldPoint deg)) := by
  obtain ⟨-, de, e, hΨ⟩ := exists_eq_of_isFibreIntegral hcard h
  rw [hΨ, comap_fibreMap_fields]

/-- **The Laplacian on boundary fields** of a fibre integral between spaces of one size is that of
the given functional. -/
theorem fibreIntegral_laplacian (hF : F ∈ formalFunctionals _ StateRing)
    (hdeg : ∀ x y, coordinateDegree deg y ≠ coordinateDegree deg' x → M x y = 0)
    (hpair : ∀ x x', coordinatePairing n deg (M x) (M x') = pairingMatrix n deg' x x') :
    ∑ i, ∑ t, pairingSign n (deg' t) • Ψ₀ (unitPoint deg' (false, i, t) ::
        unitPoint deg' (true, i, t) :: k.map (fieldPoint deg')) =
      ∑ i, ∑ r, pairingSign n (deg r) • F (unitPoint deg (false, i, r) ::
        unitPoint deg (true, i, r) :: k.map (fieldPoint deg)) := by
  obtain ⟨⟨σ⟩, de, e, hΨ⟩ := exists_eq_of_isFibreIntegral hcard h
  rw [← sum_pairingSign_congruence hdeg hpair σ (fun y z => F (unitPoint deg y ::
    unitPoint deg z :: k.map (fieldPoint deg))) fun y z hyz => ?_]
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => congrArg _ ?_
    rw [hΨ, List.map_cons, List.map_cons, comap_fibreMap_unitPoint hF hdeg]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [comap_fibreMap_unitPoint (insertion_mem hF _) hdeg, Finset.smul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [comap_fibreMap_fields, smul_smul]
    rfl
  · refine (hF.2.2 [] (k.map (fieldPoint deg)) (unitPoint deg y) (unitPoint deg z)).trans ?_
    rw [show koszulSign StateRing ((compositeSpace n N ι ρ aPart deg).degree (unitPoint deg y).1)
      ((compositeSpace n N ι ρ aPart deg).degree (unitPoint deg z).1) = 1 from ?_, one_mul]
    · rfl
    · obtain ⟨b, i, r⟩ := y
      obtain ⟨b', i', r'⟩ := z
      change koszulSign StateRing (coordinateDegree deg (b, i, r))
        (coordinateDegree deg (b', i', r')) = 1
      rw [show coordinateDegree deg (b', i', r') = -1 - coordinateDegree deg (b, i, r) by omega,
        koszulSign, Int.negOnePow_even _ ?_]
      · simp
      · rw [show ∀ a : ℤ, a * (-1 - a) = -(a * (a + 1)) from fun a => by ring, even_neg]
        exact Int.even_mul_succ_self _

end Fibre

end FurtherProofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
