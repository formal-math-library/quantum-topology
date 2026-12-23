/-
The numbers for necks of higher genus are sums of exponentials.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.ConjNeck
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.EvenComplexity
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.SeparatedSheets
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.RateSums

/-!
# Rates of necks of higher genus

A neck around a surface of genus `k + 1` is replaced by `k` necks of genus two.  So the numbers with
copies of this surface are sums of exponentials, whose rates are sums of `k` rates of necks of genus
two.

## Main results

* `FurtherProofs.PropertyP.HasTrades.sequenceForm_eq_zero`
-/

open scoped Manifold ContDiff Quaternion Polynomial
open Set Function Manifold TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

/-- **The numbers with copies of a surface** are sums of exponentials. -/
theorem HasTrades.sequenceForm_eq_zero {n : Counting} (ht : HasTrades n) (hn : IsInvariant n)
    (hv : VanishesOnTori n) {B : BandedSurface} {R : ℚ} (hB : B.neck.HasRate n R) (hR : R ≠ 0)
    {K : SurfaceNeck} {X : TwistedSpace} {k : K.piece → X.toPiece} (hk : Piece.IsPart k)
    {u : K → ℍ[ℝ]} (hu : ContMDiff (𝓡 2) 𝓘(ℝ, ℍ[ℝ]) ∞ u) (hu1 : ∀ s, u s * u s = -1)
    (huk : Piece.CarriesField k (fun x => u (K.base x).2) X.complexField) (hX : X.IsConnected)
    {l : List (Place X.toPiece)} (hl : IsSeparated l) (hlk : ∀ p ∈ l, Disjoint p.zeros (range k))
    (p : ℂ[X]) : sequenceForm (fun m => n X (K.places hk m ++ l))
      ((∏ r ∈ rateSums R K.complexity, (Polynomial.X - Polynomial.C r)) * p) = 0 := by
  obtain ⟨j, hj⟩ := K.exists_complexity_eq
  rw [hj, rateSums_two_mul]
  obtain rfl | hj0 := eq_or_ne j 0
  · have h1 : sumsOf (rateSet R) 0 = {0} := by simp [sumsOf]
    rw [h1, Finset.prod_singleton, map_zero, sub_zero]
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [mul_add, map_add, hp, hq, add_zero]
    | monomial m a =>
      rw [Polynomial.X_mul_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
        ← Polynomial.smul_eq_C_mul, map_smul, sequenceForm_X_pow,
        hv.places_eq_zero hn (by simpa using hj) hX hk hl hlk, Int.cast_zero, smul_zero]
  have : NeZero j := ⟨hj0⟩
  obtain ⟨B', hB', G, v, hK⟩ := K.exists_isModel hj B
  have hB'R : B'.neck.HasRate n R := by
    rcases hB' with rfl | rfl
    · exact hB
    · exact hB.reframe_neg hn
  obtain ⟨U, hU⟩ := exists_isPlug
  obtain ⟨f, F, hF, hFt, w, hf, h1⟩ := ht hU hK hu hu1
  obtain ⟨Y, κ', V, hV, ι, hY, h2, -⟩ := h1 hX hk huk
  obtain ⟨a, ha, h3⟩ := h2.exists_number_eq (hU := hU) hn hv hK hf hX hY hk
  -- the other insertions lie in both spaces
  have hval : Piece.IsPart (X := X.toPiece.restrict V hV) (Subtype.val : V → X.toPiece) :=
    (Piece.isEmbedding_val V hV).isPart
  obtain ⟨l', h4, h5⟩ := Place.exists_comap hval (l := l) fun p hp x hx => by
    refine ⟨⟨x, h2.coe_eq.ge ?_⟩, rfl⟩
    rintro ⟨y, -, rfl⟩
    exact disjoint_left.1 (hlk p hp) hx ⟨G y, rfl⟩
  let l₁ := l'.map (Place.map hval)
  let l₂ := l'.map (Place.map h2.isPart)
  have h6 : List.Forall₂ (Place.IsImage (X := X.toPiece.restrict V hV)
      (Subtype.val : V → X.toPiece)) l' l₁ :=
    List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun p _ => p.isImage_map _)
  have h7 : List.Forall₂ (Place.IsImage ι) l' l₂ :=
    List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun p _ => p.isImage_map _)
  have hl' : IsSeparated l' :=
    (IsSeparated.of_isImage hval h6).2 (hn.append_congr hX (m := []) h4 hl).1
  have hl₂ : IsSeparated l₂ := (IsSeparated.of_isImage h2.isPart h7).1 hl'
  have hlk₁ : ∀ p ∈ l₁, Disjoint p.zeros (range k) := fun p hp => disjoint_left.2
    ((Place.forall_zeros_iff h6 (P := (· ∉ range k))).2
      (h5 _ fun p hp x hx => disjoint_left.1 (hlk p hp) hx) p hp)
  let S := (B'.slab hU j).map h2.isPart_piece
  have hlS : ∀ p ∈ l₂, Disjoint p.zeros S.region := fun p hp => disjoint_left.2
    ((Place.forall_zeros_iff h7 (P := (· ∉ S.region))).2 (fun p hp x hx ⟨y, hy, hyx⟩ => by
      have h8 : B'.time hU.isPlaneFun j y + 1 / 2 ∈ Ioo 0 1 := hy
      have h9 : |B'.time hU.isPlaneFun j y| ≤ 4 :=
        abs_le.2 ⟨by linarith [h8.1], by linarith [h8.2]⟩
      exact h2.range_eq.le ⟨x, rfl⟩ ⟨y, h9, hyx⟩) p hp)
  have hf : S.IsFree l₂ (slotTime 0) 1 := fun p hp x hx hxS =>
    (disjoint_left.1 (hlS p hp) hx hxS).elim
  -- the other space contains necks of genus two
  obtain ⟨c, hcs⟩ := B'.exists_isSheets hU j
  choose E hE using BandedSurface.exists_isNeckAngle hcs h2.isPart_piece
  obtain ⟨F', hF'⟩ := BandedSurface.exists_angle hU j h2.isPart_piece
  have h8 (q : ℂ[X]) : insertionForm n S l₂ E (Polynomial.aeval (∑ i, MvPolynomial.X i) q) =
      a * sequenceForm (fun m => n X (K.places hk m ++ l)) q := by
    induction q using Polynomial.induction_on' with
    | add q r hq hr => rw [map_add, map_add, map_add, hq, hr, mul_add]
    | monomial m b =>
      have h9 := h3 l' l₁ l₂ hl' h6 h7 hlk₁ F' hF' m
      rw [← (hn.append_congr hX h4 (m := K.places hk m) (Slab.isSeparated_places hl
        fun p hp x hx hxS _ => disjoint_left.1 (hlk p hp) hx (image_subset_range _ _ hxS))).2] at h9
      rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul, map_smul, map_smul,
        map_smul, map_pow, Polynomial.aeval_X, insertionForm_sum_pow hn hY hl₂ hf
          (BandedSurface.isHomotopic_prod hcs h2.isPart_piece hE hF') m, sequenceForm_X_pow,
        smul_eq_mul, smul_eq_mul, mul_left_comm]
      exact congrArg (b * ·) (by exact_mod_cast congrArg (Rat.cast : ℚ → ℂ) h9)
  have h9 := map_aeval_sum_eq_zero (T := rateSet R) ⟨0, mem_rateSet.2 (.inl rfl)⟩
    (insertionForm n S l₂ E) (fun i p => ?_) p
  · rw [h8] at h9
    exact (mul_eq_zero.1 h9).resolve_left (by exact_mod_cast ha)
  · have h10 := hn.insertionForm_mul_eq_zero hY hE (fun i j hij => ?_) hl₂ hlS (i := i)
      (P := ∏ r ∈ rateSet R, (Polynomial.X - Polynomial.C r)) (fun l hl hlk q =>
        hB'R.sequenceForm_eq_zero hR (hE i).isPart hY hl hlk q) p
    · simpa only [map_prod, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
        MvPolynomial.algebraMap_eq] using h10
    · show Disjoint (range (κ' ∘ c i)) (range (κ' ∘ c j))
      rw [range_comp, range_comp]
      exact (disjoint_image_iff h2.isPart_piece.injective).2 (hcs.disjoint hij)

end FurtherProofs.PropertyP
