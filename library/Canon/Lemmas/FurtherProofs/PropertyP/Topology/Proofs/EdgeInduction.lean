/-
Induction over a part of the edge of a side with copies of pieces with reaching rims.
-/
import Canon.Lemmas.FloerLinks.Detection.Hierarchy.Proofs.ReachInduction
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.Rim
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.SheetCopy

/-!
# Induction over the edge of a side

If the components of a side are copies of pieces with sheets whose rims can be reached from the
sutures, the part of the edge where `Im E` has one sign is reached from the points with `E = -1`
across the points where a map `G` is `1`, if on the edge `G` is `1` where the sheet map is, with the
same sign next to these points.

## Main results

* `FurtherProofs.PropertyP.HasSheetCopies.hasEdgeInduction`
-/

noncomputable section

open Set Filter Function Topology Complex Canon Canon.Sutured
open scoped Manifold ContDiff ComplexConjugate

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {h : N → ℝ} {E G Ψ : N → ℂ} {A : Set (Σ P : PlacedPiece, P.space → ℂ)}

/-- Where the signs of the copies and the sheets are reversed. -/
private theorem HasSheetCopies.conj (hc : HasSheetCopies A h E Ψ) :
    HasSheetCopies A h (fun x => conj (E x)) fun x => conj (Ψ x) := fun y hy => by
  obtain ⟨p, hp, W, j, a, H, hyj⟩ := hc y hy
  refine ⟨p, hp, W, j, -a, { H with
    sq_eq_one := by rw [neg_sq, H.sq_eq_one]
    sign_iff := fun x hx => ?_
    re_eq := H.re_eq
    im_eq := fun x hx => ?_ }, hyj⟩
  · rw [conj_im, neg_mul_neg, neg_eq_zero]
    exact H.sign_iff x hx
  · rw [conj_im, H.im_eq x hx, neg_mul]

/-- The induction for one sign. -/
private theorem HasSheetCopies.hasEdgeInduction_one (hc : HasSheetCopies A h E Ψ)
    (hh : Chartwise.IsCompactSide h) (hE1 : ∀ x, ‖E x‖ = 1) (hE : ∀ x, 0 ≤ h x → (E x).re < 0)
    (hA : ∀ p ∈ A, p.1.piece.IsSheet p.2 ∧ p.1.piece.HasReachingRim p.2 ∧ p.1.piece.HasEdgeSutures)
    (hG1 : ∀ x, h x = 0 → (G x = 1 ↔ Ψ x = 1))
    (hGneg : ∀ x, h x = 0 → Ψ x = 1 → (E x).im < 0 → ∀ᶠ y in 𝓝 x, h y = 0 → (Ψ y).im < 0 →
      (G y).im < 0) : HasEdgeInduction h E G := by
  intro O hO hsut hout z hz hzE
  obtain ⟨⟨⟨M, P⟩, φ⟩, hp, W, j, a, H, x, rfl⟩ := hc z hz.ge
  obtain ⟨hφ, hr, hES⟩ := hA _ hp
  have hjc : Continuous j := H.isLocalDiffeomorph.contMDiff.continuous
  have ha : a ≠ 0 := fun h0 => by simpa [h0] using H.sq_eq_one
  have hside : ∀ y : M, y ∈ P.edge → ∃ hy : y ∈ W, h (j ⟨y, hy⟩) = 0 := fun y hy =>
    have hyW := H.side_subset (show y ∈ P.side from hy.ge)
    ⟨hyW, H.height_eq_zero hh.contMDiff.continuous (x := ⟨y, hyW⟩) hy⟩
  -- the open set in the manifold that holds the piece
  set O' : Set M := Subtype.val '' (j ⁻¹' O)
  have hO' : IsOpen O' := W.isOpen.isOpenMap_subtype_val _ (hO.preimage hjc)
  have hmem : ∀ y : W, (y : M) ∈ O' ↔ j y ∈ O := fun y =>
    ⟨fun ⟨w, hw, hwy⟩ => Subtype.ext hwy ▸ hw, fun hy => ⟨y, hy, rfl⟩⟩
  have hev : ∀ {y : W} {p : N → Prop}, (∀ᶠ w in 𝓝 (j y), p w) →
      ∀ᶠ w in 𝓝 (y : M), ∃ hw : w ∈ W, p (j ⟨w, hw⟩) := fun {y p} hp => by
    have h1 : ∀ᶠ w : W in 𝓝 y, p (j w) := hjc.continuousAt.eventually hp
    rw [← W.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq y, eventually_map]
    exact h1.mono fun w hw => ⟨w.2, hw⟩
  have hΨ : ∀ y : W, (y : M) ∈ P.edge → (Ψ (j y) = 1 ↔ φ y = 1) ∧
      (Ψ (j y)).im = a * (φ y).im := fun y hy => by
    have h1 : (y : M) ∈ P.side := hy.ge
    refine ⟨?_, H.im_eq y h1⟩
    rw [Complex.ext_iff, Complex.ext_iff, H.re_eq y h1, H.im_eq y h1, one_im,
      mul_eq_zero_iff_left ha]
  have hsgn : ∀ y : W, (y : M) ∈ P.edge → (0 < a * P.sign y ↔ (E (j y)).im < 0) ∧
      (a * P.sign y = 0 ↔ (E (j y)).im = 0) := fun y hy => by
    obtain ⟨h1, h2⟩ := H.sign_iff y hy
    refine ⟨?_, (mul_eq_zero_iff_left ha).trans h2⟩
    rcases sq_eq_one_iff.1 H.sq_eq_one with rfl | rfl
    · rwa [one_mul, ← one_mul (E (j y)).im]
    · rw [neg_one_mul, neg_lt_zero] at h1
      rw [neg_one_mul, neg_pos, ← not_le, ← not_le, le_iff_lt_or_eq, le_iff_lt_or_eq, h1, eq_comm,
        h2, eq_comm (a := (0 : ℝ))]
  have hle : ∀ y : W, (y : M) ∈ P.edge → (0 ≤ a * P.sign y ↔ (E (j y)).im ≤ 0) :=
    fun y hy => by
      rw [le_iff_lt_or_eq, le_iff_lt_or_eq, eq_comm]
      exact or_congr (hsgn y hy).1 (hsgn y hy).2
  have hx : (x : M) ∈ P.edge := H.mem_edge hh hz
  refine (hmem x).1 (hr.induction hφ hES (sq_eq_one_iff.1 H.sq_eq_one) (O := O')
    (fun y hy => ?_) (fun y hy hy0 hyr => ?_) (fun y hy hy0 hfreq => ?_) ⟨hx, (hle x hx).2 hzE⟩)
  · obtain ⟨hyW, hj0⟩ := hside y hy.1
    have h1 : E (j ⟨y, hyW⟩) = -1 := (eq_neg_one_iff (hE1 _) (hE _ hj0.ge)).2
      ((H.sign_iff ⟨y, hyW⟩ hy.1).2.1 hy.2)
    exact eventually_nhdsWithin_of_eventually_nhds
      (hO'.mem_nhds ((hmem ⟨y, hyW⟩).2 (hsut _ hj0 h1)))
  · obtain ⟨hyW, hj0⟩ := hside y hy
    refine eventually_nhdsWithin_of_eventually_nhds ?_
    by_cases hyO : y ∈ O'
    · filter_upwards [hO'.mem_nhds hyO] with w hw using iff_of_true hw hyO
    · refine (hev (y := ⟨y, hyW⟩) (hout _ hj0 ((hle ⟨y, hyW⟩ hy).1 hy0)
        (mt (hmem ⟨y, hyW⟩).2 hyO))).mono fun w ⟨hw, hwO⟩ => iff_of_false (fun h1 => hwO
          (fun h2 => absurd ⟨hy, ((hΨ ⟨y, hyW⟩ hy).1.1 ((hG1 _ hj0).1 h2))⟩ hyr)
          ((hmem ⟨w, hw⟩).1 h1)) hyO
  · obtain ⟨hyW, hj0⟩ := hside y hy.1
    by_cases hyO : y ∈ O'
    · exact eventually_nhdsWithin_of_eventually_nhds (hO'.mem_nhds hyO)
    have h1 : (E (j ⟨y, hyW⟩)).im < 0 := (hsgn ⟨y, hyW⟩ hy.1).1.1 hy0
    have h2 := hGneg _ hj0 ((hΨ ⟨y, hyW⟩ hy.1).1.2 hy.2) h1
    have h3 := hev (y := ⟨y, hyW⟩) (h2.and (hout _ hj0 h1.le (mt (hmem ⟨y, hyW⟩).2 hyO)))
    obtain ⟨w, ⟨hwO, hwe, hwφ⟩, hw, h4, h5⟩ :=
      ((frequently_nhdsWithin_iff.1 hfreq).and_eventually h3).exists
    refine absurd ((hmem ⟨w, hw⟩).1 hwO) (h5 fun _ => h4 (hside w hwe).2 ?_)
    rw [(hΨ ⟨w, hw⟩ hwe).2]
    exact hwφ

/-- **Induction over the edge of a side**, for both signs. -/
theorem HasSheetCopies.hasEdgeInduction (hc : HasSheetCopies A h E Ψ) (T : TurnsOutside h E)
    (hA : ∀ p ∈ A, p.1.piece.IsSheet p.2 ∧ p.1.piece.HasReachingRim p.2 ∧ p.1.piece.HasEdgeSutures)
    (hG1 : ∀ x, h x = 0 → (G x = 1 ↔ Ψ x = 1))
    (hGneg : ∀ x, h x = 0 → Ψ x = 1 → (E x).im < 0 → ∀ᶠ y in 𝓝 x, h y = 0 → (Ψ y).im < 0 →
      (G y).im < 0)
    (hGpos : ∀ x, h x = 0 → Ψ x = 1 → 0 < (E x).im → ∀ᶠ y in 𝓝 x, h y = 0 → 0 < (Ψ y).im →
      0 < (G y).im) :
    HasEdgeInduction h E G ∧ HasEdgeInduction h (fun x => conj (E x)) fun x => conj (G x) := by
  have h1 : ∀ z : ℂ, conj z = 1 ↔ z = 1 := fun z => by
    rw [← map_one conj, (starRingEnd ℂ).injective.eq_iff, map_one]
  refine ⟨hc.hasEdgeInduction_one T.isCompactSide T.norm_eq_one T.re_neg hA hG1 hGneg,
    hc.conj.hasEdgeInduction_one T.isCompactSide (fun x => (norm_conj _).trans (T.norm_eq_one x))
      T.re_neg hA (fun x hx => (h1 _).trans ((hG1 x hx).trans (h1 _).symm)) fun x hx hΨ hE => ?_⟩
  simp only [conj_im, neg_lt_zero] at hE ⊢
  exact hGpos x hx ((h1 _).1 hΨ) hE

end FurtherProofs.PropertyP

end
