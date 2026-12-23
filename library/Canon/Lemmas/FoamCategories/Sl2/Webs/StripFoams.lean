/-
Foams in space between webs in a strip are combinations of membranes and dots.
-/
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.Realisations
import Canon.Lemmas.FoamCategories.Sl2.Webs.FoamSums
import Canon.Lemmas.FoamCategories.Sl2.Webs.FoamTransfer
import Canon.Lemmas.FoamCategories.Sl2.Webs.RectangleClosures

/-!
# Foams between webs in a strip

Two webs in a strip have the same ends.  A foam in space between them that is a piece in a disc
can be put into every closed web in which the first one is seen.  In all of them it evaluates like
one and the same combination of membranes and dots, however it is closed off: so foams in space
are combinations of elementary ones.

* `FoamCat.Sl2.SeenAt`: two closed webs in which the two webs are seen.
* `FoamCat.Sl2.IsWeb.exists_mem_frameMatrices`: the matrices of foams between the webs.
* `FoamCat.Sl2.IsWeb.exists_seenAt`: a closed web in which all pairs of heights are seen.
* `FoamCat.Sl2.mem_frameValues_transfer`: one piece of foam in two closed webs.
* `FoamCat.Sl2.IsWeb.exists_universal`: **foams between webs in a strip**, in this closed web.
* `FoamCat.Sl2.IsWeb.exists_mem_frameValues`: one combination for all closed webs.
-/

open PresentedBicategory GlFoam GlFoam.Brick FoamBetween
open MvPolynomial (X)
open scoped Polynomial

noncomputable section

namespace FoamCat.Sl2

variable {m L a N : ℕ} {K : Type} [Field K] {φ : MvPolynomial (Fin 2) ℤ →+* K}
  {g : ∀ H : ℤ × ℤ →₀ ℤ, HeightFamily H 2 → RatFunInt 2} {U : Set (ℝ × ℝ)} {ℓ ℓ' : Labels m}
  {W W' : ℤ × ℤ → ℤ} {H H' : ℤ × ℤ →₀ ℤ}

/-! ### Webs at a place of a closed web -/

/-- Labels are at most `2` wherever a closed web is. -/
theorem isBounded_moveHeight {z : ℤ × ℤ} : IsBounded 2 (moveHeight z H) ↔ IsBounded 2 H := by
  have key : ∀ (z : ℤ × ℤ) {H : ℤ × ℤ →₀ ℤ}, IsBounded 2 H → IsBounded 2 (moveHeight z H) :=
    fun z H h s => by
      have := h (-z + s.1, s.2)
      rwa [← jump_moveHeight z, show (z + (-z + s.1, s.2).1, (-z + s.1, s.2).2) = s by simp] at this
  exact ⟨fun h => by simpa using key (-z) h, key z⟩

/-- The closed web in which a web at the place `z` is replaced by another one. -/
theorem exists_replaced_at (H : ℤ × ℤ →₀ ℤ) (z : ℤ × ℤ) (hN : ∀ p ∉ box N, W' p = W p) :
    ∃ G : ℤ × ℤ →₀ ℤ, ∀ p, G (z + p) = H (z + p) + (W' p - W p) := by
  obtain ⟨G, hG⟩ := exists_replaced (moveHeight (-z) H) hN
  exact ⟨moveHeight z G, fun p => by rw [moveHeight_add_apply, hG, moveHeight_apply, neg_neg]⟩

/-- A closed web has labels at most `2` if a web in it is replaced by another one. -/
theorem IsPlaneWeb.isBounded_at (hW' : IsPlaneWeb W') (hN : ∀ p ∉ box N, W' p = W p) {c : ℤ}
    (z : ℤ × ℤ) (hb : IsBounded 2 H) (hH : ∀ p ∈ box (N + 1), H (z + p) = c + W p)
    (hH' : ∀ p, H' (z + p) = H (z + p) + (W' p - W p)) : IsBounded 2 H' := by
  have hz : ∀ (H : ℤ × ℤ →₀ ℤ) p, moveHeight (-z) H p = H (z + p) := fun H p => by
    rw [moveHeight_apply, neg_neg]
  rw [← isBounded_moveHeight (z := -z)] at hb ⊢
  exact hW'.isBounded hN hb (fun p hp => (hz H p).trans (hH p hp)) fun p => by rw [hz, hz, hH']

/-- Webs between the same labels are the same outside a square. -/
theorem IsWeb.exists_eq_outside (hW : IsWeb ℓ ℓ' W) (hW' : IsWeb ℓ ℓ' W') :
    ∃ N : ℕ, ∀ p ∉ box N, W' p = W p := by
  obtain ⟨r, hr⟩ := hW.straight
  obtain ⟨r', hr'⟩ := hW'.straight
  exact ⟨max r r', fun p hp => (hr' p fun h => hp (box_mono (le_max_right _ _) h)).trans
    (hr p fun h => hp (box_mono (le_max_left _ _) h)).symm⟩

/-- The web of a ladder with further uprights and rows where nothing is drawn. -/
theorem ladderWeb_frame {v : List (Rung m)} (hv : wordAct Rung.act v (some ℓ) = some ℓ')
    (k e s t : ℕ) (i j : ℤ) :
    ladderWeb (padLabels (fun _ => 0 : Labels k) ℓ (fun _ => 0 : Labels e))
      (List.replicate s none ++ (v.map (padRung k e)).map some ++ List.replicate t none) (i, j) =
        ladderWeb ℓ (v.map some) (i - k, j - s) := by
  rw [ladderWeb_replicate, ladderWeb_padLabels hv]
  simp [labelSum]

/-- In a frame with `M` columns and `L` rows, whose uprights go straight on for `a` rows, the closed
webs of `H` and `H'` show the webs `W` and `W'` at the place `z`, and are the same elsewhere. -/
structure SeenAt (M L a : ℕ) (z : ℤ × ℤ) (W W' : ℤ × ℤ → ℤ) (H H' : ℤ × ℤ →₀ ℤ) : Prop where
  /-- The labels are at most `2`. -/
  isBounded : IsBounded 2 H
  /-- The first web is seen. -/
  seen : ∃ c, ∀ i j : ℤ, 0 ≤ i → i ≤ M → -a ≤ j → j ≤ L + a → H (i, j) = c + W (i - z.1, j - z.2)
  /-- It is replaced by the second one. -/
  change : ∀ p, H' (z + p) = H (z + p) + (W' p - W p)

/-- **All foams between webs in a strip** have the matrices of combinations of membranes and dots in
a frame, if it has enough columns and rows on all sides. -/
theorem IsWeb.exists_mem_frameMatrices {θ : ℤ[X] →+* K}
    (hφθ : ∀ s : SymPoly 2 ℤ, φ s.1 = θ (oppositeValue s)) (hφ : φ (X 0) ≠ φ (X 1))
    (h0 : φ (X 0) + φ (X 1) = 0) (hg : IsGauge g) (hW : IsWeb ℓ ℓ' W) (hW' : IsWeb ℓ ℓ' W') :
    ∃ N : ℕ, ∀ k e : ℕ, N ≤ k → N ≤ e → ∃ M : ℕ, ∀ (s L a : ℕ) (U : Set (ℝ × ℝ)), M ≤ s →
      s + M ≤ L → IsLadderDisc (k + m + e) L a U → ∀ H H' : ℤ × ℤ →₀ ℤ,
        SeenAt (k + m + e) L a (k, s) W W' H H' → ∀ (P : LocalTerm 2)
          (V : FoamBetween (web H) (web H')), P.IsRealizedBy U V →
            familyMatrix φ g V ∈ frameMatrices φ (k + m + e) L H H' := by
  obtain ⟨v, n, t, N₁, hv, hN₁, h₁⟩ := hW.exists_isMatrixSum hφ h0
  obtain ⟨v', n', t', N₂, hv', hN₂, h₂⟩ := hW'.exists_isMatrixSum hφ h0
  obtain ⟨N₃, hN₃⟩ := hW.exists_eq_outside hW'
  refine ⟨N₁ + N₂ + N₃ + 2, fun k e hk he => ?_⟩
  obtain ⟨M, hM⟩ := exists_familyMatrix_mem hφθ hφ hg (padLabels (fun _ => 0 : Labels k) ℓ
    (fun _ => 0 : Labels e)) (v.map (padRung k e)) (v'.map (padRung k e))
  refine ⟨N₁ + N₂ + N₃ + 2 + v.length + v'.length + M, fun s L a U hs hL hU H H' hH P V hV => ?_⟩
  obtain ⟨c, hc⟩ := hH.seen
  have hz : ∀ i j : ℤ, ((k : ℤ), (s : ℤ)) + (i - k, j - s) = (i, j) := fun i j => by simp
  have hseen : ∀ n ≤ N₁ + N₂ + N₃ + 2, ∀ p ∈ box n, H (((k : ℤ), (s : ℤ)) + p) = c + W p :=
    fun n hn p hp => by
      rw [mem_box] at hp
      have := hc (k + p.1) (s + p.2) (by omega) (by omega) (by omega) (by omega)
      rw [show ((k : ℤ), (s : ℤ)) + p = (k + p.1, s + p.2) from rfl]
      simpa using this
  have hb' := hW'.isPlaneWeb.isBounded_at hN₃ _ hH.isBounded (hseen _ (by omega)) hH.change
  -- the two ladders
  obtain ⟨G, hG⟩ := exists_replaced_at H (k, s) hN₁
  obtain ⟨G', hG'⟩ := exists_replaced_at H' (k, s) hN₂
  have s₁ := h₁ (k, s) H G c hH.isBounded (hseen _ (by omega)) hG
  have s₂ := h₂ (k, s) H' G' c hb' (fun p hp => by
    rw [hH.change, hseen (N₂ + 1) (by omega) p hp]
    ring) hG'
  have hR : ∀ {n : ℕ}, n ≤ N₁ + N₂ + N₃ + 1 → ∀ p ∈ (((k : ℤ), (s : ℤ)) + ·) '' box n,
      0 < p.1 ∧ p.1 < (k + m + e : ℕ) ∧ 0 < p.2 ∧ p.2 < L := by
    rintro n hn _ ⟨p, hp, rfl⟩
    rw [mem_box] at hp
    simp only [Prod.fst_add, Prod.snd_add]
    omega
  have eG : ∀ i j : ℤ, 0 ≤ i → i ≤ (k + m + e : ℕ) → -a ≤ j → j ≤ L + a →
      G (i, j) = c + ladderWeb ℓ (v.map some) (i - k, j - s) ∧
        G' (i, j) = c + ladderWeb ℓ (v'.map some) (i - k, j - s) := fun i j hi hi' hj hj' => by
    have e₁ := hG (i - k, j - s)
    have e₂ := hG' (i - k, j - s)
    have e₃ := hH.change (i - k, j - s)
    have e₄ := hc i j hi hi' hj hj'
    simp only [hz] at e₁ e₂ e₃
    constructor <;> linarith
  have hred : ∀ w : List (Rung m), (List.replicate s none ++ (w.map (padRung k e)).map some ++
      List.replicate (L - s - w.length) none).reduceOption = w.map (padRung k e) := fun w => by
    rw [List.reduceOption_append, List.reduceOption_append, List.reduceOption_replicate_none,
      List.reduceOption_replicate_none, List.nil_append, List.append_nil, reduceOption_map_some]
  have hlen : ∀ w : List (Rung m), s + w.length ≤ L → (List.replicate s none ++
      (w.map (padRung k e)).map some ++ List.replicate (L - s - w.length) none).length = L :=
    fun w hw => by
      simp only [List.length_append, List.length_replicate, List.length_map]
      omega
  -- nothing is drawn above and below, on the left and on the right
  have hend : ∀ {w : List (Rung m)}, wordAct Rung.act w (some ℓ) = some ℓ' → ∀ i j : ℤ,
      (j ≤ s → ladderWeb ℓ (w.map some) (i - k, j - s) = labelSum ℓ' (i - k).toNat) ∧
        (s + w.length ≤ j → ladderWeb ℓ (w.map some) (i - k, j - s) = labelSum ℓ (i - k).toNat) :=
    fun {w} hw i j => by
      refine ⟨fun hj => ?_, fun hj => ?_⟩
      · rw [ladderWeb, levelLabels_of_nonpos (by rwa [reduceOption_map_some]) (by simp only; omega)]
      · rw [ladderWeb, levelLabels_of_length_le (by simp only [List.length_map]; omega)]
  have hS : IsSurrounding (padLabels (fun _ => 0 : Labels k) ℓ (fun _ => 0 : Labels e))
      (List.replicate s none ++ (v.map (padRung k e)).map some ++
        List.replicate (L - s - v.length) none)
      (List.replicate s none ++ (v'.map (padRung k e)).map some ++
        List.replicate (L - s - v'.length) none) a G G' := by
    refine ⟨shows_of_eq (c := c) (by rw [hred]; exact wordAct_map_padRung hv) fun i j hi hj => ?_,
      shows_of_eq (c := c) (by rw [hred]; exact wordAct_map_padRung hv') fun i j hi hj => ?_,
      fun i j hij => ?_, fun i j hi hi' hj hj' => ?_, fun i j hi hi' hj hj' => ?_⟩
    · rw [hlen _ (by omega)] at hj
      rw [ladderWeb_frame hv, (eG i j (by omega) (by omega) (by omega) (by omega)).1]
    · rw [hlen _ (by omega)] at hj
      rw [ladderWeb_frame hv', (eG i j (by omega) (by omega) (by omega) (by omega)).2]
    · rw [hlen _ (by omega)] at hij
      have e₁ := hG (i - k, j - s)
      have e₂ := hG' (i - k, j - s)
      have e₃ := hH.change (i - k, j - s)
      simp only [hz] at e₁ e₂ e₃
      suffices h : ladderWeb ℓ (v'.map some) (i - k, j - s) =
          ladderWeb ℓ (v.map some) (i - k, j - s) by linarith
      by_cases hi : i ≤ k
      · rw [ladderWeb_of_nonpos _ _ (by omega), ladderWeb_of_nonpos _ _ (by omega)]
      by_cases hi' : k + m ≤ i
      · rw [ladderWeb_of_le (ℓ' := ℓ') (by rwa [reduceOption_map_some]) (by omega),
          ladderWeb_of_le (ℓ' := ℓ') (by rwa [reduceOption_map_some]) (by omega)]
      rcases (by omega : j ≤ s ∨ s + (v.length + v'.length : ℤ) ≤ j) with hj | hj
      · rw [(hend hv' i j).1 hj, (hend hv i j).1 hj]
      · rw [(hend hv' i j).2 (by omega), (hend hv i j).2 (by omega)]
    · rw [(eG i j hi hi' hj (by omega)).1, (eG i 0 hi hi' (by omega) (by omega)).1,
        (hend hv i j).1 (by omega), (hend hv i 0).1 (by omega)]
    · rw [hlen _ (by omega)] at hj hj' ⊢
      rw [(eG i j hi hi' (by omega) hj').1, (eG i L hi hi' (by omega) (by omega)).1,
        (hend hv i j).2 (by omega), (hend hv i L).2 (by omega)]
  have hlen' := hlen v (by omega)
  have hS' := hS.isStraight
  have hall := hM _ _ a U (hred v) (hred v') ((hlen v (by omega)).trans (hlen v' (by omega)).symm)
    (by omega) (by rwa [hlen']) G G' hS
  rw [hlen'] at hS' hall
  refine familyMatrix_mem_of_isMatrixSum hφ hg hU (hR (n := N₁ + N₂) (by omega)) hS'
    (fun i j hij => ?_) hall (s₁.mono (Set.image_mono (box_mono (by omega))))
      (s₂.mono (Set.image_mono (box_mono (by omega)))) hV
  have e := hH.change (i - k, j - s)
  rw [hz, hN₃ _ fun h => hij ?_, sub_self, add_zero] at e
  · exact e
  · rw [mem_box] at h
    simp only at h
    omega

/-! ### All closed webs -/

/-- The uprights of a closed web in which a web is seen go straight on at the rim of a frame with
enough columns and rows. -/
theorem IsWeb.exists_isStraight (hW : IsWeb ℓ ℓ' W) : ∃ N : ℕ, ∀ k e s L a : ℕ, N ≤ k → N ≤ e →
    N ≤ s → s + N ≤ L → ∀ (H : ℤ × ℤ →₀ ℤ) (c : ℤ), (∀ i j : ℤ, 0 ≤ i → i ≤ (k + m + e : ℕ) →
      -a ≤ j → j ≤ L + a → H (i, j) = c + W (i - k, j - s)) → IsStraight (k + m + e) L a H := by
  obtain ⟨r, hr⟩ := hW.straight
  refine ⟨r + 1, fun k e s L a hk he hs hL H c h => ?_⟩
  have key : ∀ i j : ℤ, 0 ≤ i → i ≤ (k + m + e : ℕ) → -a ≤ j → j ≤ L + a →
      (i = 0 ∨ i = (k + m + e : ℕ) ∨ j ≤ 0 ∨ L ≤ j) →
        H (i, j) = c + labelSum (if j < s then ℓ' else ℓ) (i - k).toNat :=
    fun i j hi hi' hj hj' hij => by
      rw [h i j hi hi' hj hj', hr _ fun hp => ?_]
      · simp only [sub_neg]
      · rw [mem_box] at hp
        simp only at hp
        omega
  have hsum : labelSum ℓ' m = labelSum ℓ m := by
    have := hW.sum_eq
    simp only [labelSum, Fin.is_lt, Finset.filter_true]
    exact_mod_cast this.symm
  refine ⟨fun j hj hj' => ?_, fun j hj hj' => ?_, fun i j hi hi' hj hj' => ?_,
    fun i j hi hi' hj hj' => ?_⟩
  · rw [key 0 j (by omega) (by omega) hj hj' (by omega),
      key 0 0 (by omega) (by omega) (by omega) (by omega) (by omega),
      show ((0 : ℤ) - k).toNat = 0 by omega]
    simp [labelSum]
  · rw [key _ j (by omega) le_rfl hj hj' (by omega),
      key _ 0 (by omega) le_rfl (by omega) (by omega) (by omega),
      labelSum_of_le _ (by omega), labelSum_of_le (if (0 : ℤ) < s then ℓ' else ℓ) (by omega)]
    split_ifs <;> simp only [hsum]
  · rw [key i j hi hi' hj (by omega) (by omega), key i 0 hi hi' (by omega) (by omega) (by omega),
      if_pos (by omega), if_pos (by omega)]
  · rw [key i j hi hi' (by omega) hj' (by omega), key i L hi hi' (by omega) (by omega) (by omega),
      if_neg (by omega), if_neg (by omega)]

/-- The second closed web is determined by the first one. -/
theorem SeenAt.add_eq {M : ℕ} {z : ℤ × ℤ} {G G' : ℤ × ℤ →₀ ℤ} (h : SeenAt M L a z W W' H H')
    (h' : SeenAt M L a z W W' G G') : G' + H = G + H' := by
  ext q
  have e := h.change (q - z)
  have e' := h'.change (q - z)
  rw [add_sub_cancel] at e e'
  rw [Finsupp.add_apply, Finsupp.add_apply, e, e']
  ring

/-- Closed webs in which two webs are seen are the same in a frame with enough columns and rows, and
outside the second ones are the same as the first ones. -/
theorem IsWeb.exists_sameRows (hW : IsWeb ℓ ℓ' W) (hW' : IsWeb ℓ ℓ' W') : ∃ N : ℕ,
    ∀ k e s L a : ℕ, N ≤ k → N ≤ e → N ≤ s → s + N ≤ L → ∀ {H H' : ℤ × ℤ →₀ ℤ},
      SeenAt (k + m + e) L a (k, s) W W' H H' → AgreeOutside (k + m + e) L H H' ∧
        ∀ {G G' : ℤ × ℤ →₀ ℤ}, SeenAt (k + m + e) L a (k, s) W W' G G' →
          SameRows (k + m + e) L a H G ∧ SameRows (k + m + e) L a H' G' := by
  obtain ⟨N, hN⟩ := hW.exists_isStraight
  obtain ⟨r, hr⟩ := hW.exists_eq_outside hW'
  refine ⟨N + r + 1, fun k e s L a hk he hs hL H H' h => ?_⟩
  have ho : AgreeOutside (k + m + e) L H H' := fun i j hij => by
    have e := h.change (i - k, j - s)
    rw [hr _ fun hp => ?_, sub_self, add_zero] at e
    · simpa using e
    · rw [mem_box] at hp
      simp only at hp
      omega
  refine ⟨ho, fun {G G'} h' => ?_⟩
  obtain ⟨c, hc⟩ := h.seen
  obtain ⟨c', hc'⟩ := h'.seen
  have hs : SameRows (k + m + e) L a H G := by
    refine ⟨hN k e s L a (by omega) (by omega) (by omega) (by omega) H c hc,
      hN k e s L a (by omega) (by omega) (by omega) (by omega) G c' hc',
      fun i j hi hi' hj hj' => ?_⟩
    rw [hc i j hi hi' (by omega) (by omega), hc 0 0 le_rfl (by omega) (by omega) (by omega),
      hc' i j hi hi' (by omega) (by omega), hc' 0 0 le_rfl (by omega) (by omega) (by omega)]
    ring
  exact ⟨hs, (hs.of_add_eq ho (h.add_eq h')).2⟩

/-- A web in a strip is the same at a brick outside a large frame as at the nearest brick of it. -/
theorem IsWeb.exists_clamp_eq (hW : IsWeb ℓ ℓ' W) : ∃ N : ℕ, ∀ k e s L : ℕ, N ≤ k → N ≤ e →
    N ≤ s → s + N ≤ L → ∀ p q : ℤ × ℤ, q = (0, 0) ⊔ (((k + m + e : ℕ) : ℤ), (L : ℤ)) ⊓ p →
      W (q.1 - k, q.2 - s) = W (p.1 - k, p.2 - s) := by
  obtain ⟨r, hr⟩ := hW.straight
  refine ⟨r + 1, fun k e s L hk he hs hL p q hq => ?_⟩
  have hq₁ : q.1 = max 0 (min ((k + m + e : ℕ) : ℤ) p.1) := by rw [hq]; rfl
  have hq₂ : q.2 = max 0 (min (L : ℤ) p.2) := by rw [hq]; rfl
  by_cases hp : 0 ≤ p.1 ∧ p.1 ≤ (k + m + e : ℕ) ∧ 0 ≤ p.2 ∧ p.2 ≤ L
  · rw [show q = p from Prod.ext (by omega) (by omega)]
  rw [hr _ fun h => ?_, hr _ fun h => ?_]
  · simp only [show q.2 - s < 0 ↔ p.2 - s < 0 by omega]
    by_cases h₁ : 0 ≤ p.1 ∧ p.1 ≤ (k + m + e : ℕ)
    · rw [show q.1 = p.1 by omega]
    rcases (by omega : p.1 ≤ 0 ∨ ((k + m + e : ℕ) : ℤ) ≤ p.1) with h | h
    · rw [show (q.1 - k).toNat = 0 by omega, show (p.1 - k).toNat = 0 by omega]
    · rw [labelSum_of_le _ (by omega), labelSum_of_le (i := (p.1 - k).toNat) _ (by omega)]
  all_goals
    rw [mem_box] at h
    simp only at h
    omega

/-- **Two webs are seen in closed webs** to which all pairs of heights of the first one extend, from
wherever it is seen in the frame. The first one is seen there in a square as large as one likes. -/
theorem IsWeb.exists_seenAt (hW : IsWeb ℓ ℓ' W) (hW' : IsWeb ℓ ℓ' W') : ∃ N : ℕ,
    ∀ k e s L a n : ℕ, N ≤ k → N ≤ e → N ≤ s → s + N ≤ L → ∃ H₁ H₁' : ℤ × ℤ →₀ ℤ,
      SeenAt (k + m + e) L a (k, s) W W' H₁ H₁' ∧
      (∀ i j, (i, j) ∈ box n → H₁ (k + i, s + j) = W (i, j)) ∧
      ∀ {H H' : ℤ × ℤ →₀ ℤ}, SeenAt (k + m + e) L a (k, s) W W' H H' → ∀ b : HeightFamily H 2,
        ∃ b₁ : HeightFamily H₁ 2, ∀ x (i j : ℤ), 0 ≤ i → i ≤ (k + m + e : ℕ) → 0 ≤ j → j ≤ L →
          b₁.1 x (i, j) - b₁.1 x (0, 0) = b.1 x (i, j) - b.1 x (0, 0) := by
  obtain ⟨r, hr⟩ := hW.straight
  obtain ⟨N, hN⟩ := hW.exists_eq_outside hW'
  obtain ⟨N', hcl⟩ := hW.exists_clamp_eq
  refine ⟨r + N' + 1, fun k e s L a n hk he hs hL => ?_⟩
  have hR : ∀ i j : ℤ, -n ≤ i → i ≤ (k + m + e : ℕ) + n → -a - n ≤ j → j ≤ L + a + n → (i, j) ∈
      Set.Icc (-(n : ℤ), -(a : ℤ) - n) (((k + m + e : ℕ) : ℤ) + n, (L : ℤ) + a + n) :=
    fun i j h₁ h₂ h₃ h₄ => ⟨⟨h₁, h₃⟩, h₂, h₄⟩
  have hz : ∀ p : ℤ × ℤ, (-(k : ℤ), -(s : ℤ)) + p = (p.1 - k, p.2 - s) := fun p =>
    Prod.ext (neg_add_eq_sub _ _) (neg_add_eq_sub _ _)
  obtain ⟨H₁, hb, hH₁, hext⟩ := exists_closure_of_rectangle (N := 2)
    (W := fun p => W ((-(k : ℤ), -(s : ℤ)) + p)) (c := (-(n : ℤ), -(a : ℤ) - n))
    (d := (((k + m + e : ℕ) : ℤ) + n, (L : ℤ) + a + n)) ⟨by simp only; omega, by simp only; omega⟩
    (fun t _ _ => by
      rw [← Int.natAbs_neg, neg_sub]
      exact hW.isPlaneWeb.comp_add (-(k : ℤ), -(s : ℤ)) t) fun p _ hp => by
        simp only at hp
        rw [hz, hr _ fun h => ?_, show (p.1 - k).toNat = 0 by omega]
        · simp [labelSum]
        · rw [mem_box] at h
          simp only at h
          omega
  obtain ⟨H₁', hH₁'⟩ := exists_replaced_at H₁ (k, s) hN
  refine ⟨H₁, H₁', ⟨hb, ⟨0, fun i j hi hi' hj hj' => ?_⟩, hH₁'⟩, fun i j hp => ?_,
    fun {H H'} hH b => ?_⟩
  · rw [hH₁ _ (hR i j (by omega) (by omega) (by omega) (by omega)), hz, zero_add]
  · rw [mem_box] at hp
    rw [hH₁ _ (hR _ _ (by omega) (by omega) (by omega) (by omega)), hz]
    simp
  obtain ⟨c, hc⟩ := hH.seen
  let f (p : ℤ × ℤ) : ℤ × ℤ := (0, 0) ⊔ (((k + m + e : ℕ) : ℤ), (L : ℤ)) ⊓ p
  have hf₁ p : (f p).1 = max 0 (min ((k + m + e : ℕ) : ℤ) p.1) := rfl
  have hf₂ p : (f p).2 = max 0 (min (L : ℤ) p.2) := rfl
  have hf : ∀ i j : ℤ, 0 ≤ i → i ≤ (k + m + e : ℕ) → 0 ≤ j → j ≤ L → f (i, j) = (i, j) :=
    fun i j _ _ _ _ => Prod.ext (by rw [hf₁]; omega) (by rw [hf₂]; omega)
  have hHf : ∀ p, H (f p) = c + W ((-(k : ℤ), -(s : ℤ)) + p) := fun p => by
    have h₁ := hf₁ p
    have h₂ := hf₂ p
    rw [hz, ← hcl k e s L (by omega) (by omega) (by omega) (by omega) p _ rfl]
    exact hc (f p).1 (f p).2 (by omega) (by omega) (by omega) (by omega)
  obtain ⟨b₁, hb₁⟩ := hext (fun x p => b.1 x (f p)) c (fun p _ => (b.2.sum_apply _).trans (hHf p))
    fun x t _ _ => by
      rw [← add_sub_add_left_eq_sub (W _) (W _) c, ← hHf, ← hHf]
      by_cases h : f (leftBrick t) = f (rightBrick t)
      · exact .inl (by rw [h, sub_self])
      obtain ⟨t', ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ := ((isNearBrick_of_segment t).clamp _ _).exists_segment h
      · have := b.2.2 x t'
        rwa [jump, jump, h₁, h₂] at this
      · have := b.2.2 x t'
        rwa [jump, jump, h₁, h₂, ← neg_sub, neg_eq_zero, ← neg_sub (H _), Int.sign_neg, neg_inj]
          at this
  have h0 := hR (-n) 0 le_rfl (by omega) (by omega) (by omega)
  refine ⟨b₁, fun x i j hi hi' hj hj' => ?_⟩
  rw [hb₁ x _ (hR i j (by omega) (by omega) (by omega) (by omega)) _ h0 rfl,
    hb₁ x _ (hR 0 0 (by omega) (by omega) (by omega) (by omega)) _ h0 rfl, sub_sub_sub_cancel_right]
  simp only [hf i j hi hi' hj hj', hf 0 0 le_rfl (by omega) le_rfl (by omega)]

/-- **One piece of foam in two closed webs.** If all colourings of the second closed web go on to
the first one, a combination of membranes and dots that evaluates like the piece in the first one
does so in the second one. -/
theorem mem_frameValues_transfer {H₀ G₀ G : ℤ × ℤ →₀ ℤ} (hU : IsLadderDisc m L a U)
    (h₀ : SameRows m L a H₀ G₀) (hH : AgreeOutside m L H₀ H) (hG : G + H₀ = G₀ + H)
    (hext : ∀ c₀ : HeightFamily G₀ 2, ∃ b₀ : HeightFamily H₀ 2, ∀ x (i j : ℤ), 0 ≤ i → i ≤ m →
      0 ≤ j → j ≤ L → b₀.1 x (i, j) - b₀.1 x (0, 0) = c₀.1 x (i, j) - c₀.1 x (0, 0))
    {P : LocalTerm 2} {V : FoamBetween (web H₀) (web H)} {V' : FoamBetween (web G₀) (web G)}
    (hV : P.IsRealizedBy U V) (hV' : P.IsRealizedBy U V') {F : FreeAlgebra (SymPoly 2 ℤ) Move}
    (hF : (F, fun A B => oppositeValue
      (((A.stack V).stack B).toDecoratedFoam.polynomialValue 2 ℤ)) ∈ frameValues m L H₀ H) :
    (F, fun A B => oppositeValue
      (((A.stack V').stack B).toDecoratedFoam.polynomialValue 2 ℤ)) ∈ frameValues m L G₀ G := by
  obtain ⟨K, _, θ, φ, hθ, hφθ, h0, hX⟩ := exists_opposite_variables
  obtain ⟨g, hg⟩ := exists_gauge 2
  have hφ : φ (X 0) ≠ φ (X 1) := fun h => zero_ne_one (injective_of_transcendental h0 hX h)
  obtain ⟨⟨⟨F', f⟩, hf, hF'⟩, hm⟩ := (hasMatrix_of_value_eq hφθ hφ hg (frameValues_le hF)
    fun _ _ _ _ => rfl).transfer hφ hg hU h₀ hH hG hext ⟨_, hF, rfl⟩ hV hV'
  obtain rfl : F' = F := hF'
  obtain rfl := hm.value_eq hθ hφθ hφ hg (frameValues_le hf)
  exact hf

/-- **Every foam in space between webs in a strip** that is a piece in a disc evaluates like a
combination of membranes and dots, if there are enough columns and rows of the frame on all sides of
the two webs. One closed web decides which combinations these are: they evaluate like the piece in
all closed webs in which the two webs are seen. -/
theorem IsWeb.exists_universal (hW : IsWeb ℓ ℓ' W) (hW' : IsWeb ℓ ℓ' W') :
    ∃ N : ℕ, ∀ k e : ℕ, N ≤ k → N ≤ e → ∃ M : ℕ, ∀ (s L a : ℕ) (U : Set (ℝ × ℝ)), M ≤ s →
      s + M ≤ L → IsLadderDisc (k + m + e) L a U → ∃ H₁ H₁' : ℤ × ℤ →₀ ℤ,
        SeenAt (k + m + e) L a (k, s) W W' H₁ H₁' ∧ ∀ (P : LocalTerm 2)
          (V₁ : FoamBetween (web H₁) (web H₁')), P.IsRealizedBy U V₁ →
            (∃ F : FreeAlgebra (SymPoly 2 ℤ) Move, (F, fun A B => oppositeValue
              (((A.stack V₁).stack B).toDecoratedFoam.polynomialValue 2 ℤ)) ∈
                frameValues (k + m + e) L H₁ H₁') ∧
            ∀ F : FreeAlgebra (SymPoly 2 ℤ) Move, (F, fun A B => oppositeValue
              (((A.stack V₁).stack B).toDecoratedFoam.polynomialValue 2 ℤ)) ∈
                frameValues (k + m + e) L H₁ H₁' → ∀ (H H' : ℤ × ℤ →₀ ℤ)
                  (V : FoamBetween (web H) (web H')), SeenAt (k + m + e) L a (k, s) W W' H H' →
                    P.IsRealizedBy U V → (F, fun A B => oppositeValue
                      (((A.stack V).stack B).toDecoratedFoam.polynomialValue 2 ℤ)) ∈
                        frameValues (k + m + e) L H H' := by
  obtain ⟨K, _, θ, φ, hθ, hφθ, h0, hX⟩ := exists_opposite_variables
  obtain ⟨g, hg⟩ := exists_gauge 2
  have hφ : φ (X 0) ≠ φ (X 1) := fun h => zero_ne_one (injective_of_transcendental h0 hX h)
  obtain ⟨N₁, h₁⟩ := hW.exists_mem_frameMatrices hφθ hφ h0 hg hW'
  obtain ⟨N₂, h₂⟩ := hW.exists_sameRows hW'
  obtain ⟨N₃, h₃⟩ := hW.exists_seenAt hW'
  refine ⟨N₁ + N₂ + N₃, fun k e hk he => ?_⟩
  obtain ⟨M, hM⟩ := h₁ k e (by omega) (by omega)
  refine ⟨M + N₂ + N₃, fun s L a U hs hL hU => ?_⟩
  obtain ⟨H₁, H₁', hH₁, -, hext⟩ := h₃ k e s L a 0 (by omega) (by omega) (by omega) (by omega)
  obtain ⟨ho, hrows⟩ := h₂ k e s L a (by omega) (by omega) (by omega) (by omega) hH₁
  refine ⟨H₁, H₁', hH₁, fun P V₁ hV₁ => ⟨?_, fun F hF H H' V hH hV => mem_frameValues_transfer hU
    (hrows hH).1 ho (hH₁.add_eq hH) (hext hH) hV₁ hV hF⟩⟩
  obtain ⟨F, ⟨⟨F', f⟩, hf, rfl⟩, hm⟩ := hM s L a U (by omega) (by omega) hU H₁ H₁' hH₁ P V₁ hV₁
  obtain rfl := hm.value_eq hθ hφθ hφ hg (frameValues_le hf)
  exact ⟨F', hf⟩

/-- **A piece of foam between webs in a strip** evaluates like one and the same combination of
membranes and dots in all closed webs in which the two webs are seen. -/
theorem IsWeb.exists_mem_frameValues (hW : IsWeb ℓ ℓ' W) (hW' : IsWeb ℓ ℓ' W') :
    ∃ N : ℕ, ∀ k e : ℕ, N ≤ k → N ≤ e → ∃ M : ℕ, ∀ (s L a : ℕ) (U : Set (ℝ × ℝ)), M ≤ s →
      s + M ≤ L → IsLadderDisc (k + m + e) L a U → ∀ P : LocalTerm 2,
        ∃ F : FreeAlgebra (SymPoly 2 ℤ) Move, ∀ (H H' : ℤ × ℤ →₀ ℤ)
          (V : FoamBetween (web H) (web H')), SeenAt (k + m + e) L a (k, s) W W' H H' →
            P.IsRealizedBy U V → (F, fun A B => oppositeValue
              (((A.stack V).stack B).toDecoratedFoam.polynomialValue 2 ℤ)) ∈
                frameValues (k + m + e) L H H' := by
  obtain ⟨N₁, h₁⟩ := hW.exists_universal hW'
  obtain ⟨N₂, h₂⟩ := hW.exists_sameRows hW'
  refine ⟨N₁ + N₂, fun k e hk he => ?_⟩
  obtain ⟨M, hM⟩ := h₁ k e (by omega) (by omega)
  refine ⟨M + N₂, fun s L a U hs hL hU P => ?_⟩
  by_cases hex : ∃ (H H' : ℤ × ℤ →₀ ℤ) (V : FoamBetween (web H) (web H')),
      SeenAt (k + m + e) L a (k, s) W W' H H' ∧ P.IsRealizedBy U V
  swap
  · exact ⟨0, fun H H' V hH hV => (hex ⟨H, H', V, hH, hV⟩).elim⟩
  obtain ⟨H₁, H₁', hH₁, hall⟩ := hM s L a U (by omega) (by omega) hU
  have rows : ∀ {H H' : ℤ × ℤ →₀ ℤ}, _ := fun {H H'} =>
    h₂ k e s L a (by omega) (by omega) (by omega) (by omega) (H := H) (H' := H')
  obtain ⟨ho, hrows⟩ := rows hH₁
  obtain ⟨S, hS⟩ := exists_realisations hU H₁ H₁' P
  obtain ⟨H, H', V₀, hH, hV₀⟩ := hex
  obtain ⟨V₁, hV₁⟩ := (hS H H' V₀ (hrows hH).1 (hrows hH).2 (rows hH).1 hV₀).2 H₁ H₁'
    (hrows hH₁).1 (hrows hH₁).2 ho
  obtain ⟨⟨F, hF⟩, hF'⟩ := hall S V₁ hV₁
  refine ⟨F, fun G G' V hG hV => ?_⟩
  obtain ⟨⟨V', hV', hVV⟩, -⟩ := hS G G' V (hrows hG).1 (hrows hG).2 (rows hG).1 hV
  simpa only [polynomialValue_eq_of_colourMatrix_eq hVV] using hF' F hF G G' V' hG hV'

end FoamCat.Sl2
