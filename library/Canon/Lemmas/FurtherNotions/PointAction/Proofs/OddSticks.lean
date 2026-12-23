/-
The flat pictures of the matchings of a cable with itself, for any number of strands.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.StickChoice
import Canon.Lemmas.Skein.Relative.PartsMap

/-!
# Sticks of any number of strands

Flat pictures are made along closed curves, so between two cables of one even number of strands.
For an odd number a straight strand is put beside the others, the picture of the larger cable is
made, and the rectangle of the last strand is taken away again.  What is left is spread over the
whole interval.

## Main results

* `FurtherNotions.PointAction.exists_flatPicture_init`: the picture without its last strand.
* `FurtherNotions.PointAction.exists_flatPicture_of_hasWeb`: the picture along a web.
* `FurtherNotions.PointAction.exists_turnbackPicture`: the pictures that turn back between two strands.
* `FurtherNotions.PointAction.exists_stickPicture_all`: the pictures of the sticks.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff
open GilmerMasbaum
open Canon.BHMVPlanar
open Canon (PlanarMatching)
open Canon.Skein (IsPlanarTangle IsArcSystem graphPiece)

namespace FurtherNotions.PointAction

/-! ### The last strand of a cable -/

/-- The place over the interval between the last two strands of a cable of `c + 1`. -/
def lastGap (c : ℕ) : ℝ := 3 / 2 + 3 * c / (c + 1)

/-- The part of the window left of the last strand of a cable of `c + 1` spread over the window. -/
def spread (c : ℕ) (p : ℝ × ℝ) : ℝ × ℝ := (3 / 2 + (c + 1) / c * (p.1 - 3 / 2), p.2)

/-- The place of the point `t` of `[-1, 1]` in the band of the strand `r`. -/
theorem strandPlace_eq {n : ℕ} (r : Fin n) (t : ℝ) :
    strandPlace n r t = 3 / 2 + 3 / (4 * n) * (4 * r + 2 + t) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 r.pos
  simp only [strandPlace, Skein.cableStrand, Skein.cableCentre]
  field_simp
  ring

variable {c : ℕ}

/-- Spreading is a bijection of the plane. -/
theorem spread_bijective (hc : c ≠ 0) : Bijective (spread c) := by
  have hc' : (0 : ℝ) < c := Nat.cast_pos.2 (Nat.pos_of_ne_zero hc)
  refine ⟨fun p q e => ?_, fun p => ⟨(3 / 2 + c / (c + 1) * (p.1 - 3 / 2), p.2), ?_⟩⟩
  · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    have : ((c : ℝ) + 1) / c ≠ 0 := by positivity
    exact Prod.ext (sub_left_injective (mul_left_cancel₀ this (add_left_cancel e₁))) e₂
  · refine Prod.ext ?_ rfl
    simp only [spread]
    field_simp
    ring

/-- The points left of the gap are spread to those left of the end of the window. -/
theorem fst_spread_lt_iff (hc : c ≠ 0) (p : ℝ × ℝ) : (spread c p).1 < 9 / 2 ↔ p.1 < lastGap c := by
  have hc' : (0 : ℝ) < c := Nat.cast_pos.2 (Nat.pos_of_ne_zero hc)
  have h : (0 : ℝ) < (c + 1) / c := by positivity
  have e : (spread c p).1 - 9 / 2 = (c + 1) / c * (p.1 - lastGap c) := by
    simp only [spread, lastGap]
    field_simp
    ring
  constructor <;> intro hp
  · exact sub_neg.1 (neg_of_mul_neg_right (e ▸ sub_neg.2 hp) h.le)
  · exact sub_neg.1 (e ▸ mul_neg_of_pos_of_neg h (sub_neg.2 hp))

/-- A strand of the larger cable is spread to the strand of the smaller one. -/
theorem spread_strandPlace (r : Fin c) (t v : ℝ) :
    spread c (strandPlace (c + 1) r.castSucc t, v) = (strandPlace c r t, v) := by
  have hc : (0 : ℝ) < c := Nat.cast_pos.2 r.pos
  refine Prod.ext ?_ rfl
  simp only [strandPlace_eq, spread, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

/-- The last strand is right of the gap and the others are left of it. -/
theorem strandPlace_lt_lastGap_iff (r : Fin (c + 1)) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    (strandPlace (c + 1) r t < lastGap c ↔ r ≠ Fin.last c) ∧
      strandPlace (c + 1) r t ≠ lastGap c := by
  have e : strandPlace (c + 1) r t - lastGap c = 3 / (4 * (c + 1)) * (4 * r + 2 + t - 4 * c) := by
    simp only [strandPlace_eq, lastGap, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  have h0 : (0 : ℝ) < 3 / (4 * (c + 1)) := by positivity
  rcases eq_or_ne r (Fin.last c) with rfl | hr
  · have : 0 < strandPlace (c + 1) (Fin.last c) t - lastGap c := by
      rw [e]
      refine mul_pos h0 ?_
      simp only [Fin.val_last]
      linarith [ht.1]
    exact ⟨⟨fun h => by linarith, fun h => absurd rfl h⟩, by linarith [this.ne']⟩
  · have hr' : (r : ℝ) + 1 ≤ c := by exact_mod_cast Fin.val_lt_last hr
    have : strandPlace (c + 1) r t - lastGap c < 0 := by
      rw [e]
      exact mul_neg_of_pos_of_neg h0 (by linarith [ht.2])
    exact ⟨⟨fun _ => hr, fun _ => by linarith⟩, by linarith [this.ne]⟩

/-- The strands but the last are spread to those of the smaller cable. -/
theorem spread_eq_strandPlace_iff (hc : c ≠ 0) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) (p : ℝ × ℝ) :
    ((∃ r, p.1 = strandPlace (c + 1) r t) ∧ p.1 < lastGap c) ↔
      ∃ r, (spread c p).1 = strandPlace c r t := by
  constructor
  · rintro ⟨⟨r, hr⟩, h⟩
    obtain ⟨r, rfl⟩ := Fin.exists_castSucc_eq.2 ((strandPlace_lt_lastGap_iff r ht).1.1 (hr ▸ h))
    exact ⟨r, by rw [← Prod.mk.eta (p := p), hr, spread_strandPlace]⟩
  · rintro ⟨r, hr⟩
    have : p = (strandPlace (c + 1) r.castSucc t, p.2) := by
      refine (spread_bijective hc).1 ?_
      rw [spread_strandPlace]
      exact Prod.ext hr rfl
    rw [this]
    exact ⟨⟨_, rfl⟩, (strandPlace_lt_lastGap_iff _ ht).1.2 (Fin.castSucc_lt_last r).ne⟩

/-- Left of the last gap the bands of `c + 1` strands spread to those of `c` strands. -/
theorem strandBands_inter_lastGap (hc : c ≠ 0) (V : Set ℝ) :
    strandBands (c + 1) V ∩ {p | p.1 < lastGap c} = spread c ⁻¹' strandBands c V := by
  ext p
  constructor
  · rintro ⟨⟨hV, r, t, ht, hr⟩, h⟩
    obtain ⟨r', hr'⟩ := (spread_eq_strandPlace_iff hc ht p).1 ⟨⟨r, hr⟩, h⟩
    exact ⟨hV, r', t, ht, hr'⟩
  · rintro ⟨hV, r, t, ht, hr⟩
    obtain ⟨⟨r', hr'⟩, h⟩ := (spread_eq_strandPlace_iff hc ht p).2 ⟨r, hr⟩
    exact ⟨⟨hV, r', t, ht, hr'⟩, h⟩

/-- Left of the last gap the lines of `c + 1` strands spread to those of `c` strands. -/
theorem strandLines_inter_lastGap (hc : c ≠ 0) (V : Set ℝ) :
    strandLines (c + 1) V ∩ {p | p.1 < lastGap c} = spread c ⁻¹' strandLines c V := by
  ext p
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  constructor
  · rintro ⟨⟨hV, hr⟩, h⟩
    exact ⟨hV, (spread_eq_strandPlace_iff hc h0 p).1 ⟨hr, h⟩⟩
  · rintro ⟨hV, hr⟩
    obtain ⟨hr', h⟩ := (spread_eq_strandPlace_iff hc h0 p).2 hr
    exact ⟨⟨hV, hr'⟩, h⟩

/-! ### A picture without its last strand -/

/-- A connected set which keeps off the gap is on one side of it. -/
theorem fst_lt_of_isPreconnected {T : Set (ℝ × ℝ)} (hT : IsPreconnected T) {g : ℝ}
    (hg : ∀ p ∈ T, p.1 ≠ g) {p q : ℝ × ℝ} (hp : p ∈ T) (hq : q ∈ T) (h : p.1 < g) : q.1 < g := by
  by_contra h'
  obtain ⟨z, hz, e⟩ := hT.intermediate_value hp hq continuous_fst.continuousOn ⟨h.le, not_lt.1 h'⟩
  exact hg z hz e

/-- A set of indices listed without repetition. -/
theorem exists_range_eq {n : ℕ} (s : Set (Fin n)) :
    ∃ (k : ℕ) (σ : Fin k → Fin n), Injective σ ∧ range σ = s := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin s
  refine ⟨k, fun i => e.symm i, Subtype.val_injective.comp e.symm.injective, ?_⟩
  exact (e.symm.surjective.range_comp Subtype.val).trans Subtype.range_val

/-- The strands of the smaller cables among those of the larger. -/
def initEnd (c : ℕ) : Fin (c + c) → Fin (c + 1 + (c + 1)) :=
  Fin.append (fun r => Fin.castAdd (c + 1) r.castSucc) fun r => Fin.natAdd (c + 1) r.castSucc

/-- Spreading takes the first ends of the larger picture to the ends of the smaller one. -/
theorem spread_pictureEnd (x : Fin (c + c)) (t : ℝ) :
    spread c (pictureEnd (c + 1) (c + 1) (initEnd c x) t) = pictureEnd c c x t := by
  refine Fin.addCases (fun r => ?_) (fun r => ?_) x
  · simp only [initEnd, pictureEnd, Fin.append_left, spread_strandPlace]
  · simp only [initEnd, pictureEnd, Fin.append_right, spread_strandPlace]

/-- The strands left of the gap are those of the smaller cables. -/
theorem pictureEnd_lt_lastGap_iff (x : Fin (c + 1 + (c + 1))) :
    (pictureEnd (c + 1) (c + 1) x 0).1 < lastGap c ↔ x ∈ range (initEnd c) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hl : ∀ r : Fin c, initEnd c (Fin.castAdd c r) = Fin.castAdd (c + 1) r.castSucc := fun r =>
    Fin.append_left _ _ r
  have hr : ∀ r : Fin c, initEnd c (Fin.natAdd c r) = Fin.natAdd (c + 1) r.castSucc := fun r =>
    Fin.append_right _ _ r
  constructor
  · refine Fin.addCases (fun r h => ?_) (fun r h => ?_) x
    · simp only [pictureEnd, Fin.append_left] at h
      obtain ⟨r, rfl⟩ := Fin.exists_castSucc_eq.2 ((strandPlace_lt_lastGap_iff r h0).1.1 h)
      exact ⟨_, hl r⟩
    · simp only [pictureEnd, Fin.append_right, neg_zero] at h
      obtain ⟨r, rfl⟩ := Fin.exists_castSucc_eq.2 ((strandPlace_lt_lastGap_iff r h0).1.1 h)
      exact ⟨_, hr r⟩
  · rintro ⟨x, rfl⟩
    refine Fin.addCases (fun r => ?_) (fun r => ?_) x
    · simp only [hl, pictureEnd, Fin.append_left]
      exact (strandPlace_lt_lastGap_iff _ h0).1.2 (Fin.castSucc_lt_last r).ne
    · simp only [hr, pictureEnd, Fin.append_right, neg_zero]
      exact (strandPlace_lt_lastGap_iff _ h0).1.2 (Fin.castSucc_lt_last r).ne

/-- Spreading is smooth. -/
theorem contDiff_spread (c : ℕ) : ContDiff ℝ ∞ (spread c) := by
  unfold spread
  fun_prop

/-- Spreading is an immersion. -/
theorem injective_fderiv_spread (hc : c ≠ 0) (p : ℝ × ℝ) : Injective (fderiv ℝ (spread c) p) := by
  have hc' : (0 : ℝ) < c := Nat.cast_pos.2 (Nat.pos_of_ne_zero hc)
  have hd : HasFDerivAt (spread c) ((((c : ℝ) + 1) / c) • ContinuousLinearMap.fst ℝ ℝ ℝ |>.prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    (((hasFDerivAt_fst.sub_const _).const_mul _).const_add _).prodMk hasFDerivAt_snd
  rw [hd.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 hv
  have : ((c : ℝ) + 1) / c ≠ 0 := by positivity
  exact Prod.ext ((mul_eq_zero.1 e₁).resolve_left this) e₂

/-- **A picture without its last strand**: what a flat picture of cables of `c + 1` strands has
left of the gap before the last strand, spread over the interval, is a flat picture of cables of
`c` strands, when nothing lies in the gap. -/
theorem exists_flatPicture_init (hc : c ≠ 0) {S : Set (ℝ × ℝ)} {N M : ℕ}
    {b : Fin N → ℝ × ℝ → ℝ × ℝ} {a : Fin M → ℝ × ℝ → ℝ × ℝ}
    (h : IsFlatPicture (c + 1) (c + 1) S b a)
    (hgap : ∀ p ∈ Skein.bandSet b ∪ Skein.arcSet a, p.1 ≠ lastGap c) :
    ∃ (N' M' : ℕ) (b' : Fin N' → ℝ × ℝ → ℝ × ℝ) (a' : Fin M' → ℝ × ℝ → ℝ × ℝ),
      IsFlatPicture c c (spread c '' (S ∩ {p | p.1 < lastGap c})) b' a' ∧
        Skein.bandSet b' ∪ Skein.arcSet a' =
          spread c '' ((Skein.bandSet b ∪ Skein.arcSet a) ∩ {p | p.1 < lastGap c}) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  obtain ⟨N', τ, hτ, hτr⟩ := exists_range_eq {i | (b i (0, 0)).1 < lastGap c}
  obtain ⟨M', υ, hυ, hυr⟩ := exists_range_eq {j | (a j (0, 0)).1 < lastGap c}
  have mb : ∀ i s t, |t| ≤ 1 → b i (s, t) ∈ Skein.bandSet b ∪ Skein.arcSet a := fun i s t ht =>
    Or.inl ⟨i, s, t, ht, rfl⟩
  have ma : ∀ j, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      a j q ∈ Skein.bandSet b ∪ Skein.arcSet a :=
    fun j q hq => Or.inr ⟨j, q.1, q.2, hq.1.1, hq.1.2, abs_le.2 hq.2, rfl⟩
  -- a band is on one side of the gap
  have hb : ∀ i s t, |t| ≤ 1 → ∀ s' t', |t'| ≤ 1 → (b i (s, t)).1 < lastGap c →
      (b i (s', t')).1 < lastGap c := fun i s t ht s' t' ht' =>
    fst_lt_of_isPreconnected ((isPreconnected_univ.prod isPreconnected_Icc).image _
      (h.param.1.1 i).continuous.continuousOn)
      (by rintro _ ⟨q, hq, rfl⟩; exact hgap _ (mb i q.1 q.2 (abs_le.2 hq.2)))
      (mem_image_of_mem _ ⟨mem_univ _, abs_le.1 ht⟩) (mem_image_of_mem _ ⟨mem_univ _, abs_le.1 ht'⟩)
  have ha : ∀ j, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ∀ q' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      (a j q).1 < lastGap c → (a j q').1 < lastGap c := fun j q hq q' hq' =>
    fst_lt_of_isPreconnected ((isPreconnected_Icc.prod isPreconnected_Icc).image _
      (h.param.2.2.1 j).continuousOn) (by rintro _ ⟨q, hq, rfl⟩; exact hgap _ (ma j q hq))
      (mem_image_of_mem _ hq) (mem_image_of_mem _ hq')
  have q0 : ((0 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have q1 : ((1 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have hτ' : ∀ i, i ∈ range τ ↔ (b i (0, 0)).1 < lastGap c := fun i => by rw [hτr]; rfl
  have hυ' : ∀ j, j ∈ range υ ↔ (a j (0, 0)).1 < lastGap c := fun j => by rw [hυr]; rfl
  have hset : Skein.bandSet (fun i => b (τ i)) ∪ Skein.arcSet (fun j => a (υ j)) =
      (Skein.bandSet b ∪ Skein.arcSet a) ∩ {p | p.1 < lastGap c} := by
    ext p
    constructor
    · rintro (⟨i, s, t, ht, rfl⟩ | ⟨j, s, t, hs0, hs1, ht, rfl⟩)
      · exact ⟨mb _ s t ht, hb _ 0 0 (by simp) s t ht ((hτ' _).1 ⟨i, rfl⟩)⟩
      · exact ⟨ma _ (s, t) ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩,
          ha _ _ q0 _ ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩ ((hυ' _).1 ⟨j, rfl⟩)⟩
    · rintro ⟨⟨i, s, t, ht, rfl⟩ | ⟨j, s, t, hs0, hs1, ht, rfl⟩, hp⟩
      · obtain ⟨i, rfl⟩ := (hτ' _).2 (hb _ s t ht 0 0 (by simp) hp)
        exact Or.inl ⟨i, s, t, ht, rfl⟩
      · obtain ⟨j, rfl⟩ := (hυ' _).2 (ha _ _ ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩ _ q0 hp)
        exact Or.inr ⟨j, s, t, hs0, hs1, ht, rfl⟩
  -- the part is a link with the framed points left of the gap
  have hpart : Skein.IsRelLinkParam 𝓘(ℝ, ℝ × ℝ) pictureRegion
      (fun x => pictureEnd (c + 1) (c + 1) (initEnd c x)) (fun i => b (τ i)) fun j => a (υ j) := by
    obtain ⟨hbf, hbN, hsm, hder, hemb, hba, haN, hend, hall⟩ := h.param
    refine ⟨hbf.reindex hτ, fun i => hbN _, fun j => hsm _, fun j => hder _,
      fun j j' q hq q' hq' e => ?_, fun i j => hba _ _, fun j => haN _, fun j => ?_, fun x => ?_⟩
    · obtain ⟨e₁, e₂⟩ := hemb _ _ q hq q' hq' e
      exact ⟨hυ e₁, e₂⟩
    · obtain ⟨x, x', hx⟩ := hend (υ j)
      obtain ⟨e, e'⟩ := hx 0 h0
      rw [neg_zero] at e
      have hl := (hυ' _).1 ⟨j, rfl⟩
      obtain ⟨y, rfl⟩ := (pictureEnd_lt_lastGap_iff x).1 (e ▸ hl)
      obtain ⟨y', rfl⟩ := (pictureEnd_lt_lastGap_iff x').1 (e' ▸ ha _ _ q0 _ q1 hl)
      exact ⟨y, y', hx⟩
    · obtain ⟨j, hj⟩ := hall (initEnd c x)
      have hx := (pictureEnd_lt_lastGap_iff _).2 ⟨x, rfl⟩
      obtain ⟨j, rfl⟩ := (hυ' j).2 (hj.elim (fun e => e ▸ hx) fun e => ha _ _ q1 _ q0 (e ▸ hx))
      exact ⟨j, hj⟩
  have hreg : ∀ x ∈ Skein.bandSet b ∪ Skein.arcSet a, x ∈ pictureRegion := by
    rintro _ (⟨i, s, t, ht, rfl⟩ | ⟨j, s, t, hs0, hs1, ht, rfl⟩)
    · exact interior_subset (h.param.2.1 i s t ht)
    · exact (h.param.2.2.2.2.2.2.1 j (s, t) ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩).1
  have hmap : ∀ x ∈ Skein.bandSet (fun i => b (τ i)) ∪ Skein.arcSet (fun j => a (υ j)),
      spread c x ∈ pictureRegion ∧ (spread c x ∈ Skein.regionBoundary 𝓘(ℝ, ℝ × ℝ) pictureRegion ↔
        x ∈ Skein.regionBoundary 𝓘(ℝ, ℝ × ℝ) pictureRegion) := fun x hx =>
    ⟨hreg x (hset.le hx).1, by rw [mem_regionBoundary_pictureRegion,
      mem_regionBoundary_pictureRegion]; rfl⟩
  obtain ⟨b', hp, hval, hset'⟩ := hpart.exists_map_on (I' := 𝓘(ℝ, ℝ × ℝ)) (N' := pictureRegion)
    (ξ' := pictureEnd c c) (f := spread c) (K := univ) (subset_univ _) (by simp)
    (contDiff_spread c).contMDiff.contMDiffOn
    (fun x _ => by
      rw [mfderivWithin_eq_fderivWithin, fderivWithin_univ]
      exact injective_fderiv_spread hc x)
    (spread_bijective hc).1.injOn hmap fun x t _ => spread_pictureEnd x t
  rw [hset] at hset'
  refine ⟨N', M', b', fun j q => spread c (a (υ j) q), ⟨hp, ?_, ?_, ?_, ?_, ?_⟩, hset'⟩
  · rw [← h.core_eq]
    ext p
    constructor
    · rintro (⟨i, s, rfl⟩ | ⟨j, s, hs, rfl⟩)
      · exact ⟨_, ⟨Or.inl ⟨_, s, rfl⟩, hb _ 0 0 (by simp) s 0 (by simp) ((hτ' _).1 ⟨i, rfl⟩)⟩,
          (hval i s 0 (by simp)).symm⟩
      · exact ⟨_, ⟨Or.inr ⟨_, s, hs, rfl⟩, ha _ _ q0 _ ⟨hs, h0⟩ ((hυ' _).1 ⟨j, rfl⟩)⟩, rfl⟩
    · rintro ⟨_, ⟨⟨i, s, rfl⟩ | ⟨j, s, hs, rfl⟩, hp⟩, rfl⟩
      · obtain ⟨i, rfl⟩ := (hτ' _).2 (hb _ s 0 (by simp) 0 0 (by simp) hp)
        exact Or.inl ⟨i, s, hval i s 0 (by simp)⟩
      · obtain ⟨j, rfl⟩ := (hυ' _).2 (ha _ _ ⟨hs, h0⟩ _ q0 hp)
        exact Or.inr ⟨j, s, hs, rfl⟩
  · rw [hset']
    rintro _ ⟨p, ⟨hp, hl⟩, rfl⟩
    have hc' : (0 : ℝ) < c := Nat.cast_pos.2 (Nat.pos_of_ne_zero hc)
    have h₁ := (abs_lt.1 (h.over_interval p hp)).1
    have h₂ := (fst_spread_lt_iff hc p).2 hl
    have h₃ : 0 < ((c : ℝ) + 1) / c * (p.1 - 3 / 2) := mul_pos (by positivity) (by linarith)
    have h₄ : 3 / 2 < (spread c p).1 := lt_add_of_pos_right _ h₃
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  · rw [hset', ← image_inter_preimage, inter_right_comm]
    refine (congrArg (fun B => spread c '' (B ∩ {p | p.1 < lastGap c})) h.below).trans ?_
    simp only [strandBands_inter_lastGap hc, image_preimage_eq _ (spread_bijective hc).2]
  · rw [hset', ← image_inter_preimage, inter_right_comm]
    refine (congrArg (fun B => spread c '' (B ∩ {p | p.1 < lastGap c})) h.above).trans ?_
    simp only [strandBands_inter_lastGap hc, image_preimage_eq _ (spread_bijective hc).2]
  · intro j e
    obtain ⟨σ, δ, hσ, hδ, hs⟩ := h.ends (υ j) e
    refine ⟨σ, δ, hσ, hδ, fun s hs' t ht => ?_⟩
    have hcomp : ∀ q, Skein.endGerm (fun q => spread c (a (υ j) q)) e q =
        spread c (Skein.endGerm (a (υ j)) e q) := fun q => by cases e <;> rfl
    rw [hcomp, hcomp, hs s hs' t ht]
    simp [spread]

/-! ### The picture along a web -/

/-- **The picture along a web**: a web of the strip round the hole with the lines of a cable at
both sides makes with the lines to the edges a flat picture, which keeps away from the edges to
any neighbourhood of it. -/
theorem exists_flatPicture_of_hasWeb {W : Set (ℝ × ℝ)}
    (hW : HasWeb (range (stripRow (WRT.cableRow (3 / 2) c)))
      (range (stripRow (WRT.cableRow (3 / 2) c))) (-1) 1 W)
    (hwin : ∀ p ∈ W, |p.1| < 3 / 4) {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hS : stickSet c W ⊆ U) :
    ∃ (N M : ℕ) (b : Fin N → ℝ × ℝ → ℝ × ℝ) (a : Fin M → ℝ × ℝ → ℝ × ℝ),
      IsFlatPicture c c (stickSet c W) b a ∧ Skein.bandSet b ∪ Skein.arcSet a ⊆
        U ∪ strandBands c (Icc (-24) (-22)) ∪ strandBands c (Icc 22 24) := by
  rcases Nat.even_or_odd c with he | ho
  · obtain ⟨ι, _, succ, δ, hδ⟩ := exists_stickTrack he hW hwin
    exact hδ.exists_isFlatPicture hU hS
  have hc : c ≠ 0 := ho.pos.ne'
  have hc' : (0 : ℝ) < c := Nat.cast_pos.2 ho.pos
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  -- the web pushed to the left and a line beside it
  set F : ℝ × ℝ → ℝ × ℝ := fun p => (c / (c + 1) * p.1 + -(3 / (4 * (c + 1))), p.2) with hF
  set y := stripRow (WRT.cableRow (3 / 2) (c + 1)) with hy
  have hsF : ∀ p, spread c (sectorMap (F p)) = sectorMap p := fun p => by
    refine Prod.ext ?_ rfl
    simp only [spread, sectorMap, hF]
    field_simp
    ring
  have hsy : ∀ r v, sectorMap (y r, v) = (strandPlace (c + 1) r 0, 7 / 2 + 11 / 2 * v) :=
    fun r v => by rw [hy, stripRow_cableRow, sectorMap_strand]
  have hl := hW.image (by norm_num) (α := c / (c + 1)) (β := -(3 / (4 * (c + 1)))) (ψ := fun v => v)
    (lo' := -1) (hi' := 1) (by positivity) contDiff_id (fun v => by simp) rfl rfl
    fun v hv e => by rcases eq_or_eq_neg_of_abs_eq e with e | e <;> linarith [hv.1, hv.2]
  have hr := hasWeb_lines (x := fun _ : Fin 1 => y (Fin.last c)) (injective_of_subsingleton _)
    (lo := -1) (hi := 1) (by norm_num)
    fun v hv e => by rcases eq_or_eq_neg_of_abs_eq e with e | e <;> linarith [hv.1, hv.2]
  set Y : Set (ℝ × ℝ) := {p | p.2 ∈ Icc (-1 : ℝ) 1 ∧ ∃ _ : Fin 1, p.1 = y (Fin.last c)} with hY
  have hleft : ∀ p ∈ W, (sectorMap (F p)).1 < lastGap c := fun p hp => by
    rw [← fst_spread_lt_iff hc, hsF]
    show 3 + 2 * p.1 < 9 / 2
    linarith [(abs_lt.1 (hwin p hp)).2]
  have hright : ∀ p ∈ Y, lastGap c < (sectorMap p).1 := fun p hp => by
    obtain ⟨-, -, hp⟩ := hp
    have h := strandPlace_lt_lastGap_iff (Fin.last c) h0
    rw [← Prod.mk.eta (p := p), hp, hsy]
    exact lt_of_le_of_ne (not_lt.1 fun h' => h.1.1 h' rfl) h.2.symm
  have hd : Disjoint (F '' W) Y := Set.disjoint_left.2 fun p hp hp' => by
    obtain ⟨q, hq, rfl⟩ := hp
    exact lt_asymm (hleft q hq) (hright _ hp')
  have hrange : (fun u : ℝ => (c : ℝ) / (c + 1) * u + -(3 / (4 * (c + 1)))) ''
      range (stripRow (WRT.cableRow (3 / 2) c)) ∪ range (fun _ : Fin 1 => y (Fin.last c)) =
        range y := by
    have hx : ∀ r : Fin c, c / (c + 1) * stripRow (WRT.cableRow (3 / 2) c) r +
        -(3 / (4 * (c + 1))) = y r.castSucc := fun r => by
      rw [hy, stripRow_cableRow, stripRow_cableRow]
      simp only [Skein.cableStrand, Skein.cableCentre, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      field_simp
      ring
    ext u
    simp only [mem_union, mem_image, mem_range, exists_exists_eq_and, hx, exists_const,
      Fin.exists_fin_succ']
  have hW' := hl.beside hr hd
  rw [hrange] at hW'
  have hwin' : ∀ p ∈ F '' W ∪ Y, |p.1| < 3 / 4 := by
    rintro _ (⟨p, hp, rfl⟩ | ⟨-, -, hp⟩)
    · obtain ⟨h₁, h₂⟩ := abs_lt.1 (hwin p hp)
      have hα : (0 : ℝ) < c / (c + 1) := by positivity
      have e₁ : (F p).1 + 3 / 4 = c / (c + 1) * (p.1 + 3 / 4) := by
        simp only [hF]
        field_simp
        ring
      have e₂ : 3 / 4 - (F p).1 = c / (c + 1) * (3 / 4 - p.1) + 3 / (2 * (c + 1)) := by
        simp only [hF]
        field_simp
        ring
      have h₃ : 0 < (F p).1 + 3 / 4 := e₁ ▸ mul_pos hα (by linarith)
      have h₄ : 0 < 3 / 4 - (F p).1 := e₂ ▸ add_pos (mul_pos hα (by linarith)) (by positivity)
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    · have h := (strandPlace_spec (c + 1)).2 (Fin.last c)
      rw [show strandPlace (c + 1) (Fin.last c) 0 = 3 + 2 * y (Fin.last c) from
        (congrArg Prod.fst (hsy (Fin.last c) 0)).symm, add_sub_cancel_left, abs_mul, abs_two] at h
      rw [hp]
      linarith
  obtain ⟨ι, _, succ, δ, hδ⟩ := exists_stickTrack ho.add_one hW' hwin'
  -- what is left of the gap
  have hkey : stickSet (c + 1) (F '' W ∪ Y) ∩ {p | p.1 < lastGap c} =
      spread c ⁻¹' stickSet c W := by
    have e : sectorMap '' (F '' W ∪ Y) ∩ {p | p.1 < lastGap c} = spread c ⁻¹' (sectorMap '' W) := by
      ext p
      constructor
      · rintro ⟨⟨_, ⟨q, hq, rfl⟩ | hq, rfl⟩, h⟩
        exacts [⟨q, hq, (hsF q).symm⟩, absurd h (hright _ hq).not_gt]
      · rintro ⟨q, hq, e⟩
        obtain rfl := (spread_bijective hc).1 ((hsF q).trans e)
        exact ⟨⟨_, Or.inl ⟨q, hq, rfl⟩, rfl⟩, hleft q hq⟩
    simp only [stickSet, union_inter_distrib_right, e, strandLines_inter_lastGap hc, preimage_union]
  have hoff : ∀ p ∈ stickSet (c + 1) (F '' W ∪ Y), p.1 ≠ lastGap c := by
    rintro p ((⟨_, ⟨q, hq, rfl⟩ | hq, rfl⟩ | ⟨-, r, hr⟩) | ⟨-, r, hr⟩)
    · exact (hleft q hq).ne
    · exact (hright _ hq).ne'
    all_goals exact hr ▸ (strandPlace_lt_lastGap_iff r h0).2
  have hU' : IsOpen (spread c ⁻¹' U ∩ {p | p.1 < lastGap c} ∪ {p | lastGap c < p.1}) :=
    ((hU.preimage (contDiff_spread c).continuous).inter
      (isOpen_lt continuous_fst continuous_const)).union (isOpen_lt continuous_const continuous_fst)
  obtain ⟨N, M, b, a, hp, hsub⟩ := hδ.exists_isFlatPicture hU' fun p hp =>
    (lt_or_gt_of_ne (hoff p hp)).imp (fun h => ⟨hS (hkey.le ⟨hp, h⟩), h⟩) id
  obtain ⟨N', M', b', a', hp', hset⟩ := exists_flatPicture_init hc hp fun p h => by
    rcases hsub h with ((h | h) | ⟨-, r, t, ht, hr⟩) | ⟨-, r, t, ht, hr⟩
    · exact h.2.ne
    · exact ne_of_gt h
    all_goals exact hr ▸ (strandPlace_lt_lastGap_iff r ht).2
  rw [hkey, image_preimage_eq _ (spread_bijective hc).2] at hp'
  refine ⟨N', M', b', a', hp', hset.le.trans ?_⟩
  rintro _ ⟨p, ⟨hp, h⟩, rfl⟩
  rcases hsub hp with ((h' | h') | h') | h'
  · exact Or.inl (Or.inl h'.1)
  · exact (lt_asymm (show p.1 < lastGap c from h) h').elim
  · exact Or.inl (Or.inr ((strandBands_inter_lastGap hc _).le ⟨h', h⟩))
  · exact Or.inr ((strandBands_inter_lastGap hc _).le ⟨h', h⟩)

/-! ### The sticks -/

/-- **The picture of a matching which joins two neighbours at the lower edge** turns back there. -/
theorem exists_turnbackPicture {c : ℕ} (v : PlanarMatching c c) {k k' : Fin c}
    (hk : (k' : ℕ) = k + 1) (hv : v.partner (.inl k) = .inl k') :
    ∃ (W : Set (ℝ × ℝ)) (N M : ℕ) (b : Fin N → ℝ × ℝ → ℝ × ℝ) (a : Fin M → ℝ × ℝ → ℝ × ℝ),
      IsPlanarTangle (stripRow (WRT.cableRow (3 / 2) c)) (stripRow (WRT.cableRow (3 / 2) c)) (-1) 1
          W v 0 ∧
        HasWeb (range (stripRow (WRT.cableRow (3 / 2) c)))
          (range (stripRow (WRT.cableRow (3 / 2) c))) (-1) 1 W ∧
        (∀ w ∈ W, |w.1| < 3 / 4) ∧ IsFlatPicture c c (stickSet c W) b a ∧
        IsConnected (stickSet c W ∩ columnShare c k k' (17 / 8)) ∧
        Skein.bandSet b ∪ Skein.arcSet a ⊆ columnGuard c k k' (17 / 8) ∪
          strandBands c (Icc (-24) (-22)) ∪ strandBands c (Icc 22 24) := by
  have hlam : (3 / 2 : ℝ) ∈ Ioc (0 : ℝ) (3 / 2) := ⟨by norm_num, le_rfl⟩
  obtain ⟨n, rfl⟩ : ∃ n, c = n + 2 := ⟨c - 2, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ l : Fin (n + 1), l.castSucc = k := ⟨⟨k, by omega⟩, rfl⟩
  obtain rfl : k' = k.succ := Fin.ext (by simpa using hk)
  obtain ⟨D, rfl⟩ := PlanarMatching.exists_eq_insertCap v k hv
  rw [← (PlanarMatching.capAt_comp k D).1]
  obtain ⟨K, γ, w₀, w, hK, hγ, hT, hW1, hconn, hcol, hshare⟩ := exists_stickArcs hlam k D
  obtain ⟨hweb, hwin⟩ := hasWeb_stickArcs hK hγ hcol
  have hend : ∀ r, r = k.castSucc ∨ r = k.succ →
      (stripRow (WRT.cableRow (3 / 2) (n + 2)) r, -1) ∈ ⋃ z, K z '' Icc 0 1 := fun r hr => by
    obtain ⟨s, rfl⟩ : ∃ s, PlanarMatching.skipEquiv k (.inl s) = r :=
      hr.elim (fun h => ⟨0, h ▸ Fin.ext (by simp)⟩) fun h => ⟨1, h ▸ Fin.ext (by simp)⟩
    exact mem_iUnion.2 ⟨.inl s, 0, left_mem_Icc.2 zero_le_one, hK.apply_zero _⟩
  obtain ⟨hconn', hguard⟩ := stickSet_turnback k hconn
    (subset_union_left.trans subset_union_left) hcol hshare hend
  obtain ⟨N, M, b, a, hp, hsub⟩ :=
    exists_flatPicture_of_hasWeb hweb hwin (isOpen_columnGuard _ _ _ _) hguard
  exact ⟨_, N, M, b, a, hT, hweb, hwin, hp, hconn', hsub⟩

/-- **The picture of a matching of a cable with itself**, for any number of strands: straight for
the straight matching, and else one which turns back. -/
theorem exists_stickPicture_all (c : ℕ) (v : PlanarMatching c c) :
    ∃ (W : Set (ℝ × ℝ)) (N M : ℕ) (b : Fin N → ℝ × ℝ → ℝ × ℝ) (a : Fin M → ℝ × ℝ → ℝ × ℝ),
      IsPlanarTangle (stripRow (WRT.cableRow (3 / 2) c)) (stripRow (WRT.cableRow (3 / 2) c)) (-1) 1
          W v 0 ∧
        (∀ w ∈ W, |w.1| < 1 ∧ w.2 ∈ Icc (-1 : ℝ) 1) ∧ IsStick c v W b a := by
  have hlam : (3 / 2 : ℝ) ∈ Ioc (0 : ℝ) (3 / 2) := ⟨by norm_num, le_rfl⟩
  by_cases hv : v = PlanarMatching.id c
  · obtain ⟨N, M, b, a, hp, hset⟩ := exists_straightPicture c
    have hinj : Injective (stripRow (WRT.cableRow (3 / 2) c)) := fun r r' h =>
      (WRT.cableRow_spec hlam c).2 (by simp only [stripRow] at h; linarith)
    have hT := Canon.Skein.BoxAlgebra.isPlanarTangle_segments hinj (a := -1) (b := 1) (by norm_num)
    refine ⟨_, N, M, b, a, hv ▸ hT, fun w hw => ⟨?_, hT.level_mem hw⟩,
      (stickSet_straight c).symm ▸ hp, fun _ => hset, fun h => absurd hv h⟩
    obtain ⟨r, hr⟩ := mem_iUnion.1 hw
    have h := (WRT.cableRow_spec hlam c).1 r
    rw [(Canon.Skein.mem_graphPiece.1 hr).2, stripRow, abs_div, abs_two]
    linarith
  obtain ⟨i, i', hi, hvi⟩ := PlanarMatching.exists_adjacent_of_ne_id v hv
  obtain ⟨W, N, M, b, a, hT, -, hW, hp, hS, hU⟩ := exists_turnbackPicture v hi hvi
  exact ⟨W, N, M, b, a, hT, fun w hw => ⟨(hW w hw).trans (by norm_num), hT.level_mem hw⟩, hp,
    fun h => absurd h hv, fun _ => ⟨i, i', hi.symm, hS, hU⟩⟩

end FurtherNotions.PointAction

end
