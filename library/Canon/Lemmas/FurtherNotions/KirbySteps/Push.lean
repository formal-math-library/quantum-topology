/-
A part of a framed link is pushed through a standard 1-handle.
-/
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.SupportedFamilyFibre
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.StandardCable
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# A part of a framed link is pushed through a 1-handle

Over one foot of a standing 1-handle a framed link consists of straight strips below a part `f`,
which lies between two heights, and of other straight strips above it; over the other foot it
consists of the continuations of the lower strips.  An isotopy pushes `f` through the handle, so
that it comes out over the other foot, turned upside down.

## Main definitions

* `FurtherNotions.RelativeHandlebody.legPoint i Z b x z`: the point at the height `z` above the foot `b`
  of the standard handle `i` at the height `Z`, over the point `x` of the cross-section.
* `FurtherNotions.RelativeHandlebody.Region.IsDrawnOver`: a subset of the front boundary is drawn over a
  foot as a given set.

## Main results

* `FurtherNotions.RelativeHandlebody.exists_push`: the isotopy.
-/

open Set Function Manifold Metric Skein
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-! ### Moves of a line -/

/-- A closed interval may be translated inside an open one by a family of diffeomorphisms with
support in the open interval. -/
theorem exists_isSupportedFamily_translate {l r a b c : ℝ} (hl : l < a) (hl' : l < a + c)
    (hr : b < r) (hr' : b + c < r) :
    ∃ Φ : ℝ → ℝ → ℝ, IsSupportedFamily (Ioo l r) Φ ∧ StrictMono (Φ 1) ∧
      ∀ t ∈ Icc a b, Φ 1 t = t + c := by
  let f : ℝ → ℝ → ℝ := fun s t => t + s * c
  have hf : ContDiff ℝ ∞ (uncurry f) := contDiff_snd.add (contDiff_fst.mul contDiff_const)
  obtain ⟨Φ, τ, hΦ, -, -, -, hτ1, -, h⟩ := exists_supportedFamily_extending (K := Icc a b)
    (O := Ioo l r) (V := ∅) isCompact_Icc isOpen_univ (subset_univ _) (f := f) hf.contDiffOn
    (fun t _ => by simp [f]) isOpen_Ioo isOpen_empty (fun _ _ h => h.1.elim)
    (fun s _ => (add_left_injective (s * c)).injOn) (fun s _ t _ => by
      rw [show fderiv ℝ (f s) t = ContinuousLinearMap.id ℝ ℝ from
        ((hasFDerivAt_id t).add_const (s * c)).fderiv]
      exact bijective_id) fun s hs t ht => Or.inl (by
        have h1 : t + s * c = (1 - s) * t + s * (t + c) := by ring
        show t + s * c ∈ Ioo l r
        rw [h1]
        exact convex_Ioo l r ⟨hl.trans_le ht.1, ht.2.trans_lt hr⟩
          ⟨by linarith [ht.1], by linarith [ht.2]⟩ (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel 1 s))
  refine ⟨Φ, hΦ, ((hΦ.contDiff 1).continuous.strictMono_of_inj (hΦ.bijective 1).1).resolve_right
    fun hanti => ?_, fun t ht => ?_⟩
  · have h2 := hanti (show r < r + 1 by linarith)
    rw [hΦ.eq_of_notMem 1 fun h => (lt_irrefl r h.2), hΦ.eq_of_notMem 1 fun h => by
      linarith [h.2]] at h2
    linarith
  · rw [(eventually_nhdsSet_iff_forall.1 h t ht).self_of_nhds 1, hτ1]
    simp [f]

/-! ### Heights in a standard cable -/

/-- The points of a cable below a height `a`, for `9 / 20 ≤ a`, are those with a parameter below
`a + 3 / 4`. -/
theorem cableHeight_lt_iff {x : ℝ × ℝ} {t a : ℝ} (ha : 9 / 20 ≤ a) :
    cableHeight (x, t) < a ↔ t < a + 3 / 4 := by
  have e : cableHeight (x, a + 3 / 4) = a := by
    rw [cableHeight_of_ge (q := (x, a + 3 / 4)) (by linarith)]
    linarith
  conv_lhs => rw [← e]
  exact (strictMono_cableHeight x).lt_iff_lt

/-- The points of a cable above a height `a`, for `9 / 20 ≤ a`, are those with a parameter above
`a + 3 / 4`. -/
theorem lt_cableHeight_iff {x : ℝ × ℝ} {t a : ℝ} (ha : 9 / 20 ≤ a) :
    a < cableHeight (x, t) ↔ a + 3 / 4 < t := by
  have e : cableHeight (x, a + 3 / 4) = a := by
    rw [cableHeight_of_ge (q := (x, a + 3 / 4)) (by linarith)]
    linarith
  conv_lhs => rw [← e]
  exact (strictMono_cableHeight x).lt_iff_lt

/-! ### Sets drawn over a foot -/

/-- The point at the height `z` above the foot `b` of the standard handle `i` at the height `Z`,
over the point `x` of the cross-section of the legs. -/
def legPoint (i : ℕ) (Z : ℝ) (b : Bool) (x : ℝ × ℝ) (z : ℝ) : Space :=
  standardFoot i Z b !₂[8 * (x.1 * spread z), 8 * (x.2 * spread z), 8 * z]

/-- The points of a standard cable are points over the cross-section of the legs. -/
theorem standardFoot_cableRay (i : ℕ) (Z : ℝ) (b : Bool) (q : (ℝ × ℝ) × ℝ) :
    standardFoot i Z b (cableRay 1 q) = legPoint i Z b q.1 (cableHeight q) := by
  rw [legPoint, cableRay, one_mul]

/-- The columns of the height `h` over the feet of the standard handle `i` at the height `Z` lie in
the region and are free of other feet. -/
def Region.IsFreeAbove (R : Region) (i : ℕ) (Z h : ℝ) : Prop :=
  ∀ (b : Bool) (p : Space), |p 0 - standardFoot i Z b 0 0| < 1 / 4 → 0 < p 2 - Z → p 2 - Z < h →
    p ∈ R.carrier ∧ ∀ ψ ∈ R.feet, ∀ (c : Bool), ∀ v ∈ closedBall (0 : Space) 2, ψ c v = p →
      ψ = standardFoot i Z ∧ c = b

/-- Over the foot `b` of the standard handle `i` at the height `Z`, up to the height `h`, the subset
`A` of the front boundary is drawn as the set `P` in the coordinates of the legs. -/
def Region.IsDrawnOver (R : Region) (i : ℕ) (Z h : ℝ) (b : Bool) (A : Set R.Front)
    (P : Set ((ℝ × ℝ) × ℝ)) : Prop :=
  ∀ x : ℝ × ℝ, |x.1| < 1 / 4 → ∀ z ∈ Ioo 0 h, legPoint i Z b x z ∈ R.outside →
    (legPoint i Z b x z ∈ R.trace A ↔ (x, z) ∈ P)

/-- Vertical strips over `S` below the height `a`, a set `f` between the heights `a` and `b`, and
vertical strips over `T` above the height `b`. -/
def pile (a b : ℝ) (S : Set (ℝ × ℝ)) (f : Set ((ℝ × ℝ) × ℝ)) (T : Set (ℝ × ℝ)) :
    Set ((ℝ × ℝ) × ℝ) :=
  {q | q.2 < a ∧ q.1 ∈ S ∨ (a ≤ q.2 ∧ q.2 ≤ b) ∧ q ∈ f ∨ b < q.2 ∧ q.1 ∈ T}

variable {R : Region} {i : ℕ} {Z h a b : ℝ} {S T K : Set (ℝ × ℝ)} {f : Set ((ℝ × ℝ) × ℝ)}

/-- The points of a leg outside the feet have a parameter above `-1`. -/
theorem neg_one_lt_of_legPoint_mem_outside (hφ : standardFoot i Z ∈ R.feet) {c : Bool}
    {q : (ℝ × ℝ) × ℝ} (hq : legPoint i Z c q.1 (cableHeight q) ∈ R.outside) : -1 < q.2 := by
  by_contra hle
  have hle' := not_lt.1 hle
  refine hq.2 (mem_biUnion hφ (mem_iUnion.2 ⟨c, cableRay 1 q, ?_, standardFoot_cableRay i Z c q⟩))
  rw [mem_closedBall_zero_iff, norm_cableRay_of_le (one_pow 2) (by linarith)]
  calc (2 : ℝ) ^ q.2 ≤ 2 ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hle'
    _ = 1 / 2 := by rw [Real.rpow_neg_one, one_div]

/-- The set described by `pile`, in terms of the coordinate `t` of a cable. -/
def cablePile (a b : ℝ) (S : Set (ℝ × ℝ)) (f : Set ((ℝ × ℝ) × ℝ)) (T : Set (ℝ × ℝ)) :
    Set ((ℝ × ℝ) × ℝ) :=
  {q | q.2 < a + 3 / 4 ∧ q.1 ∈ S ∨ (a + 3 / 4 ≤ q.2 ∧ q.2 ≤ b + 3 / 4) ∧ (q.1, q.2 - 3 / 4) ∈ f ∨
    b + 3 / 4 < q.2 ∧ q.1 ∈ T}

/-- A pile of strips, in terms of the heights and in terms of the parameters of a cable. -/
theorem mem_pile_cableHeight_iff {x : ℝ × ℝ} {t : ℝ} (ha : 9 / 20 ≤ a) (hb : 9 / 20 ≤ b) :
    (x, cableHeight (x, t)) ∈ pile a b S f T ↔ (x, t) ∈ cablePile a b S f T := by
  refine or_congr (and_congr_left' (cableHeight_lt_iff ha)) (or_congr ?_
    (and_congr_left' (lt_cableHeight_iff hb)))
  rw [← not_lt, ← not_lt, cableHeight_lt_iff ha, lt_cableHeight_iff hb, not_lt, not_lt]
  refine and_congr_right fun h' => ?_
  rw [cableHeight_of_ge (q := (x, t)) ((by linarith : 6 / 5 ≤ a + 3 / 4).trans h'.1)]

/-- The effect of the move on a pile of strips, seen from the other foot. -/
theorem mem_cablePile_turned_iff {Ψ : ℝ → ℝ} (hΨ : StrictMono Ψ) (hab : a ≤ b)
    (hΨ1 : ∀ t ∈ Icc (a + 3 / 4) (b + 3 / 4), Ψ t = t + -(a + b + 3 / 2))
    {x : ℝ × ℝ} {s t : ℝ} (e : Ψ s = -t) :
    (x, t) ∈ cablePile a b T {q | (q.1, a + b - q.2) ∈ f} S ↔ (x, s) ∈ cablePile a b S f T := by
  have hΨa := hΨ1 (a + 3 / 4) ⟨le_rfl, by linarith⟩
  have hΨb := hΨ1 (b + 3 / 4) ⟨by linarith, le_rfl⟩
  have i1 : t < a + 3 / 4 ↔ b + 3 / 4 < s := by
    rw [← hΨ.lt_iff_lt (b := s), hΨb, e]
    constructor <;> intro <;> linarith
  have i2 : b + 3 / 4 < t ↔ s < a + 3 / 4 := by
    rw [← hΨ.lt_iff_lt (a := s), hΨa, e]
    constructor <;> intro <;> linarith
  have i3 : (a + 3 / 4 ≤ t ∧ t ≤ b + 3 / 4) ∧ (x, a + b - (t - 3 / 4)) ∈ f ↔
      (a + 3 / 4 ≤ s ∧ s ≤ b + 3 / 4) ∧ (x, s - 3 / 4) ∈ f := by
    rw [← not_lt, ← not_lt, i1, i2, not_lt, not_lt, and_comm (a := s ≤ b + 3 / 4)]
    refine and_congr_right fun h' => ?_
    have h6 : a + b - (t - 3 / 4) = s - 3 / 4 := by linarith [hΨ1 s h']
    rw [h6]
  show t < a + 3 / 4 ∧ x ∈ T ∨ (a + 3 / 4 ≤ t ∧ t ≤ b + 3 / 4) ∧ (x, a + b - (t - 3 / 4)) ∈ f ∨
    b + 3 / 4 < t ∧ x ∈ S ↔ s < a + 3 / 4 ∧ x ∈ S ∨
      (a + 3 / 4 ≤ s ∧ s ≤ b + 3 / 4) ∧ (x, s - 3 / 4) ∈ f ∨ b + 3 / 4 < s ∧ x ∈ T
  rw [i1, i2, i3]
  tauto

/-- A set that is drawn over a foot, in terms of the parameters of a cable. -/
theorem Region.IsDrawnOver.mem_iff {c : Bool} {A : Set R.Front} {P : Set ((ℝ × ℝ) × ℝ)}
    (hD : R.IsDrawnOver i Z h c A P) (hh : 9 / 20 ≤ h) {q : (ℝ × ℝ) × ℝ} (hx : |q.1.1| < 1 / 4)
    (ht : -1 < q.2) (ht' : q.2 < h + 3 / 4) (hq : standardFoot i Z c (cableRay 1 q) ∈ R.outside) :
    standardFoot i Z c (cableRay 1 q) ∈ R.trace A ↔ (q.1, cableHeight q) ∈ P := by
  rw [standardFoot_cableRay] at hq ⊢
  exact hD q.1 hx (cableHeight q) ⟨cableHeight_pos ht, (cableHeight_lt_iff (x := q.1) hh).2 ht'⟩ hq

/-- **A part of a framed link is pushed through a 1-handle.** -/
theorem exists_push (hφ : standardFoot i Z ∈ R.feet) (hfree : R.IsFreeAbove i Z h)
    (hK : IsCompact K) (hKO : ∀ x ∈ K, |x.1| < 1 / 4) (ha : 9 / 20 ≤ a) (hab : a ≤ b) (hb : b < h)
    (hS : S ⊆ K) (hT : T ⊆ K) (hf : ∀ q ∈ f, q.1 ∈ K) (L : FramedLink (𝓡 3) R.Front)
    (h0 : R.IsDrawnOver i Z h false L (pile a b S f T))
    (h1 : R.IsDrawnOver i Z h true L {q | q.1 ∈ S}) :
    ∃ L' : FramedLink (𝓡 3) R.Front, L.IsotopicB L' ∧
      R.IsDrawnOver i Z h false L' {q | q.1 ∈ T} ∧
      R.IsDrawnOver i Z h true L' (pile a b T {q | (q.1, a + b - q.2) ∈ f} S) ∧
      ∀ p, (∀ c, ∀ x : ℝ × ℝ, |x.1| < 1 / 4 → ∀ z ∈ Ioo 0 h, legPoint i Z c x z ≠ p) →
        (p ∈ R.trace L' ↔ p ∈ R.trace L) := by
  have hh : 9 / 20 ≤ h := by linarith
  have hcab := isCable_standardFoot (R := R) (i := i) (Z := Z) (σ := 1) (h := h + 3 / 4) (one_pow 2)
    (by linarith) hφ fun b p h1 h2 h3 => hfree b p h1 (by rwa [one_mul] at h2) (by
      rw [one_mul] at h3
      linarith)
  obtain ⟨Φ, hΦ, hmono, hΦ1⟩ := exists_isSupportedFamily_translate (l := -(h + 3 / 4))
    (r := h + 3 / 4) (a := a + 3 / 4) (b := b + 3 / 4) (c := -(a + b + 3 / 2)) (by linarith)
    (by linarith) (by linarith) (by linarith)
  obtain ⟨β, hβ, -, hβ1, C, hCc, hCO, hβ0⟩ := exists_contDiff_eq_one_near hK hcab.isOpen hKO
  obtain ⟨L', hL', h2, h3⟩ := hcab.exists_isotopicB (hΦ.fibre_snd hβ hCc hCO hβ0) L
  -- the moved link is known from the coordinate `s` of the point that is moved to a given one
  have hQ : ∀ c, ∀ q ∈ {x : ℝ × ℝ | |x.1| < 1 / 4} ×ˢ Ioo (-1) (h + 3 / 4), ∀ s,
      (q.1, Φ (1 * β q.1) s) = Region.cableTurn c q →
        (standardFoot i Z c (cableRay 1 q) ∈ R.trace L' ↔ (q.1, s) ∈ cablePile a b S f T) := by
    intro c q hq s e
    have hs : s ∈ Ioo (-(h + 3 / 4)) (h + 3 / 4) := by
      refine (hΦ.mem_iff (1 * β q.1) s).1 ?_
      rw [show Φ (1 * β q.1) s = (Region.cableTurn c q).2 from congrArg Prod.snd e]
      exact (hcab.cableTurn_mem c hq).2
    rcases lt_or_ge (-1) s with hs2 | hs2
    · have hm : (q.1, s) ∈ {x : ℝ × ℝ | |x.1| < 1 / 4} ×ˢ Ioo (-1) (h + 3 / 4) := ⟨hq.1, hs2, hs.2⟩
      rw [h2 false c (q.1, s) hm q hq e, h0.mem_iff (q := (q.1, s)) hh hm.1 hs2 hs.2
        (hcab.mem_outside _ _ hm),
        mem_pile_cableHeight_iff ha (ha.trans hab)]
    · have hm : (q.1, -s) ∈ {x : ℝ × ℝ | |x.1| < 1 / 4} ×ˢ Ioo (-1) (h + 3 / 4) :=
        ⟨hq.1, by linarith, by linarith [hs.1]⟩
      have e' : (q.1, Φ (1 * β q.1) (- -s)) = Region.cableTurn c q := by rwa [neg_neg]
      rw [h2 true c (q.1, -s) hm q hq e', h1.mem_iff (q := (q.1, -s)) hh hm.1 hm.2.1
        hm.2.2 (hcab.mem_outside _ _ hm)]
      have h4 : s < a + 3 / 4 := by linarith
      simp [cablePile, h4, h4.not_ge, (h4.trans_le (by linarith : a + 3 / 4 ≤ b + 3 / 4)).not_gt]
  have key : ∀ c, ∀ x : ℝ × ℝ, |x.1| < 1 / 4 → ∀ z ∈ Ioo 0 h, legPoint i Z c x z ∈ R.outside →
      ∃ t s, cableHeight (x, t) = z ∧ -1 < t ∧ (x, Φ (1 * β x) s) = Region.cableTurn c (x, t) ∧
        (legPoint i Z c x z ∈ R.trace L' ↔ (x, s) ∈ cablePile a b S f T) := by
    intro c x hx z hz hz'
    obtain ⟨t, rfl⟩ := exists_cableHeight_eq x hz.1
    have ht : -1 < t := neg_one_lt_of_legPoint_mem_outside (q := (x, t)) hφ hz'
    have ht' : t < h + 3 / 4 := (cableHeight_lt_iff hh).1 hz.2
    obtain ⟨s, hs⟩ := (hΦ.bijective (1 * β x)).2 (Region.cableTurn c (x, t)).2
    have e : (x, Φ (1 * β x) s) = Region.cableTurn c (x, t) := by
      rw [hs]
      cases c <;> rfl
    refine ⟨t, s, rfl, ht, e, ?_⟩
    rw [← hQ c (x, t) ⟨hx, ht, ht'⟩ s e, standardFoot_cableRay]
  have hβK : ∀ x ∈ K, 1 * β x = 1 := fun x hx => by
    rw [one_mul, (eventually_nhdsSet_iff_forall.1 hβ1 x hx).self_of_nhds]
  have hoff : ∀ x ∉ K, ∀ s, (x, s) ∉ cablePile a b S f T := by
    rintro x hx s (h5 | h5 | h5)
    exacts [hx (hS h5.2), hx (hf _ h5.2), hx (hT h5.2)]
  refine ⟨L', hL', fun x hx z hz hz' => ?_, fun x hx z hz hz' => ?_, fun p hp => ?_⟩
  · obtain ⟨t, s, -, ht, e, h4⟩ := key false x hx z hz hz'
    rw [h4]
    by_cases hxK : x ∈ K
    · have hs : b + 3 / 4 < s := by
        rw [← hmono.lt_iff_lt, hΦ1 _ ⟨by linarith, le_rfl⟩, ← hβK x hxK,
          show Φ (1 * β x) s = t from congrArg Prod.snd e]
        linarith
      simp [cablePile, hs, hs.not_ge, ((by linarith : a + 3 / 4 ≤ b + 3 / 4).trans_lt hs).not_gt]
    · exact iff_of_false (hoff x hxK s) fun h5 => hxK (hT h5)
  · obtain ⟨t, s, rfl, ht, e, h4⟩ := key true x hx z hz hz'
    rw [h4, mem_pile_cableHeight_iff ha (ha.trans hab)]
    by_cases hxK : x ∈ K
    · rw [hβK x hxK] at e
      exact (mem_cablePile_turned_iff hmono hab hΦ1 (congrArg Prod.snd e)).symm
    · refine iff_of_false (hoff x hxK s) ?_
      rintro (h5 | h5 | h5)
      exacts [hxK (hT h5.2), hxK (hf _ h5.2), hxK (hS h5.2)]
  · refine h3 p fun c hc => ?_
    obtain ⟨q, hq, rfl⟩ := hc
    exact hp c q.1 hq.1 (cableHeight q) ⟨cableHeight_pos hq.2.1,
      (cableHeight_lt_iff (x := q.1) hh).2 hq.2.2⟩ (standardFoot_cableRay i Z c q).symm

end FurtherNotions.RelativeHandlebody

end
