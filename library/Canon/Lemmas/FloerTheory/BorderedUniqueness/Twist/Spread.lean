/-
Counted polygons pulled back along the collapse of the finger.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Collapse
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Faces
import Canon.Lemmas.BorderedFloer.GeometricTwist.Strip

/-!
# Counted polygons and the collapse of the finger

Pulled back to the fingered code, a union of faces of the twisted code keeps its corners at the
kept crossings and has none, two or four corners at each crossing of the finger.  It keeps its
bigons and triangles and gains squares, so it is counted exactly when it was.

## Main results

* `FloerTheory.BorderedUniqueness.isCountedPolygon_spread_iff`: the pullback keeps being counted.
-/

open Function BorderedFloer BorderedFloer.GeometricTwist BorderedFloer.CodeGluing HeegaardFloer

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {m g n : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {P : Finset (Fin m × ZMod 4)}
  (s : TwistSite p₀ edge low P n) (R : ℕ)

/-! ### Defects -/

/-- The weight of a corner in the defect of its face: one at a bigon, one at the extra point. -/
def cornerWeight {N : ℕ} (z : Fin N) (f : Fin N × ZMod 4 → Fin N × ZMod 4)
    (d : Fin N × ZMod 4) : ℤ :=
  (if faceNext f (faceNext f d) = d then 1 else 0) + if d.1 = z then 1 else 0

/-- **The Euler count of a union of small faces** is half the sum of the weights of its corners
and the single corners. -/
theorem two_mul_euler {N : ℕ} {z : Fin N} {f : Fin N × ZMod 4 → Fin N × ZMod 4}
    (hf : ∀ d, f (f d) = d) {B S : Finset (Fin N × ZMod 4)} (hsmall : HasSmallFaces z f B)
    (hS : IsFaceUnion f B S) (hsurf : ∀ p, IsSurfacePattern (pattern S p))
    (h3 : ∀ p, cornerCount S p ≠ 3) :
    2 * (2 * ((S.image (faceOf f)).card : ℤ) + ∑ p, eulerWeight (pattern S p)) =
      ∑ d ∈ S, cornerWeight z f d + (Finset.univ.filter fun p => cornerCount S p = 1).card := by
  have key : ∀ T : ZMod 4 → Bool, IsSurfacePattern T → patternCount T ≠ 3 →
      2 * eulerWeight T + patternCount T = if patternCount T = 1 then 1 else 0 := by
    unfold IsSurfacePattern patternCount eulerWeight
    decide
  have hsum : ∀ p, 2 * eulerWeight (pattern S p) + (cornerCount S p : ℤ) =
      if cornerCount S p = 1 then 1 else 0 := fun p => by
    rw [cornerCount_eq_patternCount]
    exact key _ (hsurf p) (cornerCount_eq_patternCount S p ▸ h3 p)
  have hcard : (S.card : ℤ) = ∑ p, (cornerCount S p : ℤ) := by
    rw [← Nat.cast_sum, Nat.cast_inj]
    simp only [cornerCount, Finset.card_filter]
    rw [← Fintype.sum_prod_type (fun d : Fin N × ZMod 4 => if d ∈ S then 1 else 0),
      Finset.sum_boole]
    simp
  have htot := Finset.sum_congr (s₁ := Finset.univ) rfl fun p _ => hsum p
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hcard, Finset.sum_boole] at htot
  have hfibre : ∀ F ∈ S.image (faceOf f), S.filter (fun d => faceOf f d = F) = F := by
    intro F hF
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hF
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2 ▸ GeometricTwist.self_mem_faceOf hf x, fun h =>
      ⟨GeometricTwist.faceOf_subset hf hS.1 hd h, GeometricTwist.faceOf_eq_of_mem hf h⟩⟩
  have hdefect : ∀ F ∈ S.image (faceOf f), ∑ x ∈ F, cornerWeight z f x = 4 - (F.card : ℤ) := by
    intro F hF
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hF
    have htwo : ∀ x ∈ faceOf f d, faceNext f (faceNext f x) = x ↔
        ((faceOf f d).card = 1 ∨ (faceOf f d).card = 2) := fun x hx => by
      rw [CodeGluing.faceNext_faceNext_eq_iff hf x, GeometricTwist.faceOf_eq_of_mem hf hx]
    have hs := hsmall d (hS.2 d hd)
    simp only [cornerWeight, Finset.sum_add_distrib, Finset.sum_boole,
      Finset.filter_congr htwo]
    split_ifs at hs with hz
    · rw [Finset.filter_false_of_mem fun x _ => by omega, hs.1, hs.2]
      rfl
    · rw [Finset.filter_false_of_mem (p := fun x : Fin N × ZMod 4 => x.1 = z)
        fun x hx e => hz (Finset.mem_image.2 ⟨x, hx, e⟩)]
      rcases hs with hs | hs
      · rw [Finset.filter_true_of_mem fun x _ => Or.inr hs, hs]
        rfl
      · rw [Finset.filter_false_of_mem fun x _ => by omega, hs]
        rfl
  have hweights : ∑ d ∈ S, cornerWeight z f d =
      ∑ F ∈ S.image (faceOf f), (4 - (F.card : ℤ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := faceOf f)
      fun d hd => Finset.mem_image_of_mem _ hd]
    exact Finset.sum_congr rfl fun F hF => by rw [hfibre F hF, hdefect F hF]
  rw [hweights, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Nat.cast_sum,
    ← GeometricTwist.card_eq_sum_card hf hS.1]
  linarith

/-! ### The corners of a pullback -/

variable {T : Finset (Fin (m + n) × ZMod 4)}

theorem mem_spread_kept {q : Fin (m + n)} {j : ZMod 4} :
    (kept R q, j) ∈ spread s R T ↔ (q, j) ∈ T := by
  rw [mem_spread, collapse_kept]

theorem pattern_spread_kept (q : Fin (m + n)) :
    pattern (spread s R T) (kept R q) = pattern T q :=
  funext fun j => by simp only [pattern, mem_spread_kept]

theorem cornerCount_spread_kept (q : Fin (m + n)) :
    cornerCount (spread s R T) (kept R q) = cornerCount T q := by
  rw [cornerCount_eq_patternCount, cornerCount_eq_patternCount, pattern_spread_kept]

/-- The pattern at a crossing of the finger: its two corners on each side of the circle agree. -/
def sidePattern (f : ZMod 4) (a b : Bool) (j : ZMod 4) : Bool :=
  if j = f ∨ j = f + 3 then a else b

theorem pattern_spread_side {side : ℕ → Fin (m + n + (R + R))}
    (hs : side = far s R ∨ side = near s R) {k : ℕ} (h : 1 ≤ k) (h' : k ≤ R) :
    pattern (spread s R T) (side k) = sidePattern (s.dir k)
      (decide ((s.copy k, s.dir k) ∈ T)) (decide ((s.copy k, s.dir k + 1) ∈ T)) := by
  funext j
  simp only [pattern, mem_spread, collapse_side s R hs h h', sidePattern]
  split_ifs with hj <;> rfl

/-- **Every crossing is kept or on a side of the finger.** -/
theorem forall_crossing_iff {Q : Fin (m + n + (R + R)) → Prop} :
    (∀ p, Q p) ↔ (∀ q, Q (kept R q)) ∧
      ∀ k, 1 ≤ k → k ≤ R → Q (far s R k) ∧ Q (near s R k) := by
  refine ⟨fun h => ⟨fun q => h _, fun k _ _ => ⟨h _, h _⟩⟩, fun ⟨h, h'⟩ p => ?_⟩
  rcases eq_kept_or_finger s R p with ⟨q, rfl⟩ | ⟨k, hk, hk', rfl | rfl⟩
  exacts [h q, (h' k hk hk').1, (h' k hk hk').2]

/-! ### Steps and bigons -/

theorem outerCorner_injective : Injective (outerCorner s R) :=
  LeftInverse.injective (collapse_outerCorner s R)

theorem outerCorner_mem_iff {d : Fin (m + n) × ZMod 4} :
    outerCorner s R d ∈ spread s R T ↔ d ∈ T := by
  rw [mem_spread, collapse_outerCorner]

theorem outerCorner_fst_eq_iff {d : Fin (m + n) × ZMod 4} :
    (outerCorner s R d).1 = kept R (old n p₀) ↔ d.1 = old n p₀ := by
  unfold outerCorner
  split_ifs with h
  · refine iff_of_false (fun e => kept_ne_far s R h.1 h.2.1 _ e.symm) fun he => ?_
    rw [he, place_old] at h
    omega
  · exact kept_inj

section Union

variable (hR : R ≤ n) (hRP : (s.pt R, s.dir R) ∈ P)
  (hT : IsFaceUnion s.twistEdge (twistMarkTwo s) T)

include hT in
theorem notMem_last (j : ZMod 4) (hj : j = 0 ∨ j = 3) : (old n p₀, j) ∉ T := fun h => by
  refine hT.2 _ h ?_
  rcases hj with rfl | rfl
  · refine (mem_twistMarkTwo_of_inl s (e := (p₀, 0)) ?_).2 (.inl s.zero_mem)
    rw [s.kind_old, s.pos_self, if_neg, if_neg, if_neg (by omega), if_neg (by omega)]
    all_goals simp [show (0 : ZMod 4) ≠ 3 by decide, show (0 : ZMod 4) ≠ 2 by decide]
  · exact (mem_twistMarkTwo_of_inr s s.kind_three).2 le_rfl

include hR hT in
theorem root_notMem (hR1 : 1 ≤ R) :
    (old n (s.pt n), s.dir n) ∉ T ∧ (s.copy 1, s.dir 1 + 1) ∉ T :=
  ⟨fun h => hT.2 _ h (old_mem_twistMarkTwo s R hR hR1).2.1,
    fun h => hT.2 _ h (old_mem_twistMarkTwo s R hR hR1).2.2.2.1⟩

include hR hRP hT in
theorem copy_last_notMem (hR1 : 1 ≤ R) : (s.copy R, s.dir R) ∉ T := fun h => by
  refine hT.2 _ h ((mem_twistMarkTwo_of_inl s (e := (s.pt R, s.dir R)) ?_).2 (.inl hRP))
  rw [s.kind_copy hR1 hR, if_neg (TwistSite.self_ne_add _ (by decide)),
    if_neg (TwistSite.self_ne_add _ (by decide))]

include hR hRP hT in
/-- **On a union of faces the renaming commutes with passing to the next corner.** -/
theorem faceNext_outerCorner {d : Fin (m + n) × ZMod 4} (hd : d ∈ T) :
    faceNext (fingerEdge s R) (outerCorner s R d) = outerCorner s R (faceNext s.twistEdge d) := by
  by_cases hA : ∃ k, 1 ≤ k ∧ k < n ∧ d = (s.copy k, s.dir k)
  · obtain ⟨k, h, h', rfl⟩ := hA
    rw [faceNext_twist_fwd s h h']
    rcases lt_trichotomy k R with hk | rfl | hk
    · rw [outerCorner_copy s R h hk.le hR (.inl rfl),
        outerCorner_copy s R (by omega) hk hR (.inr rfl), ← farEnd_of_pos s h, ← beyondFinger,
        faceNext_beyondFinger s R hk]
    · exact absurd hd (copy_last_notMem s k hR hRP hT h)
    · have hc : ∀ i j, R < i → i ≤ n → ¬IsCrossed s R (s.copy i, j) := fun i j hi hi' hc => by
        have := hc.2.1
        rw [place_copy' s hi'] at this
        omega
      rw [outerCorner_of_not s R, outerCorner_of_not s R,
        faceNext_kept s R hR (not_isRoot_copy s R h h'.le _) (hc k _ hk h'.le),
        faceNext_twist_fwd s h h']
      · rw [← s.fwd_of_pos h, s.twistEdge_fwd h']
        exact hc _ _ (by omega) h'
      all_goals rintro ⟨-, h1, -⟩
      · rw [place_copy' s h'] at h1; omega
      · rw [place_copy' s h'.le] at h1; omega
  push Not at hA
  have hroot : ¬IsRoot s R d := by
    rintro ⟨h | h, hR1⟩ <;> subst h
    exacts [(root_notMem s R hR hT hR1).1 hd, notMem_last s hT 0 (.inl rfl) hd]
  have hmoved : ¬(1 ≤ place s d.1 ∧ place s d.1 ≤ R ∧ d.2 = s.dir (place s d.1)) := by
    rintro ⟨h1, h2, h3⟩
    have e : d = (s.copy (place s d.1), s.dir (place s d.1)) :=
      Prod.ext (copy_place s h1).2.symm h3
    rcases ((copy_place s (q := d.1) h1).1).eq_or_lt with hn | hn
    · rw [hn] at h2 e
      obtain rfl : R = n := le_antisymm hR h2
      exact copy_last_notMem s R hR hRP hT (hn ▸ h1) (e ▸ hd)
    · exact hA _ h1 hn e
  have he : fingerEnd s R d = outerCorner s R d := by
    rw [fingerEnd, outerCorner]
    refine ite_congr (propext ⟨fun h => ⟨h.1, h.2.1, .inr h.2.2⟩, fun h => ?_⟩) (fun _ => rfl)
      fun _ => rfl
    rcases h.2.2 with hj | hj
    exacts [absurd ⟨h.1, h.2.1, hj⟩ hmoved, ⟨h.1, h.2.1, hj⟩]
  rw [← he, faceNext, fingerEdge_fingerEnd s R hR hroot, fingerEnd_sub_one]
  · rfl
  intro h1 h2
  obtain ⟨hn, hq⟩ := copy_place s (q := (s.twistEdge d).1) h1
  obtain ⟨i, hi⟩ : ∃ i, place s (s.twistEdge d).1 = i + 1 :=
    ⟨place s (s.twistEdge d).1 - 1, by omega⟩
  rw [hi] at hn hq h2
  have e : d = (s.copy i, s.fwd i) := by
    rw [← s.twistEdge_twistEdge d, show s.twistEdge d = (s.copy (i + 1), s.dir (i + 1) + 2) from
      Prod.ext hq.symm h2, s.twistEdge_copy_two hn]
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [s.copy_zero, s.fwd_zero] at e
    exact notMem_last s hT 3 (.inr rfl) (e ▸ hd)
  · rw [s.fwd_of_pos hi0] at e
    exact hA i hi0 hn e

include hR hRP hT in
/-- The bigons of a pullback are those of the union. -/
theorem eq_outerCorner_of_bigon {d : Fin (m + n + (R + R)) × ZMod 4} (hd : d ∈ spread s R T)
    (h2 : faceNext (fingerEdge s R) (faceNext (fingerEdge s R) d) = d) :
    outerCorner s R (collapse s R d) = d := by
  rw [mem_spread] at hd
  obtain ⟨q, j⟩ := d
  rcases eq_kept_or_finger s R q with ⟨q, rfl⟩ | ⟨k, h, h', hq⟩
  · rw [collapse_kept] at hd ⊢
    refine outerCorner_of_not s R ?_
    rintro ⟨h, h', hj⟩
    simp only at h h' hj
    obtain ⟨i, hi⟩ : ∃ i, place s q = i + 1 := ⟨place s q - 1, by omega⟩
    rw [hi] at h h' hj
    obtain rfl : q = s.copy (i + 1) := by rw [← hi]; exact (copy_place s (by omega)).2.symm
    rcases hj with rfl | rfl
    · rcases h'.eq_or_lt with rfl | hk
      · exact copy_last_notMem s _ hR hRP hT h hd
      · rw [← s.fwd_of_pos h, ← besideCopy, faceNext_besideCopy s R hR hk,
          faceNext_crossed s R hR (by omega) hk] at h2
        exact kept_ne_near s R (by omega) hk _ (congrArg Prod.fst h2).symm
    · rw [faceNext_crossed s R hR h h', faceNext_near_two s R h'] at h2
      have e := congrArg Prod.fst h2
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [near_zero] at e
        exact s.copy_ne_old le_rfl (h'.trans hR) _ (kept_inj.1 e).symm
      · exact kept_ne_near s R hi0 (by omega) _ e.symm
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  have hlast : i + 1 = R → (s.copy (i + 1), s.dir (i + 1)) ∉ T := fun e =>
    e ▸ copy_last_notMem s R hR hRP hT (e ▸ h)
  have hfirst : i = 0 → (s.copy (i + 1), s.dir (i + 1) + 1) ∉ T := fun e =>
    e ▸ (root_notMem s R hR hT (le_trans h h')).2
  have e3 : ∀ a : ZMod 4, a - 1 = a + 3 := by decide
  rcases hq with rfl | rfl
  · obtain ⟨c0, c1, c2, c3⟩ := collapse_corners s R (.inl rfl) h h'
    rcases TwistSite.eq_add_cases (s.dir (i + 1)) j with rfl | rfl | rfl | rfl
    · rw [c0, outerCorner_copy s R h h' hR (.inl rfl)]
    · rw [c1, outerCorner_copy s R h h' hR (.inr rfl)]
    · exfalso
      rw [c2] at hd
      have hi0 : 1 ≤ i := Nat.one_le_iff_ne_zero.2 fun e => hfirst e hd
      rw [faceNext_far_two s R h', farEnd_of_pos s hi0, e3,
        faceNext_far_three s R hi0 (by omega), inFinger] at h2
      exact far_ne_near s R h h' hi0 (by omega) (congrArg Prod.fst h2).symm
    · exfalso
      rw [c3] at hd
      have hk : i + 1 < R := h'.lt_of_ne fun e => hlast e hd
      rw [faceNext_far_three s R h h', faceNext_inFinger s R hR hk] at h2
      exact far_ne_near s R h h' (by omega) hk (congrArg Prod.fst h2).symm
  · obtain ⟨c0, c1, c2, c3⟩ := collapse_corners s R (.inr rfl) h h'
    exfalso
    rcases TwistSite.eq_add_cases (s.dir (i + 1)) j with rfl | rfl | rfl | rfl
    · rw [c0] at hd
      have hk : i + 1 < R := h'.lt_of_ne fun e => hlast e hd
      rw [← nearEnd_of_pos s h, ← inFinger, faceNext_inFinger s R hR hk,
        faceNext_near_one s R (by omega) hk] at h2
      exact far_ne_near s R (by omega) hk h h' (congrArg Prod.fst h2)
    · rw [c1] at hd
      have hi0 : 1 ≤ i := Nat.one_le_iff_ne_zero.2 fun e => hfirst e hd
      rw [faceNext_near_one s R h h', faceNext_far_two s R h'] at h2
      exact far_ne_near s R hi0 (by omega) h h' (congrArg Prod.fst h2)
    · rw [c2] at hd
      have hi0 : 1 ≤ i := Nat.one_le_iff_ne_zero.2 fun e => hfirst e hd
      rw [faceNext_near_two s R h', nearEnd_of_pos s hi0, e3,
        faceNext_near_three s R hi0 (by omega), besideCopy] at h2
      exact kept_ne_near s R h h' _ (congrArg Prod.fst h2)
    · rw [c3] at hd
      have hk : i + 1 < R := h'.lt_of_ne fun e => hlast e hd
      rw [faceNext_near_three s R h h', faceNext_besideCopy s R hR hk] at h2
      exact kept_ne_near s R h h' _ (congrArg Prod.fst h2)

include hR hRP hT in
/-- The weights of the corners of a pullback add up as before. -/
theorem sum_cornerWeight_spread :
    ∑ d ∈ spread s R T, cornerWeight (kept R (old n p₀)) (fingerEdge s R) d =
      ∑ d ∈ T, cornerWeight (old n p₀) s.twistEdge d := by
  have hsub : T.image (outerCorner s R) ⊆ spread s R T := fun d hd => by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hd
    exact (outerCorner_mem_iff s R).2 ht
  rw [← Finset.sum_subset hsub fun d hd hn => ?_,
    Finset.sum_image fun a _ b _ e => outerCorner_injective s R e]
  · refine Finset.sum_congr rfl fun t ht => ?_
    rw [cornerWeight, cornerWeight, faceNext_outerCorner s R hR hRP hT ht,
      faceNext_outerCorner s R hR hRP hT ((hT.1 t).2 ht),
      if_congr (outerCorner_injective s R).eq_iff rfl rfl,
      if_congr (outerCorner_fst_eq_iff s R) rfl rfl]
  · have hne : outerCorner s R (collapse s R d) ≠ d := fun e =>
      hn (Finset.mem_image.2 ⟨_, (mem_spread s R).1 hd, e⟩)
    rw [cornerWeight, if_neg fun h => hne (eq_outerCorner_of_bigon s R hR hRP hT hd h),
      if_neg, add_zero]
    intro h
    refine hne ?_
    obtain ⟨q, j⟩ := d
    obtain rfl : q = kept R (old n p₀) := h
    rw [collapse_kept, outerCorner_of_not s R]
    simp

end Union

/-! ### Connected pullbacks -/

theorem spread_injective {U U' : Finset (Fin (m + n) × ZMod 4)}
    (h : spread s R U = spread s R U') : U = U' :=
  Finset.ext fun d => by rw [← mem_spread_kept s R (q := d.1), h, mem_spread_kept]

/-- Neighbouring corners at a crossing collapse to equal or neighbouring ones. -/
theorem collapse_neighbour (q : Fin (m + n + (R + R))) (j : ZMod 4) :
    (collapse s R (q, j + 1) = collapse s R (q, j) ∨
      collapse s R (q, j + 1) = ((collapse s R (q, j)).1, (collapse s R (q, j)).2 + 1) ∨
      collapse s R (q, j + 1) = ((collapse s R (q, j)).1, (collapse s R (q, j)).2 - 1)) := by
  rcases eq_kept_or_finger s R q with ⟨q, rfl⟩ | ⟨k, h, h', hq⟩
  · simp
  have hs : ∃ side : ℕ → Fin (m + n + (R + R)),
      (side = far s R ∨ side = near s R) ∧ q = side k := by
    rcases hq with rfl | rfl
    exacts [⟨_, .inl rfl, rfl⟩, ⟨_, .inr rfl, rfl⟩]
  obtain ⟨side, hs, rfl⟩ := hs
  rw [collapse_side s R hs h h', collapse_side s R hs h h']
  generalize s.dir k = a
  have key : ∀ a j : ZMod 4,
      let c := fun j : ZMod 4 => if j = a ∨ j = a + 3 then a else a + 1
      c (j + 1) = c j ∨ c (j + 1) = c j + 1 ∨ c (j + 1) = c j - 1 := by decide
  rcases key a j with e | e | e <;> simp [e]

section Connected

variable (hR : R ≤ n) (hRP : (s.pt R, s.dir R) ∈ P)
  (hT : IsFaceUnion s.twistEdge (twistMarkTwo s) T)

include hR hT in
theorem isFacewiseConnected_of_spread
    (h : IsFacewiseConnected (fingerEdge s R) (spread s R T)) :
    IsFacewiseConnected s.twistEdge T := by
  obtain ⟨⟨d, hd⟩, h⟩ := h
  refine ⟨⟨_, (mem_spread s R).1 hd⟩, fun U ⟨hU, hN, hF⟩ ⟨u, hu⟩ => spread_injective s R
    (h _ ⟨fun x hx => (mem_spread s R).2 (hU ((mem_spread s R).1 hx)), fun x hx hn => ?_,
      (isFaceUnion_spread s R hR ⟨hF, fun e he => hT.2 e (hU he)⟩).1⟩
      ⟨_, (outerCorner_mem_iff s R).2 hu⟩)⟩
  have key : ∀ a : ZMod 4, a - 1 + 1 = a := by decide
  have hclose : ∀ a b, a ∈ T → b ∈ U →
      (b = a ∨ b = (a.1, a.2 + 1) ∨ b = (a.1, a.2 - 1)) → a ∈ U := fun a b ha hb e => by
    rcases e with rfl | rfl | rfl
    exacts [hb, hN a ha (.inl hb), hN a ha (.inr hb)]
  obtain ⟨q, j⟩ := x
  rw [mem_spread] at hx ⊢
  rcases hn with hn | hn <;> rw [mem_spread] at hn
  · exact hclose _ _ hx hn (collapse_neighbour s R q j)
  · refine hclose _ _ hx hn ?_
    rcases collapse_neighbour s R q (j - 1) with e | e | e <;> rw [key] at e <;> rw [e]
    exacts [.inl rfl, .inr (.inr (by simp)), .inr (.inl (by simp))]

include hR hT in
theorem isFacewiseConnected_spread (h : IsFacewiseConnected s.twistEdge T) :
    IsFacewiseConnected (fingerEdge s R) (spread s R T) := by
  obtain ⟨⟨d, hd⟩, h⟩ := h
  have hS := isFaceUnion_spread s R hR hT
  refine ⟨⟨_, (outerCorner_mem_iff s R).2 hd⟩, fun U ⟨hU, hN, hF⟩ hne => ?_⟩
  have hUS : IsFaceUnion (fingerEdge s R) (fingerMarked s R) U := ⟨hF, fun e he => hS.2 e (hU he)⟩
  have hrows : RowsAgree s R U := by
    intro k hk
    have hiff : ∀ x y : Fin (m + n + (R + R)) × ZMod 4,
        (x ∈ spread s R T ↔ y ∈ spread s R T) →
        (y = (x.1, x.2 + 1) ∨ y = (x.1, x.2 - 1)) → (x ∈ U ↔ y ∈ U) := fun x y hxy e => by
      constructor <;> intro hx
      · refine hN y (hxy.1 (hU hx)) ?_
        rcases e with rfl | rfl
        exacts [.inr (by simpa using hx), .inl (by simpa using hx)]
      · refine hN x (hxy.2 (hU hx)) ?_
        rcases e with rfl | rfl
        exacts [.inl hx, .inr hx]
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · have hno : ∀ x : Fin (m + n + (R + R)) × ZMod 4, collapse s R x ∉ T → x ∉ U :=
        fun x hx hu => hx ((mem_spread s R).1 (hU hu))
      have h0 : inFinger s R 0 ∉ U := fun hu => hUS.2 _ hu (inFinger_zero_mem s R)
      have hb : besideCopy s R 0 ∉ U := hno _ (by
        rw [besideCopy_zero, collapse_kept]
        exact notMem_last s hT 3 (.inr rfl))
      refine ⟨iff_of_false h0 hb, iff_of_false (hno _ ?_) hb⟩
      rw [beyondFinger, far_zero, farEnd_zero, collapse_kept]
      exact fun hm => hT.2 _ hm ((mem_twistMarkTwo_of_inr s (s.kind_dir le_rfl)).2 le_rfl)
    have e3 : ∀ a : ZMod 4, a + 3 = a - 1 := by decide
    obtain ⟨f0, -, -, f3⟩ := collapse_corners s R (.inl rfl) hk1 hk
    obtain ⟨n0, -, -, n3⟩ := collapse_corners s R (.inr rfl) hk1 hk
    obtain ⟨t1, t2⟩ := three_mem_iff s R hF hk1 hk
    have a1 := hiff (near s R k, s.dir k) (near s R k, s.dir k + 3)
      (by rw [mem_spread, mem_spread, n0, n3]) (.inr (by rw [e3]))
    have a2 := hiff (far s R k, s.dir k) (far s R k, s.dir k + 3)
      (by rw [mem_spread, mem_spread, f0, f3]) (.inr (by rw [e3]))
    have hi : inFinger s R k = (near s R k, s.dir k) := by rw [inFinger, nearEnd_of_pos s hk1]
    have hy : beyondFinger s R k = (far s R k, s.dir k) := by
      rw [beyondFinger, farEnd_of_pos s hk1]
    have hin : inFinger s R k ∈ U ↔ besideCopy s R k ∈ U := hi ▸ a1.trans t1
    exact ⟨hin, (hy ▸ a2.trans t2).trans hin⟩
  obtain ⟨V, hV, rfl⟩ := exists_eq_spread s R hR hUS hrows fun h3 =>
    notMem_last s hT 3 (.inr rfl) ((mem_spread_kept s R).1 (hU h3))
  obtain ⟨e, he⟩ := hne
  rw [h V ⟨fun x hx => (mem_spread_kept s R (q := x.1)).1 (hU ((mem_spread_kept s R).2 hx)),
    fun x hx hn => (mem_spread_kept s R (q := x.1)).1 (hN (kept R x.1, x.2)
      ((mem_spread_kept s R).2 hx) (hn.imp (mem_spread_kept s R).2 (mem_spread_kept s R).2)),
    hV.1⟩ ⟨_, (mem_spread s R).1 he⟩]

include hR hRP hT in
/-- **A pullback is counted exactly when the union is.** -/
theorem isCountedPolygon_spread_iff (hsmall : HasSmallFaces p₀ edge P)
    (z w : Finset (Fin (m + n))) :
    IsCountedPolygon (kept R (old n p₀)) (fingerEdge s R) (spread s R T) (z.image (kept R))
        (w.image (kept R)) ↔ IsCountedPolygon (old n p₀) s.twistEdge T z w := by
  set S := spread s R T
  have hS := isFaceUnion_spread s R hR hT
  have hF := fingerEdge_fingerEdge s R hR
  have hside : ∀ k, 1 ≤ k → k ≤ R → ∀ side : ℕ → Fin (m + n + (R + R)),
      side = far s R ∨ side = near s R →
      cornerCount S (side k) ≠ 1 ∧ cornerCount S (side k) ≠ 3 ∧
        IsSurfacePattern (pattern S (side k)) ∧
        (if (side k, 1) ∈ S then 1 else 0) + (if (side k, 3) ∈ S then 1 else 0) -
          (if (side k, 0) ∈ S then 1 else 0) - (if (side k, 2) ∈ S then (1 : ℤ) else 0) = 0 ∧
        side k ∉ z.image (kept R) ∧ side k ∉ w.image (kept R) ∧ kept R (old n p₀) ≠ side k := by
    intro k h h' side hs
    have key : ∀ f : ZMod 4, (f = 0 ∨ f = 2) → ∀ a b : Bool,
        patternCount (sidePattern f a b) ≠ 1 ∧ patternCount (sidePattern f a b) ≠ 3 ∧
          IsSurfacePattern (sidePattern f a b) ∧
          (if sidePattern f a b 1 then 1 else 0) + (if sidePattern f a b 3 then 1 else 0) -
            (if sidePattern f a b 0 then 1 else 0) -
            (if sidePattern f a b 2 then (1 : ℤ) else 0) = 0 := by
      unfold IsSurfacePattern patternCount
      decide
    obtain ⟨k1, k3, k4, k5⟩ := key _ (s.dir_eq k (h'.trans hR))
      (decide ((s.copy k, s.dir k) ∈ T)) (decide ((s.copy k, s.dir k + 1) ∈ T))
    rw [← pattern_spread_side s R hs h h'] at k1 k3 k4 k5
    rw [← cornerCount_eq_patternCount] at k1 k3
    simp only [pattern, decide_eq_true_eq] at k5
    refine ⟨k1, k3, k4, k5, ?_⟩
    rcases hs with rfl | rfl
    exacts [⟨far_notMem_kept s R h h', far_notMem_kept s R h h', kept_ne_far s R h h' _⟩,
      ⟨near_notMem_kept s R h h', near_notMem_kept s R h h', kept_ne_near s R h h' _⟩]
  have hsingle : (Finset.univ.filter fun p => cornerCount S p = 1) =
      (Finset.univ.filter fun q => cornerCount T q = 1).image (kept R) := by
    ext p
    revert p
    rw [forall_crossing_iff s R]
    refine ⟨fun q => by simp [S, cornerCount_spread_kept], fun k h h' => ⟨?_, ?_⟩⟩ <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    · exact iff_of_false (hside k h h' _ (.inl rfl)).1 fun ⟨q, _, e⟩ => kept_ne_far s R h h' q e
    · exact iff_of_false (hside k h h' _ (.inr rfl)).1 fun ⟨q, _, e⟩ => kept_ne_near s R h h' q e
  have hcard : (Finset.univ.filter fun p => cornerCount S p = 1).card =
      (Finset.univ.filter fun q => cornerCount T q = 1).card := by
    rw [hsingle, Finset.card_image_of_injective _ fun _ _ => kept_inj.1]
  have hcard' : (Finset.univ.filter fun p => p ≠ kept R (old n p₀) ∧ cornerCount S p = 1).card =
      (Finset.univ.filter fun q => q ≠ old n p₀ ∧ cornerCount T q = 1).card := by
    rw [← Finset.filter_filter, Finset.filter_comm, hsingle, Finset.filter_image,
      Finset.card_image_of_injective _ fun _ _ => kept_inj.1, Finset.filter_comm,
      Finset.filter_filter]
    simp only [ne_eq, kept_inj]
  have hsurfT : (∀ p, IsSurfacePattern (pattern S p)) ↔ ∀ q, IsSurfacePattern (pattern T q) := by
    rw [forall_crossing_iff s R]
    simp only [S, pattern_spread_kept]
    exact and_iff_left fun k h h' =>
      ⟨(hside k h h' _ (.inl rfl)).2.2.1, (hside k h h' _ (.inr rfl)).2.2.1⟩
  have hextra : cornerCount T (old n p₀) ≠ 3 := by
    have key : ∀ B : ZMod 4 → Bool, B 0 = false → B 3 = false → patternCount B ≠ 3 := by
      unfold patternCount; decide
    rw [cornerCount_eq_patternCount]
    exact key _ (by simp [pattern, notMem_last s hT 0 (.inl rfl)])
      (by simp [pattern, notMem_last s hT 3 (.inr rfl)])
  have hjump : (∀ p, p ≠ kept R (old n p₀) →
      (if (p, 1) ∈ S then 1 else 0) + (if (p, 3) ∈ S then 1 else 0) -
          (if (p, 0) ∈ S then 1 else 0) - (if (p, 2) ∈ S then (1 : ℤ) else 0) =
        (if p ∈ w.image (kept R) then 1 else 0) - (if p ∈ z.image (kept R) then 1 else 0)) ↔
      ∀ q, q ≠ old n p₀ →
      (if (q, 1) ∈ T then 1 else 0) + (if (q, 3) ∈ T then 1 else 0) -
          (if (q, 0) ∈ T then 1 else 0) - (if (q, 2) ∈ T then (1 : ℤ) else 0) =
        (if q ∈ w then 1 else 0) - (if q ∈ z then 1 else 0) := by
    rw [forall_crossing_iff s R]
    simp only [S, ne_eq, kept_inj, mem_spread_kept, kept_mem_image]
    refine and_iff_left fun k h h' => ⟨fun _ => ?_, fun _ => ?_⟩
    · obtain ⟨-, -, -, h4, h5, h6, -⟩ := hside k h h' _ (.inl rfl)
      simp only [S] at h4
      rw [h4, if_neg h6, if_neg h5, sub_self]
    · obtain ⟨-, -, -, h4, h5, h6, -⟩ := hside k h h' _ (.inr rfl)
      simp only [S] at h4
      rw [h4, if_neg h6, if_neg h5, sub_self]
  have hthree : (∀ p, p ≠ kept R (old n p₀) → cornerCount S p ≠ 3) ↔
      ∀ q, q ≠ old n p₀ → cornerCount T q ≠ 3 := by
    rw [forall_crossing_iff s R]
    simp only [S, ne_eq, kept_inj, cornerCount_spread_kept]
    exact and_iff_left fun k h h' => ⟨fun _ => (hside k h h' _ (.inl rfl)).2.1,
      fun _ => (hside k h h' _ (.inr rfl)).2.1⟩
  have hempty : (∀ p, p ∈ z.image (kept R) ∪ w.image (kept R) → cornerCount S p ≠ 4) ↔
      ∀ q, q ∈ z ∪ w → cornerCount T q ≠ 4 := by
    simp only [← Finset.image_union, Finset.forall_mem_image, S, cornerCount_spread_kept]
  simp only [IsCountedPolygon]
  rw [hjump, hthree, hempty, hcard, hcard', cornerCount_spread_kept,
    GeometricTwist.isEmbeddedDisc_iff hF hS.1,
    GeometricTwist.isEmbeddedDisc_iff s.twistEdge_twistEdge hT.1]
  simp only [S, mem_spread_kept]
  refine and_congr_right fun _ => and_congr_right fun h3T => and_congr_right fun _ =>
    and_congr ?_ Iff.rfl
  -- the two discs
  have h3 : ∀ q, cornerCount T q ≠ 3 := fun q => by
    by_cases e : q = old n p₀
    exacts [e ▸ hextra, h3T q e]
  have h3S : ∀ p, cornerCount S p ≠ 3 :=
    (forall_crossing_iff s R).2 ⟨fun q => (cornerCount_spread_kept s R q).symm ▸ h3 q,
      fun k h h' => ⟨(hside k h h' _ (.inl rfl)).2.1, (hside k h h' _ (.inr rfl)).2.1⟩⟩
  have hsmall' : HasSmallFaces (old n p₀) s.twistEdge (twistMarkTwo s) :=
    (markTwo s).hasSmallFaces_twist (two_mem_markTwo s) fun d hd =>
      hsmall d fun h => hd (Finset.mem_union_left _ h)
  rw [← hsurfT]
  constructor
  · rintro ⟨hE, hsf, hcon⟩
    refine ⟨?_, hsf, isFacewiseConnected_of_spread s R hR hT hcon⟩
    have e1 := two_mul_euler hF (hasSmallFaces_fingerEdge s R hR hRP hsmall) hS hsf h3S
    have e2 := two_mul_euler s.twistEdge_twistEdge hsmall' hT (hsurfT.1 hsf) h3
    rw [sum_cornerWeight_spread s R hR hRP hT, hcard] at e1
    linarith
  · rintro ⟨hE, hsf, hcon⟩
    refine ⟨?_, hsf, isFacewiseConnected_spread s R hR hT hcon⟩
    have e1 := two_mul_euler hF (hasSmallFaces_fingerEdge s R hR hRP hsmall) hS hsf h3S
    have e2 := two_mul_euler s.twistEdge_twistEdge hsmall' hT (hsurfT.1 hsf) h3
    rw [sum_cornerWeight_spread s R hR hRP hT, hcard] at e1
    linarith

end Connected

end FloerTheory.BorderedUniqueness
