import Canon.Lemmas.FurtherNotions.SingularManifold.Collars
import Canon.Lemmas.FurtherNotions.SingularManifold.Param

/-!
# The double of a manifold with collars

A manifold with commuting collars, embedded in a euclidean space with the distances among the
coordinates and the other coordinates constant along the collars.  With the small distances replaced
by any numbers, positive or not, the image becomes a closed submanifold: the double of the cut-open
manifold along its walls.
-/

open Real Set Function Filter Topology HigherBord

open scoped ContDiff Manifold

namespace CobordismSingularities

variable {d : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin d)) S]
  {ι : Type*} {a : ℝ} {h : ι → S → ℝ} {σ : ι → ℝ × S → S}

/-- An embedding `Φ` with the levelled distances as the coordinates at the places `pos`, the other
coordinates being constant along the collars. -/
structure IsProfile (d : ℕ) {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) S] {ι : Type*} (a : ℝ) (h : ι → S → ℝ)
    (σ : ι → ℝ × S → S) {r : ℕ} (pos : ι → Fin r) (Φ : S → Fin r → ℝ) : Prop where
  injective_pos : Injective pos
  smooth : ContMDiff (𝓡 d) 𝓘(ℝ, Fin r → ℝ) ∞ Φ
  apply_pos : ∀ i x, Φ x (pos i) = levelOff a (h i x)
  apply_slide : ∀ i x s, h i x ≤ a → 0 < s → s ≤ a → ∀ p, p ≠ pos i → Φ (σ i (s, x)) p = Φ x p
  injective : Injective Φ
  immersive : ∀ x, Injective (mfderiv (𝓡 d) 𝓘(ℝ, Fin r → ℝ) Φ x)
  isBounded : Bornology.IsBounded (range Φ)

/-- The point `z` is `w` but for the signs of the coordinates at the places `pos` and for those of
them that are less than `a`. -/
def IsOver (a : ℝ) {r : ℕ} (pos : ι → Fin r) (w z : Fin r → ℝ) : Prop :=
  (∀ i, |z (pos i)| = w (pos i) ∨ |z (pos i)| < a ∧ w (pos i) < a) ∧ ∀ p ∉ range pos, z p = w p

/-- The double of the cut-open manifold along its walls. -/
def doubleOf (a : ℝ) {r : ℕ} (pos : ι → Fin r) (Φ : S → Fin r → ℝ) : Set (Fin r → ℝ) :=
  {z | ∃ x, IsOver a pos (Φ x) z}

namespace IsProfile

variable {r : ℕ} {pos : ι → Fin r} {Φ : S → Fin r → ℝ} (P : IsProfile d a h σ pos Φ)
  (H : IsCollared d a h σ)

include P H

/-- The distances among the coordinates are positive. -/
theorem pos_apply (i : ι) (x : S) : 0 < Φ x (pos i) := by
  rw [P.apply_pos]
  exact levelOff_pos H.pos (H.height_pos i x)

/-- A distance among the coordinates is less than `a` exactly when the distance itself is. -/
theorem apply_lt_iff {i : ι} {x : S} : Φ x (pos i) < a ↔ h i x < a := by
  rw [P.apply_pos, levelOff_lt_iff H.pos (by linarith [H.pos])]

/-- Heights at most `a` can be changed to any others at most `a`. -/
theorem exists_slide (J : Finset ι) (x : S) (t : ι → ℝ)
    (hJ : ∀ i ∈ J, h i x ≤ a ∧ 0 < t i ∧ t i ≤ a) :
    ∃ x', (∀ i ∈ J, Φ x' (pos i) = t i) ∧ ∀ p, (∀ i ∈ J, p ≠ pos i) → Φ x' p = Φ x p := by
  classical
  suffices hs : ∃ x', (∀ i ∈ J, h i x' = t i) ∧ (∀ i ∉ J, h i x' = h i x) ∧
      ∀ p, (∀ i ∈ J, p ≠ pos i) → Φ x' p = Φ x p by
    obtain ⟨x', h1, -, h3⟩ := hs
    refine ⟨x', fun i hi => ?_, h3⟩
    rw [P.apply_pos, h1 i hi, levelOff_of_le H.pos (by linarith [H.pos, (hJ i hi).2.2])]
  induction J using Finset.induction_on with
  | empty => exact ⟨x, by simp, fun _ _ => rfl, fun _ _ => rfl⟩
  | insert i J hi ih =>
    obtain ⟨x', h1, h2, h3⟩ := ih fun i' hi' => hJ i' (Finset.mem_insert_of_mem hi')
    obtain ⟨h4, h5, h6⟩ := hJ i (Finset.mem_insert_self i J)
    have h7 : h i x' ≤ a := (h2 i hi).trans_le h4
    have h8 : h i x' < 4 * a := by linarith [H.pos]
    have h9 : t i < 4 * a := by linarith [H.pos]
    refine ⟨σ i (t i, x'), fun i' hi' => ?_, fun i' hi' => ?_, fun p hp => ?_⟩
    · rcases Finset.mem_insert.1 hi' with rfl | hi'
      · exact H.height_slide i' x' _ h8 h5 h9
      · rw [H.height_slide_of_ne i i' x' _ (fun e => hi (e ▸ hi')) h8 h5 h9, h1 i' hi']
    · rw [Finset.mem_insert, not_or] at hi'
      rw [H.height_slide_of_ne i i' x' _ hi'.1 h8 h5 h9, h2 i' hi'.2]
    · rw [P.apply_slide i x' _ h7 h5 h6 p (hp i (Finset.mem_insert_self i J)),
        h3 p fun i' hi' => hp i' (Finset.mem_insert_of_mem hi')]

/-- The images near that of a point are those of the points near it. -/
theorem eventually_mem [Finite ι] {x : S} {W : Set S} (hW : W ∈ 𝓝 x) :
    ∀ᶠ w in 𝓝 (Φ x), ∀ y, Φ y = w → y ∈ W := by
  have := Fintype.ofFinite ι
  obtain ⟨δ, hδ, hδa, hx⟩ : ∃ δ > 0, δ ≤ a ∧ ∀ i, δ < Φ x (pos i) := by
    have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ≤ a ∧ ∀ i, δ < Φ x (pos i) :=
      ((eventually_le_nhds H.pos).and (eventually_all.2 fun i =>
        eventually_lt_nhds (P.pos_apply H i x))).filter_mono nhdsWithin_le_nhds
    obtain ⟨δ, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨δ, h3, h2⟩
  have hK := ((H.isCompact_le δ hδ).diff (isOpen_interior (s := W))).image P.smooth.continuous
  have hx' : Φ x ∉ Φ '' ({x | ∀ i, δ ≤ h i x} \ interior W) := by
    rintro ⟨y, hy, he⟩
    obtain rfl := P.injective he
    exact hy.2 (mem_interior_iff_mem_nhds.2 hW)
  have h2 : ∀ i, ∀ᶠ w : Fin r → ℝ in 𝓝 (Φ x), δ < w (pos i) := fun i =>
    (continuous_apply (pos i)).continuousAt.eventually (lt_mem_nhds (hx i))
  filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx', eventually_all.2 h2] with w h3 h4 y hy
  by_contra hyW
  refine h3 ⟨y, ⟨fun i => ?_, fun h5 => hyW (interior_subset h5)⟩, hy⟩
  have h5 := h4 i
  rw [← hy, P.apply_pos] at h5
  exact (le_levelOff_iff H.pos (by linarith [H.pos])).1 h5.le

/-- The double is closed. -/
theorem isClosed_doubleOf [Finite ι] : IsClosed (doubleOf a pos Φ) := by
  classical
  have := Fintype.ofFinite ι
  have ha := H.pos
  have hK := H.isCompact_le (a / 2) (by linarith)
  have : CompactSpace {x | ∀ i, a / 2 ≤ h i x} := isCompact_iff_compactSpace.1 hK
  let R : Set ((Fin r → ℝ) × {x | ∀ i, a / 2 ≤ h i x}) :=
    {q | (∀ i, |q.1 (pos i)| = Φ q.2 (pos i) ∨ |q.1 (pos i)| ≤ a ∧ h i q.2 ≤ a) ∧
      ∀ p ∉ range pos, q.1 p = Φ q.2 p}
  have hΦ : ∀ p, Continuous fun q : (Fin r → ℝ) × {x | ∀ i, a / 2 ≤ h i x} => Φ q.2 p := fun p =>
    (continuous_apply p).comp (P.smooth.continuous.comp
      (continuous_subtype_val.comp continuous_snd))
  have hz : ∀ p, Continuous fun q : (Fin r → ℝ) × {x | ∀ i, a / 2 ≤ h i x} => q.1 p := fun p =>
    (continuous_apply p).comp continuous_fst
  have hR : IsClosed R := by
    have e : R = (⋂ i, {q | |q.1 (pos i)| = Φ q.2 (pos i)} ∪
        ({q | |q.1 (pos i)| ≤ a} ∩ {q | h i q.2 ≤ a})) ∩
          ⋂ p, ⋂ (_ : p ∉ range pos), {q | q.1 p = Φ q.2 p} := by
      ext q
      simp [R]
    rw [e]
    refine IsClosed.inter (isClosed_iInter fun i => ?_) ?_
    · exact (isClosed_eq (hz _).abs (hΦ _)).union ((isClosed_le (hz _).abs continuous_const).inter
        (isClosed_le ((H.continuous_height i).comp (continuous_subtype_val.comp continuous_snd))
          continuous_const))
    · exact isClosed_iInter fun p => isClosed_iInter fun _ => isClosed_eq (hz p) (hΦ p)
  convert isClosedMap_fst_of_compactSpace R hR using 1
  have hle : ∀ {i x c}, c ≤ 2 * a → (c ≤ Φ x (pos i) ↔ c ≤ h i x) := fun hc => by
    rw [P.apply_pos, le_levelOff_iff ha hc]
  ext z
  constructor
  · rintro ⟨x, h1, h2⟩
    let J : Finset ι := Finset.univ.filter fun i => |z (pos i)| < a
    have hJ : ∀ i, i ∈ J ↔ |z (pos i)| < a := fun i => by simp [J]
    obtain ⟨x', h3, h4⟩ := P.exists_slide H J x (fun _ => a / 2) fun i hi => by
      refine ⟨((P.apply_lt_iff H).1 ?_).le, by linarith, by linarith⟩
      rcases h1 i with h5 | h5
      · rw [← h5]
        exact (hJ i).1 hi
      · exact h5.2
    have h5 : ∀ i ∉ J, |z (pos i)| = Φ x' (pos i) := fun i hi => by
      rw [h4 (pos i) fun i' hi' e => hi (by rwa [P.injective_pos e])]
      exact (h1 i).resolve_right fun h6 => hi ((hJ i).2 h6.1)
    refine ⟨(z, ⟨x', fun i => (hle (by linarith)).1 ?_⟩), ⟨fun i => ?_, fun p hp => ?_⟩, rfl⟩
    · by_cases hi : i ∈ J
      · rw [h3 i hi]
      · rw [← h5 i hi]
        linarith [not_lt.1 fun h6 => hi ((hJ i).2 h6)]
    · by_cases hi : i ∈ J
      · refine Or.inr ⟨((hJ i).1 hi).le, ((P.apply_lt_iff H).1 ?_).le⟩
        rw [h3 i hi]
        linarith
      · exact Or.inl (h5 i hi)
    · exact (h2 p hp).trans (h4 p fun i _ e => hp ⟨i, e.symm⟩).symm
  · rintro ⟨⟨_, x, hx⟩, ⟨h1, h2⟩, rfl⟩
    rename_i z
    let J : Finset ι := Finset.univ.filter fun i => |z (pos i)| ≤ a ∧ h i x ≤ a
    have hJ : ∀ i, i ∈ J ↔ |z (pos i)| ≤ a ∧ h i x ≤ a := fun i => by simp [J]
    obtain ⟨x', h3, h4⟩ := P.exists_slide H J x (fun i => if |z (pos i)| = a then a else a / 2)
      fun i hi => ⟨((hJ i).1 hi).2, by split_ifs <;> linarith, by split_ifs <;> linarith⟩
    refine ⟨x', fun i => ?_, fun p hp => ?_⟩
    · by_cases hi : i ∈ J
      · rw [h3 i hi]
        split_ifs with h5
        · exact Or.inl h5
        · exact Or.inr ⟨lt_of_le_of_ne ((hJ i).1 hi).1 h5, by linarith⟩
      · rw [h4 (pos i) fun i' hi' e => hi (by rwa [P.injective_pos e])]
        exact Or.inl ((h1 i).resolve_right fun h6 => hi ((hJ i).2 h6))
    · rw [h4 p fun i _ e => hp ⟨i, e.symm⟩]
      exact h2 p hp

/-- Near each of its points the double is the image of the stratum, reflected and translated. -/
theorem exists_param [Finite ι] {x : S} {z : Fin r → ℝ} (hz : IsOver a pos (Φ x) z) :
    ∃ ε c : Fin r → ℝ, (∀ p, ε p * ε p = 1) ∧ (∀ p, (p ∈ range pos → 0 ≤ z p) → ε p = 1) ∧
      (fun p => ε p * Φ x p + c p) = z ∧
      (∀ᶠ y in 𝓝 x, IsOver a pos (Φ y) fun p => ε p * Φ y p + c p) ∧
      ∀ W ∈ 𝓝 x, ∀ᶠ z' in 𝓝 z, z' ∈ doubleOf a pos Φ →
        ∃ y ∈ W, (fun p => ε p * Φ y p + c p) = z' := by
  classical
  have := Fintype.ofFinite ι
  have ha := H.pos
  obtain ⟨hz1, hz2⟩ := hz
  let J : Fin r → Prop := fun p => p ∈ range pos ∧ |z p| < a ∧ Φ x p < a
  let ε : Fin r → ℝ := fun p => if p ∈ range pos ∧ ¬ J p ∧ z p < 0 then -1 else 1
  let c : Fin r → ℝ := fun p => if J p then z p - Φ x p else 0
  have hε1 : ∀ p, J p → ε p = 1 := fun p hp => if_neg fun h => h.2.1 hp
  have hε2 : ∀ p, p ∉ range pos → ε p = 1 := fun p hp => if_neg fun h => hp h.1
  have hc1 : ∀ p, J p → c p = z p - Φ x p := fun p hp => if_pos hp
  have hc2 : ∀ p, ¬ J p → c p = 0 := fun p hp => if_neg hp
  have hε3 : ∀ p, |ε p| = 1 := fun p => by
    show |if _ then (-1 : ℝ) else 1| = 1
    split_ifs <;> simp
  have habs : ∀ i, ¬ J (pos i) → |z (pos i)| = Φ x (pos i) := fun i hi =>
    (hz1 i).resolve_right fun h => hi ⟨⟨i, rfl⟩, h⟩
  have hge : ∀ i, ¬ J (pos i) → a ≤ |z (pos i)| := fun i hi => by
    by_contra h
    exact hi ⟨⟨i, rfl⟩, not_le.1 h, habs i hi ▸ not_le.1 h⟩
  have hεz : ∀ i, ¬ J (pos i) → ε (pos i) * |z (pos i)| = z (pos i) := fun i hi => by
    show (if _ then (-1 : ℝ) else 1) * |z (pos i)| = z (pos i)
    split_ifs with h
    · rw [abs_of_neg h.2.2]
      ring
    · rw [abs_of_nonneg (not_lt.1 fun h0 => h ⟨⟨i, rfl⟩, hi, h0⟩), one_mul]
  have hA : (fun p => ε p * Φ x p + c p) = z := by
    funext p
    by_cases hp : J p
    · rw [hε1 p hp, hc1 p hp]
      ring
    · rw [hc2 p hp, add_zero]
      by_cases hr : p ∈ range pos
      · obtain ⟨i, rfl⟩ := hr
        rw [← habs i hp, hεz i hp]
      · rw [hε2 p hr, one_mul, hz2 p hr]
  refine ⟨ε, c, fun p => ?_, fun p hp => if_neg fun h => (not_lt.2 (hp h.1)) h.2.2, hA, ?_, ?_⟩
  · rw [← abs_mul_abs_self, hε3, one_mul]
  · have h1 : ∀ i, ∀ᶠ y in 𝓝 x, |ε (pos i) * Φ y (pos i) + c (pos i)| = Φ y (pos i) ∨
        |ε (pos i) * Φ y (pos i) + c (pos i)| < a ∧ Φ y (pos i) < a := by
      intro i
      by_cases hi : J (pos i)
      · have hΦ : Continuous fun y => Φ y (pos i) :=
          (continuous_apply (pos i)).comp P.smooth.continuous
        have h2 : Continuous fun y => |ε (pos i) * Φ y (pos i) + c (pos i)| :=
          ((continuous_const.mul hΦ).add continuous_const).abs
        have h3 : |ε (pos i) * Φ x (pos i) + c (pos i)| < a := by
          rw [show ε (pos i) * Φ x (pos i) + c (pos i) = z (pos i) from congrFun hA (pos i)]
          exact hi.2.1
        filter_upwards [h2.continuousAt.eventually (gt_mem_nhds h3),
          hΦ.continuousAt.eventually (gt_mem_nhds hi.2.2)] with y h4 h5
        exact Or.inr ⟨h4, h5⟩
      · refine Eventually.of_forall fun y => Or.inl ?_
        rw [hc2 _ hi, add_zero, abs_mul, hε3, one_mul, abs_of_pos (P.pos_apply H i y)]
    filter_upwards [eventually_all.2 h1] with y hy
    refine ⟨hy, fun p hp => ?_⟩
    show ε p * Φ y p + c p = Φ y p
    rw [hε2 p hp, hc2 p fun h => hp h.1, one_mul, add_zero]
  · intro W hW
    -- the heights at which a point near `z` is the image of a point near `x`
    let t : (Fin r → ℝ) → Fin r → ℝ := fun z' p => ε p * (z' p - c p)
    have htc : Continuous t := continuous_pi fun p =>
      continuous_const.mul ((continuous_apply p).sub continuous_const)
    have htz : t z = Φ x := funext fun p => by
      show ε p * (z p - c p) = Φ x p
      rw [← show ε p * Φ x p + c p = z p from congrFun hA p, add_sub_cancel_right, ← mul_assoc,
        ← abs_mul_abs_self, hε3, one_mul, one_mul]
    have h1 : ∀ᶠ z' in 𝓝 z, ∀ y, Φ y = t z' → y ∈ W :=
      (htc.tendsto' z (Φ x) htz).eventually (P.eventually_mem H hW)
    have h2 : ∀ i, ∀ᶠ z' in 𝓝 z, 0 < t z' (pos i) ∧
        (J (pos i) → |z' (pos i)| < a ∧ t z' (pos i) < a) := by
      intro i
      have h3 : Continuous fun z' => t z' (pos i) := (continuous_apply _).comp htc
      have h4 : 0 < t z (pos i) := by
        rw [htz]
        exact P.pos_apply H i x
      have h5 := h3.continuousAt.eventually (lt_mem_nhds h4)
      by_cases hi : J (pos i)
      · have h6 : t z (pos i) < a := by
          rw [htz]
          exact hi.2.2
        filter_upwards [h5, h3.continuousAt.eventually (gt_mem_nhds h6),
          (continuous_apply (pos i)).abs.continuousAt.eventually (gt_mem_nhds hi.2.1)]
          with z' h7 h8 h9
        exact ⟨h7, fun _ => ⟨h9, h8⟩⟩
      · filter_upwards [h5] with z' h7
        exact ⟨h7, fun h => absurd h hi⟩
    filter_upwards [h1, eventually_all.2 h2] with z' h3 h4
    rintro ⟨y, hy1, hy2⟩
    -- off the small heights nothing has to be moved
    have h5 : ∀ i, ¬ J (pos i) → t z' (pos i) = |z' (pos i)| := fun i hi => by
      have h6 := (h4 i).1
      have h7 : t z' (pos i) = ε (pos i) * z' (pos i) := by
        show ε (pos i) * (z' (pos i) - c (pos i)) = _
        rw [hc2 _ hi, sub_zero]
      rw [h7] at h6 ⊢
      rw [← abs_of_pos h6, abs_mul, hε3, one_mul]
    let I : Finset ι := Finset.univ.filter fun i => |z' (pos i)| < a
    have hI : ∀ i, i ∈ I ↔ |z' (pos i)| < a := fun i => by simp [I]
    obtain ⟨y', h6, h7⟩ := P.exists_slide H I y (fun i => t z' (pos i)) fun i hi => by
      refine ⟨((P.apply_lt_iff H).1 ?_).le, (h4 i).1, ?_⟩
      · rcases hy1 i with h | h
        · rw [← h]
          exact (hI i).1 hi
        · exact h.2
      · by_cases hJ : J (pos i)
        · exact ((h4 i).2 hJ).2.le
        · rw [h5 i hJ]
          exact ((hI i).1 hi).le
    have h8 : Φ y' = t z' := by
      funext p
      by_cases hp : p ∈ range pos
      · obtain ⟨i, rfl⟩ := hp
        by_cases hi : i ∈ I
        · exact h6 i hi
        · have hJ : ¬ J (pos i) := fun h => hi ((hI i).2 ((h4 i).2 h).1)
          rw [h7 (pos i) fun i' hi' e => hi (by rwa [P.injective_pos e]), h5 i hJ]
          exact ((hy1 i).resolve_right fun h => hi ((hI i).2 h.1)).symm
      · rw [h7 p fun i _ e => hp ⟨i, e.symm⟩, ← hy2 p hp]
        show z' p = ε p * (z' p - c p)
        rw [hε2 p hp, hc2 p fun h => hp h.1, one_mul, sub_zero]
    refine ⟨y', h3 y' h8, funext fun p => ?_⟩
    rw [h8]
    show ε p * (ε p * (z' p - c p)) + c p = z' p
    rw [← mul_assoc, ← abs_mul_abs_self, hε3, one_mul, one_mul, sub_add_cancel]

end IsProfile

end CobordismSingularities
