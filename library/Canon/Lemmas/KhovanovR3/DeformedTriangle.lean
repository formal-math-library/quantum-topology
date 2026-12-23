/-
Cancelling the matchings of a triangle in a cube whose edges are also read backwards.
-/
import Canon.Lemmas.Khovanov.DeformedIncidence
import Canon.Lemmas.KhovanovR3.TrianglePair

/-!
# The matchings of a triangle for a deformed incidence function

Let a cube of circles have a triangle (`KhovanovR3.IsTriangleCube`) and let `A` be the matrix of
the cube with every edge also read backwards (`KhovanovB.CubeFace.IsDeformedIncidence`), the
backward edges at the crossing `c` with the coefficient `a c`.  The matchings of the triangle
(`KhovanovR3.IsTriangleMatching`) have the same entries for `A` as for the incidence function
alone.  The matrix left after cancelling them is computed here: between two remaining generators
it is a single edge, and the only change is that the coefficient of the backward edge at `k₁` out
of `(1, 0, !b₃)`, and at `k₂` out of `(1, 1, !b₃)`, grows by `a k₃`.

## Main results

* `KhovanovR3.deformed_matched`, `KhovanovR3.deformed_offdiag`: the block of the matched pairs.
* `KhovanovR3.deformedRed`, `KhovanovR3.layerWeight`: the reduced matrix and the coefficients of
  its edges between the states that resolve `k₃` by `!b₃`.
* `KhovanovR3.deformedRed_layer`, `KhovanovR3.deformedRed_layer_eq_zero`,
  `KhovanovR3.deformedRed_kept`, `KhovanovR3.deformedRed_kept_layer_ne_zero`,
  `KhovanovR3.deformedRed_layer_kept_ne_zero`: its entries.
-/

namespace KhovanovR3

open Function ReidemeisterII KhovanovB KhovanovB.CubeCommutes KhovanovB.CubeFace

variable {ι X : Type*} [DecidableEq ι] [Fintype X] {Circ : (ι → Bool) → Type*}
  [∀ s, DecidableEq (Circ s)] {R : Type*} [CommRing R]
  {circ : ∀ s, X → Circ s} {p q : ι → X} {k₁ k₂ k₃ : ι} {b₃ : Bool} {W : Set X}
  {m Δ : Bool → Bool → Bool → ℤ} {sgn : (ι → Bool) → ι → ℤ} {a : ι → R}
  {A : Gen Circ → Gen Circ → R}
  {e : (Src Circ k₁ k₂ k₃ b₃ ⊕ Tgt Circ k₁ k₂ k₃ b₃) ⊕
    (Src Circ k₁ k₂ k₃ b₃ ⊕ Tgt Circ k₁ k₂ k₃ b₃) ⊕ Rest Circ k₁ k₂ k₃ b₃ ≃ Gen Circ}

omit [Fintype X] [∀ s, DecidableEq (Circ s)] in
/-- Every change of one crossing merges two circles or splits one. -/
theorem IsTriangleCube.ms_flipAt (hT : IsTriangleCube circ p q k₁ k₂ k₃ b₃ W) (s : ι → Bool)
    (c : ι) : MergeOrSplit (circ s) (circ (flipAt s c)) (p c) (q c) := by
  cases h : s c
  · rw [flipAt_of_false h]
    exact hT.ms s c h
  · have h' : flipAt s c c = false := by rw [flipAt_self, h, Bool.not_true]
    have key := hT.ms (flipAt s c) c h'
    rw [← flipAt_of_false h', flipAt_flipAt] at key
    exact Or.symm key

omit [Fintype X] [∀ s, DecidableEq (Circ s)] in
/-- Changing one of the three crossings of a state with the small circle absorbs it. -/
theorem IsTriangleCube.absorbs_flipAt (hT : IsTriangleCube circ p q k₁ k₂ k₃ b₃ W)
    {s : ι → Bool} (h1 : s k₁ = true) (h2 : s k₂ = false) (h3 : s k₃ = b₃) {c : ι}
    (hc : c = k₁ ∨ c = k₂ ∨ c = k₃) : Absorbs (circ s) (circ (flipAt s c)) W := by
  refine absorbs_of_merge (hT.ms_flipAt s c) (hT.small s h1 h2 h3) ?_
  rcases hc with rfl | rfl | rfl
  · exact hT.pq₁
  · exact hT.pq₂
  · exact hT.pq₃

/-- The entry at an edge into a state with the small circle labelled `true`. -/
theorem deformed_into_small (hA : IsDeformedIncidence circ p q m Δ sgn a A) (hU : IsUnital m Δ)
    (hT : IsTriangleCube circ p q k₁ k₂ k₃ b₃ W) {C F : Gen Circ} {c : ι}
    (hc : c = k₁ ∨ c = k₂ ∨ c = k₃) (hF : F.1 = flipAt C.1 c) (h1 : F.1 k₁ = true)
    (h2 : F.1 k₂ = false) (h3 : F.1 k₃ = b₃) (hW : ∀ w ∈ W, F.2 (circ F.1 w) = true) :
    (SmallLift circ W true C F → A C F = dirWeight a C.1 c * (lowSign sgn C.1 c : R)) ∧
      (¬ SmallLift circ W true C F → A C F = 0) := by
  classical
  have hpq : (p c ∈ W ∧ q c ∉ W) ∨ (q c ∈ W ∧ p c ∉ W) := by
    rcases hc with rfl | rfl | rfl
    · exact hT.pq₁
    · exact hT.pq₂
    · exact hT.pq₃
  have hms : MergeOrSplit (circ C.1) (circ F.1) (p c) (q c) := by
    rw [hF]; exact hT.ms_flipAt _ _
  rw [hA.apply_eq C F c hF,
    edgeCoeff_small_coarse hms hU (hT.small _ h1 h2 h3) hpq (ℓ := F.2) (ℓ₁ := C.2) hW]
  constructor
  · intro hL
    rw [if_pos hL.2, mul_one]
  · intro hL
    rw [if_neg fun h => hL ⟨hW, h⟩, mul_zero, Int.cast_zero, mul_zero]

/-- The entry at an edge out of a state with the small circle labelled `false`. -/
theorem deformed_from_small (hA : IsDeformedIncidence circ p q m Δ sgn a A) (hU : IsUnital m Δ)
    (hT : IsTriangleCube circ p q k₁ k₂ k₃ b₃ W) {C F : Gen Circ} {c : ι}
    (hc : c = k₁ ∨ c = k₂ ∨ c = k₃) (hC : C.1 = flipAt F.1 c) (h1 : F.1 k₁ = true)
    (h2 : F.1 k₂ = false) (h3 : F.1 k₃ = b₃) (hW : ∀ w ∈ W, F.2 (circ F.1 w) = false) :
    (SmallLift circ W false C F → A F C = dirWeight a F.1 c * (lowSign sgn F.1 c : R)) ∧
      (¬ SmallLift circ W false C F → A F C = 0) := by
  classical
  have hpq : (p c ∈ W ∧ q c ∉ W) ∨ (q c ∈ W ∧ p c ∉ W) := by
    rcases hc with rfl | rfl | rfl
    · exact hT.pq₁
    · exact hT.pq₂
    · exact hT.pq₃
  have hms : MergeOrSplit (circ F.1) (circ C.1) (p c) (q c) := by
    rw [hC]; exact hT.ms_flipAt _ _
  rw [hA.apply_eq F C c hC,
    edgeCoeff_small_fine hms hU (hT.small _ h1 h2 h3) hpq (ℓ := F.2) (ℓ₁ := C.2) hW]
  constructor
  · intro hL
    rw [if_pos hL.2, mul_one]
  · intro hL
    rw [if_neg fun h => hL ⟨hW, h⟩, mul_zero, Int.cast_zero, mul_zero]

/-- **Matched pairs.**  The entry from the source of a matched pair to its target is the sign of
the pair, as for the undeformed cube. -/
theorem deformed_matched (hM : IsTriangleMatching circ k₁ k₂ k₃ b₃ W e)
    (hT : IsTriangleCube circ p q k₁ k₂ k₃ b₃ W) (hA : IsDeformedIncidence circ p q m Δ sgn a A)
    (hU : IsUnital m Δ) (k : Src Circ k₁ k₂ k₃ b₃ ⊕ Tgt Circ k₁ k₂ k₃ b₃) :
    A (e (Sum.inl k)) (e (Sum.inr (Sum.inl k))) = (matchSign (Λ := ℤ) sgn k₁ k₂ k₃ b₃ k : R) := by
  rcases k with T | T
  · rw [hM.src T]
    obtain ⟨hF, hL⟩ := hM.srcLift T
    obtain ⟨h1, h2, h3⟩ := hM.srcLift_state hT T
    rw [(deformed_into_small hA hU hT (Or.inl rfl) (by rw [flipAt_of_false T.2.1, hF]) h1 h2 h3
      hL.1).1 hL, dirWeight, T.2.1, lowSign_of_false T.2.1]
    simp [matchSign]
  · rw [hM.tgt T]
    obtain ⟨hG, hK⟩ := hM.tgtLift T
    obtain ⟨h1, h2, h3⟩ := hM.tgtLift_state hT T
    have hC : T.1.1 = flipAt (e (Sum.inl (Sum.inr T))).1 k₂ := by
      rw [flipAt_of_false h2, hG]
      exact (update_update_of_eq T.2.2.1 false).symm
    rw [(deformed_from_small hA hU hT (Or.inr (Or.inl rfl)) hC h1 h2 h3 hK.1).1 hK, dirWeight, h2,
      lowSign_of_false h2]
    simp [matchSign, hG]

/-- **No other entry between matched generators.** -/
theorem deformed_offdiag (hM : IsTriangleMatching circ k₁ k₂ k₃ b₃ W e)
    (hT : IsTriangleCube circ p q k₁ k₂ k₃ b₃ W) (hA : IsDeformedIncidence circ p q m Δ sgn a A)
    (hU : IsUnital m Δ) {k k' : Src Circ k₁ k₂ k₃ b₃ ⊕ Tgt Circ k₁ k₂ k₃ b₃} (hkk' : k ≠ k') :
    A (e (Sum.inl k)) (e (Sum.inr (Sum.inl k'))) = 0 := by
  obtain ⟨w₀, hw₀⟩ := hT.nonempty
  by_contra h0
  obtain ⟨c, hc⟩ := hA.support _ _ h0
  rcases k with T | T <;> rcases k' with T' | T'
  · rw [hM.src T] at h0 hc
    obtain ⟨hF, hL⟩ := hM.srcLift T'
    obtain ⟨h1, h2, h3⟩ := hM.srcLift_state hT T'
    have hck : c = k₁ := eq_of_flipAt_ne hc (by rw [h1, T.2.1]; decide)
    subst hck
    have hL' : SmallLift circ W true T.1 (e (Sum.inr (Sum.inl (Sum.inl T')))) := by
      by_contra hn
      exact h0 ((deformed_into_small hA hU hT (Or.inl rfl) hc h1 h2 h3 hL.1).2 hn)
    have hst : T.1.1 = T'.1.1 := by
      have h4 : update T.1.1 c true = update T'.1.1 c true := by
        rw [← flipAt_of_false T.2.1, ← hc, hF]
      exact eq_of_update_eq h4 (T.2.1.trans T'.2.1.symm)
    have hAb : Absorbs (circ (e (Sum.inr (Sum.inl (Sum.inl T')))).1) (circ T.1.1) W := by
      rw [hF, ← hst]
      exact hT.absorbs₁ T.2.1 T.2.2.1 T.2.2.2
    exact hkk' (congrArg Sum.inl (Subtype.ext (hL'.unique_coarse hT.surj hAb hL hst)))
  · rw [hM.src T, hM.tgt T'] at h0
    exact h0 (hA.eq_zero_of_two hT.ne₁₂ (by rw [T.2.1, T'.2.1]; decide)
      (by rw [T.2.2.1, T'.2.2.1]; decide))
  · obtain ⟨-, hL⟩ := hM.srcLift T'
    obtain ⟨-, hK⟩ := hM.tgtLift T
    obtain ⟨h1, h2, h3⟩ := hM.tgtLift_state hT T
    obtain ⟨g1, g2, g3⟩ := hM.srcLift_state hT T'
    have hne : ∀ k, k = k₁ ∨ k = k₂ ∨ k = k₃ → c ≠ k := by
      rintro k hk rfl
      have hfl := congrFun hc c
      rw [flipAt_self] at hfl
      rcases hk with rfl | rfl | rfl
      · rw [g1, h1] at hfl
        exact Bool.noConfusion hfl
      · rw [g2, h2] at hfl
        exact Bool.noConfusion hfl
      · rw [g3, h3] at hfl
        exact absurd hfl (by cases b₃ <;> decide)
    obtain ⟨hp, hq⟩ := hT.pq_other c (hne k₁ (Or.inl rfl)) (hne k₂ (Or.inr (Or.inl rfl)))
      (hne k₃ (Or.inr (Or.inr rfl)))
    have hsm := hT.small _ h1 h2 h3
    apply h0
    rw [hA.apply_eq _ _ c hc,
      edgeCoeff_eq_zero_of_label w₀ (fun e' => hp ((hsm w₀ hw₀ _).1 e'))
        (fun e' => hq ((hsm w₀ hw₀ _).1 e'))
        (by rw [hL.1 w₀ hw₀, hK.1 w₀ hw₀]; decide), mul_zero, Int.cast_zero, mul_zero]
  · rw [hM.tgt T'] at h0 hc
    obtain ⟨hG, hK⟩ := hM.tgtLift T
    obtain ⟨h1, h2, h3⟩ := hM.tgtLift_state hT T
    have hck : c = k₂ := eq_of_flipAt_ne hc (by rw [h2, T'.2.2.1]; decide)
    subst hck
    have hK' : SmallLift circ W false T'.1 (e (Sum.inl (Sum.inr T))) := by
      by_contra hn
      exact h0 ((deformed_from_small hA hU hT (Or.inr (Or.inl rfl)) hc h1 h2 h3 hK.1).2 hn)
    have hst : T.1.1 = T'.1.1 := by
      rw [hc, flipAt_of_false h2, hG]
      exact (update_update_of_eq T.2.2.1 false).symm
    have hAb : Absorbs (circ (e (Sum.inl (Sum.inr T))).1) (circ T.1.1) W := by
      rw [hst, hc, flipAt_of_false h2]
      exact hT.absorbs₂ h1 h2 h3
    exact hkk' (congrArg Sum.inr (Subtype.ext (hK.unique_coarse hT.surj hAb hK' hst)))

/-- The matrix left after cancelling matched pairs with the entries `ε k`. -/
def deformedRed {K R' : Type*} [Fintype K] (A : Gen Circ → Gen Circ → R)
    (e : K ⊕ K ⊕ R' ≃ Gen Circ) (ε : K → R) (w w' : Gen Circ) : R :=
  A w w' - ∑ k, A w (e (Sum.inr (Sum.inl k))) * ε k * A (e (Sum.inl k)) w'

/-- The part of the correction of the reduced matrix that comes from the first matching. -/
def srcZig [Fintype (Gen Circ)] (A : Gen Circ → Gen Circ → R)
    (e : (Src Circ k₁ k₂ k₃ b₃ ⊕ Tgt Circ k₁ k₂ k₃ b₃) ⊕
      (Src Circ k₁ k₂ k₃ b₃ ⊕ Tgt Circ k₁ k₂ k₃ b₃) ⊕ Rest Circ k₁ k₂ k₃ b₃ ≃ Gen Circ)
    (sgn : (ι → Bool) → ι → ℤ) (w w' : Gen Circ) : R :=
  ∑ T : Src Circ k₁ k₂ k₃ b₃,
    A w (e (Sum.inr (Sum.inl (Sum.inl T)))) * (sgn T.1.1 k₁ : R) * A T.1 w'

/-- The part of the correction of the reduced matrix that comes from the second matching. -/
def tgtZig [Fintype (Gen Circ)] (A : Gen Circ → Gen Circ → R)
    (e : (Src Circ k₁ k₂ k₃ b₃ ⊕ Tgt Circ k₁ k₂ k₃ b₃) ⊕
      (Src Circ k₁ k₂ k₃ b₃ ⊕ Tgt Circ k₁ k₂ k₃ b₃) ⊕ Rest Circ k₁ k₂ k₃ b₃ ≃ Gen Circ)
    (sgn : (ι → Bool) → ι → ℤ) (w w' : Gen Circ) : R :=
  ∑ T : Tgt Circ k₁ k₂ k₃ b₃,
    A w T.1 * (sgn (update T.1.1 k₂ false) k₂ : R) * A (e (Sum.inl (Sum.inr T))) w'

omit [Fintype X] [∀ s, DecidableEq (Circ s)] in
/-- The reduced matrix of a triangle, with the correction split into the two matchings. -/
theorem deformedRed_eq [Fintype (Gen Circ)] (hM : IsTriangleMatching circ k₁ k₂ k₃ b₃ W e)
    (w w' : Gen Circ) :
    deformedRed A e (fun k => (matchSign (Λ := ℤ) sgn k₁ k₂ k₃ b₃ k : R)) w w' =
      A w w' - (srcZig A e sgn w w' + tgtZig A e sgn w w') := by
  unfold deformedRed srcZig tgtZig
  rw [Fintype.sum_sum_type]
  simp [hM.src, hM.tgt, matchSign]

/-- The first matching corrects only entries out of states `(1, 0, !b₃)`. -/
theorem srcZig_eq_zero [Fintype (Gen Circ)] (hM : IsTriangleMatching circ k₁ k₂ k₃ b₃ W e)
    (hT : IsTriangleCube circ p q k₁ k₂ k₃ b₃ W) (hA : IsDeformedIncidence circ p q m Δ sgn a A)
    {w w' : Gen Circ} (hw : RestState k₁ k₂ k₃ b₃ w.1)
    (h : ¬ (w.1 k₁ = true ∧ w.1 k₂ = false)) : srcZig A e sgn w w' = 0 := by
  refine Finset.sum_eq_zero fun T _ => ?_
  obtain ⟨h1, h2, h3⟩ := hM.srcLift_state hT T
  suffices h0 : A w (e (Sum.inr (Sum.inl (Sum.inl T)))) = 0 by rw [h0, zero_mul, zero_mul]
  rcases hw with hw | ⟨hw1, hw2⟩
  · by_cases hw1 : w.1 k₁ = true
    · exact hA.eq_zero_of_two hT.ne₂₃ (by rw [h2]; intro e; exact h ⟨hw1, e.symm⟩)
        (by rw [h3]; exact Ne.symm hw)
    · exact hA.eq_zero_of_two hT.ne₁₃ (by rw [h1]; exact fun e => hw1 e.symm)
        (by rw [h3]; exact Ne.symm hw)
  · exact hA.eq_zero_of_two hT.ne₁₂ (by rw [h1, hw1]; decide) (by rw [h2, hw2]; decide)

/-- The second matching corrects only entries into states `(1, 0, !b₃)`. -/
theorem tgtZig_eq_zero [Fintype (Gen Circ)] (hM : IsTriangleMatching circ k₁ k₂ k₃ b₃ W e)
    (hT : IsTriangleCube circ p q k₁ k₂ k₃ b₃ W) (hA : IsDeformedIncidence circ p q m Δ sgn a A)
    {w w' : Gen Circ} (hw' : RestState k₁ k₂ k₃ b₃ w'.1)
    (h : ¬ (w'.1 k₁ = true ∧ w'.1 k₂ = false)) : tgtZig A e sgn w w' = 0 := by
  refine Finset.sum_eq_zero fun T _ => ?_
  obtain ⟨h1, h2, h3⟩ := hM.tgtLift_state hT T
  suffices h0 : A (e (Sum.inl (Sum.inr T))) w' = 0 by rw [h0, mul_zero]
  rcases hw' with hw | ⟨hw1, hw2⟩
  · by_cases hw1 : w'.1 k₁ = true
    · exact hA.eq_zero_of_two hT.ne₂₃ (by rw [h2]; exact fun e => h ⟨hw1, e⟩)
        (by rw [h3]; exact hw)
    · exact hA.eq_zero_of_two hT.ne₁₃ (by rw [h1]; exact hw1) (by rw [h3]; exact hw)
  · exact hA.eq_zero_of_two hT.ne₁₂ (by rw [h1, hw1]; decide) (by rw [h2, hw2]; decide)

/-- **The correction of the first matching out of a state `(1, 0, !b₃)`** has the single term of
the pair whose source `T₀` agrees with `w` away from the small circle. -/
theorem exists_srcZig [Fintype (Gen Circ)] (hM : IsTriangleMatching circ k₁ k₂ k₃ b₃ W e)
    (hT : IsTriangleCube circ p q k₁ k₂ k₃ b₃ W) (hA : IsDeformedIncidence circ p q m Δ sgn a A)
    (hU : IsUnital m Δ) {w : Gen Circ} (hw1 : w.1 k₁ = true) (hw2 : w.1 k₂ = false)
    (hw3 : w.1 k₃ ≠ b₃) :
    ∃ T₀ : Gen Circ, T₀.1 = flipAt (flipAt w.1 k₃) k₁ ∧
      Absorbs (circ (flipAt w.1 k₃)) (circ w.1) W ∧
      Absorbs (circ (flipAt w.1 k₃)) (circ T₀.1) W ∧
      (∀ x, x ∉ W → T₀.2 (circ T₀.1 x) = w.2 (circ w.1 x)) ∧
      ∀ w', srcZig A e sgn w w' = dirWeight a w.1 k₃ *
        ((lowSign sgn w.1 k₃ * lowSign sgn (flipAt w.1 k₃) k₁ : ℤ) : R) * A T₀ w' := by
  classical
  have hF1 : flipAt w.1 k₃ k₁ = true := by rw [flipAt_of_ne hT.ne₁₃, hw1]
  have hF2 : flipAt w.1 k₃ k₂ = false := by rw [flipAt_of_ne hT.ne₂₃, hw2]
  have hF3 : flipAt w.1 k₃ k₃ = b₃ := by
    rw [flipAt_self]; revert hw3; cases w.1 k₃ <;> cases b₃ <;> decide
  have hAw : Absorbs (circ (flipAt w.1 k₃)) (circ w.1) W :=
    (hT.absorbs_flipAt hF1 hF2 hF3 (Or.inr (Or.inr rfl))).congr_coarse (flipAt_flipAt w.1 k₃)
  obtain ⟨V₀, hV₀s, hV₀L⟩ := exists_smallLift hT.surj w hAw true
  have hA1 : Absorbs (circ V₀.1) (circ (flipAt (flipAt w.1 k₃) k₁)) W := by
    rw [hV₀s]
    exact hT.absorbs_flipAt hF1 hF2 hF3 (Or.inl rfl)
  obtain ⟨T₀, hT₀s, hT₀⟩ := exists_coarse hT.surj V₀ hA1
  have hT₀mem : T₀.1 k₁ = false ∧ T₀.1 k₂ = false ∧ T₀.1 k₃ = b₃ := by
    rw [hT₀s]
    exact ⟨by rw [flipAt_self, hF1]; rfl, by rw [flipAt_of_ne hT.ne₁₂.symm, hF2],
      by rw [flipAt_of_ne hT.ne₁₃.symm, hF3]⟩
  have hlift : SmallLift circ W true T₀ V₀ := ⟨hV₀L.1, hT₀⟩
  have hup : update T₀.1 k₁ true = flipAt w.1 k₃ := by
    rw [← flipAt_of_false hT₀mem.1, hT₀s, flipAt_flipAt]
  have hVeq : e (Sum.inr (Sum.inl (Sum.inl ⟨T₀, hT₀mem⟩))) = V₀ := by
    refine (hM.srcLift ⟨T₀, hT₀mem⟩).2.unique_fine hT.surj hlift ?_
    rw [(hM.srcLift ⟨T₀, hT₀mem⟩).1, hV₀s]
    exact hup
  refine ⟨T₀, hT₀s, hAw, ?_, fun x hx => (hT₀ x hx).symm.trans (hV₀L.2 x hx), fun w' => ?_⟩
  · rw [← hV₀s, hT₀s]
    exact hA1
  unfold srcZig
  rw [Finset.sum_eq_single (⟨T₀, hT₀mem⟩ : Src Circ k₁ k₂ k₃ b₃)]
  · obtain ⟨g1, g2, g3⟩ := hM.srcLift_state hT ⟨T₀, hT₀mem⟩
    rw [hVeq] at g1 g2 g3
    have hsign : sgn T₀.1 k₁ = lowSign sgn (flipAt w.1 k₃) k₁ := by
      rw [← lowSign_of_false (sgn := sgn) hT₀mem.1, hT₀s, lowSign_flipAt]
    rw [hVeq, (deformed_into_small hA hU hT (Or.inr (Or.inr rfl)) hV₀s g1 g2 g3 hV₀L.1).1 hV₀L,
      hsign]
    push_cast
    ring
  · intro T _ hTne
    by_contra hne
    apply hTne
    have hinc := left_ne_zero_of_mul (left_ne_zero_of_mul hne)
    obtain ⟨hF, hL⟩ := hM.srcLift T
    obtain ⟨hy1, hy2, hy3⟩ := hM.srcLift_state hT T
    obtain ⟨c, hc⟩ := hA.support _ _ hinc
    have hck : c = k₃ := eq_of_flipAt_ne hc (by rw [hy3]; exact Ne.symm hw3)
    subst hck
    have hLw : SmallLift circ W true w (e (Sum.inr (Sum.inl (Sum.inl T)))) := by
      by_contra hn
      exact hinc ((deformed_into_small hA hU hT (Or.inr (Or.inr rfl)) hc hy1 hy2 hy3 hL.1).2 hn)
    have hEq : e (Sum.inr (Sum.inl (Sum.inl T))) = V₀ :=
      hLw.unique_fine hT.surj hV₀L (hc.trans hV₀s.symm)
    have hTs : T.1.1 = T₀.1 :=
      eq_of_update_eq (hF.symm.trans (hc.trans hup.symm)) (T.2.1.trans hT₀mem.1.symm)
    have hAb : Absorbs (circ (e (Sum.inr (Sum.inl (Sum.inl T)))).1) (circ T.1.1) W := by
      rw [hc, hTs, ← hV₀s, hT₀s]
      exact hA1
    exact Subtype.ext (hL.unique_coarse hT.surj hAb (hEq ▸ hlift) hTs)
  · exact fun h => absurd (Finset.mem_univ _) h

/-- **The correction of the second matching into a state `(1, 0, !b₃)`** has the single term of
the pair whose target `T₀` agrees with `w'` away from the small circle. -/
theorem exists_tgtZig [Fintype (Gen Circ)] (hM : IsTriangleMatching circ k₁ k₂ k₃ b₃ W e)
    (hT : IsTriangleCube circ p q k₁ k₂ k₃ b₃ W) (hA : IsDeformedIncidence circ p q m Δ sgn a A)
    (hU : IsUnital m Δ) {w' : Gen Circ} (hw1 : w'.1 k₁ = true) (hw2 : w'.1 k₂ = false)
    (hw3 : w'.1 k₃ ≠ b₃) :
    ∃ T₀ : Gen Circ, T₀.1 = flipAt (flipAt w'.1 k₃) k₂ ∧
      Absorbs (circ (flipAt w'.1 k₃)) (circ w'.1) W ∧
      Absorbs (circ (flipAt w'.1 k₃)) (circ T₀.1) W ∧
      (∀ x, x ∉ W → T₀.2 (circ T₀.1 x) = w'.2 (circ w'.1 x)) ∧
      ∀ w, tgtZig A e sgn w w' = A w T₀ *
        ((lowSign sgn (flipAt w'.1 k₃) k₂ * lowSign sgn w'.1 k₃ : ℤ) : R) *
          dirWeight a (flipAt w'.1 k₃) k₃ := by
  classical
  have hF1 : flipAt w'.1 k₃ k₁ = true := by rw [flipAt_of_ne hT.ne₁₃, hw1]
  have hF2 : flipAt w'.1 k₃ k₂ = false := by rw [flipAt_of_ne hT.ne₂₃, hw2]
  have hF3 : flipAt w'.1 k₃ k₃ = b₃ := by
    rw [flipAt_self]; revert hw3; cases w'.1 k₃ <;> cases b₃ <;> decide
  have hAw : Absorbs (circ (flipAt w'.1 k₃)) (circ w'.1) W :=
    (hT.absorbs_flipAt hF1 hF2 hF3 (Or.inr (Or.inr rfl))).congr_coarse (flipAt_flipAt w'.1 k₃)
  obtain ⟨U₀, hU₀s, hU₀L⟩ := exists_smallLift hT.surj w' hAw false
  have hA2 : Absorbs (circ U₀.1) (circ (flipAt (flipAt w'.1 k₃) k₂)) W := by
    rw [hU₀s]
    exact hT.absorbs_flipAt hF1 hF2 hF3 (Or.inr (Or.inl rfl))
  obtain ⟨T₀, hT₀s, hT₀⟩ := exists_coarse hT.surj U₀ hA2
  have hT₀mem : T₀.1 k₁ = true ∧ T₀.1 k₂ = true ∧ T₀.1 k₃ = b₃ := by
    rw [hT₀s]
    exact ⟨by rw [flipAt_of_ne hT.ne₁₂, hF1], by rw [flipAt_self, hF2]; rfl,
      by rw [flipAt_of_ne hT.ne₂₃.symm, hF3]⟩
  have hlift : SmallLift circ W false T₀ U₀ := ⟨hU₀L.1, hT₀⟩
  have hup : update T₀.1 k₂ false = flipAt w'.1 k₃ := by
    rw [← flipAt_of_true hT₀mem.2.1, hT₀s, flipAt_flipAt]
  have hUeq : e (Sum.inl (Sum.inr ⟨T₀, hT₀mem⟩)) = U₀ := by
    refine (hM.tgtLift ⟨T₀, hT₀mem⟩).2.unique_fine hT.surj hlift ?_
    rw [(hM.tgtLift ⟨T₀, hT₀mem⟩).1, hU₀s]
    exact hup
  have hwU : w'.1 = flipAt U₀.1 k₃ := by rw [hU₀s, flipAt_flipAt]
  refine ⟨T₀, hT₀s, hAw, ?_, fun x hx => (hT₀ x hx).symm.trans (hU₀L.2 x hx), fun w => ?_⟩
  · rw [← hU₀s, hT₀s]
    exact hA2
  unfold tgtZig
  rw [Finset.sum_eq_single (⟨T₀, hT₀mem⟩ : Tgt Circ k₁ k₂ k₃ b₃)]
  · obtain ⟨g1, g2, g3⟩ := hM.tgtLift_state hT ⟨T₀, hT₀mem⟩
    rw [hUeq] at g1 g2 g3
    have hsign : sgn (update T₀.1 k₂ false) k₂ = lowSign sgn (flipAt w'.1 k₃) k₂ := by
      rw [hup, lowSign_of_false hF2]
    rw [hUeq, (deformed_from_small hA hU hT (Or.inr (Or.inr rfl)) hwU g1 g2 g3 hU₀L.1).1 hU₀L,
      hsign, hU₀s, lowSign_flipAt]
    push_cast
    ring
  · intro T _ hTne
    by_contra hne
    apply hTne
    have hinc := right_ne_zero_of_mul hne
    obtain ⟨hG, hK⟩ := hM.tgtLift T
    obtain ⟨hy1, hy2, hy3⟩ := hM.tgtLift_state hT T
    obtain ⟨c, hc⟩ := hA.support _ _ hinc
    have hck : c = k₃ := eq_of_flipAt_ne hc (by rw [hy3]; exact hw3)
    subst hck
    have hst : (e (Sum.inl (Sum.inr T))).1 = U₀.1 := by rw [hU₀s, hc, flipAt_flipAt]
    have hL : SmallLift circ W false w' (e (Sum.inl (Sum.inr T))) := by
      by_contra hn
      exact hinc ((deformed_from_small hA hU hT (Or.inr (Or.inr rfl)) hc hy1 hy2 hy3 hK.1).2 hn)
    have hEq : e (Sum.inl (Sum.inr T)) = U₀ := hL.unique_fine hT.surj hU₀L hst
    have hTs : T.1.1 = T₀.1 :=
      eq_of_update_eq (hG.symm.trans ((hst.trans hU₀s).trans hup.symm))
        (T.2.2.1.trans hT₀mem.2.1.symm)
    have hAb : Absorbs (circ (e (Sum.inl (Sum.inr T))).1) (circ T.1.1) W := by
      rw [hst, hTs, hT₀s]
      exact hA2
    exact Subtype.ext (hK.unique_coarse hT.surj hAb (hEq ▸ hlift) hTs)
  · exact fun h => absurd (Finset.mem_univ _) h

omit [Fintype X] [∀ s, DecidableEq (Circ s)] in
/-- The two factors of the two directions of one edge multiply to its coefficient. -/
theorem dirWeight_mul_flipAt (s : ι → Bool) (c : ι) :
    dirWeight a s c * dirWeight a (flipAt s c) c = a c := by
  unfold dirWeight
  rw [flipAt_self]
  cases s c <;> simp

section Red

variable [Fintype (Gen Circ)]

/-- The coefficient of the edge at `c` out of the state `s` in the reduced matrix, between states
that resolve `k₃` by `!b₃`. -/
def layerWeight (a : ι → R) (k₁ k₂ k₃ : ι) (s : ι → Bool) (c : ι) : R :=
  dirWeight a s c +
    if s k₁ = true ∧ ((c = k₁ ∧ s k₂ = false) ∨ (c = k₂ ∧ s k₂ = true)) then a k₃ else 0

omit [Fintype (Gen Circ)] in
/-- The circles of two generators match along the points off the small circle through a state
which both absorb. -/
theorem IsTriangleCube.coeff_congr (hT : IsTriangleCube circ p q k₁ k₂ k₃ b₃ W) {Y : Type*}
    {φ : Y → X} {x y x' y' : Gen Circ} {c c' : ι} (hy : y.1 = flipAt x.1 c)
    (hy' : y'.1 = flipAt x'.1 c') (hm : ∀ a b c, m a b c = m b a c)
    (hΔ : ∀ a b c, Δ a b c = Δ a c b) (hx : GenMatches φ φ circ circ x x')
    (hyy : GenMatches φ φ circ circ y y') :
    edgeCoeff (circ x'.1) (circ y'.1) (p c') (q c') m Δ x'.2 y'.2 =
      edgeCoeff (circ x.1) (circ y.1) (p c) (q c) m Δ x.2 y.2 := by
  refine edgeCoeff_eq_of_matches ?_ ?_ hx.1 hyy.1 hm hΔ hx.2 hyy.2
  · rw [hy]; exact hT.ms_flipAt _ _
  · rw [hy']; exact hT.ms_flipAt _ _

variable {Y : Type*} {φ : Y → X}

/-- **The reduced matrix between states resolving `k₃` by `!b₃`, along an edge.** -/
theorem deformedRed_layer (hM : IsTriangleMatching circ k₁ k₂ k₃ b₃ W e)
    (hT : IsTriangleCube circ p q k₁ k₂ k₃ b₃ W) (hφ : ∀ y, φ y ∉ W)
    (hφs : ∀ x, x ∉ W → ∃ y, φ y = x)
    (hcov : ∀ s, RestState k₁ k₂ k₃ b₃ s → Matches φ φ (circ s) (circ s))
    (hm : ∀ a b c, m a b c = m b a c) (hΔ : ∀ a b c, Δ a b c = Δ a c b) (hU : IsUnital m Δ)
    (hS : IsSignSystem sgn) (hA : IsDeformedIncidence circ p q m Δ sgn a A) {w w' : Gen Circ}
    (hw : w.1 k₃ ≠ b₃) {c : ι} (hc : c ≠ k₃) (hw' : w'.1 = flipAt w.1 c) :
    deformedRed A e (fun k => (matchSign (Λ := ℤ) sgn k₁ k₂ k₃ b₃ k : R)) w w' =
      layerWeight a k₁ k₂ k₃ w.1 c * ((lowSign sgn w.1 c *
        edgeCoeff (circ w.1) (circ w'.1) (p c) (q c) m Δ w.2 w'.2 : ℤ) : R) := by
  have hw'3 : w'.1 k₃ = w.1 k₃ := by rw [hw', flipAt_of_ne (Ne.symm hc)]
  have hwr : RestState k₁ k₂ k₃ b₃ w.1 := Or.inl hw
  have hw'r : RestState k₁ k₂ k₃ b₃ w'.1 := Or.inl (hw'3 ▸ hw)
  rw [deformedRed_eq hM, hA.apply_eq w w' c hw']
  by_cases hA1 : c = k₁ ∧ w.1 k₁ = true ∧ w.1 k₂ = false
  · -- the first matching adds `a k₃`
    obtain ⟨rfl, h1, h2⟩ := hA1
    have hw'1 : w'.1 c = false := by rw [hw', flipAt_self, h1]; rfl
    rw [tgtZig_eq_zero hM hT hA hw'r (by rw [hw'1]; simp), add_zero]
    obtain ⟨T₀, hT₀s, hAw, hA0, hl, hz⟩ := exists_srcZig hM hT hA hU h1 h2 hw
    have hedge : w'.1 = flipAt T₀.1 k₃ := by
      rw [hT₀s, flipAt_comm (flipAt w.1 k₃) c k₃, flipAt_flipAt, hw']
    have hgm : GenMatches φ φ circ circ w T₀ :=
      ⟨hAw.matches hA0 hφ hφs, fun y => hl _ (hφ y)⟩
    rw [hz, hA.apply_eq T₀ w' k₃ hedge,
      hT.coeff_congr hw' hedge hm hΔ hgm ⟨hcov _ hw'r, fun y => rfl⟩]
    have hlw : layerWeight a c k₂ k₃ w.1 c = dirWeight a w.1 c + a k₃ := by
      rw [layerWeight, if_pos ⟨h1, Or.inl ⟨rfl, h2⟩⟩]
    have hwt : dirWeight a w.1 k₃ * dirWeight a T₀.1 k₃ = a k₃ := by
      have : dirWeight a T₀.1 k₃ = dirWeight a (flipAt w.1 k₃) k₃ := by
        rw [dirWeight, dirWeight, hT₀s, flipAt_of_ne hT.ne₁₃.symm]
      rw [this, dirWeight_mul_flipAt]
    have hsq := lowSign_square hS.sq hS.anti w.1 hc (c := c) (c' := k₃)
    rw [← lowSign_flipAt (flipAt w.1 c) k₃, flipAt_comm w.1 c k₃, ← hT₀s] at hsq
    have hsq' := congrArg (Int.cast : ℤ → R) hsq
    push_cast at hsq' ⊢
    rw [hlw]
    linear_combination
      (-((edgeCoeff (circ w.1) (circ w'.1) (p c) (q c) m Δ w.2 w'.2 : ℤ) : R) * a k₃) * hsq' +
      (-(lowSign sgn w.1 k₃ : R) * (lowSign sgn (flipAt w.1 k₃) c : R) *
        (lowSign sgn T₀.1 k₃ : R) *
        ((edgeCoeff (circ w.1) (circ w'.1) (p c) (q c) m Δ w.2 w'.2 : ℤ) : R)) * hwt
  by_cases hA2 : c = k₂ ∧ w.1 k₁ = true ∧ w.1 k₂ = true
  · -- the second matching adds `a k₃`
    obtain ⟨rfl, h1, h2⟩ := hA2
    have hw'1 : w'.1 k₁ = true := by rw [hw', flipAt_of_ne hT.ne₁₂, h1]
    have hw'2 : w'.1 c = false := by rw [hw', flipAt_self, h2]; rfl
    rw [srcZig_eq_zero hM hT hA hwr (by rw [h2]; simp), zero_add]
    obtain ⟨T₀, hT₀s, hAw, hA0, hl, hz⟩ :=
      exists_tgtZig hM hT hA hU hw'1 hw'2 (hw'3 ▸ hw)
    have hflip : flipAt w'.1 c = w.1 := by rw [hw', flipAt_flipAt]
    have hedge : T₀.1 = flipAt w.1 k₃ := by rw [hT₀s, flipAt_comm, hflip]
    have hgm : GenMatches φ φ circ circ w' T₀ :=
      ⟨hAw.matches hA0 hφ hφs, fun y => hl _ (hφ y)⟩
    rw [hz, hA.apply_eq w T₀ k₃ hedge,
      hT.coeff_congr hw' hedge hm hΔ ⟨hcov _ hwr, fun y => rfl⟩ hgm]
    have hlw : layerWeight a k₁ c k₃ w.1 c = dirWeight a w.1 c + a k₃ := by
      rw [layerWeight, if_pos ⟨h1, Or.inr ⟨rfl, h2⟩⟩]
    have hwt : dirWeight a w.1 k₃ * dirWeight a (flipAt w'.1 k₃) k₃ = a k₃ := by
      have : dirWeight a (flipAt w'.1 k₃) k₃ = dirWeight a (flipAt w.1 k₃) k₃ := by
        rw [dirWeight, dirWeight, flipAt_self, flipAt_self, hw'3]
      rw [this, dirWeight_mul_flipAt]
    have hsq := lowSign_square hS.sq hS.anti w'.1 hc (c := c) (c' := k₃)
    rw [hflip, show lowSign sgn w'.1 c = lowSign sgn w.1 c by rw [hw', lowSign_flipAt]] at hsq
    have hsq' := congrArg (Int.cast : ℤ → R) hsq
    push_cast at hsq' ⊢
    rw [hlw]
    linear_combination
      (-((edgeCoeff (circ w.1) (circ w'.1) (p c) (q c) m Δ w.2 w'.2 : ℤ) : R) * a k₃) * hsq' +
      (-(lowSign sgn w'.1 k₃ : R) * (lowSign sgn (flipAt w'.1 k₃) c : R) *
        (lowSign sgn w.1 k₃ : R) *
        ((edgeCoeff (circ w.1) (circ w'.1) (p c) (q c) m Δ w.2 w'.2 : ℤ) : R)) * hwt
  -- no correction
  have hlw : layerWeight a k₁ k₂ k₃ w.1 c = dirWeight a w.1 c := by
    rw [layerWeight, if_neg, add_zero]
    rintro ⟨h1, ⟨hk, h2⟩ | ⟨hk, h2⟩⟩
    · exact hA1 ⟨hk, h1, h2⟩
    · exact hA2 ⟨hk, h1, h2⟩
  have hs0 : srcZig A e sgn w w' = 0 := by
    by_cases hcase : w.1 k₁ = true ∧ w.1 k₂ = false
    · obtain ⟨T₀, hT₀s, -, -, -, hz⟩ := exists_srcZig hM hT hA hU hcase.1 hcase.2 hw
      have hck : k₁ ≠ c := fun h => hA1 ⟨h.symm, hcase⟩
      rw [hz, hA.eq_zero_of_two hT.ne₁₃
        (by rw [hT₀s, flipAt_self, flipAt_of_ne hT.ne₁₃, hw', flipAt_of_ne hck]; simp)
        (by rw [hT₀s, flipAt_of_ne hT.ne₁₃.symm, flipAt_self, hw'3]; simp), mul_zero]
    · exact srcZig_eq_zero hM hT hA hwr hcase
  have ht0 : tgtZig A e sgn w w' = 0 := by
    by_cases hcase : w'.1 k₁ = true ∧ w'.1 k₂ = false
    · obtain ⟨T₀, hT₀s, -, -, -, hz⟩ := exists_tgtZig hM hT hA hU hcase.1 hcase.2 (hw'3 ▸ hw)
      have hck : k₂ ≠ c := by
        rintro rfl
        refine hA2 ⟨rfl, ?_, ?_⟩
        · rw [← hcase.1, hw', flipAt_of_ne hT.ne₁₂]
        · have := hcase.2
          rw [hw', flipAt_self] at this
          simpa using this
      have hw2 : w'.1 k₂ = w.1 k₂ := by rw [hw', flipAt_of_ne hck]
      rw [hz, hA.eq_zero_of_two hT.ne₂₃
        (by rw [hT₀s, flipAt_self, flipAt_of_ne hT.ne₂₃, hw2]; simp)
        (by rw [hT₀s, flipAt_of_ne hT.ne₂₃.symm, flipAt_self, hw'3]; simp), zero_mul, zero_mul]
    · exact tgtZig_eq_zero hM hT hA hw'r hcase
  rw [hs0, ht0, add_zero, sub_zero, hlw]

/-- **The reduced matrix between states resolving `k₃` by `!b₃` is supported on their edges.** -/
theorem deformedRed_layer_eq_zero (hM : IsTriangleMatching circ k₁ k₂ k₃ b₃ W e)
    (hT : IsTriangleCube circ p q k₁ k₂ k₃ b₃ W) (hA : IsDeformedIncidence circ p q m Δ sgn a A)
    (hU : IsUnital m Δ) {w w' : Gen Circ} (hw : w.1 k₃ ≠ b₃) (hw' : w'.1 k₃ ≠ b₃)
    (h : ∀ c, w'.1 ≠ flipAt w.1 c) :
    deformedRed A e (fun k => (matchSign (Λ := ℤ) sgn k₁ k₂ k₃ b₃ k : R)) w w' = 0 := by
  have h3 : ∀ v : Bool, v ≠ b₃ → (!v) = b₃ := by intro v; cases v <;> cases b₃ <;> decide
  have hA0 : A w w' = 0 := by
    by_contra h0
    obtain ⟨c, hc⟩ := hA.support _ _ h0
    exact h c hc
  have hs : srcZig A e sgn w w' = 0 := by
    by_cases hcase : w.1 k₁ = true ∧ w.1 k₂ = false
    · obtain ⟨T₀, hT₀s, -, -, -, hz⟩ := exists_srcZig hM hT hA hU hcase.1 hcase.2 hw
      rw [hz]
      suffices h0 : A T₀ w' = 0 by rw [h0, mul_zero]
      by_contra h0
      obtain ⟨c, hc⟩ := hA.support _ _ h0
      have hck : c = k₃ := eq_of_flipAt_ne hc (by
        rw [hT₀s, flipAt_of_ne hT.ne₁₃.symm, flipAt_self, h3 _ hw]; exact hw')
      subst hck
      exact h k₁ (by rw [hc, hT₀s, flipAt_comm _ k₁ c, flipAt_flipAt])
    · exact srcZig_eq_zero hM hT hA (Or.inl hw) hcase
  have ht : tgtZig A e sgn w w' = 0 := by
    by_cases hcase : w'.1 k₁ = true ∧ w'.1 k₂ = false
    · obtain ⟨T₀, hT₀s, -, -, -, hz⟩ := exists_tgtZig hM hT hA hU hcase.1 hcase.2 hw'
      rw [hz]
      suffices h0 : A w T₀ = 0 by rw [h0, zero_mul, zero_mul]
      by_contra h0
      obtain ⟨c, hc⟩ := hA.support _ _ h0
      have hck : c = k₃ := eq_of_flipAt_ne hc (by
        rw [hT₀s, flipAt_of_ne hT.ne₂₃.symm, flipAt_self, h3 _ hw']; exact Ne.symm hw)
      subst hck
      refine h k₂ ?_
      rw [← flipAt_flipAt w.1 c, ← hc, hT₀s, flipAt_comm _ c k₂, flipAt_flipAt, flipAt_flipAt]
    · exact tgtZig_eq_zero hM hT hA (Or.inl hw') hcase
  rw [deformedRed_eq hM, hA0, hs, ht, add_zero, sub_zero]

/-- The matchings do not change the entries between states `(0, 1, b₃)`. -/
theorem deformedRed_kept (hM : IsTriangleMatching circ k₁ k₂ k₃ b₃ W e)
    (hT : IsTriangleCube circ p q k₁ k₂ k₃ b₃ W) (hA : IsDeformedIncidence circ p q m Δ sgn a A)
    {w w' : Gen Circ} (hw : w.1 k₁ = false ∧ w.1 k₂ = true)
    (hw' : w'.1 k₁ = false ∧ w'.1 k₂ = true) :
    deformedRed A e (fun k => (matchSign (Λ := ℤ) sgn k₁ k₂ k₃ b₃ k : R)) w w' = A w w' := by
  rw [deformedRed_eq hM, srcZig_eq_zero hM hT hA (Or.inr hw) (by simp [hw.1]),
    tgtZig_eq_zero hM hT hA (Or.inr hw') (by simp [hw'.1]), add_zero, sub_zero]

/-- The states at which an entry from a state `(0, 1, b₃)` to a state resolving `k₃` by `!b₃` can
be non-zero. -/
theorem deformedRed_kept_layer_ne_zero (hM : IsTriangleMatching circ k₁ k₂ k₃ b₃ W e)
    (hT : IsTriangleCube circ p q k₁ k₂ k₃ b₃ W) (hA : IsDeformedIncidence circ p q m Δ sgn a A)
    (hU : IsUnital m Δ) {w w' : Gen Circ} (h1 : w.1 k₁ = false) (h2 : w.1 k₂ = true)
    (h3 : w.1 k₃ = b₃) (hw' : w'.1 k₃ ≠ b₃)
    (h : deformedRed A e (fun k => (matchSign (Λ := ℤ) sgn k₁ k₂ k₃ b₃ k : R)) w w' ≠ 0) :
    w'.1 = flipAt w.1 k₃ ∨ w'.1 = flipAt (flipAt (flipAt w.1 k₁) k₂) k₃ := by
  rw [deformedRed_eq hM, srcZig_eq_zero hM hT hA (Or.inr ⟨h1, h2⟩) (by simp [h1]), zero_add] at h
  by_cases h0 : A w w' = 0
  · right
    rw [h0, zero_sub, neg_ne_zero] at h
    by_cases hcase : w'.1 k₁ = true ∧ w'.1 k₂ = false
    · obtain ⟨T₀, hT₀s, -, -, -, hz⟩ := exists_tgtZig hM hT hA hU hcase.1 hcase.2 hw'
      rw [hz] at h
      obtain ⟨c, hc⟩ := hA.support _ _ (left_ne_zero_of_mul (left_ne_zero_of_mul h))
      have hck : c = k₁ := eq_of_flipAt_ne hc (by
        rw [hT₀s, flipAt_of_ne hT.ne₁₂, flipAt_of_ne hT.ne₁₃, hcase.1, h1]; decide)
      subst hck
      rw [← hc, hT₀s, flipAt_flipAt, flipAt_flipAt]
    · exact absurd (tgtZig_eq_zero hM hT hA (Or.inl hw') hcase) h
  · left
    obtain ⟨c, hc⟩ := hA.support _ _ h0
    have hck : c = k₃ := eq_of_flipAt_ne hc (by rw [h3]; exact hw')
    exact hck ▸ hc

/-- The states at which an entry from a state resolving `k₃` by `!b₃` to a state `(0, 1, b₃)` can
be non-zero. -/
theorem deformedRed_layer_kept_ne_zero (hM : IsTriangleMatching circ k₁ k₂ k₃ b₃ W e)
    (hT : IsTriangleCube circ p q k₁ k₂ k₃ b₃ W) (hA : IsDeformedIncidence circ p q m Δ sgn a A)
    (hU : IsUnital m Δ) {w w' : Gen Circ} (h1 : w'.1 k₁ = false) (h2 : w'.1 k₂ = true)
    (h3 : w'.1 k₃ = b₃) (hw : w.1 k₃ ≠ b₃)
    (h : deformedRed A e (fun k => (matchSign (Λ := ℤ) sgn k₁ k₂ k₃ b₃ k : R)) w w' ≠ 0) :
    w.1 = flipAt w'.1 k₃ ∨ w.1 = flipAt (flipAt (flipAt w'.1 k₁) k₂) k₃ := by
  rw [deformedRed_eq hM, tgtZig_eq_zero hM hT hA (Or.inr ⟨h1, h2⟩) (by simp [h1]), add_zero] at h
  by_cases h0 : A w w' = 0
  · right
    rw [h0, zero_sub, neg_ne_zero] at h
    by_cases hcase : w.1 k₁ = true ∧ w.1 k₂ = false
    · obtain ⟨T₀, hT₀s, -, -, -, hz⟩ := exists_srcZig hM hT hA hU hcase.1 hcase.2 hw
      rw [hz] at h
      obtain ⟨c, hc⟩ := hA.support _ _ (right_ne_zero_of_mul h)
      have hck : c = k₂ := eq_of_flipAt_ne hc (by
        rw [hT₀s, flipAt_of_ne hT.ne₁₂.symm, flipAt_of_ne hT.ne₂₃, hcase.2, h2]; decide)
      subst hck
      rw [flipAt_comm w'.1 k₁ c, hc, flipAt_flipAt, hT₀s, flipAt_flipAt, flipAt_flipAt]
    · exact absurd (srcZig_eq_zero hM hT hA (Or.inl hw) hcase) h
  · left
    obtain ⟨c, hc⟩ := hA.support _ _ h0
    have hck : c = k₃ := eq_of_flipAt_ne hc (by rw [h3]; exact Ne.symm hw)
    rw [hc, hck, flipAt_flipAt]

end Red

end KhovanovR3
