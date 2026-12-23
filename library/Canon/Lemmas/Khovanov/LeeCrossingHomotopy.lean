/-
The reverse edge map at a crossing is a homotopy in Lee's cube of resolutions.
-/
import Canon.Lemmas.Khovanov.DeformedCube
import Canon.Lemmas.Khovanov.LeeCanonical

/-!
# The homotopy of a crossing in Lee's cube

Setting of `Canon/Lemmas/Khovanov/LeeCube.lean`.  Let `R` be the edge map at a crossing `c` of
Lee's cube read backwards, with the sign of the edge.  Then `L R + R L` is the sum of the two
changes of label at the two strands at `c`, where `L` is Lee's incidence matrix: so on Lee homology
the variables of the two strands at a crossing are opposite.

The proof is in the basis of colourings, in which every matrix here joins only generators that
colour the points alike.  An edge followed by its reverse has there the weight `2` times the
colour of the strands, and the square of Lee's matrix vanishes on every face of the cube.

## Main results

* `KhovanovB.LeeCube.reverseLee`, `KhovanovB.LeeCube.flipMatrix`: the two matrices.
* `KhovanovB.LeeCube.reverseLee_homotopy`: the homotopy identity, over the integers.
* `KhovanovB.LeeCube.degree_of_reverseLee_ne_zero`: the reverse edge lowers the height by one and
  changes the degree by two.
-/

namespace KhovanovB

namespace LeeCube

open Finset CubeCommutes

variable {n : ℕ} {X : Type*} [Fintype X] {Circ : (Fin n → Bool) → Type*}
  [∀ s, DecidableEq (Circ s)] [∀ s, Fintype (Circ s)]

/-- The edge map at the crossing `c` of Lee's cube read backwards, with the sign of the edge. -/
def reverseLee (circleOf : ∀ s, X → Circ s) (p q : Fin n → X) (c : Fin n) :
    Matrix (Σ s : Fin n → Bool, Circ s → Bool) (Σ s : Fin n → Bool, Circ s → Bool) ℤ :=
  Matrix.of fun x y => edgeSign x.1 c * reverseEntry circleOf p q leeMul leeComul c x y

/-- The change of the label of the circle through the point `pt`, as a matrix. -/
def flipMatrix (circleOf : ∀ s, X → Circ s) (pt : X) :
    Matrix (Σ s : Fin n → Bool, Circ s → Bool) (Σ s : Fin n → Bool, Circ s → Bool) ℤ :=
  Matrix.of fun x y => if CubeDegree.flip circleOf pt x = y then 1 else 0

/-- The signed weight of the edge at `c`. -/
def signedW (circleOf : ∀ s, X → Circ s) (p q : Fin n → X) (c : Fin n)
    (x y : Σ s : Fin n → Bool, Circ s → Bool) : ℚ :=
  (edgeSign x.1 c : ℚ) * wEntry circleOf p q c x y

/-- The reverse edge at `c` in the basis of colourings. -/
def reverseW (circleOf : ∀ s, X → Circ s) (p q : Fin n → X) (c : Fin n) :
    Matrix (Σ s : Fin n → Bool, Circ s → Bool) (Σ s : Fin n → Bool, Circ s → Bool) ℚ :=
  fun x y => (edgeSign x.1 c : ℚ) *
    if x.1 c = true ∧ y.1 = Function.update x.1 c false then
      wCoeff (circleOf x.1) (circleOf y.1) (p c) (q c) x.2 y.2
    else 0

/-- The colour of a point as a diagonal matrix. -/
def colourMatrix (circleOf : ∀ s, X → Circ s) (pt : X) :
    Matrix (Σ s : Fin n → Bool, Circ s → Bool) (Σ s : Fin n → Bool, Circ s → Bool) ℚ :=
  Matrix.diagonal fun x => sg (col circleOf x pt)

variable {circleOf : ∀ s, X → Circ s} {p q : Fin n → X}

/-- A product with the character table, at one entry. -/
theorem mul_charMatrix_apply
    (M : Matrix (Σ s : Fin n → Bool, Circ s → Bool) (Σ s : Fin n → Bool, Circ s → Bool) ℚ)
    (x : Σ s : Fin n → Bool, Circ s → Bool) (t : Fin n → Bool) (κ : Circ t → Bool) :
    (M * charMatrix Circ) x ⟨t, κ⟩ = ∑ ε : Circ t → Bool, M x ⟨t, ε⟩ * chi ε κ := by
  rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single t]
  · simp [charMatrix, Matrix.blockDiagonal'_apply_eq]
  · intro u _ hu
    refine Finset.sum_eq_zero fun ε _ => ?_
    rw [charMatrix, Matrix.blockDiagonal'_apply_ne _ _ _ hu, mul_zero]
  · exact fun h => absurd (mem_univ _) h

/-- The character table times a matrix, at one entry. -/
theorem charMatrix_mul_apply
    (M : Matrix (Σ s : Fin n → Bool, Circ s → Bool) (Σ s : Fin n → Bool, Circ s → Bool) ℚ)
    (z : Σ s : Fin n → Bool, Circ s → Bool) (s : Fin n → Bool) (ε : Circ s → Bool) :
    (charMatrix Circ * M) ⟨s, ε⟩ z = ∑ κ : Circ s → Bool, chi ε κ * M ⟨s, κ⟩ z := by
  rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single s]
  · simp [charMatrix, Matrix.blockDiagonal'_apply_eq]
  · intro u _ hu
    refine Finset.sum_eq_zero fun κ _ => ?_
    rw [charMatrix, Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hu), zero_mul]
  · exact fun h => absurd (mem_univ _) h

/-- The character table carries the reverse edge to the reverse edge in the basis of
colourings. -/
theorem reverseLee_mul_charMatrix (hsurj : ∀ s, Function.Surjective (circleOf s))
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c)) (c : Fin n) :
    (reverseLee circleOf p q c).map (fun z : ℤ => (z : ℚ)) * charMatrix Circ =
      charMatrix Circ * reverseW circleOf p q c := by
  ext ⟨s, ε⟩ ⟨t, κ⟩
  rw [mul_charMatrix_apply, charMatrix_mul_apply]
  by_cases h : s c = true ∧ t = Function.update s c false
  · have hms : MergeOrSplit (circleOf s) (circleOf t) (p c) (q c) :=
      Or.symm (hMS t s c (by rw [h.2, Function.update_self])
        (by rw [h.2, Function.update_idem, ← h.1, Function.update_eq_self]))
    simp only [Matrix.map_apply, reverseLee, Matrix.of_apply, reverseEntry, reverseW, if_pos h,
      Int.cast_mul]
    simp_rw [mul_assoc, mul_left_comm (chi ε _)]
    rw [← Finset.mul_sum, ← Finset.mul_sum, sum_edgeCoeff_mul_chi hms (hsurj s) (hsurj t) ε κ]
  · simp [reverseLee, reverseEntry, reverseW, h]

omit [Fintype X] in
/-- The character table carries a change of label to the colour of the point. -/
theorem flipMatrix_mul_charMatrix (pt : X) :
    (flipMatrix circleOf pt).map (fun z : ℤ => (z : ℚ)) * charMatrix Circ =
      charMatrix Circ * colourMatrix circleOf pt := by
  ext ⟨s, ε⟩ ⟨t, κ⟩
  rw [colourMatrix, Matrix.mul_diagonal, Matrix.mul_apply,
    Finset.sum_eq_single (CubeDegree.flip circleOf pt ⟨s, ε⟩) ?_
      fun h => absurd (mem_univ _) h]
  · simp only [Matrix.map_apply, flipMatrix, Matrix.of_apply, if_true, Int.cast_one, one_mul]
    by_cases h : s = t
    · subst h
      simp only [charMatrix, CubeDegree.flip, Matrix.blockDiagonal'_apply_eq, Matrix.of_apply,
        chi_update_not, col]
      ring
    · simp [charMatrix, CubeDegree.flip, Matrix.blockDiagonal'_apply_ne _ _ _ h]
  · intro y _ hy
    simp [flipMatrix, Ne.symm hy]

omit [Fintype X] [∀ s, DecidableEq (Circ s)] [∀ s, Fintype (Circ s)] in
/-- A generator with the crossing `c` changed and the same colouring exists when the two strands
at `c` have one colour. -/
theorem exists_col_flip (hsurj : ∀ s, Function.Surjective (circleOf s))
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c))
    (x : Σ s : Fin n → Bool, Circ s → Bool) (c : Fin n)
    (h : col circleOf x (p c) = col circleOf x (q c)) :
    ∃ y : Σ s : Fin n → Bool, Circ s → Bool,
      y.1 = Function.update x.1 c (!x.1 c) ∧ col circleOf y = col circleOf x := by
  let t := Function.update x.1 c (!x.1 c)
  have hms : MergeOrSplit (circleOf x.1) (circleOf t) (p c) (q c) := by
    cases hc : x.1 c
    · exact hMS x.1 t c hc (by simp [t, hc])
    · exact Or.symm (hMS t x.1 c (by simp [t, hc]) (by simp [t, ← hc]))
  exact ⟨⟨t, fun b => x.2 (circleOf x.1 (Function.surjInv (hsurj t) b))⟩, rfl,
    funext fun w => col_surjInv_of_mergeOrSplit hms (hsurj t) h w⟩

omit [∀ s, Fintype (Circ s)] in
/-- A nonzero signed weight. -/
theorem signedW_ne_zero_iff (c : Fin n) (x y : Σ s : Fin n → Bool, Circ s → Bool) :
    signedW circleOf p q c x y ≠ 0 ↔
      x.1 c = false ∧ y.1 = Function.update x.1 c true ∧ col circleOf y = col circleOf x := by
  have hs : (edgeSign x.1 c : ℚ) ≠ 0 := fun h0 => by
    have := edgeSign_mul_edgeSign x.1 c
    rw [Int.cast_eq_zero.1 h0] at this
    simp at this
  rw [signedW, mul_ne_zero_iff, wEntry_ne_zero_iff]
  exact and_iff_right hs

omit [∀ s, Fintype (Circ s)] in
/-- A nonzero reverse weight is the reverse of a nonzero weight, and their product is twice the
colour of the strands. -/
theorem reverseW_mul_signedW
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c))
    {c : Fin n} {x y : Σ s : Fin n → Bool, Circ s → Bool}
    (h : signedW circleOf p q c y x ≠ 0) :
    reverseW circleOf p q c x y * signedW circleOf p q c y x =
      2 * sg (col circleOf x (p c)) := by
  obtain ⟨h1, h2, h3⟩ := (signedW_ne_zero_iff c y x).1 h
  have hx : x.1 c = true ∧ y.1 = Function.update x.1 c false :=
    ⟨by rw [h2, Function.update_self], by
      rw [h2, Function.update_idem, ← h1, Function.update_eq_self]⟩
  have hsign : (edgeSign x.1 c : ℚ) * (edgeSign y.1 c : ℚ) = 1 := by
    rw [h2, edgeSign_update_self]
    exact_mod_cast edgeSign_mul_edgeSign y.1 c
  rw [reverseW, signedW, if_pos hx, wEntry_eq circleOf p q h1 h2 h3]
  unfold wCoeff
  rw [if_pos (show ∀ z, y.2 (circleOf y.1 z) = x.2 (circleOf x.1 z) from
    fun z => (congrFun h3 z).symm)]
  have hcol : sg (col circleOf y (p c)) = sg (col circleOf x (p c)) := by rw [h3]
  rcases hMS y.1 x.1 c h1 h2 with R | R
  · rw [if_pos R.2.1, if_neg R.1]
    show _ * (2 * sg (col circleOf x (p c))) * _ = _
    linear_combination (2 * sg (col circleOf x (p c))) * hsign
  · rw [if_neg R.1, if_pos R.2.1, hcol]
    linear_combination (2 * sg (col circleOf x (p c))) * hsign

omit [∀ s, Fintype (Circ s)] in
/-- A nonzero reverse weight. -/
theorem reverseW_ne_zero {c : Fin n} {x y : Σ s : Fin n → Bool, Circ s → Bool}
    (h : reverseW circleOf p q c x y ≠ 0) :
    x.1 c = true ∧ y.1 = Function.update x.1 c false ∧ col circleOf y = col circleOf x := by
  unfold reverseW at h
  split_ifs at h with h1
  · have h' : ∀ z, y.2 (circleOf y.1 z) = x.2 (circleOf x.1 z) :=
      wCoeff_ne_zero_iff.1 (right_ne_zero_of_mul h)
    exact ⟨h1.1, h1.2, funext h'⟩
  · exact absurd (mul_zero _) h

/-- A weight and the reverse weight at another crossing anticommute. -/
theorem signedW_anticomm_reverseW (hsurj : ∀ s, Function.Surjective (circleOf s))
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c))
    {c c' : Fin n} (hne : c' ≠ c) (x z : Σ s : Fin n → Bool, Circ s → Bool) :
    ∑ y, (signedW circleOf p q c' x y * reverseW circleOf p q c y z +
      reverseW circleOf p q c x y * signedW circleOf p q c' y z) = 0 := by
  classical
  let K := col circleOf x
  by_cases G : x.1 c = true ∧ x.1 c' = false ∧
      z.1 = Function.update (Function.update x.1 c false) c' true ∧ col circleOf z = K ∧
      K (p c) = K (q c) ∧ K (p c') = K (q c')
  swap
  · refine Finset.sum_eq_zero fun y _ => ?_
    have h1 : signedW circleOf p q c' x y * reverseW circleOf p q c y z = 0 := by
      by_contra h
      obtain ⟨a1, a2, a3⟩ := (signedW_ne_zero_iff c' x y).1 (left_ne_zero_of_mul h)
      obtain ⟨b1, b2, b3⟩ := reverseW_ne_zero (right_ne_zero_of_mul h)
      have hxc : x.1 c = true := by rwa [a2, Function.update_of_ne hne.symm] at b1
      refine G ⟨hxc, a1, by rw [b2, a2, Function.update_comm hne], b3.trans a3,
        ?_, col_eq_of_mergeOrSplit (hMS x.1 y.1 c' a1 a2) (congrFun a3)⟩
      have hzy := col_eq_of_mergeOrSplit (hMS z.1 y.1 c (by rw [b2, Function.update_self])
        (by rw [b2, Function.update_idem, ← b1, Function.update_eq_self]))
        (κ := z.2) (κ' := y.2) fun w => (congrFun b3 w).symm
      show col circleOf x (p c) = col circleOf x (q c)
      rw [← a3, ← b3]
      exact hzy
    have h2 : reverseW circleOf p q c x y * signedW circleOf p q c' y z = 0 := by
      by_contra h
      obtain ⟨a1, a2, a3⟩ := reverseW_ne_zero (left_ne_zero_of_mul h)
      obtain ⟨b1, b2, b3⟩ := (signedW_ne_zero_iff c' y z).1 (right_ne_zero_of_mul h)
      refine G ⟨a1, by rwa [a2, Function.update_of_ne hne] at b1, by rw [b2, a2],
        b3.trans a3, ?_, ?_⟩
      · have hyx := col_eq_of_mergeOrSplit (hMS y.1 x.1 c (by rw [a2, Function.update_self])
          (by rw [a2, Function.update_idem, ← a1, Function.update_eq_self]))
          (κ := y.2) (κ' := x.2) fun w => (congrFun a3 w).symm
        show col circleOf x (p c) = col circleOf x (q c)
        rw [← a3]
        exact hyx
      · show col circleOf x (p c') = col circleOf x (q c')
        rw [← a3]
        exact col_eq_of_mergeOrSplit (hMS y.1 z.1 c' b1 b2) (congrFun b3)
    rw [h1, h2, add_zero]
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := G
  -- the two middle corners of the face
  obtain ⟨u, hu1, hu2⟩ := exists_col_flip hsurj hMS x c' g6
  obtain ⟨v, hv1, hv2⟩ := exists_col_flip hsurj hMS x c g5
  rw [g2, Bool.not_false] at hu1
  rw [g1, Bool.not_true] at hv1
  have hvc : v.1 c = false := by rw [hv1, Function.update_self]
  have hvc' : v.1 c' = false := by rw [hv1, Function.update_of_ne hne, g2]
  have hxv : x.1 = Function.update v.1 c true := by
    rw [hv1, Function.update_idem, ← g1, Function.update_eq_self]
  have huz : u.1 = Function.update z.1 c true := by
    rw [hu1, g3, Function.update_comm hne, Function.update_idem, ← g1, Function.update_eq_self]
  have hzc : z.1 c = false := by rw [g3, Function.update_of_ne hne.symm, Function.update_self]
  have hzv : z.1 = Function.update v.1 c' true := by rw [hv1, g3]
  -- the face from `v` to `u`
  have hsq := sum_wEntry_antisymm circleOf p q hsurj hMS v u c c'
  rw [Finset.sum_eq_single x, Finset.sum_eq_single z] at hsq
  · rw [Finset.sum_add_distrib, Finset.sum_eq_single u, Finset.sum_eq_single v]
    · have e1 : signedW circleOf p q c v x ≠ 0 :=
        (signedW_ne_zero_iff c v x).2 ⟨hvc, hxv, hv2.symm⟩
      have e2 : signedW circleOf p q c z u ≠ 0 :=
        (signedW_ne_zero_iff c z u).2 ⟨hzc, huz, hu2.trans g4.symm⟩
      have r1 := reverseW_mul_signedW hMS e1
      have r2 := reverseW_mul_signedW hMS e2
      rw [hu2] at r2
      have hsq' : signedW circleOf p q c v x * signedW circleOf p q c' x u =
          -(signedW circleOf p q c' v z * signedW circleOf p q c z u) := hsq
      refine (mul_eq_zero.1 ?_).resolve_left (mul_ne_zero e1 e2)
      linear_combination (signedW circleOf p q c' x u * signedW circleOf p q c v x) * r2 +
        (signedW circleOf p q c' v z * signedW circleOf p q c z u) * r1 +
        (2 * sg (col circleOf x (p c))) * hsq'
    · intro y _ hy
      by_contra h
      obtain ⟨a1, a2, a3⟩ := reverseW_ne_zero (left_ne_zero_of_mul h)
      exact hy (ext_of_col hsurj (a2.trans hv1.symm) (a3.trans hv2.symm))
    · exact fun h => absurd (mem_univ _) h
    · intro y _ hy
      by_contra h
      obtain ⟨a1, a2, a3⟩ := (signedW_ne_zero_iff c' x y).1 (left_ne_zero_of_mul h)
      exact hy (ext_of_col hsurj (a2.trans hu1.symm) (a3.trans hu2.symm))
    · exact fun h => absurd (mem_univ _) h
  · intro y _ hy
    by_contra h
    obtain ⟨a1, a2, a3⟩ := (signedW_ne_zero_iff c' v y).1 (left_ne_zero_of_mul h)
    exact hy (ext_of_col hsurj (a2.trans hzv.symm) (a3.trans (hv2.trans g4.symm)))
  · exact fun h => absurd (mem_univ _) h
  · intro y _ hy
    by_contra h
    obtain ⟨a1, a2, a3⟩ := (signedW_ne_zero_iff c v y).1 (left_ne_zero_of_mul h)
    exact hy (ext_of_col hsurj (a2.trans hxv.symm) (a3.trans hv2))
  · exact fun h => absurd (mem_univ _) h

/-- A weight and its reverse add up to the colours of the two strands. -/
theorem signedW_add_reverseW (hsurj : ∀ s, Function.Surjective (circleOf s))
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c))
    (c : Fin n) (x z : Σ s : Fin n → Bool, Circ s → Bool) :
    ∑ y, (signedW circleOf p q c x y * reverseW circleOf p q c y z +
      reverseW circleOf p q c x y * signedW circleOf p q c y z) =
      (colourMatrix circleOf (p c) + colourMatrix circleOf (q c)) x z := by
  classical
  have hz : ∀ {a : ℚ} {y}, signedW circleOf p q c x y * a ≠ 0 → x.1 c = false ∧
      y.1 = Function.update x.1 c true ∧ col circleOf y = col circleOf x :=
    fun h => (signedW_ne_zero_iff c x _).1 (left_ne_zero_of_mul h)
  have hsupp : ∀ y, signedW circleOf p q c x y * reverseW circleOf p q c y z +
      reverseW circleOf p q c x y * signedW circleOf p q c y z ≠ 0 →
      y.1 = Function.update x.1 c (!x.1 c) ∧ col circleOf y = col circleOf x ∧ z = x := by
    intro y h
    by_cases h1 : signedW circleOf p q c x y * reverseW circleOf p q c y z = 0
    · rw [h1, zero_add] at h
      obtain ⟨a1, a2, a3⟩ := reverseW_ne_zero (left_ne_zero_of_mul h)
      obtain ⟨b1, b2, b3⟩ := (signedW_ne_zero_iff c y z).1 (right_ne_zero_of_mul h)
      refine ⟨by rw [a2, a1, Bool.not_true], a3, ext_of_col hsurj ?_ (b3.trans a3)⟩
      rw [b2, a2, Function.update_idem, ← a1, Function.update_eq_self]
    · obtain ⟨a1, a2, a3⟩ := hz h1
      obtain ⟨b1, b2, b3⟩ := reverseW_ne_zero (right_ne_zero_of_mul h1)
      refine ⟨by rw [a2, a1, Bool.not_false], a3, ext_of_col hsurj ?_ (b3.trans a3)⟩
      rw [b2, a2, Function.update_idem, ← a1, Function.update_eq_self]
  rw [Matrix.add_apply, colourMatrix, colourMatrix, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases hzx : z = x
  swap
  · rw [if_neg (Ne.symm hzx), if_neg (Ne.symm hzx), add_zero]
    refine Finset.sum_eq_zero fun y _ => ?_
    by_contra h
    exact hzx (hsupp y h).2.2
  subst hzx
  rw [if_pos rfl, if_pos rfl]
  by_cases hcol : col circleOf z (p c) = col circleOf z (q c)
  · obtain ⟨u, hu1, hu2⟩ := exists_col_flip hsurj hMS z c hcol
    rw [Finset.sum_eq_single u ?_ fun h => absurd (mem_univ _) h]
    · rw [← hcol]
      cases hc : z.1 c
      · rw [hc, Bool.not_false] at hu1
        have e : signedW circleOf p q c z u ≠ 0 :=
          (signedW_ne_zero_iff c z u).2 ⟨hc, hu1, hu2⟩
        have h0 : reverseW circleOf p q c z u = 0 := by
          by_contra h
          rw [(reverseW_ne_zero h).1] at hc
          exact Bool.noConfusion hc
        rw [h0, zero_mul, add_zero, mul_comm, reverseW_mul_signedW hMS e, hu2]
        ring
      · rw [hc, Bool.not_true] at hu1
        have e : signedW circleOf p q c u z ≠ 0 :=
          (signedW_ne_zero_iff c u z).2 ⟨by rw [hu1, Function.update_self],
            by rw [hu1, Function.update_idem, ← hc, Function.update_eq_self], hu2.symm⟩
        have h0 : signedW circleOf p q c z u = 0 := by
          by_contra h
          rw [((signedW_ne_zero_iff c z u).1 h).1] at hc
          exact Bool.noConfusion hc
        rw [h0, zero_mul, zero_add, reverseW_mul_signedW hMS e]
        ring
    · intro y _ hy
      by_contra h
      obtain ⟨a1, a2, -⟩ := hsupp y h
      exact hy (ext_of_col hsurj (a1.trans hu1.symm) (a2.trans hu2.symm))
  · have h2 : sg (col circleOf z (p c)) + sg (col circleOf z (q c)) = 0 := by
      revert hcol
      cases col circleOf z (p c) <;> cases col circleOf z (q c) <;> simp [sg]
    rw [h2]
    refine Finset.sum_eq_zero fun y _ => ?_
    by_contra h
    obtain ⟨a1, a2, -⟩ := hsupp y h
    apply hcol
    cases hc : z.1 c
    · rw [hc, Bool.not_false] at a1
      exact col_eq_of_mergeOrSplit (hMS z.1 y.1 c hc a1) (congrFun a2)
    · rw [hc, Bool.not_true] at a1
      have := col_eq_of_mergeOrSplit (hMS y.1 z.1 c (by rw [a1, Function.update_self])
        (by rw [a1, Function.update_idem, ← hc, Function.update_eq_self]))
        (κ := y.2) (κ' := z.2) fun w => (congrFun a2 w).symm
      rw [← a2]
      exact this

/-- The homotopy identity in the basis of colourings. -/
theorem wMatrix_reverseW (hsurj : ∀ s, Function.Surjective (circleOf s))
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c)) (c : Fin n) :
    wMatrix circleOf p q * reverseW circleOf p q c + reverseW circleOf p q c * wMatrix circleOf p q =
      colourMatrix circleOf (p c) + colourMatrix circleOf (q c) := by
  ext x z
  rw [← signedW_add_reverseW hsurj hMS c x z, Matrix.add_apply, Matrix.mul_apply,
    Matrix.mul_apply, ← Finset.sum_add_distrib]
  simp only [wMatrix, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm, Finset.sum_eq_single c]
  · rfl
  · intro c' _ hc'
    exact signedW_anticomm_reverseW hsurj hMS hc' x z
  · exact fun h => absurd (mem_univ _) h

/-- **The homotopy of a crossing.**  In Lee's cube the reverse edge at `c` anticommutes with the
differential up to the changes of label at the two strands at `c`. -/
theorem reverseLee_homotopy (hsurj : ∀ s, Function.Surjective (circleOf s))
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c)) (c : Fin n) :
    (Matrix.of fun x y => cubeIncidence circleOf p q leeMul leeComul x y) *
        reverseLee circleOf p q c +
      reverseLee circleOf p q c *
        (Matrix.of fun x y => cubeIncidence circleOf p q leeMul leeComul x y) =
      flipMatrix circleOf (p c) + flipMatrix circleOf (q c) := by
  classical
  let Rq := (reverseLee circleOf p q c).map fun z : ℤ => (z : ℚ)
  let Fp := (flipMatrix circleOf (p c)).map fun z : ℤ => (z : ℚ)
  let Fq := (flipMatrix circleOf (q c)).map fun z : ℤ => (z : ℚ)
  have key : (leeMatrix circleOf p q * Rq + Rq * leeMatrix circleOf p q) * charMatrix Circ =
      (Fp + Fq) * charMatrix Circ := by
    rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      leeMatrix_mul_charMatrix circleOf p q hsurj hMS, reverseLee_mul_charMatrix hsurj hMS,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, leeMatrix_mul_charMatrix circleOf p q hsurj hMS,
      reverseLee_mul_charMatrix hsurj hMS, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_add,
      wMatrix_reverseW hsurj hMS, Matrix.mul_add, ← flipMatrix_mul_charMatrix,
      ← flipMatrix_mul_charMatrix]
  have key' := congrArg (· * charInv Circ) key
  simp only [Matrix.mul_assoc, charMatrix_mul_charInv, Matrix.mul_one] at key'
  ext x z
  have h := congrFun (congrFun key' x) z
  simp only [Matrix.add_apply, Matrix.mul_apply, leeMatrix, Rq, Fp, Fq, Matrix.map_apply] at h
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply]
  exact_mod_cast h

/-- The reverse edge lowers the height by one and changes the degree by two. -/
theorem degree_of_reverseLee_ne_zero (hsurj : ∀ s, Function.Surjective (circleOf s))
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c))
    {c : Fin n} {x y : Σ s : Fin n → Bool, Circ s → Bool}
    (h : reverseLee circleOf p q c x y ≠ 0) :
    CubeDegree.height y = CubeDegree.height x - 1 ∧
      (CubeDegree.qDegree y = CubeDegree.qDegree x - 2 ∨
        CubeDegree.qDegree y = CubeDegree.qDegree x + 2) := by
  have h' := right_ne_zero_of_mul h
  unfold reverseEntry at h'
  split_ifs at h' with hs
  swap
  · exact absurd rfl h'
  have hyc : y.1 c = false := by rw [hs.2, Function.update_self]
  have hxy : x.1 = Function.update y.1 c true := by
    rw [hs.2, Function.update_idem, ← hs.1, Function.update_eq_self]
  have hh := CubeDegree.height_of_update hyc hxy
  refine ⟨by omega, ?_⟩
  unfold edgeCoeff at h'
  split_ifs at h' with hoff hPQ
  · -- backwards a circle is split
    have hr := MergeOrSplit.split (Or.symm (hMS y.1 x.1 c hyc hxy)) hPQ
    have hsum := CubeDegree.Refines.sum_label hr (hsurj y.1) (hsurj x.1)
      (fun C => if y.2 C then (-1 : ℤ) else 1) (fun C => if x.2 C then (-1 : ℤ) else 1)
      fun w hw1 hw2 => by
        have hz : circleOf x.1 w ≠ circleOf x.1 (p c) := fun e => by
          rcases (hr.coarse_eq_iff w).1 e with e' | e'
          exacts [hw1 e', hw2 e']
        rw [hoff w hz (hPQ ▸ hz)]
    unfold CubeDegree.qDegree CubeDegree.labelSum
    unfold leeComul at h'
    revert h' hsum
    cases x.2 (circleOf x.1 (p c)) <;> cases y.2 (circleOf y.1 (p c)) <;>
      cases y.2 (circleOf y.1 (q c)) <;> simp <;> intro hsum <;> omega
  · -- backwards two circles are merged
    have hr := MergeOrSplit.merge (Or.symm (hMS y.1 x.1 c hyc hxy)) hPQ
    have hsum := CubeDegree.Refines.sum_label hr (hsurj x.1) (hsurj y.1)
      (fun C => if x.2 C then (-1 : ℤ) else 1) (fun C => if y.2 C then (-1 : ℤ) else 1)
      fun w hw1 hw2 => by rw [hoff w hw1 hw2]
    unfold CubeDegree.qDegree CubeDegree.labelSum
    unfold leeMul at h'
    revert h' hsum
    cases x.2 (circleOf x.1 (p c)) <;> cases x.2 (circleOf x.1 (q c)) <;>
      cases y.2 (circleOf y.1 (p c)) <;> simp <;> intro hsum <;> omega
  · exact absurd rfl h'

end LeeCube

end KhovanovB
