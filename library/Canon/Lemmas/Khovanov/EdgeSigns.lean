/-
The Khovanov differential with other signs on the edges of the cube of smoothings.
-/
import Canon.Lemmas.Khovanov.CubeGauge
import Canon.Lemmas.Khovanov.Incidence

/-!
# Other signs on the edges of the cube of smoothings

The Khovanov differential is the sum of the maps of the edges of the cube of smoothings, the edge
that leaves the state `s` and changes the crossing `c` taken with the sign `KhovanovB.edgeSign s c`.
Let `sgn s c` be any signs on the edges whose two products around every square of the cube are
opposite.  The signs `sgn` differ from the standard ones by signs `η s` of the states
(`KhovanovB.CubeGauge.exists_gauge`), so the sum of the maps of the edges with the signs `sgn` is
the Khovanov differential conjugated by the diagonal map `η`.  Hence, for a planar diagram, it
raises the height by one, keeps the degree and squares to zero.

## Main results

* `KhovanovB.exists_sign_mul_differential`: the conjugation.
* `KhovanovB.edgeSum_mem_bracketPiece`, `KhovanovB.edgeSum_edgeSum`: degrees and square.
* `KhovanovB.signEquiv`: multiplication by signs of the states on the chains of one height and
  degree.
* `KhovanovB.afterSign_mul_self`, `KhovanovB.afterSign_antisymm`: the signs that count the
  crossings with the 1-smoothing after the crossing that changes are such signs.
-/

namespace KhovanovB

open Diagram Function

universe u

section Gauge

variable (R : Type u) [CommRing R] (D : PD)

/-- **Other signs give the conjugate differential.**  Let `sgn` be signs on the edges of the cube
of smoothings whose two products around every square are opposite.  Then there are signs `η s`
of the states such that the sum of the maps of the edges with the signs `sgn`, applied to the
chain `η f`, is `η` times the Khovanov differential of `f`. -/
theorem exists_sign_mul_differential (sgn : D.State → D.Crossing → ℤ)
    (h1 : ∀ s c, sgn s c * sgn s c = 1)
    (hanti : ∀ s c c', c ≠ c' → s c = false → s c' = false →
      sgn s c * sgn (update s c true) c' = -(sgn s c' * sgn (update s c' true) c)) :
    ∃ η : D.State → ℤ, (∀ s, η s * η s = 1) ∧
      ∀ (f : EnhancedState D → R) (y : EnhancedState D),
        Matrix.vecMulLinear (Matrix.of fun x y : EnhancedState D =>
            ((∑ c : D.Crossing, sgn x.state c * edgeIncidence mulCoeff comulCoeff D c x y : ℤ) :
              R)) (fun x => (η x.state : R) * f x) y =
          (η y.state : R) * differential R D f y := by
  obtain ⟨η, hη, hgauge⟩ := CubeGauge.exists_gauge sgn h1 hanti
  refine ⟨η, hη, fun f y => ?_⟩
  have hηR : ∀ s, (η s : R) * (η s : R) = 1 := fun s => by
    rw [← Int.cast_mul, hη s, Int.cast_one]
  have key : ∀ x : EnhancedState D,
      ∑ c : D.Crossing, sgn x.state c * edgeIncidence mulCoeff comulCoeff D c x y =
        η x.state * incidence D x y * η y.state := by
    intro x
    unfold incidence cubeIncidence
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h0 : edgeIncidence mulCoeff comulCoeff D c x y = 0
    · rw [h0, mul_zero, mul_zero, mul_zero, zero_mul]
    · have hc : x.state c = false ∧ y.state = update x.state c true := by
        by_contra hno
        apply h0
        unfold edgeIncidence
        rw [if_neg fun h => hno ⟨h.1, h.2.1⟩]
      rw [hgauge x.state c hc.1, hc.2]
      show _ = η x.state * ((-1) ^ _ * _) * _
      unfold CubeCommutes.edgeSign
      ring
  show ∑ x, (η x.state : R) * f x *
      ((∑ c : D.Crossing, sgn x.state c * edgeIncidence mulCoeff comulCoeff D c x y : ℤ) : R) =
    (η y.state : R) * ∑ x, f x * (incidence D x y : R)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [key x]
  push_cast
  linear_combination (f x * (incidence D x y : R) * (η y.state : R)) * hηR x.state

variable {R D}

/-- With signs whose two products around every square are opposite, the sum of the maps of the
edges is, for signs `η` of the states, the Khovanov differential between two applications of
`η`. -/
theorem exists_edgeSum_eq (sgn : D.State → D.Crossing → ℤ)
    (h1 : ∀ s c, sgn s c * sgn s c = 1)
    (hanti : ∀ s c c', c ≠ c' → s c = false → s c' = false →
      sgn s c * sgn (update s c true) c' = -(sgn s c' * sgn (update s c' true) c)) :
    ∃ η : D.State → ℤ, (∀ s, η s * η s = 1) ∧ ∀ f : EnhancedState D → R,
      Matrix.vecMulLinear (Matrix.of fun x y : EnhancedState D =>
          ((∑ c : D.Crossing, sgn x.state c * edgeIncidence mulCoeff comulCoeff D c x y : ℤ) :
            R)) f =
        fun y => (η y.state : R) * differential R D (fun x => (η x.state : R) * f x) y := by
  obtain ⟨η, hη, h⟩ := exists_sign_mul_differential R D sgn h1 hanti
  refine ⟨η, hη, fun f => funext fun y => ?_⟩
  have hf : f = fun x => (η x.state : R) * ((η x.state : R) * f x) := by
    funext x
    rw [← mul_assoc, ← Int.cast_mul, hη, Int.cast_one, one_mul]
  conv_lhs => rw [hf]
  exact h (fun x => (η x.state : R) * f x) y

/-- For a planar diagram, the sum of the maps of the edges with signs whose two products around
every square are opposite sends the chains of height `i` and degree `j` to chains of height
`i + 1` and degree `j`. -/
theorem edgeSum_mem_bracketPiece (hD : D.IsPlanar) (sgn : D.State → D.Crossing → ℤ)
    (h1 : ∀ s c, sgn s c * sgn s c = 1)
    (hanti : ∀ s c c', c ≠ c' → s c = false → s c' = false →
      sgn s c * sgn (update s c true) c' = -(sgn s c' * sgn (update s c' true) c))
    {f : EnhancedState D → R} {i j : ℤ} (hf : f ∈ bracketPiece R D i j) :
    Matrix.vecMulLinear (Matrix.of fun x y : EnhancedState D =>
        ((∑ c : D.Crossing, sgn x.state c * edgeIncidence mulCoeff comulCoeff D c x y : ℤ) :
          R)) f ∈ bracketPiece R D (i + 1) j := by
  obtain ⟨η, -, h⟩ := exists_edgeSum_eq (R := R) sgn h1 hanti
  rw [h f]
  have hf' : (fun x => (η x.state : R) * f x) ∈ bracketPiece R D i j := fun x hx =>
    hf x fun h0 => hx (by
      show (η x.state : R) * f x = 0
      rw [h0, mul_zero])
  intro y hy
  exact differential_mem_bracketPiece R hD hf' y fun h0 => hy (by
    show (η y.state : R) * differential R D (fun x => (η x.state : R) * f x) y = 0
    rw [h0, mul_zero])

/-- For a planar diagram, the sum of the maps of the edges with signs whose two products around
every square are opposite squares to zero. -/
theorem edgeSum_edgeSum (hD : D.IsPlanar) (sgn : D.State → D.Crossing → ℤ)
    (h1 : ∀ s c, sgn s c * sgn s c = 1)
    (hanti : ∀ s c c', c ≠ c' → s c = false → s c' = false →
      sgn s c * sgn (update s c true) c' = -(sgn s c' * sgn (update s c' true) c))
    (f : EnhancedState D → R) :
    Matrix.vecMulLinear (Matrix.of fun x y : EnhancedState D =>
        ((∑ c : D.Crossing, sgn x.state c * edgeIncidence mulCoeff comulCoeff D c x y : ℤ) : R))
      (Matrix.vecMulLinear (Matrix.of fun x y : EnhancedState D =>
        ((∑ c : D.Crossing, sgn x.state c * edgeIncidence mulCoeff comulCoeff D c x y : ℤ) :
          R)) f) = 0 := by
  obtain ⟨η, hη, h⟩ := exists_edgeSum_eq (R := R) sgn h1 hanti
  rw [h f, h]
  funext y
  have h2 : (fun x : EnhancedState D => (η x.state : R) *
      ((η x.state : R) * differential R D (fun x => (η x.state : R) * f x) x)) =
      differential R D (fun x => (η x.state : R) * f x) := by
    funext x
    rw [← mul_assoc, ← Int.cast_mul, hη, Int.cast_one, one_mul]
  rw [h2]
  have h3 := LinearMap.congr_fun (differential_comp_differential R hD)
    (fun x => (η x.state : R) * f x)
  rw [LinearMap.comp_apply, LinearMap.zero_apply] at h3
  rw [h3, Pi.zero_apply, mul_zero]

/-- Multiplication of the chains of height `i` and degree `j` by signs `η` of the states, an
automorphism of the module of these chains. -/
def signEquiv (η : D.State → ℤ) (hη : ∀ s, η s * η s = 1) (i j : ℤ) :
    ↥(bracketPiece R D i j) ≃ₗ[R] ↥(bracketPiece R D i j) where
  toFun v := ⟨fun x => (η x.state : R) * v.1 x, fun x hx => v.2 x fun h0 => hx (by
    show (η x.state : R) * v.1 x = 0
    rw [h0, mul_zero])⟩
  invFun v := ⟨fun x => (η x.state : R) * v.1 x, fun x hx => v.2 x fun h0 => hx (by
    show (η x.state : R) * v.1 x = 0
    rw [h0, mul_zero])⟩
  map_add' v w := Subtype.ext (funext fun x => mul_add _ _ _)
  map_smul' r v := Subtype.ext (funext fun x => by
    show (η x.state : R) * (r * v.1 x) = r * ((η x.state : R) * v.1 x)
    ring)
  left_inv v := Subtype.ext (funext fun x => by
    show (η x.state : R) * ((η x.state : R) * v.1 x) = v.1 x
    rw [← mul_assoc, ← Int.cast_mul, hη, Int.cast_one, one_mul])
  right_inv v := Subtype.ext (funext fun x => by
    show (η x.state : R) * ((η x.state : R) * v.1 x) = v.1 x
    rw [← mul_assoc, ← Int.cast_mul, hη, Int.cast_one, one_mul])

/-- The automorphism `signEquiv η hη i j` multiplies the value of a chain at an enhanced state `x`
by the sign `η x.state`. -/
theorem signEquiv_apply (η : D.State → ℤ) (hη : ∀ s, η s * η s = 1) (i j : ℤ)
    (v : ↥(bracketPiece R D i j)) (x : EnhancedState D) :
    (signEquiv η hη i j v : EnhancedState D → R) x = (η x.state : R) * v.1 x :=
  rfl

end Gauge

section After

variable {n : ℕ}

/-- Changing a crossing `k` to the 1-smoothing changes the sign that counts the crossings with
the 1-smoothing after `c` exactly when `k` comes after `c`. -/
theorem afterSign_update (s : Fin n → Bool) (k c : Fin n) (hk : s k = false) :
    (-1 : ℤ) ^ (Finset.univ.filter fun i : Fin n => c < i ∧ update s k true i = true).card =
      if c < k then -(-1) ^ (Finset.univ.filter fun i : Fin n => c < i ∧ s i = true).card
      else (-1) ^ (Finset.univ.filter fun i : Fin n => c < i ∧ s i = true).card := by
  by_cases hck : c < k
  · rw [if_pos hck]
    have : (Finset.univ.filter fun i : Fin n => c < i ∧ update s k true i = true) =
        insert k (Finset.univ.filter fun i : Fin n => c < i ∧ s i = true) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hi : i = k
      · subst hi
        simp [hck]
      · simp [hi]
    rw [this, Finset.card_insert_of_notMem (by simp [hk]), pow_succ]
    ring
  · rw [if_neg hck]
    congr 2
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hi : i = k
    · subst hi
      simp [hck, hk]
    · rw [update_of_ne hi]

/-- The sign that counts the crossings with the 1-smoothing after the crossing that changes has
square one. -/
theorem afterSign_mul_self (s : Fin n → Bool) (c : Fin n) :
    (-1 : ℤ) ^ (Finset.univ.filter fun i : Fin n => c < i ∧ s i = true).card *
      (-1) ^ (Finset.univ.filter fun i : Fin n => c < i ∧ s i = true).card = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

/-- Around every square of the cube the two products of the signs that count the crossings with
the 1-smoothing after the crossing that changes are opposite. -/
theorem afterSign_antisymm (s : Fin n → Bool) {c c' : Fin n} (hne : c ≠ c') (hc : s c = false)
    (hc' : s c' = false) :
    (-1 : ℤ) ^ (Finset.univ.filter fun i : Fin n => c < i ∧ s i = true).card *
        (-1) ^ (Finset.univ.filter fun i : Fin n => c' < i ∧ update s c true i = true).card =
      -((-1) ^ (Finset.univ.filter fun i : Fin n => c' < i ∧ s i = true).card *
        (-1) ^ (Finset.univ.filter fun i : Fin n => c < i ∧ update s c' true i = true).card) := by
  rw [afterSign_update s c c' hc, afterSign_update s c' c hc']
  rcases lt_or_gt_of_ne hne with h | h
  · rw [if_neg (not_lt_of_gt h), if_pos h]
    ring
  · rw [if_pos h, if_neg (not_lt_of_gt h)]
    ring

end After

end KhovanovB
