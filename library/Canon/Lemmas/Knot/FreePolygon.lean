/-
A free simple polygon between two flat edges of a surface with connected complement.
-/
import Canon.Lemmas.Knot.FlatEdge

/-!
# A free simple polygon between two flat edges

Let `F` be a closed set of `ℝ³` with path connected complement that is a half-plane near each of
two points `p` and `q`.  `Knot.exists_free_polygon` joins `q` to a point in front of the edge at
`p` by a simple polygon that meets `F` only in `q` and whose segments have directions in
general position with respect to the half-plane at `q`.

The polygon is a *staircase*: its segments are parallel to three fixed vectors.  Any two points
of an open connected set are the ends of a staircase in the set
(`Knot.exists_isStaircase_of_isPreconnected`), and a staircase with the least number of segments
is simple (`Knot.exists_isStaircase_min`), because a staircase that crosses itself, folds back or
has a segment of length zero can be shortened (`Knot.IsStaircase.exists_shorter`).
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- An orthonormal pair of vectors of `ℝ³` is completed by a third unit vector to a frame in
which every vector is expanded. -/
theorem exists_unit_orthogonal {T W : EuclideanSpace ℝ (Fin 3)} (hT : ‖T‖ = 1) (hW : ‖W‖ = 1)
    (hTW : inner ℝ T W = 0) :
    ∃ n : EuclideanSpace ℝ (Fin 3), ‖n‖ = 1 ∧ inner ℝ T n = 0 ∧ inner ℝ W n = 0 ∧
      ∀ v : EuclideanSpace ℝ (Fin 3), v = inner ℝ T v • T + inner ℝ W v • W + inner ℝ n v • n := by
  have hv : Orthonormal ℝ (({0, 1} : Set (Fin 3)).domRestrict ![T, W, 0]) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      simp [Set.domRestrict, hTW, real_inner_comm, hT, hW]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
    (by simp)
  have h0 : b 0 = T := by simpa using hb 0 (by simp)
  have h1 : b 1 = W := by simpa using hb 1 (by simp)
  refine ⟨b 2, b.orthonormal.1 2, ?_, ?_, fun v => ?_⟩
  · rw [← h0]; exact b.orthonormal.2 (by decide)
  · rw [← h1]; exact b.orthonormal.2 (by decide)
  · have := b.sum_repr' v
    rw [Fin.sum_univ_three, h0, h1] at this
    exact this.symm

/-- The directions of a staircase in the frame `T`, `W`, `n`: the real multiples of the three
vectors `T + W + n`, `-T + W + n` and `W - n`. -/
def stairDir (T W n : EuclideanSpace ℝ (Fin 3)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {d | ∃ r : ℝ, d = r • (T + W + n) ∨ d = r • (-T + W + n) ∨ d = r • (W - n)}

/-- The staircase directions are closed under scaling. -/
theorem smul_mem_stairDir {T W n d : EuclideanSpace ℝ (Fin 3)} (hd : d ∈ stairDir T W n) (t : ℝ) :
    t • d ∈ stairDir T W n := by
  obtain ⟨r, h | h | h⟩ := hd
  · exact ⟨t * r, Or.inl (by rw [h, smul_smul])⟩
  · exact ⟨t * r, Or.inr (Or.inl (by rw [h, smul_smul]))⟩
  · exact ⟨t * r, Or.inr (Or.inr (by rw [h, smul_smul]))⟩

/-- The coordinates of a staircase direction in the frame `T`, `W`, `n`. -/
theorem inner_of_mem_stairDir {T W n d : EuclideanSpace ℝ (Fin 3)} (hT : ‖T‖ = 1) (hW : ‖W‖ = 1)
    (hn : ‖n‖ = 1)
    (hTW : inner ℝ T W = 0) (hTn : inner ℝ T n = 0) (hWn : inner ℝ W n = 0)
    (hd : d ∈ stairDir T W n) :
    ∃ r : ℝ, (r = 0 → d = 0) ∧
      ((inner ℝ T d = r ∧ inner ℝ W d = r ∧ inner ℝ n d = r) ∨
      (inner ℝ T d = -r ∧ inner ℝ W d = r ∧ inner ℝ n d = r) ∨
      (inner ℝ T d = 0 ∧ inner ℝ W d = r ∧ inner ℝ n d = -r)) := by
  have hTT : inner ℝ T T = 1 := by rw [real_inner_self_eq_norm_sq, hT]; norm_num
  have hWW : inner ℝ W W = 1 := by rw [real_inner_self_eq_norm_sq, hW]; norm_num
  have hnn : inner ℝ n n = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have hWT : inner ℝ W T = 0 := by rw [real_inner_comm]; exact hTW
  have hnT : inner ℝ n T = 0 := by rw [real_inner_comm]; exact hTn
  have hnW : inner ℝ n W = 0 := by rw [real_inner_comm]; exact hWn
  obtain ⟨r, h | h | h⟩ := hd
  · refine ⟨r, fun h0 => by rw [h, h0, zero_smul], Or.inl ?_⟩
    subst h
    simp only [inner_smul_right, inner_add_right, hTT, hWW, hnn, hTW, hTn, hWn, hWT, hnT, hnW]
    refine ⟨by ring, by ring, by ring⟩
  · refine ⟨r, fun h0 => by rw [h, h0, zero_smul], Or.inr (Or.inl ?_)⟩
    subst h
    simp only [inner_smul_right, inner_add_right, inner_neg_right, hTT, hWW, hnn, hTW, hTn, hWn,
      hWT, hnT, hnW]
    refine ⟨by ring, by ring, by ring⟩
  · refine ⟨r, fun h0 => by rw [h, h0, zero_smul], Or.inr (Or.inr ?_)⟩
    subst h
    simp only [inner_smul_right, inner_sub_right, hWW, hnn, hTW, hTn, hWn, hnW]
    refine ⟨by ring, by ring, by ring⟩

/-- A staircase direction other than zero is not orthogonal to `n`. -/
theorem inner_ne_zero_of_mem_stairDir {T W n d : EuclideanSpace ℝ (Fin 3)} (hT : ‖T‖ = 1)
    (hW : ‖W‖ = 1)
    (hn : ‖n‖ = 1) (hTW : inner ℝ T W = 0) (hTn : inner ℝ T n = 0) (hWn : inner ℝ W n = 0)
    (hd : d ∈ stairDir T W n) (h0 : d ≠ 0) : inner ℝ n d ≠ 0 := by
  obtain ⟨r, hr, h⟩ := inner_of_mem_stairDir hT hW hn hTW hTn hWn hd
  intro h'
  refine h0 (hr ?_)
  rcases h with ⟨-, -, a⟩ | ⟨-, -, a⟩ | ⟨-, -, a⟩ <;> linarith

/-- The vector `-W` is not a combination of two staircase directions. -/
theorem smul_add_smul_ne_neg {T W n d d' : EuclideanSpace ℝ (Fin 3)} (hT : ‖T‖ = 1) (hW : ‖W‖ = 1)
    (hn : ‖n‖ = 1)
    (hTW : inner ℝ T W = 0) (hTn : inner ℝ T n = 0) (hWn : inner ℝ W n = 0)
    (hd : d ∈ stairDir T W n) (hd' : d' ∈ stairDir T W n) (s σ : ℝ) :
    s • d' + σ • d ≠ -W := by
  intro h
  have hWW : inner ℝ W W = 1 := by rw [real_inner_self_eq_norm_sq, hW]; norm_num
  have hnW : inner ℝ n W = 0 := by rw [real_inner_comm]; exact hWn
  have e1 := congrArg (inner ℝ T) h
  have e2 := congrArg (inner ℝ W) h
  have e3 := congrArg (inner ℝ n) h
  simp only [inner_add_right, inner_smul_right, inner_neg_right, hTW, hWW, hnW] at e1 e2 e3
  obtain ⟨r, -, hr⟩ := inner_of_mem_stairDir hT hW hn hTW hTn hWn hd
  obtain ⟨r', -, hr'⟩ := inner_of_mem_stairDir hT hW hn hTW hTn hWn hd'
  rcases hr with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;>
    rcases hr' with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ <;>
    rw [a1, b1] at e1 <;> rw [a2, b2] at e2 <;> rw [a3, b3] at e3 <;> linarith

/-- Every vector is the sum of three staircase directions of comparable length. -/
theorem exists_stairDir_decomp {T W n : EuclideanSpace ℝ (Fin 3)} (hT : ‖T‖ = 1) (hW : ‖W‖ = 1)
    (hn : ‖n‖ = 1)
    (hexp : ∀ v : EuclideanSpace ℝ (Fin 3), v = inner ℝ T v • T + inner ℝ W v • W + inner ℝ n v • n)
        (v : EuclideanSpace ℝ (Fin 3)) :
    ∃ d₁ ∈ stairDir T W n, ∃ d₂ ∈ stairDir T W n, ∃ d₃ ∈ stairDir T W n,
      v = d₁ + d₂ + d₃ ∧ ‖d₁‖ ≤ 3 * ‖v‖ ∧ ‖d₂‖ ≤ 3 * ‖v‖ ∧ ‖d₃‖ ≤ 3 * ‖v‖ := by
  have hα : |inner ℝ T v| ≤ ‖v‖ := by simpa [hT] using abs_real_inner_le_norm T v
  have hβ : |inner ℝ W v| ≤ ‖v‖ := by simpa [hW] using abs_real_inner_le_norm W v
  have hγ : |inner ℝ n v| ≤ ‖v‖ := by simpa [hn] using abs_real_inner_le_norm n v
  obtain ⟨hα1, hα2⟩ := abs_le.1 hα
  obtain ⟨hβ1, hβ2⟩ := abs_le.1 hβ
  obtain ⟨hγ1, hγ2⟩ := abs_le.1 hγ
  have hv0 := norm_nonneg v
  have key : ∀ (c : ℝ) (a : EuclideanSpace ℝ (Fin 3)), |c| ≤ ‖v‖ → ‖a‖ ≤ 3 → ‖c • a‖ ≤ 3 * ‖v‖ := by
    intro c a hc ha
    rw [norm_smul, Real.norm_eq_abs]
    nlinarith [abs_nonneg c, norm_nonneg a]
  have n1 : ‖T + W + n‖ ≤ 3 := by
    refine (norm_add_le _ _).trans ?_
    have := norm_add_le T W
    linarith
  have n2 : ‖-T + W + n‖ ≤ 3 := by
    refine (norm_add_le _ _).trans ?_
    have := norm_add_le (-T) W
    rw [norm_neg] at this
    linarith
  have n3 : ‖W - n‖ ≤ 3 := by
    have := norm_sub_le W n
    linarith
  refine ⟨((2 * inner ℝ T v + inner ℝ W v + inner ℝ n v) / 4) • (T + W + n), ⟨_, Or.inl rfl⟩,
    ((inner ℝ W v + inner ℝ n v - 2 * inner ℝ T v) / 4) • (-T + W + n), ⟨_, Or.inr (Or.inl rfl)⟩,
    ((inner ℝ W v - inner ℝ n v) / 2) • (W - n), ⟨_, Or.inr (Or.inr rfl)⟩, ?_,
    key _ _ (abs_le.2 ⟨by linarith, by linarith⟩) n1,
    key _ _ (abs_le.2 ⟨by linarith, by linarith⟩) n2,
    key _ _ (abs_le.2 ⟨by linarith, by linarith⟩) n3⟩
  conv_lhs => rw [hexp v]
  module

/-- A step of a staircase with directions `D` in the region `G`: the vector from `A` to `B` is
in `D` and the segment from `A` to `B` is in `G`. -/
def IsStairStep (D G : Set (EuclideanSpace ℝ (Fin 3))) (A B : EuclideanSpace ℝ (Fin 3)) : Prop :=
  B - A ∈ D ∧ segment ℝ A B ⊆ G

/-- A staircase with directions `D` in the region `G`: the polygon with the vertices
`P 0, …, P M`, each of whose segments is a step. -/
def IsStaircase (D G : Set (EuclideanSpace ℝ (Fin 3))) (P : ℕ → EuclideanSpace ℝ (Fin 3)) (M : ℕ) :
    Prop :=
  ∀ k < M, IsStairStep D G (P k) (P (k + 1))

variable {D G : Set (EuclideanSpace ℝ (Fin 3))}

/-- The first part of a step is a step. -/
theorem IsStairStep.left (hD : ∀ d ∈ D, ∀ t : ℝ, t • d ∈ D) {A B x : EuclideanSpace ℝ (Fin 3)}
    (h : IsStairStep D G A B) (hx : x ∈ segment ℝ A B) : IsStairStep D G A x := by
  refine ⟨?_, ((convex_segment A B).segment_subset (left_mem_segment ℝ A B) hx).trans h.2⟩
  rw [segment_eq_image'] at hx
  obtain ⟨θ, -, rfl⟩ := hx
  simpa using hD _ h.1 θ

/-- The last part of a step is a step. -/
theorem IsStairStep.right (hD : ∀ d ∈ D, ∀ t : ℝ, t • d ∈ D) {A B x : EuclideanSpace ℝ (Fin 3)}
    (h : IsStairStep D G A B) (hx : x ∈ segment ℝ A B) : IsStairStep D G x B := by
  refine ⟨?_, ((convex_segment A B).segment_subset hx (right_mem_segment ℝ A B)).trans h.2⟩
  rw [segment_eq_image'] at hx
  obtain ⟨θ, -, rfl⟩ := hx
  have : B - (A + θ • (B - A)) = (1 - θ) • (B - A) := by module
  rw [this]
  exact hD _ h.1 _

/-- Two steps that fold back onto each other can be replaced by one step. -/
theorem IsStairStep.of_fold (hD : ∀ d ∈ D, ∀ t : ℝ, t • d ∈ D) {A B C x : EuclideanSpace ℝ (Fin 3)}
    (h1 : IsStairStep D G A B) (h2 : IsStairStep D G B C) (hx1 : x ∈ segment ℝ A B)
    (hx2 : x ∈ segment ℝ B C) (hxB : x ≠ B) : IsStairStep D G A C := by
  rw [segment_symm, segment_eq_image'] at hx1
  rw [segment_eq_image'] at hx2
  obtain ⟨s, ⟨hs0, hs1⟩, e1⟩ := hx1
  obtain ⟨θ, ⟨hθ0, hθ1⟩, e2⟩ := hx2
  simp only at e1 e2
  have hs : 0 < s := by
    rcases hs0.lt_or_eq with h | h
    · exact h
    · exact absurd (by rw [← e1, ← h]; simp) hxB
  have hθ : 0 < θ := by
    rcases hθ0.lt_or_eq with h | h
    · exact h
    · exact absurd (by rw [← e2, ← h]; simp) hxB
  have e : s • (A - B) = θ • (C - B) := by
    have : B + s • (A - B) = B + θ • (C - B) := by rw [e1, e2]
    exact add_left_cancel this
  rcases le_or_gt θ s with hle | hlt
  · -- `A` is on the segment from `B` to `C`
    refine h2.right hD ?_
    rw [segment_eq_image']
    refine ⟨θ / s, ⟨by positivity, (div_le_one hs).2 hle⟩, ?_⟩
    have : A - B = (θ / s) • (C - B) := by
      rw [div_eq_inv_mul, ← smul_smul, ← e, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
    simp only
    rw [← this]; abel
  · -- `C` is on the segment from `B` to `A`
    refine h1.left hD ?_
    rw [segment_symm, segment_eq_image']
    refine ⟨s / θ, ⟨by positivity, (div_le_one hθ).2 hlt.le⟩, ?_⟩
    have : C - B = (s / θ) • (A - B) := by
      rw [div_eq_inv_mul, ← smul_smul, e, smul_smul, inv_mul_cancel₀ hθ.ne', one_smul]
    simp only
    rw [← this]; abel

/-- A staircase is shortened by replacing the vertices after the `k`-th and before the `l`-th
one by a single point `x`, when `k + 3 ≤ l`; the part from the `l`-th vertex on may be empty,
when `x` is in the set `S` where the staircase ends. -/
theorem IsStaircase.exists_shorter {P : ℕ → EuclideanSpace ℝ (Fin 3)} {M : ℕ}
    (h : IsStaircase D G P M)
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : P M ∈ S) {k l : ℕ} {x : EuclideanSpace ℝ (Fin 3)}
        (hk : k < M) (hkl : k + 3 ≤ l)
    (hl : l ≤ M + 1) (h1 : IsStairStep D G (P k) x) (h2 : l ≤ M → IsStairStep D G x (P l))
    (h3 : M < l → x ∈ S) :
    ∃ (P' : ℕ → EuclideanSpace ℝ (Fin 3)) (M' : ℕ), M' < M ∧ P' 0 = P 0 ∧ P' M' ∈ S ∧ IsStaircase D
        G P' M' := by
  refine ⟨fun j => if j ≤ k then P j else if j = k + 1 then x else P (j + l - (k + 2)),
    k + 2 + M - l, by omega, by simp, ?_, fun j hj => ?_⟩
  · rcases Nat.lt_or_ge M l with hlt | hge
    · have e : k + 2 + M - l = k + 1 := by omega
      rw [e]
      simpa using h3 hlt
    · have e1 : ¬ (k + 2 + M - l ≤ k) := by omega
      have e2 : ¬ (k + 2 + M - l = k + 1) := by omega
      have e3 : k + 2 + M - l + l - (k + 2) = M := by omega
      simp only [e1, e2, if_false, e3]
      exact hS
  · rcases Nat.lt_trichotomy j k with hjk | rfl | hjk
    · have e1 : j ≤ k := by omega
      have e2 : j + 1 ≤ k := by omega
      simp only [e1, e2, if_true]
      exact h j (by omega)
    · have e2 : ¬ (j + 1 ≤ j) := by omega
      simp only [le_refl, e2, if_true, if_false]
      exact h1
    · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hjk) with rfl | hjk'
      · have e1 : ¬ (k + 1 ≤ k) := by omega
        have e2 : ¬ (k + 1 + 1 ≤ k) := by omega
        have e3 : ¬ (k + 1 + 1 = k + 1) := by omega
        have e4 : k + 1 + 1 + l - (k + 2) = l := by omega
        simp only [e1, e2, e3, if_true, if_false, e4]
        exact h2 (by omega)
      · have e1 : ¬ (j ≤ k) := by omega
        have e2 : ¬ (j + 1 ≤ k) := by omega
        have e3 : ¬ (j = k + 1) := by omega
        have e4 : ¬ (j + 1 = k + 1) := by omega
        have e5 : j + 1 + l - (k + 2) = j + l - (k + 2) + 1 := by omega
        simp only [e1, e2, e3, e4, if_false, e5]
        exact h _ (by omega)

/-- Two staircases, the second of which starts where the first ends, are put together. -/
theorem IsStaircase.append {P P' : ℕ → EuclideanSpace ℝ (Fin 3)} {M M' : ℕ}
    (h : IsStaircase D G P M)
    (h' : IsStaircase D G P' M') (he : P M = P' 0) :
    ∃ P'' : ℕ → EuclideanSpace ℝ (Fin 3), P'' 0 = P 0 ∧ P'' (M + M') = P' M' ∧ IsStaircase D G P''
        (M + M') := by
  refine ⟨fun j => if j ≤ M then P j else P' (j - M), by simp, ?_, fun j hj => ?_⟩
  · rcases Nat.eq_zero_or_pos M' with rfl | hpos
    · simp [he]
    · have e1 : ¬ (M + M' ≤ M) := by omega
      have e2 : M + M' - M = M' := by omega
      simp only [e1, if_false, e2]
  · rcases Nat.lt_or_ge j M with hjM | hjM
    · have e1 : j ≤ M := by omega
      have e2 : j + 1 ≤ M := by omega
      simp only [e1, e2, if_true]
      exact h j hjM
    · have e2 : ¬ (j + 1 ≤ M) := by omega
      have e3 : j + 1 - M = j - M + 1 := by omega
      have e4 : (if j ≤ M then P j else P' (j - M)) = P' (j - M) := by
        split_ifs with hle
        · have : j = M := by omega
          subst this
          simpa using he
        · rfl
      simp only [e2, if_false, e3, e4]
      exact h' _ (by omega)

/-- A step is a staircase with one segment. -/
theorem IsStairStep.isStaircase {A B : EuclideanSpace ℝ (Fin 3)} (h : IsStairStep D G A B) :
    IsStaircase D G (fun j => if j = 0 then A else B) 1 := by
  intro k hk
  have : k = 0 := by omega
  subst this
  simpa using h

/-- In an open connected set any two points are the ends of a staircase in the set, when every
vector is the sum of three directions of comparable length. -/
theorem exists_isStaircase_of_isPreconnected
    (hD : ∀ v : EuclideanSpace ℝ (Fin 3), ∃ d₁ ∈ D, ∃ d₂ ∈ D, ∃ d₃ ∈ D,
      v = d₁ + d₂ + d₃ ∧ ‖d₁‖ ≤ 3 * ‖v‖ ∧ ‖d₂‖ ≤ 3 * ‖v‖ ∧ ‖d₃‖ ≤ 3 * ‖v‖)
    (hG : IsOpen G) (hc : IsPreconnected G) {A B : EuclideanSpace ℝ (Fin 3)} (hA : A ∈ G)
        (hB : B ∈ G) :
    ∃ (P : ℕ → EuclideanSpace ℝ (Fin 3)) (M : ℕ), P 0 = A ∧ P M = B ∧ IsStaircase D G P M := by
  -- one step
  have hone : ∀ {A B : EuclideanSpace ℝ (Fin 3)}, IsStairStep D G A B →
      ∃ (P : ℕ → EuclideanSpace ℝ (Fin 3)) (M : ℕ), P 0 = A ∧ P M = B ∧ IsStaircase D G P M := fun h
          =>
    ⟨_, 1, by simp, by simp, h.isStaircase⟩
  -- transitivity
  have htrans : ∀ x y z : EuclideanSpace ℝ (Fin 3),
      (∃ (P : ℕ → EuclideanSpace ℝ (Fin 3)) (M : ℕ), P 0 = x ∧ P M = y ∧ IsStaircase D G P M) →
      (∃ (P : ℕ → EuclideanSpace ℝ (Fin 3)) (M : ℕ), P 0 = y ∧ P M = z ∧ IsStaircase D G P M) →
      ∃ (P : ℕ → EuclideanSpace ℝ (Fin 3)) (M : ℕ), P 0 = x ∧ P M = z ∧ IsStaircase D G P M := by
    rintro x y z ⟨P, M, h0, hM, hP⟩ ⟨P', M', h0', hM', hP'⟩
    obtain ⟨P'', e0, eM, hP''⟩ := hP.append hP' (hM.trans h0'.symm)
    exact ⟨P'', M + M', e0.trans h0, eM.trans hM', hP''⟩
  -- three steps in a ball
  have hloc : ∀ (c : EuclideanSpace ℝ (Fin 3)) (ε : ℝ), ball c ε ⊆ G → ∀ y ∈ ball c (ε / 13), ∀ z ∈
      ball c (ε / 13),
      ∃ (P : ℕ → EuclideanSpace ℝ (Fin 3)) (M : ℕ), P 0 = y ∧ P M = z ∧ IsStaircase D G P M := by
    intro c ε hε y hy z hz
    obtain ⟨d₁, hd₁, d₂, hd₂, d₃, hd₃, e, n₁, n₂, n₃⟩ := hD (z - y)
    rw [mem_ball, dist_eq_norm] at hy hz
    have hε0 : 0 < ε := by linarith [norm_nonneg (y - c)]
    have hzy : ‖z - y‖ < 2 * (ε / 13) := by
      have : z - y = (z - c) - (y - c) := by abel
      rw [this]
      exact (norm_sub_le _ _).trans_lt (by linarith)
    have m0 : y ∈ ball c ε := by rw [mem_ball, dist_eq_norm]; linarith [norm_nonneg (y - c)]
    have m1 : y + d₁ ∈ ball c ε := by
      rw [mem_ball, dist_eq_norm]
      have : y + d₁ - c = (y - c) + d₁ := by abel
      rw [this]
      exact (norm_add_le _ _).trans_lt (by linarith)
    have m2 : y + d₁ + d₂ ∈ ball c ε := by
      rw [mem_ball, dist_eq_norm]
      have : y + d₁ + d₂ - c = (y - c) + d₁ + d₂ := by abel
      rw [this]
      exact (norm_add_le _ _).trans_lt
        (by linarith [norm_add_le (y - c) d₁])
    have m3 : z ∈ ball c ε := by rw [mem_ball, dist_eq_norm]; linarith [norm_nonneg (z - c)]
    have ez : z = y + d₁ + d₂ + d₃ := by
      have : z = y + (z - y) := by abel
      rw [this, e]; abel
    refine htrans y (y + d₁) z (hone ⟨by simpa using hd₁,
      ((convex_ball c ε).segment_subset m0 m1).trans hε⟩) ?_
    refine htrans (y + d₁) (y + d₁ + d₂) z (hone ⟨by simpa using hd₂,
      ((convex_ball c ε).segment_subset m1 m2).trans hε⟩) ?_
    refine hone ⟨?_, ((convex_ball c ε).segment_subset m2 m3).trans hε⟩
    rw [ez]
    simpa using hd₃
  refine hc.induction₂'
      (fun x y => ∃ (P : ℕ → EuclideanSpace ℝ (Fin 3)) (M : ℕ), P 0 = x ∧ P M = y ∧
    IsStaircase D G P M) (fun x hx => ?_) (fun x y z _ _ _ h1 h2 => htrans x y z h1 h2) hA hB
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hG x hx
  have hmem : ball x (ε / 13) ∈ nhdsWithin x G :=
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (by positivity))
  filter_upwards [hmem] with y hy
  exact ⟨hloc x ε hball x (mem_ball_self (by positivity)) y hy,
    hloc x ε hball y hy x (mem_ball_self (by positivity))⟩

/-- A staircase in a region is a staircase in every larger region. -/
theorem IsStaircase.mono {G' : Set (EuclideanSpace ℝ (Fin 3))} {P : ℕ → EuclideanSpace ℝ (Fin 3)}
    {M : ℕ} (h : IsStaircase D G P M)
    (hG : G ⊆ G') : IsStaircase D G' P M :=
  fun k hk => ⟨(h k hk).1, (h k hk).2.trans hG⟩

/-- A shortest staircase from the point `q` to the set `S` is simple, has no segment of length
zero, and meets `S` only in its last segment. -/
theorem exists_isStaircase_min (hD : ∀ d ∈ D, ∀ t : ℝ, t • d ∈ D)
    {S : Set (EuclideanSpace ℝ (Fin 3))} {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∉ S) (hne : ∃ (M : ℕ) (P : ℕ → EuclideanSpace ℝ (Fin 3)), P 0 = q ∧ P M ∈ S ∧
        IsStaircase D G P M) :
    ∃ (P : ℕ → EuclideanSpace ℝ (Fin 3)) (M : ℕ), P 0 = q ∧ P M ∈ S ∧ IsStaircase D G P M ∧
      (∀ k l, k < l → l < M → ∀ x ∈ segment ℝ (P k) (P (k + 1)),
        x ∈ segment ℝ (P l) (P (l + 1)) → l = k + 1 ∧ x = P l) ∧
      (∀ k < M, P (k + 1) ≠ P k) ∧
      ∀ k, k + 2 ≤ M → ∀ x ∈ segment ℝ (P k) (P (k + 1)), x ∉ S := by
  classical
  obtain ⟨P, h0, hS, hP⟩ := Nat.find_spec hne
  have hmin : ∀ (P' : ℕ → EuclideanSpace ℝ (Fin 3)) (M' : ℕ), M' < Nat.find hne → P' 0 = P 0 → P' M'
      ∈ S →
      IsStaircase D G P' M' → False := fun P' M' hlt e0 eS hst =>
    Nat.find_min hne hlt ⟨P', e0.trans h0, eS, hst⟩
  generalize Nat.find hne = M at hS hP hmin
  -- the step over a vertex `k + 1` whose two segments can be replaced by one
  have hskip : ∀ k, k + 2 ≤ M → IsStairStep D G (P k) (P (k + 2)) → False := by
    intro k hk hstep
    obtain ⟨P', M', hlt, e0, eS, hst⟩ := hP.exists_shorter hS (k := k) (l := k + 3)
      (x := P (k + 2)) (by omega) le_rfl (by omega) hstep (fun h => hP (k + 2) (by omega))
      (fun h => by
        have : M = k + 2 := by omega
        rw [← this]; exact hS)
    exact hmin P' M' hlt e0 eS hst
  refine ⟨P, M, h0, hS, hP, ?_, ?_, ?_⟩
  · intro k l hkl hlM x hx1 hx2
    by_cases h2 : k + 2 ≤ l
    · obtain ⟨P', M', hlt, e0, eS, hst⟩ := hP.exists_shorter hS (k := k) (l := l + 1) (x := x)
        (by omega) (by omega) (by omega) ((hP k (by omega)).left hD hx1)
        (fun _ => (hP l hlM).right hD hx2) (fun h => absurd h (by omega))
      exact absurd (hmin P' M' hlt e0 eS hst) id
    · have hl : l = k + 1 := by omega
      subst hl
      refine ⟨rfl, ?_⟩
      by_contra hne'
      exact hskip k (by omega)
        ((hP k (by omega)).of_fold hD (hP (k + 1) hlM) hx1 hx2 hne')
  · intro k hk hk0
    by_cases h2 : k + 2 ≤ M
    · refine hskip k h2 ?_
      have := hP (k + 1) (by omega)
      rwa [hk0] at this
    · have hM : M = k + 1 := by omega
      subst hM
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · rw [hk0, h0] at hS
        exact hq hS
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        obtain ⟨P', M', hlt, e0, eS, hst⟩ := hP.exists_shorter hS (k := k') (l := k' + 3)
          (x := P (k' + 1)) (by omega) le_rfl (by omega) (hP k' (by omega))
          (fun h => absurd h (by omega)) (fun _ => by rw [← hk0]; exact hS)
        exact hmin P' M' hlt e0 eS hst
  · intro k hk x hx hxS
    obtain ⟨P', M', hlt, e0, eS, hst⟩ := hP.exists_shorter hS (k := k) (l := M + 1) (x := x)
      (by omega) (by omega) le_rfl ((hP k (by omega)).left hD hx)
      (fun h => absurd h (by omega)) (fun _ => hxS)
    exact hmin P' M' hlt e0 eS hst

/-- **A free simple polygon.**  Let `F` be a closed set with path connected complement that is,
near `p`, the half-plane through `p` with edge direction `T` and inward direction `W`, and near
`q` the half-plane through `q` with edge direction `T` and inward direction `-W`, and lies in a
ball about `q` on one side of a plane through `q`.  Then there is a polygon
`V 0 = q, V 1, …, V N = p - y₀ W, V (N + 1) = p - (lam / 4) W` that meets `F` only in `q`, is
simple, has no segment direction in the half-plane spanned by `T` and `-W`, has no two
consecutive directions with `-W` in their cone, and stays out of the ball of radius `lam` about
`p` before its last segment. -/
theorem exists_free_polygon {F : Set (EuclideanSpace ℝ (Fin 3))} (hF : IsClosed F)
    (hconn : IsPathConnected Fᶜ)
    {p q T W m : EuclideanSpace ℝ (Fin 3)} {ρ₁ ρ₂ R₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
        (hR : ρ₂ ≤ R₂)
    (hT : ‖T‖ = 1) (hW : ‖W‖ = 1) (hTW : inner ℝ T W = 0) (hm : ‖m‖ = 1)
    (h1 : F ∩ ball p ρ₁ = halfPlane p T W ∩ ball p ρ₁)
    (h2 : F ∩ ball q ρ₂ = halfPlane q T (-W) ∩ ball q ρ₂)
    (h2' : F ∩ ball q R₂ ⊆ {x | 0 ≤ inner ℝ m (x - q)})
    (hpq : ρ₁ + R₂ ≤ dist p q) :
    ∃ (N : ℕ) (V : ℕ → EuclideanSpace ℝ (Fin 3)) (lam y₀ : ℝ), 0 < lam ∧ lam < y₀ ∧ y₀ < ρ₁ ∧ V 0 =
        q ∧
      V N = p - y₀ • W ∧ V (N + 1) = p - (lam / 4) • W ∧
      (∀ k ≤ N, ∀ x ∈ segment ℝ (V k) (V (k + 1)), x ∈ F → x = V 0) ∧
      (∀ k l, k < l → l ≤ N → ∀ x ∈ segment ℝ (V k) (V (k + 1)),
        x ∈ segment ℝ (V l) (V (l + 1)) → l = k + 1 ∧ x = V l) ∧
      (∀ k ≤ N, V (k + 1) - V k ∉ halfPlane 0 T (-W)) ∧
      (∀ k < N, ∀ s σ : ℝ, 0 ≤ s → 0 ≤ σ →
        s • (V (k + 2) - V (k + 1)) + σ • (V (k + 1) - V k) ≠ -W) ∧
      ∀ k < N, ∀ x ∈ segment ℝ (V k) (V (k + 1)), x ∉ closedBall p lam := by
  obtain ⟨n, hn, hTn, hWn, hexp⟩ := exists_unit_orthogonal hT hW hTW
  have hWW : inner ℝ W W = 1 := by rw [real_inner_self_eq_norm_sq, hW]; norm_num
  have hWT : inner ℝ W T = 0 := by rw [real_inner_comm]; exact hTW
  have hnT : inner ℝ n T = 0 := by rw [real_inner_comm]; exact hTn
  have hnW : inner ℝ n W = 0 := by rw [real_inner_comm]; exact hWn
  have hDs : ∀ d ∈ stairDir T W n, ∀ t : ℝ, t • d ∈ stairDir T W n :=
    fun d hd t => smul_mem_stairDir hd t
  -- the ray in front of the first edge is free
  have hray : ∀ y : ℝ, 0 < y → y < ρ₁ → p - y • W ∉ F := by
    intro y hy hyρ hmem
    have hb : p - y • W ∈ ball p ρ₁ := by
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hW, mul_one,
        Real.norm_eq_abs, abs_of_pos hy]
      exact hyρ
    have hh : p - y • W ∈ halfPlane p T W ∩ ball p ρ₁ := by rw [← h1]; exact ⟨hmem, hb⟩
    obtain ⟨⟨a, b, ha, e⟩, -⟩ := hh
    have e' : (a + y) • W + b • T = 0 := by
      have : (a + y) • W + b • T = (p + a • W + b • T) - (p - y • W) := by module
      rw [this, ← e, sub_self]
    have e'' := congrArg (inner ℝ W) e'
    simp only [inner_add_right, inner_smul_right, hWW, hWT, inner_zero_right] at e''
    linarith
  have hqF : q ∈ F := by
    have : q ∈ halfPlane q T (-W) ∩ ball q ρ₂ := ⟨⟨0, 0, le_rfl, by simp⟩, mem_ball_self hρ₂⟩
    rw [← h2] at this
    exact this.1
  have hpF : p ∈ F := by
    have : p ∈ halfPlane p T W ∩ ball p ρ₁ := ⟨⟨0, 0, le_rfl, by simp⟩, mem_ball_self hρ₁⟩
    rw [← h1] at this
    exact this.1
  have hpq' : p ≠ q := by
    intro h
    rw [h, dist_self] at hpq
    linarith
  -- the end set: the first half of the ray
  have hqS : q ∉ {x : EuclideanSpace ℝ (Fin 3) | ∃ y : ℝ, 0 < y ∧ y ≤ ρ₁ / 2 ∧ x = p - y • W} := by
    rintro ⟨y, hy, hy', e⟩
    exact hray y hy (by linarith) (e ▸ hqF)
  -- a first step from `q`, to the side where the surface is not
  obtain ⟨d, hdD, hdR, hdm⟩ : ∃ d ∈ stairDir T W n, ‖d‖ < R₂ ∧ inner ℝ m d < 0 := by
    obtain ⟨d₁, hd₁, d₂, hd₂, d₃, hd₃, e, -, -, -⟩ := exists_stairDir_decomp hT hW hn hexp (-m)
    have hsum : inner ℝ m d₁ + inner ℝ m d₂ + inner ℝ m d₃ = -1 := by
      have := congrArg (inner ℝ m) e
      rw [inner_neg_right, real_inner_self_eq_norm_sq, hm, inner_add_right,
        inner_add_right] at this
      linarith
    have hscale : ∀ d' ∈ stairDir T W n, inner ℝ m d' < 0 →
        ∃ d ∈ stairDir T W n, ‖d‖ < R₂ ∧ inner ℝ m d < 0 := by
      intro d' hd' hneg
      have hR0 : 0 < R₂ := lt_of_lt_of_le hρ₂ hR
      have hc : 0 < R₂ / (2 * (‖d'‖ + 1)) := by positivity
      refine ⟨(R₂ / (2 * (‖d'‖ + 1))) • d', smul_mem_stairDir hd' _, ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, div_mul_eq_mul_div, div_lt_iff₀
          (by positivity)]
        nlinarith [norm_nonneg d']
      · rw [inner_smul_right]
        exact mul_neg_of_pos_of_neg hc hneg
    by_cases c1 : inner ℝ m d₁ < 0
    · exact hscale d₁ hd₁ c1
    by_cases c2 : inner ℝ m d₂ < 0
    · exact hscale d₂ hd₂ c2
    exact hscale d₃ hd₃ (by linarith)
  have hstep : IsStairStep (stairDir T W n) (Fᶜ ∪ {q}) q (q + d) := by
    refine ⟨by simpa using hdD, ?_⟩
    rw [segment_eq_image']
    rintro x ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    simp only [add_sub_cancel_left]
    rcases hθ0.lt_or_eq with hθ | hθ
    · refine Or.inl fun hxF => ?_
      have hb : q + θ • d ∈ ball q R₂ := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos hθ]
        nlinarith [norm_nonneg d]
      have := h2' ⟨hxF, hb⟩
      simp only [Set.mem_ofPred_eq, add_sub_cancel_left, inner_smul_right] at this
      nlinarith
    · refine Or.inr ?_
      rw [← hθ]; simp
  -- a staircase from `q` to the ray
  have hne : ∃ (M : ℕ) (P : ℕ → EuclideanSpace ℝ (Fin 3)), P 0 = q ∧
      P M ∈ {x : EuclideanSpace ℝ (Fin 3) | ∃ y : ℝ, 0 < y ∧ y ≤ ρ₁ / 2 ∧ x = p - y • W} ∧
      IsStaircase (stairDir T W n) (Fᶜ ∪ {q}) P M := by
    have hA : q + d ∈ Fᶜ := by
      intro hxF
      have hb : q + d ∈ ball q R₂ := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hdR
      have := h2' ⟨hxF, hb⟩
      simp only [Set.mem_ofPred_eq, add_sub_cancel_left] at this
      linarith
    have hB : p - (ρ₁ / 2) • W ∈ Fᶜ := hray _ (by linarith) (by linarith)
    obtain ⟨P', M', e0, eM, hP'⟩ := exists_isStaircase_of_isPreconnected
      (exists_stairDir_decomp hT hW hn hexp) hF.isOpen_compl
      hconn.isConnected.isPreconnected hA hB
    obtain ⟨P'', e0'', eM'', hP''⟩ := hstep.isStaircase.append
      (hP'.mono subset_union_left) (by simpa using e0.symm)
    exact ⟨1 + M', P'', by simpa using e0'', ⟨ρ₁ / 2, by linarith, le_rfl, eM''.trans eM⟩, hP''⟩
  obtain ⟨P, M, h0, ⟨y₀, hy₀, hy₀', ePM⟩, hP, hsimple, hnz, hhit⟩ :=
    exists_isStaircase_min hDs hqS hne
  have hM1 : 1 ≤ M := by
    rcases Nat.eq_zero_or_pos M with rfl | h
    · rw [h0] at ePM
      exact absurd ⟨y₀, hy₀, hy₀', ePM⟩ hqS
    · exact h
  -- the staircase stays away from `p`
  have hpK : p ∉ ⋃ k ∈ Finset.range M, segment ℝ (P k) (P (k + 1)) := by
    simp only [mem_iUnion, Finset.mem_range, not_exists]
    intro k hk hp
    rcases (hP k hk).2 hp with h | h
    · exact h hpF
    · exact hpq' h
  have hKc : IsClosed (⋃ k ∈ Finset.range M, segment ℝ (P k) (P (k + 1))) :=
    (Finset.isCompact_biUnion _ fun k _ => by
      rw [segment_eq_image']
      exact isCompact_Icc.image (continuous_const.add (continuous_id.smul continuous_const))
      ).isClosed
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hKc.isOpen_compl p hpK
  have hlam0 : 0 < min (ε / 2) (y₀ / 2) := lt_min (by positivity) (by positivity)
  have hlamε : min (ε / 2) (y₀ / 2) < ε := (min_le_left _ _).trans_lt (by linarith)
  have hlamy : min (ε / 2) (y₀ / 2) < y₀ := (min_le_right _ _).trans_lt (by linarith)
  generalize min (ε / 2) (y₀ / 2) = lam at hlam0 hlamε hlamy
  -- the last segment
  have hlast : ∀ x ∈ segment ℝ (p - y₀ • W) (p - (lam / 4) • W),
      ∃ y : ℝ, lam / 4 ≤ y ∧ y ≤ y₀ ∧ x = p - y • W := by
    intro x hx
    rw [segment_eq_image'] at hx
    obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hx
    refine ⟨y₀ - θ * (y₀ - lam / 4), by nlinarith, by nlinarith, ?_⟩
    simp only
    module
  have hVle : ∀ k ≤ M, (fun k => if k ≤ M then P k else p - (lam / 4) • W) k = P k :=
    fun k hk => if_pos hk
  have hVM : (fun k => if k ≤ M then P k else p - (lam / 4) • W) (M + 1) =
      p - (lam / 4) • W := if_neg (by omega)
  have hplane : ∀ v ∈ halfPlane (0 : EuclideanSpace ℝ (Fin 3)) T (-W), inner ℝ n v = 0 ∧ inner ℝ W v
      ≤ 0 := by
    rintro v ⟨a, b, ha, rfl⟩
    simp only [zero_add, inner_add_right, inner_smul_right, inner_neg_right, hnW, hnT, hWW, hWT]
    constructor
    · ring
    · linarith
  refine ⟨M, fun k => if k ≤ M then P k else p - (lam / 4) • W, lam, y₀, hlam0, hlamy,
    by linarith, (hVle 0 (by omega)).trans h0, (hVle M le_rfl).trans ePM, hVM, ?_, ?_, ?_, ?_, ?_⟩
  · -- the polygon meets the surface only in `q`
    intro k hk x hx hxF
    rw [hVle 0 (by omega), h0]
    rcases Nat.lt_or_ge k M with hkM | hkM
    · rw [hVle k hk, hVle (k + 1) (by omega)] at hx
      rcases (hP k hkM).2 hx with h | h
      · exact absurd hxF h
      · exact h
    · have : k = M := by omega
      subst this
      rw [hVle k le_rfl, hVM, ePM] at hx
      obtain ⟨y, hy1, hy2, rfl⟩ := hlast x hx
      exact absurd hxF (hray y (by linarith) (by linarith))
  · -- the polygon is simple
    intro k l hkl hlM x hx1 hx2
    rw [hVle k (by omega), hVle (k + 1) (by omega)] at hx1
    rw [hVle l hlM]
    rcases Nat.lt_or_ge l M with hl | hl
    · rw [hVle l hlM, hVle (l + 1) (by omega)] at hx2
      exact hsimple k l hkl hl x hx1 hx2
    · have : l = M := by omega
      subst this
      rw [hVle l le_rfl, hVM, ePM] at hx2
      obtain ⟨y, hy1, hy2, rfl⟩ := hlast x hx2
      by_cases hk2 : k + 2 ≤ l
      · exact absurd ⟨y, by linarith, by linarith, rfl⟩ (hhit k hk2 _ hx1)
      · have hk1 : l = k + 1 := by omega
        refine ⟨hk1, ?_⟩
        by_contra hxne
        have hd := ((hP k (by omega)).right hDs hx1).1
        rw [← hk1] at hd
        rw [ePM] at hd hxne
        have hyy : y₀ - y ≠ 0 := by
          intro h
          have : y = y₀ := by linarith
          exact hxne (by rw [this])
        have e : p - y₀ • W - (p - y • W) = (y - y₀) • W := by module
        rw [e] at hd
        refine smul_add_smul_ne_neg hT hW hn hTW hTn hWn hd hd (y₀ - y)⁻¹ 0 ?_
        rw [zero_smul, add_zero, smul_smul]
        have : (y₀ - y)⁻¹ * (y - y₀) = -1 := by
          rw [← neg_sub y₀ y, mul_neg, inv_mul_cancel₀ hyy]
        rw [this, neg_one_smul]
  · -- the directions
    intro k hk hmem
    obtain ⟨hv1, hv2⟩ := hplane _ hmem
    rcases Nat.lt_or_ge k M with hkM | hkM
    · rw [hVle k hk, hVle (k + 1) (by omega)] at hv1
      exact inner_ne_zero_of_mem_stairDir hT hW hn hTW hTn hWn (hP k hkM).1
        (sub_ne_zero.2 (hnz k hkM)) hv1
    · have : k = M := by omega
      subst this
      rw [hVle k le_rfl, hVM, ePM] at hv2
      have e : p - (lam / 4) • W - (p - y₀ • W) = (y₀ - lam / 4) • W := by module
      rw [e, inner_smul_right, hWW] at hv2
      linarith
  · -- the corners
    intro k hk s σ hs hσ
    rw [hVle k (by omega), hVle (k + 1) (by omega)]
    rcases Nat.lt_or_ge (k + 1) M with hkM | hkM
    · rw [hVle (k + 2) (by omega)]
      exact smul_add_smul_ne_neg hT hW hn hTW hTn hWn (hP k hk).1 (hP (k + 1) hkM).1 s σ
    · have hkM' : k + 1 = M := by omega
      have e2 : k + 2 = M + 1 := by omega
      rw [e2, hVM, hkM', ePM]
      intro h
      have e : p - (lam / 4) • W - (p - y₀ • W) = (y₀ - lam / 4) • W := by module
      rw [e] at h
      have hd := (hP k hk).1
      have hd0 : P (k + 1) - P k ≠ 0 := sub_ne_zero.2 (hnz k hk)
      rw [hkM', ePM] at hd hd0
      have hin := inner_ne_zero_of_mem_stairDir hT hW hn hTW hTn hWn hd hd0
      have e1 := congrArg (inner ℝ n) h
      have e2 := congrArg (inner ℝ W) h
      simp only [inner_add_right, inner_smul_right, inner_neg_right, hnW, hWW, mul_zero,
        zero_add, neg_zero, mul_one] at e1 e2
      have hσ0 : σ = 0 := by
        rcases mul_eq_zero.1 e1 with h | h
        · exact h
        · exact absurd h hin
      rw [hσ0] at e2
      nlinarith
  · -- the staircase stays away from `p`
    intro k hk x hx hxb
    rw [hVle k (by omega), hVle (k + 1) (by omega)] at hx
    have hxK : x ∈ ⋃ k ∈ Finset.range M, segment ℝ (P k) (P (k + 1)) :=
      mem_biUnion (Finset.mem_range.2 hk) hx
    exact hball (lt_of_le_of_lt (mem_closedBall.1 hxb) hlamε) hxK

end Knot
