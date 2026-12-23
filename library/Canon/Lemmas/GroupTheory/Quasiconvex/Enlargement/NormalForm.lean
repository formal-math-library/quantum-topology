/-
Normal forms in the join of two subgroups.
-/
import Canon.Lemmas.GroupTheory.Quasiconvex.DoubleCoset

/-!
# Normal forms in the join of two subgroups

Let `D` be a common subgroup of `A` and `L`.  An element of `L ⊔ A` outside `L` is a product
`s₀ (a₁ s₁) ⋯ (aₙ sₙ)` with `aᵢ ∈ A` outside `D` and `sᵢ ∈ L`, where the `sᵢ` between two `aᵢ`
are outside `D` and every `sᵢ` is shortest in its coset of `D` on the sides where it meets an `aᵢ`.

## Main results

* `Subgroup.IsPieces`: the list of the pairs `(aᵢ, sᵢ)`.
* `Subgroup.exists_isPieces_of_mem_sup`: every element of the join has such a form.
-/

namespace Subgroup

open SimpleGraph

variable {G : Type*} [Group G] {S : Set G} {D A L : Subgroup G}

/-- The pairs of a normal form: the first entries are in `A` outside `D`, the second ones in `L`,
shortest modulo `D` on the left, and all but the last outside `D` and shortest on the right. -/
inductive IsPieces (S : Set G) (D A L : Subgroup G) : List (G × G) → Prop
  | last {a s : G} : a ∈ A → a ∉ D → s ∈ L → IsShortest S D s → IsPieces S D A L [(a, s)]
  | cons {a s : G} {l : List (G × G)} : a ∈ A → a ∉ D → s ∈ L → s ∉ D → IsShortest S D s →
      IsShortest S D s⁻¹ → IsPieces S D A L l → IsPieces S D A L ((a, s) :: l)

/-- The product of a list of pairs. -/
def piecesProd (l : List (G × G)) : G :=
  (l.map fun p => p.1 * p.2).prod

@[simp] theorem piecesProd_nil : piecesProd ([] : List (G × G)) = 1 := rfl

@[simp] theorem piecesProd_cons (p : G × G) (l : List (G × G)) :
    piecesProd (p :: l) = p.1 * p.2 * piecesProd l := by
  simp [piecesProd]

/-- The pairs of a normal form before shortening. -/
inductive IsRawPieces (D A L : Subgroup G) : List (G × G) → Prop
  | last {a s : G} : a ∈ A → a ∉ D → s ∈ L → IsRawPieces D A L [(a, s)]
  | cons {a s : G} {l : List (G × G)} : a ∈ A → a ∉ D → s ∈ L → s ∉ D → IsRawPieces D A L l →
      IsRawPieces D A L ((a, s) :: l)

/-- Every element can be made shortest in its double coset. -/
theorem exists_isShortest_double (hS : closure S = ⊤) (D : Subgroup G) (s : G) :
    ∃ z ∈ D, ∃ z' ∈ D, IsShortest S D (z * s * z') ∧ IsShortest S D (z * s * z')⁻¹ := by
  classical
  have hinv : ∀ g : G, (mulCayley S).dist 1 g⁻¹ = (mulCayley S).dist 1 g := fun g => by
    rw [SimpleGraph.dist_comm (u := 1) (v := g), dist_mulCayley_eq_dist_one hS g, mul_one]
  have hex : ∃ n, ∃ z ∈ D, ∃ z' ∈ D, (mulCayley S).dist 1 (z * s * z') = n :=
    ⟨_, 1, D.one_mem, 1, D.one_mem, rfl⟩
  obtain ⟨z, hz, z', hz', hd⟩ := Nat.find_spec hex
  refine ⟨z, hz, z', hz', fun w hw => ?_, fun w hw => ?_⟩
  · rw [hd]
    exact Nat.find_min' hex ⟨w * z, D.mul_mem hw hz, z', hz', by simp [mul_assoc]⟩
  · rw [hinv, hd, ← hinv (w * _)]
    exact Nat.find_min' hex ⟨z, hz, z' * w⁻¹, D.mul_mem hz' (D.inv_mem hw), by
      simp [mul_assoc]⟩

/-- A raw form can be shortened, absorbing an element of `D` from the left. -/
theorem IsRawPieces.exists_isPieces (hS : closure S = ⊤) (hDA : D ≤ A) (hDL : D ≤ L)
    {l : List (G × G)} (hl : IsRawPieces D A L l) :
    ∀ z ∈ D, ∃ l', IsPieces S D A L l' ∧ piecesProd l' = z * piecesProd l := by
  induction hl with
  | @last a s ha haD hs =>
    intro z hz
    obtain ⟨w, hw, hmin⟩ := exists_isShortest (S := S) D s
    refine ⟨[(z * a * w⁻¹, w * s)], .last ?_ ?_ (L.mul_mem (hDL hw) hs) hmin, by simp [mul_assoc]⟩
    · exact A.mul_mem (A.mul_mem (hDA hz) ha) (A.inv_mem (hDA hw))
    · exact fun h => haD (by simpa [mul_assoc] using D.mul_mem (D.mul_mem (D.inv_mem hz) h) hw)
  | @cons a s l ha haD hs hsD _ ih =>
    intro z hz
    obtain ⟨w, hw, w', hw', hmin, hmin'⟩ := exists_isShortest_double hS D s
    obtain ⟨l', hl', he⟩ := ih w'⁻¹ (D.inv_mem hw')
    refine ⟨(z * a * w⁻¹, w * s * w') :: l', .cons ?_ ?_ ?_ ?_ hmin hmin' hl', ?_⟩
    · exact A.mul_mem (A.mul_mem (hDA hz) ha) (A.inv_mem (hDA hw))
    · exact fun h => haD (by simpa [mul_assoc] using D.mul_mem (D.mul_mem (D.inv_mem hz) h) hw)
    · exact L.mul_mem (L.mul_mem (hDL hw) hs) (hDL hw')
    · exact fun h => hsD (by
        simpa [mul_assoc] using D.mul_mem (D.mul_mem (D.inv_mem hw) h) (D.inv_mem hw'))
    · simp [he, mul_assoc]

/-- One more factor of a raw form. -/
theorem exists_isRawPieces_mul (hDA : D ≤ A) (hDL : D ≤ L) {s y : G}
    (hs : s ∈ (L : Set G) ∪ A)
    (ih : y ∈ L ∨ ∃ s₀ ∈ L, ∃ l, IsRawPieces D A L l ∧ y = s₀ * piecesProd l) :
    s * y ∈ L ∨ ∃ s₀ ∈ L, ∃ l, IsRawPieces D A L l ∧ s * y = s₀ * piecesProd l := by
  rcases ih with hy | ⟨s₀, hs₀, l, hl, rfl⟩
  · rcases hs with hs | hs
    · exact Or.inl (L.mul_mem hs hy)
    · by_cases hsD : s ∈ D
      · exact Or.inl (L.mul_mem (hDL hsD) hy)
      · exact Or.inr ⟨1, L.one_mem, [(s, y)], .last hs hsD hy, by simp⟩
  rcases hs with hs | hs
  · exact Or.inr ⟨s * s₀, L.mul_mem hs hs₀, l, hl, by simp [mul_assoc]⟩
  by_cases hsD : s ∈ D
  · exact Or.inr ⟨s * s₀, L.mul_mem (hDL hsD) hs₀, l, hl, by simp [mul_assoc]⟩
  by_cases hs₀D : s₀ ∈ D
  swap
  · exact Or.inr ⟨1, L.one_mem, (s, s₀) :: l, .cons hs hsD hs₀ hs₀D hl, by simp [mul_assoc]⟩
  cases hl with
  | @last a t ha haD ht =>
    by_cases h : s * s₀ * a ∈ D
    · left
      simpa [mul_assoc] using L.mul_mem (hDL h) ht
    · exact Or.inr ⟨1, L.one_mem, [(s * s₀ * a, t)],
        .last (A.mul_mem (A.mul_mem hs (hDA hs₀D)) ha) h ht, by simp [mul_assoc]⟩
  | @cons a t l ha haD ht htD hl =>
    right
    by_cases h : s * s₀ * a ∈ D
    · exact ⟨s * s₀ * a * t, L.mul_mem (hDL h) ht, l, hl, by simp [mul_assoc]⟩
    · exact ⟨1, L.one_mem, (s * s₀ * a, t) :: l,
        .cons (A.mul_mem (A.mul_mem hs (hDA hs₀D)) ha) h ht htD hl, by simp [mul_assoc]⟩

/-- Elements of the join have raw forms. -/
theorem exists_isRawPieces_of_mem_sup (hDA : D ≤ A) (hDL : D ≤ L) {x : G} (hx : x ∈ L ⊔ A) :
    x ∈ L ∨ ∃ s₀ ∈ L, ∃ l, IsRawPieces D A L l ∧ x = s₀ * piecesProd l := by
  rw [sup_eq_closure] at hx
  induction hx using closure_induction_left with
  | one => exact Or.inl L.one_mem
  | mul_left s hs y _ ih =>
    exact exists_isRawPieces_mul hDA hDL hs ih
  | inv_mul_cancel s hs y _ ih =>
    exact exists_isRawPieces_mul hDA hDL (hs.imp L.inv_mem A.inv_mem) ih

/-- **Normal forms in a join.** An element of `L ⊔ A` lies in `L` or is `s₀` followed by the
pairs of a normal form, the inverse of `s₀` being shortest modulo `D`. -/
theorem exists_isPieces_of_mem_sup (hS : closure S = ⊤) (hDA : D ≤ A) (hDL : D ≤ L) {x : G}
    (hx : x ∈ L ⊔ A) :
    x ∈ L ∨ ∃ s₀ ∈ L, IsShortest S D s₀⁻¹ ∧ ∃ l, IsPieces S D A L l ∧
      x = s₀ * piecesProd l := by
  refine (exists_isRawPieces_of_mem_sup hDA hDL hx).imp_right ?_
  rintro ⟨s₀, hs₀, l, hl, rfl⟩
  obtain ⟨z, hz, hmin⟩ := exists_isShortest (S := S) D s₀⁻¹
  obtain ⟨l', hl', he⟩ := hl.exists_isPieces hS hDA hDL z hz
  refine ⟨s₀ * z⁻¹, L.mul_mem hs₀ (L.inv_mem (hDL hz)), by simpa using hmin, l', hl', ?_⟩
  simp [he, mul_assoc]

/-- The entries of a normal form. -/
theorem IsPieces.mem {l : List (G × G)} (hl : IsPieces S D A L l) :
    ∀ p ∈ l, p.1 ∈ A ∧ p.1 ∉ D ∧ p.2 ∈ L ∧ IsShortest S D p.2 := by
  induction hl with
  | last ha haD hs hmin => simp [ha, haD, hs, hmin]
  | cons ha haD hs _ hmin _ _ ih => simpa [ha, haD, hs, hmin] using ih

/-- A normal form is not empty. -/
theorem IsPieces.ne_nil {l : List (G × G)} (hl : IsPieces S D A L l) : l ≠ [] := by
  cases hl <;> simp

end Subgroup
