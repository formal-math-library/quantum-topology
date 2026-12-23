/-
Associativity with chains in two corners.
-/
import Canon.Lemmas.FloerTheory.TriangleEdges.CornerCycle

/-!
# Associativity with cycles in two corners

Coefficients `c₁`, `c₂`, `c₃`, `c₄` of triangles that are associative up to the coefficients `H` of
rectangles and the differentials of four pairs are evaluated on cycles `θ₁` and `θ₂` of the two
inner pairs.  The composite of the maps with `θ₁` and with `θ₂` in the corner is the map with the
product of `θ₁` and `θ₂`, up to the homotopy with both cycles in `H` (Ozsváth and Szabó,
*Holomorphic disks and topological invariants for closed three-manifolds*, Theorem 8.16).

## Main results

* `Associativity.convolve_cornerSum_left`: the composite of two maps with chains in a corner.
* `Associativity.cornerSum_levelMap`: the map with a product in its corner.
* `Associativity.convolve_corners_assoc`: associativity.
-/

open FloerAnalysis FloerTheory.TriangleEdges
open FloerAnalysis.FlavourLevels (convolve IsSummable levelMap_apply)

noncomputable section

namespace FurtherTheory.FloerNaturality.Associativity

variable {R : Type*} [CommRing R] {A B C P Q V : Type*}

/-- Convolutions commute with shifts of the multiplicities to the right. -/
theorem convolve_shift {f : A → P → ℤ → R} {g : P → V → ℤ → R} (hf : ∀ x p n, n < 0 → f x p n = 0)
    (hg : ∀ p v n, n < 0 → g p v n = 0) {k l : ℤ} (hk : k ≤ 0) (hl : l ≤ 0) (x : A) (v : V)
    (n : ℤ) :
    convolve (fun x p n => f x p (n + k)) (fun p v n => g p v (n + l)) x v n =
      convolve f g x v (n + k + l) := by
  refine finsum_congr fun p => ?_
  rw [← Finset.sum_filter_of_ne (s := Finset.Icc 0 n)
    (p := fun j => 0 ≤ j + k ∧ 0 ≤ n - j + l) fun j _ hj => ?_]
  · refine Finset.sum_nbij' (fun j => j + k) (fun i => i - k) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_Icc, Finset.mem_filter] at hj ⊢
      omega
    · intro i hi
      simp only [Finset.mem_Icc, Finset.mem_filter] at hi ⊢
      omega
    · intro j _
      simp
    · intro i _
      simp
    · intro j _
      rw [show n + k + l - (j + k) = n - j + l by ring]
  · by_contra h
    rw [not_and_or, not_le, not_le] at h
    rcases h with h | h
    · exact hj (mul_eq_zero_of_left (hf _ _ _ h) _)
    · exact hj (mul_eq_zero_of_right _ (hg _ _ _ h))

/-- A chain in the corner of the first of two maps. -/
theorem convolve_cornerSum_left [Finite P] {c : A → B → P → ℤ → R} {g : P → V → ℤ → R}
    (hc : ∀ x y p n, n < 0 → c x y p n = 0) (hg : ∀ p v n, n < 0 → g p v n = 0)
    (θ : B × ↥(Set.Iic (0 : ℤ)) →₀ R) (x : A) (v : V) (n : ℤ) :
    convolve (cornerSum c θ) g x v n =
      θ.sum fun y r => r * convolve (fun x p => c x y.1 p) g x v (n + (y.2 : ℤ)) := by
  have := Fintype.ofFinite P
  have key : ∀ y : B × ↥(Set.Iic (0 : ℤ)), convolve (fun x p => c x y.1 p) g x v (n + (y.2 : ℤ)) =
      ∑ a ∈ Finset.univ ×ˢ Finset.Icc 0 n, c x y.1 a.1 (a.2 + (y.2 : ℤ)) * g a.1 v (n - a.2) :=
    fun y => by
      have h := convolve_shift (fun x p => hc x y.1 p) hg y.2.2 le_rfl x v n
      simp only [add_zero] at h
      rw [← h, convolve, finsum_eq_sum_of_fintype, ← Finset.sum_product']
  simp only [key]
  rw [convolve, finsum_eq_sum_of_fintype, ← Finset.sum_product']
  simp only [cornerSum, Finsupp.sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a _ => by ring

/-- A chain in the corner of the second of two maps. -/
theorem convolve_cornerSum_right [Finite P] {f : A → P → ℤ → R} {c : P → C → V → ℤ → R}
    (hf : ∀ x p n, n < 0 → f x p n = 0) (hc : ∀ p z v n, n < 0 → c p z v n = 0)
    (θ : C × ↥(Set.Iic (0 : ℤ)) →₀ R) (x : A) (v : V) (n : ℤ) :
    convolve f (cornerSum c θ) x v n =
      θ.sum fun z r => r * convolve f (fun p v => c p z.1 v) x v (n + (z.2 : ℤ)) := by
  have := Fintype.ofFinite P
  have key : ∀ z : C × ↥(Set.Iic (0 : ℤ)), convolve f (fun p v => c p z.1 v) x v (n + (z.2 : ℤ)) =
      ∑ a ∈ Finset.univ ×ˢ Finset.Icc 0 n, f x a.1 a.2 * c a.1 z.1 v (n - a.2 + (z.2 : ℤ)) :=
    fun z => by
      have h := convolve_shift hf (fun p v => hc p z.1 v) le_rfl z.2.2 x v n
      simp only [add_zero] at h
      rw [← h, convolve, finsum_eq_sum_of_fintype, ← Finset.sum_product']
  simp only [key]
  rw [convolve, finsum_eq_sum_of_fintype, ← Finset.sum_product']
  simp only [cornerSum, Finsupp.sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a _ => by ring

variable {c₁ : A → B → P → ℤ → R} {c₂ : P → C → V → ℤ → R} {c₃ : B → C → Q → ℤ → R}
  {c₄ : A → Q → V → ℤ → R} {H : A → B → C → V → ℤ → R} {dA : A → A → ℤ → R} {dB : B → B → ℤ → R}
  {dC : C → C → ℤ → R} {dV : V → V → ℤ → R} (θ₁ : B × ↥(Set.Iic (0 : ℤ)) →₀ R)
  (θ₂ : C × ↥(Set.Iic (0 : ℤ)) →₀ R)

/-- **The map with a product in its corner.** -/
theorem cornerSum_levelMap [Finite Q] {T : B → Q → ℤ → R} (hT : ∀ y q n, n < 0 → T y q n = 0)
    (hs : IsSummable T (Set.Iic 0)) (h₄ : ∀ x q v n, n < 0 → c₄ x q v n = 0) (x : A) (v : V)
    (n : ℤ) :
    cornerSum c₄ (levelMap T (Set.Iic 0) θ₁) x v n =
      θ₁.sum fun y r => r * convolve T (fun q v => c₄ x q v) y.1 v (n + (y.2 : ℤ)) := by
  classical
  have := Fintype.ofFinite Q
  set S : Finset (Q × ↥(Set.Iic (0 : ℤ))) :=
    Finset.univ ×ˢ (Finset.Icc (-n) 0).subtype (· ∈ Set.Iic (0 : ℤ))
  have h1 : cornerSum c₄ (levelMap T (Set.Iic 0) θ₁) x v n =
      ∑ q ∈ S, levelMap T (Set.Iic 0) θ₁ q * c₄ x q.1 v (n + (q.2 : ℤ)) := by
    refine Finset.sum_congr_of_eq_on_inter (fun q _ hq => ?_) (fun q _ hq => ?_) fun q _ _ => rfl
    · have hl := q.2.2
      simp only [S, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_subtype,
        Finset.mem_Icc, Set.mem_Iic] at hq hl
      simp only [h₄ x q.1 v (n + (q.2 : ℤ)) (by omega), mul_zero]
    · simp only [Finsupp.notMem_support_iff.1 hq, zero_mul]
  have h2 : ∀ y : B × ↥(Set.Iic (0 : ℤ)), convolve T (fun q v => c₄ x q v) y.1 v (n + (y.2 : ℤ)) =
      ∑ q ∈ S, T y.1 q.1 ((y.2 : ℤ) - q.2) * c₄ x q.1 v (n + (q.2 : ℤ)) := fun y => by
    rw [convolve, finsum_eq_sum_of_fintype, Finset.sum_product]
    refine Finset.sum_congr rfl fun q _ => ?_
    refine Eq.trans ?_ (Finset.sum_subtype_of_mem (p := (· ∈ Set.Iic (0 : ℤ)))
      (fun l : ℤ => T y.1 q ((y.2 : ℤ) - l) * c₄ x q v (n + l))
      fun l hl => (Finset.mem_Icc.1 hl).2).symm
    have hy : (y.2 : ℤ) ≤ 0 := y.2.2
    rw [← Finset.sum_filter_of_ne (s := Finset.Icc (-n) 0) (p := fun l => l ≤ (y.2 : ℤ))
      fun l _ hl => not_lt.1 fun h => hl (by rw [hT _ _ _ (sub_neg.2 h), zero_mul])]
    refine Finset.sum_nbij' (fun j => (y.2 : ℤ) - j) (fun l => (y.2 : ℤ) - l) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_Icc, Finset.mem_filter] at hj ⊢
      omega
    · intro l hl
      simp only [Finset.mem_Icc, Finset.mem_filter] at hl ⊢
      omega
    · intro j _
      simp
    · intro l _
      simp
    · intro j _
      rw [sub_sub_cancel, show n + ((y.2 : ℤ) - j) = n + (y.2 : ℤ) - j by ring]
  simp only [h1, h2, levelMap_apply hs, Finsupp.sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun q _ => by ring

/-- The coefficients `H` with chains in both inner corners. -/
def cornersSum (H : A → B → C → V → ℤ → R) : A → V → ℤ → R :=
  cornerSum (fun x y v => cornerSum (fun x z v => H x y z v) θ₂ x v) θ₁

/-- **Associativity with cycles in two corners.** -/
theorem convolve_corners_assoc [Finite A] [Finite B] [Finite C] [Finite P] [Finite Q] [Finite V]
    (h₁ : ∀ x y p n, n < 0 → c₁ x y p n = 0) (h₂ : ∀ p z v n, n < 0 → c₂ p z v n = 0)
    (h₃ : ∀ y z q n, n < 0 → c₃ y z q n = 0) (h₄ : ∀ x q v n, n < 0 → c₄ x q v n = 0)
    (hH : ∀ x y z v n, n < 0 → H x y z v n = 0) (hA : ∀ x x' n, n < 0 → dA x x' n = 0)
    (hB : ∀ y y' n, n < 0 → dB y y' n = 0) (hC : ∀ z z' n, n < 0 → dC z z' n = 0)
    (hV : ∀ v v' n, n < 0 → dV v v' n = 0) (hs : IsSummable (cornerSum c₃ θ₂) (Set.Iic 0))
    (hθ₁ : ∀ y' (l : ℤ), l ≤ 0 → θ₁.sum (fun y r => r * dB y.1 y' ((y.2 : ℤ) - l)) = 0)
    (hθ₂ : ∀ z' (l : ℤ), l ≤ 0 → θ₂.sum (fun z r => r * dC z.1 z' ((z.2 : ℤ) - l)) = 0)
    {x : A} {v : V} (hassoc : ∀ y ∈ θ₁.support, ∀ z ∈ θ₂.support, ∀ n,
      convolve (fun x p => c₁ x y.1 p) (fun p v => c₂ p z.1 v) x v n +
        convolve (fun y q => c₃ y z.1 q) (fun q v => c₄ x q v) y.1 v n +
        convolve dA (fun x' v => H x' y.1 z.1 v) x v n +
        convolve dB (fun y' v => H x y' z.1 v) y.1 v n +
        convolve dC (fun z' v => H x y.1 z' v) z.1 v n +
        convolve (fun x v' => H x y.1 z.1 v') dV x v n = 0) (n : ℤ) :
    convolve (cornerSum c₁ θ₁) (cornerSum c₂ θ₂) x v n +
      cornerSum c₄ (levelMap (cornerSum c₃ θ₂) (Set.Iic 0) θ₁) x v n +
      convolve dA (cornersSum θ₁ θ₂ H) x v n + convolve (cornersSum θ₁ θ₂ H) dV x v n = 0 := by
  have hn₂ : ∀ p v n, n < 0 → cornerSum c₂ θ₂ p v n = 0 := fun p v n => cornerSum_of_neg h₂ θ₂ p v
  have hn₃ : ∀ y q n, n < 0 → cornerSum c₃ θ₂ y q n = 0 := fun y q n => cornerSum_of_neg h₃ θ₂ y q
  have hnH : ∀ x y v n, n < 0 → cornerSum (fun x z v => H x y z v) θ₂ x v n = 0 := fun x y v n =>
    cornerSum_of_neg (fun x z v => hH x y z v) θ₂ x v
  rw [convolve_cornerSum_left h₁ hn₂, cornerSum_levelMap θ₁ hn₃ hs h₄, cornersSum,
    convolve_cornerSum_right hA hnH, convolve_cornerSum_left hnH hV]
  have hmid := sum_corner_eq_zero (c := fun x y v => cornerSum (fun x z v => H x y z v) θ₂ x v) θ₁
    hB hθ₁ x v n
  refine ((add_zero _).symm.trans (congrArg (_ + ·) hmid.symm)).trans ?_
  simp only [← Finsupp.sum_add, ← mul_add]
  refine Finset.sum_eq_zero fun y hy => mul_eq_zero_of_right _ ?_
  have hmid' := sum_corner_eq_zero (c := fun x z v => H x y.1 z v) θ₂ hC hθ₂ x v (n + (y.2 : ℤ))
  refine ((add_zero _).symm.trans (congrArg (_ + ·) hmid'.symm)).trans ?_
  change _ + _ + convolve dA (cornerSum (fun x z v => H x y.1 z v) θ₂) x v _ +
    convolve (cornerSum (fun x z v => H x y.1 z v) θ₂) dV x v _ +
    convolve dB (cornerSum (fun y z v => H x y z v) θ₂) y.1 v _ + _ = 0
  rw [convolve_cornerSum_right (fun x => h₁ x y.1) h₂,
    convolve_cornerSum_left h₃ (fun q => h₄ x q), convolve_cornerSum_right hA fun x => hH x y.1,
    convolve_cornerSum_left (fun x => hH x y.1) hV, convolve_cornerSum_right hB (hH x)]
  simp only [← Finsupp.sum_add, ← mul_add]
  refine Finset.sum_eq_zero fun z hz => mul_eq_zero_of_right _ ?_
  rw [← hassoc y hy z hz (n + (y.2 : ℤ) + (z.2 : ℤ))]
  ring

/-- **Associativity with cycles in the first and in the last corner.** -/
theorem convolve_outer_corners_assoc [Finite A] [Finite B] [Finite C] [Finite P] [Finite Q]
    [Finite V] (θ : A × ↥(Set.Iic (0 : ℤ)) →₀ R)
    (h₁ : ∀ x y p n, n < 0 → c₁ x y p n = 0) (h₂ : ∀ p z v n, n < 0 → c₂ p z v n = 0)
    (h₃ : ∀ y z q n, n < 0 → c₃ y z q n = 0) (h₄ : ∀ x q v n, n < 0 → c₄ x q v n = 0)
    (hH : ∀ x y z v n, n < 0 → H x y z v n = 0) (hA : ∀ x x' n, n < 0 → dA x x' n = 0)
    (hB : ∀ y y' n, n < 0 → dB y y' n = 0) (hC : ∀ z z' n, n < 0 → dC z z' n = 0)
    (hV : ∀ v v' n, n < 0 → dV v v' n = 0)
    (hθ : ∀ x' (l : ℤ), l ≤ 0 → θ.sum (fun x r => r * dA x.1 x' ((x.2 : ℤ) - l)) = 0)
    (hθ₂ : ∀ z' (l : ℤ), l ≤ 0 → θ₂.sum (fun z r => r * dC z.1 z' ((z.2 : ℤ) - l)) = 0)
    {y : B} {v : V} (hassoc : ∀ x ∈ θ.support, ∀ z ∈ θ₂.support, ∀ n,
      convolve (fun x p => c₁ x y p) (fun p v => c₂ p z.1 v) x.1 v n +
        convolve (fun y q => c₃ y z.1 q) (fun q v => c₄ x.1 q v) y v n +
        convolve dA (fun x' v => H x' y z.1 v) x.1 v n +
        convolve dB (fun y' v => H x.1 y' z.1 v) y v n +
        convolve dC (fun z' v => H x.1 y z' v) z.1 v n +
        convolve (fun x v' => H x y z.1 v') dV x.1 v n = 0) (n : ℤ) :
    convolve (cornerSum (fun y x p => c₁ x y p) θ) (cornerSum c₂ θ₂) y v n +
      convolve (cornerSum c₃ θ₂) (cornerSum (fun q x v => c₄ x q v) θ) y v n +
      convolve dB (cornersSum θ θ₂ fun y x z v => H x y z v) y v n +
      convolve (cornersSum θ θ₂ fun y x z v => H x y z v) dV y v n = 0 := by
  have hn₂ : ∀ p v n, n < 0 → cornerSum c₂ θ₂ p v n = 0 := fun p v n => cornerSum_of_neg h₂ θ₂ p v
  have hn₃ : ∀ y q n, n < 0 → cornerSum c₃ θ₂ y q n = 0 := fun y q n => cornerSum_of_neg h₃ θ₂ y q
  have hnH : ∀ y x v n, n < 0 → cornerSum (fun y z v => H x y z v) θ₂ y v n = 0 := fun y x v n =>
    cornerSum_of_neg (fun y z v => hH x y z v) θ₂ y v
  rw [convolve_cornerSum_left (fun y x => h₁ x y) hn₂,
    convolve_cornerSum_right hn₃ (fun q x => h₄ x q), cornersSum,
    convolve_cornerSum_right hB hnH, convolve_cornerSum_left hnH hV]
  have hmid := sum_corner_eq_zero (c := fun y x v => cornerSum (fun y z v => H x y z v) θ₂ y v) θ
    hA hθ y v n
  refine ((add_zero _).symm.trans (congrArg (_ + ·) hmid.symm)).trans ?_
  simp only [← Finsupp.sum_add, ← mul_add]
  refine Finset.sum_eq_zero fun x hx => mul_eq_zero_of_right _ ?_
  have hmid' := sum_corner_eq_zero (c := fun y z v => H x.1 y z v) θ₂ hC hθ₂ y v (n + (x.2 : ℤ))
  refine ((add_zero _).symm.trans (congrArg (_ + ·) hmid'.symm)).trans ?_
  change _ + _ + convolve dB (cornerSum (fun y z v => H x.1 y z v) θ₂) y v _ +
    convolve (cornerSum (fun y z v => H x.1 y z v) θ₂) dV y v _ +
    convolve dA (cornerSum (fun x z v => H x y z v) θ₂) x.1 v _ + _ = 0
  rw [convolve_cornerSum_right (h₁ x.1) h₂, convolve_cornerSum_left h₃ (h₄ x.1),
    convolve_cornerSum_right hB (hH x.1), convolve_cornerSum_left (hH x.1) hV,
    convolve_cornerSum_right hA fun x => hH x y]
  simp only [← Finsupp.sum_add, ← mul_add]
  refine Finset.sum_eq_zero fun z hz => mul_eq_zero_of_right _ ?_
  refine Eq.trans ?_ (hassoc x hx z hz (n + (x.2 : ℤ) + (z.2 : ℤ)))
  simp only [convolve]
  ring

/-- **Associativity with cycles in the first two corners.** -/
theorem convolve_first_corners_assoc [Finite A] [Finite B] [Finite C] [Finite P] [Finite Q]
    [Finite V] (θ : A × ↥(Set.Iic (0 : ℤ)) →₀ R)
    (h₁ : ∀ x y p n, n < 0 → c₁ x y p n = 0) (h₂ : ∀ p z v n, n < 0 → c₂ p z v n = 0)
    (h₃ : ∀ y z q n, n < 0 → c₃ y z q n = 0) (h₄ : ∀ x q v n, n < 0 → c₄ x q v n = 0)
    (hH : ∀ x y z v n, n < 0 → H x y z v n = 0) (hA : ∀ x x' n, n < 0 → dA x x' n = 0)
    (hB : ∀ y y' n, n < 0 → dB y y' n = 0) (hC : ∀ z z' n, n < 0 → dC z z' n = 0)
    (hV : ∀ v v' n, n < 0 → dV v v' n = 0)
    (hs : IsSummable (cornerSum (fun y x p => c₁ x y p) θ) (Set.Iic 0))
    (hθ : ∀ x' (l : ℤ), l ≤ 0 → θ.sum (fun x r => r * dA x.1 x' ((x.2 : ℤ) - l)) = 0)
    (hθ₁ : ∀ y' (l : ℤ), l ≤ 0 → θ₁.sum (fun y r => r * dB y.1 y' ((y.2 : ℤ) - l)) = 0)
    {z : C} {v : V} (hassoc : ∀ x ∈ θ.support, ∀ y ∈ θ₁.support, ∀ n,
      convolve (fun x p => c₁ x y.1 p) (fun p v => c₂ p z v) x.1 v n +
        convolve (fun y q => c₃ y z q) (fun q v => c₄ x.1 q v) y.1 v n +
        convolve dA (fun x' v => H x' y.1 z v) x.1 v n +
        convolve dB (fun y' v => H x.1 y' z v) y.1 v n +
        convolve dC (fun z' v => H x.1 y.1 z' v) z v n +
        convolve (fun x v' => H x y.1 z v') dV x.1 v n = 0) (n : ℤ) :
    convolve (cornerSum (fun z y q => c₃ y z q) θ₁) (cornerSum (fun q x v => c₄ x q v) θ) z v n +
      cornerSum (fun z p v => c₂ p z v)
        (levelMap (cornerSum (fun y x p => c₁ x y p) θ) (Set.Iic 0) θ₁) z v n +
      convolve dC (cornersSum θ₁ θ fun z y x v => H x y z v) z v n +
      convolve (cornersSum θ₁ θ fun z y x v => H x y z v) dV z v n = 0 := by
  refine convolve_corners_assoc (dB := dB) (dC := dA) θ₁ θ (fun z y => h₃ y z) (fun q x => h₄ x q)
    (fun y x => h₁ x y) (fun z p => h₂ p z) (fun z y x => hH x y z) hC hB hA hV hs hθ₁ hθ
    (fun y hy x hx n => (Eq.trans ?_ (hassoc x hx y hy n))) n
  simp only [convolve]
  ring

end FurtherTheory.FloerNaturality.Associativity
