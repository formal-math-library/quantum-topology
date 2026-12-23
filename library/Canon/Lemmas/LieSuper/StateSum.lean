import Canon.LieSuper.TensorCoeff
import Canon.Jacobi.Space
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

/-!
# The state sum of a Jacobi diagram and the tensor of a metrized Lie superalgebra

The weight of a labelled matching changes by the Koszul sign when the order of the matched points
is changed. This is the combinatorial core of the proof that the signed state sum of a Jacobi
diagram respects the renaming of vertices, the antisymmetry relation and the IHX relation, for
constants that are even, supersymmetric and satisfy a contracted Jacobi identity
(`Jacobi.Diagram.superStateSum_relabel`, `superStateSum_swap_slots`, `superStateSum_ihx`).

The Casimir coefficients and the structure constants of a metrized Lie superalgebra in a basis of
homogeneous vectors are such constants, so the tensor of a diagram is well defined on the space
of diagrams modulo AS and IHX (`LieSuperalgebraB.exists_linearMap_tensorCoeff`).
-/

namespace Jacobi

namespace Diagram

variable {R : Type*} [CommRing R] {ι : Type*} {H : Type*} [Fintype H]

/-- The Koszul sign of exchanging two factors of degrees `a` and `b`. -/
def ksgn (R : Type*) [CommRing R] (a b : ZMod 2) : R := if a = 1 ∧ b = 1 then -1 else 1

/-- The sign of a matching `π` of points, placed in a row by `r` and of degrees `q`: a factor
`-1` for every two edges with ends of odd degree that cross, the ends lying in the order
`x, y, π x, π y`. -/
def crossSign (R : Type*) [CommRing R] (r : H → ℕ) (π : H → H) (q : H → ZMod 2) : R :=
  ∏ x : H, ∏ y : H,
    if r x < r y ∧ r y < r (π x) ∧ r (π x) < r (π y) ∧ q x = 1 ∧ q y = 1 then -1 else 1

/-- The Koszul sign of two degrees squares to one. -/
theorem ksgn_mul_self (a b : ZMod 2) : ksgn R a b * ksgn R a b = 1 := by
  unfold ksgn; split_ifs <;> simp

/-- The Koszul sign of two degrees is symmetric. -/
theorem ksgn_comm (a b : ZMod 2) : ksgn R a b = ksgn R b a := by
  unfold ksgn; simp only [and_comm]

/-- The Koszul sign is one if the second degree is even. -/
theorem ksgn_zero_right (a : ZMod 2) : ksgn R a 0 = 1 := by
  unfold ksgn; simp

/-- The Koszul sign is multiplicative in the first degree. -/
theorem ksgn_add_left (a a' b : ZMod 2) : ksgn R (a + a') b = ksgn R a b * ksgn R a' b := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h a with rfl | rfl <;> rcases h a' with rfl | rfl <;> rcases h b with rfl | rfl <;>
    simp [ksgn]

/-- The Koszul sign is multiplicative in the second degree. -/
theorem ksgn_add_right (a b b' : ZMod 2) : ksgn R a (b + b') = ksgn R a b * ksgn R a b' := by
  rw [ksgn_comm, ksgn_add_left, ksgn_comm b a, ksgn_comm b' a]

/-- A product over ordered pairs of a symmetric function, restricted to the pairs that are in
increasing order, does not depend on the order. -/
theorem prod_lt_symm {s t : H → ℕ} (hs : Function.Injective s) (ht : Function.Injective t)
    (φ : H → H → R) (hφ : ∀ u v, φ u v = φ v u) :
    (∏ u : H, ∏ v : H, if s u < s v then φ u v else 1) =
      ∏ u : H, ∏ v : H, if t u < t v then φ u v else 1 := by
  have key : ∀ s t : H → ℕ, Function.Injective t →
      (∏ u : H, ∏ v : H, if s u < s v then φ u v else 1) =
        (∏ u : H, ∏ v : H, if s u < s v ∧ t u < t v then φ u v else 1) *
          ∏ u : H, ∏ v : H, if s u < s v ∧ t v < t u then φ u v else 1 := by
    intro s t ht
    simp_rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun u _ => Finset.prod_congr rfl fun v _ => ?_
    by_cases h : s u < s v
    · have huv : u ≠ v := fun e => by simp [e] at h
      rcases lt_or_gt_of_ne (fun e => huv (ht e)) with h' | h'
      · simp [h, h', not_lt.mpr h'.le]
      · simp [h, h', not_lt.mpr h'.le]
    · simp [h]
  rw [key s t ht, key t s hs]
  congr 1
  · refine Finset.prod_congr rfl fun u _ => Finset.prod_congr rfl fun v _ => ?_
    simp only [and_comm]
  · rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun u _ => Finset.prod_congr rfl fun v _ => ?_
    rw [hφ v u]
    simp only [and_comm]

/-- The sign of a reordering squares to one. -/
theorem koszul_mul_self (s t : H → ℕ) (q : H → ZMod 2) : koszul R s t q * koszul R s t q = 1 := by
  unfold koszul
  simp_rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun u _ => Finset.prod_eq_one fun v _ => ?_
  split_ifs <;> simp

/-- The Koszul sign of a composite of two reorderings is the product of their Koszul signs. -/
theorem koszul_mul {s t w : H → ℕ} (hs : Function.Injective s) (ht : Function.Injective t)
    (hw : Function.Injective w) (q : H → ZMod 2) :
    koszul R s t q * koszul R t w q = koszul R s w q := by
  have h2 : koszul R t w q = ∏ u : H, ∏ v : H, if s u < s v then
      (if ((t u < t v ∧ w v < w u) ∨ (t v < t u ∧ w u < w v)) ∧ q u = 1 ∧ q v = 1 then (-1 : R)
        else 1) else 1 := by
    rw [prod_lt_symm hs ht _ (fun u v => by simp only [and_comm, or_comm])]
    unfold koszul
    refine Finset.prod_congr rfl fun u _ => Finset.prod_congr rfl fun v _ => ?_
    by_cases h : t u < t v
    · simp [h, not_lt.mpr h.le]
    · simp [h]
  rw [h2]
  unfold koszul
  simp_rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun u _ => Finset.prod_congr rfl fun v _ => ?_
  by_cases h : s u < s v
  · have huv : u ≠ v := fun e => by simp [e] at h
    have hwuv : w u ≠ w v := fun e => huv (hw e)
    by_cases hq : q u = 1 ∧ q v = 1
    · rcases lt_or_gt_of_ne (fun e => huv (ht e)) with h' | h'
      · simp [h, h', not_lt.mpr h'.le, hq]
      · rcases lt_or_gt_of_ne hwuv with h'' | h''
        · simp [h, h', not_lt.mpr h'.le, h'', not_lt.mpr h''.le, hq]
        · simp [h, h', not_lt.mpr h'.le, h'', not_lt.mpr h''.le, hq]
    · simp [h, hq]
  · simp [h]

omit [Fintype H] in
/-- The rank of a half-edge in the row in which the two ends of every edge are neighbours
determines the half-edge. -/
theorem edgeRank_injective {r : H → ℕ} (hr : Function.Injective r) {π : H → H}
    (hπ : ∀ x, π (π x) = x) : Function.Injective (edgeRank r π) := by
  intro u v h
  unfold edgeRank at h
  split_ifs at h with h1 h2 h2
  · exact hr (by omega)
  · omega
  · omega
  · have : π u = π v := hr (by omega)
    rw [← hπ u, this, hπ v]

/-- The sign of a reordering does not change when the index set is renamed. -/
theorem koszul_comp {H' : Type*} [Fintype H'] (g : H' ≃ H) (s t : H → ℕ) (q : H → ZMod 2) :
    koszul R (s ∘ g) (t ∘ g) (q ∘ g) = koszul R s t q := by
  unfold koszul
  rw [← Equiv.prod_comp g]
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [← Equiv.prod_comp g]
  rfl

/-- For four distinct numbers in two pairs, the two pairs alternate exactly when an odd number of
the four cross comparisons between them hold. -/
theorem bridge_arith (a b c d : ℕ) (_ : a ≠ b) (_ : c ≠ d)
    (h : (c = a ∧ d = b) ∨ (c = b ∧ d = a) ∨ (a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d))
    (P : Prop) [Decidable P] :
    (if a < c ∧ c < b ∧ b < d ∧ P then (-1 : R) else 1) =
      (if c < d then (if (if b < a then 2 * b else 2 * a + 1) < (if c < d then 2 * c else 2 * d + 1)
          ∧ c < b ∧ P then (-1 : R) else 1) else 1) *
        (if c < d then (if (if b < a then 2 * b else 2 * a + 1) <
          (if d < c then 2 * d else 2 * c + 1) ∧ d < b ∧ P then (-1 : R) else 1) else 1) := by
  by_cases hP : P
  · simp only [hP, and_true]
    split_ifs <;> first | (exfalso; omega) | simp
  · simp [hP]

/-- The sign of a matching is the Koszul sign of bringing its points from the order edge by edge
into their order in the row. -/
theorem crossSign_eq_koszul {r : H → ℕ} (hr : Function.Injective r) (π : Equiv.Perm H)
    (hπ : ∀ x, π (π x) = x) (hπ' : ∀ x, π x ≠ x) (q : H → ZMod 2) (hq : ∀ x, q (π x) = q x) :
    crossSign R r π q = koszul R (edgeRank r π) r q := by
  classical
  unfold koszul
  rw [← Equiv.prod_comp π]
  unfold crossSign
  refine Finset.prod_congr rfl fun x _ => ?_
  have split : ∀ f : H → R, ∏ v : H, f v =
      (∏ v : H, if r v < r (π v) then f v else 1) *
        ∏ y : H, if r y < r (π y) then f (π y) else 1 := by
    intro f
    have h1 : (∏ y : H, if r y < r (π y) then f (π y) else 1) =
        ∏ v : H, if r (π v) < r v then f v else 1 := by
      rw [← Equiv.prod_comp π (fun v => if r (π v) < r v then f v else 1)]
      simp [hπ]
    rw [h1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    rcases lt_or_gt_of_ne (fun e => hπ' v (hr e).symm) with h | h
    · simp [h, not_lt.mpr h.le]
    · simp [h, not_lt.mpr h.le]
  rw [split (fun v => if edgeRank r π (π x) < edgeRank r π v ∧ r v < r (π x) ∧ q (π x) = 1 ∧
    q v = 1 then (-1 : R) else 1), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun y _ => ?_
  have hab : r x ≠ r (π x) := fun e => hπ' x (hr e).symm
  have hcd : r y ≠ r (π y) := fun e => hπ' y (hr e).symm
  have hcase : (r y = r x ∧ r (π y) = r (π x)) ∨ (r y = r (π x) ∧ r (π y) = r x) ∨
      (r x ≠ r y ∧ r x ≠ r (π y) ∧ r (π x) ≠ r y ∧ r (π x) ≠ r (π y)) := by
    by_cases h1 : y = x
    · subst h1; exact Or.inl ⟨rfl, rfl⟩
    · by_cases h2 : y = π x
      · subst h2; exact Or.inr (Or.inl ⟨rfl, by rw [hπ]⟩)
      · refine Or.inr (Or.inr ⟨fun e => h1 (hr e).symm, fun e => h2 ?_, fun e => h2 (hr e).symm,
          fun e => h1 ?_⟩)
        · rw [hr e, hπ]
        · exact (π.injective (hr e)).symm
  have := bridge_arith (R := R) (r x) (r (π x)) (r y) (r (π y)) hab hcd hcase (q x = 1 ∧ q y = 1)
  simp only [edgeRank, hπ, hq]
  rw [this]

omit [Fintype H] in
/-- Half-edges of different edges are ordered in the edge row as the first ends of their edges. -/
theorem edgeRank_lt_iff {r : H → ℕ} (hr : Function.Injective r) {π : H → H}
    (hπ : ∀ x, π (π x) = x) (hπ' : ∀ x, π x ≠ x) {u v : H} (hvu : v ≠ u) (hvπ : v ≠ π u) :
    (edgeRank r π (π u) < edgeRank r π v ↔ edgeRank r π u < edgeRank r π v) ∧
      (edgeRank r π v < edgeRank r π (π u) ↔ edgeRank r π v < edgeRank r π u) := by
  have h1 : r u ≠ r (π u) := fun e => hπ' u (hr e).symm
  have h2 : r v ≠ r u := fun e => hvu (hr e)
  have h3 : r v ≠ r (π u) := fun e => hvπ (hr e)
  have h4 : r (π v) ≠ r u := fun e => hvπ (by rw [← hr e, hπ])
  have h5 : r (π v) ≠ r (π u) := fun e => hvu (by rw [← hπ v, hr e, hπ])
  unfold edgeRank
  rw [hπ]
  constructor <;> split_ifs <;> omega

omit [Fintype H] in
/-- In the edge row the first end of an edge precedes its second end. -/
theorem edgeRank_lt_pair {r : H → ℕ} (hr : Function.Injective r) {π : H → H}
    (hπ : ∀ x, π (π x) = x) (hπ' : ∀ x, π x ≠ x) (u : H) :
    edgeRank r π u < edgeRank r π (π u) ↔ r u < r (π u) := by
  have h1 : r u ≠ r (π u) := fun e => hπ' u (hr e).symm
  unfold edgeRank
  rw [hπ]
  split_ifs <;> omega

/-- A sign that is `-1` under a condition and `1` otherwise squares to one. -/
theorem ite_neg_one_mul_self (A : Prop) [Decidable A] :
    (if A then (-1 : R) else 1) * (if A then (-1 : R) else 1) = 1 := by
  split_ifs <;> simp

/-- Between two ways of writing a matching edge by edge, the Koszul sign is `-1` for every edge
with odd ends whose ends are exchanged. -/
theorem koszul_edgeRank [DecidableEq H] {r r' : H → ℕ} (hr : Function.Injective r)
    (hr' : Function.Injective r') (π : Equiv.Perm H) (hπ : ∀ x, π (π x) = x)
    (hπ' : ∀ x, π x ≠ x) (q : H → ZMod 2) (hq : ∀ x, q (π x) = q x) :
    koszul R (edgeRank r π) (edgeRank r' π) q =
      ∏ u : H, if r u < r (π u) ∧ r' (π u) < r' u ∧ q u = 1 then (-1 : R) else 1 := by
  unfold koszul
  set t := edgeRank r π with ht
  set t' := edgeRank r' π with ht'
  set f : H → H → R := fun u v =>
    if t u < t v ∧ t' v < t' u ∧ q u = 1 ∧ q v = 1 then (-1 : R) else 1 with hf
  have e1 : ∀ u v : H, f u v =
      (if v = π u then f u v else 1) * (if v ≠ π u ∧ v ≠ u then f u v else 1) := by
    intro u v
    by_cases h1 : v = π u
    · simp [h1]
    · by_cases h2 : v = u
      · subst h2; simp [hf]
      · simp [h1, h2]
  have e2 : (∏ u : H, ∏ v : H, if v ≠ π u ∧ v ≠ u then f u v else 1) = 1 := by
    rw [Finset.prod_comm]
    refine Finset.prod_eq_one fun v _ => ?_
    refine Finset.prod_involution (fun u _ => π u) ?_ ?_ (fun u _ => Finset.mem_univ _) ?_
    · intro u _
      by_cases h : v ≠ π u ∧ v ≠ u
      · have h' : v ≠ π (π u) ∧ v ≠ π u := by rw [hπ]; exact ⟨h.2, h.1⟩
        have hfu : f (π u) v = f u v := by
          simp only [hf, ht, ht', (edgeRank_lt_iff hr hπ hπ' h.2 h.1).1,
            (edgeRank_lt_iff hr' hπ hπ' h.2 h.1).2, hq]
        rw [if_pos h, if_pos h', hfu]
        exact ite_neg_one_mul_self _
      · have h' : ¬(v ≠ π (π u) ∧ v ≠ π u) := by rw [hπ]; exact fun h'' => h ⟨h''.2, h''.1⟩
        rw [if_neg h, if_neg h', one_mul]
    · intro u _ _
      exact hπ' u
    · intro u _
      exact hπ u
  calc ∏ u : H, ∏ v : H, f u v
      = ∏ u : H, ∏ v : H,
          (if v = π u then f u v else 1) * (if v ≠ π u ∧ v ≠ u then f u v else 1) :=
        Finset.prod_congr rfl fun u _ => Finset.prod_congr rfl fun v _ => e1 u v
    _ = (∏ u : H, ∏ v : H, if v = π u then f u v else 1) *
          ∏ u : H, ∏ v : H, if v ≠ π u ∧ v ≠ u then f u v else 1 := by
        simp_rw [Finset.prod_mul_distrib]
    _ = ∏ u : H, f u (π u) := by
        rw [e2, mul_one]
        refine Finset.prod_congr rfl fun u _ => ?_
        rw [Finset.prod_ite_eq' Finset.univ (π u) (fun v => f u v), if_pos (Finset.mem_univ _)]
    _ = _ := by
        refine Finset.prod_congr rfl fun u _ => ?_
        have h1 := edgeRank_lt_pair hr hπ hπ' u
        have h2 := edgeRank_lt_pair hr' hπ hπ' (π u)
        rw [hπ] at h2
        simp only [hf, ht, ht', h1, h2, hq, and_self]

/-- Two ways of writing a matching edge by edge differ by the exchange of the ends of some edges:
the Koszul sign between them turns the product of the coefficients of the edges for one order into
that for the other. -/
theorem koszul_edgeRank_mul [DecidableEq H] {r r' : H → ℕ} (hr : Function.Injective r)
    (hr' : Function.Injective r') (π : Equiv.Perm H) (hπ : ∀ x, π (π x) = x)
    (hπ' : ∀ x, π x ≠ x) (p : ι → ZMod 2) (Ω : ι → ι → R)
    (hΩ : ∀ i j, Ω j i = ksgn R (p i) (p j) * Ω i j) (l : H → ι)
    (hq : ∀ x, p (l (π x)) = p (l x)) :
    koszul R (edgeRank r π) (edgeRank r' π) (fun x => p (l x)) *
        ∏ x : H, (if r' x < r' (π x) then Ω (l x) (l (π x)) else 1) =
      ∏ x : H, if r x < r (π x) then Ω (l x) (l (π x)) else 1 := by
  rw [koszul_edgeRank hr hr' π hπ hπ' _ hq]
  have split : ∀ (s s' : H → ℕ), Function.Injective s' →
      (∏ x : H, if s x < s (π x) then Ω (l x) (l (π x)) else 1) =
        (∏ x : H, if s x < s (π x) ∧ s' x < s' (π x) then Ω (l x) (l (π x)) else 1) *
          ∏ x : H, if s x < s (π x) ∧ s' (π x) < s' x then Ω (l x) (l (π x)) else 1 := by
    intro s s' hs'
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ => ?_
    rcases lt_or_gt_of_ne (fun e => hπ' x (hs' e).symm) with h | h
    · by_cases h0 : s x < s (π x) <;> simp [h, not_lt.mpr h.le, h0]
    · by_cases h0 : s x < s (π x) <;> simp [h, not_lt.mpr h.le, h0]
  rw [split r r' hr', split r' r hr]
  have e3 : (∏ x : H, if r' x < r' (π x) ∧ r (π x) < r x then Ω (l x) (l (π x)) else 1) =
      ∏ y : H, if r y < r (π y) ∧ r' (π y) < r' y then Ω (l (π y)) (l y) else 1 := by
    rw [← Equiv.prod_comp π]
    simp only [hπ, and_comm]
  rw [e3, mul_comm, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  · refine Finset.prod_congr rfl fun x _ => ?_
    simp only [and_comm]
  · refine Finset.prod_congr rfl fun x _ => ?_
    by_cases h : r x < r (π x) ∧ r' (π x) < r' x
    · rw [if_pos h, if_pos h, hΩ (l x) (l (π x)), hq x]
      by_cases hx : p (l x) = 1
      · simp [ksgn, hx, h.1, h.2]
      · simp [ksgn, hx]
    · rw [if_neg h, if_neg h, one_mul]
      rw [if_neg]
      exact fun h' => h ⟨h'.1, h'.2.1⟩

/-- **Reordering.** When the row in which matched points are written is changed, the weight of a
labelling is multiplied by the Koszul sign of the reordering, for coefficients `Ω` that vanish
between indices of different degrees and are symmetric in the graded sense. -/
theorem edgeWeight_reorder [DecidableEq H] {r r' : H → ℕ} (hr : Function.Injective r)
    (hr' : Function.Injective r') (π : Equiv.Perm H) (hπ : ∀ x, π (π x) = x)
    (hπ' : ∀ x, π x ≠ x) (p : ι → ZMod 2) (Ω : ι → ι → R)
    (hΩ0 : ∀ i j, p i ≠ p j → Ω i j = 0)
    (hΩ : ∀ i j, Ω j i = ksgn R (p i) (p j) * Ω i j) (l : H → ι) :
    edgeWeight p Ω r' π l = koszul R r r' (fun x => p (l x)) * edgeWeight p Ω r π l := by
  unfold edgeWeight
  by_cases hq : ∀ x, p (l (π x)) = p (l x)
  · have ht := edgeRank_injective hr (π := π) hπ
    have ht' := edgeRank_injective hr' (π := π) hπ
    rw [← koszul_edgeRank_mul hr' hr π hπ hπ' p Ω hΩ l hq,
      ← koszul_mul ht' ht hr', ← koszul_mul ht hr hr']
    have h1 := koszul_mul_self (R := R) (edgeRank r' π) (edgeRank r π) (fun x => p (l x))
    linear_combination (koszul R (edgeRank r π) r (fun x => p (l x)) *
      koszul R r r' (fun x => p (l x)) *
      ∏ x : H, (if r x < r (π x) then Ω (l x) (l (π x)) else 1)) * h1
  · obtain ⟨x, hx⟩ := not_forall.mp hq
    have hz : ∀ s : H → ℕ, Function.Injective s →
        (∏ x : H, if s x < s (π x) then Ω (l x) (l (π x)) else 1) = 0 := by
      intro s hs
      rcases lt_or_gt_of_ne (fun e => hπ' x (hs e).symm) with h | h
      · exact Finset.prod_eq_zero (Finset.mem_univ x) (by rw [if_pos h, hΩ0 _ _ (Ne.symm hx)])
      · refine Finset.prod_eq_zero (Finset.mem_univ (π x)) ?_
        rw [hπ, if_pos h, hΩ0 _ _ hx]
    rw [hz r hr, hz r' hr', mul_zero, mul_zero, mul_zero]

/-- The Koszul sign of exchanging two neighbours in the row. -/
theorem koszul_swap_adjacent [DecidableEq H] {r : H → ℕ} (hr : Function.Injective r) {x y : H}
    (hxy : r y = r x + 1) (q : H → ZMod 2) :
    koszul R r (r ∘ Equiv.swap x y) q = ksgn R (q x) (q y) := by
  have hne : x ≠ y := fun e => by rw [e] at hxy; omega
  unfold koszul
  have key : ∀ u v : H, r u < r v → r (Equiv.swap x y v) < r (Equiv.swap x y u) →
      u = x ∧ v = y := by
    intro u v h1 h2
    by_cases hux : u = x
    · subst hux
      refine ⟨rfl, ?_⟩
      by_contra hvy
      have hvx : v ≠ u := fun e => by rw [e] at h1; omega
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hvx hvy] at h2
      have : r v ≠ r y := fun e => hvy (hr e)
      omega
    · by_cases huy : u = y
      · subst huy
        rw [Equiv.swap_apply_right] at h2
        by_cases hvx : v = x
        · subst hvx; omega
        · have hvy : v ≠ u := fun e => by rw [e] at h1; omega
          rw [Equiv.swap_apply_of_ne_of_ne hvx hvy] at h2
          omega
      · rw [Equiv.swap_apply_of_ne_of_ne hux huy] at h2
        by_cases hvx : v = x
        · subst hvx
          rw [Equiv.swap_apply_left] at h2
          have : r u ≠ r y := fun e => huy (hr e)
          omega
        · by_cases hvy : v = y
          · subst hvy
            rw [Equiv.swap_apply_right] at h2
            have : r u ≠ r x := fun e => hux (hr e)
            omega
          · rw [Equiv.swap_apply_of_ne_of_ne hvx hvy] at h2
            omega
  rw [Fintype.prod_eq_single x, Fintype.prod_eq_single y]
  · simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, ksgn]
    have h1 : r x < r y := by omega
    simp [h1]
  · intro v hv
    rw [if_neg]
    intro h
    exact hv (key x v h.1 h.2.1).2
  · intro u hu
    refine Finset.prod_eq_one fun v _ => ?_
    rw [if_neg]
    intro h
    exact hu (key u v h.1 h.2.1).1

/-- Exchanging two neighbours in the row multiplies the weight of a labelling by the Koszul sign
of their labels. -/
theorem edgeWeight_swap_adjacent [DecidableEq H] {r : H → ℕ} (hr : Function.Injective r)
    (π : Equiv.Perm H) (hπ : ∀ x, π (π x) = x) (hπ' : ∀ x, π x ≠ x) (p : ι → ZMod 2)
    (Ω : ι → ι → R) (hΩ0 : ∀ i j, p i ≠ p j → Ω i j = 0)
    (hΩ : ∀ i j, Ω j i = ksgn R (p i) (p j) * Ω i j) (l : H → ι) {x y : H}
    (hxy : r y = r x + 1) :
    edgeWeight p Ω (r ∘ Equiv.swap x y) π l =
      ksgn R (p (l x)) (p (l y)) * edgeWeight p Ω r π l := by
  rw [edgeWeight_reorder hr (hr.comp (Equiv.swap x y).injective) π hπ hπ' p Ω hΩ0 hΩ l,
    koszul_swap_adjacent hr hxy]

/-- The weight of the edges does not change when the half-edges are renamed. -/
theorem edgeWeight_comp {H' : Type*} [Fintype H'] (g : H' ≃ H) (p : ι → ZMod 2) (Ω : ι → ι → R)
    (r : H → ℕ) (π : H → H) (l : H → ι) :
    edgeWeight p Ω (r ∘ g) (g.symm ∘ π ∘ g) (l ∘ g) = edgeWeight p Ω r π l := by
  unfold edgeWeight
  rw [← koszul_comp g (edgeRank r π) r (fun x => p (l x)), ← Equiv.prod_comp g]
  have he : edgeRank (r ∘ g) (g.symm ∘ π ∘ g) = edgeRank r π ∘ g := by
    funext x
    simp [edgeRank]
  rw [he]
  simp
  rfl

/-- The weight of a labelling of the half-edges of a diagram transported along a bijection of the
half-edges is the weight of the pulled-back labelling in the pulled-back row. -/
theorem edgeWeight_map {V L W M : Type*} [Fintype V] [Fintype L] [Fintype W] [Fintype M]
    (e : HalfEdge V L ≃ HalfEdge W M) (D : Diagram V L) (p : ι → ZMod 2) (Ω : ι → ι → R)
    (r : HalfEdge W M → ℕ) (l : HalfEdge W M → ι) :
    edgeWeight p Ω r (D.map e).pair l = edgeWeight p Ω (r ∘ e) D.pair (l ∘ e) := by
  rw [← edgeWeight_comp e p Ω r (D.map e).pair l]
  congr 1
  funext x
  simp

/-- The rank of a half-edge, vertex by vertex and then the legs, determines the half-edge. -/
theorem rank_injective (n m : ℕ) : Function.Injective (rank (n := n) (m := m)) := by
  rintro (⟨v, i⟩ | l) (⟨w, j⟩ | k) h <;> simp only [rank] at h
  · have hv : v = w := Fin.ext (by omega)
    have hi : i = j := Fin.ext (by omega)
    rw [hv, hi]
  · omega
  · omega
  · have : l = k := Fin.ext (by omega)
    rw [this]

omit [Fintype H] in
/-- The exchange of `x` and `z` as a product of three exchanges through a third point `y`. -/
theorem swap_eq_mul_three [DecidableEq H] {x y z : H} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) : Equiv.swap x z = Equiv.swap x y * Equiv.swap x z * Equiv.swap y z := by
  ext u
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all

/-- The Koszul sign of exchanging two points of the row with one point between them. -/
theorem koszul_swap_two [DecidableEq H] {r : H → ℕ} (hr : Function.Injective r) {x y z : H}
    (hy : r y = r x + 1) (hz : r z = r x + 2) (q : H → ZMod 2) :
    koszul R r (r ∘ Equiv.swap x z) q =
      ksgn R (q x) (q y) * ksgn R (q x) (q z) * ksgn R (q y) (q z) := by
  have hxy : x ≠ y := fun e => by rw [e] at hy; omega
  have hxz : x ≠ z := fun e => by rw [e] at hz; omega
  have hyz : y ≠ z := fun e => by rw [e] at hy; omega
  have e : r ∘ Equiv.swap x z = ((r ∘ Equiv.swap x y) ∘ Equiv.swap x z) ∘ Equiv.swap y z := by
    conv_lhs => rw [swap_eq_mul_three hxy hxz hyz]
    rfl
  have h1 : Function.Injective (r ∘ Equiv.swap x y) := hr.comp (Equiv.injective _)
  have h2 : Function.Injective ((r ∘ Equiv.swap x y) ∘ Equiv.swap x z) :=
    h1.comp (Equiv.injective _)
  have h3 : Function.Injective (((r ∘ Equiv.swap x y) ∘ Equiv.swap x z) ∘ Equiv.swap y z) :=
    h2.comp (Equiv.injective _)
  have a1 : (r ∘ Equiv.swap x y) z = (r ∘ Equiv.swap x y) x + 1 := by
    simp only [Function.comp_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hxz.symm hyz.symm]
    omega
  have a2 : ((r ∘ Equiv.swap x y) ∘ Equiv.swap x z) z =
      ((r ∘ Equiv.swap x y) ∘ Equiv.swap x z) y + 1 := by
    simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hxy.symm hyz]
    omega
  rw [e, ← koszul_mul hr h2 h3, ← koszul_mul hr h1 h2, koszul_swap_adjacent hr hy,
    koszul_swap_adjacent h1 a1, koszul_swap_adjacent h2 a2]

/-- The Koszul sign of exchanging two points of the row with two points between them. -/
theorem koszul_swap_three [DecidableEq H] {r : H → ℕ} (hr : Function.Injective r)
    {x y₁ y₂ z : H} (hy₁ : r y₁ = r x + 1) (hy₂ : r y₂ = r x + 2) (hz : r z = r x + 3)
    (q : H → ZMod 2) :
    koszul R r (r ∘ Equiv.swap x z) q =
      ksgn R (q x) (q y₁) * (ksgn R (q x) (q y₂) * ksgn R (q x) (q z) * ksgn R (q y₂) (q z)) *
        ksgn R (q y₁) (q z) := by
  have hxy : x ≠ y₁ := fun e => by rw [e] at hy₁; omega
  have hxy₂ : x ≠ y₂ := fun e => by rw [e] at hy₂; omega
  have hxz : x ≠ z := fun e => by rw [e] at hz; omega
  have hyz : y₁ ≠ z := fun e => by rw [e] at hy₁; omega
  have hyy : y₁ ≠ y₂ := fun e => by rw [e] at hy₁; omega
  have hy₂z : y₂ ≠ z := fun e => by rw [e] at hy₂; omega
  have e : r ∘ Equiv.swap x z = ((r ∘ Equiv.swap x y₁) ∘ Equiv.swap x z) ∘ Equiv.swap y₁ z := by
    conv_lhs => rw [swap_eq_mul_three hxy hxz hyz]
    rfl
  have h1 : Function.Injective (r ∘ Equiv.swap x y₁) := hr.comp (Equiv.injective _)
  have h2 : Function.Injective ((r ∘ Equiv.swap x y₁) ∘ Equiv.swap x z) :=
    h1.comp (Equiv.injective _)
  have h3 : Function.Injective (((r ∘ Equiv.swap x y₁) ∘ Equiv.swap x z) ∘ Equiv.swap y₁ z) :=
    h2.comp (Equiv.injective _)
  have a1 : (r ∘ Equiv.swap x y₁) y₂ = (r ∘ Equiv.swap x y₁) x + 1 := by
    simp only [Function.comp_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hxy₂.symm hyy.symm]
    omega
  have a1' : (r ∘ Equiv.swap x y₁) z = (r ∘ Equiv.swap x y₁) x + 2 := by
    simp only [Function.comp_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hxz.symm hyz.symm]
    omega
  have a2 : ((r ∘ Equiv.swap x y₁) ∘ Equiv.swap x z) z =
      ((r ∘ Equiv.swap x y₁) ∘ Equiv.swap x z) y₁ + 1 := by
    simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hxy.symm hyz]
    omega
  rw [e, ← koszul_mul hr h2 h3, ← koszul_mul hr h1 h2, koszul_swap_adjacent hr hy₁,
    koszul_swap_two h1 a1 a1', koszul_swap_adjacent h2 a2]

/-- For coefficients that vanish between indices of different degrees, the weight of a labelling
is the product of the coefficients over the edges times the sign of the crossings of odd edges. -/
theorem edgeWeight_eq_crossSign_mul {r : H → ℕ} (hr : Function.Injective r) (π : Equiv.Perm H)
    (hπ : ∀ x, π (π x) = x) (hπ' : ∀ x, π x ≠ x) (p : ι → ZMod 2) (Ω : ι → ι → R)
    (hΩ0 : ∀ i j, p i ≠ p j → Ω i j = 0) (l : H → ι) :
    edgeWeight p Ω r π l = crossSign R r π (fun x => p (l x)) *
      ∏ x : H, if r x < r (π x) then Ω (l x) (l (π x)) else 1 := by
  unfold edgeWeight
  by_cases hq : ∀ x, p (l (π x)) = p (l x)
  · rw [crossSign_eq_koszul hr π hπ hπ' _ hq]
  · obtain ⟨x, hx⟩ := not_forall.mp hq
    have hz : (∏ x : H, if r x < r (π x) then Ω (l x) (l (π x)) else 1) = 0 := by
      rcases lt_or_gt_of_ne (fun e => hπ' x (hr e).symm) with h | h
      · exact Finset.prod_eq_zero (Finset.mem_univ x) (by rw [if_pos h, hΩ0 _ _ (Ne.symm hx)])
      · refine Finset.prod_eq_zero (Finset.mem_univ (π x)) ?_
        rw [hπ, if_pos h, hΩ0 _ _ hx]
    rw [hz, mul_zero, mul_zero]

/-- The weight of a labelling in which the two ends of an edge are neighbours in the row: the
labels `a`, `b` of these ends enter only through the coefficient `Ω a b`. -/
theorem edgeWeight_update_adjacent [DecidableEq H] {r : H → ℕ} (hr : Function.Injective r)
    (π : Equiv.Perm H) (hπ : ∀ x, π (π x) = x) (hπ' : ∀ x, π x ≠ x) (p : ι → ZMod 2)
    (Ω : ι → ι → R) (hΩ0 : ∀ i j, p i ≠ p j → Ω i j = 0) (l : H → ι)
    {x y : H} (hπx : π x = y) (hxy : r y = r x + 1) :
    ∃ C : R, ∀ a b : ι,
      edgeWeight p Ω r π (Function.update (Function.update l x a) y b) = Ω a b * C := by
  have hne : x ≠ y := fun e => by rw [e] at hxy; omega
  have hπy : π y = x := by rw [← hπx, hπ]
  refine ⟨crossSign R r π (fun z => p (l z)) *
    ∏ z ∈ Finset.univ.erase x, (if r z < r (π z) then Ω (l z) (l (π z)) else 1), fun a b => ?_⟩
  rw [edgeWeight_eq_crossSign_mul hr π hπ hπ' p Ω hΩ0]
  have hcross : crossSign R r π (fun z => p (Function.update (Function.update l x a) y b z)) =
      crossSign R r π (fun z => p (l z)) := by
    unfold crossSign
    refine Finset.prod_congr rfl fun u _ => Finset.prod_congr rfl fun v _ => ?_
    by_cases hc : r u < r v ∧ r v < r (π u) ∧ r (π u) < r (π v)
    · have hux : u ≠ x := fun e => by rw [e, hπx] at hc; omega
      have huy : u ≠ y := fun e => by rw [e, hπy] at hc; omega
      have hvx : v ≠ x := fun e => by rw [e, hπx] at hc; omega
      have hvy : v ≠ y := fun e => by rw [e, hπy] at hc; omega
      simp only [Function.update_of_ne huy, Function.update_of_ne hux, Function.update_of_ne hvy,
        Function.update_of_ne hvx]
    · rw [if_neg (fun h => hc ⟨h.1, h.2.1, h.2.2.1⟩), if_neg (fun h => hc ⟨h.1, h.2.1, h.2.2.1⟩)]
  rw [hcross, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x)]
  have hx1 : (if r x < r (π x) then Ω (Function.update (Function.update l x a) y b x)
      (Function.update (Function.update l x a) y b (π x)) else 1) = Ω a b := by
    rw [hπx, if_pos (by omega), Function.update_self, Function.update_of_ne hne,
      Function.update_self]
  have hrest : ∀ z ∈ Finset.univ.erase x,
      (if r z < r (π z) then Ω (Function.update (Function.update l x a) y b z)
        (Function.update (Function.update l x a) y b (π z)) else 1) =
      if r z < r (π z) then Ω (l z) (l (π z)) else 1 := by
    intro z hz
    have hzx : z ≠ x := Finset.ne_of_mem_erase hz
    by_cases hzy : z = y
    · rw [hzy, hπy, if_neg (by omega), if_neg (by omega)]
    · have h1 : π z ≠ x := fun e => hzy (by rw [← hπx, ← e, hπ])
      have h2 : π z ≠ y := fun e => hzx (by rw [← hπy, ← e, hπ])
      rw [Function.update_of_ne hzy, Function.update_of_ne hzx, Function.update_of_ne h2,
        Function.update_of_ne h1]
  rw [hx1, Finset.prod_congr rfl hrest]
  ring

/-- A sum over all functions vanishes when its partial sums over the values at two given points
vanish. -/
theorem sum_eq_zero_of_update₂ {α : Type*} [Fintype α] [DecidableEq α] [Fintype ι] {x y : α}
    (hxy : x ≠ y) (Φ : (α → ι) → R)
    (h : ∀ s : α → ι, ∑ a : ι, ∑ b : ι, Φ (Function.update (Function.update s x a) y b) = 0) :
    ∑ s : α → ι, Φ s = 0 := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨c⟩⟩
  · have : IsEmpty (α → ι) := ⟨fun s => hι.elim (s x)⟩
    exact Finset.sum_of_isEmpty _
  · set g : (α → ι) → (α → ι) := fun s => Function.update (Function.update s x c) y c with hg
    rw [← Finset.sum_fiberwise Finset.univ g Φ]
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases ht : g t = t
    · have hfib : ∀ s : α → ι, g s = t →
          Function.update (Function.update t x (s x)) y (s y) = s := by
        intro s hs
        funext z
        by_cases hzy : z = y
        · subst hzy; simp
        · by_cases hzx : z = x
          · subst hzx; simp [hzy]
          · rw [Function.update_of_ne hzy, Function.update_of_ne hzx, ← hs]
            simp [hg, hzy, hzx]
      have hmem : ∀ a b : ι, g (Function.update (Function.update t x a) y b) = t := by
        intro a b
        conv_rhs => rw [← ht]
        funext z
        simp only [hg]
        by_cases hzy : z = y
        · subst hzy; simp
        · by_cases hzx : z = x
          · subst hzx; simp [hzy]
          · simp [hzy, hzx]
      rw [← h t, ← Finset.sum_product']
      refine Finset.sum_nbij' (fun s => (s x, s y))
        (fun ab => Function.update (Function.update t x ab.1) y ab.2) ?_ ?_ ?_ ?_ ?_
      · intro s _
        exact Finset.mem_coe.mpr (Finset.mem_univ _)
      · intro ab _
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem ab.1 ab.2⟩)
      · intro s hs
        exact hfib s (Finset.mem_filter.mp (Finset.mem_coe.mp hs)).2
      · intro ab _
        simp [hxy]
      · intro s hs
        rw [hfib s (Finset.mem_filter.mp hs).2]
    · rw [Finset.sum_eq_zero]
      intro s hs
      exfalso
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      apply ht
      rw [← hs]
      funext z
      by_cases hzy : z = y
      · subst hzy; simp [hg]
      · by_cases hzx : z = x
        · subst hzx; simp [hg, hzy]
        · simp [hg, hzy, hzx]

section SuperStateSum

variable [Fintype ι] {n m : ℕ} (p : ι → ZMod 2) (Ω : ι → ι → R) (F : ι → ι → ι → R)

/-- The state sum of a diagram whose half-edges at the trivalent vertices are permuted: the
labellings are pulled back, and the weight changes by the Koszul sign of the permutation. -/
theorem superStateSum_map (hΩ0 : ∀ i j, p i ≠ p j → Ω i j = 0)
    (hΩ : ∀ i j, Ω j i = ksgn R (p i) (p j) * Ω i j) (D : Diagram (Fin n) (Fin m))
    (g₁ : Equiv.Perm (Fin n × Fin 3)) (a : Fin m → ι) :
    superStateSum p Ω F (D.map (Equiv.sumCongr g₁ (Equiv.refl (Fin m)))) a =
      ∑ s : Fin n × Fin 3 → ι,
        koszul R rank (rank ∘ Equiv.sumCongr g₁ (Equiv.refl (Fin m)))
            (fun x => p (Sum.elim s a x)) *
          edgeWeight p Ω rank D.pair (Sum.elim s a) *
          ∏ v : Fin n, F (s (g₁.symm (v, 0))) (s (g₁.symm (v, 1))) (s (g₁.symm (v, 2))) := by
  unfold superStateSum
  rw [← Equiv.sum_comp (Equiv.arrowCongr g₁ (Equiv.refl ι))]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [edgeWeight_map, edgeWeight_reorder (rank_injective n m)
    ((rank_injective n m).comp (Equiv.injective _)) D.pair D.pair_pair D.pair_ne p Ω hΩ0 hΩ]
  have h : (Sum.elim (Equiv.arrowCongr g₁ (Equiv.refl ι) s) a) ∘
      (Equiv.sumCongr g₁ (Equiv.refl (Fin m))) = Sum.elim s a := by
    funext x
    rcases x with x | x <;> simp [Equiv.arrowCongr]
  rw [h]
  rfl

/-- The exchange of two points of the left summand, extended by the identity. -/
theorem sumCongr_swap_refl {α β : Type*} [DecidableEq α] [DecidableEq β] (a b : α) :
    Equiv.sumCongr (Equiv.swap a b) (Equiv.refl β) = Equiv.swap (Sum.inl a) (Sum.inl b) := by
  ext x
  rcases x with x | x
  · simp only [Equiv.sumCongr_apply, Sum.map_inl, Equiv.swap_apply_def, Sum.inl.injEq]
    split_ifs <;> rfl
  · simp [Equiv.swap_apply_def]

/-- The half-edges at the vertices come before the legs. -/
theorem rank_inl_lt (v : Fin n) (i : Fin 3) :
    rank (Sum.inl (v, i) : HalfEdge (Fin n) (Fin m)) < 3 * n := by
  simp only [rank]; omega

/-- The legs come after the half-edges at the vertices. -/
theorem rank_inr_ge (l : Fin m) : 3 * n ≤ rank (Sum.inr l : HalfEdge (Fin n) (Fin m)) := by
  simp only [rank]; omega

/-- Renaming the trivalent vertices gives no sign when the three labels at every vertex have even
total degree. -/
theorem koszul_relabel (f : Equiv.Perm (Fin n)) (q : HalfEdge (Fin n) (Fin m) → ZMod 2)
    (hq : ∀ v : Fin n, q (Sum.inl (v, 0)) + q (Sum.inl (v, 1)) + q (Sum.inl (v, 2)) = 0) :
    koszul R rank (rank ∘ Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3)))
      (Equiv.refl (Fin m))) q = 1 := by
  unfold koszul
  set g := Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) (Equiv.refl (Fin m)) with hg
  set c : HalfEdge (Fin n) (Fin m) → HalfEdge (Fin n) (Fin m) → R := fun u v =>
    if rank u < rank v ∧ (rank ∘ g) v < (rank ∘ g) u ∧ q u = 1 ∧ q v = 1 then (-1 : R) else 1
    with hc
  have hleg1 : ∀ (u : HalfEdge (Fin n) (Fin m)) (l : Fin m), c u (Sum.inr l) = 1 := by
    intro u l
    rw [hc]
    beta_reduce
    rw [if_neg]
    rintro ⟨h1, h2, -⟩
    rcases u with ⟨v, i⟩ | k
    · have := rank_inl_lt (m := m) (f v) i
      have := rank_inr_ge (n := n) l
      simp only [hg, Function.comp_apply, Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl,
        Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply] at h2
      omega
    · simp only [hg, Function.comp_apply, Equiv.sumCongr_apply, Sum.map_inr,
        Equiv.refl_apply] at h2
      omega
  have hleg2 : ∀ (l : Fin m) (u : Fin n × Fin 3), c (Sum.inr l) (Sum.inl u) = 1 := by
    rintro l ⟨w, j⟩
    rw [hc]
    beta_reduce
    rw [if_neg]
    rintro ⟨h1, -⟩
    have := rank_inl_lt (m := m) w j
    have := rank_inr_ge (n := n) l
    omega
  have hslot : ∀ (v w : Fin n) (i j : Fin 3), c (Sum.inl (v, i)) (Sum.inl (w, j)) =
      if v < w ∧ f w < f v then ksgn R (q (Sum.inl (v, i))) (q (Sum.inl (w, j))) else 1 := by
    intro v w i j
    have hiff : (rank (Sum.inl (v, i) : HalfEdge (Fin n) (Fin m)) <
          rank (Sum.inl (w, j) : HalfEdge (Fin n) (Fin m)) ∧
        (rank ∘ g) (Sum.inl (w, j)) < (rank ∘ g) (Sum.inl (v, i))) ↔ (v < w ∧ f w < f v) := by
      simp only [hg, Function.comp_apply, Equiv.sumCongr_apply, Sum.map_inl,
        Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, rank, Fin.lt_def]
      by_cases hvw : v = w
      · subst hvw; omega
      · have h1 : (v : ℕ) ≠ w := fun e => hvw (Fin.ext e)
        have h2 : (f v : ℕ) ≠ f w := fun e => hvw (f.injective (Fin.ext e))
        omega
    rw [hc]
    beta_reduce
    by_cases h : v < w ∧ f w < f v
    · have h' := hiff.mpr h
      rw [if_pos h]
      unfold ksgn
      by_cases hq1 : q (Sum.inl (v, i)) = 1 ∧ q (Sum.inl (w, j)) = 1
      · rw [if_pos ⟨h'.1, h'.2, hq1.1, hq1.2⟩, if_pos hq1]
      · rw [if_neg (fun hh => hq1 ⟨hh.2.2.1, hh.2.2.2⟩), if_neg hq1]
    · rw [if_neg h, if_neg (fun hh => h (hiff.mp ⟨hh.1, hh.2.1⟩))]
  have hL : ∀ x : Fin n × Fin 3, (∏ v : HalfEdge (Fin n) (Fin m), c (Sum.inl x) v) =
      ∏ w : Fin n, ∏ j : Fin 3, (if x.1 < w ∧ f w < f x.1 then
        ksgn R (q (Sum.inl x)) (q (Sum.inl (w, j))) else 1) := by
    intro x
    rw [Fintype.prod_sum_type, Finset.prod_eq_one (fun k _ => hleg1 (Sum.inl x) k), mul_one,
      Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun w _ => Finset.prod_congr rfl fun j _ => hslot x.1 w x.2 j
  have hR : (∏ l : Fin m, ∏ v : HalfEdge (Fin n) (Fin m), c (Sum.inr l) v) = 1 := by
    refine Finset.prod_eq_one fun l _ => ?_
    rw [Fintype.prod_sum_type, Finset.prod_eq_one (fun u _ => hleg2 l u),
      Finset.prod_eq_one (fun k _ => hleg1 (Sum.inr l) k), one_mul]
  rw [Fintype.prod_sum_type, hR, mul_one, Finset.prod_congr rfl (fun x _ => hL x),
    Fintype.prod_prod_type]
  refine Finset.prod_eq_one fun v _ => ?_
  rw [Finset.prod_comm]
  refine Finset.prod_eq_one fun w _ => ?_
  by_cases h : v < w ∧ f w < f v
  · simp only [if_pos h, Fin.prod_univ_three, ← ksgn_add_right, hq w, ksgn_zero_right, mul_one]
  · simp only [if_neg h, Finset.prod_const_one]

variable (hΩ0 : ∀ i j, p i ≠ p j → Ω i j = 0) (hΩ : ∀ i j, Ω j i = ksgn R (p i) (p j) * Ω i j)
  (hF0 : ∀ i j k, p i + p j + p k ≠ 0 → F i j k = 0)
  (hF01 : ∀ i j k, F j i k = -(ksgn R (p i) (p j) * F i j k))
  (hF12 : ∀ i j k, F i k j = -(ksgn R (p j) (p k) * F i j k))

include hΩ0 hΩ hF0 in
/-- The state sum does not depend on the names of the trivalent vertices. -/
theorem superStateSum_relabel (D : Diagram (Fin n) (Fin m)) (f : Equiv.Perm (Fin n))
    (a : Fin m → ι) : superStateSum p Ω F (D.relabel f) a = superStateSum p Ω F D a := by
  have h1 := superStateSum_map p Ω F hΩ0 hΩ D (Equiv.prodCongr f (Equiv.refl (Fin 3))) a
  rw [show D.relabel f = D.map (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3)))
    (Equiv.refl (Fin m))) from rfl, h1]
  unfold superStateSum
  refine Finset.sum_congr rfl fun s _ => ?_
  have hprod : (∏ v : Fin n, F (s ((Equiv.prodCongr f (Equiv.refl (Fin 3))).symm (v, 0)))
      (s ((Equiv.prodCongr f (Equiv.refl (Fin 3))).symm (v, 1)))
      (s ((Equiv.prodCongr f (Equiv.refl (Fin 3))).symm (v, 2)))) =
      ∏ v : Fin n, F (s (v, 0)) (s (v, 1)) (s (v, 2)) := by
    rw [← Equiv.prod_comp f]
    simp
  rw [hprod]
  by_cases h : ∀ v : Fin n, p (s (v, 0)) + p (s (v, 1)) + p (s (v, 2)) = 0
  · rw [koszul_relabel f _ h, one_mul]
  · obtain ⟨v, hv⟩ := not_forall.mp h
    have hz : (∏ v : Fin n, F (s (v, 0)) (s (v, 1)) (s (v, 2))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ v) (hF0 _ _ _ hv)
    rw [hz, mul_zero, mul_zero]

include hΩ0 hΩ hF01 hF12 in
/-- Exchanging two neighbouring half-edges at a trivalent vertex changes the sign of the state
sum. -/
theorem superStateSum_swap_adjacent (D : Diagram (Fin n) (Fin m)) (v : Fin n) {i j : Fin 3}
    (hij : (j : ℕ) = i + 1) (a : Fin m → ι) :
    superStateSum p Ω F (D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))) a =
      -superStateSum p Ω F D a := by
  have h1 := superStateSum_map p Ω F hΩ0 hΩ D (Equiv.swap (v, i) (v, j)) a
  rw [sumCongr_swap_refl] at h1
  rw [show D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j))) =
    D.map (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j))) from rfl, h1]
  unfold superStateSum
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [koszul_swap_adjacent (rank_injective n m) (by simp only [rank]; omega), Equiv.symm_swap]
  have hprod : (∏ w : Fin n, F (s (Equiv.swap (v, i) (v, j) (w, 0)))
      (s (Equiv.swap (v, i) (v, j) (w, 1))) (s (Equiv.swap (v, i) (v, j) (w, 2)))) =
      -(ksgn R (p (s (v, i))) (p (s (v, j))) * ∏ w : Fin n, F (s (w, 0)) (s (w, 1)) (s (w, 2))) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v),
      ← Finset.mul_prod_erase Finset.univ (fun w => F (s (w, 0)) (s (w, 1)) (s (w, 2)))
        (Finset.mem_univ v)]
    have hrest : ∀ w ∈ Finset.univ.erase v, F (s (Equiv.swap (v, i) (v, j) (w, 0)))
        (s (Equiv.swap (v, i) (v, j) (w, 1))) (s (Equiv.swap (v, i) (v, j) (w, 2))) =
        F (s (w, 0)) (s (w, 1)) (s (w, 2)) := by
      intro w hw
      have hwv : w ≠ v := Finset.ne_of_mem_erase hw
      have hne : ∀ k l : Fin 3, (w, k) ≠ (v, l) := fun k l e => hwv (congrArg Prod.fst e)
      rw [Equiv.swap_apply_of_ne_of_ne (hne _ _) (hne _ _),
        Equiv.swap_apply_of_ne_of_ne (hne _ _) (hne _ _),
        Equiv.swap_apply_of_ne_of_ne (hne _ _) (hne _ _)]
    rw [Finset.prod_congr rfl hrest]
    have hv : F (s (Equiv.swap (v, i) (v, j) (v, 0))) (s (Equiv.swap (v, i) (v, j) (v, 1)))
        (s (Equiv.swap (v, i) (v, j) (v, 2))) =
        -(ksgn R (p (s (v, i))) (p (s (v, j))) * F (s (v, 0)) (s (v, 1)) (s (v, 2))) := by
      fin_cases i <;> fin_cases j <;> simp at hij
      · have e0 : Equiv.swap ((v, 0) : Fin n × Fin 3) (v, 1) (v, 0) = (v, 1) :=
          Equiv.swap_apply_left _ _
        have e1 : Equiv.swap ((v, 0) : Fin n × Fin 3) (v, 1) (v, 1) = (v, 0) :=
          Equiv.swap_apply_right _ _
        have e2 : Equiv.swap ((v, 0) : Fin n × Fin 3) (v, 1) (v, 2) = (v, 2) :=
          Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
        simp only [Fin.zero_eta, Fin.mk_one, e0, e1, e2]
        exact hF01 _ _ _
      · have e0 : Equiv.swap ((v, 1) : Fin n × Fin 3) (v, 2) (v, 0) = (v, 0) :=
          Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
        have e1 : Equiv.swap ((v, 1) : Fin n × Fin 3) (v, 2) (v, 1) = (v, 2) :=
          Equiv.swap_apply_left _ _
        have e2 : Equiv.swap ((v, 1) : Fin n × Fin 3) (v, 2) (v, 2) = (v, 1) :=
          Equiv.swap_apply_right _ _
        simp only [Fin.mk_one, Fin.reduceFinMk, e0, e1, e2]
        exact hF12 _ _ _
    rw [hv]
    ring
  rw [hprod]
  have hk := ksgn_mul_self (R := R) (p (s (v, i))) (p (s (v, j)))
  simp only [Sum.elim_inl]
  linear_combination (-(edgeWeight p Ω rank (⇑D.pair) (Sum.elim s a) *
    ∏ w : Fin n, F (s (w, 0)) (s (w, 1)) (s (w, 2)))) * hk

include hΩ0 hΩ hF01 hF12 in
/-- AS: exchanging two half-edges at a trivalent vertex changes the sign of the state sum. -/
theorem superStateSum_swap_slots (D : Diagram (Fin n) (Fin m)) (v : Fin n) {i j : Fin 3}
    (hij : i ≠ j) (a : Fin m → ι) :
    superStateSum p Ω F (D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))) a =
      -superStateSum p Ω F D a := by
  have h01 := fun D' : Diagram (Fin n) (Fin m) =>
    superStateSum_swap_adjacent p Ω F hΩ0 hΩ hF01 hF12 D' v (i := 0) (j := 1) (by simp) a
  have h12 := fun D' : Diagram (Fin n) (Fin m) =>
    superStateSum_swap_adjacent p Ω F hΩ0 hΩ hF01 hF12 D' v (i := 1) (j := 2) (by simp) a
  have h02 : superStateSum p Ω F (D.conj (Equiv.swap (Sum.inl (v, 0)) (Sum.inl (v, 2)))) a =
      -superStateSum p Ω F D a := by
    have e : Equiv.swap (Sum.inl (v, (0 : Fin 3)) : HalfEdge (Fin n) (Fin m)) (Sum.inl (v, 2)) =
        Equiv.swap (Sum.inl (v, 0)) (Sum.inl (v, 1)) * Equiv.swap (Sum.inl (v, 1)) (Sum.inl (v, 2))
          * Equiv.swap (Sum.inl (v, 0)) (Sum.inl (v, 1)) := by
      have h := Equiv.swap_mul_swap_mul_swap
        (x := (Sum.inl (v, (2 : Fin 3)) : HalfEdge (Fin n) (Fin m))) (y := Sum.inl (v, 1))
        (z := Sum.inl (v, 0)) (by simp) (by simp)
      rw [← h, Equiv.swap_comm (Sum.inl (v, 1)) (Sum.inl (v, 0)),
        Equiv.swap_comm (Sum.inl (v, 2)) (Sum.inl (v, 1))]
    rw [e, conj_mul, conj_mul, h01, h12, h01, neg_neg]
  have key : ∀ i j : Fin 3, i ≠ j → (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨
      (i = 2 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) := by decide
  rcases key i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h01 D
  · rw [Equiv.swap_comm]; exact h01 D
  · exact h12 D
  · rw [Equiv.swap_comm]; exact h12 D
  · exact h02
  · rw [Equiv.swap_comm]; exact h02

include hΩ0 hΩ in
/-- The state sum of a diagram in which two half-edges at trivalent vertices have exchanged their
partners. -/
theorem superStateSum_conj_swap (D : Diagram (Fin n) (Fin m)) (y z : Fin n × Fin 3)
    (a : Fin m → ι) :
    superStateSum p Ω F (D.conj (Equiv.swap (Sum.inl y) (Sum.inl z))) a =
      ∑ s : Fin n × Fin 3 → ι,
        koszul R rank (rank ∘ Equiv.swap (Sum.inl y : HalfEdge (Fin n) (Fin m)) (Sum.inl z))
            (fun x => p (Sum.elim s a x)) *
          edgeWeight p Ω rank D.pair (Sum.elim s a) *
          ∏ v : Fin n, F (s (Equiv.swap y z (v, 0))) (s (Equiv.swap y z (v, 1)))
            (s (Equiv.swap y z (v, 2))) := by
  have h1 := superStateSum_map p Ω F hΩ0 hΩ D (Equiv.swap y z) a
  rw [sumCongr_swap_refl, Equiv.symm_swap] at h1
  exact h1

omit [Fintype ι] in
/-- A product over all vertices with the factors of two of them taken out. -/
theorem prod_two_erase (G : Fin n → R) {v w : Fin n} (hvw : v ≠ w) :
    ∏ u : Fin n, G u = G v * G w * ∏ u ∈ (Finset.univ.erase v).erase w, G u := by
  rw [← Finset.mul_prod_erase Finset.univ G (Finset.mem_univ v),
    ← Finset.mul_prod_erase (Finset.univ.erase v) G
      (Finset.mem_erase.mpr ⟨hvw.symm, Finset.mem_univ w⟩), mul_assoc]

omit [Fintype ι] in
/-- Two distinct numbers below `n` can be moved to `0` and `1` by a permutation. -/
theorem exists_perm_succ {n : ℕ} {v w : Fin n} (hvw : v ≠ w) :
    ∃ f : Equiv.Perm (Fin n), ((f w : Fin n) : ℕ) = (f v : Fin n) + 1 := by
  have hn : 2 ≤ n := by
    have h1 := v.isLt
    have h2 := w.isLt
    have h3 : (v : ℕ) ≠ w := fun e => hvw (Fin.ext e)
    omega
  have hz : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
  refine ⟨Equiv.swap (Equiv.swap v ⟨0, by omega⟩ w) ⟨1, by omega⟩ * Equiv.swap v ⟨0, by omega⟩, ?_⟩
  have hfv : (Equiv.swap (Equiv.swap v ⟨0, by omega⟩ w) ⟨1, by omega⟩ *
      Equiv.swap v ⟨0, by omega⟩ : Equiv.Perm (Fin n)) v = ⟨0, by omega⟩ := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    refine Equiv.swap_apply_of_ne_of_ne ?_ hz
    intro e
    have h : Equiv.swap v (⟨0, by omega⟩ : Fin n) v = Equiv.swap v ⟨0, by omega⟩ w := by
      rw [Equiv.swap_apply_left]
      exact e
    exact hvw (Equiv.injective _ h)
  have hfw : (Equiv.swap (Equiv.swap v ⟨0, by omega⟩ w) ⟨1, by omega⟩ *
      Equiv.swap v ⟨0, by omega⟩ : Equiv.Perm (Fin n)) w = ⟨1, by omega⟩ := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  rw [hfv, hfw]

include hΩ0 hΩ in
/-- IHX for the state sum, for two trivalent vertices that follow each other. -/
theorem superStateSum_ihx_aux
    (hJ : ∀ i j k l : ι, ∑ a : ι, ∑ b : ι, ksgn R (p a) (p i) * ksgn R (p a) (p j) * Ω a b *
      (F a i j * F b k l -
        ksgn R (p j) (p b) * ksgn R (p j) (p k) * ksgn R (p b) (p k) * (F a i k * F b j l) -
        ksgn R (p j) (p b) * (ksgn R (p j) (p k) * ksgn R (p j) (p l) * ksgn R (p k) (p l)) *
          ksgn R (p b) (p l) * (F a i l * F b k j)) = 0)
    (D : Diagram (Fin n) (Fin m)) {v w : Fin n} (hw : (w : ℕ) = v + 1)
    (hD : D.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (a : Fin m → ι) :
    superStateSum p Ω F D a =
      superStateSum p Ω F (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))) a +
        superStateSum p Ω F (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))) a := by
  have hvw : v ≠ w := fun e => by rw [e] at hw; omega
  rw [superStateSum_conj_swap p Ω F hΩ0 hΩ, superStateSum_conj_swap p Ω F hΩ0 hΩ]
  unfold superStateSum
  rw [← Finset.sum_add_distrib, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  refine sum_eq_zero_of_update₂ (x := (v, (0 : Fin 3))) (y := (w, (0 : Fin 3))) (by simp [hvw]) _
    fun s => ?_
  -- the six half-edges at the two vertices
  set x₀ : HalfEdge (Fin n) (Fin m) := Sum.inl (v, 0) with hx₀
  set x₁ : HalfEdge (Fin n) (Fin m) := Sum.inl (v, 1) with hx₁
  set x₂ : HalfEdge (Fin n) (Fin m) := Sum.inl (v, 2) with hx₂
  set x₃ : HalfEdge (Fin n) (Fin m) := Sum.inl (w, 0) with hx₃
  set x₄ : HalfEdge (Fin n) (Fin m) := Sum.inl (w, 1) with hx₄
  set x₅ : HalfEdge (Fin n) (Fin m) := Sum.inl (w, 2) with hx₅
  have r₀ : rank x₀ = 3 * v := by simp [hx₀, rank]
  have r₁ : rank x₁ = 3 * v + 1 := by simp [hx₁, rank]
  have r₂ : rank x₂ = 3 * v + 2 := by simp [hx₂, rank]
  have r₃ : rank x₃ = 3 * v + 3 := by simp [hx₃, rank]; omega
  have r₄ : rank x₄ = 3 * v + 4 := by simp [hx₄, rank]; omega
  have r₅ : rank x₅ = 3 * v + 5 := by simp [hx₅, rank]; omega
  have hrk := rank_injective n m
  have h01 : x₀ ≠ x₁ := fun e => by rw [e] at r₀; omega
  have h02 : x₀ ≠ x₂ := fun e => by rw [e] at r₀; omega
  have h03 : x₀ ≠ x₃ := fun e => by rw [e] at r₀; omega
  have h12 : x₁ ≠ x₂ := fun e => by rw [e] at r₁; omega
  have h13 : x₁ ≠ x₃ := fun e => by rw [e] at r₁; omega
  have h23 : x₂ ≠ x₃ := fun e => by rw [e] at r₂; omega
  -- the row in which the ends of the edge from `v` to `w` are neighbours
  have hr₁ : Function.Injective (rank ∘ Equiv.swap x₀ x₁) := hrk.comp (Equiv.injective _)
  have a1 : (rank ∘ Equiv.swap x₀ x₁) x₂ = (rank ∘ Equiv.swap x₀ x₁) x₀ + 1 := by
    simp only [Function.comp_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm]
    omega
  have a2 : ((rank ∘ Equiv.swap x₀ x₁) ∘ Equiv.swap x₀ x₂) x₃ =
      ((rank ∘ Equiv.swap x₀ x₁) ∘ Equiv.swap x₀ x₂) x₀ + 1 := by
    simp only [Function.comp_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne h03.symm h23.symm,
      Equiv.swap_apply_of_ne_of_ne h03.symm h13.symm,
      Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm]
    omega
  obtain ⟨C, hC⟩ := edgeWeight_update_adjacent
    (r := (rank ∘ Equiv.swap x₀ x₁) ∘ Equiv.swap x₀ x₂) (hr₁.comp (Equiv.injective _)) D.pair
    D.pair_pair D.pair_ne p Ω hΩ0 (Sum.elim s a) hD a2
  -- the values of a labelling changed at the two ends of the edge
  have hs0 : ∀ a' b' : ι, Function.update (Function.update s (v, 0) a') (w, 0) b' (v, 0) = a' := by
    intro a' b'
    simp [hvw]
  have hs3 : ∀ a' b' : ι, Function.update (Function.update s (v, 0) a') (w, 0) b' (w, 0) = b' := by
    intro a' b'
    simp
  have hs : ∀ (a' b' : ι) (u : Fin n) (c : Fin 3), ¬(u = v ∧ c = 0) → ¬(u = w ∧ c = 0) →
      Function.update (Function.update s (v, 0) a') (w, 0) b' (u, c) = s (u, c) := by
    intro a' b' u c h1 h2
    simp [h1, h2]
  have hW : ∀ a' b' : ι, edgeWeight p Ω rank D.pair
      (Sum.elim (Function.update (Function.update s (v, 0) a') (w, 0) b') a) =
      ksgn R (p a') (p (s (v, 1))) * ksgn R (p a') (p (s (v, 2))) * (Ω a' b' * C) := by
    intro a' b'
    have hL : Sum.elim (Function.update (Function.update s (v, 0) a') (w, 0) b') a =
        Function.update (Function.update (Sum.elim s a) x₀ a') x₃ b' := by
      rw [Sum.elim_update_left, Sum.elim_update_left]
    rw [hL]
    have e1 := edgeWeight_swap_adjacent hrk D.pair D.pair_pair D.pair_ne p Ω hΩ0 hΩ
      (Function.update (Function.update (Sum.elim s a) x₀ a') x₃ b') (x := x₀) (y := x₁)
      (by omega)
    have e2 := edgeWeight_swap_adjacent hr₁ D.pair D.pair_pair D.pair_ne p Ω hΩ0 hΩ
      (Function.update (Function.update (Sum.elim s a) x₀ a') x₃ b') (x := x₀) (y := x₂) a1
    rw [hC a' b', e1] at e2
    have v0 : Function.update (Function.update (Sum.elim s a) x₀ a') x₃ b' x₀ = a' := by
      rw [Function.update_of_ne h03, Function.update_self]
    have v1 : Function.update (Function.update (Sum.elim s a) x₀ a') x₃ b' x₁ = s (v, 1) := by
      rw [Function.update_of_ne h13, Function.update_of_ne h01.symm]
      rfl
    have v2 : Function.update (Function.update (Sum.elim s a) x₀ a') x₃ b' x₂ = s (v, 2) := by
      rw [Function.update_of_ne h23, Function.update_of_ne h02.symm]
      rfl
    rw [v0, v1, v2] at e2
    have k1 := ksgn_mul_self (R := R) (p a') (p (s (v, 1)))
    have k2 := ksgn_mul_self (R := R) (p a') (p (s (v, 2)))
    linear_combination (-(ksgn R (p a') (p (s (v, 1))) * ksgn R (p a') (p (s (v, 2))))) * e2 -
      (edgeWeight p Ω rank (⇑D.pair)
        (Function.update (Function.update (Sum.elim s a) x₀ a') x₃ b') *
        ksgn R (p a') (p (s (v, 1))) * ksgn R (p a') (p (s (v, 1)))) * k2 -
      edgeWeight p Ω rank (⇑D.pair)
        (Function.update (Function.update (Sum.elim s a) x₀ a') x₃ b') * k1
  -- the Koszul signs of the two exchanges
  have hK1 : ∀ a' b' : ι, koszul R rank (rank ∘ Equiv.swap x₂ x₄) (fun x =>
      p (Sum.elim (Function.update (Function.update s (v, 0) a') (w, 0) b') a x)) =
      ksgn R (p (s (v, 2))) (p b') * ksgn R (p (s (v, 2))) (p (s (w, 1))) *
        ksgn R (p b') (p (s (w, 1))) := by
    intro a' b'
    rw [koszul_swap_two hrk (x := x₂) (y := x₃) (z := x₄) (by omega) (by omega)]
    simp only [hx₂, hx₃, hx₄, Sum.elim_inl]
    rw [hs3, hs a' b' v 2 (by simp) (by simp), hs a' b' w 1 (by simp) (by simp)]
  have hK2 : ∀ a' b' : ι, koszul R rank (rank ∘ Equiv.swap x₂ x₅) (fun x =>
      p (Sum.elim (Function.update (Function.update s (v, 0) a') (w, 0) b') a x)) =
      ksgn R (p (s (v, 2))) (p b') * (ksgn R (p (s (v, 2))) (p (s (w, 1))) *
        ksgn R (p (s (v, 2))) (p (s (w, 2))) * ksgn R (p (s (w, 1))) (p (s (w, 2)))) *
        ksgn R (p b') (p (s (w, 2))) := by
    intro a' b'
    rw [koszul_swap_three hrk (x := x₂) (y₁ := x₃) (y₂ := x₄) (z := x₅) (by omega) (by omega)
      (by omega)]
    simp only [hx₂, hx₃, hx₄, hx₅, Sum.elim_inl]
    rw [hs3, hs a' b' v 2 (by simp) (by simp), hs a' b' w 1 (by simp) (by simp),
      hs a' b' w 2 (by simp) (by simp)]
  -- the products over the vertices
  set Prest := ∏ u ∈ (Finset.univ.erase v).erase w, F (s (u, 0)) (s (u, 1)) (s (u, 2))
    with hPrest
  have hP0 : ∀ a' b' : ι, (∏ u : Fin n,
      F (Function.update (Function.update s (v, 0) a') (w, 0) b' (u, 0))
        (Function.update (Function.update s (v, 0) a') (w, 0) b' (u, 1))
        (Function.update (Function.update s (v, 0) a') (w, 0) b' (u, 2))) =
      F a' (s (v, 1)) (s (v, 2)) * F b' (s (w, 1)) (s (w, 2)) * Prest := by
    intro a' b'
    rw [prod_two_erase _ hvw, hs0, hs3, hs a' b' v 1 (by simp) (by simp),
      hs a' b' v 2 (by simp) (by simp), hs a' b' w 1 (by simp) (by simp),
      hs a' b' w 2 (by simp) (by simp)]
    congr 1
    refine Finset.prod_congr rfl fun u hu => ?_
    have hu1 : u ≠ w := Finset.ne_of_mem_erase hu
    have hu2 : u ≠ v := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu)
    rw [hs a' b' u 0 (by simp [hu2]) (by simp [hu1]), hs a' b' u 1 (by simp) (by simp),
      hs a' b' u 2 (by simp) (by simp)]
  have hPsw : ∀ (j : Fin 3) (_ : j ≠ 0) (k' : Fin 3) (_ : k' ≠ 0) (_ : k' ≠ j) (a' b' : ι), (∏ u : Fin n,
      F (Function.update (Function.update s (v, 0) a') (w, 0) b'
          (Equiv.swap (v, (2 : Fin 3)) (w, j) (u, 0)))
        (Function.update (Function.update s (v, 0) a') (w, 0) b'
          (Equiv.swap (v, (2 : Fin 3)) (w, j) (u, 1)))
        (Function.update (Function.update s (v, 0) a') (w, 0) b'
          (Equiv.swap (v, (2 : Fin 3)) (w, j) (u, 2)))) =
      F a' (s (v, 1)) (s (w, j)) *
        F b' (if j = 1 then s (v, 2) else s (w, 1)) (if j = 1 then s (w, 2) else s (v, 2)) *
        Prest := by
    intro j hj k' hk' hk'j a' b'
    have e0 : Equiv.swap ((v, 2) : Fin n × Fin 3) (w, j) (v, 0) = (v, 0) :=
      Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [hvw])
    have e1 : Equiv.swap ((v, 2) : Fin n × Fin 3) (w, j) (v, 1) = (v, 1) :=
      Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [hvw])
    have e2 : Equiv.swap ((v, 2) : Fin n × Fin 3) (w, j) (v, 2) = (w, j) :=
      Equiv.swap_apply_left _ _
    have e3 : Equiv.swap ((v, 2) : Fin n × Fin 3) (w, j) (w, 0) = (w, 0) :=
      Equiv.swap_apply_of_ne_of_ne (by simp [hvw.symm]) (by simp [hj.symm])
    have e4 : Equiv.swap ((v, 2) : Fin n × Fin 3) (w, j) (w, j) = (v, 2) :=
      Equiv.swap_apply_right _ _
    have e5 : Equiv.swap ((v, 2) : Fin n × Fin 3) (w, j) (w, k') = (w, k') :=
      Equiv.swap_apply_of_ne_of_ne (by simp [hvw.symm]) (by simp [hk'j])
    rw [prod_two_erase _ hvw, e0, e1, e2, e3, hs0, hs3, hs a' b' v 1 (by simp) (by simp),
      hs a' b' w j (by simp [hvw.symm]) (by simp [hj])]
    have hw12 : F (b') (Function.update (Function.update s (v, 0) a') (w, 0) b'
          (Equiv.swap (v, (2 : Fin 3)) (w, j) (w, 1)))
        (Function.update (Function.update s (v, 0) a') (w, 0) b'
          (Equiv.swap (v, (2 : Fin 3)) (w, j) (w, 2))) =
        F b' (if j = 1 then s (v, 2) else s (w, 1)) (if j = 1 then s (w, 2) else s (v, 2)) := by
      have key3 : ∀ j k' : Fin 3, j ≠ 0 → k' ≠ 0 → k' ≠ j →
          (j = 1 ∧ k' = 2) ∨ (j = 2 ∧ k' = 1) := by decide
      rcases key3 j k' hj hk' hk'j with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [e4, e5, hs a' b' v 2 (by simp) (by simp), hs a' b' w 2 (by simp) (by simp)]
        simp
      · rw [e4, e5, hs a' b' v 2 (by simp) (by simp), hs a' b' w 1 (by simp) (by simp)]
        simp
    rw [hw12]
    congr 1
    refine Finset.prod_congr rfl fun u hu => ?_
    have hu1 : u ≠ w := Finset.ne_of_mem_erase hu
    have hu2 : u ≠ v := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu)
    have e6 : ∀ c : Fin 3, Equiv.swap ((v, 2) : Fin n × Fin 3) (w, j) (u, c) = (u, c) :=
      fun c => Equiv.swap_apply_of_ne_of_ne (by simp [hu2]) (by simp [hu1])
    rw [e6, e6, e6, hs a' b' u 0 (by simp [hu2]) (by simp [hu1]), hs a' b' u 1 (by simp) (by simp),
      hs a' b' u 2 (by simp) (by simp)]
  have hP1 := hPsw 1 (by decide) 2 (by decide) (by decide)
  have hP2 := hPsw 2 (by decide) 1 (by decide) (by decide)
  simp only [if_true, show ((2 : Fin 3) = 1) = False from by simp, if_false] at hP1 hP2
  have key : ∀ a' b' : ι,
      edgeWeight p Ω rank (⇑D.pair)
          (Sum.elim (Function.update (Function.update s (v, 0) a') (w, 0) b') a) *
        (∏ u : Fin n, F (Function.update (Function.update s (v, 0) a') (w, 0) b' (u, 0))
          (Function.update (Function.update s (v, 0) a') (w, 0) b' (u, 1))
          (Function.update (Function.update s (v, 0) a') (w, 0) b' (u, 2))) -
      ((koszul R rank (rank ∘ ⇑(Equiv.swap x₂ x₄)) fun x =>
            p (Sum.elim (Function.update (Function.update s (v, 0) a') (w, 0) b') a x)) *
          edgeWeight p Ω rank (⇑D.pair)
            (Sum.elim (Function.update (Function.update s (v, 0) a') (w, 0) b') a) *
          (∏ u : Fin n, F (Function.update (Function.update s (v, 0) a') (w, 0) b'
              (Equiv.swap (v, (2 : Fin 3)) (w, 1) (u, 0)))
            (Function.update (Function.update s (v, 0) a') (w, 0) b'
              (Equiv.swap (v, (2 : Fin 3)) (w, 1) (u, 1)))
            (Function.update (Function.update s (v, 0) a') (w, 0) b'
              (Equiv.swap (v, (2 : Fin 3)) (w, 1) (u, 2)))) +
        (koszul R rank (rank ∘ ⇑(Equiv.swap x₂ x₅)) fun x =>
            p (Sum.elim (Function.update (Function.update s (v, 0) a') (w, 0) b') a x)) *
          edgeWeight p Ω rank (⇑D.pair)
            (Sum.elim (Function.update (Function.update s (v, 0) a') (w, 0) b') a) *
          (∏ u : Fin n, F (Function.update (Function.update s (v, 0) a') (w, 0) b'
              (Equiv.swap (v, (2 : Fin 3)) (w, 2) (u, 0)))
            (Function.update (Function.update s (v, 0) a') (w, 0) b'
              (Equiv.swap (v, (2 : Fin 3)) (w, 2) (u, 1)))
            (Function.update (Function.update s (v, 0) a') (w, 0) b'
              (Equiv.swap (v, (2 : Fin 3)) (w, 2) (u, 2))))) =
      C * Prest * (ksgn R (p a') (p (s (v, 1))) * ksgn R (p a') (p (s (v, 2))) * Ω a' b' *
        (F a' (s (v, 1)) (s (v, 2)) * F b' (s (w, 1)) (s (w, 2)) -
          ksgn R (p (s (v, 2))) (p b') * ksgn R (p (s (v, 2))) (p (s (w, 1))) *
            ksgn R (p b') (p (s (w, 1))) * (F a' (s (v, 1)) (s (w, 1)) * F b' (s (v, 2)) (s (w, 2))) -
          ksgn R (p (s (v, 2))) (p b') * (ksgn R (p (s (v, 2))) (p (s (w, 1))) *
            ksgn R (p (s (v, 2))) (p (s (w, 2))) * ksgn R (p (s (w, 1))) (p (s (w, 2)))) *
            ksgn R (p b') (p (s (w, 2))) *
            (F a' (s (v, 1)) (s (w, 2)) * F b' (s (w, 1)) (s (v, 2))))) := by
    intro a' b'
    rw [hW, hP0, hP1, hP2, hK1, hK2]
    ring
  rw [Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => key a' b']
  simp_rw [← Finset.mul_sum]
  rw [hJ, mul_zero]

include hΩ0 hΩ hF0 in
/-- IHX for the state sum: for an edge joining slot `0` of `v` to slot `0` of another vertex `w`,
the state sum is the sum of the state sums of the two diagrams in which slot `2` of `v` has
exchanged partners with slot `1`, respectively slot `2`, of `w`. -/
theorem superStateSum_ihx
    (hJ : ∀ i j k l : ι, ∑ a : ι, ∑ b : ι, ksgn R (p a) (p i) * ksgn R (p a) (p j) * Ω a b *
      (F a i j * F b k l -
        ksgn R (p j) (p b) * ksgn R (p j) (p k) * ksgn R (p b) (p k) * (F a i k * F b j l) -
        ksgn R (p j) (p b) * (ksgn R (p j) (p k) * ksgn R (p j) (p l) * ksgn R (p k) (p l)) *
          ksgn R (p b) (p l) * (F a i l * F b k j)) = 0)
    (D : Diagram (Fin n) (Fin m)) {v w : Fin n} (hvw : v ≠ w)
    (hD : D.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (a : Fin m → ι) :
    superStateSum p Ω F D a =
      superStateSum p Ω F (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))) a +
        superStateSum p Ω F (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))) a := by
  obtain ⟨f, hf⟩ := exists_perm_succ hvw
  have hD' : (D.relabel f).pair (Sum.inl (f v, 0)) = Sum.inl (f w, 0) := by
    rw [relabel_pair_inl, hD]
    rfl
  have h1 := superStateSum_ihx_aux p Ω F hΩ0 hΩ hJ (D.relabel f) hf hD' a
  have e1 : ∀ j : Fin 3, superStateSum p Ω F
      ((D.relabel f).conj (Equiv.swap (Sum.inl (f v, 2)) (Sum.inl (f w, j)))) a =
      superStateSum p Ω F (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)))) a := by
    intro j
    have e : (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)))).relabel f =
        (D.relabel f).conj (Equiv.swap (Sum.inl (f v, 2)) (Sum.inl (f w, j))) :=
      relabel_conj_swap f _ _ D
    exact (congrArg (fun D' => superStateSum p Ω F D' a) e).symm.trans
      (superStateSum_relabel p Ω F hΩ0 hΩ hF0 _ f a)
  calc superStateSum p Ω F D a = superStateSum p Ω F (D.relabel f) a :=
        (superStateSum_relabel p Ω F hΩ0 hΩ hF0 D f a).symm
    _ = _ := h1
    _ = _ := by rw [e1 1, e1 2]

end SuperStateSum

end Diagram

end Jacobi

/-! ### The constants of a metrized Lie superalgebra -/

namespace LieSuperalgebraB

open Jacobi Jacobi.Diagram

variable {R : Type*} [CommRing R] {L : Type*} [AddCommGroup L] [Module R L]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {g : LieSuperalgebraB R L} {B : LinearMap.BilinForm R L} {b : Module.Basis ι R L}
  {p : ι → ZMod 2}

/-- The sign `(-1)^(i j)` of two degrees as a Koszul sign. -/
theorem neg_one_pow_val_mul (i j : ZMod 2) : (-1 : R) ^ (i.val * j.val) = ksgn R i j := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have v0 : (0 : ZMod 2).val = 0 := rfl
  have v1 : (1 : ZMod 2).val = 1 := rfl
  rcases h i with rfl | rfl <;> rcases h j with rfl | rfl <;> simp [ksgn, v0, v1]

/-- An even form pairs homogeneous elements of different degrees to zero. -/
theorem IsEvenForm.apply_eq_zero (hev : g.IsEvenForm B) {p q : ZMod 2} (hpq : p ≠ q) {x y : L}
    (hx : x ∈ g.part p) (hy : y ∈ g.part q) : B x y = 0 := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h p with rfl | rfl <;> rcases h q with rfl | rfl
  · exact absurd rfl hpq
  · exact (hev x hx y hy).1
  · exact (hev y hy x hx).2
  · exact absurd rfl hpq

/-- A sign identity for the first term of the contracted Jacobi identity. -/
theorem ksgn_jacobi₁ (x y : ZMod 2) :
    ksgn R (x + y) x * ksgn R (x + y) y * ksgn R (x + y) (x + y) = 1 := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h x with rfl | rfl <;> rcases h y with rfl | rfl <;> simp [ksgn]

/-- A sign identity for the second term of the contracted Jacobi identity. -/
theorem ksgn_jacobi₂ (x y z : ZMod 2) :
    ksgn R (x + z) x * ksgn R (x + z) y * ksgn R y (x + z) * ksgn R y z * ksgn R (x + z) z *
      ksgn R (x + z) (x + z) = ksgn R y z := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h x with rfl | rfl <;> rcases h y with rfl | rfl <;> rcases h z with rfl | rfl <;>
    simp [ksgn]

/-- A sign identity for the third term of the contracted Jacobi identity. -/
theorem ksgn_jacobi₃ (x y z w : ZMod 2) :
    ksgn R (x + w) x * ksgn R (x + w) y * ksgn R y (x + w) *
      (ksgn R y z * ksgn R y w * ksgn R z w) * ksgn R (x + w) w * ksgn R (x + w) (x + w) =
      ksgn R y z * ksgn R y w * ksgn R z w := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h x with rfl | rfl <;> rcases h y with rfl | rfl <;> rcases h z with rfl | rfl <;>
    rcases h w with rfl | rfl <;> simp [ksgn]

section Metrized

variable (h : g.IsMetrized B) (hb : ∀ i, b i ∈ g.part (p i))

include h hb in
omit [Fintype ι] [DecidableEq ι] in
/-- The form vanishes on two basis vectors of different degrees. -/
theorem form_basis_eq_zero {i j : ι} (hij : p i ≠ p j) :
    B (b i) (b j) = 0 :=
  h.even.apply_eq_zero hij (hb i) (hb j)

include h hb in
omit [Fintype ι] [DecidableEq ι] in
/-- The form on two basis vectors, in the other order. -/
theorem form_basis_symm (i j : ι) :
    B (b j) (b i) = ksgn R (p i) (p j) * B (b i) (b j) := by
  rw [h.supersymmetric _ _ _ _ (hb j) (hb i), neg_one_pow_val_mul,
    ksgn_comm]

variable (hG : IsUnit (LinearMap.BilinForm.toMatrix b B).det)

include h hb hG in
/-- The Casimir coefficients of two basis vectors of different degrees vanish. -/
theorem casimirMatrix_eq_zero {i j : ι} (hij : p i ≠ p j) :
    casimirMatrix B b i j = 0 := by
  have key : casimirMatrix B b = Matrix.of fun i j =>
      if p i = p j then casimirMatrix B b i j else 0 := by
    unfold casimirMatrix
    refine Matrix.inv_eq_left_inv ?_
    ext i k
    rw [Matrix.mul_apply]
    have h1 := congrFun (congrFun (Matrix.nonsing_inv_mul _ hG) i) k
    rw [Matrix.mul_apply] at h1
    by_cases hik : p i = p k
    · rw [← h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.of_apply]
      split_ifs with hj
      · rfl
      · rw [LinearMap.BilinForm.toMatrix_apply,
          form_basis_eq_zero h hb (by rw [← hik]; exact Ne.symm hj), mul_zero, mul_zero]
    · rw [Matrix.one_apply_ne (fun e => hik (by rw [e]))]
      refine Finset.sum_eq_zero fun j _ => ?_
      simp only [Matrix.of_apply]
      split_ifs with hj
      · rw [LinearMap.BilinForm.toMatrix_apply,
          form_basis_eq_zero h hb (by rw [← hj]; exact hik), mul_zero]
      · rw [zero_mul]
  rw [key, Matrix.of_apply, if_neg hij]

include h hb hG in
/-- The Casimir coefficients of two basis vectors, in the other order. -/
theorem casimirMatrix_symm (i j : ι) :
    casimirMatrix B b j i =
      ksgn R (p i) (p j) * casimirMatrix B b i j := by
  have key : casimirMatrix B b = Matrix.of fun i j =>
      ksgn R (p j) (p i) * casimirMatrix B b j i := by
    have h0 := fun i j (hij : p i ≠ p j) =>
      casimirMatrix_eq_zero h hb hG hij
    unfold casimirMatrix at h0 ⊢
    refine Matrix.inv_eq_left_inv ?_
    ext i k
    rw [Matrix.mul_apply]
    have h1 := congrFun (congrFun (Matrix.mul_nonsing_inv _ hG) k) i
    rw [Matrix.mul_apply] at h1
    have hone : (1 : Matrix ι ι R) i k = (1 : Matrix ι ι R) k i := by
      by_cases e : i = k
      · rw [e]
      · rw [Matrix.one_apply_ne e, Matrix.one_apply_ne (Ne.symm e)]
    rw [hone, ← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.of_apply, LinearMap.BilinForm.toMatrix_apply]
    by_cases hji : p j = p i
    · by_cases hkj : p k = p j
      · rw [form_basis_symm h hb k j, hji, hkj, hji]
        linear_combination (B (b k) (b j) *
          (LinearMap.BilinForm.toMatrix b B)⁻¹ j i) * ksgn_mul_self (R := R) (p i)
            (p i)
      · rw [form_basis_eq_zero h hb hkj, form_basis_eq_zero h hb (Ne.symm hkj), mul_zero,
          zero_mul]
    · rw [h0 j i hji, mul_zero, zero_mul, mul_zero]
  have h2 := congrFun (congrFun key j) i
  rw [Matrix.of_apply] at h2
  exact h2

include h hb in
omit [Fintype ι] [DecidableEq ι] in
/-- The structure constants `-B([b i, b j], b k)` vanish unless the degrees add up to zero. -/
theorem structure_eq_zero {i j k : ι}
    (hijk : p i + p j + p k ≠ 0) :
    -B (g.bracket (b i) (b j)) (b k) = 0 := by
  rw [neg_eq_zero]
  refine h.even.apply_eq_zero ?_
    (g.bracket_mem _ _ _ _ (hb i) (hb j)) (hb k)
  intro e
  apply hijk
  rw [e]
  have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
  exact h2 _

include hb in
omit [Fintype ι] [DecidableEq ι] in
/-- The structure constants change sign, up to the Koszul sign, when the first two indices are
exchanged. -/
theorem structure_swap_left (i j k : ι) :
    -B (g.bracket (b j) (b i)) (b k) =
      -(ksgn R (p i) (p j) * -B (g.bracket (b i) (b j)) (b k)) := by
  rw [g.bracket_skew _ _ _ _ (hb j) (hb i), neg_one_pow_val_mul,
    ksgn_comm]
  simp only [map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

include h hb in
omit [Fintype ι] [DecidableEq ι] in
/-- The structure constants change sign, up to the Koszul sign, when the last two indices are
exchanged. -/
theorem structure_swap_right (i j k : ι) :
    -B (g.bracket (b i) (b k)) (b j) =
      -(ksgn R (p j) (p k) * -B (g.bracket (b i) (b j)) (b k)) := by
  rw [h.invariant (b i) (b k) (b j), h.invariant (b i) (b j) (b k),
    g.bracket_skew _ _ _ _ (hb k) (hb j), neg_one_pow_val_mul,
    ksgn_comm]
  simp only [map_neg, map_smul, smul_eq_mul]
  ring

include hG in
/-- The coordinates of a vector are the Casimir coefficients times its pairings with the basis. -/
theorem sum_casimirMatrix_mul_form (X : L) (c : ι) :
    ∑ a, casimirMatrix B b c a * B (b a) X = b.repr X c := by
  have hX : ∀ a, B (b a) X = ∑ e, b.repr X e * B (b a) (b e) := by
    intro a
    conv_lhs => rw [← b.sum_repr X]
    simp only [map_sum, map_smul, smul_eq_mul]
  simp_rw [hX, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h1 : ∀ e, ∑ a, casimirMatrix B b c a * (b.repr X e * B (b a) (b e)) =
      b.repr X e * (1 : Matrix ι ι R) c e := by
    intro e
    have h2 := congrFun (congrFun (Matrix.nonsing_inv_mul _ hG) c) e
    rw [Matrix.mul_apply] at h2
    rw [← h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [LinearMap.BilinForm.toMatrix_apply]
    unfold casimirMatrix
    ring
  simp_rw [h1, Matrix.one_apply]
  simp

include h hb hG in
/-- Contraction with the Casimir tensor: for `X` of degree `d`, the sum over two basis indices of
a sign depending on their degrees, the Casimir coefficient, the pairing of the first basis vector
with `X` and a function of the second index is a sum over the coordinates of `X`. -/
theorem sum_casimirMatrix_form (c : ZMod 2 → ZMod 2 → R) {d : ZMod 2} {X : L}
    (hX : X ∈ g.part d) (y : ι → R) :
    ∑ a, ∑ e, c (p a) (p e) * casimirMatrix B b a e * B (b a) X * y e =
      c d d * ksgn R d d * ∑ e, b.repr X e * y e := by
  have term : ∀ a e, c (p a) (p e) * casimirMatrix B b a e *
      B (b a) X * y e = c d d * ksgn R d d * (casimirMatrix B b e a * B (b a) X * y e) := by
    intro a e
    by_cases ha : p a = d
    · by_cases he : p e = p a
      · rw [casimirMatrix_symm h hb hG e a, he, ha]
        ring
      · rw [casimirMatrix_eq_zero h hb hG (Ne.symm he), casimirMatrix_eq_zero h hb hG he]
        ring
    · rw [h.even.apply_eq_zero ha (hb a) hX]
      ring
  simp_rw [term]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.sum_mul, sum_casimirMatrix_mul_form hG X e]

omit [DecidableEq ι] in
/-- The pairing of a bracket with a basis vector, expanded in the coordinates of the first
argument of the bracket. -/
theorem sum_repr_mul_form_bracket (X : L) (k l : ι) :
    ∑ e, b.repr X e * B (g.bracket (b e) (b k)) (b l) = B (g.bracket X (b k)) (b l) := by
  conv_rhs => rw [← b.sum_repr X]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

include h hb in
omit [Fintype ι] [DecidableEq ι] in
/-- The Jacobi identity for basis vectors, paired with a fourth basis vector. -/
theorem form_jacobi (i j k l : ι) :
    B (g.bracket (g.bracket (b i) (b j)) (b k)) (b l) -
      ksgn R (p j) (p k) *
        B (g.bracket (g.bracket (b i) (b k)) (b j)) (b l) -
      ksgn R (p j) (p k) *
        ksgn R (p j) (p l) *
        ksgn R (p k) (p l) *
        B (g.bracket (g.bracket (b i) (b l)) (b k)) (b j) = 0 := by
  have hj := hb j
  have hk := hb k
  have hl := hb l
  have hJ := congrArg (B (b i)) (g.jacobi _ _ _ _ _ _ hj hk hl)
  rw [g.bracket_skew _ _ _ _ hj hk, g.bracket_skew _ _ _ _ hl hj] at hJ
  simp only [neg_one_pow_val_mul, map_add, map_smul, map_neg, map_zero, smul_eq_mul] at hJ
  rw [h.invariant (g.bracket (b i) (b j)) (b k) (b l), h.invariant (b i) (b j),
    h.invariant (g.bracket (b i) (b k)) (b j) (b l), h.invariant (b i) (b k),
    h.invariant (g.bracket (b i) (b l)) (b k) (b j), h.invariant (b i) (b l),
    ksgn_comm (p j) (p l)]
  linear_combination (ksgn R (p l) (p j)) * hJ -
    (B (b i) (g.bracket (b j) (g.bracket (b k) (b l))) -
      ksgn R (p j) (p k) *
        B (b i) (g.bracket (b k) (g.bracket (b j) (b l)))) *
      ksgn_mul_self (R := R) (p l) (p j)

include h hb hG in
/-- The Jacobi identity for the structure constants, contracted with the Casimir tensor, with the
Koszul signs of the three ways of joining four legs by two trivalent vertices. -/
theorem structure_jacobi (i j k l : ι) :
    ∑ a, ∑ e, ksgn R (p a) (p i) *
        ksgn R (p a) (p j) * casimirMatrix B b a e *
      (-B (g.bracket (b a) (b i)) (b j) * -B (g.bracket (b e) (b k)) (b l) -
        ksgn R (p j) (p e) *
            ksgn R (p j) (p k) *
            ksgn R (p e) (p k) *
          (-B (g.bracket (b a) (b i)) (b k) * -B (g.bracket (b e) (b j)) (b l)) -
        ksgn R (p j) (p e) *
            (ksgn R (p j) (p k) *
              ksgn R (p j) (p l) *
              ksgn R (p k) (p l)) *
            ksgn R (p e) (p l) *
          (-B (g.bracket (b a) (b i)) (b l) * -B (g.bracket (b e) (b k)) (b j))) = 0 := by
  have hi := hb i
  have hj := hb j
  have hk := hb k
  have hl := hb l
  have s1 := sum_casimirMatrix_form h hb hG
    (fun x _ => ksgn R x (p i) * ksgn R x (p j))
    (g.bracket_mem _ _ _ _ hi hj) (fun e => B (g.bracket (b e) (b k)) (b l))
  have s2 := sum_casimirMatrix_form h hb hG
    (fun x y => ksgn R x (p i) * ksgn R x (p j) *
      ksgn R (p j) y * ksgn R (p j) (p k) *
      ksgn R y (p k))
    (g.bracket_mem _ _ _ _ hi hk) (fun e => B (g.bracket (b e) (b j)) (b l))
  have s3 := sum_casimirMatrix_form h hb hG
    (fun x y => ksgn R x (p i) * ksgn R x (p j) *
      ksgn R (p j) y * (ksgn R (p j) (p k) *
        ksgn R (p j) (p l) *
        ksgn R (p k) (p l)) *
      ksgn R y (p l))
    (g.bracket_mem _ _ _ _ hi hl) (fun e => B (g.bracket (b e) (b k)) (b j))
  rw [sum_repr_mul_form_bracket] at s1 s2 s3
  rw [ksgn_jacobi₁, one_mul] at s1
  rw [ksgn_jacobi₂] at s2
  rw [ksgn_jacobi₃] at s3
  have e : ∀ a e, ksgn R (p a) (p i) *
        ksgn R (p a) (p j) * casimirMatrix B b a e *
      (-B (g.bracket (b a) (b i)) (b j) * -B (g.bracket (b e) (b k)) (b l) -
        ksgn R (p j) (p e) *
            ksgn R (p j) (p k) *
            ksgn R (p e) (p k) *
          (-B (g.bracket (b a) (b i)) (b k) * -B (g.bracket (b e) (b j)) (b l)) -
        ksgn R (p j) (p e) *
            (ksgn R (p j) (p k) *
              ksgn R (p j) (p l) *
              ksgn R (p k) (p l)) *
            ksgn R (p e) (p l) *
          (-B (g.bracket (b a) (b i)) (b l) * -B (g.bracket (b e) (b k)) (b j))) =
      ksgn R (p a) (p i) *
          ksgn R (p a) (p j) * casimirMatrix B b a e *
          B (b a) (g.bracket (b i) (b j)) * B (g.bracket (b e) (b k)) (b l) -
        ksgn R (p a) (p i) *
          ksgn R (p a) (p j) *
          ksgn R (p j) (p e) *
          ksgn R (p j) (p k) *
          ksgn R (p e) (p k) * casimirMatrix B b a e *
          B (b a) (g.bracket (b i) (b k)) * B (g.bracket (b e) (b j)) (b l) -
        ksgn R (p a) (p i) *
          ksgn R (p a) (p j) *
          ksgn R (p j) (p e) *
          (ksgn R (p j) (p k) *
            ksgn R (p j) (p l) *
            ksgn R (p k) (p l)) *
          ksgn R (p e) (p l) * casimirMatrix B b a e *
          B (b a) (g.bracket (b i) (b l)) * B (g.bracket (b e) (b k)) (b j) := by
    intro a e
    rw [h.invariant (b a) (b i) (b j), h.invariant (b a) (b i) (b k),
      h.invariant (b a) (b i) (b l)]
    ring
  simp_rw [e, Finset.sum_sub_distrib]
  rw [s1, s2, s3]
  exact form_jacobi h hb i j k l

end Metrized

section Tensor

variable (h : g.IsMetrized B) (b : g.HomogeneousBasis ι)
  (hG : IsUnit (LinearMap.BilinForm.toMatrix b.basis B).det)

include h hG in
/-- The tensor coefficients of a diagram do not depend on the numbering of its trivalent
vertices. -/
theorem tensorCoeff_relabel {n m : ℕ} (D : Diagram (Fin n) (Fin m)) (f : Equiv.Perm (Fin n)) :
    g.tensorCoeff B b (D.relabel f) = g.tensorCoeff B b D := by
  funext a
  unfold tensorCoeff
  exact superStateSum_relabel b.degree (casimirMatrix B b.basis)
    (fun i j k => -B (g.bracket (b.basis i) (b.basis j)) (b.basis k))
    (fun _ _ hij => casimirMatrix_eq_zero h b.mem_part hG hij)
    (casimirMatrix_symm h b.mem_part hG)
    (fun _ _ _ hijk => structure_eq_zero h b.mem_part hijk) D f a

include h hG in
/-- The tensor coefficients of a diagram change sign when two half-edges at a trivalent vertex
exchange their places. -/
theorem tensorCoeff_swap_slots {n m : ℕ} (D : Diagram (Fin n) (Fin m)) (v : Fin n) {i j : Fin 3}
    (hij : i ≠ j) :
    g.tensorCoeff B b (D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))) =
      -g.tensorCoeff B b D := by
  funext a
  unfold tensorCoeff
  exact superStateSum_swap_slots b.degree (casimirMatrix B b.basis)
    (fun i j k => -B (g.bracket (b.basis i) (b.basis j)) (b.basis k))
    (fun _ _ hij => casimirMatrix_eq_zero h b.mem_part hG hij)
    (casimirMatrix_symm h b.mem_part hG)
    (structure_swap_left b.mem_part) (structure_swap_right h b.mem_part) D v hij a

include h hG in
/-- The tensor coefficients of diagrams satisfy the IHX relation. -/
theorem tensorCoeff_ihx {n m : ℕ} (D : Diagram (Fin n) (Fin m)) {v w : Fin n} (hvw : v ≠ w)
    (hD : D.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) :
    g.tensorCoeff B b D =
      g.tensorCoeff B b (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))) +
        g.tensorCoeff B b (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))) := by
  funext a
  unfold tensorCoeff
  exact superStateSum_ihx b.degree (casimirMatrix B b.basis)
    (fun i j k => -B (g.bracket (b.basis i) (b.basis j)) (b.basis k))
    (fun _ _ hij => casimirMatrix_eq_zero h b.mem_part hG hij)
    (casimirMatrix_symm h b.mem_part hG)
    (fun _ _ _ hijk => structure_eq_zero h b.mem_part hijk)
    (structure_jacobi h b.mem_part hG) D hvw hD a

include h hG in
/-- **The tensor of a diagram is well defined.** For a metrized Lie superalgebra and a
homogeneous basis in which the matrix of the form is invertible, there is a linear map on the
space of diagrams modulo AS and IHX whose value at the class of a diagram has the state sums of
the diagram as its coefficients. -/
theorem exists_linearMap_tensorCoeff (k : Type*) [CommRing k] [Algebra k R] (m : ℕ) :
    ∃ T : Space k (Fin m) →ₗ[k] ((Fin m → ι) → R),
      ∀ (n : ℕ) (D : Diagram (Fin n) (Fin m)), T (Space.of k n D) = g.tensorCoeff B b D :=
  ⟨Space.lift (fun _ D => g.tensorCoeff B b D) (fun _ D e => tensorCoeff_relabel h b hG D e)
    (fun _ D v _ _ hij => tensorCoeff_swap_slots h b hG D v hij)
    (fun _ D _ _ hvw hD => tensorCoeff_ihx h b hG D hvw hD), fun n D => Space.lift_of _ _ _ _ n D⟩

end Tensor


/-- Over a field, the matrix of the form of a metrized Lie superalgebra is invertible. -/
theorem IsMetrized.isUnit_det_toMatrix {K : Type*} [Field K] {L : Type*} [AddCommGroup L]
    [Module K L] {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L} (h : g.IsMetrized B)
    (b : Module.Basis ι K L) : IsUnit (LinearMap.BilinForm.toMatrix b B).det :=
  isUnit_iff_ne_zero.mpr ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp h.nondegenerate)

end LieSuperalgebraB
