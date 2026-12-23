/-
Paths of a quiver on two braided strands.
-/
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.StrandRing

/-!
# Paths on two strands

A family of letters, matrices between the vertices of a quiver, acts on the first of two strands.
Two letters are exchanged when the strands are braided, positively or negatively as the order of the
places of the letters tells, up to a constant term. Both strands start at a basis vector to which no
letter leads back. Then the rows of two paths, one on each strand, span a space that is stable under
the braiding, and a path that ends with a last letter can be moved before any other path.

* `FurtherProofs.QuiverAzumaya.IsExchangeFamily`: the letters.
* `FurtherProofs.QuiverAzumaya.pathRow`: the row of a path.
* `FurtherProofs.QuiverAzumaya.twoRow`: the row of two paths.
* `FurtherProofs.QuiverAzumaya.IsExchangeFamily.stable_and_le`: the braiding of two paths.
* `FurtherProofs.QuiverAzumaya.IsExchangeFamily.twoRow_mem_ideal`: the right ideal of the paths
  that end with a last letter.
-/

noncomputable section

namespace FurtherProofs.QuiverAzumaya

open Matrix QuantumGroup QuantumGroup.QuiverFrobenius
open scoped Kronecker

variable {k : Type*} [Field k] {q : kˣ} {B : Type*} [Ring B] [Algebra k B] {V : Type*}
  [Fintype V] [DecidableEq V] {d : V → ℕ} {L O : Type*} [LinearOrder O]

omit [Fintype V] in
/-- The braiding of two strands at different vertices is the flip. -/
theorem braiding_apply_of_ne {p : Pairs d} (hp : p.1.1 ≠ p.2.1) (s : Bool) (r : Pairs d) :
    braiding q B d s p r = if r = p.swap then 1 else 0 := by
  rw [braiding_apply, if_neg fun e => hp (congrArg _ e), stayCoeff, if_neg hp, map_zero, ite_self,
    add_zero]

/-- Matrices of letters between vertices that are exchanged on one of two strands, as the order of
the places where the strands enter the letters and come out of them tells. -/
structure IsExchangeFamily (q : kˣ) (P : L → Matrix (Σ v, Fin (d v)) (Σ v, Fin (d v)) B)
    (src tgt : L → V) (out inn : L → O) (κ : L → L → ℤ) : Prop where
  eq_zero : ∀ a x y, ¬(x.1 = src a ∧ y.1 = tgt a) → P a x y = 0
  exchange : ∀ a b, (P a ⊗ₖ 1) * (braiding q B d (decide (inn a ≤ out b)) *
      ((P b ⊗ₖ 1) * braiding q B d (decide (inn b ≤ inn a)))) =
    braiding q B d (decide (out a ≤ out b)) * ((P b ⊗ₖ 1) *
      (braiding q B d (decide (inn b ≤ out a)) * (P a ⊗ₖ 1))) + κ a b • flipAt B d (src a) (src b)
  ne_of_ne_zero : ∀ a b, κ a b ≠ 0 → src a ≠ src b
  inn_injective : Function.Injective inn

section Rows

variable (P : L → Matrix (Σ v, Fin (d v)) (Σ v, Fin (d v)) B) (x : Σ v, Fin (d v))

/-- The row at `x` of the matrix of a path, the product of the matrices of its letters. -/
def pathRow (w : List L) : (Σ v, Fin (d v)) → B := (w.map P).prod x

/-- The row of two strands that start at `x`, the second of which does the path `w'` first. -/
def twoRow (w' w : List L) : Pairs d → B := fun p => pathRow P x w' p.2 * pathRow P x w p.1

/-- The row of the empty path. -/
theorem pathRow_nil (y : Σ v, Fin (d v)) : pathRow P x [] y = if x = y then 1 else 0 :=
  Matrix.one_apply

/-- The row of a path with one more letter. -/
theorem pathRow_append (w : List L) (a : L) : pathRow P x (w ++ [a]) = pathRow P x w ᵥ* P a := by
  simp [pathRow, List.map_append, List.prod_append, Matrix.mul_apply_eq_vecMul]

/-- A letter on the first strand makes its path longer. -/
theorem twoRow_vecMul (w' w : List L) (a : L) :
    twoRow P x w' w ᵥ* (P a ⊗ₖ 1) = twoRow P x w' (w ++ [a]) := by
  ext ⟨y, z⟩
  simp only [Matrix.vecMul, dotProduct, twoRow, pathRow_append, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single z]
  · simp [mul_assoc]
  · intro j _ hj
    simp [hj]
  · simp

/-- A matrix that flips the pairs in the support of a row flips this row. -/
theorem vecMul_eq_swap {M : Matrix (Pairs d) (Pairs d) B} {r : Pairs d → B}
    (h : ∀ p, r p ≠ 0 → ∀ y, M p y = if y = p.swap then 1 else 0) :
    r ᵥ* M = fun y => r y.swap := by
  ext y
  rw [Matrix.vecMul_apply_eq_sum, Finset.sum_eq_single y.swap]
  · by_cases hy : r y.swap = 0
    · rw [hy, zero_mul]
    · rw [h _ hy, if_pos (Prod.swap_swap y).symm, mul_one]
  · intro p _ hp
    by_cases hr : r p = 0
    · rw [hr, zero_mul]
    · rw [h _ hr, if_neg fun e => hp (by rw [e, Prod.swap_swap]), mul_zero]
  · simp

variable {P} {src tgt : L → V} {out inn : L → O} {κ : L → L → ℤ}

namespace IsExchangeFamily

variable (h : IsExchangeFamily q P src tgt out inn κ)
include h

/-- The row of a path lives at one vertex, the start or the end of the last letter. -/
theorem exists_vertex (w : List L) : ∃ v, (w ≠ [] → ∃ a, v = tgt a) ∧
    ∀ y : Σ v, Fin (d v), pathRow P x w y ≠ 0 → y.1 = v := by
  rcases List.eq_nil_or_concat' w with rfl | ⟨w, a, rfl⟩
  · refine ⟨x.1, fun h => absurd rfl h, fun y hy => ?_⟩
    by_contra hy'
    exact hy (by rw [pathRow_nil, if_neg fun e : x = y => hy' (e ▸ rfl)])
  · refine ⟨tgt a, fun _ => ⟨a, rfl⟩, fun y hy => ?_⟩
    by_contra hy'
    refine hy ?_
    rw [pathRow_append, Matrix.vecMul_apply_eq_sum]
    exact Finset.sum_eq_zero fun z _ => by rw [h.eq_zero a z y fun e => hy' e.2, mul_zero]

/-- The row of two paths lives at a pair of vertices. -/
theorem exists_vertices (w' w : List L) :
    ∃ v v', ∀ p : Pairs d, twoRow P x w' w p ≠ 0 → p.1.1 = v ∧ p.2.1 = v' := by
  obtain ⟨v, -, hv⟩ := h.exists_vertex x w
  obtain ⟨v', -, hv'⟩ := h.exists_vertex x w'
  exact ⟨v, v', fun p hp => ⟨hv _ (right_ne_zero_of_mul hp), hv' _ (left_ne_zero_of_mul hp)⟩⟩

/-- Two signs of the braiding differ by a multiple on the row of two paths. -/
theorem exists_sub (w' w : List L) (s t : Bool) : ∃ c : k,
    twoRow P x w' w ᵥ* braiding q B d s - twoRow P x w' w ᵥ* braiding q B d t =
      c • twoRow P x w' w := by
  obtain ⟨v, v', hv⟩ := h.exists_vertices x w' w
  have key : ∃ c : k, twoRow P x w' w ᵥ* sameVertex B d = c • twoRow P x w' w := by
    refine ⟨if v = v' then 1 else 0, funext fun y => ?_⟩
    rw [Matrix.vecMul_apply_eq_sum, Finset.sum_eq_single y, Pi.smul_apply]
    · by_cases hy : twoRow P x w' w y = 0
      · rw [hy, zero_mul, smul_zero]
      · obtain ⟨h₁, h₂⟩ := hv y hy
        rw [sameVertex, Matrix.of_apply, h₁, h₂]
        split_ifs <;> simp_all
    · intro z _ hz
      rw [sameVertex, Matrix.of_apply, if_neg fun e => hz e.1, mul_zero]
    · simp
  obtain ⟨c, hc⟩ := key
  have hb := congrArg (twoRow P x w' w ᵥ* ·) (braiding_sub q (B := B) (d := d))
  simp only [Matrix.vecMul_sub, Matrix.vecMul_smul, hc] at hb
  cases s <;> cases t
  · exact ⟨0, by simp⟩
  · refine ⟨-(((q : k) - ((q⁻¹ : kˣ) : k)) * c), ?_⟩
    rw [← neg_sub, hb, neg_smul, mul_smul]
  · exact ⟨((q : k) - ((q⁻¹ : kˣ) : k)) * c, by rw [hb, mul_smul]⟩
  · exact ⟨0, by simp⟩

/-- The flip of two different vertices is a multiple of the braiding on the row of two paths. -/
theorem exists_flipAt (w' w : List L) {u u' : V} (hu : u ≠ u') : ∃ c : k,
    twoRow P x w' w ᵥ* flipAt B d u u' = c • (twoRow P x w' w ᵥ* braiding q B d true) := by
  obtain ⟨v, v', hv⟩ := h.exists_vertices x w' w
  by_cases hc : v = u ∧ v' = u'
  · obtain ⟨rfl, rfl⟩ := hc
    refine ⟨1, ?_⟩
    rw [one_smul, vecMul_eq_swap fun p hp y => braiding_apply_of_ne (fun e => hu
        ((hv p hp).1.symm.trans (e.trans (hv p hp).2))) true y,
      vecMul_eq_swap fun p hp y => by simp [flipAt, hv p hp]]
  · refine ⟨0, funext fun y => ?_⟩
    rw [zero_smul, Matrix.vecMul_apply_eq_sum]
    refine Finset.sum_eq_zero fun p _ => ?_
    by_cases hp : twoRow P x w' w p = 0
    · rw [hp, zero_mul]
    · rw [flipAt, Matrix.of_apply, if_neg fun e => hc ⟨(hv p hp).1.symm.trans e.1,
        (hv p hp).2.symm.trans e.2.1⟩, mul_zero]

/-- The braiding exchanges a path with a strand at rest at the start. -/
theorem twoRow_nil (hx : ∀ a, tgt a ≠ x.1) {w : List L} (hw : w ≠ []) (s : Bool) :
    twoRow P x w [] ᵥ* braiding q B d s = twoRow P x [] w ∧
      twoRow P x [] w ᵥ* braiding q B d s = twoRow P x w [] := by
  obtain ⟨v, hv', hv⟩ := h.exists_vertex x w
  obtain ⟨a, rfl⟩ := hv' hw
  have hx' : ∀ y : Σ v, Fin (d v), pathRow P x [] y ≠ 0 → y.1 = x.1 := fun y hy => by
    by_contra hy'
    exact hy (by rw [pathRow_nil, if_neg fun e : x = y => hy' (e ▸ rfl)])
  constructor
  · rw [vecMul_eq_swap fun p hp y => braiding_apply_of_ne (fun e => hx a ?_) s y]
    · ext y
      simp [twoRow, pathRow_nil]
    · rw [← hv _ (left_ne_zero_of_mul hp), ← hx' _ (right_ne_zero_of_mul hp), e]
  · rw [vecMul_eq_swap fun p hp y => braiding_apply_of_ne (fun e => hx a ?_) s y]
    · ext y
      simp [twoRow, pathRow_nil]
    · rw [← hv _ (right_ne_zero_of_mul hp), ← hx' _ (left_ne_zero_of_mul hp), e]

end IsExchangeFamily

variable (P) in
/-- The braiding multiplies two strands at rest by `q` or its inverse. -/
theorem twoRow_nil_nil (s : Bool) : twoRow P x [] [] ᵥ* braiding q B d s =
    ((if s then q else q⁻¹ : kˣ) : k) • twoRow P x [] [] := by
  have key : ∀ p : Pairs d, twoRow P x [] [] p = if p = (x, x) then 1 else 0 := fun p => by
    rw [twoRow, pathRow_nil, pathRow_nil, ite_zero_mul_ite_zero, mul_one]
    exact if_congr ⟨fun e => Prod.ext e.2.symm e.1.symm, fun e => by simp [e]⟩ rfl rfl
  ext y
  rw [Matrix.vecMul_apply_eq_sum, Finset.sum_eq_single (x, x), braiding_apply]
  · cases s <;> simp [key, Algebra.smul_def, stayCoeff]
  · intro p _ hp
    rw [key, if_neg hp, zero_mul]
  · simp

variable (k P) in
/-- The span of the rows of two paths with at most `N` letters. -/
def pathSpan (N : ℕ) : Submodule k (Pairs d → B) :=
  Submodule.span k {r | ∃ w' w, w'.length + w.length ≤ N ∧ r = twoRow P x w' w}

variable (P inn) in
/-- The span of the rows of one path and of those in which the braiding after the last letter has
the sign that lets a strand with the point `o` pass. -/
def settledSpan (q : kˣ) (N : ℕ) (o : O) : Submodule k (Pairs d → B) :=
  Submodule.span k {r | (∃ w, w.length ≤ N ∧ r = twoRow P x [] w) ∨
    ∃ a, ∃ M < N, ∃ g ∈ pathSpan k P x M,
      r = g ᵥ* (P a ⊗ₖ 1) ᵥ* braiding q B d (decide (inn a ≤ o))}

/-- The row of two paths is in the span. -/
theorem twoRow_mem {w' w : List L} {N : ℕ} (hN : w'.length + w.length ≤ N) :
    twoRow P x w' w ∈ pathSpan k P x N := Submodule.subset_span ⟨w', w, hN, rfl⟩

/-- The span grows with the number of letters. -/
theorem pathSpan_mono {M N : ℕ} (h : M ≤ N) : pathSpan k P x M ≤ pathSpan k P x N :=
  Submodule.span_mono fun _ ⟨w', w, hw, e⟩ => ⟨w', w, hw.trans h, e⟩

/-- The span of the settled rows grows with the number of letters. -/
theorem settledSpan_mono {M N : ℕ} (h : M ≤ N) (o : O) :
    settledSpan P x inn q M o ≤ settledSpan P x inn q N o :=
  Submodule.span_mono fun _ hr => hr.imp (fun ⟨w, hw, e⟩ => ⟨w, hw.trans h, e⟩)
    fun ⟨a, m, hm, hr⟩ => ⟨a, m, hm.trans_le h, hr⟩

/-- The images of the rows in the span are in a submodule if those of the generators are. -/
theorem vecMul_mem {N : ℕ} {S : Submodule k (Pairs d → B)} {M : Matrix (Pairs d) (Pairs d) B}
    (h : ∀ w' w, w'.length + w.length ≤ N → twoRow P x w' w ᵥ* M ∈ S) {r : Pairs d → B}
    (hr : r ∈ pathSpan k P x N) : r ᵥ* M ∈ S := by
  refine (Submodule.span_le (p := S.comap (M.vecMulLinear.restrictScalars k))).2 ?_ hr
  rintro _ ⟨w', w, hw, rfl⟩
  exact h w' w hw

/-- The images of the settled rows are in a submodule if those of the generators are. -/
theorem vecMul_mem_of_settled {N : ℕ} {o : O} {S : Submodule k (Pairs d → B)}
    {M : Matrix (Pairs d) (Pairs d) B} (h₁ : ∀ w, w.length ≤ N → twoRow P x [] w ᵥ* M ∈ S)
    (h₂ : ∀ a, ∀ m < N, ∀ g ∈ pathSpan k P x m,
      g ᵥ* (P a ⊗ₖ 1) ᵥ* braiding q B d (decide (inn a ≤ o)) ᵥ* M ∈ S) {r : Pairs d → B}
    (hr : r ∈ settledSpan P x inn q N o) : r ᵥ* M ∈ S := by
  refine (Submodule.span_le (p := S.comap (M.vecMulLinear.restrictScalars k))).2 ?_ hr
  rintro _ (⟨w, hw, rfl⟩ | ⟨a, m, hm, g, hg, rfl⟩)
  exacts [h₁ w hw, h₂ a m hm g hg]

/-- A letter on the first strand takes the span to that with one more letter. -/
theorem vecMul_letter_mem {N : ℕ} {r : Pairs d → B} (hr : r ∈ pathSpan k P x N) (a : L) :
    r ᵥ* (P a ⊗ₖ 1) ∈ pathSpan k P x (N + 1) :=
  vecMul_mem x (fun w' w hw => by
    rw [twoRow_vecMul]
    exact twoRow_mem x (by simpa [← add_assoc] using hw)) hr

namespace IsExchangeFamily

variable (h : IsExchangeFamily q P src tgt out inn κ)
include h

/-- The span is stable under the difference of two signs of the braiding. -/
theorem vecMul_sub_mem {N : ℕ} {r : Pairs d → B} (hr : r ∈ pathSpan k P x N) (s t : Bool) :
    r ᵥ* (braiding q B d s - braiding q B d t) ∈ pathSpan k P x N :=
  vecMul_mem x (fun w' w hw => by
    obtain ⟨c, hc⟩ := h.exists_sub x w' w s t
    rw [Matrix.vecMul_sub, hc]
    exact Submodule.smul_mem _ _ (twoRow_mem x hw)) hr

/-- After a letter, the difference of two signs of the braiding can be moved before it. -/
theorem exists_letter_sub {N : ℕ} {r : Pairs d → B} (hr : r ∈ pathSpan k P x N) (a : L)
    (s t : Bool) : ∃ g ∈ pathSpan k P x N,
      g ᵥ* (P a ⊗ₖ 1) = r ᵥ* ((P a ⊗ₖ 1) * (braiding q B d s - braiding q B d t)) :=
  vecMul_mem x (S := (pathSpan k P x N).map ((P a ⊗ₖ 1).vecMulLinear.restrictScalars k))
    (fun w' w hw => by
    obtain ⟨c, hc⟩ := h.exists_sub x w' (w ++ [a]) s t
    refine ⟨c • twoRow P x w' w, Submodule.smul_mem _ _ (twoRow_mem x hw), ?_⟩
    rw [← Matrix.vecMul_vecMul, twoRow_vecMul, Matrix.vecMul_sub, hc, ← twoRow_vecMul]
    exact Matrix.smul_vecMul _ _ _) hr

/-- The constant term of an exchange is a braiding of a row in the span. -/
theorem exists_contraction {N : ℕ} {r : Pairs d → B} (hr : r ∈ pathSpan k P x N) (a b : L) :
    ∃ g ∈ pathSpan k P x N,
      g ᵥ* braiding q B d true = r ᵥ* (κ a b • flipAt B d (src a) (src b)) :=
  vecMul_mem x (S := (pathSpan k P x N).map
    ((braiding q B d true).vecMulLinear.restrictScalars k)) (fun w' w hw => by
    by_cases hκ : κ a b = 0
    · exact ⟨0, zero_mem _, by simp [hκ]⟩
    obtain ⟨c, hc⟩ := h.exists_flipAt x w' w (h.ne_of_ne_zero a b hκ)
    refine ⟨κ a b • c • twoRow P x w' w, zsmul_mem (Submodule.smul_mem _ _ (twoRow_mem x hw)) _, ?_⟩
    rw [Matrix.vecMul_smul, hc]
    exact (map_zsmul _ _ _).trans (congrArg _ (map_smul _ _ _))) hr

/-- Two strands that do the same letter may be braided before or after. -/
theorem self_exchange (a : L) (s : Bool) :
    braiding q B d (!s) * ((P a ⊗ₖ 1) * (braiding q B d (decide (inn a ≤ out a)) *
      ((P a ⊗ₖ 1) * braiding q B d s))) =
    (P a ⊗ₖ 1) * (braiding q B d (decide (inn a ≤ out a)) * (P a ⊗ₖ 1)) := by
  have e := h.exchange a a
  rw [not_not.1 fun hκ => h.ne_of_ne_zero a a hκ rfl, zero_smul, add_zero] at e
  simp only [le_refl, decide_true] at e
  have h₁ : braiding q B d true * braiding q B d false = 1 := braiding_mul_not q true
  have h₂ : braiding q B d false * braiding q B d true = 1 := braiding_mul_not q false
  cases s
  · have e' := congrArg (· * braiding q B d false) e
    simp only [Matrix.mul_assoc, h₁, Matrix.mul_one] at e'
    rw [Bool.not_false, e']
  · rw [e, ← Matrix.mul_assoc, Bool.not_true, h₂, Matrix.one_mul]

/-- The exchange of two letters, for rows in the span. -/
theorem exists_exchange {N : ℕ}
    (h₀ : ∀ r ∈ pathSpan k P x N, ∀ s, r ᵥ* braiding q B d s ∈ pathSpan k P x N)
    (h₁ : ∀ r ∈ pathSpan k P x (N + 1), ∀ s, r ᵥ* braiding q B d s ∈ pathSpan k P x (N + 1))
    {g : Pairs d → B} (hg : g ∈ pathSpan k P x N) (a b : L) :
    ∃ f ∈ pathSpan k P x (N + 1), ∃ g' ∈ pathSpan k P x N,
      g ᵥ* (P a ⊗ₖ 1) ᵥ* braiding q B d (decide (inn a ≤ out b)) ᵥ* (P b ⊗ₖ 1) ᵥ*
        braiding q B d (decide (inn b ≤ inn a)) = f ᵥ* (P a ⊗ₖ 1) + g' := by
  obtain ⟨g', hg', e⟩ := h.exists_contraction x hg a b
  refine ⟨_, h₁ _ (vecMul_letter_mem x (h₀ _ hg (decide (out a ≤ out b))) b)
    (decide (inn b ≤ out a)), _, h₀ _ hg' true, ?_⟩
  rw [e]
  simp only [Matrix.vecMul_vecMul, ← Matrix.vecMul_add, Matrix.mul_assoc, h.exchange]

/-- The span of the rows of two paths is stable under the braiding, and each of its rows is settled
for every point. -/
theorem stable_and_le [Finite L] (hx : ∀ a, tgt a ≠ x.1) (N : ℕ) :
    (∀ r ∈ pathSpan k P x N, ∀ s, r ᵥ* braiding q B d s ∈ pathSpan k P x N) ∧
      ∀ o, pathSpan k P x N ≤ settledSpan P x inn q N o := by
  induction N using Nat.strong_induction_on with | _ N ih
  constructor
  · intro r hr s
    refine vecMul_mem x (fun w' w hw => ?_) hr
    rcases List.eq_nil_or_concat' w with rfl | ⟨w, b, rfl⟩
    · by_cases hw' : w' = []
      · subst hw'
        rw [twoRow_nil_nil]
        exact Submodule.smul_mem _ _ (twoRow_mem x hw)
      · rw [(h.twoRow_nil x hx hw' s).1]
        exact twoRow_mem x (by simpa using hw)
    rw [← twoRow_vecMul, Matrix.vecMul_vecMul]
    have hM : w'.length + w.length < N := by simpa [← add_assoc] using hw
    refine vecMul_mem_of_settled x (fun w₀ hw₀ => ?_) (fun a m hm g hg => ?_)
      ((ih _ hM).2 (out b) (twoRow_mem x le_rfl))
    · rw [← Matrix.vecMul_vecMul, twoRow_vecMul, (h.twoRow_nil x hx (by simp) s).2]
      exact twoRow_mem x (by simpa using hw₀.trans_lt hM)
    · obtain ⟨f, hf, g', hg', e⟩ :=
        h.exists_exchange x (ih m (hm.trans hM)).1 (ih (m + 1) (by omega)).1 hg a b
      have h₁ := h.vecMul_sub_mem x (vecMul_letter_mem x ((ih (m + 1) (by omega)).1 _
        (vecMul_letter_mem x hg a) (decide (inn a ≤ out b))) b) s (decide (inn b ≤ inn a))
      rw [Matrix.vecMul_sub, e] at h₁
      rw [← Matrix.vecMul_vecMul]
      refine (Submodule.sub_mem_iff_left _ ?_).1 (pathSpan_mono x (by omega) h₁)
      exact add_mem (pathSpan_mono x (by omega) (vecMul_letter_mem x hf a))
        (pathSpan_mono x (by omega) hg')
  · intro o
    -- letters whose point is closer to `o`
    have wf : WellFounded fun a c : L =>
        inn c < inn a ∧ inn a ≤ o ∨ o < inn a ∧ inn a < inn c := by
      have : IsTrans L fun a c => inn c < inn a ∧ inn a ≤ o ∨ o < inn a ∧ inn a < inn c :=
        ⟨fun a b c h₁ h₂ => by
          rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
          · exact .inl ⟨h₂.1.trans h₁.1, h₁.2⟩
          · exact absurd (h₂.1.trans h₁.1) h₁.2.not_gt
          · exact absurd (h₁.1.trans h₁.2) h₂.2.not_gt
          · exact .inr ⟨h₁.1, h₁.2.trans h₂.2⟩⟩
      have : Std.Irrefl fun a c : L => inn c < inn a ∧ inn a ≤ o ∨ o < inn a ∧ inn a < inn c :=
        ⟨fun a h => h.elim (fun h => h.1.false) fun h => h.2.false⟩
      exact Finite.wellFounded_of_trans_of_irrefl _
    have key : ∀ c, ∀ M < N, ∀ g ∈ pathSpan k P x M,
        g ᵥ* (P c ⊗ₖ 1) ∈ settledSpan P x inn q N o := by
      intro c
      induction c using wf.induction with | _ c hc
      intro M hM g hg
      refine vecMul_mem_of_settled x (fun w hw => ?_) (fun a m hm g hg => ?_)
        ((ih _ hM).2 (out c) hg)
      · rw [twoRow_vecMul]
        exact Submodule.subset_span (.inl ⟨_, by simpa using hw.trans_lt hM, rfl⟩)
      have h₀ := (ih m (hm.trans hM)).1
      have h₁ := (ih (m + 1) (by omega)).1
      by_cases hac : a = c
      · subst hac
        refine Submodule.subset_span (.inr ⟨a, m + 1, by omega, _, h₁ _ (vecMul_letter_mem x
          (h₀ _ hg (!decide (inn a ≤ o))) a) (decide (inn a ≤ out a)), ?_⟩)
        simp only [Matrix.vecMul_vecMul, Matrix.mul_assoc]
        rw [h.self_exchange]
      obtain ⟨f, hf, g', hg', e⟩ := h.exists_exchange x h₀ h₁ hg a c
      have e' := congrArg (· ᵥ* braiding q B d (!decide (inn c ≤ inn a))) e
      simp only [Matrix.add_vecMul] at e'
      rw [Matrix.vecMul_vecMul _ (braiding q B d _), braiding_mul_not, Matrix.vecMul_one] at e'
      rw [e']
      refine add_mem ?_ (settledSpan_mono x (hm.trans hM).le o
        ((ih m (hm.trans hM)).2 o (h₀ _ hg' _)))
      have hs : f ᵥ* (P a ⊗ₖ 1) ᵥ* braiding q B d (decide (inn a ≤ o)) ∈
          settledSpan P x inn q N o := Submodule.subset_span (.inr ⟨a, m + 1, by omega, f, hf, rfl⟩)
      by_cases ht : (!decide (inn c ≤ inn a)) = decide (inn a ≤ o)
      · rwa [ht]
      obtain ⟨f', hf', e''⟩ := h.exists_letter_sub x hf a (!decide (inn c ≤ inn a))
        (decide (inn a ≤ o))
      have h₂ := hc a ?_ (m + 1) (by omega) f' hf'
      · rw [e'', ← Matrix.vecMul_vecMul, Matrix.vecMul_sub] at h₂
        exact (Submodule.sub_mem_iff_left _ hs).1 h₂
      · have hne : inn a ≠ inn c := fun e => hac (h.inn_injective e)
        by_cases h₃ : inn c ≤ inn a
        · simp only [h₃, decide_true, Bool.not_true, Bool.false_eq, decide_eq_false_iff_not,
            not_not] at ht
          exact .inl ⟨lt_of_le_of_ne h₃ hne.symm, ht⟩
        · simp only [h₃, decide_false, Bool.not_false, Bool.true_eq, decide_eq_true_eq,
            not_le] at ht
          exact .inr ⟨ht, not_le.1 h₃⟩
    refine Submodule.span_le.2 ?_
    rintro _ ⟨w', w, hw, rfl⟩
    rcases List.eq_nil_or_concat' w with rfl | ⟨w, c, rfl⟩
    · rcases List.eq_nil_or_concat' w' with rfl | ⟨w', a, rfl⟩
      · exact Submodule.subset_span (.inl ⟨[], by simp, rfl⟩)
      · refine Submodule.subset_span (.inr ⟨a, w'.length, by simpa using hw, _,
          twoRow_mem x (w' := []) (w := w') (by simp), ?_⟩)
        rw [twoRow_vecMul, (h.twoRow_nil x hx (by simp) _).2]
    · rw [← twoRow_vecMul]
      exact key c _ (by simpa [← add_assoc] using hw) _ (twoRow_mem x le_rfl)

/-- The row of the second strand times that of the first, if this ends with a last letter, is in
every right ideal that contains the rows of the paths that end with this letter. -/
theorem twoRow_mem_ideal [Finite L] (hx : ∀ a, tgt a ≠ x.1) {c : L} (hc : ∀ a, κ a c = 0)
    {K : Submodule Bᵐᵒᵖ B} (hK : ∀ w y, pathRow P x (w ++ [c]) y ∈ K) (w' w : List L)
    (p : Pairs d) : twoRow P x w' (w ++ [c]) p ∈ K := by
  have mul_mem : ∀ {r : Pairs d → B} (M : Matrix (Pairs d) (Pairs d) B),
      r ∈ Submodule.pi Set.univ (fun _ => K.restrictScalars k) →
        r ᵥ* M ∈ Submodule.pi Set.univ fun _ => K.restrictScalars k := fun M hr p _ =>
    sum_mem fun y _ => K.smul_mem (.op (M y p)) (hr y trivial)
  have key : ∀ N, ∀ r ∈ pathSpan k P x N, r ᵥ* (P c ⊗ₖ 1) ∈
      Submodule.pi Set.univ fun _ : Pairs d => K.restrictScalars k := by
    intro N
    induction N using Nat.strong_induction_on with | _ N ih
    intro r hr
    refine vecMul_mem_of_settled x (fun w _ => ?_) (fun a m hm g hg => ?_)
      ((h.stable_and_le x hx N).2 (out c) hr)
    · rintro p -
      rw [twoRow_vecMul, twoRow, pathRow_nil]
      split_ifs
      · simpa using hK w p.1
      · simp
    · have e := congrArg (g ᵥ* · ᵥ* braiding q B d (!decide (inn c ≤ inn a))) (h.exchange a c)
      simp only [hc, zero_smul, add_zero, ← Matrix.vecMul_vecMul] at e
      rw [Matrix.vecMul_vecMul _ (braiding q B d (decide (inn c ≤ inn a))), braiding_mul_not,
        Matrix.vecMul_one] at e
      rw [e]
      exact mul_mem _ (mul_mem _ (mul_mem _ (ih m hm _ ((h.stable_and_le x hx m).1 g hg _))))
  have := key _ _ (twoRow_mem x (w' := w') (w := w) le_rfl) p trivial
  rwa [twoRow_vecMul] at this

end IsExchangeFamily

end Rows

end FurtherProofs.QuiverAzumaya

end
