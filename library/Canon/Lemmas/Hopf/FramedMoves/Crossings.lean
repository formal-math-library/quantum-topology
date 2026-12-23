/-
The value read from a diagram as a function of the two-tensors at its crossings.
-/
import Canon.Lemmas.Hopf.FramedMoves.Heights

/-!
# The two-tensors at the crossings of a diagram

Every crossing of a diagram may carry its own two-tensor.  The crossings are numbered by their row
and by their place in the row.  The value read from the diagram is linear in the two-tensor at each
crossing.

## Main definitions

* `Supplements.FramedMoves.mark`, `markRow`, `markWord`: the pieces with their two-tensors.

## Main results

* `Supplements.FramedMoves.isLinearFamily_markWord`: the linearity at a crossing.
-/

open HopfAlgebra Hopf TensorProduct Diagram Diagram.Sliced

namespace Supplements.FramedMoves

open Arcs

variable {k A M : Type*} [CommRing k] [Ring A] [HopfAlgebra k A] [AddCommGroup M] [Module k M]
  {g : A} {e : Elementary}

/-! ### Pieces with two-tensors -/

/-- The piece `e` with the two-tensor `z`, if it is a crossing.  The first factor of `z` belongs to
the strand that passes under, which comes from the upper left at a `crossPos` and from the upper
right at a `crossNeg`. -/
noncomputable def mark (e : Elementary) (z : A ⊗[k] A) : Elementary × (A ⊗[k] A) :=
  (e, match e with
    | .crossPos => z
    | .crossNeg => TensorProduct.comm k A A z
    | _ => 0)

/-- The pieces of the row `i` from its place `p` on, with the two-tensors `Z` at the crossings. -/
noncomputable def markRow (Z : ℕ × ℕ → A ⊗[k] A) (i : ℕ) :
    ℕ → List Elementary → List (Elementary × (A ⊗[k] A))
  | _, [] => []
  | p, e :: t => mark e (Z (i, p)) :: markRow Z i (p + 1) t

/-- The rows of a word from the row `i` on, with the two-tensors `Z` at the crossings. -/
noncomputable def markWord (Z : ℕ × ℕ → A ⊗[k] A) :
    ℕ → List (List Elementary) → List (List (Elementary × (A ⊗[k] A)))
  | _, [] => []
  | i, t :: w => markRow Z i 0 t :: markWord Z (i + 1) w

/-- The pieces of a row with two-tensors are the pieces of the row. -/
theorem map_fst_markRow (Z : ℕ × ℕ → A ⊗[k] A) (i p : ℕ) (t : List Elementary) :
    (markRow Z i p t).map Prod.fst = t := by
  induction t generalizing p with
  | nil => rfl
  | cons e t ih => exact congrArg (e :: ·) (ih (p + 1))

/-- The rows of a word with two-tensors are the rows of the word. -/
theorem map_fst_markWord (Z : ℕ × ℕ → A ⊗[k] A) (i : ℕ) (w : List (List Elementary)) :
    (markWord Z i w).map (List.map Prod.fst) = w := by
  induction w generalizing i with
  | nil => rfl
  | cons t w ih => exact congrArg₂ _ (map_fst_markRow Z i 0 t) (ih (i + 1))

/-- Only the two-tensors from the place `p` on matter for the pieces from this place on. -/
theorem markRow_congr {Z Z' : ℕ × ℕ → A ⊗[k] A} {i p : ℕ} (t : List Elementary)
    (h : ∀ q, p ≤ q → Z (i, q) = Z' (i, q)) : markRow Z i p t = markRow Z' i p t := by
  induction t generalizing p with
  | nil => rfl
  | cons e t ih =>
    exact congrArg₂ _ (congrArg _ (h p le_rfl)) (ih fun q hq => h q (Nat.le_of_succ_le hq))

/-- Only the two-tensors from the row `i` on matter for the rows from this row on. -/
theorem markWord_congr {Z Z' : ℕ × ℕ → A ⊗[k] A} {i : ℕ} (w : List (List Elementary))
    (h : ∀ j q, i ≤ j → Z (j, q) = Z' (j, q)) : markWord Z i w = markWord Z' i w := by
  induction w generalizing i with
  | nil => rfl
  | cons t w ih =>
    exact congrArg₂ _ (markRow_congr t fun q _ => h i q le_rfl)
      (ih fun j q hj => h j q (Nat.le_of_succ_le hj))

/-- A row all of whose pieces get their two-tensors by one rule. -/
theorem markRow_eq_map {Z : ℕ × ℕ → A ⊗[k] A} {f : Elementary → Elementary × (A ⊗[k] A)} {i : ℕ}
    (p : ℕ) (t : List Elementary) (h : ∀ q e, t[q]? = some e → mark e (Z (i, p + q)) = f e) :
    markRow Z i p t = t.map f := by
  induction t generalizing p with
  | nil => rfl
  | cons e t ih =>
    refine congrArg₂ _ (h 0 e rfl) (ih _ fun q e hq => ?_)
    rw [Nat.add_right_comm]
    exact h (q + 1) e hq

/-- A word all of whose pieces get their two-tensors by one rule. -/
theorem markWord_eq_map {Z : ℕ × ℕ → A ⊗[k] A} {f : Elementary → Elementary × (A ⊗[k] A)} (i : ℕ)
    (w : List (List Elementary))
    (h : ∀ j q e, (w[j]?.bind fun t => t[q]?) = some e → mark e (Z (i + j, q)) = f e) :
    markWord Z i w = w.map (List.map f) := by
  induction w generalizing i with
  | nil => rfl
  | cons t w ih =>
    refine congrArg₂ _ (markRow_eq_map 0 t fun q e hq => ?_) (ih _ fun j q e hq => ?_)
    · rw [Nat.zero_add]
      exact h 0 q e hq
    · rw [Nat.add_right_comm]
      exact h (j + 1) q e hq

/-! ### Linearity in the two-tensor at a crossing -/

variable (k) in
/-- The values of the functions `ψ z` at the systems of arcs with `N` ends on the line depend
linearly on the two-tensor `z`. -/
def IsLinearFamily (g : A) (N : ℕ) (ψ : A ⊗[k] A → Arcs A → M) : Prop :=
  ∀ s, Valid k g N s → ∃ L : A ⊗[k] A →ₗ[k] M, ∀ z, ψ z s = L z

variable {ψ : A ⊗[k] A → Arcs A → M}

/-- Reading a piece above keeps the linear dependence. -/
theorem IsLinearFamily.readPiece (hg : IsPivotalElem k g) {b r : ℕ} (d : Elementary × (A ⊗[k] A))
    (hψ : IsLinearFamily k g (b + d.1.ends false + r) ψ) :
    IsLinearFamily k g (b + d.1.ends true + r) fun z => readPiece g b d (ψ z) := by
  obtain ⟨e, z⟩ := d
  intro s hs
  have hc : IsLinearFamily k g (b + 2 + r) ψ → Valid k g (b + 2 + r) s →
      ∃ L : A ⊗[k] A →ₗ[k] M, ∀ z', (tensorSum z fun x y =>
        ψ z' ((s.attach k (two b x y)).cross b)) = L z' := fun h hs => by
    choose L hL using fun x y => h _ ((hs.attach hg (two b x y)).cross (b := b) (by omega))
    exact ⟨∑ q ∈ (TensorProduct.exists_finset z).choose, L q.1 q.2, fun y => by
      simp [tensorSum, hL, LinearMap.sum_apply]⟩
  cases e with
  | id => exact hψ s hs
  | max =>
    refine hψ _ ?_
    convert hs.cap hg (Nat.le_add_right b r) using 1
    simp only [Elementary.ends]
    omega
  | min =>
    have hs' : Valid k g (b + r + 2) s := by
      convert hs using 1
      simp only [Elementary.ends]
      omega
    by_cases hl : s.mate b = b + 1
    · exact ⟨0, fun z => if_pos hl⟩
    · obtain ⟨L, hL⟩ := hψ _ (hs'.cup hg (Nat.le_add_right b r) hl)
      exact ⟨L, fun z => (if_neg hl).trans (hL z)⟩
  | crossPos => exact hc hψ hs
  | crossNeg => exact hc hψ hs

/-- Reading a row above keeps the linear dependence. -/
theorem IsLinearFamily.readRow (hg : IsPivotalElem k g) {b r : ℕ}
    (t : List (Elementary × (A ⊗[k] A)))
    (hψ : IsLinearFamily k g (b + simpleEnds (t.map Prod.fst) false + r) ψ) :
    IsLinearFamily k g (b + simpleEnds (t.map Prod.fst) true + r)
      fun z => readRow g b t (ψ z) := by
  induction t generalizing b with
  | nil => exact hψ
  | cons d t ih =>
    rw [List.map_cons, simpleEnds_cons] at hψ ⊢
    have h1 := ih (b := b + d.1.ends false) (by rwa [Nat.add_assoc b])
    rw [Nat.add_assoc] at h1
    have h2 := h1.readPiece hg d
    rwa [← Nat.add_assoc] at h2 ⊢

/-- The value read from a crossing is linear in its two-tensor. -/
theorem isLinearFamily_mark (hg : IsPivotalElem k g) {b r : ℕ} (he : e.isCross = true)
    {φ : Arcs A → M} (hφ : IsLinear k g (b + e.ends false + r) φ) :
    IsLinearFamily k g (b + e.ends true + r) fun z => readPiece g b (mark e z) φ := by
  intro s hs
  have hc : IsLinear k g (b + 2 + r) φ → Valid k g (b + 2 + r) s →
      ∃ L : A ⊗[k] A →ₗ[k] M, ∀ z, (tensorSum z fun x y =>
        φ ((s.attach k (two b x y)).cross b)) = L z := fun h hs => by
    obtain ⟨L, hL⟩ := (h.cross (b := b) (by omega)).two hg hs (b := b) (by omega)
    exact ⟨L, tensorSum_eq L hL⟩
  cases e with
  | crossPos => exact hc hφ hs
  | crossNeg =>
    obtain ⟨L, hL⟩ := hc hφ hs
    exact ⟨L ∘ₗ (TensorProduct.comm k A A).toLinearMap, fun z => hL _⟩
  | _ => exact absurd he (by decide)

/-- The value read from a row is linear in the two-tensor at each of its crossings. -/
theorem isLinearFamily_markRow (hg : IsPivotalElem k g) {b r : ℕ} (he : e.isCross = true)
    (Z : ℕ × ℕ → A ⊗[k] A) (i p : ℕ) {t : List Elementary} {q : ℕ} (hq : t[q]? = some e)
    {φ : Arcs A → M} (hφ : IsLinear k g (b + simpleEnds t false + r) φ) :
    IsLinearFamily k g (b + simpleEnds t true + r) fun z =>
      readRow g b (markRow (Function.update Z (i, p + q) z) i p t) φ := by
  induction t generalizing b p q with
  | nil => simp at hq
  | cons e' t ih =>
    rw [simpleEnds_cons, ← Nat.add_assoc] at hφ ⊢
    rw [Nat.add_assoc _ (simpleEnds t true)]
    rcases q with _ | q
    · obtain rfl : e' = e := by simpa using hq
      have h1 := IsLinear.readRow hg (b := b + e'.ends false) (r := r) (markRow Z i (p + 1) t)
        (by rwa [map_fst_markRow])
      rw [map_fst_markRow, Nat.add_assoc _ (simpleEnds t true)] at h1
      refine (congrArg (IsLinearFamily k g _) (funext fun z => ?_)).mpr
        (isLinearFamily_mark hg he h1)
      rw [markRow, readRow, Nat.add_zero, Function.update_self, markRow_congr t fun q hq =>
        Function.update_of_ne (by simp only [ne_eq, Prod.mk.injEq]; omega) _ _]
      rfl
    · have h1 := ih (b := b + e'.ends false) (p := p + 1) (q := q) (by simpa using hq) hφ
      rw [Nat.add_assoc _ (simpleEnds t true)] at h1
      refine (congrArg (IsLinearFamily k g _) (funext fun z => ?_)).mpr
        (h1.readPiece hg (mark e' (Z (i, p))))
      rw [markRow, readRow, Function.update_of_ne (by simp), Nat.add_right_comm p 1 q]
      rfl

/-- **The value read from a word is linear in the two-tensor at each of its crossings.** -/
theorem isLinearFamily_markWord (hg : IsPivotalElem k g) (he : e.isCross = true)
    (Z : ℕ × ℕ → A ⊗[k] A) (i : ℕ) {w : List (List Elementary)} {j q : ℕ}
    (hq : (w[j]?.bind fun t => t[q]?) = some e) {n t : ℕ} (hw : IsSliced w n t)
    {φ : Arcs A → M} (hφ : IsLinear k g n φ) :
    IsLinearFamily k g t fun z =>
      readWord g 0 (markWord (Function.update Z (i + j, q) z) i w) φ := by
  induction w generalizing i j t with
  | nil => simp at hq
  | cons x w ih =>
    obtain ⟨rfl, hw'⟩ := hw
    rcases j with _ | j
    · have h1 := IsLinear.readWord hg (l := 0) (r := 0) (markWord Z (i + 1) w)
        (by rwa [map_fst_markWord]) (by rwa [Nat.zero_add, Nat.add_zero])
      have h2 := isLinearFamily_markRow hg he Z i 0 (b := 0) (r := 0) (t := x) (q := q)
        (by simpa using hq) h1
      rw [Nat.zero_add, Nat.add_zero] at h2
      refine (congrArg (IsLinearFamily k g _) (funext fun z => ?_)).mpr h2
      rw [markWord, readWord, Nat.zero_add, Nat.add_zero, markWord_congr w fun j' q' hj' =>
        Function.update_of_ne (by simp only [ne_eq, Prod.mk.injEq]; omega) _ _]
    · have h1 := ih (i + 1) (j := j) (by simpa using hq) hw'
      have h2 := IsLinearFamily.readRow hg (b := 0) (r := 0) (markRow Z i 0 x)
        (by rwa [map_fst_markRow, Nat.zero_add, Nat.add_zero])
      rw [map_fst_markRow, Nat.zero_add, Nat.add_zero] at h2
      refine (congrArg (IsLinearFamily k g _) (funext fun z => ?_)).mpr h2
      rw [markWord, readWord, markRow_congr x fun q' _ => Function.update_of_ne (by simp) _ _,
        Nat.add_right_comm i 1 j]
      rfl

end Supplements.FramedMoves
