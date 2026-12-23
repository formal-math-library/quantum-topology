/-
Reading a tangle diagram from the top down: the value of a function of systems of arcs.
-/
import Canon.Lemmas.Diagram.SlicedLookup
import Canon.Lemmas.Hopf.FramedMoves.Interchange
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# Reading a diagram from the top down

A diagram is given by its rows of elementary pieces, each piece with a two-tensor that matters at
crossings only.  At a crossing the first factor is put on the strand that comes from the upper left
and the second factor on the strand that comes from the upper right.  For a function `φ` of the
system of arcs above the lower end of the diagram, the value read at a system of arcs `s` above its
upper end is the sum of `φ` over the summands of the two-tensors, and `0` if a component closes.

The functions `φ` that occur are linear in the product along every arc.  This property is kept when
pieces are read, and it makes the value independent of how the two-tensors are written as sums.

## Main definitions

* `Supplements.FramedMoves.readPiece`, `readRow`, `readWord`: the value read.
* `Supplements.FramedMoves.IsLinear`: linearity in the products along the arcs.
-/

open HopfAlgebra Hopf TensorProduct Diagram

namespace Supplements.FramedMoves

/-! ### Two-tensors -/

/-- The elements `x` and `y` at the places `b` and `b + 1`, and `1` at the other places. -/
def two {A : Type*} [One A] (b : ℕ) (x y : A) (a : ℕ) : A :=
  if a = b then x else if a = b + 1 then y else 1

/-- The first of two elements at neighbouring places may be put last. -/
theorem two_eq_update {A : Type*} [One A] (b : ℕ) (x y : A) :
    two b x y = Function.update (two b 1 y) b x := by
  funext a
  by_cases h : a = b <;> simp [two, h]

/-- The second of two elements at neighbouring places may be put last. -/
theorem two_eq_update_succ {A : Type*} [One A] (b : ℕ) (x y : A) :
    two b x y = Function.update (two b x 1) (b + 1) y := by
  funext a
  by_cases h : a = b + 1 <;> simp [two, h]

variable {k A M : Type*} [CommRing k] [Ring A] [HopfAlgebra k A] [AddCommGroup M] [Module k M]

/-- The sum of the values of `f` at the two factors of the summands of a two-tensor, for a chosen
way of writing it as a sum of pure tensors. -/
noncomputable def tensorSum (z : A ⊗[k] A) (f : A → A → M) : M :=
  ∑ p ∈ (TensorProduct.exists_finset z).choose, f p.1 p.2

/-- For a bilinear function the sum is the value of the linear map on the tensor product. -/
theorem tensorSum_eq {f : A → A → M} (L : A ⊗[k] A →ₗ[k] M) (h : ∀ x y, L (x ⊗ₜ y) = f x y)
    (z : A ⊗[k] A) : tensorSum z f = L z := by
  conv_rhs => rw [(TensorProduct.exists_finset z).choose_spec]
  rw [map_sum]
  exact Finset.sum_congr rfl fun p _ => (h p.1 p.2).symm

/-- A function that is linear in each of its two arguments comes from the tensor product. -/
theorem exists_lift {f : A → A → M} (h1 : ∀ y, ∃ L : A →ₗ[k] M, ∀ x, f x y = L x)
    (h2 : ∀ x, ∃ L : A →ₗ[k] M, ∀ y, f x y = L y) :
    ∃ L : A ⊗[k] A →ₗ[k] M, ∀ x y, L (x ⊗ₜ y) = f x y := by
  choose L1 hL1 using h1
  choose L2 hL2 using h2
  exact ⟨TensorProduct.lift (LinearMap.mk₂ k f
    (fun x x' y => by simp [hL1]) (fun c x y => by simp [hL1])
    (fun x y y' => by simp [hL2]) (fun c x y => by simp [hL2])), fun x y => rfl⟩

open Arcs

/-! ### The value read -/

/-- The value read at a system of arcs when a piece with its left end at the place `b` is read and
then `φ` is taken. -/
noncomputable def readPiece (g : A) (b : ℕ) (d : Elementary × (A ⊗[k] A)) (φ : Arcs A → M)
    (s : Arcs A) : M :=
  match d.1 with
  | .id => φ s
  | .max => φ (s.cap k g b)
  | .min => if s.mate b = b + 1 then 0 else φ (s.cup g b)
  | _ => tensorSum d.2 fun x y => φ ((s.attach k (two b x y)).cross b)

/-- The value read at a system of arcs when a row of pieces, the first of them at the place `b`, is
read from left to right and then `φ` is taken. -/
noncomputable def readRow (g : A) :
    ℕ → List (Elementary × (A ⊗[k] A)) → (Arcs A → M) → Arcs A → M
  | _, [], φ => φ
  | b, d :: r, φ => readPiece g b d (readRow g (b + d.1.ends false) r φ)

/-- The value read at a system of arcs when the rows of a word, each beginning at the place `l`, are
read from the top down and then `φ` is taken. -/
noncomputable def readWord (g : A) (l : ℕ) :
    List (List (Elementary × (A ⊗[k] A))) → (Arcs A → M) → Arcs A → M
  | [], φ => φ
  | r :: w, φ => readRow g l r (readWord g l w φ)

/-! ### Linearity -/

variable (k) in
/-- The function `φ` is linear in the product along every arc with ends among the first `N`
places. -/
def IsLinear (g : A) (N : ℕ) (φ : Arcs A → M) : Prop :=
  ∀ s, Valid k g N s → ∀ p < N, ∃ L : A →ₗ[k] M, ∀ y, φ (s.put k g p y) = L y

variable {g : A} {N : ℕ} {s : Arcs A} {φ : Arcs A → M}

/-- A linear function is linear in the element put on one strand. -/
theorem IsLinear.attach (hg : IsPivotalElem k g) (hφ : IsLinear k g N φ) (hs : Valid k g N s)
    (m : ℕ → A) {p : ℕ} (hp : p < N) :
    ∃ L : A →ₗ[k] M, ∀ y, φ (s.attach k (Function.update m p y)) = L y := by
  obtain ⟨L, hL⟩ := hφ _ (hs.attach hg m) p hp
  refine ⟨L ∘ₗ LinearMap.mulLeft k (m (s.mate p) * s.word p) ∘ₗ antipode k, fun y => ?_⟩
  rw [attach_update hg hs, hL]
  rfl

/-- A linear function is bilinear in the elements put on two neighbouring strands. -/
theorem IsLinear.two (hg : IsPivotalElem k g) (hφ : IsLinear k g N φ) (hs : Valid k g N s)
    {b : ℕ} (hb : b + 1 < N) :
    ∃ L : A ⊗[k] A →ₗ[k] M, ∀ x y, L (x ⊗ₜ y) = φ (s.attach k (two b x y)) := by
  refine exists_lift (fun y => ?_) fun x => ?_
  · obtain ⟨L, hL⟩ := hφ.attach hg hs (FramedMoves.two b 1 y) (p := b) (by omega)
    exact ⟨L, fun x => by rw [two_eq_update, hL]⟩
  · obtain ⟨L, hL⟩ := hφ.attach hg hs (FramedMoves.two b x 1) hb
    exact ⟨L, fun y => by rw [two_eq_update_succ, hL]⟩

/-- Linearity above elements on the strands. -/
theorem IsLinear.comp_attach (hg : IsPivotalElem k g) (hφ : IsLinear k g N φ) (m : ℕ → A) :
    IsLinear k g N fun s => φ (s.attach k m) := by
  intro s hs p hp
  obtain ⟨L, hL⟩ := hφ _ (hs.attach hg m) p hp
  refine ⟨L ∘ₗ LinearMap.mulLeft k (m (s.mate p)) ∘ₗ LinearMap.mulRight k (antipode k (m p)),
    fun y => (congrArg φ (put_attach hg hs m p y)).trans ((hL _).trans ?_)⟩
  simp [mul_assoc]

/-- Linearity above a crossing. -/
theorem IsLinear.cross (hφ : IsLinear k g N φ) {b : ℕ} (hb : b + 1 < N) :
    IsLinear k g N fun s => φ (s.cross b) := by
  intro s hs p hp
  obtain ⟨L, hL⟩ := hφ _ (hs.cross hb) _ ((exch_lt hb p).2 hp)
  exact ⟨L, fun y => (congrArg φ (put_cross p y b)).trans (hL y)⟩

/-- Linearity above a maximum. -/
theorem IsLinear.cap (hg : IsPivotalElem k g) (hφ : IsLinear k g (N + 2) φ) {b : ℕ} (hb : b ≤ N) :
    IsLinear k g N fun s => φ (s.cap k g b) := by
  intro s hs p hp
  obtain ⟨L, hL⟩ := hφ _ (hs.cap hg hb) (ins b p) (by unfold ins; split_ifs <;> omega)
  exact ⟨L, fun y => (congrArg φ (put_cap p y b)).trans (hL y)⟩

/-- Linearity above a minimum. -/
theorem IsLinear.cup (hg : IsPivotalElem k g) (hφ : IsLinear k g N φ) {b : ℕ} (hb : b ≤ N) :
    IsLinear k g (N + 2) fun s => if s.mate b = b + 1 then 0 else φ (s.cup g b) := by
  intro s hs p hp
  by_cases hl : s.mate b = b + 1
  · exact ⟨0, fun y => if_pos hl⟩
  have key : ∀ p < N + 2, p ≠ b → p ≠ b + 1 →
      ∃ L : A →ₗ[k] M, ∀ y, φ ((s.put k g p y).cup g b) = L y := by
    intro p hp h1 h2
    obtain ⟨L, hL⟩ := hφ _ (hs.cup hg hb hl) (del b p) (by unfold del; split_ifs <;> omega)
    refine ⟨L ∘ₗ if s.mate p = b then LinearMap.mulLeft k (s.word (b + 1) * g)
      else if s.mate p = b + 1 then LinearMap.mulLeft k (s.word b) else LinearMap.id, fun y => ?_⟩
    rw [put_cup hg hs hl h1 h2, hL]
    split_ifs <;> rfl
  have h3 : ∀ y, ¬ (s.put k g p y).mate b = b + 1 := fun _ => hl
  simp only [h3, if_false]
  by_cases h1 : p = b ∨ p = b + 1
  · have h4 := hs.mate_mate (b + 1)
    have h5 := hs.mate_ne p
    obtain ⟨L, hL⟩ := key (s.mate p) (hs.mate_lt p hp) (by grind) (by grind)
    refine ⟨L ∘ₗ antipode k ∘ₗ LinearMap.mulRight k g, fun y => ?_⟩
    rw [put_mate hg hs, hL]
    rfl
  · exact key p hp (fun h => h1 (Or.inl h)) fun h => h1 (Or.inr h)

/-- A sum of linear functions over the summands of a two-tensor is linear. -/
theorem isLinear_tensorSum {φ : A → A → Arcs A → M} (hφ : ∀ x y, IsLinear k g N (φ x y))
    (z : A ⊗[k] A) : IsLinear k g N fun s => tensorSum z fun x y => φ x y s := by
  intro s hs p hp
  choose L hL using fun x y => hφ x y s hs p hp
  exact ⟨∑ q ∈ (TensorProduct.exists_finset z).choose, L q.1 q.2, fun y => by
    simp [tensorSum, hL, LinearMap.sum_apply]⟩

/-- Reading a piece keeps linearity.  The line below the piece has `b` places on the left of the
piece and `r` places on its right. -/
theorem IsLinear.readPiece (hg : IsPivotalElem k g) {b r : ℕ} (d : Elementary × (A ⊗[k] A))
    (hφ : IsLinear k g (b + d.1.ends false + r) φ) :
    IsLinear k g (b + d.1.ends true + r) (readPiece g b d φ) := by
  obtain ⟨e, z⟩ := d
  have hc : IsLinear k g (b + 2 + r) φ → IsLinear k g (b + 2 + r) fun s =>
      tensorSum z fun x y => φ ((s.attach k (FramedMoves.two b x y)).cross b) := fun h =>
    isLinear_tensorSum (fun x y => (h.cross (by omega)).comp_attach hg _) z
  cases e with
  | id => exact hφ
  | max =>
    have h : IsLinear k g (b + 2 + r) φ := hφ
    rw [Nat.add_right_comm] at h
    exact h.cap hg (Nat.le_add_right b r)
  | min =>
    have h : IsLinear k g (b + r) φ := hφ
    have h1 := h.cup hg (Nat.le_add_right b r)
    rw [Nat.add_right_comm] at h1
    exact h1
  | crossPos => exact hc hφ
  | crossNeg => exact hc hφ

/-- Reading a row keeps linearity. -/
theorem IsLinear.readRow (hg : IsPivotalElem k g) {b r : ℕ} (t : List (Elementary × (A ⊗[k] A)))
    (hφ : IsLinear k g (b + simpleEnds (t.map Prod.fst) false + r) φ) :
    IsLinear k g (b + simpleEnds (t.map Prod.fst) true + r) (readRow g b t φ) := by
  induction t generalizing b with
  | nil => exact hφ
  | cons d t ih =>
    rw [List.map_cons, simpleEnds_cons] at hφ ⊢
    have h1 := ih (b := b + d.1.ends false) (by rwa [Nat.add_assoc b])
    rw [Nat.add_assoc] at h1
    have h2 := h1.readPiece hg d
    rwa [← Nat.add_assoc] at h2 ⊢

/-- Reading a word with `n` ends below and `t` ends above keeps linearity. -/
theorem IsLinear.readWord (hg : IsPivotalElem k g) {l r n t : ℕ}
    (w : List (List (Elementary × (A ⊗[k] A)))) (hw : IsSliced (w.map (List.map Prod.fst)) n t)
    (hφ : IsLinear k g (l + n + r) φ) : IsLinear k g (l + t + r) (readWord g l w φ) := by
  induction w generalizing t with
  | nil => exact (show n = t from hw) ▸ hφ
  | cons x w ih => exact hw.1 ▸ (ih hw.2).readRow hg x

/-! ### Functions that agree on the systems of arcs of diagrams -/

omit [Module k M]

/-- What is taken after a piece matters only at systems of arcs that can come from a diagram. -/
theorem readPiece_congr (hg : IsPivotalElem k g) {b r : ℕ} (d : Elementary × (A ⊗[k] A))
    {ψ : Arcs A → M} (h : ∀ s, Valid k g (b + d.1.ends false + r) s → φ s = ψ s)
    (hs : Valid k g (b + d.1.ends true + r) s) :
    readPiece g b d φ s = readPiece g b d ψ s := by
  obtain ⟨e, z⟩ := d
  have hc : (∀ s, Valid k g (b + 2 + r) s → φ s = ψ s) → Valid k g (b + 2 + r) s →
      (tensorSum z fun x y => φ ((s.attach k (two b x y)).cross b)) =
        tensorSum z fun x y => ψ ((s.attach k (two b x y)).cross b) := fun h hs =>
    Finset.sum_congr rfl fun p _ => h _ ((hs.attach hg _).cross (by omega))
  cases e with
  | id => exact h s hs
  | max =>
    have h1 : ∀ s, Valid k g (b + 2 + r) s → φ s = ψ s := h
    rw [Nat.add_right_comm] at h1
    exact h1 _ (hs.cap hg (Nat.le_add_right b r))
  | min =>
    have hs' : Valid k g (b + 2 + r) s := hs
    rw [Nat.add_right_comm] at hs'
    by_cases hl : s.mate b = b + 1
    · simp [readPiece, hl]
    · simp only [readPiece, hl, if_false]
      exact h _ (hs'.cup hg (Nat.le_add_right b r) hl)
  | crossPos => exact hc h hs
  | crossNeg => exact hc h hs

/-- What is taken after a row matters only at systems of arcs that can come from a diagram. -/
theorem readRow_congr (hg : IsPivotalElem k g) {b r : ℕ} (t : List (Elementary × (A ⊗[k] A)))
    {ψ : Arcs A → M}
    (h : ∀ s, Valid k g (b + simpleEnds (t.map Prod.fst) false + r) s → φ s = ψ s)
    (hs : Valid k g (b + simpleEnds (t.map Prod.fst) true + r) s) :
    readRow g b t φ s = readRow g b t ψ s := by
  induction t generalizing b s with
  | nil => exact h s hs
  | cons d t ih =>
    rw [List.map_cons, simpleEnds_cons] at h hs
    refine readPiece_congr hg (r := simpleEnds (t.map Prod.fst) true + r) d
      (fun s hs => ih ?_ ?_) ?_
    · rwa [Nat.add_assoc b]
    · rwa [Nat.add_assoc]
    · rwa [Nat.add_assoc, ← Nat.add_assoc (d.1.ends true), ← Nat.add_assoc]

/-- What is taken after a word matters only at systems of arcs that can come from a diagram. -/
theorem readWord_congr (hg : IsPivotalElem k g) {l r n t : ℕ}
    (w : List (List (Elementary × (A ⊗[k] A)))) (hw : IsSliced (w.map (List.map Prod.fst)) n t)
    {ψ : Arcs A → M} (h : ∀ s, Valid k g (l + n + r) s → φ s = ψ s)
    (hs : Valid k g (l + t + r) s) : readWord g l w φ s = readWord g l w ψ s := by
  induction w generalizing t s with
  | nil => exact h s ((show n = t from hw) ▸ hs)
  | cons x w ih => exact readRow_congr hg x (fun s hs => ih hw.2 hs) (hw.1 ▸ hs)

/-! ### Rows and words put together -/

/-- Two rows side by side. -/
theorem readRow_append (b : ℕ) (t t' : List (Elementary × (A ⊗[k] A))) :
    readRow g b (t ++ t') φ =
      readRow g b t (readRow g (b + simpleEnds (t.map Prod.fst) false) t' φ) := by
  induction t generalizing b with
  | nil => rfl
  | cons d t ih =>
    rw [List.cons_append, readRow, readRow, ih, List.map_cons, simpleEnds_cons, Nat.add_assoc]

/-- Two words one above the other. -/
theorem readWord_append (l : ℕ) (w w' : List (List (Elementary × (A ⊗[k] A)))) :
    readWord g l (w ++ w') φ = readWord g l w (readWord g l w' φ) := by
  induction w with
  | nil => rfl
  | cons r w ih => rw [List.cons_append, readWord, readWord, ih]

/-- Vertical strands do nothing. -/
theorem readRow_replicate_id (b n : ℕ) (z : A ⊗[k] A) :
    readRow g b (List.replicate n (Elementary.id, z)) φ = φ := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, readRow, ih]
    rfl

end Supplements.FramedMoves
