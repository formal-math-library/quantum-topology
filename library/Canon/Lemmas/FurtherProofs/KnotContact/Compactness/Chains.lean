/-
Discs with two positive ends, and their convergence to chains of discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Discs

/-!
# Discs with two positive ends

Discs with a positive end at infinity and another one at a puncture converge to buildings, when the
edges on the two sides of this puncture lie in disjoint parts of the boundary.  Such a building may
be a chain: each disc hangs at a puncture of the one before it.

## Main definitions

* `KnotContact.Compactness.HasSides`: discs with a positive end at a puncture.
* `KnotContact.Compactness.TendstoChain`: convergence to a chain of discs.
* `KnotContact.Compactness.ChainLimit`: a subsequence of discs with such a limit, and the limit.
-/

open Set Filter Topology

noncomputable section

namespace KnotContact.Compactness

variable {ι κ : Type*}

/-- Among the ends `e i` at the punctures `b i` only that at `b i₀` has negative action.  The edges of
the disc `w` right of it are in `L₁`, those left of it in `L₀`. -/
structure HasSides (V : Cylinders ι) (L₀ L₁ : Set Phase) (b : κ → ℝ) (e : κ → ι) (i₀ : κ)
    (w : ℂ → Phase) : Prop where
  action_neg : V.action (e i₀) < 0
  action_pos : ∀ i ≠ i₀, 0 < V.action (e i)
  right : ∀ s : ℝ, b i₀ < s → (∀ i, s ≠ b i) → w s ∈ L₁
  left : ∀ s : ℝ, s < b i₀ → (∀ i, s ≠ b i) → w s ∈ L₀

/-- The discs `u n` with the punctures `a n` converge to a chain of the discs `w l`, of which the next
one hangs at the puncture `x l`.  The coordinate of the disc `w l` is `(z - q n l) / t n l`, and the
covectors are multiplied by `s n l`; the half circles of radius `r n l` about `q n (l + 1)` separate the
discs.  The puncture `j` belongs to the disc `lev j`, and tends to `b j`. -/
structure TendstoChain {m : ℕ} (lev : κ → Fin (m + 1)) (a : ℕ → κ → ℝ) (u : ℕ → ℂ → Phase)
    (b : κ → ℝ) (x : Fin m → ℝ) (w : Fin (m + 1) → ℂ → Phase) (q t s : ℕ → Fin (m + 1) → ℝ)
    (r : ℕ → Fin m → ℝ) : Prop where
  pos : (∀ n l, 0 < t n l ∧ 0 < s n l) ∧ ∀ n l, 0 < r n l
  tendsto_radius : ∀ l : Fin m, Tendsto (fun n => r n l / t n l.castSucc) atTop (𝓝 0) ∧
    Tendsto (fun n => r n l / t n l.succ) atTop atTop
  tendsto : ∀ l, TendstoDisc
    (fun n => {z | z ∈ upperHalf ∧ (∀ j, q n l + t n l * z ≠ a n j) ∧
      (∀ i : Fin m, i.succ = l → t n l * ‖z‖ ≤ r n i) ∧
      ∀ i : Fin m, i.castSucc = l → r n i ≤ ‖q n l + t n l * z - q n i.succ‖})
    (fun n => Sum.elim (fun j : {j // lev j = l} => (a n j - q n l) / t n l)
      fun i : {i : Fin m // i.castSucc = l} => (q n i.1.succ - q n l) / t n l)
    (fun n z => scaleFibre (s n l) (u n (q n l + t n l * z)))
    (Sum.elim (fun j : {j // lev j = l} => b j) fun i : {i : Fin m // i.castSucc = l} => x i) (w l)

/-- A subsequence of the discs `u n` that converges to a chain of `m + 1` discs, each of which hangs at
the last puncture of the one before it, and this chain. -/
structure ChainLimit (𝒯 : Set Target) (L : Set Phase) (R : ℝ) (V : Cylinders ι) {k : ℕ} (m : ℕ)
    (T : ℕ → Target) (a : ℕ → Fin k → ℝ) (u : ℕ → ℂ → Phase) (c : ι) (e : Fin k → ι) where
  /-- The subsequence. -/
  index : ℕ → ℕ
  /-- It is a subsequence. -/
  strictMono_index : StrictMono index
  /-- The disc to which a puncture belongs. -/
  level : Fin k → Fin (m + 1)
  /-- The punctures of a disc come before those of the next one. -/
  monotone_level : Monotone level
  /-- The places of the punctures. -/
  point : Fin k → ℝ
  /-- The punctures at which the next disc hangs. -/
  joint : Fin m → ℝ
  /-- They are the last ones. -/
  point_lt : ∀ i j, level j = i.castSucc → point j < joint i
  /-- The cylinders between the discs. -/
  chord : Fin m → ι
  /-- The targets. -/
  target : Fin (m + 1) → Target
  /-- They are in the family. -/
  mem_target : ∀ l, target l ∈ 𝒯
  /-- The discs. -/
  map : Fin (m + 1) → ℂ → Phase
  /-- They are discs with these ends. -/
  isEndDisc : ∀ l, IsEndDisc (target l) L R V
    (Sum.elim (fun j : {j // level j = l} => point j) fun i : {i : Fin m // i.castSucc = l} => joint i)
    ((Fin.cons c chord : Fin (m + 1) → ι) l)
    (Sum.elim (fun j : {j // level j = l} => e j) fun i : {i : Fin m // i.castSucc = l} => chord i)
    (map l)
  /-- The points with the coordinate zero. -/
  place : ℕ → Fin (m + 1) → ℝ
  /-- The units of length. -/
  unit : ℕ → Fin (m + 1) → ℝ
  /-- The factors of the covectors. -/
  factor : ℕ → Fin (m + 1) → ℝ
  /-- The radii of the half circles between the discs. -/
  radius : ℕ → Fin m → ℝ
  /-- The targets are the limits of the scaled ones. -/
  tendsto_target : ∀ l,
    TendstoTarget (fun n => (T (index n)).scale (factor n l)⁻¹) (target l)
  /-- The subsequence converges to the chain. -/
  tendstoChain : TendstoChain level (fun n => a (index n)) (fun n => u (index n)) point joint map place
    unit factor radius

end KnotContact.Compactness
