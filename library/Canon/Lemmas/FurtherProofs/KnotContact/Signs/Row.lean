/-
Discs near a row of discs, each of which hangs at the last puncture of the one before it.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Chain
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.CutMotionLevels

/-!
# Discs near a row of discs

Discs with two positive punctures may break into a row of discs, each of which hangs at the last
puncture of the one before it.  The linearised equation of a disc near the row is taken with two
unknowns for each puncture of each disc of the row.

## Main definitions

* `KnotContact.RowDisc`: a disc of a row, with its ends and its target.
* `KnotContact.IsNearRow`: discs that converge to a row.
* `KnotContact.RowDisc.problem`, `KnotContact.rowChain`: the linear problems of the discs of a row.
* `KnotContact.FramedTarget.rowMotion`: motions of the domain of a disc near a row.
-/

open Set Filter Topology

noncomputable section

namespace KnotContact

open Compactness

variable {ν : Type*} {m K : ℕ}

/-- A disc of a row, with the cylinders at its ends and a framed target. -/
structure RowDisc (ν : Type*) where
  /-- The number of punctures. -/
  arity : ℕ
  /-- The number of symmetries. -/
  dim : ℕ
  /-- The disc. -/
  disc : Gluing.MarkedDisc arity dim
  /-- The cylinder at infinity. -/
  top : ν
  /-- The cylinders at the punctures. -/
  ends : Fin arity → ν
  /-- The target. -/
  target : FramedTarget

/-- The linearised equation of a disc of a row, with motions that are cut off about the punctures as
unknowns; `α` gives the exponents of the ends. -/
def RowDisc.problem (W : RowDisc ν) (α : ν → ℝ) (ρ : ℝ) (r : Vec) : DiscProblem :=
  W.target.cutProblem (fun o => α (o.elim W.top W.ends)) W.disc.point ρ W.disc.point W.disc.map r

/-- The linear problems of the discs of a row. -/
def rowChain {W : Fin (m + 1) → RowDisc ν} {s : Fin K → Σ i, Fin (W i).arity}
    (hs : ∀ l l', l < l' → (s l).1 < (s l').1 ∨ (s l).1 = (s l').1 ∧ ((s l).2 : ℕ) < (s l').2)
    (hs' : range s = {x | x.1 = Fin.last m ∨ (x.2 : ℕ) + 1 < (W x.1).arity}) (α : ν → ℝ) (ρ : ℝ)
    (r : Fin (m + 1) → Vec) : DiscProblem.Chain fun i => (W i).problem α ρ (r i) :=
  ⟨K, s, hs, hs'⟩

/-- Motions of the domain of a disc near a row, cut off about the punctures of the discs of the row.
In the coordinate `(z - y i) / t i` the disc is near the disc `i` of the row, whose punctures come
from the points `b i a`. -/
def FramedTarget.rowMotion (F : FramedTarget) (W : Fin (m + 1) → RowDisc ν) (α : ν → ℝ) (ρ : ℝ)
    (y t : Fin (m + 1) → ℝ) (b : ∀ i, Fin (W i).arity → ℝ) (x : Fin K → ℝ) (u : ℂ → Phase)
    (a : Σ i, Fin (W i).arity) : Fin 2 → ℂ → Vec :=
  F.cutMotion x u (t a.1) (y a.1) ((W a.1).disc.point a.2) ρ (α ((W a.1).ends a.2)) (b a.1 a.2)

/-- The discs `u n` of the target `T` with the punctures `x n` converge to the discs of the row `W`:
to the disc `i` in the coordinate `(z - y n i) / t n i`, with the covectors multiplied by `σ n i`.
The half circles about the points `y n i.succ` with the radii `w n i` separate the discs.  Each
puncture `a` comes from the puncture `s a` of a disc of the row, and those of the disc `i` are at
the points `b n i`.  At each disc the target `F` matches that of the row. -/
structure IsNearRow (T : Target) (L : Set Phase) (R : ℝ) (V : Cylinders ν)
    (W : Fin (m + 1) → RowDisc ν) (s : Fin K → Σ i, Fin (W i).arity) (F : FramedTarget)
    (x : ℕ → Fin K → ℝ) (u : ℕ → ℂ → Phase) (σ y t : ℕ → Fin (m + 1) → ℝ) (w : ℕ → Fin m → ℝ)
    (b : ℕ → ∀ i, Fin (W i).arity → ℝ) : Prop where
  acs_eq : EqOn T.acs F.acs punctured
  strictMono : ∀ n, StrictMono (x n)
  isEndDisc : ∀ n, IsEndDisc T L R V (x n) (W 0).top (fun a => (W (s a).1).ends (s a).2) (u n)
  zero : ∀ n, y n 0 = 0 ∧ t n 0 = 1
  radius_pos : ∀ n i, 0 < w n i
  tendsto_radius : ∀ i : Fin m, Tendsto (fun n => t n i.succ / w n i) atTop (𝓝 0) ∧
    Tendsto (fun n => w n i / t n i.castSucc) atTop (𝓝 0)
  eq_puncture : ∀ n a, b n (s a).1 (s a).2 = x n a
  eq_centre : ∀ n (i : Fin m) (a : Fin (W i.castSucc).arity), (a : ℕ) + 1 = (W i.castSucc).arity →
    b n i.castSucc a = y n i.succ
  level : ∀ i, F.TendstoLevel (W i).target L x u (fun n => t n i) (fun n => y n i) (fun n => σ n i)
    (fun n => {z | (∀ j, Fin.succ j = i → t n i * ‖z‖ ≤ w n j) ∧
      ∀ j, Fin.castSucc j = i → w n j ≤ ‖y n i + t n i * z - y n j.succ‖})
    (fun n a => (b n i a - y n i) / t n i) (W i).disc.point (W i).disc.map

end KnotContact

end
