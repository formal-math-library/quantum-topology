/-
States of a flat link diagram: visits, smoothings and the cut colouring matrix.
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Logic.Equiv.Prod

/-!
# States of a flat link diagram

A flat diagram with crossings `X` is recorded by a permutation `σ` of the visits `X × Bool`: the
visit `(x, false)` arrives at the crossing `x` heading east, `(x, true)` heading north, and `σ`
sends a visit to the next one along the same strand.  An over-under choice `o` names the upper
visit `(x, o x)`, so that the crossing is positive exactly if `o x = false`.  A set `S` of
crossings is smoothed along the orientation by composing `σ` with the exchange of the two visits
at the crossings of `S` (`Knot.CrowellMurasugi.succ`).

Edges are named by the visit at which they end.  The colouring matrix
(`Knot.CrowellMurasugi.cutMatrix`) has the abelianised Wirtinger relations as rows, with the
column of one edge cut.  A state is planar (`Knot.CrowellMurasugi.IsFlat`) if every flow on its
edges has a potential on the regions, given by the value to the left of each edge.

This file contains auxiliary definitions for lemmas only.
-/

noncomputable section

namespace Knot.CrowellMurasugi

variable {X : Type*} [DecidableEq X]

/-- The sign of a crossing: positive if the strand that heads east is the upper one. -/
def crossingSign (o : X → Bool) (x : X) : ℤ := if o x then -1 else 1

/-- The exchange of the two visits at every crossing of `S`. -/
def flipOn (S : Finset X) : Equiv.Perm (X × Bool) :=
  Function.Involutive.toPerm (fun v => if v.1 ∈ S then (v.1, !v.2) else v) fun v => by
    by_cases h : v.1 ∈ S <;> simp [h]

/-- The next visit along the diagram with the crossings of `S` smoothed. -/
def succ (σ : Equiv.Perm (X × Bool)) (S : Finset X) : Equiv.Perm (X × Bool) := σ * flipOn S

variable {σ : Equiv.Perm (X × Bool)} {S : Finset X} {v : X × Bool}

/-- The exchange at the crossings of `S`, evaluated. -/
theorem flipOn_apply (S : Finset X) (v : X × Bool) :
    flipOn S v = if v.1 ∈ S then (v.1, !v.2) else v := rfl

/-- At a smoothed crossing the curve leaves along the other strand. -/
theorem succ_of_mem (h : v.1 ∈ S) : succ σ S v = σ (v.1, !v.2) := congrArg σ (flipOn_apply S v |>.trans (by simp [h]))

/-- At a crossing that is not smoothed the curve goes straight on. -/
theorem succ_of_notMem (h : v.1 ∉ S) : succ σ S v = σ v := congrArg σ (flipOn_apply S v |>.trans (by simp [h]))

/-- Without smoothed crossings the curve is the diagram. -/
theorem succ_empty : succ σ ∅ = σ := Equiv.ext fun _ => succ_of_notMem (by simp)

/-- Smoothings agree at the crossings where the sets agree. -/
theorem succ_congr {S' : Finset X} (h : v.1 ∈ S ↔ v.1 ∈ S') : succ σ S v = succ σ S' v := by
  by_cases hv : v.1 ∈ S
  · rw [succ_of_mem hv, succ_of_mem (h.1 hv)]
  · rw [succ_of_notMem hv, succ_of_notMem (mt h.2 hv)]

variable {R : Type*} [CommRing R]

/-- The colour of the edge that ends at `v`, in terms of the edges that leave its crossing: it is
that of the next edge, except at the lower visit of a crossing that is not smoothed. -/
def colourMix (t : Rˣ) (σ : Equiv.Perm (X × Bool)) (S : Finset X) (o : X → Bool) (v : X × Bool) :
    X × Bool → R :=
  if v.1 ∉ S ∧ v.2 ≠ o v.1 then
    ((t ^ (-crossingSign o v.1) : Rˣ) : R) • Pi.single (σ v) 1 +
      (1 - ((t ^ (-crossingSign o v.1) : Rˣ) : R)) • Pi.single (σ (v.1, !v.2)) 1
  else Pi.single (succ σ S v) 1

/-- The colouring matrix with the edge that ends at `v₀` cut. -/
def cutMatrix (t : Rˣ) (v₀ : X × Bool) (σ : Equiv.Perm (X × Bool)) (S : Finset X)
    (o : X → Bool) : Matrix (X × Bool) (X × Bool) R :=
  Matrix.of fun v => Pi.single v 1 - Function.update (colourMix t σ S o v) v₀ 0

/-- A row of the cut matrix. -/
theorem cutMatrix_row (t : Rˣ) (v₀ : X × Bool) (σ : Equiv.Perm (X × Bool)) (S : Finset X)
    (o : X → Bool) (v : X × Bool) :
    cutMatrix t v₀ σ S o v = Pi.single v 1 - Function.update (colourMix t σ S o v) v₀ 0 := rfl

/-- A ring map applies to the cut matrix through its effect on `t`. -/
theorem map_cutMatrix {R' : Type*} [CommRing R'] (f : R →+* R') (t : Rˣ) (v₀ : X × Bool)
    (σ : Equiv.Perm (X × Bool)) (S : Finset X) (o : X → Bool) :
    (cutMatrix t v₀ σ S o).map f = cutMatrix (Units.map (f : R →* R') t) v₀ σ S o := by
  ext v e
  have hf : ∀ k : ℤ, f ↑(t ^ k) = ↑(Units.map (f : R →* R') t ^ k) := fun k => by
    rw [← map_zpow]; rfl
  simp only [Matrix.map_apply, cutMatrix_row, Pi.sub_apply, map_sub, colourMix,
    Function.update_apply]
  split_ifs <;> simp [Pi.single_apply, apply_ite f, -zpow_neg, hf]

omit [DecidableEq X] in
/-- Every flow on the edges has a potential: `L v` is the value to the left of the edge that ends
at `v`, and crossing an edge from its left to its right adds its flow. -/
def IsFlat (σ : Equiv.Perm (X × Bool)) : Prop :=
  ∀ Z : X × Bool → ℚ,
    (∀ x, Z (x, false) + Z (x, true) = Z (σ (x, false)) + Z (σ (x, true))) →
    ∃ L : X × Bool → ℚ, ∀ x, L (σ (x, true)) = L (x, false) ∧
      L (x, true) = L (x, false) + Z (x, false) ∧
      L (σ (x, false)) = L (x, false) + Z (σ (x, true))

variable [Fintype X]

/-- `T` is the time of a tour: the smoothing of `S` is one closed curve, and `T v` is the number
of steps from `v₀` to `v` along it. -/
structure IsTour (σ : Equiv.Perm (X × Bool)) (S : Finset X) (v₀ : X × Bool)
    (T : X × Bool → ℕ) : Prop where
  zero : T v₀ = 0
  injective : Function.Injective T
  lt_card : ∀ v, T v < Fintype.card (X × Bool)
  step : ∀ v, succ σ S v ≠ v₀ → T (succ σ S v) = T v + 1

variable {v₀ : X × Bool} {T : X × Bool → ℕ}

/-- Every time below the number of visits occurs. -/
theorem IsTour.exists_eq (h : IsTour σ S v₀ T) {n : ℕ} (hn : n < Fintype.card (X × Bool)) :
    ∃ v, T v = n := by
  have hb : Function.Bijective fun v => (⟨T v, h.lt_card v⟩ : Fin (Fintype.card (X × Bool))) :=
    (Fintype.bijective_iff_injective_and_card _).2
      ⟨fun a b hab => h.injective (congrArg Fin.val hab), (Fintype.card_fin _).symm⟩
  obtain ⟨v, hv⟩ := hb.2 ⟨n, hn⟩
  exact ⟨v, congrArg Fin.val hv⟩

/-- The time is the number of steps from the base visit. -/
theorem IsTour.iterate (h : IsTour σ S v₀ T) {n : ℕ} (hn : n < Fintype.card (X × Bool)) :
    T ((succ σ S)^[n] v₀) = n := by
  induction n with
  | zero => exact h.zero
  | succ n ih =>
    have ih := ih (by omega)
    rw [Function.iterate_succ_apply']
    rcases eq_or_ne (succ σ S ((succ σ S)^[n] v₀)) v₀ with he | he
    · -- the curve would close too early
      exfalso
      have hret : ∀ m, T ((succ σ S)^[m] v₀) ≤ n := by
        intro m
        induction m with
        | zero => simp [h.zero]
        | succ m ihm =>
          rw [Function.iterate_succ_apply']
          rcases eq_or_ne (succ σ S ((succ σ S)^[m] v₀)) v₀ with he' | he'
          · simp [he', h.zero]
          · rw [h.step _ he']
            rcases lt_or_eq_of_le ihm with hlt | heq
            · omega
            · rw [h.injective (heq.trans ih.symm)] at he'
              exact absurd he he'
      obtain ⟨v, hv⟩ := h.exists_eq hn
      -- follow the tour backwards from `v`
      have hall : ∀ k, ∀ w, T w = k → ∃ m, (succ σ S)^[m] v₀ = w := by
        intro k
        induction k with
        | zero => exact fun w hw => ⟨0, h.injective (h.zero.trans hw.symm)⟩
        | succ k ihk =>
          intro w hw
          obtain ⟨u, hu⟩ := (succ σ S).surjective w
          have hne : succ σ S u ≠ v₀ := by
            rw [hu]
            intro hw₀
            rw [hw₀, h.zero] at hw
            omega
          obtain ⟨m, hm⟩ := ihk u (by have := h.step u hne; rw [hu, hw] at this; omega)
          exact ⟨m + 1, by rw [Function.iterate_succ_apply', hm, hu]⟩
      obtain ⟨m, hm⟩ := hall _ v hv
      have := hret m
      rw [hm, hv] at this
      omega
    · rw [h.step _ he, ih]

/-- Two tours from the same visit have the same time. -/
theorem IsTour.unique {T' : X × Bool → ℕ} (h : IsTour σ S v₀ T) (h' : IsTour σ S v₀ T') :
    T = T' := by
  funext v
  have hv : (succ σ S)^[T v] v₀ = v := h.injective (h.iterate (h.lt_card v))
  conv_rhs => rw [← hv]
  exact (h'.iterate (h.lt_card v)).symm

/-- Along a tour the next visit is one step later, or it is the base visit. -/
theorem IsTour.next_eq (h : IsTour σ S v₀ T) (v : X × Bool) :
    T (succ σ S v) = if T v + 1 = Fintype.card (X × Bool) then 0 else T v + 1 := by
  rcases eq_or_ne (succ σ S v) v₀ with he | he
  · rw [he, h.zero, if_pos]
    by_contra hne
    have hlt : T v + 1 < Fintype.card (X × Bool) := by have := h.lt_card v; omega
    have h1 := h.iterate hlt
    rw [Function.iterate_succ_apply', h.injective (h.iterate (h.lt_card v)), he, h.zero] at h1
    omega
  · rw [h.step _ he, if_neg]
    have := h.lt_card (succ σ S v)
    rw [h.step _ he] at this
    omega

/-- The sign of the crossing of `v` if `v` is its lower visit. -/
def lowerSign (v : X × Bool) : ℤ := if v.2 then 1 else -1

/-- The writhe, on the crossings that are not smoothed, of the choice of over strands that climbs
along the tour: each of these crossings is met first from below. -/
def climbingWrithe (S : Finset X) (T : X × Bool → ℕ) : ℤ :=
  ∑ x ∈ Sᶜ, lowerSign (x, decide (T (x, true) < T (x, false)))

end Knot.CrowellMurasugi
