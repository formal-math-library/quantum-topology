/-
Tethers of systems of circles to the basepoint and the chains of points on their tori.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.Chain

/-!
# Tethers and positions

A tether of a family of `d` circles is a base angle on every circle together with a rational chain
that runs from `d` times the basepoint to the base points.  Followed by the arcs to given angles it
is the position chain of the tuple of points at these angles.  Position chains of one family pair
as the shifts of the tether along the arcs differ.

## Main definitions

* `FloerTheory.AbsoluteGrading.Tether`: base angles and a chain.
* `FloerTheory.AbsoluteGrading.IsTether`: the chain ends at the base points and `d` times at the
  basepoint and is pushed apart from its ends.
* `FloerTheory.AbsoluteGrading.position`: the chain of a tuple of angles.
* `FloerTheory.AbsoluteGrading.tetherShift`: the pairing of the tether with the arcs.

## Main results

* `FloerTheory.AbsoluteGrading.pairing_position_position`: two positions of one family.
* `FloerTheory.AbsoluteGrading.pairing_position_add_turns`: whole turns add multiples of the
  circles.
-/

noncomputable section

open Set FloerAnalysis FloerAnalysis.IND FloerAnalysis.TransverseField HeegaardFloer
open scoped Manifold ContDiff Topology Real

namespace FloerTheory.AbsoluteGrading

variable {S : Type*} {d : ℕ}

/-- Base angles on `d` circles and a rational chain of paths to them. -/
structure Tether (S : Type*) (d : ℕ) where
  /-- The base angles. -/
  base : Fin d → ℝ
  /-- The chain. -/
  chain : Chain S

/-- The tether followed by the arcs to the angles `θ`. -/
def position (τ : Tether S d) (g : Fin d → Circle → S) (θ : Fin d → ℝ) : Chain S :=
  τ.chain + arcs g τ.base θ

/-- Sums over the entries of two tuples of one point of the symmetric product agree. -/
theorem sum_eq_of_mk_eq [TopologicalSpace S] {M : Type*} [AddCommMonoid M] (f : S → M)
    {p q : Fin d → S} (h : SymmetricProductSpace.mk p = SymmetricProductSpace.mk q) :
    ∑ k, f (p k) = ∑ k, f (q k) := by
  obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff p q).1 h
  exact (Equiv.sum_comp σ fun k => f (p k)).symm

variable [TopologicalSpace S]

/-- The chain of the tether runs from `d` times `z` to the base points; its ends and the base
points are in `W` and are pushed apart from it. -/
structure IsTether (Φ : ℝ → S → S) (s : ℝ) (W : Set S) (g : Fin d → Circle → S) (z : S)
    (τ : Tether S d) : Prop where
  /-- The boundary of the chain. -/
  boundary : ∀ f : S → ℚ,
    chainBoundary f τ.chain = ∑ k, f (g k (Circle.exp (τ.base k))) - d * f z
  /-- The chain is pushed apart from its ends. -/
  pushable : IsPushable Φ s W τ.chain
  /-- The base points are among the ends. -/
  base_mem : ∀ k, g k (Circle.exp (τ.base k)) ∈ W

variable {Φ : ℝ → S → S} {s : ℝ} {W : Set S} {g : Fin d → Circle → S} {z : S} {τ : Tether S d}
  {θ θ' : Fin d → ℝ}

/-- A position runs from `d` times the basepoint to its points. -/
theorem IsTether.chainBoundary_position (hτ : IsTether Φ s W g z τ) (f : S → ℚ) (θ : Fin d → ℝ) :
    chainBoundary f (position τ g θ) = ∑ k, f (g k (Circle.exp (θ k))) - d * f z := by
  rw [position, map_add, hτ.boundary, chainBoundary_arcs]
  exact sub_add_sub_cancel' _ _ _

/-- A position with its points in `W` is pushed apart from its ends. -/
theorem IsTether.isPushable_position (hτ : IsTether Φ s W g z τ) (hg : ∀ k, Continuous (g k))
    (hW : PushApart Φ W (⋃ k, range (g k)) s) (hθ : ∀ k, g k (Circle.exp (θ k)) ∈ W) :
    IsPushable Φ s W (position τ g θ) :=
  hτ.pushable.add (isPushable_arcs hg hW hτ.base_mem hθ)

variable [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {V : S → ℂ}

/-- The pairing of the chain of the tether with the arcs to the angles `θ`. -/
def tetherShift (Φ : ℝ → S → S) (s : ℝ) (τ : Tether S d) (g : Fin d → Circle → S)
    (θ : Fin d → ℝ) : ℚ :=
  pairing Φ s τ.chain (arcs g τ.base θ)

/-- **Two positions of one family** pair as their shifts differ. -/
theorem pairing_position_position (hΦ : IsPush Φ V) (hs : s ≠ 0) (hg : ∀ k, Continuous (g k))
    (hW : PushApart Φ W (⋃ k, range (g k)) s)
    (hgg : PushApart Φ (⋃ k, range (g k)) (⋃ k, range (g k)) s) (hτ : IsTether Φ s W g z τ)
    (hθ : ∀ k, g k (Circle.exp (θ k)) ∈ W) :
    pairing Φ s (position τ g θ) (position τ g θ') =
      tetherShift Φ s τ g θ' - tetherShift Φ s τ g θ := by
  simp only [position, map_add, LinearMap.add_apply, tetherShift,
    pairing_self hΦ hs hτ.pushable, pairing_arcs_self hΦ hs hg hgg,
    pairing_swap hΦ hs (isPushable_arcs hg hW hτ.base_mem hθ) hτ.pushable]
  ring

/-- **Arcs between two positions**, paired with any chain, are their difference. -/
theorem pairing_arcs_eq_sub (hΦ : IsPush Φ V) (hs : s ≠ 0) (hg : ∀ k, Continuous (g k))
    (hW : PushApart Φ W (⋃ k, range (g k)) s) (hτ : IsTether Φ s W g z τ)
    (hθ : ∀ k, g k (Circle.exp (θ k)) ∈ W) (hθ' : ∀ k, g k (Circle.exp (θ' k)) ∈ W)
    {Q : Chain S} (hQ : IsPushable Φ s W Q) :
    pairing Φ s (arcs g θ θ') Q = pairing Φ s (position τ g θ' - position τ g θ) Q := by
  have h := pairing_arcs_split hΦ hs hg hW hτ.base_mem hθ hθ' hQ
  simp only [position, add_sub_add_left_eq_sub, map_sub, LinearMap.sub_apply]
  exact eq_sub_iff_add_eq'.2 h

/-- **Whole turns** of the angles add multiples of the full circles, paired with any chain. -/
theorem pairing_position_add_turns (hΦ : IsPush Φ V) (hs : s ≠ 0) (hg : ∀ k, Continuous (g k))
    (hW : PushApart Φ W (⋃ k, range (g k)) s) (hτ : IsTether Φ s W g z τ)
    (hθ : ∀ k, g k (Circle.exp (θ k)) ∈ W) (m : Fin d → ℤ) {Q : Chain S}
    (hQ : IsPushable Φ s W Q) :
    pairing Φ s (position τ g fun k => θ k + m k * (2 * π)) Q = pairing Φ s (position τ g θ) Q +
      ∑ k, (m k : ℚ) *
        pairing Φ s (Finsupp.single (arc (g k) (τ.base k) (τ.base k + 2 * π)) 1) Q := by
  have hturn : ∀ (k : Fin d) (n : ℤ), g k (Circle.exp (θ k + n * (2 * π))) ∈ W := fun k n => by
    rw [Circle.exp_eq_exp.2 ⟨n, rfl⟩]
    exact hθ k
  have hWk : ∀ k, PushApart Φ W (range (g k)) s := fun k t t' ht ht' hts h0 x hx y hy =>
    hW t t' ht ht' hts h0 x hx y (mem_iUnion.2 ⟨k, hy⟩)
  have key : ∀ (k : Fin d) (n : ℤ),
      pairing Φ s (Finsupp.single (arc (g k) (τ.base k) (θ k + n * (2 * π))) 1) Q =
        pairing Φ s (Finsupp.single (arc (g k) (τ.base k) (θ k)) 1) Q +
          n * pairing Φ s (Finsupp.single (arc (g k) (τ.base k) (τ.base k + 2 * π)) 1) Q := by
    intro k n
    have step : ∀ n : ℤ,
        pairing Φ s (Finsupp.single (arc (g k) (τ.base k) (θ k + (n + 1 : ℤ) * (2 * π))) 1) Q =
          pairing Φ s (Finsupp.single (arc (g k) (τ.base k) (θ k + n * (2 * π))) 1) Q +
            pairing Φ s (Finsupp.single (arc (g k) (τ.base k) (τ.base k + 2 * π)) 1) Q := fun n => by
      have e := pairing_arcs_split hΦ hs (g := fun _ : Fin 1 => g k) (fun _ => hg k)
        (by rw [iUnion_const]; exact hWk k) (p := fun _ => τ.base k)
        (q := fun _ => θ k + n * (2 * π)) (r := fun _ => θ k + (n + 1 : ℤ) * (2 * π))
        (fun _ => hτ.base_mem k) (fun _ => hturn k n) (fun _ => hturn k (n + 1)) hQ
      simp only [arcs, Finset.univ_unique, Finset.sum_singleton] at e
      rw [← e, show θ k + ((n + 1 : ℤ) : ℝ) * (2 * π) = θ k + n * (2 * π) + 2 * π by
        push_cast; ring, pairing_circle_base hΦ hs (hg k) (hWk k) (hτ.base_mem k) (hturn k n) hQ]
    induction n with
    | zero => simp
    | succ n ih => rw [step, ih]; push_cast; ring
    | pred n ih =>
      have := step (-(n : ℤ) - 1)
      rw [sub_add_cancel, ih] at this
      push_cast at this ⊢
      linarith
  simp only [position, arcs, map_add, map_sum, LinearMap.add_apply, LinearMap.coe_sum,
    Finset.sum_apply, key, Finset.sum_add_distrib]
  ring

end FloerTheory.AbsoluteGrading
