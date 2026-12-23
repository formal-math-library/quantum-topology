/-
Classes of paths that run in a subset.
-/
import Canon.Manifold3.Waldhausen.Proofs

/-!
# Paths that can be moved into a subset

If every path between points of a subset is homotopic, relative to its end points, to a path in the
subset, then maps that fix the subset fix the classes of these paths.  A path is homotopic to one in
the subset if it is one side of a square whose other sides lie in the subset.

## Main definitions

* `FurtherProofs.SmoothIsotopy.RunsIn A γ`: the class `γ` has a path in `A`.

## Main results

* `FurtherProofs.SmoothIsotopy.runsIn_of_square`;
* `FurtherProofs.SmoothIsotopy.runsIn_of_homotopy`;
* `FurtherProofs.SmoothIsotopy.fixesPathClasses_of_runsIn`.
-/

noncomputable section

open Set Function Topology
open scoped unitInterval
open Path.Homotopic (Quotient)

namespace FurtherProofs.SmoothIsotopy

open Canon (FixesPathClasses)

variable {X : Type*} [TopologicalSpace X] {A : Set X}

/-- The class of paths contains a path in the subset `A`. -/
def RunsIn (A : Set X) {x y : X} (γ : Quotient x y) : Prop :=
  ∃ p : Path x y, (∀ t, p t ∈ A) ∧ Path.Homotopic.Quotient.mk p = γ

theorem RunsIn.trans {x y z : X} {γ : Quotient x y} {δ : Quotient y z} (hγ : RunsIn A γ)
    (hδ : RunsIn A δ) : RunsIn A (γ.trans δ) := by
  obtain ⟨p, hp, rfl⟩ := hγ
  obtain ⟨q, hq, rfl⟩ := hδ
  refine ⟨p.trans q, fun t => ?_, Path.Homotopic.Quotient.mk_trans p q⟩
  rw [Path.trans_apply]
  split_ifs
  exacts [hp _, hq _]

theorem RunsIn.symm {x y : X} {γ : Quotient x y} (hγ : RunsIn A γ) : RunsIn A γ.symm := by
  obtain ⟨p, hp, rfl⟩ := hγ
  exact ⟨p.symm, fun t => hp _, Path.Homotopic.Quotient.mk_symm p⟩

/-- A map that fixes the points of a subset fixes the classes of the paths between them if each of
these has a path in the subset. -/
theorem fixesPathClasses_of_runsIn
    (h : ∀ x ∈ A, ∀ y ∈ A, ∀ p : Path x y, RunsIn A (Path.Homotopic.Quotient.mk p)) {f : C(X, X)}
    (hf : ∀ x ∈ A, f x = x) : FixesPathClasses A f := by
  intro x hx y hy p
  obtain ⟨q, hq, hqp⟩ := h x hx y hy p
  have hqp' : q.Homotopic p := Path.Homotopic.Quotient.eq.1 hqp
  refine ⟨hf x hx, hf y hy, ((hqp'.symm.map f).pathCast _ _).trans ?_⟩
  convert hqp' using 1
  exact Path.ext (funext fun t => hf _ (hq t))

/-- A path on one side of a square runs in the subset that contains the other three sides. -/
theorem runsIn_of_square (F : C(I × I, X)) (h0 : ∀ t, F (t, 0) ∈ A) (h1 : ∀ t, F (t, 1) ∈ A)
    (hr : ∀ s, F (1, s) ∈ A) {x y : X} (p : Path x y) (hp : ∀ s, p s = F (0, s)) :
    RunsIn A (Path.Homotopic.Quotient.mk p) := by
  obtain rfl : x = F (0, 0) := by rw [← hp, p.source]
  obtain rfl : y = F (0, 1) := by rw [← hp, p.target]
  let f : I → C(I, X) := fun t => ⟨fun s => F (t, s), by fun_prop⟩
  let K : (f 0).Homotopy (f 1) := ⟨F, fun s => rfl, fun s => rfl⟩
  let q : Path (0 : I) 1 := ⟨ContinuousMap.id I, rfl, rfl⟩
  have e := Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt K q)
  simp only [Path.Homotopic.Quotient.mk_trans] at e
  have hp' : Path.Homotopic.Quotient.mk p = .mk (q.map (f 0).continuous) :=
    congrArg _ (Path.ext (funext hp))
  have e' : Path.Homotopic.Quotient.mk p = ((Path.Homotopic.Quotient.mk (K.evalAt 0)).trans
      (.mk (q.map (f 1).continuous))).trans (Path.Homotopic.Quotient.mk (K.evalAt 1)).symm := by
    rw [← e, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl, hp']
  rw [e']
  exact (RunsIn.trans ⟨_, fun t => h0 t, rfl⟩ ⟨_, fun t => hr t, rfl⟩).trans
    (RunsIn.symm ⟨_, fun t => h1 t, rfl⟩)

/-- If a homotopy carries the whole space into the subset and its tracks from points of the subset
run in the subset, so does every path between points of the subset. -/
theorem runsIn_of_homotopy {R : C(X, X)} (K : (ContinuousMap.id X).Homotopy R) (hR : ∀ x, R x ∈ A)
    (hK : ∀ x ∈ A, RunsIn A (Path.Homotopic.Quotient.mk (K.evalAt x))) {x y : X} (hx : x ∈ A)
    (hy : y ∈ A) (p : Path x y) : RunsIn A (Path.Homotopic.Quotient.mk p) := by
  have e := Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt K p)
  simp only [Path.Homotopic.Quotient.mk_trans] at e
  have e' : Path.Homotopic.Quotient.mk p = ((Path.Homotopic.Quotient.mk (K.evalAt x)).trans
      (.mk (p.map R.continuous))).trans (Path.Homotopic.Quotient.mk (K.evalAt y)).symm := by
    rw [← e, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]
    rfl
  rw [e']
  exact ((hK x hx).trans ⟨_, fun t => hR _, rfl⟩).trans (hK y hy).symm

end FurtherProofs.SmoothIsotopy

end
