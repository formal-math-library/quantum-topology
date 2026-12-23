/-
Links of the sphere seen from moving points, and loops of links that are forgotten.
-/
import Canon.Lemmas.FloerLinks.Ball.ChartLoop.PoleLoops

/-!
# Links seen from moving points

A link of the sphere seen from a point off it is a link of space.  A loop of links of space is
forgotten when its value is one; a loop that is deformed through loops stays forgotten, wherever
the base link moves meanwhile.

## Main definitions and results

* `FloerLinks.SphereLoops.SeenAt`, `FloerLinks.SphereLoops.exists_seen_family`;
* `FloerLinks.SphereLoops.Forgotten`, `FloerLinks.SphereLoops.forgotten_of_square`.
-/

open scoped Manifold ContDiff
open Knot Metric Set CategoryTheory

noncomputable section

namespace FloerLinks.SphereLoops

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- Euclidean space of three dimensions. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of `ℝ⁴`. -/
private abbrev S₃ : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {n : ℕ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The link of space is the link of the sphere seen from the point `v`. -/
def SeenAt (L : Link (𝓡 3) S₃ n) (v : S₃) (M : Link (𝓡 3) E₃ n) : Prop :=
  M.toSphere = L.rotate (Lasagna.Pole.turn v)

variable {L : Link (𝓡 3) S₃ n} {v : S₃} {M M' : Link (𝓡 3) E₃ n}

/-- A view from a turned pole is a link seen from that point. -/
theorem seenAt_turnedPole_iff {c : E₃} :
    SeenAt L (Lasagna.turnedPole c) M ↔ Lasagna.IsView L c M := Iff.rfl

/-- A link of space is its sphere link seen from the pole. -/
theorem seenAt_pole (M : Link (𝓡 3) E₃ n) : SeenAt M.toSphere Lasagna.Pole.pole M :=
  Link.ext fun i t => Subtype.ext (by
    rw [Link.coe_rotate_apply, Lasagna.Pole.turn_pole]
    rfl)

/-- There is one link seen from a point. -/
theorem SeenAt.unique (h : SeenAt L v M) (h' : SeenAt L v M') : M = M' :=
  Lasagna.toSphere_injective (h.trans h'.symm)

/-- The points of the link seen. -/
theorem SeenAt.apply (h : SeenAt L v M) (i : Fin n) (t : ℝ) :
    stereoInv (M i t) = Lasagna.Pole.sphereTurn v (L i t) :=
  congrArg (fun K : Link (𝓡 3) S₃ n => K i t) h

/-- **A moving link seen from moving points off it gives a family in space.** -/
theorem exists_seen_family {U : P → Link (𝓡 3) S₃ n} (hU : Link.IsLinkFamily U) {w : P → S₃}
    (hw : ContMDiff 𝓘(ℝ, P) (𝓡 3) ∞ w) (hoff : ∀ p i t, U p i t ≠ w p) :
    ∃ Q : P → Link (𝓡 3) E₃ n, Link.IsLinkFamily Q ∧ ∀ p, SeenAt (U p) (w p) (Q p) := by
  refine Lasagna.exists_family_toSphere_eq
    (U := fun p => (U p).rotate (Lasagna.Pole.turn (w p))) (fun i => ?_) fun p i t => ?_
  · exact (Lasagna.Pole.contMDiff_sphereTurn.comp
      ((hw.comp contMDiff_fst).prodMk (hU i))).congr fun z => rfl
  · rw [Lasagna.spherePole_eq_pole]
    show Lasagna.Pole.sphereTurn (w p) (U p i t) ≠ _
    rw [ne_eq, Lasagna.Pole.sphereTurn_eq_pole_iff]
    exact hoff p i t

variable {C : Type*} [Category C] (Ψ : Link.IsotopyFunctor (𝓡 3) E₃ n C)

/-- The value of the loop of links is one. -/
def Forgotten (Q : ℝ → Link (𝓡 3) E₃ n) : Prop :=
  ∀ (hQ : Link.IsLinkFamily Q) {M : Link (𝓡 3) E₃ n} (h0 : Q 0 = M) (h1 : Q 1 = M),
    Ψ.segTo hQ 0 1 h0 h1 = 𝟙 _

variable {Ψ}

/-- **A loop deformed through loops stays forgotten.** -/
theorem forgotten_of_square {Q : ℝ × ℝ → Link (𝓡 3) E₃ n} (hQ : Link.IsLinkFamily Q)
    (hloop : ∀ s, Q (s, 1) = Q (s, 0)) (h : Forgotten Ψ fun t => Q (1, t)) :
    Forgotten Ψ fun t => Q (0, t) := by
  intro hQ₀ M h0 h1
  subst h0
  have hy : ∀ x : ℝ, ContDiff ℝ ∞ fun y : ℝ => (x, y) := fun x =>
    contDiff_const.prodMk contDiff_id
  rw [Ball.segTo_reparam (Ψ := Ψ) hQ hQ₀ (hy 0) (fun _ => rfl) rfl rfl rfl h1 rfl h1]
  have one := h (hQ.comp (hy 1)) rfl (hloop 1)
  rw [Ball.segTo_reparam (Ψ := Ψ) hQ (hQ.comp (hy 1)) (hy 1) (fun _ => rfl) rfl rfl rfl (hloop 1)
    rfl (hloop 1)] at one
  have ends : Ψ.segTo hQ (0, 1) (1, 1) (hloop 0) (hloop 1) =
      Ψ.segTo hQ (0, 0) (1, 0) rfl rfl :=
    Ψ.segTo_congr hQ hQ (fun s => by simpa using hloop s) _ _ _ _
  have e := (Ψ.segTo_comp hQ rfl (hloop 0) (hloop 1) (a := ((0 : ℝ), (0 : ℝ)))).trans
    (Ψ.segTo_comp hQ rfl rfl (hloop 1) (b := ((1 : ℝ), (0 : ℝ)))).symm
  rw [one, ends, Category.comp_id] at e
  have e' := congrArg (· ≫ Ψ.segTo hQ (1, 0) (0, 0) rfl rfl) e
  simpa [Category.assoc, Ψ.segTo_comp, Ψ.segTo_self] using e'

end FloerLinks.SphereLoops

end
