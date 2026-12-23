/-
Discs that end at a knot, in the complement of the knot.
-/
import Canon.Knot.Tube
import Canon.Lemmas.Covering.LocalCocycle

/-!
# Discs that end at a knot

In the complement of a knot a disc that meets the knot once is a punctured disc which ends in the
tube of the knot.  The tube without the knot carries the parallels and the meridians.  All this is
stated for a map of `ℝ × D*`, with `D*` the punctured disc, into any space.

## Main definitions

* `FurtherProofs.ContactClass.DualCore.PuncturedTube`: a tube without its core, with its
  parallels and meridians.
* `FurtherProofs.ContactClass.DualCore.IsCoreDisc`: punctured discs that end at the core.
* `FurtherProofs.ContactClass.DualCore.IsJoined`: curves joined by an annulus.
* `FurtherProofs.ContactClass.DualCore.IsFilled`: the effect of a filling on loops.
* `FurtherProofs.ContactClass.DualCore.puncturedTube`: the tube of a knot.
-/

open scoped Manifold Real
open Set Topology

noncomputable section

namespace FurtherProofs.ContactClass.DualCore

/-- The closed unit disc without its centre. -/
abbrev PuncturedDisc : Type := {z : ℂ // ‖z‖ ≤ 1 ∧ z ≠ 0}

/-- A point of the unit circle as one of the punctured disc. -/
def PuncturedDisc.ofCircle (u : Circle) : PuncturedDisc :=
  ⟨u, (Circle.norm_coe u).le, Circle.coe_ne_zero u⟩

/-- The point of the punctured disc on the positive radius. -/
def PuncturedDisc.ofRadius (s : Ioc (0 : ℝ) 1) : PuncturedDisc :=
  ⟨(s : ℝ), by simpa [abs_of_pos s.2.1] using s.2.2, by exact_mod_cast s.2.1.ne'⟩

/-- The point of the punctured disc turned by an angle. -/
def PuncturedDisc.turn (w : PuncturedDisc) (s : ℝ) : PuncturedDisc :=
  ⟨Circle.exp s * w, by simpa using w.2.1, by simpa using w.2.2⟩

/-- The part of the positive radius that starts at the rim and ends at `s`. -/
def radiusTo (s : Ioc (0 : ℝ) 1) (t : unitInterval) : Ioc (0 : ℝ) 1 :=
  ⟨1 - t * (1 - s), by nlinarith [t.2.1, t.2.2, s.2.1, s.2.2], by nlinarith [t.2.1, s.2.2]⟩

variable {X : Type*} [TopologicalSpace X]

/-- The loop of a closed curve. -/
def curveLoop (γ : C(Circle, X)) : Path (γ 1) (γ 1) where
  toFun t := γ (Circle.exp (2 * π * t))
  source' := by simp
  target' := by simp

/-- A tube about a closed curve without the curve, `2π`-periodic in its first coordinate. -/
structure PuncturedTube (X : Type*) [TopologicalSpace X] where
  /-- The parametrisation. -/
  toFun : ℝ × PuncturedDisc → X
  continuous_toFun : Continuous toFun
  periodic : ∀ t w, toFun (t + 2 * π, w) = toFun (t, w)
  injective : ∀ t w t' w', toFun (t, w) = toFun (t', w') → w = w' ∧ ∃ k : ℤ, t - t' = k * (2 * π)

namespace PuncturedTube

variable (j : PuncturedTube X) (p : ℝ × PuncturedDisc)

/-- The loop along the tube through a point. -/
def parallel : Path (j.toFun p) (j.toFun p) where
  toFun s := j.toFun (p.1 + 2 * π * s, p.2)
  continuous_toFun := j.continuous_toFun.comp (by fun_prop)
  source' := by simp
  target' := by simpa using j.periodic p.1 p.2

/-- The loop round the tube through a point. -/
def meridian : Path (j.toFun p) (j.toFun p) where
  toFun s := j.toFun (p.1, p.2.turn (2 * π * s))
  continuous_toFun := j.continuous_toFun.comp (by unfold PuncturedDisc.turn; fun_prop)
  source' := by simp [PuncturedDisc.turn]
  target' := by simp [PuncturedDisc.turn]

end PuncturedTube

/-- The closed punctured disc `f` ends at the core of the tube `j`: for `‖z‖ < r` it is `j ∘ q`, and
near the core the tube is met only there. -/
structure IsCoreDisc (j : PuncturedTube X) (f : PuncturedDisc → X) (r : ℝ)
    (q : PuncturedDisc → ℝ × PuncturedDisc) : Prop where
  isClosedEmbedding : IsClosedEmbedding f
  pos : 0 < r
  continuousOn : ContinuousOn q {z | ‖(z : ℂ)‖ < r}
  apply_eq : ∀ z : PuncturedDisc, ‖(z : ℂ)‖ < r → f z = j.toFun (q z)
  tendsto : ∀ δ > 0, ∃ s > 0, ∀ z : PuncturedDisc, ‖(z : ℂ)‖ < s → ‖((q z).2 : ℂ)‖ < δ
  near : ∃ δ > 0, ∀ (t : ℝ) (w z : PuncturedDisc), ‖(w : ℂ)‖ < δ → f z = j.toFun (t, w) →
    ‖(z : ℂ)‖ < r

/-- The closed curve `γ` and the curve `l` of period one are the ends of an annulus with the segment
`d` over the base point; the direction of `l` is free. -/
def IsJoined (γ : Circle → X) (l : ℝ → X) (d : unitInterval → X) : Prop :=
  ∃ G : C(Circle × unitInterval, X), (∀ u, G (u, 0) = γ u) ∧ (∀ t, G (1, t) = d t) ∧
    ((∀ t : ℝ, G (Circle.exp (2 * π * t), 1) = l t) ∨
      ∀ t : ℝ, G (Circle.exp (2 * π * t), 1) = l (-t))

/-- When the tube `j` is filled so that its parallels die, the loop `γ` of `S` dies and the loops of
`S` give all others. -/
def IsFilled (j : PuncturedTube X) {S : Type*} [TopologicalSpace S] (i : C(S, X)) {s₀ : S}
    (γ : Path s₀ s₀) : Prop :=
  ∀ (G : Type) [Group G] (ψ : X → X → G) (hψ : IsLocalCocycle ψ),
    (∀ p, hψ.holonomy _ (Path.Homotopic.Quotient.mk (j.parallel p)) = 1) →
      hψ.holonomy _ (Path.Homotopic.Quotient.mk (γ.map i.continuous)) = 1 ∧
      ∀ H : Subgroup G,
        (∀ l : Path s₀ s₀, hψ.holonomy _ (Path.Homotopic.Quotient.mk (l.map i.continuous)) ∈ H) →
          ∀ g : Path (i s₀) (i s₀), hψ.holonomy _ (Path.Homotopic.Quotient.mk g) ∈ H

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Knot.Link (𝓡 3) M 1} (T : Knot.Tube K)

/-- The parametrisation of the boundary torus of the tube of a knot by the plane: the vertical axis
goes to the meridian, the horizontal one to the parallel. -/
def tubeTorus (x : ℝ × ℝ) : M := T 0 (2 * π * x.1, Circle.exp (2 * π * x.2))

/-- The tube of a knot without the knot, in a set that contains the tube. -/
def puncturedTube {U : Set M} (hT : T.closedTube ⊆ U) : PuncturedTube ↥(U \ range (K 0)) where
  toFun p := ⟨T 0 (p.1, p.2), hT (mem_iUnion.2 ⟨0, _, ⟨mem_univ _, by simpa using p.2.2.1⟩, rfl⟩),
    fun ⟨s, hs⟩ => p.2.2.2 (T.disc_eq_of_apply_eq ((T.core 0 s).trans hs)).symm⟩
  continuous_toFun := ((T.contMDiff 0).continuous.comp (by fun_prop)).subtype_mk _
  periodic t w := Subtype.ext (T.periodic 0 t w)
  injective t w t' w' h :=
    let ⟨_, h1, h2⟩ := T.injective (congrArg Subtype.val h)
    ⟨Subtype.ext h1, h2⟩

end FurtherProofs.ContactClass.DualCore

end
