/-
Motions of points of the plane, the isotopies of the sphere that extend them and their ends.
-/
import Canon.Lemmas.Braid.SphereMotion.Generation
import Canon.Published3.Braid.MotionExtension
import Canon.Published3.Surface.MarkedHomeomorphisms

/-!
# Motions of points of the plane that extend to the sphere

A motion of `n` distinct points of the plane `ℂ` is also one of points of the sphere
`OnePoint ℂ`. The isotopies of the sphere that follow it are the official extensions of this motion
that keep the point `∞` at rest.

## Main results

* `Published3.Links.SphereMotion.follows_iff`: the isotopies that follow a motion.
* `Published3.Links.SphereMotion.markedGroup_eq`: the homeomorphisms that permute the marked points.
-/

open OnePoint unitInterval

namespace Published3.Links.SphereMotion

variable {n : ℕ}

/-- A motion of distinct points of the plane as a motion of points of the sphere. -/
noncomputable def sphereMotion {a b : ConfigurationSpace.Tuples n} (γ : Path a b) :
    C(I, TopCat.configurationSpace (Fin n) (OnePoint ℂ)) where
  toFun t := ⟨fun k => ((γ t).1 k : OnePoint ℂ), fun _ _ h => (γ t).2 (coe_injective h)⟩
  continuous_toFun := continuous_induced_rng.2 (continuous_pi fun k =>
    continuous_coe.comp ((continuous_apply k).comp (continuous_subtype_val.comp γ.continuous)))

/-- **The isotopies that follow a motion** are the extensions of the motion to the sphere that keep
the point `∞` at rest. -/
theorem follows_iff {A : I → OnePoint ℂ ≃ₜ OnePoint ℂ} {a b : ConfigurationSpace.Tuples n}
    {γ : Path a b} :
    Braid.SphereMotion.Follows A γ ↔ ExtendsMotion {∞} (sphereMotion γ) A := by
  have h0 (t : I) (k : Fin n) : A t (((sphereMotion γ) 0).1 k) = A t (a.1 k : OnePoint ℂ) :=
    congrArg (fun q : ConfigurationSpace.Tuples n => A t (q.1 k : OnePoint ℂ)) γ.source
  constructor
  · refine fun h => ⟨h.continuous, h.zero, fun t x hx => ?_,
      fun t k => (h0 t k).trans (h.apply t k)⟩
    obtain rfl := Set.mem_singleton_iff.1 hx
    exact h.infty t
  · exact fun h => ⟨h.continuous, h.zero, fun t => h.apply_of_mem t ∞ rfl,
      fun t k => (h0 t k).symm.trans (h.apply_zero t k)⟩

/-- **The homeomorphisms that permute the marked points** `0, …, n - 1, ∞` of the sphere. -/
theorem markedGroup_eq (n : ℕ) : Braid.SphereMotion.markedGroup n =
    Surface.markedHomeo (insert ∞ (((↑) : ℂ → OnePoint ℂ) '' Braid.SphereMotion.natPoints n)) :=
  rfl

end Published3.Links.SphereMotion
