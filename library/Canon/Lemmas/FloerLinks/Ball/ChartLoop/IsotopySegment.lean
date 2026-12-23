/-
An isotopy as a path of links.
-/
import Canon.Lemmas.FloerLinks.Ball.TrackInverse
import Canon.Lemmas.Lasagna.DiffeoIsotopy.FamilyIsotopy

/-!
# An isotopy as a path of links

The links of an isotopy are a smooth family, and an isotopy functor takes the isotopy to its value
on the path along this family.

* `FloerLinks.Ball.map_eq_segTo`: the value of an isotopy that arrives at a link.
-/

open scoped Manifold ContDiff
open Knot CategoryTheory

namespace FloerLinks.Ball

variable {n : ℕ} {C : Type*} [Category C]
  {Ψ : Link.IsotopyFunctor (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n C}
  {M M' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- The links of an isotopy form a family. -/
theorem isLinkFamily_toFun (f : Link.Isotopy M M') : Link.IsLinkFamily f.toFun :=
  f.contMDiff'

/-- An isotopy that arrives at a link has the value of the segment of its family. -/
theorem map_eq_segTo (f : Link.Isotopy M M') (h₀ : f.toFun 0 = M) (h₁ : f.toFun 1 = M') :
    Ψ.map f = Ψ.segTo (isLinkFamily_toFun f) 0 1 h₀ h₁ := by
  obtain ⟨ε, θ, hε, hε2, hθ, hθ0, hθ1, hθf⟩ := exists_stopped f
  rw [Link.IsotopyFunctor.segTo_eq_map]
  exact Ψ.map_eq (Link.Isotopy.isIsotopic_of_paths (isLinkFamily_toFun f) (a := 0) (b := 1)
    (η := min (ε / 3) (1 / 3)) (by positivity) (w := θ)
    (w' := fun t => 0 + Link.Isotopy.profile t • ((1 : ℝ) - 0)) hθ
    (contDiff_const.add (Link.Isotopy.contDiff_profile.smul contDiff_const))
    (fun t ht => hθ0 t (ht.trans (min_le_left _ _)))
    (fun t ht => by simp [Link.Isotopy.profile_of_le (ht.trans (min_le_right _ _))])
    (fun t ht => hθ1 t (by linarith [min_le_left (ε / 3) (1 / 3 : ℝ)]))
    (fun t ht => by
      simp [Link.Isotopy.profile_of_ge (t := t) (by linarith [min_le_right (ε / 3) (1 / 3 : ℝ)])])
    (fun t => (hθf t).symm) fun t => rfl)

end FloerLinks.Ball
