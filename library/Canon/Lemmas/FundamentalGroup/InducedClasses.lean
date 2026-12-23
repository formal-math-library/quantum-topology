/-
Induced automorphisms and the classes of closed curves.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.FundamentalGroup.InducedAutomorphism

/-!
# Induced automorphisms and closed curves

An automorphism induced by a homeomorphism moves the conjugacy classes of closed curves as the
homeomorphism moves the curves.

## Main results

* `Homeomorph.Induces.representsLoop`
-/

open FundamentalGroup

namespace Homeomorph

variable {X : Type*} [TopologicalSpace X] {F : Type*} [Group F] {x : X}
  {θ : F →* FundamentalGroup X x} {f : X ≃ₜ X} {φ : MulAut F}

/-- An induced automorphism carries an element of a closed curve to an element of its image. -/
theorem Induces.representsLoop (hf : f.Induces θ φ) {z : F} {γ : C(Circle, X)}
    (h : RepresentsLoop (θ z) γ) : RepresentsLoop (θ (φ z)) ((f : C(X, X)).comp γ) := by
  obtain ⟨p, hp⟩ := hf
  rw [hp z]
  exact (representsLoop_mulEquivOfPath_iff p).2 (h.map _)

end Homeomorph
