/-
A diagonal entry of a signed twisted triangle map.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.UnitriangularBlock

/-!
# Entries with one triangle

If all rigid triangles between three generators vanish at a set where exactly one of them is known
to, and the weighted points lie in that set, the sum of their signed weights is a unit.

## Main results

* `FloerTheory.TwistedInfinity.isUnit_finsum_triangleWeight`
-/

open scoped Manifold
open Set HeegaardFloer FloerAnalysis FloerTheory.TorsionNonvanishing
open FloerAnalysis.Surgery (trianglesVanishingAt)

noncomputable section

namespace FloerTheory.TwistedInfinity

variable {N : ℕ} {M : MultiDiagram N} {i j l : Fin N}

/-- **An entry with one triangle is a unit.**  If every rigid triangle between three generators
vanishes on `D` and exactly one is in the classes that do, then the sum of the signed weights at
points in `D` is a unit. -/
theorem isUnit_finsum_triangleWeight (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    {K : ℂ → ∀ y : SymmetricProductSpace M.Surface M.d,
      TangentSpace 𝓘(ℝ, Fin M.d → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) y}
    {x : M.Generator i j} {y : M.Generator j l} {v : M.Generator i l} {D : Set M.Surface}
    (hvanish : ∀ t : Weighted.Triangle (M.curve i) (M.curve j) (M.curve l) K x y v,
      ∀ w ∈ D, IsTriangleMultiplicity w t.1.1 0)
    (hone : (trianglesVanishingAt M i j l K x.1 y.1 v.1 D).ncard = 1)
    {L : ℕ} {p : Fin L → M.Surface} (hp : ∀ a, p a ∈ D)
    (hoff : ∀ a, p a ∉ ⋃ b, familySet M.curve b) {R : Type*} [CommRing R] (u : Fin L → R)
    (σ : Weighted.Triangle (M.curve i) (M.curve j) (M.curve l) K x y v → ℤˣ) :
    IsUnit (∑ᶠ t : Weighted.Triangle (M.curve i) (M.curve j) (M.curve l) K x y v,
      ((σ t : ℤ) : R) * Weighted.triangleWeight u (M.curve i) (M.curve j) (M.curve l) p K t) := by
  obtain ⟨w, hw⟩ := ncard_eq_one.1 hone
  obtain ⟨e, -, he, hwe⟩ := hw.ge (mem_singleton w)
  have huniq := fun e => Polygon.existsUnique_isTriangleIndex (M.isCurveFamily_curve i)
    (M.isCurveFamily_curve j) (M.isCurveFamily_curve l) (M.transverse i j hij)
    (M.transverse j l hjl) (M.transverse i l hil) (x := x.1) (y := y.1) (v := v.1) e
  let : Unique (Weighted.Triangle (M.curve i) (M.curve j) (M.curve l) K x y v) :=
    { default := ⟨⟨e, (he 0).2 rfl⟩, w, hwe⟩
      uniq := fun t => by
        have h : t.2.1 = w := hw.le ⟨t.1.1, hvanish t,
          fun μ => ⟨fun hμ => (huniq _).unique hμ t.1.2, fun e => e ▸ t.1.2⟩, t.2.2⟩
        obtain ⟨⟨e', he'⟩, w', hw'⟩ := t
        obtain rfl : w' = w := h
        obtain rfl : e' = e := hw'.2.1.symm.trans hwe.2.1
        rfl }
  rw [finsum_unique, triangleWeight_eq_one hoff _ (fun a => hvanish _ _ (hp a)), mul_one]
  exact (σ default).isUnit.map (Int.castRingHom R)

end FloerTheory.TwistedInfinity

end
