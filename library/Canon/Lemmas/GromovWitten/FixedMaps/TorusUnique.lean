/-
The torus acts on the domain of an assembled map in one way.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.StableField
import Canon.Lemmas.GromovWitten.FixedMaps.TorusExists

/-!
# The action of the torus on the domain of a fixed map

A torus that turns the sphere acts on the domain of a fixed stable map by a vector field that lifts
that of the sphere and vanishes at the nodes and marked points.  There is exactly one such field: it
is zero on the contracted curves, as these are stable, and on the covers it is given by the map.

## Main result

* `GromovWitten.FixedMaps.IsAssembly.existsUnique_torusField`.
-/

open Set RiemannSurface

noncomputable section

namespace GromovWitten.FixedMaps.IsAssembly

variable {g d h n a b e : ℕ} {Γ : TorusKnotBrane.FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}
  {N : Fin a ⊕ Fin b → ℕ} {C : ∀ v, StableNodalCurve (Γ.genus v) (N v)}
  {f : StableMap g (h + n) d} {i : ∀ v, (C v).carrier → f.curve.carrier}
  {j : Fin e → OnePoint ℂ → f.curve.carrier} {ζ : atlas ℂ f.curve.carrier → ℂ → ℂ} {t : ℂ}

/-- The infinitesimal automorphisms of the domain are zero on the contracted curves. -/
theorem apply_eq_zero_of_mem_range (hA : IsAssembly Γ m C f i j)
    (hζ : ζ ∈ vectorFieldsVanishing f.curve.specialSet) {v : Fin a ⊕ Fin b} (hv : ¬ IsPoint Γ m v)
    (e : atlas ℂ f.curve.carrier) {z : ℂ} (hz : e.1.symm z ∈ range (i v)) : ζ e z = 0 := by
  obtain ⟨x, hx⟩ := hz
  refine apply_eq_zero_of_mem_connectedComponent f.curve.finite_specialSet hζ
    (f.stable (i v x) fun y hy => ?_) e (hx ▸ mem_connectedComponent)
  obtain ⟨y, rfl⟩ := hA.connectedComponent_curve_subset hv x hy
  rw [(hA.curve v hv).2.2, (hA.curve v hv).2.2]

/-- **The torus acts on the domain of an assembled map in exactly one way**: one vector field that
vanishes at the nodes and marked points lifts the field `t z ∂/∂z` of the sphere. -/
theorem existsUnique_torusField (hA : IsAssembly Γ m C f i j) (ht : t ≠ 0) :
    ∃! ζ : vectorFieldsVanishing f.curve.specialSet,
      IsTorusField f.curve.node f.toFun t (ζ : atlas ℂ f.curve.carrier → ℂ → ℂ) := by
  obtain ⟨ζ, hζ, hr⟩ := hA.exists_torusField t
  exact ⟨⟨ζ, hr.mem⟩, hζ, fun ζ' hζ' => Subtype.ext <|
    (hA.isRotation ht hζ' ζ'.2 fun _ hv e _ => hA.apply_eq_zero_of_mem_range ζ'.2 hv e).unique hr⟩

end GromovWitten.FixedMaps.IsAssembly
