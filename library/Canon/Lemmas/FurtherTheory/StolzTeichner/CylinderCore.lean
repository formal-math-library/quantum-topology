import Canon.Lemmas.FurtherTheory.StolzTeichner.Axis
import Canon.Lemmas.FurtherTheory.StolzTeichner.CylinderFamily

/-!
# The circle in the super Euclidean cylinder

## Main results

* `FurtherTheory.SuperCylinder.isAxis_circle`: the circle `z = z̄` in the cylinder is an axis.
* `FurtherTheory.SuperCylinder.isAxial_translate_comp`: translations by real numbers preserve it.
-/

open TopologicalSpace Set
open scoped ContDiff

noncomputable section

namespace FurtherTheory.SuperCylinder

open CSManifold

variable {p : ℕ} (V : Opens (EuclideanSpace ℝ (Fin p))) (q : ℕ)

/-- The circle `z = z̄` in the cylinder is an axis. -/
theorem isAxis_circle : (cylinderFamily V q).IsAxis (cylinderHeight (V := V) ⁻¹' {0}) where
  mem_iff := by
    rintro _ ⟨a, rfl⟩ y - hya
    exact ⟨_, hya, fun x hx => height_eq_zero_iff q a hx⟩
  exists_mul := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ y - hya hyb
    refine ⟨(branchChart V q a).domain ⊓ (branchChart V q b).domain, inf_le_left, inf_le_right, 1,
      ⟨hya, hyb⟩, ?_⟩
    rw [one_mul]
    exact restrict_branch_sub q a b _ _

variable {V} {τ : EuclideanSpace ℝ (Fin p) → ℂ}

/-- A translation by real numbers preserves the functions `z - z̄`. -/
theorem isAxial_translate_comp (hτ : ContDiffOn ℝ ∞ τ V) (h : ∀ s ∈ V, (τ s).im = 0)
    {T : CSManifold.{0}} {f : Hom T (planeDomain q (cylinderOpens V))}
    (hf : (cylinderFamily V q).IsAxial f) :
    (cylinderFamily V q).IsAxial ((translate q hτ).comp f) := by
  rintro _ ⟨b, rfl⟩
  refine eq_of_locally_eq fun t ht => ?_
  obtain ⟨a, ha⟩ := exists_branchChart V q (f t)
  let W := (branchChart V q a).domain ⊓ ((branchChart V q b).pullback (translate q hτ)).domain
  refine ⟨Opens.comap f.toContinuousMap W, fun x hx => hx.2, ⟨ha, ht⟩, ?_⟩
  have e := congrArg (f.pullback W) (restrict_translate_sub q hτ h a b (W := W) inf_le_left
    inf_le_right)
  rw [f.pullback_restrict, f.pullback_restrict] at e
  refine (congrArg (fun a => (T.restrict _).toAlgHom ((f.pullback _).toAlgHom a)) (map_sub
    ((translate q hτ).pullback _).toAlgHom (branchChart V q b).coords.z _)).trans ?_
  exact e.trans ((congrArg (T.restrict _).toAlgHom (hf _ ⟨a, rfl⟩)).trans
    ((map_zero (T.restrict _).toAlgHom).trans (map_zero (T.restrict _).toAlgHom).symm))

end FurtherTheory.SuperCylinder

end
