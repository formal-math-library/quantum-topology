import Canon.FurtherTheory.StolzTeichner.FermionicTwist.FockModule
import Canon.Lemmas.FurtherTheory.StolzTeichner.ClosedValue
import Canon.Lemmas.FurtherTheory.StolzTeichner.HarmonicTorus
import Canon.Lemmas.FurtherTheory.StolzTeichner.SquareTorus

/-!
# The harmonic spinors on tori over the point

The spinor `θ` spans the harmonic spinors on the torus with periodic spin structure.  For the other
spin structures there are none except zero.  The rotation of the square torus has two lifts to its
spinors, and each multiplies `θ` by its own factor.

## Main definitions

* `FurtherTheory.closedOverPoint`: closed surfaces over the point, as bordisms.
* `FurtherTheory.SuperTorus.pointTorus`: the torus over the point, as a bordism.
* `FurtherTheory.SuperTorus.thetaBasis`: the basis `θ` of its harmonic spinors.
* `FurtherTheory.SuperTorus.squareMap`: the rotation of the square torus.
-/

open TopologicalSpace Set Module
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FurtherTheory

open CSManifold

/-- The closed spinors on closed surfaces are the harmonic ones. -/
theorem closedSpinors_closedBordism {S : CSManifold.{u}} (Y : EuclideanFamily S)
    (hY : IsProperMap Y.proj) : (closedBordism Y hY).closedSpinors = harmonicSpinors Y ⊤ := by
  refine le_antisymm (fun a ha => ha.1) fun a ha => ⟨ha, fun W hW => ?_⟩
  obtain rfl : W = ⊥ := by
    refine Opens.ext (disjoint_self.1 (hW.mono_right ?_))
    exact (subset_univ _).trans (core_closedBordism Y hY).superset
  exact eq_of_locally_eq fun x hx => hx.elim

/-- The pullback along an isometry of closed surfaces. -/
theorem isPullback_closedBordismMap {S' S : CSManifold.{u}} {f : Hom S' S} {Y' : EuclideanFamily S'}
    {hY' : IsProperMap Y'.proj} {Y : EuclideanFamily S} {hY : IsProperMap Y.proj}
    (φ : EuclideanFamily.Isometry f Y' Y) (a : Y.total.functions ⊤) :
    (closedBordismMap φ (hY' := hY') (hY := hY)).onSurface.IsPullback a (φ.map.onGlobal a) :=
  Germ.isPullback_onOpen (U := ⊤) fun _ => trivial

/-- A closed surface over the point, with its map to the point. -/
abbrev closedOverPoint {S : CSManifold.{u}} (M : EuclideanFamily S) (hM : IsProperMap M.proj) :
    Bordism.Over (emptyOver 𝓘(ℝ, Unit) Unit S) (emptyOver _ _ _) :=
  closedOver M hM (.const _ _ ())

namespace SuperTorus

variable {τ : EuclideanSpace ℝ (Fin 0) → ℂ}
  {hτ : ContDiffOn ℝ ∞ τ (⊤ : Opens (EuclideanSpace ℝ (Fin 0)))}
  {h0 : ∀ s : (⊤ : Opens (EuclideanSpace ℝ (Fin 0))), 0 < (τ s).im} {s : ℤˣ × ℤˣ}

variable (hτ h0 s) in
/-- The torus over the point, with its map to the point. -/
abbrev pointTorus :
    Bordism.Over (emptyOver 𝓘(ℝ, Unit) Unit (superDomain 0 0 ⊤)) (emptyOver _ _ _) :=
  closedOverPoint (family (q := 0) hτ h0 s) (isProperMap_proj hτ h0 s)

theorem closedSpinors_pointTorus (hs : s ≠ 1) : (pointTorus hτ h0 s).closedSpinors = ⊥ :=
  (closedSpinors_closedBordism _ (isProperMap_proj hτ h0 s)).trans (harmonicSpinors_eq_bot hs)

/-- The spinor `θ` spans the closed spinors on the torus with periodic spin structure. -/
theorem closedSpinors_periodic :
    (pointTorus hτ h0 1).closedSpinors = Submodule.span ℂ {theta hτ h0} := by
  obtain ⟨e, he, h⟩ := exists_span_eq (hτ := hτ) (h0 := h0)
  obtain rfl : e = theta hτ h0 :=
    (covering hτ h0 1).injective_onGlobal (he.trans toQuotient_theta.symm)
  exact (closedSpinors_closedBordism _ (isProperMap_proj hτ h0 1)).trans h

theorem theta_ne_zero : theta (q := 0) hτ h0 ≠ 0 := fun h =>
  oddCoord_ne_zero (pairPoint (V := ⊤) ⟨0, trivial⟩ 0) (0 : Fin 1)
    (toQuotient_theta.symm.trans ((congrArg _ h).trans (map_zero _)))

theorem finrank_periodic : finrank ℂ (pointTorus hτ h0 1).closedSpinors = 1 := by
  rw [closedSpinors_periodic]
  exact finrank_span_singleton theta_ne_zero

/-- A basis of the harmonic spinors of the torus with periodic spin structure. -/
def thetaBasis : Basis (Fin 1) ℂ (pointTorus hτ h0 1).closedSpinors :=
  FiniteDimensional.basisSingleton (Fin 1) finrank_periodic
    ⟨theta hτ h0, closedSpinors_periodic (hτ := hτ) (h0 := h0) ▸
      Submodule.mem_span_singleton_self (theta hτ h0)⟩
    fun h => theta_ne_zero (congrArg Subtype.val h)

/-- The rotation of the square torus by `v` multiplies the harmonic spinors by the inverse of
`v`. -/
theorem squareTurn_closedSpinor {v : Circle} (hv : (v : ℂ) ^ 2 = Complex.I)
    {a : (square (p := 0) 0 ⊤).total.functions ⊤}
    (ha : a ∈ harmonicSpinors (square (p := 0) 0 ⊤) ⊤) :
    (squareTurn hv).map.onGlobal a = ((v⁻¹ : Circle) : ℂ) • a := by
  obtain ⟨e, he, h⟩ := exists_span_eq (τ := fun _ => Complex.I) (hτ := contDiffOn_const)
    (h0 := im_I_pos)
  obtain rfl : e = theta _ _ :=
    (squareCovering 0 ⊤).injective_onGlobal (he.trans toQuotient_theta.symm)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (h.le ha)
  exact (map_smul _ _ _).trans ((congrArg (c • ·) (squareTurn_theta hv)).trans (smul_comm _ _ _))

/-- The rotation of the square torus with periodic spin structure, over the point. -/
def squareMap {v : Circle} (hv : (v : ℂ) ^ 2 = Complex.I) :
    Bordism.Over.Map (.id _) (pointTorus (τ := fun _ => Complex.I) contDiffOn_const im_I_pos 1)
      (pointTorus contDiffOn_const im_I_pos 1) :=
  closedOverMap (squareTurn hv) (bijOn_squareTurn hv) (SmoothMap.const_comp _ ())

theorem isPullback_squareMap {v : Circle} (hv : (v : ℂ) ^ 2 = Complex.I)
    {a : (square (p := 0) 0 ⊤).total.functions ⊤}
    (ha : a ∈ (pointTorus (τ := fun _ => Complex.I) contDiffOn_const im_I_pos 1).closedSpinors) :
    (squareMap hv).onSurface.IsPullback a (((v⁻¹ : Circle) : ℂ) • a) := by
  rw [← squareTurn_closedSpinor hv ha.1]
  exact isPullback_closedBordismMap (squareTurn hv) a

end SuperTorus

end FurtherTheory

end
