/-
Algebraic families of stable maps are continuous.
-/
import Canon.Lemmas.GromovWitten.BehrendFantechi.FamilySurfaces
import Canon.Lemmas.GromovWitten.BehrendFantechi.FibreLimit

/-!
# Algebraic families of stable maps

A family of stable maps of complex curves to the projective line gives a continuous map from the
complex points of its base to the space of stable maps of nodal Riemann surfaces.

## Main definitions

* `GromovWitten.fibreMap`: the map of a fibre.
* `GromovWitten.FixedMaps.StableMap.moduliMap`: the class of a stable map of complex curves.

## Main results

* `GromovWitten.FixedMaps.StableMap.continuous_moduliMap`: the class of the fibre is continuous.
* `GromovWitten.FixedMaps.StableMap.exists_isNearLimit_of_tendsto`: the domains of the maps of the
  fibres over converging points converge, marked by the fibres over three values.
-/

open CategoryTheory AlgebraicGeometry Limits Filter Function Set Topology
open FurtherTheory.AnalyticPoints StableMappingClass.Moduli FurtherNotions.StableMap
open StatementNotions (lineSphere)
open StatementNotions.GromovWitten (IsStableMap IsStableFamily)
open AlgebraicGeometry.Scheme.ValuedPoints (evalOrZero)
open StatementNotions.SchemePoints (t2Space_analyticPoints pointsIn)

noncomputable section

namespace GromovWitten

attribute [local instance] Algebra.pointTopology

variable {A : Type} [CommRing A] [Algebra ℂ A] {C : Scheme.{0}}

/-- The map to the projective line of the fibre of a family over a complex point. -/
abbrev fibreMap (π : C ⟶ Spec (CommRingCat.of A)) (f : C ⟶ (projectiveLine ℂ).left)
    (p : A →ₐ[ℂ] ℂ) : Over (projectiveLine ℂ).left :=
  Over.mk (pullback.fst π (Spec.map (CommRingCat.ofHom (p : A →+* ℂ))) ≫ f)

variable {π : C ⟶ Spec (CommRingCat.of A)} {f : C ⟶ (projectiveLine ℂ).left} {g d : ℕ}

/-- The points of the total space of a separated family are a Hausdorff space. -/
theorem t2Space_totalSpace [IsSeparated π] : T2Space (analyticPoints (totalSpace π)) :=
  have : IsSeparated (totalSpace π).hom := inferInstanceAs (IsSeparated (π ≫ _))
  t2Space_analyticPoints

namespace FixedMaps.StableMap

/-- The class of the map of complex points of a stable map of complex curves. -/
def moduliMap (φ : {φ : Over (projectiveLine ℂ).left // IsStableMap φ.hom g d}) : Moduli g 0 d :=
  (exists_moduliMap g d).choose φ

theorem moduliMap_eq_iff {φ : {φ : Over (projectiveLine ℂ).left // IsStableMap φ.hom g d}}
    {f : StableMap g 0 d} : moduliMap φ = f.toModuli ↔ ∃ q, IsPointMap (lineHom φ.1) f q :=
  (exists_moduliMap g d).choose_spec.2.2 φ f

/-- The stable map of a fibre is the map of the total space on this fibre. -/
theorem IsPointMap.isMapFibre (h : IsStableFamily π f g d) {p : A →ₐ[ℂ] ℂ} {F : StableMap g 0 d}
    {q : F.curve.carrier → _} (hq : IsPointMap (lineHom (fibreMap π f p)) F q) :
    IsMapFibre (familyParameter π) (fun x => lineSphere.symm (map (lineProjection h) x)) p F
      fun x => map (fibreInclusion (isPullback_fibre h p)) (q x) :=
  have hi := isFibreSurface_of_isPointMap h hq
  ⟨hi.continuous, fun _ _ => hi.apply_eq_iff, hi.range_eq, fun x =>
    lineSphere.symm_apply_eq.2 (map_lineProjection h hq x)⟩

/-- **Smooth points of the fibres.**  A point of the domain of the map of a fibre that is no branch
of a node has a coordinate of the fibre, in every affine open part of the total space. -/
theorem IsPointMap.exists_isFibreCoordinate (h : IsStableFamily π f g d) (hd : 0 < d)
    {p : A →ₐ[ℂ] ℂ} {F : StableMap g 0 d} {q : F.curve.carrier → _}
    (hq : IsPointMap (lineHom (fibreMap π f p)) F q) {R : Type} [CommRing R] [Algebra A R]
    [Algebra ℂ R] [IsScalarTower ℂ A R] (k : Spec (CommRingCat.of R) ⟶ C) [IsOpenImmersion k]
    (hk : k ≫ π = Spec.map (CommRingCat.ofHom (algebraMap A R)))
    {O : Set (analyticPoints (totalSpace π))} (hO : IsOpen O) (e₀ : O ≃ₜ (R →ₐ[ℂ] ℂ))
    (hp₀ : ∀ y : O, (e₀ y).comp (IsScalarTower.toAlgHom ℂ A R) = familyParameter π y.1)
    {U : C.Opens} (hOU : O ⊆ pointsIn (X := totalSpace π) U)
    (hU : ∀ s : R, ∃ s' : Γ(C, U), ∀ y : O, e₀ y s = evalOrZero (X := C) s' y.1)
    {y : F.curve.carrier} (hy : y ∉ F.curve.branchSet)
    (hyO : map (fibreInclusion (isPullback_fibre h p)) (q y) ∈ O) :
    ∃ s, IsFibreCoordinate A (e₀ ⟨_, hyO⟩) s := by
  have := h.isProper
  have := t2Space_totalSpace (π := π)
  obtain ⟨u, x, hx, -⟩ := F.exists_numbersFibres hd finite_empty
  have hi := isFibreSurface_of_isPointMap h hq
  have hi' := (hq.isMapFibre h).isNodalFibre hx
  refine (exists_isFibreCoordinate_or_hasNodeChart h (l := (⊥ : Filter Unit)) hi (fun _ => hi) k hk
    hO e₀ hp₀ hOU hU ⟨_, hyO⟩).resolve_right fun h' => hy ?_
  exact (toNodalCurve_branchSet hx.curve).superset
    (HasNodeChart.mem_branchSet (D := fun _ => hx.curve) (b := fun _ => p) hi' tendsto_bot
      eventually_bot h')

/-- **Algebraic families of stable maps are continuous.** -/
theorem continuous_moduliMap (h : IsStableFamily π f g d) (hd : 0 < d) :
    Continuous fun p : A →ₐ[ℂ] ℂ => moduliMap ⟨fibreMap π f p, h.isStableMap p⟩ := by
  have := h.isProper
  have := t2Space_totalSpace (π := π)
  choose F q hq using fun p : A →ₐ[ℂ] ℂ =>
    exists_isPointMap (φ := lineHom (fibreMap π f p)) (h.isStableMap p)
  have key p : moduliMap ⟨fibreMap π f p, h.isStableMap p⟩ = (F p).toModuli :=
    moduliMap_eq_iff.2 ⟨_, hq p⟩
  simp only [key]
  exact continuous_iff_continuousAt.2 fun p => (hq p).isMapFibre h |>.tendsto_toModuli hd
    (isProperMap_familyParameter π).isClosedMap tendsto_id (fun p => (hq p).isMapFibre h)
    (lineSphere.symm.continuous.comp (continuous_map _)) fun x _ =>
      hasFibreChart_or_hasNodeChart h (isFibreSurface_of_isPointMap h (hq p))
        (fun p => isFibreSurface_of_isPointMap h (hq p)) x

/-- **The fibres near a fibre.**  The domains of the maps of the fibres over converging points,
marked by the fibres over three values, converge to that over the limit, by maps that tend to the
inclusion in the total space. -/
theorem exists_isNearLimit_of_tendsto (h : IsStableFamily π f g d) (hd : 0 < d)
    {p : ℕ → A →ₐ[ℂ] ℂ} {p₀ : A →ₐ[ℂ] ℂ} (hp : Tendsto p atTop (𝓝 p₀)) {f₀ : StableMap g 0 d}
    {q₀ : f₀.curve.carrier → _} (h₀ : IsPointMap (lineHom (fibreMap π f p₀)) f₀ q₀)
    {F : ℕ → StableMap g 0 d} {q : ∀ k, (F k).curve.carrier → _}
    (H : ∀ k, IsPointMap (lineHom (fibreMap π f (p k))) (F k) (q k)) {u : Fin 3 → OnePoint ℂ}
    {x : Fin (3 * d) → f₀.curve.carrier} (hx : f₀.NumbersFibres u x)
    (hu : ∀ c, u c ≠ OnePoint.infty) :
    ∃ (N : ℕ) (X : ∀ k, Fin (3 * d) → (F (k + N)).curve.carrier)
      (HX : ∀ k, (F (k + N)).NumbersFibres u (X k))
      (i : ∀ k, f₀.curve.carrier → (F (k + N)).curve.carrier),
      IsNearLimit hx.curve (fun k => (HX k).curve) i ∧
        ∀ y ∉ range (specialPoint hx.curve), TendsToInclusion atTop
          (fun y => map (fibreInclusion (isPullback_fibre h p₀)) (q₀ y))
          (fun k y => map (fibreInclusion (isPullback_fibre h (p (k + N)))) (q (k + N) y)) i y := by
  have := h.isProper
  have := t2Space_totalSpace (π := π)
  exact (h₀.isMapFibre h).exists_isNearLimit hd (isProperMap_familyParameter π).isClosedMap hp
    (fun k => (H k).isMapFibre h) (lineSphere.symm.continuous.comp (continuous_map _))
    (fun x _ => hasFibreChart_or_hasNodeChart h (isFibreSurface_of_isPointMap h h₀)
      (fun k => isFibreSurface_of_isPointMap h (H k)) x) hx hu

end FixedMaps.StableMap

end GromovWitten
