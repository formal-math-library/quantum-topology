import Canon.Lemmas.FurtherTheory.StolzTeichner.CorePairing
import Canon.Lemmas.FurtherTheory.StolzTeichner.CutTorus
import Canon.Lemmas.FurtherTheory.StolzTeichner.CylinderVacuum
import Canon.Lemmas.FurtherTheory.StolzTeichner.TorusSpinors

/-!
# Tori over the point, cut into annuli

Two parallel circles cut a torus over the point into two annuli.  The spinor `θ` of the torus with
periodic spin structure is not zero along the circles.

## Main definitions

* `FurtherTheory.SuperTorus.pointGluing`: the torus over the point, glued from two annuli.
* `FurtherTheory.SuperTorus.cutTheta`: the spinor `θ` along the circles.
-/

open TopologicalSpace Set Module
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

open CSManifold ModuleSheaf Bordism.Over

/-- For every spinor on the core of a collar over the point, except zero, there is one with which it
has the integral one. -/
theorem Collar.exists_isPairing_one {S : CSManifold.{0}} (hS : S.IsPoint) {Y : Collar S}
    {a : Y.core.oddFunctions ⊤} (ha : a ≠ 0) : ∃ b, Y.IsPairing b a 1 := by
  obtain ⟨P, -, hP, h⟩ := Y.exists_pairingForm hS
  obtain ⟨b, hb⟩ := not_forall.1 (mt (hP.2 a) ha)
  exact ⟨(P b a)⁻¹ • b, (h _ _ _).2 (by
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hb])⟩

/-- The values along the core of a collar of a function on a closed surface that is cut there. -/
theorem isPullback_cutFirst {S : CSManifold.{0}} {Y : Collar S} {X : EuclideanFamily S}
    (φ : EuclideanFamily.Isometry (.id S) Y.toEuclideanFamily X) (hφ : IsHomeomorph φ.map)
    (hX : IsProperMap X.proj) (h : (cutFirst φ hφ hX).core ⊆ (closedBordism X hX).core)
    {a : X.total.functions ⊤} {a' : Y.core.functions ⊤} :
    ((Germ.ofSubset h).comp ((cutFirst φ hφ hX).outgoing.comp Y.inclGerm)).IsPullback a a' ↔
      (φ.map.comp Y.incl).onGlobal a = a' := by
  have e := (Germ.comp_assoc (Germ.ofSubset h) (cutFirst φ hφ hX).outgoing Y.inclGerm).symm.trans
    (congrArg (Germ.comp · _) (Germ.ofSubset_comp_mk h _))
  refine (iff_of_eq (congrArg (Germ.IsPullback · a a') e)).trans ?_
  exact Collar.isPullback_comp_inclGerm.trans ⟨fun h => h.2, fun h => ⟨fun _ => trivial, h⟩⟩

/-- Translations by points of the plane with `θ = 0` do not change the coordinate `θ`. -/
theorem PlaneChart.moved_θ {M S : CSManifold.{0}} (p : Hom M S) (C : PlaneChart M)
    {a : PlanePoint S ⊤} (ha : a.θ = 0) : (C.moved p a.translation).coords.θ = C.coords.θ := by
  let r : S.functions ⊤ →ₐ[ℂ] M.functions C.domain :=
    ((M.restrict (V := Opens.comap p.toContinuousMap ⊤) fun _ _ => trivial).comp
      (p.pullback ⊤)).toAlgHom
  change r a.θ + r 1 * _ = _
  rw [ha, map_zero, map_one, one_mul, zero_add]

namespace SuperTorus

variable {τ : EuclideanSpace ℝ (Fin 0) → ℂ}
  (hτ : ContDiffOn ℝ ∞ τ (⊤ : Opens (EuclideanSpace ℝ (Fin 0))))
  (h0 : ∀ s : (⊤ : Opens (EuclideanSpace ℝ (Fin 0))), 0 < (τ s).im) (s : ℤˣ × ℤˣ)

/-- The two circles over the point. -/
abbrev pointCut : Collar.Over 𝓘(ℝ, Unit) Unit (superDomain 0 0 ⊤) :=
  ⟨cutCollar hτ h0 s, .const _ _ ()⟩

/-- The first annulus over the point. -/
abbrev pointFirst : Bordism.Over (emptyOver _ _ _) (pointCut hτ h0 s) :=
  ⟨firstAnnulus hτ h0 s, .const _ _ (), Germ.isOver_of_isEmpty _ _ _, Germ.isOver_const _ _⟩

/-- The second annulus over the point. -/
abbrev pointSecond : Bordism.Over (pointCut hτ h0 s) (emptyOver _ _ _) :=
  ⟨secondAnnulus hτ h0 s, .const _ _ (), Germ.isOver_const _ _, Germ.isOver_of_isEmpty _ _ _⟩

/-- The torus over the point is glued from the two annuli. -/
def pointGluing : Gluing (pointFirst hτ h0 s) (pointSecond hτ h0 s) (pointTorus hτ h0 s) where
  first := .ofSubset ((subset_univ _).trans
    (core_closedBordism (family hτ h0 s) (isProperMap_proj hτ h0 s)).superset)
  second := .ofSubset ((subset_univ _).trans
    (core_closedBordism (family hτ h0 s) (isProperMap_proj hτ h0 s)).superset)
  isGluing := isGluing_cut (ofCutCollar hτ h0 s) (isHomeomorph_ofCutCollar hτ h0 s)
    (isProperMap_proj hτ h0 s)
  isOver_first := Germ.isOver_const _ ()
  isOver_second := Germ.isOver_const _ ()

variable {hτ h0 s}

instance : ConnectedSpace (Points (⊤ : Opens (EuclideanSpace ℝ (Fin 0)))) :=
  have : ConnectedSpace (AddCircle (1 : ℝ)) :=
    (QuotientAddGroup.mk_surjective (s := AddSubgroup.zmultiples (1 : ℝ))).connectedSpace
      (AddCircle.continuous_mk' 1)
  have : ConnectedSpace (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) :=
    { toPreconnectedSpace := inferInstance, toNonempty := ⟨⟨0, trivial⟩⟩ }
  inferInstance

theorem exists_side :
    (∃ y : AddCircle (1 : ℝ), 0 < side y) ∧ ∃ y : AddCircle (1 : ℝ), side y < 0 :=
  have h := mem_closure_side (y := 0) ((side_coe 0).trans (by simp))
  ⟨closure_nonempty_iff.1 ⟨0, h.1⟩, closure_nonempty_iff.1 ⟨0, h.2⟩⟩

/-- The annuli have no closed components, so no closed spinors except zero. -/
theorem closedSpinors_pointFirst : (pointFirst hτ h0 s).closedSpinors = ⊥ := by
  refine Bordism.closedSpinors_eq_bot _ isPoint_superDomain fun y _ h => ?_
  have e : connectedComponent y = univ := PreconnectedSpace.connectedComponent_eq_univ
    (X := Points (⊤ : Opens (EuclideanSpace ℝ (Fin 0)))) y
  obtain ⟨a, ha⟩ := exists_side.2
  obtain ⟨b, hb, e'⟩ := (core_cutFirst (ofCutCollar hτ h0 s) (isHomeomorph_ofCutCollar hτ h0 s)
    (isProperMap_proj hτ h0 s)).subset ((e ▸ h) (mem_univ ((⟨0, trivial⟩, 0, a) : Points ⊤)))
  exact hb ((congrArg (fun y : Points ⊤ => side y.2.2) e').trans_lt ha)

theorem closedSpinors_pointSecond : (pointSecond hτ h0 s).closedSpinors = ⊥ := by
  refine Bordism.closedSpinors_eq_bot _ isPoint_superDomain fun y _ h => ?_
  have e : connectedComponent y = univ := PreconnectedSpace.connectedComponent_eq_univ
    (X := Points (⊤ : Opens (EuclideanSpace ℝ (Fin 0)))) y
  obtain ⟨a, ha⟩ := exists_side.1
  obtain ⟨b, hb, e'⟩ := (core_cutSecond (ofCutCollar hτ h0 s) (isHomeomorph_ofCutCollar hτ h0 s)
    (isProperMap_proj hτ h0 s)).subset ((e ▸ h) (mem_univ ((⟨0, trivial⟩, 0, a) : Points ⊤)))
  exact hb (ha.trans_eq (congrArg (fun y : Points ⊤ => side y.2.2) e').symm)

theorem finrank_pointFirst : finrank ℂ (pointFirst hτ h0 s).closedSpinors = 0 := by
  rw [closedSpinors_pointFirst, finrank_bot]

theorem finrank_pointSecond : finrank ℂ (pointSecond hτ h0 s).closedSpinors = 0 := by
  rw [closedSpinors_pointSecond, finrank_bot]

theorem restrict_theta (j : ℤ) {U : Opens (wholePlane 0 ⊤).space}
    (hU : (covering hτ h0 1).IsSmall U) :
    (family hτ h0 1).total.restrict le_top (theta hτ h0) = (axisChart hτ h0 1 j hU).coords.θ := by
  have h := (covering hτ h0 1).fromSmall_onGlobal hU (theta hτ h0)
  rw [toQuotient_theta] at h
  have h₁ : ((covering hτ h0 1).planeChart (smallChart U) hU).coords.θ = _ := h
  have h₂ := PlaneChart.moved_θ (family hτ h0 1).proj
    ((covering hτ h0 1).planeChart (smallChart U) hU) (a := halfPoint hτ j) rfl
  exact (h₂.trans h₁).symm

variable (hτ h0) in
/-- The spinor `θ` along the circles. -/
def cutTheta : (cutCollar (q := 0) hτ h0 1).core.oddFunctions ⊤ :=
  ⟨(cutCollar hτ h0 1).incl.onGlobal (theta hτ h0),
    ((cutCollar hτ h0 1).incl.onGlobal.map_parity _).symm.trans
      ((congrArg _ parity_theta).trans (map_neg _ _))⟩

theorem cutTheta_ne_zero : cutTheta hτ h0 ≠ 0 := by
  intro h
  obtain ⟨x, -⟩ : (⟨⟨0, trivial⟩, 0, 0⟩ : Points ⊤) ∈ range (cutCollar (q := 0) hτ h0 1).incl :=
    (isAxis_circles hτ h0 1).range_incl.superset ((side_coe 0).trans (by simp))
  obtain ⟨t, hx⟩ := (cutCollar hτ h0 1).core.locallyTrivial x
  obtain ⟨c, hc, hxc⟩ := (cutCollar hτ h0 1).exists_chart ((cutCollar hτ h0 1).incl x)
  refine Collar.eval_theta_ne_zero isPoint_superDomain t hx hc hxc ?_
  obtain ⟨j, U, hU, -, rfl⟩ := hc
  let f := (cutCollar hτ h0 1).incl.pullback (axisChart hτ h0 1 j hU).domain
  have e : f (axisChart hτ h0 1 j hU).coords.θ = 0 :=
    (congrArg f (restrict_theta j hU)).symm.trans ((CSManifold.restrict_refl _ _ _).symm.trans
      (((cutCollar hτ h0 1).incl.restrict_pullback_global le_rfl _).trans
        ((congrArg _ (congrArg Subtype.val h)).trans (map_zero _))))
  exact (congrArg (t.eval hx hxc) e).trans (map_zero _)

/-- Some spinor along the circles has the integral one with `θ`. -/
theorem exists_isPairing_cutTheta : ∃ b, (cutCollar hτ h0 1).IsPairing b (cutTheta hτ h0) 1 :=
  Collar.exists_isPairing_one isPoint_superDomain cutTheta_ne_zero

end SuperTorus

end FurtherTheory

end
