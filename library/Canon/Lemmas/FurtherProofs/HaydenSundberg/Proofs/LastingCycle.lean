/-
Cycles that every dot kills survive isotopies and deaths of circles.
-/
import Canon.Bridge.Proofs.Knot.Movie.Exist.NoLocalMax
import Canon.Bridge.Proofs.LevineZemke.NeckCutting
import Canon.Knot.BallSurface.Proofs.Khovanov.Isotopy
import Canon.Knot.BallSurface.Proofs.Khovanov.RelabelledClasses
import Canon.Lemmas.Knot.Cobordism.TimeCritical

/-!
# Cycles that survive isotopies and deaths

Call a cycle lasting if it is no boundary while the dot at every point sends it to a boundary.  On
an unlink these are the multiples of the lowest class.  The values of relabellings, of isotopies
and of deaths send lasting cycles to lasting cycles, so such a class is still there when the
circles of an unlink have been capped off.

## Main definitions

* `FurtherProofs.HaydenSundberg.IsLastingCycle`.

## Main results

* `FurtherProofs.HaydenSundberg.IsLastingCycle.deathChains`.
* `FurtherProofs.HaydenSundberg.IsLastingCycle.of_isTrack`.
-/

noncomputable section

open CategoryTheory
open Canon (LinkDiagram VirtualTangleDiagram)
open Canon.BarNatan (toKobUpToSign)
open Canon.LinkHomology
open Canon.LinkCobordism (drawnBracket)
open TopologicalFour.BallSurfaces

attribute [local instance] Mat_.linear

namespace FurtherProofs.HaydenSundberg

/-- A cycle that is no boundary, while the dot at every point sends it to a boundary. -/
structure IsLastingCycle (D : LinkDiagram) (z : Chains GaussianInt D) : Prop where
  /-- It is a cycle. -/
  differential_eq_zero : khovanovDifferential GaussianInt D z = 0
  /-- It is no boundary. -/
  notMem_range : z ∉ LinearMap.range (khovanovDifferential GaussianInt D)
  /-- Every dot sends it to a boundary. -/
  pointDot_mem_range : ∀ p, pointDot GaussianInt D p z ∈
    LinearMap.range (khovanovDifferential GaussianInt D)

variable {D C : LinkDiagram}

/-- A relabelling keeps lasting cycles. -/
theorem IsLastingCycle.relabelChains {z : Chains GaussianInt D} (h : IsLastingCycle D z)
    (M : D.Relabelling C) (hC : (VirtualTangleDiagram.ofLinkDiagram C).IsPlanar) :
    IsLastingCycle C (relabelChains GaussianInt M z) where
  differential_eq_zero := by
    rw [FarFloer.HaydenSundberg.khovanovDifferential_relabelChains M hC, h.differential_eq_zero,
      map_zero]
  notMem_range := by
    rw [FarFloer.HaydenSundberg.relabelChains_mem_range_iff M hC]
    exact h.notMem_range
  pointDot_mem_range q := by
    obtain ⟨p, rfl⟩ := M.exists_point_eq q
    have e := LinearMap.congr_fun (relabelChains_comp_pointDot (R := GaussianInt) M
      (LinkDiagram.SlidTriangle.isPlanar_of_relabelling M hC) hC p) z
    simp only [LinearMap.comp_apply] at e
    rw [← e, FarFloer.HaydenSundberg.relabelChains_mem_range_iff M hC]
    exact h.pointDot_mem_range p

/-- **The death of a free circle keeps lasting cycles.** -/
theorem IsLastingCycle.deathChains (hD : D.addCircle.IsPlanar) {z : Chains GaussianInt D.addCircle}
    (h : IsLastingCycle D.addCircle z) : IsLastingCycle D (deathChains GaussianInt D z) := by
  have hε : ∀ w, khovanovDifferential GaussianInt D
        (Canon.LinkHomology.deathChains GaussianInt D w) =
      Canon.LinkHomology.deathChains GaussianInt D
        (khovanovDifferential GaussianInt D.addCircle w) :=
    fun w => LinearMap.congr_fun (isKhovanovChainMap_deathChains (R := GaussianInt) (D := D)).2 w
  have hι : ∀ w, khovanovDifferential GaussianInt D.addCircle (birthChains GaussianInt D w) =
      birthChains GaussianInt D (khovanovDifferential GaussianInt D w) :=
    fun w => LinearMap.congr_fun (isKhovanovChainMap_birthChains (R := GaussianInt) (D := D)).2 w
  refine ⟨?_, fun ⟨c, hc⟩ => h.notMem_range ?_, fun p => ?_⟩
  · rw [hε, h.differential_eq_zero, map_zero]
  · obtain ⟨w, hw⟩ := h.pointDot_mem_range (newPoint D)
    refine ⟨pointDot GaussianInt D.addCircle (newPoint D) (birthChains GaussianInt D c) +
      birthChains GaussianInt D (Canon.LinkHomology.deathChains GaussianInt D w), ?_⟩
    have hX := LinearMap.congr_fun
      (khovanovDifferential_comp_pointDot GaussianInt D.addCircle hD (newPoint D))
      (birthChains GaussianInt D c)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hι, hc] at hX
    rw [map_add, hX, hι, hε, hw]
    exact LinearMap.congr_fun (pointDot_mul_rebirthChains_add GaussianInt D) z
  · obtain ⟨w, hw⟩ := h.pointDot_mem_range (keptPoint D p)
    refine ⟨Canon.LinkHomology.deathChains GaussianInt D w, ?_⟩
    rw [hε, hw]
    exact LinearMap.congr_fun (deathChains_comp_pointDot D p) z

/-- A cycle that differs from a lasting one by a sign and a boundary is lasting. -/
theorem IsLastingCycle.of_sub_mem (hD : D.IsPlanar) {z w : Chains GaussianInt D}
    (h : IsLastingCycle D z) (σ : ℤˣ)
    (hw : w - (σ : ℤ) • z ∈ LinearMap.range (khovanovDifferential GaussianInt D)) :
    IsLastingCycle D w := by
  have hsq : ∀ u, khovanovDifferential GaussianInt D (khovanovDifferential GaussianInt D u) = 0 :=
    LinearMap.congr_fun (bracketDifferential_comp_self 0 0 hD)
  obtain ⟨u, hu⟩ := hw
  obtain rfl : w = khovanovDifferential GaussianInt D u + (σ : ℤ) • z := by
    rw [hu, sub_add_cancel]
  refine ⟨by rw [map_add, hsq, map_zsmul, h.differential_eq_zero, smul_zero, add_zero],
    fun hmem => h.notMem_range ?_, fun p => ?_⟩
  · have h' := (Submodule.add_mem_iff_right _ (LinearMap.mem_range_self _ u)).1 hmem
    have e : z = (σ : ℤ) • ((σ : ℤ) • z) := by
      rw [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
    rw [e]
    exact zsmul_mem h' _
  · rw [map_add, map_zsmul]
    exact add_mem ⟨_, LinearMap.congr_fun (khovanovDifferential_comp_pointDot GaussianInt D hD p) u⟩
      (zsmul_mem (h.pointDot_mem_range p) _)

/-- On the diagram of a drawn link the dots at the points may be replaced by the variables of the
components. -/
theorem isLastingCycle_iff (Z : Canon.DrawnDiagram) (z : Chains GaussianInt Z.diagram) :
    IsLastingCycle Z.diagram z ↔ khovanovDifferential GaussianInt Z.diagram z = 0 ∧
      z ∉ LinearMap.range (khovanovDifferential GaussianInt Z.diagram) ∧
      ∀ i, componentAction GaussianInt Z (MvPolynomial.X i) z ∈
        LinearMap.range (khovanovDifferential GaussianInt Z.diagram) := by
  have hdot : ∀ p, khovanovDifferential GaussianInt Z.diagram z = 0 →
      (componentAction GaussianInt Z (MvPolynomial.X (pointComponent Z p)) z ∈
          LinearMap.range (khovanovDifferential GaussianInt Z.diagram) ↔
        pointDot GaussianInt Z.diagram p z ∈
          LinearMap.range (khovanovDifferential GaussianInt Z.diagram)) := fun p hz => by
    have e := eqOnHomology_componentAction_X GaussianInt Z p z hz
    have hs : componentAction GaussianInt Z (MvPolynomial.X (pointComponent Z p)) z ∈
        LinearMap.range (khovanovDifferential GaussianInt Z.diagram) ↔
        signedDot GaussianInt Z p z ∈
          LinearMap.range (khovanovDifferential GaussianInt Z.diagram) :=
      ⟨fun h => (Submodule.sub_mem_iff_right _ h).1 e,
        fun h => (Submodule.sub_mem_iff_left _ h).1 e⟩
    rw [hs, signedDot, LinearMap.smul_apply]
    split_ifs <;> simp
  refine ⟨fun h => ⟨h.1, h.2, fun i => ?_⟩, fun h => ⟨h.1, h.2.1, fun p => ?_⟩⟩
  · obtain ⟨p, rfl⟩ := pointComponent_surjective Z i
    exact (hdot p h.1).2 (h.3 p)
  · exact (hdot p h.1).1 (h.2.2 _)

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Knot.Frame X} {G : Knot.Frame Y}

/-- **The value of an isotopy keeps lasting cycles.** -/
theorem IsLastingCycle.of_isTrack {I : Knot.LinkCobordism F.link G.link} (hI : I.IsTrack)
    {ψ : drawnBracket F.drawnDiagram ⟶ drawnBracket G.drawnDiagram}
    (hψ : I.toSlab.IsFormalValue F.toDrawing G.toDrawing ((toKobUpToSign ℤ).map ψ))
    {z : Chains GaussianInt F.drawnDiagram.diagram}
    (hz : IsLastingCycle F.drawnDiagram.diagram z) :
    IsLastingCycle G.drawnDiagram.diagram (formalChains GaussianInt ψ z) := by
  obtain ⟨A', f, hf⟩ := id hI
  obtain ⟨g, -, -, he, φ, φ', σ, hv, hv', hq⟩ : IsPulledBack F G I :=
    isMovieClosed_isPulledBack.of_isotopicB_of_forall_hessian_pos
      (Knot.LinkCobordism.SameFrames.refl I).isotopicB hf.hasPosHessian
  have heuler : g.euler = 0 := by
    rw [← he, ← Knot.LinkCobordism.eulerCharacteristic_toSlab]
    exact Canon.LinkCobordism.IsTrack.eulerCharacteristic_eq hI.isTrack_toSlab
  obtain ⟨τ, hψφ⟩ := exists_eqOnHomology_of_toKobUpToSign_map_eq GaussianInt (φ := ψ) (φ' := φ)
    (Canon.LinkCobordism.IsFormalValue.eq hψ hv)
  obtain ⟨hcyc, hne, hX⟩ := (isLastingCycle_iff F.drawnDiagram z).1 hz
  set A := formalChains GaussianInt φ
  set B := formalChains GaussianInt φ'
  have hdA := LinearMap.congr_fun (khovanovDifferential_comp_formalChains φ)
  have hdB := LinearMap.congr_fun (khovanovDifferential_comp_formalChains φ')
  simp only [LinearMap.comp_apply] at hdA hdB
  obtain ⟨ε, hback⟩ := eqOnHomology_of_isIsotopicRelBoundary_stack GaussianInt
    (Knot.LinkCobordism.isIsotopicRelBoundary_toSlab hI.isotopicB_stack_reverse) hv hv'
  obtain ⟨ε', hforth⟩ := eqOnHomology_of_isIsotopicRelBoundary_stack GaussianInt
    (isIsotopicRelBoundary_reverse_stack hI) hv' hv
  refine IsLastingCycle.of_sub_mem (isPlanar_diagram G.drawnDiagram) (z := A z) ?_ τ (hψφ z hcyc)
  have hAz : khovanovDifferential GaussianInt G.drawnDiagram.diagram (A z) = 0 := by
    rw [hdA, hcyc, map_zero]
  refine (isLastingCycle_iff G.drawnDiagram (A z)).2 ⟨hAz, fun ⟨w, hw⟩ => hne ?_, fun j => ?_⟩
  · have e := hback z hcyc
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.id_apply] at e
    rw [← hw, ← hdB] at e
    exact (Submodule.sub_mem_iff_right _ (zsmul_mem (LinearMap.mem_range_self _ _) _)).1 e
  -- up to boundaries the composite is the pulled back polynomial, which kills the cycle
  have e₂ := componentAction_apply_sub_mem hX (g.pullback (MvPolynomial.X j))
  erw [constantCoeff_pullback_X_eq_zero g heuler j, zero_smul, sub_zero] at e₂
  have e := (Submodule.sub_mem_iff_left _ e₂).1 (hq (MvPolynomial.X j) z hcyc)
  rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply] at e
  obtain ⟨w, hw⟩ := e
  have hXA : khovanovDifferential GaussianInt G.drawnDiagram.diagram
      (componentAction GaussianInt G.drawnDiagram (MvPolynomial.X j) (A z)) = 0 := by
    rw [← LinearMap.comp_apply, khovanovDifferential_comp_componentAction, LinearMap.comp_apply,
      hAz, map_zero]
  have e₃ := hforth _ hXA
  rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.id_apply] at e₃
  have e₄ : B (componentAction GaussianInt G.drawnDiagram (MvPolynomial.X j) (A z)) =
      khovanovDifferential GaussianInt F.drawnDiagram.diagram ((σ : ℤ) • w) := by
    rw [map_zsmul, hw, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
  rw [e₄, ← hdA] at e₃
  exact (Submodule.sub_mem_iff_right _ (zsmul_mem (LinearMap.mem_range_self _ _) _)).1 e₃

end FurtherProofs.HaydenSundberg

end
