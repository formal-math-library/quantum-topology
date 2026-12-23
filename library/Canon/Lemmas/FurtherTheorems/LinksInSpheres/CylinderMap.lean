/-
The map of the cylinder over a link in a 3-sphere.
-/
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.CobordismMap
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.Cylinder

/-!
# The map of a cylinder

In the product coordinates of the cylinder over a link in a 3-sphere the surface is read as the
cylinder over a link of space.  So between one marking and itself its map is the identity, and
between any two markings it keeps both degrees.

## Main results

* `FurtherTheorems.LinksInSpheres.Cobordism.exists_cylinderReading`: the reading.
* `FurtherTheorems.LinksInSpheres.isCobordismMap_cylinder`: the identity.
* `FurtherTheorems.LinksInSpheres.mem_part_of_isCobordismMap_cylinder`: both degrees are kept.
-/

open BordismB FoamCat Set Manifold Function Metric FloerLinks
open FloerLinks.Ball hiding linkMap isKhRMap_linkMap
open KhovanovStudies.RingMachine (linkMap isKhRMap_linkMap)
open Lasagna.GlTwo (R3)
open scoped ContDiff Topology

noncomputable section

namespace FurtherTheorems.LinksInSpheres

/-- The unit sphere of four-space. -/
private abbrev S₃ : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {X : LinkInSphere}

namespace Marking

variable (P : Marking X)

/-- The standard chart leaves out the pole. -/
theorem chart_point : P.chart.point = P.toBall (P.toDiffeo Knot.spherePole) := by
  rw [toBall, P.toDiffeo.symm_apply_apply]
  rfl

/-- The standard chart is stereographic projection. -/
theorem chart_toFun (x : R3) : P.chart.toFun x = P.toBall (P.toDiffeo (Knot.stereoInv x)) := by
  rw [toBall, P.toDiffeo.symm_apply_apply]
  exact (UnitBall.retract_stereoInv x).symm

/-- The link misses the pole. -/
theorem pole_notMem : P.toDiffeo Knot.spherePole ∉ X.link.carrier := by
  rintro ⟨v, hv, h⟩
  rw [P.isLinkSeen'] at hv
  obtain ⟨i, s, a, -, rfl⟩ := hv
  exact Knot.range_stereoInv_eq_compl_pole.le ⟨P.link i s, rfl⟩ (P.toDiffeo.injective h)

end Marking

/-- **The cylinder over a link is read as a cylinder.** -/
theorem Cobordism.exists_cylinderReading (P Q : Marking X) {b : LinkChart Q.ball}
    (hb : b.point = Q.toBall (P.toDiffeo Knot.spherePole))
    (hb' : ∀ x, b.toFun x = Q.toBall (P.toDiffeo (Knot.stereoInv x))) :
    ∃ (Θ : S₃ × ℝ → (cylinder X).space.carrier) (S : Knot.LinkCobordism P.chart.link b.link),
      IsSlabChart (cylinder X).space P.toDiffeo P.toDiffeo Θ ∧
        IsChartReading P.toBall Q.toBall (cylinder X).surface P.toDiffeo P.toDiffeo Θ
          Knot.spherePole Knot.stereoInv S ∧
        ∀ t x, (x, t) ∈ S.carrier ↔ x ∈ P.link.carrier := by
  have hP := (Exists.choose_spec (existsUnique_cylinderSurface X)).1
  obtain ⟨Θ, Φ, hΘ, hcol, hΦ, hfoot⟩ := exists_isSlabChart_of_cylinder (W := (cylinder X).space)
    (cylinderDiffeomorph X.sphere) (Diffeomorph.refl (𝓡 3) X.sphere.carrier ∞)
    ⟨1, one_pos, fun _ _ => rfl⟩ ⟨1, one_pos, fun _ _ => rfl⟩ P.toDiffeo
  have hmem : ∀ q, Θ q ∈ (cylinder X).surface.carrier ↔ P.toDiffeo q.1 ∈ X.link.carrier := fun q =>
    (hP.1 (Θ q)).trans (iff_of_eq (congrArg (· ∈ X.link.carrier) (hfoot q)))
  have hoff : ∀ t ∈ Icc (0 : ℝ) 1, Θ (Knot.spherePole, t) ∉ (cylinder X).surface.carrier :=
    fun t _ h => P.pole_notMem ((hmem _).1 h)
  obtain ⟨S, hS⟩ := exists_isReadIn (cylinder X).toOrientedCobordism hΘ hcol hΦ
    isSphereChart_stereoInv hoff (K := P.chart.link) P.isLinkSeen' (Q.isLinkSeen_link hb')
  have hS' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (x, t) ∈ S.carrier ↔ x ∈ P.link.carrier := fun t ht x =>
    (hS.mem_iff x t ht).trans ((hmem _).trans (P.isLinkSeen'.mem_iff
      (P.toDiffeo.injective.comp Knot.stereoInv_injective) x))
  refine ⟨Θ, S, hΘ, ⟨isSphereChart_stereoInv, hoff, P.chart_point, P.chart_toFun, hb, hb', hS⟩,
    fun t x => ?_⟩
  rcases lt_or_ge t 0 with h0 | h0
  · obtain ⟨ε, hε, h⟩ := S.bottom'
    exact (h t (h0.trans hε)).1 x
  rcases le_or_gt t 1 with h1 | h1
  · exact hS' t ⟨h0, h1⟩ x
  · obtain ⟨ε, hε, h⟩ := S.top'
    exact ((h t (by linarith)).1 x).trans (((h 1 (by linarith)).1 x).symm.trans
      (hS' 1 (right_mem_Icc.2 zero_le_one) x))

variable {N : ℕ} {k : Type} [CommRing k] (H : HasSphereInputs N k)
include H

/-- **The map of the cylinder, between one marking and itself, is the identity.** -/
theorem isCobordismMap_cylinder (P : Marking X) :
    IsCobordismMap P P (Cobordism.cylinder X).toOrientedCobordism
      (LinearMap.id : LinkKhR N k P.chart.link →ₗ[k] LinkKhR N k P.chart.link) := by
  obtain ⟨φ, hφ, -⟩ := existsUnique_isCobordismMap H P P (Cobordism.cylinder X).toOrientedCobordism
  obtain ⟨Θ, S, hΘ, hS, hmem⟩ := Cobordism.exists_cylinderReading P P P.chart_point P.chart_toFun
  have hid := isComparison_refl H.maps P.chart
  have e := hφ P.toDiffeo P.toDiffeo Θ _ _ P.chart P.chart S _ _ _ P.preserves' hΘ hS hid hid
    (hid.isKhRMap H.independent (q := fun _ => P.chart.point) (χ := fun _ => P.chart.toFun)
      (φ := Knot.Link.Isotopy.refl P.chart.link) ⟨contMDiff_const,
        P.chart.isChart'.2.2.1.comp contMDiff_snd, fun _ => P.chart.isChart',
        ⟨1, one_pos, fun _ _ => ⟨rfl, rfl⟩⟩, ⟨1, one_pos, fun _ _ => ⟨rfl, rfl⟩⟩⟩
      (fun _ => P.chart.isLinkInChart') ⟨⟨Equiv.refl _, fun _ _ => rfl⟩, hmem⟩)
  obtain rfl : φ = LinearMap.id := e
  exact hφ

/-- **The map of the cylinder between two markings keeps both degrees.** -/
theorem mem_part_of_isCobordismMap_cylinder {P Q : Marking X}
    {φ : LinkKhR N k P.chart.link →ₗ[k] LinkKhR N k Q.chart.link}
    (hφ : IsCobordismMap P Q (Cobordism.cylinder X).toOrientedCobordism φ) (p : ℤ × ℤ)
    {x : LinkKhR N k P.chart.link} (hx : x ∈ LinkKhR.part P.chart.link p) :
    φ x ∈ LinkKhR.part Q.chart.link p := by
  obtain ⟨b, hb, hb'⟩ := Q.exists_linkChart P.preserves' isSphereChart_stereoInv P.pole_notMem
  obtain ⟨Θ, S, hΘ, hS, hmem⟩ := Cobordism.exists_cylinderReading P Q hb hb'
  have hv := isComparison_comparison H.maps H.paths H.independent b Q.chart
  have hh := isKhRMap_linkMap H.maps S
  have e := hφ P.toDiffeo P.toDiffeo Θ _ _ P.chart b S _ _ _ P.preserves' hΘ hS
    (isComparison_refl H.maps P.chart) hv hh
  have h := H.maps.mem_part hh p x hx
  rw [Knot.LinkCobordism.eulerCharacteristic_of_traced S (fun _ => P.link)
    (fun i => (P.link.contDiff i).comp contDiff_snd) fun t _ => hmem t, mul_zero,
    show ((0, 0) : ℤ × ℤ) = 0 from rfl, add_zero] at h
  rw [e]
  exact comparison_mem_part H.maps H.paths H.independent b Q.chart p _ h

end FurtherTheorems.LinksInSpheres

end
