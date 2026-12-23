/-
Disjoint cups under a family of disjoint smooth Jordan curves of the plane.
-/
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Knot.SeifertAlgorithm.CupModel

/-!
# Cups under the Seifert circles

Finitely many pairwise disjoint smooth Jordan curves of the plane `z = 0` bound pairwise disjoint
discs in the lower half-space: each disc hangs under its curve like a cup, with a vertical wall
near the rim, and the cups of curves that lie inside other curves are shallower.  This file
contains auxiliary definitions and lemmas only.

## Main statements

* `Knot.SeifertAlgorithm.IsCupSystem`: the conditions on a family of cups.
* `Knot.SeifertAlgorithm.exists_isCupSystem`: cups exist.
-/

open Set
open scoped ContDiff Manifold

namespace Knot.SeifertAlgorithm

/-- The family `cup` is a **system of cups** under the curves `C j` of the plane: the cups are
compact, pairwise disjoint subsets of the lower half-space `z ≤ 0`; the cup `cup j` meets the
plane `z = 0` exactly in the curve `C j`; below the plane it is a smooth surface; near every
point of its rim it is the part `z ≤ 0` of the zero set of a smooth function `f`, regular at that
point with vertical derivative zero, whose zero set in `z ≥ 0` is the vertical cylinder over
`C j`; and it is a disc whose boundary circle is the curve `C j`, also for every way of cutting
that curve into a closed chain of arcs. -/
structure IsCupSystem {ι : Type*} (C : ι → Set E2) (cup : ι → Set E3) : Prop where
  isCompact : ∀ j, IsCompact (cup j)
  le : ∀ j, ∀ q ∈ cup j, q 2 ≤ 0
  rim : ∀ j (q : E3), q 2 = 0 → (q ∈ cup j ↔ Diagram.vertProj q ∈ C j)
  disjoint : Pairwise fun j j' => Disjoint (cup j) (cup j')
  isSurfaceAt : ∀ j, ∀ q ∈ cup j, q 2 < 0 → Knot.IsSurfaceAt (cup j) q
  exists_chart : ∀ j, ∀ p ∈ C j, ∃ (U : Set E3) (f : E3 → ℝ), IsOpen U ∧ lift p 0 ∈ U ∧
    ContDiffOn ℝ ∞ f U ∧ fderiv ℝ f (lift p 0) ≠ 0 ∧
    fderiv ℝ f (lift p 0) (EuclideanSpace.single 2 1) = 0 ∧
    cup j ∩ U = {q | f q = 0 ∧ q 2 ≤ 0} ∩ U ∧
    {q | f q = 0 ∧ 0 ≤ q 2} ∩ U = {q | Diagram.vertProj q ∈ C j ∧ 0 ≤ q 2} ∩ U
  exists_disc : ∀ j, ∃ e : C(Metric.closedBall (0 : ℂ) 1, E3), Function.Injective e ∧
    range e = cup j ∧ ∀ z, e z 2 = 0 ↔ ‖(z : ℂ)‖ = 1
  isMarked : ∀ j (l : List C(unitInterval, E2)), Surface.IsClosedChain l →
    (⋃ a ∈ l, range a) = C j → Surface.IsMarked (cup j) (l.map liftArc) 0 0

namespace Cup

/-- The plane of the complex numbers as the Euclidean plane: `x + i y` is the point `(x, y)`. -/
noncomputable def planeEquiv : ℂ ≃L[ℝ] E2 :=
  Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv

/-- The complex number of a point of the Euclidean plane, by coordinates. -/
theorem planeEquiv_symm_apply (p : E2) : planeEquiv.symm p = ⟨p 0, p 1⟩ := by
  apply Complex.ext <;> simp [planeEquiv, Complex.orthonormalBasisOneI_repr_symm_apply]

/-- The complex number of the projection of a point of space, by coordinates. -/
theorem planeEquiv_symm_vertProj (q : E3) :
    planeEquiv.symm (Diagram.vertProj q) = ⟨q 0, q 1⟩ := by
  rw [planeEquiv_symm_apply]
  simp [Diagram.vertProj]

/-- A smooth regular curve of the Euclidean plane is one of the plane of the complex numbers. -/
theorem isCurveAt_of_isPlaneCurveAt {C : Set E2} {p : E2} (h : IsPlaneCurveAt C p) :
    PlaneCurve.IsCurveAt (planeEquiv.symm '' C) (planeEquiv.symm p) := by
  obtain ⟨U, f, hU, hp, hf, hdf, hC⟩ := h
  refine ⟨planeEquiv ⁻¹' U, f ∘ planeEquiv, hU.preimage planeEquiv.continuous, by simpa using hp,
    hf.comp planeEquiv.contDiff.contDiffOn (mapsTo_preimage _ _), ?_, ?_⟩
  · rw [planeEquiv.comp_right_fderiv, planeEquiv.apply_symm_apply]
    intro h0
    apply hdf
    ext v
    have := congrArg (fun L : ℂ →L[ℝ] ℝ => L (planeEquiv.symm v)) h0
    simpa using this
  · ext z
    have hz : z ∈ planeEquiv.symm '' C ↔ planeEquiv z ∈ C := by
      rw [planeEquiv.image_symm_eq_preimage]
      rfl
    have hz' := Set.ext_iff.1 hC (planeEquiv z)
    simp only [mem_inter_iff, mem_ofPred_eq] at hz'
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, Function.comp_apply, hz]
    exact hz'

end Cup

open Cup in
/-- **Cups exist.**  Finitely many pairwise disjoint smooth Jordan curves of the plane have a
system of cups. -/
theorem exists_isCupSystem {ι : Type*} [Finite ι] (C : ι → Set E2)
    (hC : ∀ j, ∃ γ : Circle → E2, Continuous γ ∧ Function.Injective γ ∧ range γ = C j)
    (hsm : ∀ j, ∀ p ∈ C j, IsPlaneCurveAt (C j) p)
    (hdisj : Pairwise fun j j' => Disjoint (C j) (C j')) :
    ∃ cup : ι → Set E3, IsCupSystem C cup := by
  choose γ hγc hγi hγr using hC
  have hrange : ∀ j, range (fun ζ => planeEquiv.symm (γ j ζ)) = planeEquiv.symm '' C j := by
    intro j
    rw [← hγr j, ← range_comp]
    rfl
  -- the curves in the plane of the complex numbers
  obtain ⟨cup, h1, h2, h3, h4, h5, h6⟩ := exists_cups (fun j ζ => planeEquiv.symm (γ j ζ))
    (fun j => planeEquiv.symm.continuous.comp (hγc j))
    (fun j => planeEquiv.symm.injective.comp (hγi j))
    (fun j p hp => by
      rw [hrange] at hp ⊢
      obtain ⟨p', hp', rfl⟩ := hp
      exact isCurveAt_of_isPlaneCurveAt (hsm j p' hp'))
    (fun i j hij => by
      beta_reduce
      rw [hrange, hrange]
      exact (hdisj hij).image planeEquiv.symm.injective.injOn (subset_univ _) (subset_univ _))
  have hmem : ∀ j (q : E3), (⟨q 0, q 1⟩ : ℂ) ∈ range (fun ζ => planeEquiv.symm (γ j ζ)) ↔
      Diagram.vertProj q ∈ C j := by
    intro j q
    rw [hrange, ← planeEquiv_symm_vertProj, planeEquiv.symm.injective.mem_set_image]
  have hwall : ∀ j (q : E3), -1 ≤ q 2 → (q ∈ cup j ↔ q 2 ≤ 0 ∧ Diagram.vertProj q ∈ C j) := by
    intro j q hq
    rw [h4 j q hq, hmem]
  refine ⟨cup, h1, fun j q hq => (h3 j q hq).1, fun j q hq => ?_, h2, h5, fun j p hp => ?_,
    fun j => ?_, fun j l hl hlC => ?_⟩
  · -- the rim
    rw [hwall j q (by linarith)]
    exact ⟨fun h => h.2, fun h => ⟨hq.le, h⟩⟩
  · -- the chart at a point of the rim: the function of the curve, which does not see heights
    obtain ⟨U₀, f₀, hU₀, hpU₀, hf₀, hdf₀, hC₀⟩ := hsm j p hp
    have hproj : Diagram.vertProjL (lift p 0) = p := vertProj_lift p 0
    have hC₀' : ∀ q : E3, Diagram.vertProjL q ∈ U₀ →
        (Diagram.vertProj q ∈ C j ↔ f₀ (Diagram.vertProjL q) = 0) := by
      intro q hq
      have := Set.ext_iff.1 hC₀ (Diagram.vertProjL q)
      simp only [mem_inter_iff, mem_ofPred_eq, hq, and_true] at this
      exact this
    have hd : fderiv ℝ (fun q : E3 => f₀ (Diagram.vertProjL q)) (lift p 0) =
        (fderiv ℝ f₀ p).comp Diagram.vertProjL := by
      have hd₀ : DifferentiableAt ℝ f₀ (Diagram.vertProjL (lift p 0)) := by
        rw [hproj]
        exact (hf₀.differentiableOn (by simp)).differentiableAt (hU₀.mem_nhds hpU₀)
      have := (hd₀.hasFDerivAt.comp (lift p 0) Diagram.vertProjL.hasFDerivAt).fderiv
      rw [hproj] at this
      exact this
    refine ⟨{q | Diagram.vertProjL q ∈ U₀ ∧ -1 < q 2}, fun q => f₀ (Diagram.vertProjL q),
      (hU₀.preimage Diagram.vertProjL.continuous).inter
        (isOpen_lt continuous_const continuous_height),
      ⟨by rw [hproj]; exact hpU₀, by rw [lift_apply_two]; norm_num⟩,
      hf₀.comp Diagram.vertProjL.contDiff.contDiffOn fun q hq => hq.1, ?_, ?_, ?_, ?_⟩
    · rw [hd]
      intro h0
      apply hdf₀
      ext v
      have := congrArg (fun L : E3 →L[ℝ] ℝ => L (lift v 0)) h0
      simpa [show Diagram.vertProjL (lift v 0) = v from vertProj_lift v 0] using this
    · rw [hd]
      have h0 : Diagram.vertProjL (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 0 := by
        rw [Diagram.vertProjL_apply]
        ext i
        fin_cases i <;> simp [Diagram.vertProj]
      rw [ContinuousLinearMap.comp_apply, h0, map_zero]
    · ext q
      constructor
      · rintro ⟨hq, hqU⟩
        have := (hwall j q hqU.2.le).1 hq
        exact ⟨⟨(hC₀' q hqU.1).1 this.2, this.1⟩, hqU⟩
      · rintro ⟨⟨hq0, hqz⟩, hqU⟩
        exact ⟨(hwall j q hqU.2.le).2 ⟨hqz, (hC₀' q hqU.1).2 hq0⟩, hqU⟩
    · ext q
      constructor
      · rintro ⟨⟨hq0, hqz⟩, hqU⟩
        exact ⟨⟨(hC₀' q hqU.1).2 hq0, hqz⟩, hqU⟩
      · rintro ⟨⟨hq0, hqz⟩, hqU⟩
        exact ⟨⟨(hC₀' q hqU.1).1 hq0, hqz⟩, hqU⟩
  · -- the disc meets the plane in its boundary circle
    obtain ⟨e, he, hrange_e, hζ⟩ := h6 j
    refine ⟨e, he, hrange_e, fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
    · obtain ⟨ζ, hζz⟩ := (h4 j (e z) (by rw [hz]; norm_num)).1 (hrange_e ▸ mem_range_self z) |>.2
      have h7 : e z = e (Surface.circlePoint ζ) := by
        rw [hζ]
        simp only at hζz
        ext i
        fin_cases i
        · simp [hζz]
        · simp [hζz]
        · exact hz
      rw [he h7]
      exact Circle.norm_coe ζ
    · have h7 := hζ ⟨z, mem_sphere_zero_iff_norm.2 hz⟩
      rw [show Surface.circlePoint ⟨(z : ℂ), mem_sphere_zero_iff_norm.2 hz⟩ = z from rfl] at h7
      rw [h7]
      rfl
  · -- the cup is a disc whose boundary circle is the rim
    obtain ⟨e, he, hrange_e, hζ⟩ := h6 j
    have hζ' : ∀ ζ : Circle, e (Surface.circlePoint ζ) = lift (γ j ζ) 0 := by
      intro ζ
      rw [hζ, planeEquiv_symm_apply]
      rfl
    have hpts : ∀ x ∈ ⋃ c ∈ l.map liftArc, range c, ∃ p ∈ C j, x = lift p 0 := by
      intro x hx
      obtain ⟨c, hc, s, rfl⟩ := mem_iUnion₂.1 hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
      exact ⟨a s, hlC ▸ mem_biUnion ha (mem_range_self s), rfl⟩
    let Φ : Metric.closedBall (0 : ℂ) 1 ≃ₜ ↥(cup j) :=
      (Surface.closedBallHomeomorphRange e he).trans (Homeomorph.setCongr hrange_e)
    refine ⟨Surface.isOfType_closedBall_complex.of_homeomorph Φ, ?_, ?_, ?_⟩
    · refine Surface.IsClosedChain.of_map hl (by simp) Diagram.vertProj ?_ ?_
      · intro x hx y hy hxy
        obtain ⟨p, -, rfl⟩ := hpts x hx
        obtain ⟨p', -, rfl⟩ := hpts y hy
        rw [vertProj_lift, vertProj_lift] at hxy
        rw [hxy]
      · intro i hi s
        simp only [List.getElem_map]
        exact vertProj_lift _ 0
    · intro c hc
      rintro _ ⟨s, rfl⟩
      obtain ⟨p, hp, hx⟩ := hpts (c s) (mem_biUnion hc (mem_range_self s))
      rw [hx, hwall j _ (by rw [lift_apply_two]; norm_num), lift_apply_two, vertProj_lift]
      exact ⟨le_rfl, hp⟩
    · intro a ha
      obtain ⟨p, hp, hx⟩ := hpts a ha
      obtain ⟨ζ, rfl⟩ : p ∈ range (γ j) := by
        rw [hγr]
        exact hp
      have h1 : a = Φ (Surface.circlePoint ζ) := Subtype.ext (hx.trans (hζ' ζ).symm)
      rw [h1, Surface.isPlanarAt_homeomorph_iff, Surface.not_isPlanarAt_closedBall_iff]
      exact Circle.norm_coe ζ

end Knot.SeifertAlgorithm
