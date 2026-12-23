/-
The stabiliser of a disc of finite area is geometrically finite on its boundary.
-/
import Canon.Lemmas.Hyperbolic.LiftedHolonomy
import Canon.Lemmas.Kleinian.FiniteArea.Discrete
import Canon.Lemmas.Kleinian.FiniteArea.HalfPlane
import Canon.Lemmas.Kleinian.GeometricallyFinite.MapOn
import Canon.Lemmas.Kleinian.Gluing.DenseAttracting

/-!
# Discs of finite area

Read in a Riemann map, the orientation-preserving stabiliser of a Jordan disc of finite area is a
discrete subgroup of `SL(2, ℝ)` with a set of finite area meeting all orbits; the map extends to
the boundary by the theorem of Carathéodory and conjugates the two actions there.  So the
stabiliser is geometrically finite on the boundary of the disc.

## Main results

* `Kleinian.FiniteArea.exists_halfPlaneModel`: the group of the half-plane and the map.
* `Kleinian.FiniteArea.exists_isGeometricallyFiniteOn_frontier`: geometric finiteness.
* `Kleinian.Gluing.GluingData.IsValid.exists_isGeometricallyFiniteOn_frontier`: for gluing data.
-/

open Matrix Filter Topology MeasureTheory Set
open Hyperbolic (moebius moebiusAtInfinity moebiusAtInfinity_mul moebiusAtInfinity_inv_apply
  moebiusAtInfinity_one sphereMap sphereMap_moebius orientationPreserving)
open Kleinian.Gluing (complexify HasFiniteArea IsJordanDisc setStabiliser mem_setStabiliser)
open Kleinian.Uniformisation (realCircle closedUpper closure_coe_upper frontier_coe_upper
  exists_riemann_extension isCompact_closedUpper)
open Kleinian.Deformation (moebiusHomeomorph)
open scoped MatrixGroups OnePoint UpperHalfPlane

noncomputable section

namespace Kleinian.FiniteArea

/-- Real matrices act on the upper half of the sphere as on the half-plane. -/
theorem moebiusAtInfinity_complexify_coe (g : SL(2, ℝ)) (z : ℍ) :
    moebiusAtInfinity (complexify g) ((z : ℂ) : OnePoint ℂ) =
      (((g • z : ℍ) : ℂ) : OnePoint ℂ) := by
  have hne : complexify g 1 0 * (z : ℂ) + complexify g 1 1 ≠ 0 := by
    have h := UpperHalfPlane.denom_ne_zero (g : GL (Fin 2) ℝ) z
    simpa [UpperHalfPlane.denom, complexify_apply] using h
  rw [moebiusAtInfinity, toGL_smul_coe, if_neg hne, UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [complexify_apply]

/-- Real matrices preserve the completed closed half-plane. -/
theorem mapsTo_closedUpper (g : SL(2, ℝ)) :
    MapsTo (moebiusAtInfinity (complexify g)) closedUpper closedUpper := by
  rw [← closure_coe_upper]
  refine MapsTo.closure ?_ (OnePoint.continuous_gl_smul _)
  rintro _ ⟨z, hz, rfl⟩
  rw [show z = ((⟨z, hz⟩ : ℍ) : ℂ) from rfl, moebiusAtInfinity_complexify_coe]
  exact ⟨_, UpperHalfPlane.im_pos _, rfl⟩

/-- **The half-plane model** of a disc of finite area: a discrete subgroup of `SL(2, ℝ)` with a set
of finite area meeting all orbits and a continuous injection of the completed closed half-plane
onto the closed disc which carries the one action into the other. -/
theorem exists_halfPlaneModel {G : Subgroup (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)}
    (hG : DiscreteTopology (G.comap moebius)) {U : Set (OnePoint ℂ)} (hU : IsJordanDisc U)
    (hfa : HasFiniteArea G U) :
    ∃ (Γ : Subgroup SL(2, ℝ)) (ψ : OnePoint ℂ → OnePoint ℂ) (D : Set ℍ), DiscreteTopology Γ ∧
      MeasurableSet D ∧ volume D ≠ ⊤ ∧ (∀ z, ∃ g ∈ Γ, g • z ∈ D) ∧
      ContinuousOn ψ closedUpper ∧ InjOn ψ closedUpper ∧
      ψ '' ((↑) '' {z : ℂ | 0 < z.im}) = U ∧ ψ '' realCircle = frontier U ∧
      (∀ g ∈ Γ, ∃ γ ∈ (G ⊓ setStabiliser U).comap moebius, ∀ y ∈ closedUpper,
        moebiusAtInfinity γ (ψ y) = ψ (moebiusAtInfinity (complexify g) y)) ∧
      ∀ γ ∈ (G ⊓ setStabiliser U).comap moebius, ∃ g ∈ Γ, ∀ y ∈ closedUpper,
        moebiusAtInfinity γ (ψ y) = ψ (moebiusAtInfinity (complexify g) y) := by
  obtain ⟨A, h, D, hd, hi, him, hDsub, hDm, hDfin, hcov⟩ := hfa
  set H : Set ℂ := {z | 0 < z.im}
  set m := moebiusAtInfinity A
  have hmh : m = moebiusHomeomorph A := funext fun p => (Deformation.moebiusHomeomorph_apply A p).symm
  have hmU : IsJordanDisc (m '' U) := by
    have := hU.sphereMap_image (moebius A)
    rwa [show sphereMap (moebius A) = m from funext (sphereMap_moebius A)] at this
  have himg : ((↑) '' (h '' H) : Set (OnePoint ℂ)) = m '' U := by rw [← image_comp]; exact him
  have hWo : IsOpen (h '' H) := by
    rw [← OnePoint.isOpen_image_coe, himg]
    exact hmU.isOpen
  obtain ⟨F, hFc, hFi, hFh, hFJ, -⟩ := exists_riemann_extension hmU.isSimpleClosedCurve_frontier
    hWo (fun z hz hzJ => disjoint_left.1 (disjoint_frontier_iff_isOpen.2 hmU.isOpen) hzJ
      (himg ▸ mem_image_of_mem _ hz))
    (by rw [himg]) hd hi.bijOn_image
  set ψ : OnePoint ℂ → OnePoint ℂ := fun y => moebiusAtInfinity A⁻¹ (F y) with hψdef
  have hψc : ContinuousOn ψ closedUpper := (OnePoint.continuous_gl_smul _).comp_continuousOn hFc
  have hψi : InjOn ψ closedUpper := fun a ha b hb e =>
    hFi ha hb (MulAction.injective (SpecialLinearGroup.toGL A⁻¹) e)
  have hupper : ((↑) '' H : Set (OnePoint ℂ)) ⊆ closedUpper :=
    closure_coe_upper ▸ subset_closure
  set Γ' := (G ⊓ setStabiliser U).comap moebius
  have : DiscreteTopology Γ' := DiscreteTopology.of_subset hG (Subgroup.comap_mono inf_le_left)
  have hneg : (-1 : SL(2, ℂ)) ∈ Γ' := by
    show moebius (-1) ∈ G ⊓ setStabiliser U
    rw [Hyperbolic.moebius_neg, map_one]
    exact one_mem _
  have : DiscreteTopology (Γ'.map (MulAut.conj A).toMonoidHom) := by
    have h : ∀ x ∈ Γ'.map (MulAut.conj A).toMonoidHom, A⁻¹ * x * A ∈ Γ' := by
      rintro _ ⟨γ, hγ, rfl⟩
      simpa [mul_assoc] using hγ
    exact DiscreteTopology.of_continuous_injective
      (f := fun x : Γ'.map (MulAut.conj A).toMonoidHom => (⟨A⁻¹ * x * A, h x x.2⟩ : Γ'))
      (Continuous.subtype_mk ((continuous_const.mul continuous_subtype_val).mul continuous_const) _)
      fun x y e => Subtype.ext (mul_left_cancel (mul_right_cancel (Subtype.ext_iff.1 e)))
  let Γ : Subgroup SL(2, ℝ) :=
    { carrier := {g | ∃ γ ∈ Γ', ∀ z : ℍ, (h ↑(g • z) : OnePoint ℂ) =
        moebiusAtInfinity (A * γ * A⁻¹) (h z : OnePoint ℂ)}
      one_mem' := ⟨1, one_mem _, fun z => by simp [moebiusAtInfinity_one]⟩
      mul_mem' := by
        rintro g g' ⟨γ, hγ, e⟩ ⟨γ', hγ', e'⟩
        refine ⟨γ * γ', mul_mem hγ hγ', fun z => ?_⟩
        rw [mul_smul, e, e', ← moebiusAtInfinity_mul]
        simp [mul_assoc]
      inv_mem' := by
        rintro g ⟨γ, hγ, e⟩
        refine ⟨γ⁻¹, inv_mem hγ, fun z => ?_⟩
        have := e (g⁻¹ • z)
        rw [smul_inv_smul] at this
        rw [this, ← moebiusAtInfinity_mul]
        simp [mul_assoc, moebiusAtInfinity_one] }
  -- the action on the closed half
  have hequiv : ∀ (g : SL(2, ℝ)) (γ : SL(2, ℂ)), (∀ z : ℍ, (h ↑(g • z) : OnePoint ℂ) =
      moebiusAtInfinity (A * γ * A⁻¹) (h z : OnePoint ℂ)) →
      ∀ y ∈ closedUpper, moebiusAtInfinity γ (ψ y) = ψ (moebiusAtInfinity (complexify g) y) := by
    intro g γ e y hy
    refine Set.EqOn.of_subset_closure (s := ((↑) '' H : Set (OnePoint ℂ))) ?_
      ((OnePoint.continuous_gl_smul _).comp_continuousOn hψc)
      (hψc.comp (OnePoint.continuous_gl_smul _).continuousOn (mapsTo_closedUpper g)) hupper
      (closure_coe_upper ▸ subset_rfl) hy
    rintro _ ⟨z, hz, rfl⟩
    simp only [Function.comp_apply, hψdef]
    show moebiusAtInfinity γ (moebiusAtInfinity A⁻¹ (F _)) =
      moebiusAtInfinity A⁻¹ (F (moebiusAtInfinity (complexify g) _))
    rw [show z = ((⟨z, hz⟩ : ℍ) : ℂ) from rfl, moebiusAtInfinity_complexify_coe, hFh _ hz, hFh _ (UpperHalfPlane.im_pos _), e,
      ← moebiusAtInfinity_mul, ← moebiusAtInfinity_mul]
    simp [mul_assoc]
  have hlift : ∀ γ ∈ Γ', ∃ g : SL(2, ℝ), ∀ z : ℍ, (h ↑(g • z) : OnePoint ℂ) =
      moebiusAtInfinity (A * γ * A⁻¹) (h z : OnePoint ℂ) := by
    have hmapsTo : ∀ γ ∈ Γ', MapsTo (moebiusAtInfinity (A * γ * A⁻¹)) ((↑) '' (h '' H))
        ((↑) '' (h '' H)) := by
      rw [himg]
      rintro γ hγ _ ⟨u, hu, rfl⟩
      rw [moebiusAtInfinity_mul, moebiusAtInfinity_mul, moebiusAtInfinity_inv_apply,
        ← sphereMap_moebius γ]
      exact mem_image_of_mem m ((mem_setStabiliser.1 hγ.2).subset (mem_image_of_mem _ hu))
    intro γ hγ
    refine Gluing.exists_smul_eq_of_image_eq hd hi hd hi
      ((hmapsTo γ hγ).image_subset.antisymm fun x hx => ⟨_, hmapsTo _ (inv_mem hγ) hx, ?_⟩)
    rw [← moebiusAtInfinity_mul, show A * γ * A⁻¹ * (A * γ⁻¹ * A⁻¹) = 1 by group,
      moebiusAtInfinity_one]
  have hFimage : F '' ((↑) '' H) = m '' U := by
    rw [← himg, image_image, image_image]
    exact image_congr fun z hz => hFh z hz
  refine ⟨Γ, ψ, UpperHalfPlane.coe ⁻¹' D,
    discreteTopology_of_smul hd.continuousOn hi (Δ := Γ'.map (MulAut.conj A).toMonoidHom)
      ⟨-1, hneg, by simp⟩ fun g ⟨γ, hγ, e⟩ => ⟨_, ⟨γ, hγ, rfl⟩, e⟩,
    UpperHalfPlane.measurable_coe hDm, ?_, fun z => ?_, hψc, hψi, ?_, ?_,
    fun g ⟨γ, hγ, e⟩ => ⟨γ, hγ, hequiv g γ e⟩, fun γ hγ => ?_⟩
  · rw [UpperHalfPlane.volume_eq_lintegral,
      show UpperHalfPlane.coe '' (UpperHalfPlane.coe ⁻¹' D) = D from
        image_preimage_eq_of_subset fun z hz => ⟨⟨z, hDsub hz⟩, rfl⟩]
    refine ne_of_lt (lt_of_eq_of_lt (setLIntegral_congr_fun hDm fun z hz => ?_) hDfin)
    have hz0 : 0 < z.im := hDsub hz
    rw [← ENNReal.ofReal_coe_nnreal]
    congr 1
    push_cast
    rw [Real.norm_eq_abs, abs_of_pos hz0, div_pow, one_pow]
  · obtain ⟨x, hx, hxe⟩ : (h z : OnePoint ℂ) ∈ m '' U :=
      himg ▸ mem_image_of_mem _ (mem_image_of_mem h z.im_pos)
    obtain ⟨g₀, hg₀, hop, d, hdD, hd'⟩ := hcov x hx
    obtain ⟨γ, rfl⟩ := hop
    obtain ⟨g, hg⟩ := hlift γ hg₀
    refine ⟨g, ⟨γ, hg₀, hg⟩, ?_⟩
    show ((g • z : ℍ) : ℂ) ∈ D
    convert hdD using 1
    refine hi (UpperHalfPlane.im_pos _) (hDsub hdD) (OnePoint.coe_injective ?_)
    rw [hg, ← hxe, moebiusAtInfinity_mul, moebiusAtInfinity_mul, moebiusAtInfinity_inv_apply,
      ← sphereMap_moebius γ]
    exact hd'.symm
  · rw [hψdef, ← image_image (moebiusAtInfinity A⁻¹), hFimage, image_image]
    simp [m, moebiusAtInfinity_inv_apply]
  · rw [hψdef, ← image_image (moebiusAtInfinity A⁻¹), hFJ,
      show frontier (m '' U) = m '' frontier U by rw [hmh, Homeomorph.image_frontier], image_image]
    simp [m, moebiusAtInfinity_inv_apply]
  · obtain ⟨g, hg⟩ := hlift γ hγ
    exact ⟨g, ⟨γ, hγ, hg⟩, hequiv g γ hg⟩

/-- **The stabiliser of a disc of finite area is geometrically finite on its boundary.** -/
theorem exists_isGeometricallyFiniteOn_frontier
    {G : Subgroup (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)}
    (hG : DiscreteTopology (G.comap moebius)) {U : Set (OnePoint ℂ)} (hU : IsJordanDisc U)
    (hfa : HasFiniteArea G U) :
    ∃ X ⊆ frontier U,
      IsGeometricallyFiniteOn ((G ⊓ setStabiliser U).comap moebius) (frontier U) X := by
  obtain ⟨Γ, ψ, D, hΓ, hD, hfin, hmeet, hψc, hψi, -, hψr, hconj, -⟩ :=
    exists_halfPlaneModel hG hU hfa
  obtain ⟨X, hX, hGF⟩ := isGeometricallyFiniteOn_realCircle Γ hD hfin hmeet
  have hsub : realCircle ⊆ closedUpper :=
    closure_coe_upper ▸ frontier_coe_upper ▸ frontier_subset_closure
  have h3 : ∀ x, ∃ y ∈ realCircle, ∃ z ∈ realCircle, y ≠ x ∧ z ≠ x ∧ y ≠ z := by
    intro x
    have hmem : ∀ r : ℝ, ((r : ℂ) : OnePoint ℂ) ∈ realCircle := fun r =>
      Uniformisation.coe_mem_realCircle.2 (Complex.ofReal_im r)
    have hne : ∀ r s : ℝ, r ≠ s → ((r : ℂ) : OnePoint ℂ) ≠ ((s : ℂ) : OnePoint ℂ) :=
      fun r s hrs e => hrs (Complex.ofReal_injective (OnePoint.coe_injective e))
    by_cases h0 : ((0 : ℝ) : ℂ) = x
    · exact ⟨_, hmem 1, _, hmem 2, h0 ▸ hne 1 0 one_ne_zero, h0 ▸ hne 2 0 two_ne_zero,
        hne 1 2 (by norm_num)⟩
    by_cases h1 : ((1 : ℝ) : ℂ) = x
    · exact ⟨_, hmem 0, _, hmem 2, h0, h1 ▸ hne 2 1 (by norm_num), hne 0 2 (by norm_num)⟩
    exact ⟨_, hmem 0, _, hmem 1, h0, h1, hne 0 1 zero_ne_one⟩
  refine ⟨ψ '' X, hψr ▸ image_mono hX, hψr ▸ hGF.mapOn (hψc.mono hsub) (hψi.mono hsub)
    (frontier_coe_upper ▸ isClosed_frontier) ?_ ?_ h3 hX⟩
  · rintro _ ⟨g, -, rfl⟩
    exact mapsTo_realCircle g
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨γ, hγ, e⟩ := hconj g hg
    exact ⟨γ, hγ, fun y hy => e y (hsub hy)⟩

end Kleinian.FiniteArea

namespace Kleinian.Gluing.GluingData

/-- The stabiliser of each disc of valid gluing data is geometrically finite on its boundary. -/
theorem IsValid.exists_isGeometricallyFiniteOn_frontier {I J : Type*} {𝒢 : GluingData I J}
    (hv : 𝒢.IsValid) (j : J) :
    ∃ X ⊆ frontier (𝒢.U j),
      IsGeometricallyFiniteOn ((𝒢.stab j).comap moebius) (frontier (𝒢.U j)) X :=
  FiniteArea.exists_isGeometricallyFiniteOn_frontier (hv.discrete _) (hv.isJordanDisc j)
    (hv.finiteArea j)

end Kleinian.Gluing.GluingData
