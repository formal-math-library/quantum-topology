/-
Compression of a spanning surface along a level curve whose outside is free of the surface.
-/
import Canon.Lemmas.Jordan.InversionDomain
import Canon.Lemmas.Knot.LevelInversion
import Canon.Lemmas.Knot.SpanningImage
import Canon.Lemmas.Knot.SpanningStepInside

/-!
# Compression along a level curve with free outside

A spanning surface is cut by a regular plane `x = c` in finitely many curves.  When one of the
closed curves of the cut has its inside in the plane free of the surface, the surface is
compressed along the disc that the curve bounds (`Knot.IsSpanning.exists_surgery_of_inside`).
Here the other case is reduced to that one: if the outside of the curve is free of the surface,
the inversion in a unit sphere centred at a point of the plane inside the curve and off the
surface exchanges the two sides of the curve, the inverted surface is compressed along the
inside of the inverted curve, and the result is carried back by the inversion.

## Main statements

* `Knot.IsSpanning.exists_surgery_of_outside`: the compression along a closed curve of a regular
  level whose outside is free of the surface.
* `OpenPartialHomeomorph.image_image_of_involutiveOn`,
  `Bruschlinsky.finite_and_finrank_image_openPartialHomeomorph`: images of subsets of the domain
  of a partial homeomorphism.
-/

open scoped Manifold ContDiff
open Set Module Bruschlinsky

noncomputable section

/-- A partial homeomorphism that is an involution on its source carries the image of a subset
of its source back onto the subset. -/
theorem OpenPartialHomeomorph.image_image_of_involutiveOn {X : Type*} [TopologicalSpace X]
    {φ : OpenPartialHomeomorph X X} (hinv : ∀ p ∈ φ.source, φ (φ p) = p) {S : Set X}
    (hS : S ⊆ φ.source) : φ '' (φ '' S) = S := by
  ext p
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    rw [hinv q (hS hq)]
    exact hq
  · intro hp
    exact ⟨φ p, ⟨p, hp, rfl⟩, hinv p (hS hp)⟩

/-- The image of a subset of the source of a partial homeomorphism has the same group of maps to
the circle up to null maps as the subset: it is finitely generated of the same rank. -/
theorem Bruschlinsky.finite_and_finrank_image_openPartialHomeomorph {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (φ : OpenPartialHomeomorph X Y) {S : Set X}
    (hS : S ⊆ φ.source) [Module.Finite ℤ (H1 S)] :
    Module.Finite ℤ (H1 ↥(φ '' S)) ∧ finrank ℤ (H1 ↥(φ '' S)) = finrank ℤ (H1 S) :=
  ⟨Module.Finite.equiv (pullbackEquiv (φ.homeomorphOfImageSubsetSource hS rfl)).symm,
    (pullbackEquiv (φ.homeomorphOfImageSubsetSource hS rfl)).finrank_eq⟩

namespace Knot

/-- **Compression along a level curve with free outside.**  Let `F` be a spanning surface with
connected edge `C`, with finitely generated group of maps to the circle up to null maps, and let
`c` be a regular level.  Let `γ` be a smooth closed curve without double points in the plane
`x = c` that lies on `F`, misses `C`, is separated from the rest of the cut of `F` by the plane,
and whose outside in the plane contains no point of `F`; let `z₀` be a point inside the curve
off `F`.  Then there is a spanning surface `F'` with the same edge for which `c` is still a
regular level, whose group has at most the rank of that of `F`, and whose cut by the plane
`x = c` consists of whole components of the cut of `F` and misses the curve. -/
theorem IsSpanning.exists_surgery_of_outside {C F : Set (EuclideanSpace ℝ (Fin 3))}
    (hF : IsSpanning C F) (hCc : IsConnected C) {c : ℝ} (hreg : IsRegularLevel C F c)
    [Module.Finite ℤ (H1 F)] {γ : Circle → ℂ} (hγ : Continuous γ) (hinj : Function.Injective γ)
    (hsm : ∀ z ∈ range γ, PlaneCurve.IsCurveAt (range γ) z)
    (hγF : ∀ z ∈ range γ, levelPoint c z ∈ F) (hγC : ∀ z ∈ range γ, levelPoint c z ∉ C)
    (hcl : IsClosed (levelPoint c ⁻¹' F \ range γ))
    (hout : ∀ z ∈ Jordan.outside (range γ), levelPoint c z ∉ F)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Jordan.inside (range γ)) (hz₀F : levelPoint c z₀ ∉ F) :
    ∃ F' : Set (EuclideanSpace ℝ (Fin 3)), IsSpanning C F' ∧ IsRegularLevel C F' c ∧
      Module.Finite ℤ (H1 F') ∧ finrank ℤ (H1 F') ≤ finrank ℤ (H1 F) ∧
      (∀ p ∈ F', p 0 = c → p ∈ F ∧ planeCoord p ∉ range γ) ∧
      ∀ p ∈ F', p 0 = c →
        connectedComponentIn (F ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = c}) p ⊆ F' := by
  obtain ⟨φ, hφ, hsrc, htgt, hinv, hlev, hφl, hφreg⟩ := exists_inversion_chart c z₀
  have hFsrc : F ⊆ φ.source := by
    rw [hsrc]
    intro p hp hp0
    rw [mem_singleton_iff] at hp0
    exact hz₀F (hp0 ▸ hp)
  have hCF : C ⊆ F := hF.subset
  have hCsrc : C ⊆ φ.source := hCF.trans hFsrc
  have hz₀γ : z₀ ∉ range γ := fun h => (Jordan.disjoint_inside (range γ)).le_bot ⟨hz₀, h⟩
  have hne : ∀ w ∈ range γ, w ≠ z₀ := fun w hw h => hz₀γ (h ▸ hw)
  have hinvol : ∀ z, PlaneCurve.inversion z₀ (PlaneCurve.inversion z₀ z) = z :=
    PlaneCurve.inversion_involutive z₀
  have hinvinj : Function.Injective (PlaneCurve.inversion z₀) :=
    (PlaneCurve.inversion_involutive z₀).injective
  have hinvcont : ∀ z, z ≠ z₀ → ContinuousAt (PlaneCurve.inversion z₀) z := fun z h =>
    (PlaneCurve.continuousOn_inversion z₀).continuousAt (isOpen_compl_singleton.mem_nhds h)
  -- the inverted surface
  have hS₁ : IsSpanning (φ '' C) (φ '' F) := hF.image_chart hφ hFsrc
  have hC₁c : IsConnected (φ '' C) := hCc.image _ (φ.continuousOn.mono hCsrc)
  have hreg₁ : IsRegularLevel (φ '' C) (φ '' F) c := hφreg C F hFsrc hCF hreg
  obtain ⟨hfin₁, hrank₁⟩ := finite_and_finrank_image_openPartialHomeomorph φ hFsrc
  -- its level set
  have hmemF₁ : ∀ w, w ≠ z₀ →
      (levelPoint c (PlaneCurve.inversion z₀ w) ∈ φ '' F ↔ levelPoint c w ∈ F) := by
    intro w hw
    rw [← hφl w hw]
    constructor
    · rintro ⟨q, hq, hqe⟩
      have hw' : levelPoint c w ∈ φ.source := by
        rw [hsrc]
        intro h
        exact hw (levelPoint_injective c h)
      rw [← φ.injOn (hFsrc hq) hw' hqe]
      exact hq
    · exact fun h => mem_image_of_mem _ h
  have hX₁ : levelPoint c ⁻¹' (φ '' F) = PlaneCurve.inversion z₀ '' (levelPoint c ⁻¹' F) := by
    ext z
    have hz : z = PlaneCurve.inversion z₀ (PlaneCurve.inversion z₀ z) :=
      (hinvol z).symm
    constructor
    · intro h
      have hzz : z ≠ z₀ := by
        rintro rfl
        have h1 : levelPoint c z ∈ φ.target := by
          obtain ⟨q, hq, hqe⟩ := h
          rw [← hqe]
          exact φ.map_source (hFsrc hq)
        rw [htgt] at h1
        exact h1 rfl
      have hzz' : PlaneCurve.inversion z₀ z ≠ z₀ := by
        intro h2
        apply hzz
        rw [hz, h2, PlaneCurve.inversion_self]
      refine ⟨PlaneCurve.inversion z₀ z, ?_, hz.symm⟩
      rw [mem_preimage, ← hmemF₁ _ hzz', ← hz]
      exact h
    · rintro ⟨w, hw, rfl⟩
      have hwz : w ≠ z₀ := by
        rintro rfl
        exact hz₀F hw
      exact (hmemF₁ w hwz).2 hw
  -- the inverted curve
  have hγ₁ : Continuous (PlaneCurve.inversion z₀ ∘ γ) :=
    continuous_iff_continuousAt.2 fun x =>
      (hinvcont _ (hne _ (mem_range_self x))).comp hγ.continuousAt
  have hinj₁ : Function.Injective (PlaneCurve.inversion z₀ ∘ γ) := hinvinj.comp hinj
  have hrange₁ : range (PlaneCurve.inversion z₀ ∘ γ) = PlaneCurve.inversion z₀ '' range γ :=
    range_comp _ _
  have hsm₁ : ∀ z ∈ range (PlaneCurve.inversion z₀ ∘ γ),
      PlaneCurve.IsCurveAt (range (PlaneCurve.inversion z₀ ∘ γ)) z := by
    rw [hrange₁]
    rintro _ ⟨w, hw, rfl⟩
    exact (hsm w hw).inversion (hne w hw)
  have hγF₁ : ∀ z ∈ range (PlaneCurve.inversion z₀ ∘ γ), levelPoint c z ∈ φ '' F := by
    rw [hrange₁]
    rintro _ ⟨w, hw, rfl⟩
    exact (hmemF₁ w (hne w hw)).2 (hγF w hw)
  have hγC₁ : ∀ z ∈ range (PlaneCurve.inversion z₀ ∘ γ), levelPoint c z ∉ φ '' C := by
    rw [hrange₁]
    rintro _ ⟨w, hw, rfl⟩ ⟨q, hq, hqe⟩
    rw [← hφl w (hne w hw)] at hqe
    have h1 := φ.injOn (hCsrc hq) (hFsrc (hγF w hw)) hqe
    exact hγC w hw (h1 ▸ hq)
  have hcl₁ : IsClosed (levelPoint c ⁻¹' (φ '' F) \ range (PlaneCurve.inversion z₀ ∘ γ)) := by
    rw [hX₁, hrange₁, ← image_sdiff hinvinj]
    have hK : IsCompact (levelPoint c ⁻¹' F \ range γ) := by
      have hpc : Continuous planeCoord := by
        have h1 : Continuous fun p : EuclideanSpace ℝ (Fin 3) => (p 1, p 2) :=
          (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 1).prodMk
            (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 2)
        exact Complex.equivRealProdCLM.symm.continuous.comp h1
      refine (hF.isCompact.image hpc).of_isClosed_subset hcl ?_
      rintro z ⟨hz, -⟩
      exact ⟨levelPoint c z, hz, planeCoord_levelPoint c z⟩
    refine (hK.image_of_continuousOn fun z hz => ?_).isClosed
    refine (hinvcont z ?_).continuousWithinAt
    rintro rfl
    exact hz₀F hz.1
  have hin₁ : ∀ z ∈ Jordan.inside (range (PlaneCurve.inversion z₀ ∘ γ)),
      levelPoint c z ∉ φ '' F := by
    rw [hrange₁, PlaneCurve.inside_inversion hγ hinj hz₀]
    rintro z (rfl | ⟨w, hw, rfl⟩)
    · rintro ⟨q, hq, hqe⟩
      have h1 : levelPoint c z ∈ φ.target := by
        rw [← hqe]
        exact φ.map_source (hFsrc hq)
      rw [htgt] at h1
      exact h1 rfl
    · have hwz : w ≠ z₀ := by
        rintro rfl
        exact (Jordan.disjoint_inside_outside (range γ)).le_bot ⟨hz₀, hw⟩
      rw [hmemF₁ w hwz]
      exact hout w hw
  obtain ⟨F₂, hS₂, hreg₂, hfin₂, hle₂, ha, hb⟩ :=
    hS₁.exists_surgery_of_inside hC₁c hreg₁ hγ₁ hinj₁ hsm₁ hγF₁ hγC₁ hcl₁ hin₁
  -- back through the inversion
  have hF₂src : F₂ ⊆ φ.source := by
    rw [hsrc]
    intro p hp hp0
    rw [mem_singleton_iff] at hp0
    obtain ⟨q, hq, hqe⟩ := (ha p hp (by rw [hp0]; rfl)).1
    have h1 : p ∈ φ.target := by
      rw [← hqe]
      exact φ.map_source (hFsrc hq)
    rw [htgt] at h1
    exact h1 hp0
  have hCC : φ '' (φ '' C) = C := OpenPartialHomeomorph.image_image_of_involutiveOn hinv hCsrc
  have hFF : φ '' (φ '' F) = F := OpenPartialHomeomorph.image_image_of_involutiveOn hinv hFsrc
  obtain ⟨hfin', hrank'⟩ := finite_and_finrank_image_openPartialHomeomorph φ hF₂src
  have hkey : ∀ p ∈ φ '' F₂, p 0 = c → ∃ q ∈ F₂, q 0 = c ∧ φ q = p ∧ φ p = q ∧ p ∈ F := by
    rintro _ ⟨q, hq, rfl⟩ hpc
    have hqc : q 0 = c := (hlev q (hF₂src hq)).1 hpc
    obtain ⟨r, hr, hre⟩ := (ha q hq hqc).1
    refine ⟨q, hq, hqc, rfl, hinv q (hF₂src hq), ?_⟩
    rw [← hre, hinv r (hFsrc hr)]
    exact hr
  refine ⟨φ '' F₂, ?_, ?_, hfin', ?_, ?_, ?_⟩
  · have h1 := hS₂.image_chart hφ hF₂src
    rwa [hCC] at h1
  · have h1 := hφreg (φ '' C) F₂ hF₂src hS₂.subset hreg₂
    rwa [hCC] at h1
  · rw [hrank', ← hrank₁]
    exact hle₂
  · intro p hp hpc
    obtain ⟨q, hq, hqc, hqp, hpq, hpF⟩ := hkey p hp hpc
    refine ⟨hpF, fun hmem => ?_⟩
    apply (ha q hq hqc).2
    rw [hrange₁]
    refine ⟨planeCoord p, hmem, ?_⟩
    have h1 : p = levelPoint c (planeCoord p) := by
      rw [← hpc, levelPoint_planeCoord]
    have h2 : φ p = levelPoint c (PlaneCurve.inversion z₀ (planeCoord p)) := by
      rw [← hφl _ (hne _ hmem), ← h1]
    rw [← hpq, h2, planeCoord_levelPoint]
  · intro p hp hpc
    obtain ⟨q, hq, hqc, hqp, hpq, hpF⟩ := hkey p hp hpc
    set S := connectedComponentIn (F ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = c}) p with hSdef
    have hSsub : S ⊆ F ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = c} :=
      connectedComponentIn_subset _ _
    have hSsrc : S ⊆ φ.source := fun x hx => hFsrc (hSsub hx).1
    have hpS : p ∈ S := mem_connectedComponentIn ⟨hpF, hpc⟩
    have himg : φ '' S ⊆ connectedComponentIn
        (φ '' F ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = c}) q := by
      refine (isPreconnected_connectedComponentIn.image _
        (φ.continuousOn.mono hSsrc)).subset_connectedComponentIn ?_ ?_
      · exact ⟨p, hpS, hpq⟩
      · rintro _ ⟨x, hx, rfl⟩
        exact ⟨mem_image_of_mem _ (hSsub hx).1, (hlev x (hSsrc hx)).2 (hSsub hx).2⟩
    have h3 : φ '' S ⊆ F₂ := himg.trans (hb q hq hqc)
    rw [← OpenPartialHomeomorph.image_image_of_involutiveOn hinv hSsrc]
    exact image_mono h3

end Knot
