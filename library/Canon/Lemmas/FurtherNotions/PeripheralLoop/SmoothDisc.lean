/-
A smooth loop of a punctured surface is peripheral exactly when it bounds a smooth disc with one
puncture.
-/
import Canon.Lemmas.Checks.SurfaceCurves.TrivialCurves
import Canon.Lemmas.Skein.Centre.PeripheralCentral
import Canon.Lemmas.Skein.Peripheral.TwoDiscs
import Canon.Lemmas.Surface.PeripheralAroundLoop

/-!
# Smooth peripheral loops

A peripheral loop of a closed oriented surface with finitely many punctures is the boundary circle
of an embedded disc with one puncture, and the disc is only asked to be a topological one.  For a
smooth loop the disc can be taken smooth: the loop bounds a smooth disc in the complement of a
point outside the given disc, and two discs with one boundary circle which do not cover the closed
surface are equal.

## Main results

* `FurtherNotions.exists_smoothDisc`: an embedded disc of a closed oriented surface whose boundary is
  a smooth curve is the closed unit disc of some smooth coordinates.
* `FurtherNotions.isPeripheralLoop_iff_exists_smoothDisc`: smooth peripheral loops bound smooth discs
  with one puncture.
-/

open scoped Manifold ContDiff
open Set Metric Topology TopologicalSpace Surface

noncomputable section

namespace FurtherNotions

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [T2Space S]
  [IsManifold (𝓡∂ 2) ∞ S] {g : ℕ}

/-- The closed unit disc of plane coordinates, as an embedded disc. -/
theorem exists_isEmbedding_symm {X : Type*} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 2)))
    (hball : closedBall 0 1 ⊆ e.target) :
    ∃ f : closedBall (0 : ℂ) 1 → X, IsEmbedding f ∧
      f '' {z | ‖(z : ℂ)‖ = 1} = e.symm '' sphere 0 1 ∧ range f = e.symm '' closedBall 0 1 := by
  set ι : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  have hmem : ∀ z : closedBall (0 : ℂ) 1, ι z ∈ e.target := fun z => hball (by
    rw [mem_closedBall_zero_iff, ι.norm_map]
    exact mem_closedBall_zero_iff.1 z.2)
  have hg : IsEmbedding fun z : closedBall (0 : ℂ) 1 => (⟨ι z, hmem z⟩ : e.target) :=
    (ι.toHomeomorph.isEmbedding.comp IsEmbedding.subtypeVal).codRestrict _ hmem
  refine ⟨fun z => e.symm (ι z), e.symm.isOpenEmbedding_restrict.isEmbedding.comp hg, ?_, ?_⟩
  · ext q
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨ι z, by rw [mem_sphere_zero_iff_norm, ι.norm_map]; exact hz, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      have hx1 : ‖ι.symm x‖ = 1 := by rw [ι.symm.norm_map]; exact mem_sphere_zero_iff_norm.1 hx
      exact ⟨⟨ι.symm x, by rw [mem_closedBall_zero_iff, hx1]⟩, hx1, by simp⟩
  · ext q
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨ι z, by
        rw [mem_closedBall_zero_iff, ι.norm_map]
        exact mem_closedBall_zero_iff.1 z.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      have hx1 : ‖ι.symm x‖ ≤ 1 := by rw [ι.symm.norm_map]; exact mem_closedBall_zero_iff.1 hx
      exact ⟨⟨ι.symm x, mem_closedBall_zero_iff.2 hx1⟩, by simp⟩

/-- An embedded closed disc is not all of a closed surface. -/
theorem exists_notMem_range {X : Type*} [TopologicalSpace X] (hX : IsOfType X g 0 0)
    {f : closedBall (0 : ℂ) 1 → X} (hf : IsEmbedding f) : ∃ q, q ∉ range f := by
  by_contra! h
  let e : closedBall (0 : ℂ) 1 ≃ₜ X := hf.toHomeomorph.trans
    ((Homeomorph.setCongr (eq_univ_of_forall h)).trans (Homeomorph.Set.univ X))
  exact (not_isPlanarAt_closedBall_iff ⟨1, by simp⟩).2 (by simp)
    ((isPlanarAt_homeomorph_iff e).1 (hX.isPlanarAt _))

/-- **Discs bounded by smooth curves.**  An embedded closed disc of a closed oriented smooth
surface whose boundary circle is a smooth simple closed curve is the preimage of the closed unit
disc under smooth plane coordinates. -/
theorem exists_smoothDisc (hS : IsOfType S g 0 0) {f : closedBall (0 : ℂ) 1 → S}
    (hf : IsEmbedding f) (hC : IsSmoothSimpleClosedCurve (f '' {z | ‖(z : ℂ)‖ = 1})) :
    ∃ e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)),
      ContMDiffOn (𝓡∂ 2) (𝓡 2) ∞ e e.source ∧ ContMDiffOn (𝓡 2) (𝓡∂ 2) ∞ e.symm e.target ∧
      closedBall 0 1 ⊆ e.target ∧ e.symm '' sphere 0 1 = f '' {z | ‖(z : ℂ)‖ = 1} ∧
      e.symm '' closedBall 0 1 = range f := by
  obtain ⟨q, hq⟩ := exists_notMem_range hS hf
  set C := f '' {z | ‖(z : ℂ)‖ = 1} with hCdef
  have hCf : C ⊆ range f := image_subset_range _ _
  -- the curve in the complement of a point outside the disc
  let U : Opens S := ⟨{q}ᶜ, isOpen_compl_singleton⟩
  have hfU : range f ⊆ U := fun x hx hxq => hq (mem_singleton_iff.1 hxq ▸ hx)
  have hCU : (Subtype.val '' (Subtype.val ⁻¹' C : Set U) : Set S) = C :=
    image_preimage_eq_of_subset fun x hx => ⟨⟨x, hfU (hCf hx)⟩, rfl⟩
  have hsm : IsSmoothSimpleClosedCurve (Subtype.val ⁻¹' C : Set U) := by
    obtain ⟨γ, hsm, hper, himm, hinj, hint, hr⟩ := hC
    have hγU : ∀ t, γ t ∈ U := fun t => hfU (hCf (hr ▸ mem_range_self t))
    have hsys : IsCurveSystem fun (_ : Fin 1) t => (⟨γ t, hγU t⟩ : U) := by
      refine IsCurveSystem.of_coe_opens ⟨fun _ => hsm, fun _ => hper, fun _ t h0 => ?_,
        fun i j t t' h => ⟨Subsingleton.elim i j, hinj t t' h⟩, fun _ => hint⟩
      have h1 := himm t
      rw [h0] at h1
      exact one_ne_zero (α := ℝ) (h1 (a₁ := (1 : ℝ)) (a₂ := (0 : ℝ)) rfl)
    have h1 : range (fun t => (⟨γ t, hγU t⟩ : U)) = Subtype.val ⁻¹' C := by
      ext x
      rw [mem_preimage, ← hr]
      exact ⟨fun ⟨t, ht⟩ => ⟨t, congrArg Subtype.val ht⟩, fun ⟨t, ht⟩ => ⟨t, Subtype.ext ht⟩⟩
    exact h1 ▸ hsys.isSmoothSimpleClosedCurve 0
  have hdisc : BoundsDisk (Subtype.val ⁻¹' C : Set U) :=
    boundsDisk_subtype_iff.2 ⟨f, hf, hCU.symm, hfU⟩
  obtain ⟨e, he, he', hball, heC⟩ :=
    (Checks.boundsSmoothDisk_iff_isContractibleCurve hsm).2 hdisc.isContractibleCurve
  have hne : Nonempty U := ⟨e.symm 0⟩
  set φ := U.openPartialHomeomorphSubtypeCoe hne with hφ
  have hφsm : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ φ.symm φ.target := by
    intro x hx
    refine (ContMDiffWithinAt.subtypeVal_comp_iff U _ _ _).1 ?_
    exact contMDiffWithinAt_id.congr (fun y hy => φ.right_inv hy) (φ.right_inv hx)
  have hball' : closedBall 0 1 ⊆ (φ.symm.trans e).target := fun v hv => ⟨hball hv, by simp [hφ]⟩
  have hsymm : ∀ A : Set (EuclideanSpace ℝ (Fin 2)),
      (φ.symm.trans e).symm '' A = Subtype.val '' (e.symm '' A) := fun A => by
    rw [image_image]
    rfl
  have hsphere : (φ.symm.trans e).symm '' sphere 0 1 = C := by rw [hsymm, ← heC, hCU]
  refine ⟨φ.symm.trans e, he.comp (hφsm.mono fun x hx => hx.1) fun x hx => hx.2,
    (contMDiff_subtype_val.comp_contMDiffOn he').mono fun v hv => hv.1, hball', hsphere, ?_⟩
  -- the two discs do not cover the surface
  obtain ⟨f', hf', hfC', hr'⟩ := exists_isEmbedding_symm (φ.symm.trans e) hball'
  rw [← hr']
  by_contra hne'
  have h1 := (hS.eq_zero_and_union_eq_univ_of_discs hf' hf (hfC'.trans hsphere) hne').2
  rcases (h1.ge (mem_univ q)) with h | h
  · rw [hr', hsymm] at h
    obtain ⟨x, -, hx⟩ := h
    exact x.2 hx
  · exact hq h

/-- **Smooth peripheral loops.**  Let `V` be a finite set of points of the closed oriented smooth
surface `S`, and `C` a smooth simple closed curve of `S` which misses `V`.  Then `C` is a peripheral
loop of the complement of `V` exactly when it bounds a smooth disc of `S`, the closed unit disc of
some smooth coordinates, which contains exactly one point of `V`. -/
theorem isPeripheralLoop_iff_exists_smoothDisc (hS : IsOfType S g 0 0) {V : Set S}
    (hV : V.Finite) {C : Set S} (hC : IsSmoothSimpleClosedCurve C) (hCV : Disjoint C V) :
    IsPeripheralLoop (Subtype.val ⁻¹' C : Set ↥Vᶜ) ↔
      ∃ e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)),
        ContMDiffOn (𝓡∂ 2) (𝓡 2) ∞ e e.source ∧ ContMDiffOn (𝓡 2) (𝓡∂ 2) ∞ e.symm e.target ∧
        closedBall 0 1 ⊆ e.target ∧ e.symm '' sphere 0 1 = C ∧
        ∃ v, e.symm '' closedBall 0 1 ∩ V = {v} := by
  have := hS.compactSpace
  have hCV' : (Subtype.val '' (Subtype.val ⁻¹' C : Set ↥Vᶜ) : Set S) = C :=
    image_preimage_eq_of_subset fun x hx => ⟨⟨x, disjoint_left.1 hCV hx⟩, rfl⟩
  have hr : (range (Subtype.val : ↥Vᶜ → S))ᶜ = V := by rw [Subtype.range_coe, compl_compl]
  constructor
  · intro h
    obtain ⟨v, -, hv⟩ := Surface.IsPeripheralLoop.exists_isPeripheralLoopAround
      hV.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal (hr.symm ▸ hV) h
    rw [hr, hCV'] at hv
    obtain ⟨-, f, hf, hfC, hfV⟩ := isPeripheralLoopAround_iff.1 hv
    obtain ⟨e, he, he', hball, hsphere, hdisc⟩ := exists_smoothDisc hS hf (hfC.symm ▸ hC)
    exact ⟨e, he, he', hball, hsphere.trans hfC, v, hdisc ▸ hfV⟩
  · rintro ⟨e, -, -, hball, rfl, v, hv⟩
    obtain ⟨f, hf, hfC, hfr⟩ := exists_isEmbedding_symm e hball
    refine IsPeripheralLoopAround.isPeripheralLoop (v := v) IsEmbedding.subtypeVal ?_
    rw [hr, hCV']
    have hvV : v ∈ V := (hv.ge (mem_singleton v)).2
    exact isPeripheralLoopAround_iff.2 ⟨fun h => disjoint_left.1 hCV h hvV, f, hf, hfC, hfr ▸ hv⟩

end FurtherNotions
