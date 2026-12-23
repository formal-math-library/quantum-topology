/-
The pointed curves of a smooth family of Fuchsian groups on one surface.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.SmoothFamily
import Canon.Lemmas.FurtherProofs.LaszloRoute.Branches
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Pointed curves of moving Fuchsian groups

The quotient of the upper half-plane by a Fuchsian group, with the image of `i` as a point and the
coordinate `z - i` there, is a pointed curve on a surface without marked points.  Near a parameter
the quotients by a smooth family of groups form a smooth family of pointed curves on one surface.

## Main definitions

* `LaszloRoute.IsUniformisedBy`: the pointed curve of a uniformisation.
* `LaszloRoute.IsCurveFamily`: the pointed curves of a moving group.

## Main results

* `LaszloRoute.exists_isUniformisedBy`: it exists.
* `LaszloRoute.IsHalfPlaneFamily.exists_isCurveFamily`: the smooth family.
-/

noncomputable section

open BordismB FarTopology.ConformalBlocks FurtherTheory.Faithful FlatConnection Filter Function
  LowDimensionalTopology.TwistedHodge QuantumRep.SUn Set UpperHalfPlane
open scoped ComplexConjugate Manifold ContDiff MatrixGroups Topology

namespace LaszloRoute

/-- Near a point of a finite-dimensional space the identity extends to a smooth map of the space
into a given neighbourhood. -/
theorem exists_retraction {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [FiniteDimensional ℝ T] {U : Set T} {t₀ : T} (hU : U ∈ 𝓝 t₀) :
    ∃ r : T → T, ContDiff ℝ ∞ r ∧ (∀ t, r t ∈ U) ∧ ∀ᶠ t in 𝓝 t₀, r t = t := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  let f : ContDiffBump t₀ := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  refine ⟨fun t => t₀ + f t • (t - t₀), contDiff_const.add (f.contDiff.smul
    (contDiff_id.sub contDiff_const)), fun t => hball ?_, ?_⟩
  · rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg f.nonneg]
    by_cases ht : t ∈ Metric.ball t₀ (ε / 2)
    · rw [mem_ball_iff_norm] at ht
      nlinarith [f.nonneg (x := t), f.le_one (x := t), norm_nonneg (t - t₀)]
    · rw [f.zero_of_le_dist (by simpa using ht), zero_mul]
      exact hε
  · filter_upwards [f.eventuallyEq_one] with t ht
    rw [ht, Pi.one_apply, one_smul, add_sub_cancel]

variable {M : MarkedSurface} {Γ : Subgroup SL(2, ℝ)} {P : ℂ → M.surface.carrier}

/-- The pointed curve `c` with one further point, on a surface without marked points, is the
quotient of the upper half-plane under `P`, with the image of `i` as its point and `z - i` as the
coordinate there. -/
structure IsUniformisedBy (c : PointedCurve M 1) (P : ℂ → M.surface.carrier) : Prop where
  isStructureOf : IsStructureOf c.complexStructure P
  point_eq : c.point (Sum.inr 0) = P Complex.I
  coord_eq : ∀ᶠ z in 𝓝 Complex.I, c.coord (Sum.inr 0) (P z) = z - Complex.I

/-- **The pointed curve of a uniformisation**, with a given domain of the coordinate. -/
theorem exists_isUniformisedBy [IsEmpty M.points] (hP : IsSmoothUniformisation M.surface Γ P)
    {V : Set M.surface.carrier} {σ : M.surface.carrier → ℂ} (hσ : IsBranch M.surface P V σ)
    (hV : P Complex.I ∈ V) (hI : σ (P Complex.I) = Complex.I) :
    ∃ c : PointedCurve M 1, IsUniformisedBy c P ∧ c.coordDomain (Sum.inr 0) = V ∧
      ∀ y, c.coord (Sum.inr 0) y = σ y - Complex.I := by
  obtain ⟨C, hC⟩ := hP.exists_complexStructure
  let A : ℂ ≃ₜ ℂ := Homeomorph.subRight Complex.I
  let e : OpenPartialHomeomorph C.Curve ℂ := (hσ.toOpenPartialHomeomorph hP).transHomeomorph A
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C.Curve := by
    have h1 : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e e.source := fun y hy =>
      ((hC V σ hσ y hy).sub mdifferentiableAt_const).mdifferentiableWithinAt
    have h2 : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e.symm e.target :=
      RiemannSurfaceInverse.mdifferentiableOn_of_bijOn_of_invOn e.open_source e.open_target h1
        e.bijOn e.toPartialEquiv.invOn e.continuousOn_symm
    exact OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _
      (StableMappingClass.Moduli.contMDiffOn_omega_of_mdifferentiableOn e.open_source h1)
      (StableMappingClass.Moduli.contMDiffOn_omega_of_mdifferentiableOn e.open_target h2)
  have hcon : ConnectedSpace M.surface.carrier :=
    hP.isQuotientCoveringMap.surjective.connectedSpace hP.isQuotientCoveringMap.continuous
  have : Subsingleton (PointIndex M 1) := (Equiv.emptySum M.points (Fin 1)).subsingleton
  let D : CFT.InsertionData C.Curve (PointIndex M 1) :=
    ⟨(⟨fun _ => P Complex.I, fun i j _ => Subsingleton.elim i j⟩, fun _ => e),
      fun _ => ⟨he, hV, sub_eq_zero.2 hI⟩⟩
  refine ⟨⟨C, D, fun p => isEmptyElim p, fun x => ⟨Sum.inr 0, ?_⟩, fun p => isEmptyElim p⟩,
    ⟨hC, rfl, ?_⟩, rfl, fun y => rfl⟩
  · exact (PreconnectedSpace.connectedComponent_eq_univ (X := M.surface.carrier) x).symm ▸
      mem_univ _
  · have h1 := hσ.eventually_left_inv hP hV
    rw [hI] at h1
    exact h1.mono fun z hz => congrArg (· - Complex.I) hz

variable {g : ℕ} {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] {U : Set T}
  {h : T → SurfaceGroupExtension g →* SL(2, ℝ)} {t₀ : T} {w v : T → ℂ → ℂ}

/-- A branch at one parameter, moved, is a branch at the others. -/
theorem IsHalfPlaneFamily.isBranch {S : BordismB.ClosedOrientedManifold 2} {P : ℂ → S.carrier}
    (hw : IsHalfPlaneFamily U h t₀ w)
    (hv : ∀ t ∈ U, ∀ z ∈ upperHalfPlaneSet, v t z ∈ upperHalfPlaneSet ∧ w t (v t z) = z ∧
      v t (w t z) = z) {V : Set S.carrier} {σ : S.carrier → ℂ} (hσ : IsBranch S P V σ) {t : T}
    (ht : t ∈ U) : IsBranch S (fun z => P (v t z)) V fun y => w t (σ y) where
  isOpen := hσ.isOpen
  contMDiffOn := (hw.contDiffOn_slice ht).contMDiffOn.comp hσ.contMDiffOn hσ.mapsTo
  mapsTo _ hy := (hw.bijOn t ht).mapsTo (hσ.mapsTo hy)
  apply_eq y hy := (congrArg P (hv t ht _ (hσ.mapsTo hy)).2.2).trans (hσ.apply_eq y hy)

/-- Over the open set `U` the pointed curves `c t` are the quotients of the upper half-plane by the
groups of `h t`, on one surface: the maps `w t` of the half-plane, with inverses `v t`, carry the
group at `t₀`, by which `P` uniformises the surface, to the others, and the coordinate at the
further point is `w t ∘ σ - i` for one branch `σ` of the inverse of `P`. -/
structure IsCurveFamily (U : Set T) (h : T → SurfaceGroupExtension g →* SL(2, ℝ)) (t₀ : T)
    (w v : T → ℂ → ℂ) (P : ℂ → M.surface.carrier) (V : Set M.surface.carrier)
    (σ : M.surface.carrier → ℂ) (c : T → PointedCurve M 1) : Prop where
  isHalfPlaneFamily : IsHalfPlaneFamily U h t₀ w
  contDiffOn_inverse : ContDiffOn ℝ ∞ (fun q : T × ℂ => v q.1 q.2) (U ×ˢ upperHalfPlaneSet)
  inverse : ∀ t ∈ U, ∀ z ∈ upperHalfPlaneSet, v t z ∈ upperHalfPlaneSet ∧ w t (v t z) = z ∧
    v t (w t z) = z
  isSmoothUniformisation : IsSmoothUniformisation M.surface (h t₀).range P
  isBranch : IsBranch M.surface P V σ
  isUniformisedBy : ∀ t ∈ U, IsUniformisedBy (c t) fun z => P (v t z)
  point_mem : ∀ t ∈ U, P (v t Complex.I) ∈ V ∧ σ (P (v t Complex.I)) = v t Complex.I
  coord_eq : ∀ t ∈ U, ∀ y, (c t).coord (Sum.inr 0) y = w t (σ y) - Complex.I

/-- **A smooth family of Fuchsian groups gives a smooth family of pointed curves** on the surface
of one of them. -/
theorem IsHalfPlaneFamily.exists_isCurveFamily [IsEmpty M.points] [FiniteDimensional ℝ T]
    (hw : IsHalfPlaneFamily U h t₀ w) (hP : IsSmoothUniformisation M.surface (h t₀).range P) :
    ∃ (U' : Set T) (v : T → ℂ → ℂ) (V : Set M.surface.carrier) (σ : M.surface.carrier → ℂ)
      (c : T → PointedCurve M 1), U' ⊆ U ∧ IsCurveFamily U' h t₀ w v P V σ c ∧
        PointedCurve.IsSmoothFamily c := by
  obtain ⟨v, hvs, hv⟩ := hw.exists_inverse
  have hI : Complex.I ∈ upperHalfPlaneSet := UpperHalfPlane.I.im_pos
  obtain ⟨V, σ, hσ, hV, hσI⟩ := hP.exists_isBranch UpperHalfPlane.I
  change P Complex.I ∈ V at hV
  change σ (P Complex.I) = Complex.I at hσI
  have hPt : ∀ t ∈ U, IsSmoothUniformisation M.surface (h t).range fun z => P (v t z) :=
    fun t ht => hw.isSmoothUniformisation hv ht (hvs.comp
      (contDiff_const.prodMk contDiff_id).contDiffOn fun z hz => ⟨ht, hz⟩) hP
  have hU : {t | t ∈ U ∧ P (v t Complex.I) ∈ V ∧ σ (P (v t Complex.I)) = v t Complex.I} ∈
      𝓝 t₀ := by
    have h0 : v t₀ Complex.I = Complex.I := by
      have h1 := (hv t₀ hw.mem _ hI).2.2
      rwa [hw.self _ hI] at h1
    have hc : ContinuousAt (fun t => v t Complex.I) t₀ :=
      ((hvs.contDiffAt ((hw.isOpen.prod isOpen_upperHalfPlaneSet).mem_nhds
        (x := (t₀, Complex.I)) ⟨hw.mem, hI⟩)).continuousAt).comp (f := fun t => (t, Complex.I))
          (continuousAt_id.prodMk continuousAt_const)
    have h1 := hσ.eventually_left_inv hP hV
    rw [hσI] at h1
    have h2 := h1.and ((hP.continuousAt hI).preimage_mem_nhds (hσ.isOpen.mem_nhds hV))
    rw [ContinuousAt, h0] at hc
    filter_upwards [hw.isOpen.mem_nhds hw.mem, hc.eventually h2] with t ht ht'
    exact ⟨ht, ht'.2, ht'.1⟩
  obtain ⟨r, hr, hrU, hrid⟩ := exists_retraction hU
  have hex : ∀ s, ∃ c : PointedCurve M 1, IsUniformisedBy c (fun z => P (v (r s) z)) ∧
      c.coordDomain (Sum.inr 0) = V ∧
      ∀ y, c.coord (Sum.inr 0) y = w (r s) (σ y) - Complex.I := fun s =>
    exists_isUniformisedBy (hPt _ (hrU s).1) (hw.isBranch hv hσ (hrU s).1) (hrU s).2.1 <| by
      show w (r s) (σ (P (v (r s) Complex.I))) = Complex.I
      rw [(hrU s).2.2, (hv _ (hrU s).1 _ hI).2.1]
  choose c hc hcd hcc using hex
  have hsm : ∀ {V' : Set M.surface.carrier} {σ' : M.surface.carrier → ℂ},
      IsBranch M.surface P V' σ' → ContMDiffOn (𝓘(ℝ, T).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
        (fun q : T × M.surface.carrier => w (r q.1) (σ' q.2)) (univ ×ˢ V') := fun hσ' =>
    hw.contDiffOn.contMDiffOn.comp ((hr.contMDiff.comp contMDiff_fst).contMDiffOn.prodMk_space
      (hσ'.contMDiffOn.comp contMDiffOn_snd fun q hq => hq.2))
      fun q hq => ⟨(hrU q.1).1, hσ'.mapsTo hq.2⟩
  obtain ⟨U', hU', hU'o, ht₀⟩ := mem_nhds_iff.1 (hrid.and hU)
  refine ⟨U', v, V, σ, c, fun t ht => (hU' ht).2.1,
    { isHalfPlaneFamily := hw.mono hU'o (fun t ht => (hU' ht).2.1) ht₀
      contDiffOn_inverse := hvs.mono (prod_mono (fun t ht => (hU' ht).2.1) subset_rfl)
      inverse := fun t ht => hv t (hU' ht).2.1
      isSmoothUniformisation := hP
      isBranch := hσ
      isUniformisedBy := fun t ht => by
        have h1 := hc t
        rwa [(hU' ht).1] at h1
      point_mem := fun t ht => (hU' ht).2.2
      coord_eq := fun t ht y => by
        rw [hcc, (hU' ht).1] }, fun p x => ?_, fun p i => ?_⟩
  · obtain ⟨z, rfl⟩ := hP.isQuotientCoveringMap.surjective x
    obtain ⟨V', σ', hσ', hz, -⟩ := hP.exists_isBranch z
    refine ⟨fun s y => w (r s) (σ' y), univ ×ˢ V', prod_mem_nhds univ_mem (hσ'.isOpen.mem_nhds hz),
      hsm hσ', fun s y hy => ?_, ?_⟩
    · exact (hc s).isStructureOf _ _ (hw.isBranch hv hσ' (hrU s).1) y hy.2
    · exact bijective_coordinateDifferential_of_preservesAt
        ((hw.isBranch hv hσ' (hrU p).1).preservesAt (hPt _ (hrU p).1) hz)
  · obtain rfl : i = Sum.inr 0 := (Equiv.emptySum M.points (Fin 1)).subsingleton.elim _ _
    refine ⟨univ ×ˢ V, prod_mem_nhds univ_mem (hσ.isOpen.mem_nhds ?_), fun q hq => ?_, ?_⟩
    · rw [(hc p).point_eq]
      exact (hrU p).2.1
    · rw [hcd]
      exact hq.2
    · exact ((hsm hσ).sub contMDiffOn_const).congr fun q _ => hcc q.1 q.2

end LaszloRoute

end
