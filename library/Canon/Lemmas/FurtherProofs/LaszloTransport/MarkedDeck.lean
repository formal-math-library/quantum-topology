/-
The deck transformations of a uniformised surface, read in a marking.
-/
import Canon.Lemmas.Covering.LiftConjugation
import Canon.Lemmas.FiniteGauge.HolonomyTransport
import Canon.Lemmas.FurtherTheory.Faithful.Marking.Automorphism
import Canon.Lemmas.FurtherTheory.Faithful.Teichmuller.FiniteCover
import Canon.Lemmas.FurtherTheory.Faithful.Teichmuller.MarkingHom
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.FurtherProofs.LaszloRoute.MovingSurface
import Canon.Lemmas.FurtherProofs.LaszloTransport.PuncturedDeck
import Canon.Lemmas.FurtherProofs.LaszloTransport.RelatorPolygon
import Canon.Lemmas.Surface.FirstHomology
import Canon.Lemmas.Surface.PuncturedBorderedType
import Canon.Lemmas.Surface.SmoothClassification
import Canon.QuantumRep.SUn.MappingClassRep

/-!
# The deck transformations of a marked surface

Let the upper half-plane cover a closed surface of genus at least two as its quotient by the group
of a point of Teichmüller space.  In a marking of the central extension of the fundamental group
that preserves the orientation, the deck transformations are this point up to an automorphism of the
extension.

## Main results

* `LaszloTransport.isOfType_carrier`: the genus of the quotient.
* `LaszloTransport.exists_isSmoothUniformisation_apply`: uniformisations with given values.
* `LaszloTransport.exists_centreAut_puncturedDeck`: the automorphism.
* `LaszloTransport.exists_isTeichmullerPoint_puncturedDeck`: the point of Teichmüller space.
-/

open FarTopology.ConformalBlocks FurtherTheory.Faithful FlatConnection LowDimensionalTopology.TwistedHodge
  LaszloRoute QuantumRep.SUn Set UpperHalfPlane
open scoped ContDiff Manifold MatrixGroups Topology

noncomputable section

namespace LaszloTransport

variable {g : ℕ}

/-- The upper half-plane is simply connected. -/
theorem simplyConnectedSpace_upperHalfPlane : SimplyConnectedSpace ℍ := by
  have := (convex_halfSpace_im_gt 0).contractibleSpace ⟨Complex.I, by simp⟩
  have := UpperHalfPlane.isOpenEmbedding_coe.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr UpperHalfPlane.range_coe) |>.contractibleSpace
  exact SimplyConnectedSpace.ofContractible _

/-- The quotient of the half-plane by a marked surface group has the genus of the marking. -/
theorem isOfType_carrier (hg : 2 ≤ g) {j : RelatorGroup g →* SL(2, ℝ)} (hj : IsProperCocompact j)
    {S : BordismB.ClosedOrientedManifold 2} {P : ℂ → S.carrier}
    (hP : IsSmoothUniformisation S j.range P) : Surface.IsOfType S.carrier g 0 0 := by
  have := simplyConnectedSpace_upperHalfPlane
  have hq := hP.isQuotientCoveringMap
  have : ConnectedSpace S.carrier := hq.surjective.connectedSpace hq.continuous
  obtain ⟨k, hk⟩ : ∃ k, Surface.IsOfType S.carrier k 0 0 := by
    let Ψ := Manifold.OverHalfSpace.diffeomorph 2 S.carrier ∞
    obtain ⟨o, -⟩ := (Manifold.Orientation.existsUnique_preserves_diffeomorph (n := ∞) (by simp)
      S.orientation Ψ).exists
    have := Ψ.toHomeomorph.t2Space
    have := Ψ.toHomeomorph.compactSpace
    have := Ψ.surjective.connectedSpace Ψ.continuous
    obtain ⟨x⟩ : Nonempty S.carrier := inferInstance
    obtain ⟨k, hk⟩ := Surface.exists_isOfType_connectedComponent_of_boundary_eq_empty o
      ModelWithCorners.Boundaryless.boundary_eq_empty (Ψ x)
    refine ⟨k, hk.of_homeomorph (Homeomorph.trans ?_ Ψ.toHomeomorph.symm)⟩
    exact (Homeomorph.setCongr (PreconnectedSpace.connectedComponent_eq_univ (Ψ x))).trans
      (Homeomorph.Set.univ _)
  have hinj : Function.Injective j := (injective_iff_map_eq_one j).2 fun γ hγ =>
    eq_one_of_moebius_eq_self hj (fun _ => isOfFinOrder_relatorGroup hg) UpperHalfPlane.I.im_pos
      (by rw [hγ, moebius_coe, one_smul])
  have hT : Surface.IsOfType (Surface.standard g) g 0 0 :=
    Surface.isOfType_of_homeomorph_standard (Homeomorph.refl _)
  have := hT.connectedSpace
  obtain ⟨x⟩ : Nonempty (Surface.standard g) := inferInstance
  obtain ⟨a⟩ := GarsideBaxter.HigherTeichmuller.nonempty_fundamentalGroup_mulEquiv_surfaceGroup hT x
  obtain ⟨b⟩ := nonempty_surfaceGroup_mulEquiv g
  obtain ⟨c⟩ := hT.nonempty_addEquiv_abelianization_of_closed x
  obtain ⟨d⟩ := hk.nonempty_addEquiv_abelianization_of_closed (P UpperHalfPlane.I)
  have h := (d.symm.trans ((MulEquiv.toAdditive (MulEquiv.abelianizationCongr
    ((hq.deckEquiv (x := P UpperHalfPlane.I) ⟨UpperHalfPlane.I, rfl⟩).trans
      ((MonoidHom.ofInjective hinj).symm.trans (a.trans b).symm)))).trans
        c)).toIntLinearEquiv.finrank_eq
  simp only [Module.finrank_fin_fun] at h
  obtain rfl : k = g := by omega
  exact hk

/-- A uniformisation followed by a diffeomorphism that preserves the orientations. -/
theorem diffeomorph_comp {S T : BordismB.ClosedOrientedManifold 2} {Γ : Subgroup SL(2, ℝ)}
    {P : ℂ → S.carrier} (hP : IsSmoothUniformisation S Γ P)
    (e : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.carrier) (he : S.orientation.Preserves T.orientation e) :
    IsSmoothUniformisation T Γ fun z => e (P z) where
  isQuotientCoveringMap := hP.isQuotientCoveringMap.homeomorph_comp e.toHomeomorph
  isLocalDiffeomorphAt z := (hP.isLocalDiffeomorphAt z).comp (𝓡 2) _ (e.isLocalDiffeomorph _)
  preservesAt z := (he (P z)).comp (hP.preservesAt z)
    (e.contMDiff.mdifferentiable (by simp) _)
    ((hP.isLocalDiffeomorphAt z).contMDiffAt.mdifferentiableAt (by simp))

/-- **Uniformisation of a given surface**, with given images of two points of different orbits. -/
theorem exists_isSmoothUniformisation_apply (hg : 2 ≤ g) {j : RelatorGroup g →* SL(2, ℝ)}
    (hj : IsProperCocompact j) (hh : IsTeichmullerPoint (inflate j))
    (S : BordismB.ClosedOrientedManifold 2) (hS : Surface.IsOfType S.carrier g 0 0) {z w : ℂ}
    (hz : z ∈ upperHalfPlaneSet) (hw : w ∈ upperHalfPlaneSet) (hzw : ∀ γ, moebius (j γ) w ≠ z)
    {p q : S.carrier} (hpq : p ≠ q) :
    ∃ P, IsSmoothUniformisation S j.range P ∧ P z = p ∧ P w = q := by
  obtain ⟨T, P, hP⟩ := exists_smoothUniformisation_range hg hh
  rw [range_inflate] at hP
  obtain ⟨e, he⟩ := Surface.exists_diffeomorph_of_isOfType T.orientation S.orientation
    (isOfType_carrier hg hj hP) hS
  have := hS.connectedSpace
  have hne : e (P z) ≠ e (P w) := fun h => by
    obtain ⟨γ, hγ⟩ := (apply_eq_iff hP hz hw).1 (e.injective h)
    exact hzw γ hγ
  have hpair : ∀ {a b : S.carrier}, a ≠ b → Function.Injective ![a, b] := fun h => by
    simpa [Function.Injective, Fin.forall_fin_two] using ⟨h, h.symm⟩
  obtain ⟨φ, hφ, hφo, -⟩ := Manifold.exists_diffeomorph_forall_apply_eq (I := 𝓡 2)
    (M := S.carrier) (by simp) (fun x => BoundarylessManifold.isInteriorPoint)
    (x := ![e (P z), e (P w)]) (y := ![p, q]) (hpair hne) (hpair hpq)
  exact ⟨fun z => φ (e (P z)), diffeomorph_comp (diffeomorph_comp hP e he) φ (hφo _), hφ 0, hφ 1⟩

/-- An endomorphism that fixes `J` is bijective if two homomorphisms with only powers of `J` in
their kernels correspond under it. -/
theorem bijective_of_comp_eq {A H : Type*} [Group A] [Group H] {J : A} {B : A →* A}
    (hBJ : B J = J) {D h : A →* H} (hDB : ∀ y, D (B y) = h y) (hD : D.ker ≤ Subgroup.zpowers J)
    (hh : h.ker ≤ Subgroup.zpowers J) (hr : D.range ≤ h.range) : Function.Bijective B := by
  refine ⟨(injective_iff_map_eq_one B).2 fun y hy => ?_, fun w => ?_⟩
  · obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hh (show h y = 1 by rw [← hDB, hy, map_one]))
    rw [map_zpow, hBJ] at hy
    exact hy
  · obtain ⟨y, hy⟩ := hr ⟨w, rfl⟩
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hD (show D ((B y)⁻¹ * w) = 1 by
      rw [map_mul, map_inv, hDB, hy, inv_mul_cancel]))
    exact ⟨y * J ^ k, by rw [map_mul, map_zpow, hBJ, hk, mul_inv_cancel_left]⟩

/-- A homomorphism of the extension from values whose relator is `J`. -/
theorem exists_extensionEnd (β : Fin g × Fin 2 → SurfaceGroupExtension g)
    (hβ : FreeGroup.lift β (FreeGroup.mk (surfaceWord g)) = SurfaceGroupExtension.centre g) :
    ∃ B : SurfaceGroupExtension g →* SurfaceGroupExtension g,
      B (SurfaceGroupExtension.centre g) = SurfaceGroupExtension.centre g ∧
        ∀ x, B (PresentedGroup.of (some x)) = β x := by
  let f : Option (Fin g × Fin 2) → SurfaceGroupExtension g :=
    fun o => o.elim (SurfaceGroupExtension.centre g) β
  have hlift : (FreeGroup.lift f).comp (FreeGroup.map some) = FreeGroup.lift β :=
    FreeGroup.ext_hom _ _ fun x => by simp [f]
  have hf : ∀ r ∈ surfaceExtensionRels g, FreeGroup.lift f r = 1 := by
    rintro r (rfl | ⟨x, rfl⟩)
    · rw [map_mul, map_inv, mul_inv_eq_one, ← MonoidHom.comp_apply, hlift, FreeGroup.lift_apply_of,
        hβ]
      rfl
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, f, Option.elim_none, Option.elim_some]
      rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
      exact (Subgroup.mem_center_iff.1 (Surface.PunctureMarking.centre_mem_center g) _).symm
  exact ⟨PresentedGroup.toGroup hf, PresentedGroup.toGroup.of hf, fun _ =>
    PresentedGroup.toGroup.of hf⟩

/-- **The marking of a uniformisation.**  In a marking of the extension of a punctured surface that
preserves the orientation, the deck transformations are the given point of Teichmüller space up to
an automorphism of the extension that fixes the centre. -/
theorem exists_centreAut_puncturedDeck (hg : 2 ≤ g) {j : RelatorGroup g →* SL(2, ℝ)}
    (hp : IsProperCocompact j) (hh : IsTeichmullerPoint (inflate j))
    {S : BordismB.ClosedOrientedManifold 2} (hS : Surface.IsOfType S.carrier g 0 0)
    {P : ℂ → S.carrier} (hP : IsSmoothUniformisation S j.range P) {ζ : ℂ} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall ζ r ⊆ upperHalfPlaneSet)
    (hfar : ∀ γ x, ∀ t ∈ Icc (0 : ℝ) 1, r < dist (moebius (j γ)
      (basePath (moebius (markedGenerator (inflate j) x) Complex.I) t)) ζ)
    {q : ({P ζ}ᶜ : Set S.carrier)} (hq : P UpperHalfPlane.I = q)
    (μ : Surface.PuncturedExtension (P ζ) q ≃* SurfaceGroupExtension g)
    (hμ : MarkingPreservesOrientation S.orientation μ) :
    ∃ α : SurfaceGroupExtension.centreAut g, ∀ y, inflate j y =
      puncturedDeck hP.isQuotientCoveringMap ⟨UpperHalfPlane.I, hq⟩
        (μ.symm ((α : MulAut (SurfaceGroupExtension g)) y)) := by
  have := simplyConnectedSpace_upperHalfPlane
  have := (hS.compl_of_closed (finite_singleton (P ζ))).pathConnectedSpace
  have hI : Complex.I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  have hζ : ζ ∈ upperHalfPlaneSet := hball (Metric.mem_closedBall_self hr.le)
  have hj : ∀ x, j (PresentedGroup.of x) = markedGenerator (inflate j) x := fun x =>
    (markedGenerator_inflate j x).symm
  obtain ⟨D', c', δ', hD', hD0', hDo', hc', hμ'⟩ := hμ
  -- the transport
  obtain ⟨τ, hτ⟩ := FiniteGauge.exists_pathTransport_holonomy q (MonoidHom.mk' (fun x =>
    (μ (QuotientGroup.mk (MulOpposite.op x)))⁻¹) fun a b => by
      rw [← mul_inv_rev, ← map_mul]
      rfl)
  replace hτ : ∀ γ : Path q q, τ.toFun γ = μ (QuotientGroup.mk (MulOpposite.op
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))) := fun γ =>
    inv_injective (hτ γ).symm
  have hcirc : ∀ D : EuclideanSpace ℝ (Fin 2) → S.carrier, Topology.IsOpenEmbedding D → D 0 = P ζ →
      (Manifold.Orientation.euclidean 2).PreservesAt S.orientation D 0 →
      ∀ (x : ({P ζ}ᶜ : Set S.carrier)) (γ : Path x x), (∀ t : unitInterval,
        (γ t : S.carrier) = D (Surface.circlePlane (Circle.exp (2 * Real.pi * t)))) →
          τ.toFun γ = SurfaceGroupExtension.centre g := by
    intro D hD hD0 hDo x γ hγ
    let c : C(Circle, ({P ζ}ᶜ : Set S.carrier)) :=
      ⟨fun z => ⟨D (Surface.circlePlane z), fun h => by
        have h0 := hD.injective ((show D (Surface.circlePlane z) = P ζ from h).trans hD0.symm)
        have := Surface.norm_circlePlane z
        rw [h0, norm_zero] at this
        exact zero_ne_one this⟩, (hD.continuous.comp Surface.continuous_circlePlane).subtype_mk _⟩
    have hc := Surface.PunctureMarking.mk_loopClass_eq_of_preservesAt hD hD0 hDo hD' hD0' hDo'
      (c := c) (fun _ => rfl) hc' (PathConnectedSpace.somePath (c 1) q) δ'
    have hM : μ (QuotientGroup.mk (Surface.PunctureMarking.loopClass c
        (PathConnectedSpace.somePath (c 1) q))) = SurfaceGroupExtension.centre g := by
      rw [hc, hμ']
    refine (toFun_circle_eq τ c _ (M := fun y => μ (QuotientGroup.mk y)) hτ ?_ γ fun t =>
      Subtype.ext (hγ t)).trans hM
    rw [hM]
    exact Surface.PunctureMarking.centre_mem_center g
  -- the paths of the generators
  have hPc : ContinuousOn P upperHalfPlaneSet := fun w hw =>
    (hP.isLocalDiffeomorphAt ⟨w, hw⟩).contMDiffAt.continuousAt.continuousWithinAt
  have hbp := fun x => isEdge_basePath (moebius (markedGenerator (inflate j) x) Complex.I)
  let b : ∀ x : Fin g × Fin 2, Path q q := fun x =>
    { toFun := fun t => ⟨P (basePath (moebius (markedGenerator (inflate j) x) Complex.I) t),
        fun h => by
          obtain ⟨γ, hγ⟩ := (apply_eq_iff hP hζ ((hbp x).mem t)).1 (Eq.symm h)
          exact dist_pos.1 (hr.trans (hfar γ x t t.2)) hγ⟩
      continuous_toFun := (hPc.comp_continuous ((continuous_iff_continuousAt.2 fun t =>
        ((hbp x).hasDerivAt t).continuousAt).comp continuous_subtype_val)
          fun t => (hbp x).mem _).subtype_mk _
      source' := Subtype.ext ((congrArg P (basePath_zero _)).trans hq)
      target' := Subtype.ext <| ((congrArg P (basePath_one (moebius_mem _ hI))).trans
        ((apply_eq_iff hP (moebius_mem _ hI) hI).2 ⟨_, by rw [hj]⟩)).trans hq }
  obtain ⟨B, hBJ, hB⟩ := exists_extensionEnd (fun x => τ.toFun (b x))
    (lift_surfaceWord_eq hg hh hj hp hP hr hball hfar τ
      (Surface.PunctureMarking.centre_mem_center g) hcirc b fun _ _ => rfl)
  -- the deck transformations
  set κ := puncturedDeck hP.isQuotientCoveringMap ⟨UpperHalfPlane.I, hq⟩ with hκ
  let D : SurfaceGroupExtension g →* SL(2, ℝ) := j.range.subtype.comp (κ.comp μ.symm.toMonoidHom)
  have hK := Surface.PunctureMarking.punctureKernel_eq_normalClosure hD' hD0' c' hc' δ'
  have hDJ : D (SurfaceGroupExtension.centre g) = 1 := by
    refine congrArg Subtype.val (?_ : κ (μ.symm (SurfaceGroupExtension.centre g)) = 1)
    rw [← hμ', MulEquiv.symm_apply_apply, hκ, puncturedDeck_eq_one_iff, hK]
    exact Subgroup.subset_normalClosure rfl
  have : (Subgroup.zpowers (SurfaceGroupExtension.centre g)).Normal := hh.2.1 ▸ inferInstance
  have hDker : D.ker ≤ Subgroup.zpowers (SurfaceGroupExtension.centre g) := fun w hw => by
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (μ.symm w)
    have h1 : κ (μ.symm w) = 1 := Subtype.ext hw
    rw [← hy, hκ, puncturedDeck_eq_one_iff, hK] at h1
    have h2 := Subgroup.normalClosure_le_normal (N := (Subgroup.zpowers
      (SurfaceGroupExtension.centre g)).comap (μ.toMonoidHom.comp (QuotientGroup.mk' _)))
      (singleton_subset_iff.2 (hμ' ▸ Subgroup.mem_zpowers _)) h1
    rwa [← μ.apply_symm_apply w, ← hy]
  have hDB : ∀ y, D (B y) = inflate j y := by
    refine DFunLike.congr_fun (PresentedGroup.ext fun o => ?_ : D.comp B = inflate j)
    rcases o with - | x
    · exact (congrArg D hBJ).trans (hDJ.trans hh.1.symm)
    · let L : Path UpperHalfPlane.I ((⟨j (PresentedGroup.of x), _, rfl⟩ : j.range) •
          UpperHalfPlane.I) :=
        { toFun := fun t => ⟨_, (hbp x).mem t⟩
          continuous_toFun := UpperHalfPlane.isEmbedding_coe.continuous_iff.2
            ((continuous_iff_continuousAt.2 fun t => ((hbp x).hasDerivAt t).continuousAt).comp
              continuous_subtype_val)
          source' := UpperHalfPlane.ext (basePath_zero _)
          target' := UpperHalfPlane.ext ((basePath_one (moebius_mem _ hI)).trans (by
            rw [← hj]
            exact moebius_coe _ UpperHalfPlane.I)) }
      have h1 := puncturedDeck_mk (hπ := hP.isQuotientCoveringMap) (e := ⟨UpperHalfPlane.I, hq⟩)
        (b x) L fun _ => rfl
      rw [← hκ, ← μ.symm_apply_apply (QuotientGroup.mk _), ← hτ] at h1
      exact (congrArg D (hB x)).trans ((congrArg Subtype.val h1).trans (hj x))
  have hbij := bijective_of_comp_eq hBJ hDB hDker (fun y (hy : inflate j y = 1) => by
    rw [← hh.2.1, Subgroup.mem_comap, hy]
    exact one_mem _) (by
      rintro _ ⟨w, rfl⟩
      rw [range_inflate]
      exact (κ (μ.symm w)).2)
  exact ⟨⟨MulEquiv.ofBijective B hbij, hBJ⟩, fun y => (hDB y).symm⟩

/-- In a marking that preserves the orientation, the deck transformations are a point of Teichmüller
space. -/
theorem exists_isTeichmullerPoint_puncturedDeck (hg : 2 ≤ g) {j : RelatorGroup g →* SL(2, ℝ)}
    (hp : IsProperCocompact j) (hh : IsTeichmullerPoint (inflate j))
    {S : BordismB.ClosedOrientedManifold 2} (hS : Surface.IsOfType S.carrier g 0 0)
    {P : ℂ → S.carrier} (hP : IsSmoothUniformisation S j.range P) {ζ : ℂ} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall ζ r ⊆ upperHalfPlaneSet)
    (hfar : ∀ γ x, ∀ t ∈ Icc (0 : ℝ) 1, r < dist (moebius (j γ)
      (basePath (moebius (markedGenerator (inflate j) x) Complex.I) t)) ζ)
    {q : ({P ζ}ᶜ : Set S.carrier)} (hq : P UpperHalfPlane.I = q)
    (μ : Surface.PuncturedExtension (P ζ) q ≃* SurfaceGroupExtension g)
    (hμ : MarkingPreservesOrientation S.orientation μ) :
    ∃ h : SurfaceGroupExtension g →* SL(2, ℝ), IsTeichmullerPoint h ∧ h.range = j.range ∧
      ∀ y, h y = puncturedDeck hP.isQuotientCoveringMap ⟨UpperHalfPlane.I, hq⟩ (μ.symm y) := by
  obtain ⟨α, hα⟩ := exists_centreAut_puncturedDeck hg hp hh hS hP hr hball hfar hq μ hμ
  refine ⟨_, Marking.isTeichmullerPoint_comp hh α⁻¹, ?_, fun y => ?_⟩
  · rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 (MulEquiv.surjective _),
      ← MonoidHom.range_eq_map, range_inflate]
  · exact (hα _).trans (congrArg (fun y => ((puncturedDeck hP.isQuotientCoveringMap
      ⟨UpperHalfPlane.I, hq⟩ (μ.symm y) : j.range) : SL(2, ℝ)))
        ((α : MulAut _).apply_symm_apply y))

end LaszloTransport
