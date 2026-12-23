import Canon.Bridge.Proofs.Slope.CableSurface.Input
import Canon.Bridge.Proofs.Slope.SurfaceRatio
import Canon.Bridge.Proofs.Sutured.NotTaut.Regions
import Canon.Bridge.Proofs.TuraevViro.CuspEuler
import Canon.Lemmas.SharedLemmasB.Proofs.BoundarySlopes
import Canon.Other.Proofs.Knot.SurfaceRatio
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.TubeExteriorCusped
import Canon.Other.Proofs.Lemmas.Manifold.SufficientlyLarge.Closed
import Canon.Other.Proofs.Lemmas.Manifold.Torus.TimesInterval
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerComponents
import Canon.Slope.StrongSlopeConjecture

/-!
# Surfaces of given slope and ratio

The strong slope conjecture asks for an essential surface of given slope `a / b` and given ratio
`χ(S) / (|∂S| b)` in the exterior of a knot. Officially the surface is incompressible and
boundary-incompressible, or its double is if it is one-sided, and `Canon.HasSurfaceOfSlopeAndRatio`
asks for injectivity on fundamental groups and for boundary incompressibility for arcs. An official
surface, or its double, without the components parallel to the boundary torus, is one of the second
kind, injective for all paths between boundary points, and such a surface is an official one.

## Main results

* `Published3.Links.hasJonesSurface_iff`
* `Published3.Links.hasSurfaceOfSlopeAndRatio_of_hasJonesSurface`
* `Published3.Links.hasSurfaceOfSlopeAndRatio_eulerSlopeRatio`
-/

noncomputable section

open Set Function Topology Metric
open scoped Manifold

namespace Published3.Links

open Canon (SolidTorus SphereThree IsTube knotExterior manifoldBoundary)

section Components

variable {M : Type*} [TopologicalSpace M] {S U : Set M}

/-- A union of components of a surface is open in it. -/
theorem isOpen_preimage_of_components (hS : Canon.IsTopologicalManifoldWithBoundary 2 S)
    (hU : ∀ x ∈ S, x ∈ U → connectedComponentIn S x ⊆ U) :
    IsOpen (Subtype.val ⁻¹' U : Set S) := by
  refine isOpen_iff_forall_mem_open.2 fun x hx => ?_
  have h := (hS.isOpenEmbedding_inclusion_component x.2).isOpen_range
  rw [range_inclusion] at h
  exact ⟨_, fun y hy => hU x x.2 hx hy, h, mem_connectedComponentIn x.2⟩

/-- A union of components of a boundary π₁-injective surface is boundary π₁-injective. -/
theorem isBoundaryPi1Injective_of_components (h : Canon.IsBoundaryPi1Injective S)
    (hS : Canon.IsTopologicalManifoldWithBoundary 2 S) (hUS : U ⊆ S)
    (hU : ∀ x ∈ U, connectedComponentIn S x ⊆ U) : Canon.IsBoundaryPi1Injective U := by
  have hι : IsOpenEmbedding (inclusion hUS) := ⟨.inclusion hUS, by
    rw [range_inclusion]
    exact isOpen_preimage_of_components hS fun x _ hx => hU x hx⟩
  have hb : ∀ y : U, y ∈ manifoldBoundary 2 U ↔ inclusion hUS y ∈ manifoldBoundary 2 S :=
    fun y => (Canon.mem_manifoldBoundary_iff_of_isOpenEmbedding hι y).symm
  intro a b ha hb' α hβ
  obtain ⟨γ, hγ, ⟨F⟩⟩ := h _ _ ((hb a).1 ha) ((hb b).1 hb') (α.map hι.continuous) hβ
  have hmem : ∀ q, (F q : M) ∈ U := fun q => by
    refine hU a a.2 ?_
    refine (isPreconnected_range (f := fun q => (F q : M))
      (continuous_subtype_val.comp F.continuous)).subset_connectedComponentIn
      ⟨(0, 0), ?_⟩ (range_subset_iff.2 fun q => (F q).2) ⟨q, rfl⟩
    simp
  let δ : Path a b :=
    { toFun := fun t => ⟨γ t, by simpa using hmem (1, t)⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (congrArg Subtype.val γ.source :)
      target' := Subtype.ext (congrArg Subtype.val γ.target :) }
  exact ⟨δ, fun t => (hb _).2 (hγ t), ⟨{
    toFun := fun q => ⟨F q, hmem q⟩
    continuous_toFun := (continuous_subtype_val.comp F.continuous).subtype_mk _
    map_zero_left := fun t => Subtype.ext (congrArg Subtype.val (F.apply_zero t) :)
    map_one_left := fun t => Subtype.ext (congrArg Subtype.val (F.apply_one t) :)
    prop' := fun t s hs => Subtype.ext (congrArg Subtype.val (F.prop' t s hs) :) }⟩⟩

end Components

/-- A component of a surface, as a subset of the surface, is the component in the space. -/
def componentHomeomorph {M : Type*} [TopologicalSpace M] {S : Set M} (x : S) :
    connectedComponent x ≃ₜ connectedComponentIn S (x : M) :=
  (IsEmbedding.subtypeVal.homeomorphImage (connectedComponent x)).trans
    (Homeomorph.setCongr (connectedComponentIn_eq_image x.2).symm)

/-- A compact connected surface without boundary which is parallel to the boundary torus of a tube
is a torus. -/
theorem nonempty_homeomorph_torus_of_isBoundaryParallel {τ : SolidTorus → SphereThree}
    (hτ : IsTube τ) {C : Set (knotExterior τ)} (hCc : IsCompact C) (hne : C.Nonempty)
    (hb : manifoldBoundary 2 C = ∅) (h : Canon.IsBoundaryParallel C) :
    Nonempty (C ≃ₜ Canon.Torus) := by
  obtain ⟨g, hg, -, hg1, -⟩ := h
  have hbe := Canon.StateSurface.isEmbedding_boundaryTorus hτ
  have hM := hτ.manifoldBoundary_knotExterior Canon.manifoldInterior_sphereThree
  have : CompactSpace C := isCompact_iff_compactSpace.1 hCc
  have : Nonempty C := hne.to_subtype
  have hk : ∀ x : C, ∃ t, hτ.isTubeFamily.boundaryTorus () t = g (x, 1) := fun x => by
    have := hg1 x
    rwa [hM] at this
  choose k hk using hk
  have hkc : Continuous k := hbe.continuous_iff.2 (by
    rw [show hτ.isTubeFamily.boundaryTorus () ∘ k = fun x => g (x, 1) from funext hk]
    exact hg.continuous.comp (by fun_prop))
  have hki : Injective k := fun x y hxy => congrArg Prod.fst (hg.injective (a₁ := (x, 1))
    (a₂ := (y, 1)) (by rw [← hk, ← hk, hxy]))
  have hko : IsOpenMap k := Canon.isOpenMap_of_injective_interior (n := 2)
    (fun x => (Canon.manifoldBoundary_eq_empty_iff.1 hb).symm ▸ mem_univ x)
    (fun t => Canon.manifoldInterior_torus.symm ▸ mem_univ t) hkc hki
  have hks : Surjective k := range_eq_univ.1
    (IsClopen.eq_univ ⟨(isCompact_range hkc).isClosed, hko.isOpen_range⟩ (range_nonempty k))
  exact ⟨(Equiv.ofBijective k ⟨hki, hks⟩).toHomeomorphOfContinuousOpen hkc hko⟩

/-- A two-sided injective surface in the exterior of a tube, without spheres and with boundary
circles of one slope, has this boundary slope once its boundary-parallel closed components, which
are tori, are left out. -/
theorem exists_hasBoundarySlope_of_isTwoSided {τ : SolidTorus → SphereThree} (hτ : IsTube τ)
    {D : Set (knotExterior τ)} {r : OnePoint ℚ} (hD : Canon.IsProperlyEmbeddedSurface D)
    (h2 : Canon.IsTwoSided D) (hi : Canon.IsPi1Injective D) (hb : Canon.IsBoundaryPi1Injective D)
    (hne : (hτ.isTubeFamily.boundaryTorus () ⁻¹' D).Nonempty)
    (hrep : ∀ a ∈ hτ.isTubeFamily.boundaryTorus () ⁻¹' D, (Canon.Slope.ofRat r).IsRepresentedBy
      (connectedComponentIn (hτ.isTubeFamily.boundaryTorus () ⁻¹' D) a))
    (hsph : ∀ y : D, IsEmpty
      (connectedComponent y ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    {χ : ℤ} (hχ : Canon.HasEulerChar D χ) :
    ∃ S, Canon.IsBoundaryPi1Injective S ∧ Canon.HasBoundarySlope hτ S (Canon.Slope.ofRat r) ∧
      Canon.HasEulerChar S χ ∧
      hτ.isTubeFamily.boundaryTorus () ⁻¹' S = hτ.isTubeFamily.boundaryTorus () ⁻¹' D := by
  have := hτ.compactSpace_knotExterior
  set b := hτ.isTubeFamily.boundaryTorus ()
  have hbe : IsEmbedding b := Canon.StateSurface.isEmbedding_boundaryTorus hτ
  have hM : manifoldBoundary 3 (knotExterior τ) = range b :=
    hτ.manifoldBoundary_knotExterior Canon.manifoldInterior_sphereThree
  have hDs := hD.isSurface
  let S : Set (knotExterior τ) := {x ∈ D | Canon.IsBoundaryParallel (connectedComponentIn D x) →
    (b ⁻¹' connectedComponentIn D x).Nonempty}
  have hSD : S ⊆ D := fun x hx => hx.1
  have hcomp : ∀ x ∈ D, ∀ y ∈ connectedComponentIn D x,
      connectedComponentIn D y = connectedComponentIn D x := fun x _ y hy =>
    (connectedComponentIn_eq hy).symm
  have hS : ∀ x ∈ S, connectedComponentIn D x ⊆ S := fun x hx y hy =>
    ⟨connectedComponentIn_subset D x hy, by rw [hcomp x hx.1 y hy]; exact hx.2⟩
  have hR : ∀ x ∈ D, x ∈ Sᶜ → connectedComponentIn D x ⊆ Sᶜ := fun x hx hxS y hy hyS =>
    hxS (hS y hyS (connectedComponentIn_eq hy ▸ mem_connectedComponentIn hx))
  have ho : IsOpen (Subtype.val ⁻¹' S : Set D) :=
    isOpen_preimage_of_components hDs fun x _ hx => hS x hx
  have ho' : IsOpen (Subtype.val ⁻¹' Sᶜ : Set D) := isOpen_preimage_of_components hDs hR
  -- parts of the surface made of components
  have hflat : ∀ T ⊆ D, IsOpen (Subtype.val ⁻¹' T : Set D) → ∀ p ∈ T,
      ∃ e : OpenPartialHomeomorph (knotExterior τ) (EuclideanHalfSpace 3),
        p ∈ e.source ∧ ∀ x ∈ e.source, x ∈ T ↔ (e x).1 2 = 0 := fun T hT hTo p hp => by
    obtain ⟨e, hpe, he⟩ := Canon.exists_halfSpaceChart_of_charts
      (hD.isProperSubmanifold.exists_middleLevelChart (hT hp))
    obtain ⟨U, hU, hUT⟩ := isOpen_induced_iff.1 hTo
    have hiff : ∀ z ∈ D, z ∈ U ↔ z ∈ T := fun z hz => Set.ext_iff.1 hUT ⟨z, hz⟩
    refine ⟨e.restrOpen U hU, ⟨hpe, (hiff p (hT hp)).2 hp⟩, fun z hz => ?_⟩
    show z ∈ T ↔ (e z).1 2 = 0
    rw [← he z hz.1]
    exact ⟨fun h => hT h, fun h => (hiff z h).1 hz.2⟩
  have hslope : ∀ T ⊆ D, (∀ x ∈ T, connectedComponentIn D x ⊆ T) → ∀ a ∈ b ⁻¹' T,
      (Canon.Slope.ofRat r).IsRepresentedBy (connectedComponentIn (b ⁻¹' T) a) :=
    fun T hT hTc a ha => by
    have haD : a ∈ b ⁻¹' D := hT ha
    have hsub : connectedComponentIn (b ⁻¹' D) a ⊆ b ⁻¹' T := fun t ht => hTc _ ha
      ((isPreconnected_connectedComponentIn.image b hbe.continuous.continuousOn)
        |>.subset_connectedComponentIn (mem_image_of_mem b (mem_connectedComponentIn haD))
          (image_subset_iff.2 (connectedComponentIn_subset _ _)) (mem_image_of_mem b ht))
    rw [(connectedComponentIn_mono a (preimage_mono hT)).antisymm
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn haD) hsub)]
    exact hrep a haD
  have hcl : IsClosed S := by
    obtain ⟨U, hU, hUS⟩ := isOpen_induced_iff.1 ho'
    have : S = D ∩ Uᶜ := by
      ext x
      exact ⟨fun hx => ⟨hx.1, fun hxU => (Set.ext_iff.1 hUS ⟨x, hx.1⟩).1 hxU hx⟩, fun hx =>
        not_not.1 fun hxS => hx.2 ((Set.ext_iff.1 hUS ⟨x, hx.1⟩).2 hxS)⟩
    rw [this]
    exact hD.isClosed.inter hU.isClosed_compl
  have hSs : Canon.IsTopologicalManifoldWithBoundary 2 S :=
    hDs.of_isOpenEmbedding ⟨.inclusion hSD, by rwa [range_inclusion]⟩
  have hP := (h2.of_isOpen_preimage hSD ho).isProperlyEmbeddedSurface hcl hSs
  have hbS := isBoundaryPi1Injective_of_components hb hDs hSD hS
  have hpre : b ⁻¹' S = b ⁻¹' D :=
    Subset.antisymm (preimage_mono hSD) fun t ht => ⟨ht, fun _ => ⟨t, mem_connectedComponentIn ht⟩⟩
  have hcS : ∀ x ∈ S, connectedComponentIn S x = connectedComponentIn D x := fun x hx =>
    (connectedComponentIn_mono x hSD).antisymm
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hx.1) (hS x hx))
  -- the components, with boundary or without
  have hXp : ∀ x ∈ D, Canon.IsProperlyEmbeddedSurface (connectedComponentIn D x) := fun x hx =>
    h2.isProperlyEmbeddedSurface_connectedComponentIn hDs hD.isClosed hx
  have hess : ∀ x ∈ S, (b ⁻¹' connectedComponentIn D x).Nonempty →
      Canon.IsEssentialSurface (connectedComponentIn D x) := fun x hx hn => by
    have hsub := connectedComponentIn_subset D x
    have hopen := (hDs.isOpenEmbedding_inclusion_component hx.1).isOpen_range
    rw [range_inclusion] at hopen
    exact (Canon.HasBoundarySlope.of_isPi1Injective hτ (hXp x hx.1)
      (isConnected_connectedComponentIn_iff.2 hx.1) (hi.connectedComponentIn x)
      (hb.connectedComponentIn hDs hx.1) hn
      (hslope _ hsub fun y hy => (hcomp x hx.1 y hy).subset)
      (hflat _ hsub hopen)).isEssentialSurface
  have hself : ∀ x ∈ S, connectedComponentIn (connectedComponentIn D x) x =
      connectedComponentIn D x := fun x hx =>
    isPreconnected_connectedComponentIn.connectedComponentIn (mem_connectedComponentIn hx.1)
  have hdisc : ∀ x ∈ S, Nonempty
      (connectedComponentIn D x ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) →
      (b ⁻¹' connectedComponentIn D x).Nonempty := by
    rintro x hx ⟨g⟩
    let q : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    have hq : g.symm q ∈ manifoldBoundary 2 (connectedComponentIn D x) :=
      (Canon.OpenPartialHomeomorph.mem_manifoldBoundary_iff g.symm.toOpenPartialHomeomorph
        (mem_univ q)).1 (Canon.mem_manifoldBoundary_closedBall_iff.2 (by simp [q]))
    obtain ⟨-, t, ht⟩ := ((hXp x hx.1).boundary_eq.trans (by rw [hM])).subset
      (mem_image_of_mem Subtype.val hq)
    exact ⟨t, by rw [mem_preimage, ht]; exact (g.symm q).2⟩
  have hes : Canon.IsEssentialSurface S := by
    refine ⟨hP, ?_, hi.of_components_subset hSD hS, hbS.isBoundaryIncompressible hP,
      fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨t, ht⟩ := hne
      exact ⟨b t, hpre.superset ht⟩
    · rw [hcS x hx]
      exact (h2.connectedComponentIn hDs hx.1).isEmpty_homeomorph_projectivePlane
        (hXp x hx.1).isSurface hτ.isOrientableManifold_knotExterior
    · rw [hcS x hx]
      rintro ⟨g⟩
      exact ((hsph ⟨x, hx.1⟩).false ((componentHomeomorph (⟨x, hx.1⟩ : D)).trans g)).elim
    · rw [hcS x hx]
      intro hg
      have h := (hess x hx (hdisc x hx hg)).disc_not_boundsBall x (mem_connectedComponentIn hx.1)
      rw [hself x hx] at h
      exact h hg
    · rw [hcS x hx]
      intro h1 h3 hpar
      have h := (hess x hx (hx.2 hpar)).not_boundaryParallel x (mem_connectedComponentIn hx.1)
      rw [hself x hx] at h
      exact h h1 h3 hpar
  refine ⟨S, hbS, ⟨hes, hpre ▸ hne, hslope S hSD hS, hflat S hSD ho⟩, ?_, hpre⟩
  -- the components left out are tori
  have hcompl : (Subtype.val ⁻¹' S : Set D)ᶜ = Subtype.val ⁻¹' Sᶜ := rfl
  obtain ⟨χ', hχ'⟩ := Sutured.NotTaut.exists_hasEulerChar_of_isClopen hSD
    ⟨⟨hcompl ▸ ho'⟩, ho⟩ hχ
  have h0 : Canon.HasEulerChar ↥(Subtype.val ⁻¹' Sᶜ : Set D) 0 := by
    have : CompactSpace D := isCompact_iff_compactSpace.1 hD.isClosed.isCompact
    set R : Set D := Subtype.val ⁻¹' Sᶜ
    have hRc : IsClopen R := ⟨hcompl ▸ ho.isClosed_compl, ho'⟩
    have : CompactSpace R := isCompact_iff_compactSpace.1 hRc.1.isCompact
    have := (hDs.of_isOpenEmbedding ho'.isOpenEmbedding_subtypeVal).finite_connectedComponents
    have h := Canon.hasEulerChar_of_components
      ((finite_range fun c : ConnectedComponents R => ConnectedComponents.mk ⁻¹' {c}).subset
        (range_subset_iff.2 fun x => ⟨x, connectedComponents_preimage_singleton⟩)) (fun _ => 0)
      fun x => by
        have hx : connectedComponentIn R x.1 = connectedComponent x.1 :=
          ((connectedComponentIn_mono x.1 (subset_univ R)).trans
            (connectedComponentIn_univ _).subset).antisymm
            (isPreconnected_connectedComponent.subset_connectedComponentIn mem_connectedComponent
              (hRc.connectedComponent_subset x.2))
        have hxS : ¬ (Canon.IsBoundaryParallel (connectedComponentIn D x.1.1) →
          (b ⁻¹' connectedComponentIn D x.1.1).Nonempty) := fun h => x.2 ⟨x.1.2, h⟩
        rw [Classical.not_imp, not_nonempty_iff_eq_empty] at hxS
        obtain ⟨φ⟩ := nonempty_homeomorph_torus_of_isBoundaryParallel hτ
          (hXp _ x.1.2).isClosed.isCompact ⟨_, mem_connectedComponentIn x.1.2⟩ (by
            refine (image_eq_empty (f := Subtype.val)).1 ?_
            rw [(hXp _ x.1.2).boundary_eq, hM, ← image_preimage_eq_inter_range, hxS.2,
              image_empty]) hxS.1
        exact Canon.hasEulerChar_circle_prod_circle.of_homeomorph
          (((componentHomeomorph x).trans (Homeomorph.setCongr hx)).trans
            ((componentHomeomorph x.1).trans φ)).symm
    simpa using h
  have hS' : Canon.HasEulerChar ↥(Subtype.val ⁻¹' S : Set D) χ' :=
    hχ'.of_homeomorph ((IsEmbedding.inclusion hSD).toHomeomorph.trans
      (Homeomorph.setCongr (range_inclusion hSD)))
  have := (hS'.of_disjoint ho ho' (union_compl_self _) disjoint_compl_right h0).unique hχ
  rwa [← this, add_zero]

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {r x : ℚ}

/-- **The surfaces of given slope and ratio agree**: a knot has an official surface of slope `r`
and ratio `x` when the exterior of a topological tube has one that is injective on fundamental
groups and for all paths between boundary points. -/
theorem hasJonesSurface_iff : Knot.HasJonesSurface K r x ↔
    (r : OnePoint ℚ) ∈ Canon.slopesInPreferredTubes K.carrier fun hτ s =>
      ∃ S, Canon.IsBoundaryPi1Injective S ∧ Canon.HasBoundarySlope hτ S s ∧
        Canon.surfaceRatio hτ S r = x := by
  constructor
  · rintro ⟨T, S, -, -, ⟨hd, hco, hess, -, h0, hor, -, hcurves⟩, hsph, rfl⟩
    obtain ⟨D, hD, h2, hinj, hb, hne, hrep, hsphD, χ, hχ, hratio⟩ :=
      T.exists_twoSided_injective hess (Int.isCoprime_iff_gcd_eq_one.2 hco) hd.ne' hcurves
        (r := r) (by rw [Int.cast_natCast, Rat.num_div_den])
    obtain ⟨ho, hF, hcore⟩ := T.isPreferred_solidTorus h0 hor
    obtain ⟨S', hbS, hS', hχS, hpre⟩ := exists_hasBoundarySlope_of_isTwoSided
      T.isTube_solidTorus hD h2 hinj hb hne hrep (hsphD hsph) hχ
    refine ⟨T.solidTorus, T.isTube_solidTorus, ho, hF, hcore, S', hbS, hS', ?_⟩
    rw [Canon.surfaceRatio, hχS.eulerCharacteristic_eq, Canon.numBoundaryCircles, hpre]
    exact hratio
  · rintro ⟨τ, hτ, ho, hF, hK, S, hb, h, rfl⟩
    have hpq := Rat.isCoprime_num_den r
    have hd : (0 : ℤ) < r.den := by exact_mod_cast r.den_pos
    rw [show (r : OnePoint ℚ) = ((r.num / (r.den : ℤ) : ℚ) : OnePoint ℚ) by
      rw [Int.cast_natCast, Rat.num_div_den], Canon.ofRat_div_eq_ofCoprime hpq hd.ne'] at h
    obtain ⟨T, hT0, hT, s, e, hs, he⟩ := Knot.Tube.exists_exteriorHomeomorph_preferred hτ ho hF hK
    have hM : TopManifold.IsTopologicalManifold 3 ↥T.exterior := T.isTopologicalManifold_exterior
    have : CompactSpace ↥T.exterior := isCompact_iff_compactSpace.1 T.isClosed_exterior.isCompact
    have : CompactSpace (knotExterior τ) := e.symm.compactSpace
    have hess : Manifold3.IsEssentialSurface (e '' S) :=
      (Manifold3.IsEssentialSurface.of_other (hM.of_homeomorph e.symm) h.isEssentialSurface hb
        h.isLocallyFlat).image e
    have hsph := h.isEssentialSurface.isEmpty_component_homeomorph_sphere hτ e hess
    refine ⟨T, e '' S, hT0, hT, ⟨hd, Int.isCoprime_iff_gcd_eq_one.1 hpq, hess, hsph, hT0, hT,
      hess.1, T.hasSlopeCurves_image hτ hs e he h.meets_torus h.isRepresentedBy⟩, hsph, ?_⟩
    rw [eulerSlopeRatio, Canon.eulerCharacteristic_image_homeomorph,
      h.isEssentialSurface.numBoundaryComponents_image hτ e hess, Canon.surfaceRatio,
      Int.cast_natCast]

/-- An official surface of slope `r` and ratio `x` gives one that is injective on fundamental groups
and boundary incompressible for arcs. -/
theorem hasSurfaceOfSlopeAndRatio_of_hasJonesSurface (h : Knot.HasJonesSurface K r x) :
    Canon.HasSurfaceOfSlopeAndRatio K.carrier r x := by
  obtain ⟨τ, hτ, ho, hF, hK, S, -, hS⟩ := hasJonesSurface_iff.1 h
  exact ⟨τ, hτ, ho, hF, hK, S, hS⟩

/-- An official essential surface `S` of slope `r = a / b` has the slope `r` and the ratio
`χ(S) / (|∂S| b)` in the sense of the proofs too. -/
theorem hasSurfaceOfSlopeAndRatio_eulerSlopeRatio {T : Knot.Tube K} {S : Set ↥T.exterior}
    (h : IsEssentialSurfaceOfSlope T S r.num r.den) :
    Canon.HasSurfaceOfSlopeAndRatio K.carrier r (eulerSlopeRatio S r.den) :=
  hasSurfaceOfSlopeAndRatio_of_hasJonesSurface
    ⟨T, S, h.2.2.2.2.1, h.2.2.2.2.2.1, h, h.2.2.2.1, rfl⟩

end Published3.Links
