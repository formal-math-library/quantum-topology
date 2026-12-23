/-
Smooth collars of the spheres of a sphere system and their behaviour under a cut.
-/
import Canon.Bridge.Proofs.KneserMilnor.Uniqueness.Caps
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Sphere
import Canon.Other.Proofs.Lemmas.Manifold.ProductFactorOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PointedSphere

/-!
# The spheres of a sphere system

In an oriented 3-manifold each sphere of a system given by a regular function is the middle of a
smooth collar on which the function has the sign of the height.  A cut of the system along a
meridian disc leaves all spheres but the one through the rim.

## Main results

* `HandleCalculus.exists_sphereChart_of_isSphereSystem`
* `HandleCalculus.connectedComponentIn_cut_eq`
-/

open Set Metric Filter Function Topology Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

/-- The unit sphere of space. -/
private abbrev S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] {h : N → ℝ}

/-- A sphere of a system in an oriented manifold has a smooth collar on which the function has
the sign of the height. -/
theorem exists_sphereChart_of_isSphereSystem (o : Canon.ManifoldOrientation (𝓡 3) N)
    (hh : KneserMilnor.IsSphereSystem h) {x : N} (hx : h x = 0) :
    ∃ c : S2 × ℝ → N, IsSphereChart c ∧ core c = connectedComponentIn {y | h y = 0} x ∧
      ∀ v t, (0 < h (c (v, t)) ↔ 0 < t) ∧ (h (c (v, t)) = 0 ↔ t = 0) := by
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨Φ, Y, δ, Ω, hc, hCΩ, -, hδ⟩ := Canon.exists_isFlowCollar (H := h) isOpen_univ
    hh.contMDiff.contMDiffOn hh.isCompact_zeros (subset_univ _) hh.regular fun y hy => hy
  obtain ⟨q⟩ := hh.nonempty_homeomorph_sphere x hx
  set C := connectedComponentIn {y | h y = 0} x
  have hmem : ∀ y : N, h y = 0 → y ∈ range hc.levelPoint := fun y hy =>
    hc.range_levelPoint.symm.subset ⟨hCΩ hy, hy⟩
  obtain ⟨y₀, hy₀⟩ := hmem x hx
  have : LocallyConnectedSpace hc.clock.Section :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  let U : TopologicalSpace.Opens hc.clock.Section :=
    ⟨connectedComponent y₀, isOpen_connectedComponent⟩
  have hlevel : ∀ y : hc.clock.Section, h (hc.levelPoint y) = 0 := hc.height_levelPoint
  have himg : hc.levelPoint '' (connectedComponent y₀) = C := by
    refine Subset.antisymm ((isPreconnected_connectedComponent.image _
      hc.isEmbedding_levelPoint.continuous.continuousOn).subset_connectedComponentIn
        ⟨y₀, mem_connectedComponent, hy₀⟩ (by
          rintro _ ⟨z, -, rfl⟩
          exact hlevel z)) fun z hz => ?_
    have hCr : C ⊆ range hc.levelPoint := fun w hw =>
      hmem w (connectedComponentIn_subset {y | h y = 0} x hw)
    have hpre : IsPreconnected (hc.levelPoint ⁻¹' C) := by
      rw [← hc.isEmbedding_levelPoint.isInducing.isPreconnected_image,
        image_preimage_eq_inter_range, inter_eq_left.2 hCr]
      exact isPreconnected_connectedComponentIn
    obtain ⟨w, rfl⟩ := hCr hz
    exact mem_image_of_mem _ (hpre.subset_connectedComponent
      (show y₀ ∈ hc.levelPoint ⁻¹' C by
        show hc.levelPoint y₀ ∈ C
        rw [hy₀]
        exact mem_connectedComponentIn hx) hz)
  have homeo : U ≃ₜ C :=
    (hc.isEmbedding_levelPoint.homeomorphImage (connectedComponent y₀)).trans
      (Homeomorph.setCongr himg)
  have : CompactSpace U := (homeo.trans q).symm.compactSpace
  have : SimplyConnectedSpace S2 := Canon.simplyConnectedSpace_sphere (by simp)
  have : SimplyConnectedSpace U :=
    (homeo.trans q).toHomotopyEquiv.simplyConnectedSpace
  have : T2Space U := inferInstance
  -- the orientation of the section
  have hbij : ∀ z, Bijective (Canon.differential ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) hc.collar z) := fun z =>
    Canon.bijective_differential (hc.isLocalDiffeomorph_collar z) (by simp)
  have hsub : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (Subtype.val : U → hc.clock.Section) :=
    U.isLocalDiffeomorph_val
  let c₀ : U × ℝ → N := fun p => hc.collar (p.1.1, p.2)
  have hc₀ : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c₀ := fun p =>
    IsLocalDiffeomorphAt.comp _ _
      ((hsub.prodMap (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph) p)
      (hc.isLocalDiffeomorph_collar _)
  obtain ⟨oU, -⟩ := Canon.ManifoldOrientation.exists_prod_eq Canon.ManifoldOrientation.real (0 : ℝ)
    (fun s t u => by rw [tangentCoordChange, tangentBundleCore_coordChange_model_space])
    (fun _ => rfl) (o.comap c₀ (hc₀.contMDiff.of_le (by simp))
      fun z => Canon.bijective_differential (hc₀ z) (by simp))
  let S : Canon.ClosedOrientedManifold 2 := { carrier := U, orientation := oU }
  have : SimplyConnectedSpace S.carrier := ‹SimplyConnectedSpace U›
  obtain ⟨D, -⟩ := S.exists_diffeomorph_sphere_of_simplyConnected
  let D' : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ U := D.symm
  have hzero : ∀ t : ℝ, Canon.collarHeight δ t = 0 ↔ t = 0 := fun t => by
    simp [Canon.collarHeight, hδ.ne', Real.pi_ne_zero]
  have hpos : ∀ t : ℝ, 0 < Canon.collarHeight δ t ↔ 0 < t := fun t => by
    have hk : 0 < δ * (2 / Real.pi) := by positivity
    rw [Canon.collarHeight, ← mul_assoc, mul_pos_iff_of_pos_left hk, Real.arctan_pos]
  refine ⟨fun p => c₀ (D' p.1, p.2), ⟨fun p => ?_, fun p p' hp => ?_⟩, ?_, fun v t => ?_⟩
  · exact IsLocalDiffeomorphAt.comp _ _
      ((D'.isLocalDiffeomorph.prodMap (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph) p)
      (hc₀ _)
  · obtain ⟨h1, h2⟩ := Prod.mk.inj (hc.injective_collar hp)
    exact Prod.ext (D'.injective (Subtype.ext h1)) h2
  · rw [← himg]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨v, rfl⟩
      exact ⟨(D' v).1, (D' v).2, (hc.collar_zero _).symm⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨D'.symm ⟨z, hz⟩, by simp [c₀, hc.collar_zero]⟩
  · show (0 < h (hc.collar _) ↔ _) ∧ (h (hc.collar _) = 0 ↔ _)
    rw [hc.height_collar]
    exact ⟨hpos t, hzero t⟩

variable {h₁ : N → ℝ} {e : OpenPartialHomeomorph (ℂ × ℝ) N} {τ : ℝ}

omit [SigmaCompactSpace N] in
/-- A sphere of a system which misses the rim of a cut stays a sphere of the cut system, and
misses the slab. -/
theorem connectedComponentIn_cut_eq (hh : KneserMilnor.IsSphereSystem h)
    (he : IsMeridianChart h e) (hc : IsHandleCut h e τ h₁) {x : N} (hx : h x = 0)
    (hne : connectedComponentIn {y | h y = 0} x ≠ connectedComponentIn {y | h y = 0} (e (1, 0))) :
    h₁ x = 0 ∧ connectedComponentIn {y | h₁ y = 0} x = connectedComponentIn {y | h y = 0} x ∧
      Disjoint (connectedComponentIn {y | h y = 0} x) (e '' slab τ) := by
  set C := connectedComponentIn {y | h y = 0} x
  have hCsub : C ⊆ {y | h y = 0} := connectedComponentIn_subset _ _
  have hd : Disjoint C (e '' slab τ) := disjoint_left.2 fun y hy => by
    rintro ⟨p, hp, rfl⟩
    exact hne ((connectedComponentIn_eq hy).trans
      (connectedComponentIn_eq (KneserMilnor.mem_sphere_of_mem_slab he hc hp (hCsub hy))).symm)
  have hC₁ : C ⊆ {y | h₁ y = 0} := fun y hy =>
    (hc.eq_zero_iff y (disjoint_left.1 hd hy)).2 (hCsub hy)
  have hxC : x ∈ C := mem_connectedComponentIn hx
  refine ⟨hC₁ hxC, Subset.antisymm ?_
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn hxC hC₁), hd⟩
  have hK : IsClosed (e '' slab τ) :=
    ((isCompact_slab τ).image_of_continuousOn (e.continuousOn.mono hc.slab_subset)).isClosed
  have hev : ∀ y ∈ C, ∀ᶠ z in 𝓝 y, h₁ z = 0 → z ∈ C := fun y hy => by
    filter_upwards [hh.eventually_mem_zeros (hCsub hy),
      hK.isOpen_compl.mem_nhds (disjoint_left.1 hd hy)] with z hz hz' hz0
    show z ∈ connectedComponentIn {y | h y = 0} x
    rw [connectedComponentIn_eq hy]
    exact hz ((hc.eq_zero_iff z hz').1 hz0)
  have hCc : IsClosed C := by
    refine isClosed_of_closure_subset fun z hz => ?_
    have hzero : h z = 0 :=
      closure_minimal hCsub (isClosed_eq hh.contMDiff.continuous continuous_const) hz
    show z ∈ connectedComponentIn {y | h y = 0} x
    exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure hxC) (closure_minimal hCsub
        (isClosed_eq hh.contMDiff.continuous continuous_const)) hz
  choose O hO hOo hOmem using fun y (hy : y ∈ C) => eventually_nhds_iff.1 (hev y hy)
  intro z hz
  by_contra hzC
  obtain ⟨w, hw1, hw2, hw3⟩ := isPreconnected_connectedComponentIn
    (⋃ y, ⋃ hy : y ∈ C, O y hy) Cᶜ (isOpen_iUnion fun y => isOpen_iUnion fun hy => hOo y hy)
    hCc.isOpen_compl
    (fun w _ => (em (w ∈ C)).imp (fun hw => mem_iUnion₂.2 ⟨w, hw, hOmem w hw⟩) id)
    ⟨x, mem_connectedComponentIn (F := {y | h₁ y = 0}) (hC₁ hxC),
      mem_iUnion₂.2 ⟨x, hxC, hOmem x hxC⟩⟩ ⟨z, hz, hzC⟩
  obtain ⟨y, hy, hwy⟩ := mem_iUnion₂.1 hw2
  exact hw3 (hO y hy w hwy (connectedComponentIn_subset {y | h₁ y = 0} x hw1))

end HandleCalculus
