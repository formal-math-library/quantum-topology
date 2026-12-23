import Canon.Bridge.Proofs.KneserMilnor.TopGlue
import Canon.Bridge.Proofs.KneserMilnor.TopSigns
import Canon.Bridge.Proofs.KneserMilnor.Uniqueness.Family
import Canon.Lemmas.Links2.HakenStage.ThickTorus
import Canon.Lemmas.Links2.Proofs.KneserMilnor.SphereSystem
import Canon.Lemmas.Links2.SphereSystem.Capping
import Canon.Lemmas.TopManifold.Closed

/-!
# Decompositions by spheres and adequate sphere systems

The proofs about connected sums cut an oriented 3-manifold along finitely many bicollared spheres,
and ask that every piece is a 3-sphere or an irreducible oriented manifold, with finitely many
points removed.  For a manifold without boundary these are the adequate sphere systems.

## Main results

* `Published2.Links.KneserMilnor.isBicollared_iff`,
  `Published2.Links.KneserMilnor.isSphereFamily_iff`: the spheres and the families of spheres are
  the embedded spheres and the sphere systems.
* `Published2.Links.KneserMilnor.isAdequate_iff`: the adequate sphere systems are the decompositions
  of the manifolds without boundary.
-/

open AlgebraicTopology Function Set Topology TopManifold

universe u

namespace Published2.Links.KneserMilnor

open _root_.KneserMilnor

/-- **Bicollared spheres.** A subset of a Hausdorff space is a bicollared sphere in the sense of the
proofs exactly when it is an embedded sphere. -/
theorem isBicollared_iff {X : Type u} [TopologicalSpace X] [T2Space X] {S : Set X} :
    KneserMilnor.IsBicollared S ↔ SphereSystem.IsEmbeddedSphere S := by
  refine ⟨fun h => ⟨?_, h⟩, And.right⟩
  obtain ⟨c, hc, rfl⟩ := h
  exact (isCompact_range (hc.continuous.comp (continuous_id.prodMk continuous_const))).isClosed

/-- **Families of spheres.** The families of spheres of the proofs are the sphere systems. -/
theorem isSphereFamily_iff {X : Type u} [TopologicalSpace X] [T2Space X] {F : Set (Set X)} :
    IsSphereFamily F ↔ SphereSystem.IsSphereSystem F :=
  ⟨fun h => ⟨h.finite, fun S hS => isBicollared_iff.1 (h.isBicollared S hS), h.pairwiseDisjoint⟩,
    fun h => ⟨h.finite, h.disjoint, fun S hS => isBicollared_iff.2 (h.isEmbeddedSphere S hS)⟩⟩

/-- A family of generators of the local homology of a 3-manifold extends over finitely many
points. -/
theorem exists_isFamilyOn_of_finite {N : Type u} [TopologicalSpace N] [T2Space N] [RegularSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {F : Set N} (hF : F.Finite) {μ : ClassFamily 3 N}
    (hμ : IsFamilyOn μ Fᶜ) : ∃ ν : ClassFamily 3 N, IsFamilyOn ν univ ∧ ∀ x ∈ Fᶜ, ν x = μ x := by
  classical
  have key : ∀ z : F, ∃ (κ : Space3.{u} → N) (σ : ClassFamily 3 Space3.{u}) (ν : ClassFamily 3 N),
      IsOpenEmbedding κ ∧ IsFamilyOn σ univ ∧ κ ⟨0⟩ = z ∧ (∀ x ≠ ⟨0⟩, κ x ∉ F) ∧
        (∀ x, Carries σ ν κ x) ∧ ∀ x ≠ ⟨0⟩, Carries σ μ κ x := by
    rintro ⟨z, hz⟩
    obtain ⟨ψ, hψ, hψ0, hψF⟩ := SphereSystem.exists_isOpenEmbedding z
      (U := (F \ {z})ᶜ) ((hF.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp))
    have hκ : IsOpenEmbedding (ψ ∘ ULift.down : Space3.{u} → N) :=
      hψ.comp Homeomorph.ulift.isOpenEmbedding
    have h0 : ∀ x : Space3.{u}, x ≠ ⟨0⟩ → (ψ ∘ ULift.down) x ∉ F := fun x hx hxF =>
      hψF ⟨x.down, rfl⟩ ⟨hxF, fun h => hx (ULift.ext _ _ (hψ.injective (h.trans hψ0.symm)))⟩
    have hV : IsOpen (ULift.down ⁻¹' ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) : Set Space3.{u}) :=
      isOpen_compl_singleton.preimage continuous_uliftDown
    have hne : ∀ x : Space3.{u}, x ≠ ⟨0⟩ →
        x ∈ ULift.down ⁻¹' ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) :=
      fun x hx h => hx (ULift.ext _ _ h)
    obtain ⟨σ, hσ, hσμ⟩ : ∃ σ : ClassFamily 3 Space3.{u}, IsFamilyOn σ univ ∧
        ∀ x ≠ ⟨0⟩, Carries σ μ (ψ ∘ ULift.down) x := by
      rcases carries_or_carries_neg (isFamilyOn_stdClass_of_isOpen hV) hμ
        (isPreconnected_compl_point 0) (hκ.comp hV.isOpenEmbedding_subtypeVal)
        (fun x hx => h0 x fun h => hx (congrArg ULift.down h)) with h | h
      · exact ⟨_, isFamilyOn_stdClass, fun x hx => h x (hne x hx)⟩
      · refine ⟨_, isFamilyOn_stdClass.neg, fun x hx => ?_⟩
        have := (h x (hne x hx)).neg
        rwa [neg_neg] at this
    obtain ⟨ν, hν⟩ := exists_carries isOpen_univ (hκ.comp isOpen_univ.isOpenEmbedding_subtypeVal) σ
    exact ⟨_, σ, ν, hκ, hσ, hψ0, h0, fun x => hν x (mem_univ x), hσμ⟩
  choose κ σ ν hκ hσ h0 hκF hν hμκ using key
  let ρ : ClassFamily 3 N := fun z => if h : z ∈ F then ν ⟨z, h⟩ z else μ z
  have hρ : ∀ z ∈ Fᶜ, ρ z = μ z := fun z hz => dif_neg hz
  have hνρ : ∀ (z : F) (w : N), w = z → ν z w = ρ w := by
    rintro z _ rfl
    simp only [ρ, z.2, dif_pos]
  have hκρ : ∀ z x, Carries (σ z) ρ (κ z) x := fun z x => by
    by_cases hx : x = ⟨0⟩
    · exact (hν z x).congr_target (hνρ z _ (hx ▸ h0 z))
    · exact (hμκ z x hx).congr_target (hρ _ (hκF z x hx)).symm
  refine ⟨ρ, IsFamilyOn.of_local fun z _ => ?_, hρ⟩
  by_cases hz : z ∈ F
  · refine ⟨_, ?_, subset_univ _, (hσ ⟨z, hz⟩).image
      ((hκ ⟨z, hz⟩).comp isOpen_univ.isOpenEmbedding_subtypeVal) fun x _ => hκρ ⟨z, hz⟩ x⟩
    exact ⟨⟨0⟩, mem_univ _, h0 ⟨z, hz⟩⟩
  · obtain ⟨hO, hch, ω, hc, hgen, hω⟩ := hμ
    exact ⟨_, hz, subset_univ _, hO, hch, ω, hc, hgen, fun p => (hω p).trans (hρ p p.2).symm⟩

/-- A space with only finitely many boundary points, as a 3-manifold, has none: the boundary is a
surface. -/
theorem boundary_eq_empty_of_finite {Y : Type*} [TopologicalSpace Y] (h : (boundary 3 Y).Finite) :
    boundary 3 Y = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro y hy
  have := h.to_subtype
  obtain ⟨Ψ, hΨ⟩ := exists_chart_boundary (n := 2) (⟨y, hy⟩ : boundary 3 Y)
  exact infinite_of_mem_nhds (Ψ ⟨y, hy⟩) (Ψ.open_target.mem_nhds (Ψ.map_source hΨ))
    (Ψ.image_source_eq_target ▸ (toFinite Ψ.source).image Ψ)

/-- A piece of an oriented 3-manifold that is a closed 3-manifold with finitely many points removed
misses the boundary, and it is capped by the closed manifold with some orientation. -/
theorem exists_capsTo {M : OrientedManifold.{u} 3} {P : Set M.carrier} (hP : IsOpen P)
    (hPn : P.Nonempty) {N : Type u} [TopologicalSpace N] (h : SphereSystem.IsPunctured N P) :
    P ⊆ manifoldInterior 3 M.carrier ∧
      ∃ (hN : IsTopologicalManifold 3 N) (o : Orientation 3 N), CapsTo P ⟨N, hN, o⟩ := by
  obtain ⟨hNc, F, hF, ⟨g⟩⟩ := h
  have hM := M.isTopologicalManifold
  have := hM.t2Space
  have := regularSpace_of_manifold hM
  obtain ⟨hN, _, hNb⟩ := isClosedManifold_iff_isTopologicalManifold.1 hNc
  have := hN.t2Space
  let _ := hNc.chartedSpace
  have hNi : ∀ x, x ∈ manifoldInterior 3 N := fun x => mem_manifoldInterior_iff.2
    (hNb ▸ notMem_empty x)
  let e : M.carrier → N :=
    extend Subtype.val (fun x => (g x : N)) fun _ => g ⟨hPn.some, hPn.some_mem⟩
  have hg : IsOpenEmbedding fun x => (g x : N) :=
    hF.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal.comp g.isOpenEmbedding
  have he : IsOpenEmbedding (P.domRestrict e) := isOpenEmbedding_domRestrict_extend hg _
  have hr : e '' P = Fᶜ := by
    have hge : ∀ x : P, e x = g x := Subtype.val_injective.extend_apply _ _
    rw [← range_domRestrict, show P.domRestrict e = Subtype.val ∘ g from funext hge, range_comp,
      g.range_coe, image_univ, Subtype.range_coe]
  have hPi : P ⊆ manifoldInterior 3 M.carrier := fun x hx =>
    (mem_manifoldInterior_iff_of_embedding hP he hx).1 (hNi _)
  obtain ⟨ν, hν⟩ := exists_carries hP he (localClass M.orientation)
  obtain ⟨ν', hν', hνν'⟩ := exists_isFamilyOn_of_finite hF
    (hr ▸ ((isFamilyOn_localClass M.orientation hM).mono hP hPi).image he hν)
  obtain ⟨o, ho⟩ := exists_orientation hN (eq_univ_of_forall hNi ▸ hν')
  refine ⟨hPi, hN, o, ‹_›, e, ⟨he, ?_⟩, (preservesOn_iff hM hN hP he).2 fun x hx _ =>
    (hν x hx).congr_target ?_⟩
  · rwa [hr, compl_compl]
  · rw [ho _ (hNi _), hνν' _ (hr ▸ mem_image_of_mem e hx)]

/-- A piece that is embedded with finite complement in a closed 3-manifold is this manifold with
finitely many points removed. -/
theorem isPunctured_of_isPuncturing {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (hY : IsClosedManifold 3 Y) {P : Set X} {e : X → Y} (h : IsPuncturing P e) :
    SphereSystem.IsPunctured Y P :=
  ⟨hY, _, h.2, ⟨h.1.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (by rw [range_domRestrict, compl_compl]))⟩⟩

/-- **Decompositions.** A collection of subsets of an oriented 3-manifold, possibly with boundary,
is an adequate sphere system exactly when it is a decomposition in the sense of the proofs and the
manifold has no boundary. -/
theorem isAdequate_iff {M : OrientedManifold.{u} 3} {F : Set (Set M.carrier)} :
    SphereSystem.IsAdequate F ↔ IsDecomposition F ∧ boundary 3 M.carrier = ∅ := by
  have hM := M.isTopologicalManifold
  have := hM.t2Space
  have := hM.locallyPathConnectedSpace
  constructor
  · rintro ⟨hF, h⟩
    have hF' := isSphereFamily_iff.2 hF
    have key : ∀ x ∈ cut F, connectedComponentIn (cut F) x ⊆ manifoldInterior 3 M.carrier ∧
        IsGoodPiece (connectedComponentIn (cut F) x) := fun x hx => by
      obtain ⟨N, _, hNi, hN⟩ := h x hx
      obtain ⟨hi, hN', o, ho⟩ := exists_capsTo hF'.isOpen_cut.connectedComponentIn
        ⟨x, mem_connectedComponentIn hx⟩ hN
      exact ⟨hi, .inr ⟨_, ho, hNi⟩⟩
    refine ⟨⟨hF', ?_⟩, eq_empty_iff_forall_notMem.2 fun x hx => ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact (key x hx).2
    · by_cases hxF : x ∈ ⋃₀ F
      · obtain ⟨S, hS, hxS⟩ := hxF
        obtain ⟨-, c, hc, rfl⟩ := hF.isEmbeddedSphere S hS
        obtain ⟨y, rfl⟩ := hxS
        exact (HakenStage.boundary_sphere_prod_real ▸ notMem_empty _)
          ((mem_boundary_iff_of_isOpenEmbedding hc (y, 0)).1 hx)
      · exact mem_manifoldInterior_iff.1 ((key x hxF).1 (mem_connectedComponentIn hxF)) hx
  · rintro ⟨⟨hF, h⟩, hb⟩
    refine ⟨isSphereFamily_iff.1 hF, fun x hx => ?_⟩
    have hP : IsOpen (connectedComponentIn (cut F) x) := hF.isOpen_cut.connectedComponentIn
    rcases h _ ⟨x, hx, rfl⟩ with ⟨e, he⟩ | ⟨Y, ⟨hYc, e, he, -⟩, hYi⟩
    · refine ⟨_, _, fun c hc => ?_, isPunctured_of_isPuncturing
        ((isClosedManifold_sphere 3).of_homeomorph Homeomorph.ulift.{u}.symm)
        (e := Homeomorph.ulift.{u}.symm ∘ e)
          ⟨Homeomorph.ulift.symm.isOpenEmbedding.comp he.1, ?_⟩⟩
      · exact Manifold3.exists_ball_of_bicollar_of_isOpenEmbedding
          (fun _ h => Manifold3.exists_ball_of_bicollar_sphere h) (fun _ _ =>
            ⟨_, Homeomorph.ulift.{u}.symm.isOpenEmbedding, by simp⟩) c hc
      · rw [image_comp, ← Homeomorph.ulift.symm.image_compl]
        exact he.2.image _
    · have hY := Y.isTopologicalManifold
      have := hY.t2Space
      have hYb : boundary 3 Y.carrier = ∅ := boundary_eq_empty_of_finite (he.2.subset
        fun y hy ⟨z, hz, hzy⟩ => mem_manifoldInterior_iff.1
          ((mem_manifoldInterior_iff_of_embedding hP he.1 hz).2
            (mem_manifoldInterior_iff.2 (hb ▸ notMem_empty z))) (hzy ▸ hy))
      exact ⟨Y.carrier, _, hYi, isPunctured_of_isPuncturing
        (isClosedManifold_iff_isTopologicalManifold.2 ⟨hY, hYc, hYb⟩) he⟩

end Published2.Links.KneserMilnor
