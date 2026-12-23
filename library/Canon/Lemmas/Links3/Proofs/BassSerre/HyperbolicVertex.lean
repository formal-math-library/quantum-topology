/-
The hyperbolic vertices of the tree of a torus decomposition.
-/
import Canon.Lemmas.Links3.Proofs.Hyperbolic.LatticeGroup
import Canon.Lemmas.Links3.Proofs.Hyperbolic.ParabolicPoint
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Kinds
import Canon.Manifold3.TorusDecomposition.Proofs.Position.Thick
import Canon.Published3.BassSerre.HyperbolicVertex

/-!
# Hyperbolic vertices

In the proofs the group of a hyperbolic vertex is a lattice in the isometries of hyperbolic space,
each edge at the vertex has a boundary point that is the only one fixed by some element, and every
free abelian subgroup of rank two fixes an edge.  When the group acts by automorphisms of the tree,
these are the official hyperbolic vertices: the edges are the parabolic fixed points.

## Main result

* `Published3.Links.HyperbolicVertex.isLatticeVertex_iff`
-/

open Hyperbolic Hyperbolic.HalfSpaceModel MulAction Published3.HyperboloidModel
open Published3.Links.HalfSpaceBoundary Published3.Links.ParabolicPoint

noncomputable section

namespace Published3.Links.HyperbolicVertex

variable {X V : Type*} [Group X] [MulAction X V] {T : SimpleGraph V} {v : V}

/-- A free abelian group of rank two is not trivial. -/
theorem exists_ne_one {G : Type*} [Group G] {H : Subgroup G} (i : H ≃* Multiplicative (ℤ × ℤ)) :
    ∃ g ∈ H, g ≠ 1 := by
  refine ⟨i.symm (.ofAdd (1, 0)), SetLike.coe_mem _, fun h => ?_⟩
  have h1 := i.symm_apply_eq.1 (Subtype.ext h : i.symm (.ofAdd (1, 0)) = 1)
  rw [map_one] at h1
  exact one_ne_zero (congrArg (fun x => x.toAdd.1) h1)

/-- The isometries of the two half-space models correspond. -/
theorem surjective_conjUpperHalfSpace : Function.Surjective conjUpperHalfSpace := fun g =>
  ⟨upperHalfSpaceIsometryEquiv.trans (g.trans upperHalfSpaceIsometryEquiv.symm),
    IsometryEquiv.ext fun x => by
      obtain ⟨p, rfl⟩ := upperHalfSpaceIsometryEquiv.surjective x
      rw [conjUpperHalfSpace_apply]
      exact upperHalfSpaceIsometryEquiv.apply_symm_apply _⟩

/-- A vertex of the proofs is a hyperbolic vertex. -/
theorem isHyperbolicVertex_of_isLatticeVertex
    (hT : ∀ (g : X) {a b : V}, T.Adj a b → T.Adj (g • a) (g • b))
    (h : UniversalPairing.IsLatticeVertex X T v) : BassSerre.IsHyperbolicVertex X T v := by
  obtain ⟨ρ, c, hρ, hΓ, h1, h2, h3, h4⟩ := h
  let Γ := ρ.range.comap conjUpperHalfSpace
  have hmap : Γ.map conjUpperHalfSpace = ρ.range :=
    Subgroup.map_comap_eq_self_of_surjective surjective_conjUpperHalfSpace _
  rw [← hmap] at hΓ
  let M : FiniteVolumeManifold :=
    ⟨_, LatticeGroup.latticeStructure Γ hΓ, LatticeGroup.volume_lt_top _ hΓ⟩
  let e : stabilizer X v ≃* Γ := (MonoidHom.ofInjective hρ).trans
    ((MulEquiv.subgroupCongr hmap).symm.trans
      (Γ.equivMapOfInjective _ fun _ _ h => CompleteStructure.conjUpperHalfSpace_inj h).symm)
  have he : ∀ k, conjUpperHalfSpace (e k) = ρ k := fun k => by
    rw [← Subgroup.coe_equivMapOfInjective_apply Γ conjUpperHalfSpace
      fun _ _ h => CompleteStructure.conjUpperHalfSpace_inj h]
    exact congrArg Subtype.val (MulEquiv.apply_symm_apply _ _)
  have hne : ∀ {k}, k ≠ 1 → (e k).1 ≠ 1 := fun hk h =>
    hk ((map_eq_one_iff e e.injective).1 (Subtype.ext h))
  have hpar : ∀ w : T.neighborSet v,
      IsParabolicFixedPoint Γ (toBoundary.symm (cuspPoint (c w))) := fun w => by
    obtain ⟨k, hk1, hk⟩ := h1 w w.2
    exact (isParabolicFixedPoint_iff hΓ).2 ⟨e k, (e k).2, hne hk1, by
      rw [he, hk, toBoundary.apply_symm_apply]⟩
  let f : T.neighborSet v → {p // IsParabolicFixedPoint Γ p} := fun w => ⟨_, hpar w⟩
  have hinj : Function.Injective f := fun w w' h => Subtype.ext <|
    h3 w w' w.2 w'.2 (toBoundary.symm.injective (congrArg Subtype.val h))
  have hsurj : Function.Surjective f := by
    rintro ⟨p, hp⟩
    obtain ⟨H, hH, ⟨i⟩, hfix⟩ := exists_mulEquiv M.hyperbolicStructure M.volume_lt_top hp
    obtain ⟨w, hw, hw'⟩ := h4 ((H.subgroupOf Γ).map e.symm.toMonoidHom)
      ⟨(e.symm.subgroupMap (H.subgroupOf Γ)).symm.trans ((Subgroup.subgroupOfEquivOfLe hH).trans i)⟩
    obtain ⟨g, hg, hg1⟩ := exists_ne_one i
    obtain ⟨g', hg', hg'1, hp'⟩ := (isParabolicFixedPoint_iff hΓ).1 hp
    have hinj' : ∀ {g}, g ≠ 1 → conjUpperHalfSpace g ≠ 1 := fun hg h =>
      hg (CompleteStructure.conjUpperHalfSpace_inj (h.trans (map_one _).symm))
    have h5 : fixedBoundary (conjUpperHalfSpace g) = {toBoundary p} := hp' ▸
      fixedBoundary_eq_of_mem hΓ.free hΓ.finite_le ⟨g, hH hg, rfl⟩ ⟨g', hg', rfl⟩ (hinj' hg1)
        (hinj' hg'1) (toBoundary_mem_fixedBoundary.2 (hfix g hg)) (hp' ▸ Set.mem_singleton _)
    have h6 := h2 w hw (e.symm ⟨g, hH hg⟩)
    rw [hw' (e.symm ⟨g, hH hg⟩) ⟨⟨g, hH hg⟩, hg, rfl⟩, ← he, e.apply_symm_apply,
      ← mem_fixedBoundary, h5] at h6
    exact ⟨⟨w, hw⟩, Subtype.ext (toBoundary.symm_apply_eq.2 h6)⟩
  refine ⟨M, e, Equiv.ofBijective f ⟨hinj, hsurj⟩, fun k a b => ?_⟩
  have h5 : boundaryAction (e k) (f a) = toBoundary.symm (cuspPoint (c ((k : X) • (a : V)))) :=
    toBoundary.injective <| by
      rw [← boundaryMap_conjUpperHalfSpace, he, toBoundary.apply_symm_apply,
        toBoundary.apply_symm_apply, h2 a a.2]
  have hka : T.Adj v ((k : X) • (a : V)) := by
    have := hT k a.2
    rwa [k.2] at this
  refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ (Eq.congr_left h5.symm)
  · exact congrArg (fun w => toBoundary.symm (cuspPoint (c w))) h
  · exact h3 _ _ hka b.2 (toBoundary.symm.injective h)

/-- A hyperbolic vertex is one of the proofs. -/
theorem isLatticeVertex_of_isHyperbolicVertex
    (hT : ∀ (g : X) {a b : V}, T.Adj a b → T.Adj (g • a) (g • b))
    (h : BassSerre.IsHyperbolicVertex X T v) : UniversalPairing.IsLatticeVertex X T v := by
  classical
  obtain ⟨M, e, c, hc⟩ := h
  let ρ : stabilizer X v →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2) :=
    (conjUpperHalfSpace.comp M.hyperbolicStructure.Γ.subtype).comp e.toMonoidHom
  have hρe : ∀ k, ρ k = conjUpperHalfSpace (e k).1 := fun _ => rfl
  have hρ : Function.Injective ρ := fun a b h =>
    e.injective (Subtype.ext (CompleteStructure.conjUpperHalfSpace_inj h))
  have hΓ : IsTorsionFreeLattice (M.hyperbolicStructure.Γ.map conjUpperHalfSpace) :=
    LatticeGroup.isTorsionFreeLattice_of_volume_lt_top M.volume_lt_top
  have hrange : ρ.range = M.hyperbolicStructure.Γ.map conjUpperHalfSpace := by
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 e.surjective, ← MonoidHom.range_eq_map,
      MonoidHom.range_comp, Subgroup.range_subtype]
  have hadj : ∀ (g : stabilizer X v) {w}, T.Adj v w → T.Adj v ((g : X) • w) := fun g w hw => by
    have := hT g hw
    rwa [g.2] at this
  choose a ha using fun w : V => exists_cuspPoint_eq
    (if h : T.Adj v w then toBoundary (c ⟨w, h⟩).1 else toBoundary (0 : ℂ))
  have ha' : ∀ w (h : T.Adj v w), cuspPoint (a w) = toBoundary (c ⟨w, h⟩).1 := fun w h =>
    (ha w).trans (dif_pos h)
  refine ⟨ρ, a, hρ, hrange ▸ hΓ, fun w hw => ?_, fun w hw g => ?_, fun w w' hw hw' h => ?_,
    fun H hH => ?_⟩
  · obtain ⟨g, hg, hg1, hfix⟩ := (isParabolicFixedPoint_iff hΓ).1 (c ⟨w, hw⟩).2
    refine ⟨e.symm ⟨g, hg⟩, fun h1 => hg1 ?_, ?_⟩
    · exact congrArg Subtype.val ((e.symm_apply_eq.1 h1).trans (map_one e))
    · rw [ha' w hw, ← hfix, hρe, e.apply_symm_apply]
  · rw [ha' w hw, ha' _ (hadj g hw), ← (hc g ⟨w, hw⟩ ⟨_, hadj g hw⟩).1 rfl,
      hρe]
    exact boundaryMap_conjUpperHalfSpace _ _
  · rw [ha' w hw, ha' w' hw', toBoundary.injective.eq_iff, ← Subtype.ext_iff,
      c.injective.eq_iff] at h
    exact congrArg Subtype.val h
  · obtain ⟨i⟩ := hH
    obtain ⟨b, hb⟩ := LowDimensionalTopology.exists_cuspPoint_of_commute hρ (hrange ▸ hΓ) H
      (fun g hg h hh => congrArg Subtype.val (i.injective (by simp only [map_mul, mul_comm]) :
        (⟨g, hg⟩ : H) * ⟨h, hh⟩ = ⟨h, hh⟩ * ⟨g, hg⟩))
      fun h => NormalSurfaces.TorusPosition.not_isCyclic_lattice
        (isCyclic_of_surjective i i.surjective)
    obtain ⟨p, hp⟩ := toBoundary.surjective (cuspPoint b)
    obtain ⟨g₀, hg₀, hg₀1⟩ := exists_ne_one i
    obtain ⟨w, hw⟩ := c.surjective ⟨p, (isParabolicFixedPoint_iff hΓ).2 ⟨e g₀, (e g₀).2,
      fun h => hg₀1 ((map_eq_one_iff e e.injective).1 (Subtype.ext h)),
      hp ▸ hb g₀ hg₀ hg₀1⟩⟩
    refine ⟨w, w.2, fun g hg => ?_⟩
    rcases eq_or_ne g 1 with rfl | hg1
    · exact one_smul _ _
    · have h1 : toBoundary p ∈ fixedBoundary (ρ g) := by
        rw [hb g hg hg1]
        exact hp
      refine (hc g w w).2 ?_
      rw [hw]
      exact toBoundary_mem_fixedBoundary.1 h1

/-- **Hyperbolic vertices.** When the group acts by automorphisms of the tree, a vertex is the
lattice vertex of the proofs exactly when it is hyperbolic. -/
theorem isLatticeVertex_iff (hT : ∀ (g : X) {a b : V}, T.Adj a b → T.Adj (g • a) (g • b)) :
    UniversalPairing.IsLatticeVertex X T v ↔ BassSerre.IsHyperbolicVertex X T v :=
  ⟨isHyperbolicVertex_of_isLatticeVertex hT, isLatticeVertex_of_isHyperbolicVertex hT⟩

end Published3.Links.HyperbolicVertex
