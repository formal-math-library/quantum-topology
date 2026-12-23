/-
A surface whose fundamental group contains a lattice is compact.
-/
import Canon.Lemmas.Covering.IntegralCover
import Canon.Lemmas.Covering.LiftConjugation
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.GroupHomology.CommutatorClass
import Canon.Lemmas.GroupHomology.SingularTwo
import Canon.Lemmas.Manifold.ClosedTopBetti
import Canon.Lemmas.FurtherProofs.GraphManifold.Code
import Canon.Lemmas.SingularHomology.ChainHom
import Canon.Lemmas.SingularHomology.NoncompactVanishing
import Mathlib.Topology.Instances.Shrink

/-!
# Lattices in fundamental groups of surfaces

The second homology of a connected surface that is not compact vanishes, so by Hopf's theorem that
of its fundamental group does.  Applied to the covering that belongs to a subgroup this shows that
the fundamental group of such a surface contains no free abelian group of rank two.

## Main results

* `eq_zero_of_noncompactSpace`: two-cycles of the fundamental group have the value zero.
* `compactSpace_of_injective_cycle`: a surface is compact if a group with a two-cycle of non-zero
  value embeds in its fundamental group.
* `compactSpace_of_injective_lattice`: the same for a lattice, in any universe.
-/

open Set CategoryTheory groupHomology AlgebraicTopology Topology

noncomputable section

namespace FurtherProofs.GraphManifold

universe u

/-- On the fundamental group of a connected surface that is not compact, products of two
homomorphisms to the integers have the value zero on two-cycles. -/
theorem eq_zero_of_noncompactSpace {M : Type} [TopologicalSpace M] [T2Space M]
    [PathConnectedSpace M] [NoncompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] {x : M}
    (z : cycles₂ (Rep.trivial ℤ (FundamentalGroup M x) ℤ))
    (A B : FundamentalGroup M x →* Multiplicative ℤ) : homPairing A B z.1 = 0 := by
  classical
  let p : ∀ a : M, Path x a := Function.update (fun a => PathConnectedSpace.somePath x a) x
    (Path.refl x)
  obtain ⟨c, hc⟩ := FundamentalGroup.singularClass_edgeLabel_surjective p
    (Function.update_self ..) (H2π (Rep.trivial ℤ (FundamentalGroup M x) ℤ) z)
  have hsub : Subsingleton ((singularChainComplexB ℤ M).homology 2) :=
    subsingleton_singularHomology_of_noncompactSpace ℤ (Manifold.exists_chart_halfSpace (d := 1))
      (ModuleCat.of ℤ (ULift ℤ)) ULift.moduleEquiv
  obtain ⟨w, hw⟩ := (cycleClass_symm_eq_iff (X := M) c.1 0 (LinearMap.mem_ker.1 c.2)
    (map_zero _)).1 (hsub.elim _ _)
  rw [sub_zero] at hw
  rw [singularClass_boundary _ c hw] at hc
  exact (homPairing_eq_of_H2π_eq A B
    (z := (0 : cycles₂ (Rep.trivial ℤ (FundamentalGroup M x) ℤ)))
    ((map_zero _).trans hc)).symm.trans (map_zero _)

/-- The orbit space of a part of the group of a covering of a Hausdorff space is Hausdorff. -/
theorem t2Space_orbitQuotient {E L G D : Type*} [TopologicalSpace E] [TopologicalSpace L]
    [T2Space L] [Group D] [MulAction D E] [Group G] [MulAction G E] {p : E → L}
    (hp : IsQuotientCoveringMap p D)
    (hq : IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel G E)) G)
    (hG : ∀ g : G, ∃ d : D, ∀ e : E, g • e = d • e) :
    T2Space (MulAction.orbitRel.Quotient G E) := by
  refine ⟨fun a b hab => ?_⟩
  obtain ⟨e, rfl⟩ := hq.surjective a
  obtain ⟨e', rfl⟩ := hq.surjective b
  have hinv : ∀ (g : G) (u : E), p (g • u) = p u := fun g u => by
    obtain ⟨d, hd⟩ := hG g
    rw [hd, hp.map_smul]
  have hlift : ∀ {u v : E}, Quotient.mk (MulAction.orbitRel G E) u = Quotient.mk _ v →
      ∃ g : G, g • v = u := fun h => hq.apply_eq_iff_mem_orbit.1 h
  by_cases h : p e = p e'
  · obtain ⟨d, hd⟩ := hp.apply_eq_iff_mem_orbit.1 h
    obtain ⟨U, hU, hd'⟩ := hp.disjoint e'
    have hopen : IsOpen (interior U) := isOpen_interior
    have := hp.toContinuousConstSMul
    refine ⟨_, _, hq.isOpenQuotientMap.isOpenMap _ (hopen.smul d),
      hq.isOpenQuotientMap.isOpenMap _ hopen, ⟨e, ⟨e', mem_interior_iff_mem_nhds.2 hU, hd⟩, rfl⟩,
      ⟨e', mem_interior_iff_mem_nhds.2 hU, rfl⟩, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩ ⟨v, hv, hvu⟩
    obtain ⟨g, hg⟩ := hlift hvu
    obtain ⟨k, hk⟩ := hG g
    have h1 : k * d = 1 := hd' (k * d) ⟨v, ⟨u, interior_subset hu, by
      show (k * d) • u = v
      rw [mul_smul, ← hk, hg]⟩, interior_subset hv⟩
    refine hab (hq.apply_eq_iff_mem_orbit.2 ⟨g⁻¹, ?_⟩)
    show g⁻¹ • e' = e
    rw [inv_smul_eq_iff, hk, ← hd, ← mul_smul, h1, one_smul]
  · obtain ⟨U, V, hU, hV, hxU, hxV, hUV⟩ := t2_separation h
    refine ⟨_, _, hq.isOpenQuotientMap.isOpenMap _ (hU.preimage hp.continuous),
      hq.isOpenQuotientMap.isOpenMap _ (hV.preimage hp.continuous), ⟨e, hxU, rfl⟩,
      ⟨e', hxV, rfl⟩, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, hvu⟩
    obtain ⟨g, rfl⟩ := hlift hvu
    exact Set.disjoint_left.1 hUV hu (hinv g u ▸ hv)

/-- A surface is compact if a group with a two-cycle of non-zero value embeds in its fundamental
group. -/
theorem compactSpace_of_injective_cycle {L : Type} [TopologicalSpace L] [T2Space L]
    [PathConnectedSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) L] {y : L} {G : Type} [Group G]
    {f : G →* FundamentalGroup L y} (hf : Function.Injective f) (z : cycles₂ (Rep.trivial ℤ G ℤ))
    (A B : G →* Multiplicative ℤ) (hz : homPairing A B z.1 ≠ 0) : CompactSpace L := by
  have : LocallyPathConnectedSpace L :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) L
  obtain ⟨E, _, _, p, hp, e, he⟩ :=
    exists_isQuotientCoveringMap_fundamentalGroupToMulOpposite_eq
      (G := (FundamentalGroup L y)ᵐᵒᵖ) (MulEquiv.opOp (FundamentalGroup L y)).toMonoidHom
      (ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin 2)) L)
  have : SimplyConnectedSpace E := hp.simplyConnectedSpace_of_bijective e (by
    rw [he]
    exact (MulEquiv.opOp (FundamentalGroup L y)).bijective)
  let j : G →* (FundamentalGroup L y)ᵐᵒᵖ := (MulEquiv.inv' _).toMonoidHom.comp f
  have hj : Function.Injective j := (MulEquiv.inv' _).injective.comp hf
  let _ : MulAction G E := MulAction.compHom E j
  have hq : IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel G E)) G :=
    { toIsQuotientMap := isQuotientMap_quotient_mk'
      continuous_const_smul := fun g => hp.continuous_const_smul (j g)
      apply_eq_iff_mem_orbit := Quotient.eq
      disjoint := fun u => by
        obtain ⟨U, hU, h⟩ := hp.disjoint u
        exact ⟨U, hU, fun g hg => hj ((h (j g) hg).trans (map_one j).symm)⟩ }
  have hT := t2Space_orbitQuotient hp hq fun g => ⟨j g, fun _ => rfl⟩
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (MulAction.orbitRel.Quotient G E) :=
    ChartedSpace.ofForallExistsChart _ _ fun m => by
      obtain ⟨u, rfl⟩ := hq.surjective m
      obtain ⟨Q, huQ, hQ⟩ := hq.isCoveringMap.isLocalHomeomorph u
      obtain ⟨P, huP, hP⟩ := hp.isCoveringMap.isLocalHomeomorph u
      refine ⟨Q.symm.trans (P.trans (chartAt _ (P u))), ?_⟩
      rw [hQ]
      simp [huP, Q.map_source huQ, Q.left_inv huQ]
  have : PathConnectedSpace (MulAction.orbitRel.Quotient G E) :=
    hq.surjective.pathConnectedSpace hq.continuous
  by_contra hL
  have hπ : ∀ u v : E, MulAction.orbitRel G E u v → p u = p v := by
    rintro _ v ⟨g, rfl⟩
    exact hp.map_smul (j g)
  have : NoncompactSpace (MulAction.orbitRel.Quotient G E) := not_compactSpace_iff.1 fun _ =>
    hL ((Quot.surjective_lift (r := MulAction.orbitRel G E) hπ |>.2 hp.surjective).compactSpace
      (hp.continuous.quotient_lift hπ))
  let ψ : FundamentalGroup (MulAction.orbitRel.Quotient G E) (Quotient.mk _ e.1) ≃* G :=
    hq.deckEquiv ⟨e.1, rfl⟩
  have h0 := eq_zero_of_noncompactSpace
    (mapCycles₂ ψ.symm.toMonoidHom (trivialResHom ψ.symm.toMonoidHom) z) (A.comp ψ.toMonoidHom)
    (B.comp ψ.toMonoidHom)
  have hmap : ∀ w : G × G →₀ ℤ,
      (chainsMap₂ ψ.symm.toMonoidHom (trivialResHom ψ.symm.toMonoidHom)).hom w =
        Finsupp.mapDomain (Prod.map ψ.symm ψ.symm) w := fun w => by
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => rw [map_add, hu, hv]; exact Finsupp.mapDomain_add.symm
    | single q n => simp [trivialResHom, Finsupp.mapDomain_single]
  rw [coe_mapCycles₂, hmap] at h0
  rw [show Prod.map ψ.symm ψ.symm = Prod.map ψ.symm.toMonoidHom ψ.symm.toMonoidHom from rfl,
    homPairing_mapDomain] at h0
  exact hz (by simpa [MonoidHom.comp_assoc] using h0)

/-- **A surface whose fundamental group contains a lattice is compact.** -/
theorem compactSpace_of_injective_lattice {L : Type u} [TopologicalSpace L] [Small.{0} L]
    [T2Space L] [PathConnectedSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) L] {y : L}
    {f : Lattice →* FundamentalGroup L y} (hf : Function.Injective f) : CompactSpace L := by
  let e : L ≃ₜ Shrink.{0} L := Shrink.homeomorph L
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (Shrink.{0} L) :=
    ChartedSpace.ofForallExistsChart _ _ fun x =>
      ⟨e.symm.toOpenPartialHomeomorph.trans (chartAt _ (e.symm x)), by simp⟩
  have : T2Space (Shrink.{0} L) := e.t2Space
  have : PathConnectedSpace (Shrink.{0} L) := e.surjective.pathConnectedSpace e.continuous
  let a : Fin 2 → Lattice := fun i => .ofAdd (Pi.single i 1)
  have hL : (([(a 0, a 1)] : List (Lattice × Lattice)).map
      fun x => x.1 * x.2 * x.1⁻¹ * x.2⁻¹).prod = 1 := by
    simp
  let c : Fin 2 → Lattice →* Multiplicative ℤ := fun i =>
    (Pi.evalAddMonoidHom (fun _ : Fin 2 => ℤ) i).toMultiplicative
  have := compactSpace_of_injective_cycle
    (f := (FundamentalGroup.map (e : C(L, Shrink.{0} L)) y).comp f)
    ((FundamentalGroup.map_homeomorph_bijective e y).1.comp hf)
    ⟨_, commutatorChain_mem_cycles₂ hL⟩ (c 0) (c 1) (by
      rw [homPairing_commutatorChain]
      simp [a, c])
  exact e.symm.compactSpace

end FurtherProofs.GraphManifold
