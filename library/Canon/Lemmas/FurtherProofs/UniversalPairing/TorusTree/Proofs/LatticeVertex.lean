/-
Hyperbolic pieces are lattice vertices of a tree of tori.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Kinds
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.PieceVertex
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Hyperbolic.PiecePlanes

/-!
# Lattice vertices

Let a piece have a hyperbolic interior of finite volume.  Its group is a lattice, and the boundary
planes of its universal cover are the cusps.  When the planes are the edges at a vertex of a tree,
with the group of the piece as stabiliser, this vertex is a lattice vertex.

## Main results

* `UniversalPairing.exists_planeCusps`: the planes are the cusps.
* `UniversalPairing.isLatticeVertex_of_planes`: the vertex is a lattice vertex.
-/

noncomputable section

open Function MulAction Hyperbolic Hyperbolic.HalfSpaceModel
open Canon (Piece manifoldBoundary)
open NormalSurfaces.TorusUniqueness (IsToralPiece)
open LowDimensionalTopology LowDimensionalTopology.Chambers
open Path.Homotopic.Quotient renaming mk → qmk

namespace UniversalPairing

/-- **The boundary planes of a hyperbolic piece are its cusps.** -/
theorem exists_planeCusps {P : Type} [TopologicalSpace P] (hP : IsToralPiece P)
    (S : CompleteStructure ↥(TopManifold.boundary 3 P)ᶜ) (hS : S.volume < ⊤) (x : P) :
    ∃ (ρ : FundamentalGroup P x →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2))
      (c : Piece x (manifoldBoundary 3 P) → (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)),
      Injective ρ ∧ IsTorsionFreeLattice ρ.range ∧
      (∀ w, ∃ k, k ≠ 1 ∧ fixedBoundary (ρ k) = {cuspPoint (c w)}) ∧
      (∀ g w, boundaryMap (ρ g) (cuspPoint (c w)) = cuspPoint (c (g • w))) ∧
      ∀ w w', cuspPoint (c w) = cuspPoint (c w') → w = w' := by
  have hv := hP.not_isVirtuallyBoundary S hS
  obtain ⟨ρ, hρ, hΓ, htrans⟩ := exists_latticeRep_toralPiece hP S hS x
  have hcusp : ∀ w : Piece x (manifoldBoundary 3 P), ∃ b : HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2,
      (cuspStab ρ.range b).comap ρ = stabilizer (FundamentalGroup P x) w ∧
        (∀ g, g • w = w → g ≠ 1 → fixedBoundary (ρ g) = {cuspPoint b}) ∧
        ∃ k : FundamentalGroup P x, k • w = w ∧ k ≠ 1 := fun w => by
    obtain ⟨z, hz, p, rfl⟩ := w.exists_of
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    obtain ⟨b, hb, hfix⟩ := exists_cusp_of_peripheral hP hv hρ hΓ htrans rfl ⟨z, hz⟩ γ.symm
    have hn := (peripheral_commutative_maximal hP hv rfl ⟨z, hz⟩ γ.symm).2.1
    rw [← stabilizer_eq_peripheral] at hb hfix hn
    refine ⟨b, hb, fun g hg => hfix g hg, ?_⟩
    by_contra! h0
    have : Subsingleton (stabilizer (FundamentalGroup P x) (Piece.of hz (qmk γ))) :=
      ⟨fun a b => Subtype.ext ((h0 _ a.2).trans (h0 _ b.2).symm)⟩
    exact hn inferInstance
  choose c hc hfix k hk hk1 using hcusp
  refine ⟨ρ, c, hρ, hΓ, fun w => ⟨k w, hk1 w, hfix w _ (hk w) (hk1 w)⟩,
    fun g w => ?_, fun w w' h => ?_⟩
  · have h1 := hfix (g • w) (g * k w * g⁻¹) (by rw [mul_smul, mul_smul, inv_smul_smul, hk])
      fun h => hk1 w (conj_eq_one_iff.1 h)
    have h2 := boundaryMap_mem_fixedBoundary_conj (a := ρ g) (g := ρ (k w))
      (ξ := cuspPoint (c w)) (by rw [hfix w _ (hk w) (hk1 w)]; rfl)
    rw [← map_inv, ← map_mul, ← map_mul, h1] at h2
    exact h2
  · by_contra hne
    refine hk1 w (smul_eq_one_of_two_planes hP hv S hS hne (hk w) ?_)
    rw [← mem_stabilizer_iff, ← hc w', Subgroup.mem_comap]
    exact ⟨⟨k w, rfl⟩, by rw [hfix w _ (hk w) (hk1 w), h]; rfl⟩

/-- **Hyperbolic pieces are lattice vertices.** -/
theorem isLatticeVertex_of_planes {P : Type} [TopologicalSpace P] (hP : IsToralPiece P)
    (S : CompleteStructure ↥(TopManifold.boundary 3 P)ᶜ) (hS : S.volume < ⊤) {x : P}
    {X V : Type*} [Group X] [MulAction X V] {T : SimpleGraph V} {v : V}
    {φ : FundamentalGroup P x →* X} (hφ : Injective φ) (hrange : φ.range = stabilizer X v)
    {f : Piece x (manifoldBoundary 3 P) → V} (hadj : ∀ w, T.Adj v (f w)) (hinj : Injective f)
    (hsurj : ∀ a, T.Adj v a → ∃ w, f w = a) (hf : ∀ g w, f (g • w) = φ g • f w) :
    IsLatticeVertex X T v := by
  classical
  obtain ⟨ρ, c, hρ, hΓ, hk, hequiv, hcusp⟩ := exists_planeCusps hP S hS x
  let e : stabilizer X v ≃* FundamentalGroup P x :=
    (MulEquiv.subgroupCongr hrange).symm.trans (MonoidHom.ofInjective hφ).symm
  have he : ∀ g : stabilizer X v, φ (e g) = g := fun g =>
    congrArg Subtype.val ((MonoidHom.ofInjective hφ).apply_symm_apply _)
  have hr : (ρ.comp e.toMonoidHom).range = ρ.range := by
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 e.surjective, ← MonoidHom.range_eq_map]
  let c' : V → (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2) := Function.extend f c 1
  have hc' : ∀ w, c' (f w) = c w := hinj.extend_apply c 1
  refine ⟨ρ.comp e.toMonoidHom, c', hρ.comp e.injective, hr ▸ hΓ, ?_, ?_, ?_, fun H hH => ?_⟩
  · rintro a ha
    obtain ⟨w, rfl⟩ := hsurj a ha
    obtain ⟨k, hk1, hk⟩ := hk w
    refine ⟨e.symm k, fun h => hk1 (by simpa using congrArg e h), ?_⟩
    rw [hc', ← hk]
    simp
  · rintro a ha g
    obtain ⟨w, rfl⟩ := hsurj a ha
    rw [hc', ← he, ← hf, hc']
    exact hequiv _ w
  · rintro a a' ha ha' h
    obtain ⟨w, rfl⟩ := hsurj a ha
    obtain ⟨w', rfl⟩ := hsurj a' ha'
    rw [hc', hc'] at h
    rw [hcusp w w' h]
  · obtain ⟨i⟩ := hH
    obtain ⟨w, hw⟩ := exists_plane_fixed hP S (H.map e.toMonoidHom)
      ⟨(H.equivMapOfInjective _ e.injective).symm.trans i⟩
    refine ⟨f w, hadj w, fun g hg => ?_⟩
    rw [← he, ← hf]
    exact congrArg f (hw _ (Subgroup.mem_map_of_mem _ hg))

end UniversalPairing
