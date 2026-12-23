/-
The Seifert vertices and the Klein vertices are over Seifert fibred pieces.
-/
import Canon.Bridge.Proofs.Hyperbolic.CuspData
import Canon.Bridge.Proofs.Manifold3.ColourCover.CompleteInterior
import Canon.Lemmas.FiniteTypeFoundations.Topology.HomologyBallCriterion
import Canon.Lemmas.Hyperbolic.Jorgensen
import Canon.Lemmas.Hyperbolic.Rigidity.Determination
import Canon.Lemmas.Hyperbolic.VirtualProperties.Covers.GroupFacts
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.KleinNormal
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.Vertices

/-!
# Seifert fibred pieces

A piece of a torus decomposition that is not Seifert fibred has a hyperbolic interior, whatever its
boundary is.  Its group has no fibre class, and the centralisers of its elements are commutative.
So the pieces over the Seifert vertices and the Klein vertices of the tree are Seifert fibred.

## Main results

* `UniversalPairing.IsTorusPiece.exists_completeStructure`: the hyperbolic pieces.
* `UniversalPairing.IsTorusPiece.nonempty_seifertFibration`: the Seifert fibred pieces.
-/

noncomputable section

open Set Function Topology MulAction Hyperbolic
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (Piece TwoSidedCut)
open FundamentalGroup (fundamentalGroupMulEquivOfPath)
open Manifold3 (SeifertFibration)
open NormalSurfaces NormalSurfaces.TorusUniqueness
open LowDimensionalTopology.Chambers

namespace UniversalPairing

section Hyperbolic

variable {Y : Type*} [TopologicalSpace Y] (S : CompleteStructure Y)

/-- The group of a hyperbolic structure has no fibre class. -/
theorem isEmpty_fibreClass_of_completeStructure : IsEmpty (FibreClass S.Γ) :=
  isEmpty_fibreClass_congr (S.Γ.equivMapOfInjective conjUpperHalfSpace fun _ _ h =>
      CompleteStructure.conjUpperHalfSpace_inj h)
    (isEmpty_fibreClass_of_discrete S.free_modelGroup S.finite_dist_le_modelGroup)

/-- In the group of an oriented hyperbolic structure the centralisers are commutative. -/
theorem commute_of_completeStructure (hS : S.Γ ≤ orientationPreserving) {a x y : S.Γ} (ha : a ≠ 1)
    (hx : Commute a x) (hy : Commute a y) : Commute x y := by
  obtain ⟨A, hA⟩ := hS a.2
  obtain ⟨B, hB⟩ := hS x.2
  obtain ⟨C, hC⟩ := hS y.2
  have hfix : ¬ ∃ p : Hyperbolic.UpperHalfSpace, A • p = p := fun ⟨p, hp⟩ =>
    ha (Subtype.ext (S.free a a.2 p (by rw [← hA]; exact hp)))
  rw [UpperHalfSpace.exists_smul_eq_self_iff, not_or, not_or] at hfix
  obtain ⟨h1, h2, hell⟩ := hfix
  have htr : A 0 0 + A 1 1 ≠ 0 := fun h => hell (by simp [h])
  have hBC := commute_of_commute_of_ne (B := B) (C := C) h1 h2
    (mul_comm_of_moebius_mul_comm (by rw [hA, hB]; exact congrArg Subtype.val hx) htr)
    (mul_comm_of_moebius_mul_comm (by rw [hA, hC]; exact congrArg Subtype.val hy) htr)
  refine Subtype.ext ?_
  show x.1 * y.1 = y.1 * x.1
  rw [← hB, ← hC, ← map_mul, hBC.eq, map_mul]

/-- The group of a compact manifold with a hyperbolic interior is that of the structure. -/
theorem nonempty_mulEquiv_of_completeStructure {P : Type} [TopologicalSpace P] [CompactSpace P]
    [ConnectedSpace P] (hP : Canon.IsOrientableManifold 3 P)
    (S : CompleteStructure ↥(TopManifold.boundary 3 P)ᶜ) (x : P) :
    S.Γ ≤ orientationPreserving ∧ Nonempty (FundamentalGroup P x ≃* S.Γ) := by
  have hM := TopManifold.IsTopologicalManifold.ofOther hP.1
  have hopen : IsOpen (TopManifold.boundary 3 P)ᶜ :=
    (TopManifold.isClosed_boundary_of_forall_exists_chart
      fun y => hM.exists_halfSpace_chart y).isOpen_compl
  let y := S.proj (Hyperbolic.UpperHalfSpace.mk 0 1 one_pos)
  have : Nonempty ↥(TopManifold.boundary 3 P)ᶜ := ⟨y⟩
  refine ⟨S.le_orientationPreserving_of_isOrientableManifold
    (hP.of_isOpenEmbedding hopen.isOpenEmbedding_subtypeVal), ?_⟩
  have := hM.pathConnectedSpace
  obtain ⟨e⟩ := FiniteTypeFoundations.nonempty_homotopyEquiv_compl_boundary hM
  obtain ⟨f⟩ := S.nonempty_mulEquiv_fundamentalGroup y
  exact ⟨((FundamentalGroup.mulEquivOfHomotopyEquiv e y).trans
    (fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath (e y) x))).symm.trans f⟩

end Hyperbolic

variable {M : Type} [TopologicalSpace M] {C : TwoSidedCut M} {x₀ x : M}

/-- A piece that is not Seifert fibred has a hyperbolic interior. -/
theorem IsTorusPiece.exists_completeStructure (hP : IsTorusPiece C x)
    (hS : ¬ Nonempty (SeifertFibration ↥(piece C x))) :
    Nonempty (CompleteStructure ↥(TopManifold.boundary 3 ↥(piece C x))ᶜ) := by
  have := hP.compactSpace
  have := hP.connectedSpace
  have hg := Manifold3.GeometricDecompositionUniqueness.isGeomAtoroidal_of_isAtoroidal
    hP.isOrientableManifold hP.isIrreducible (hP.seifertFibration_or_isAtoroidal.resolve_left hS)
  by_cases htor : ∀ z ∈ Canon.manifoldBoundary 3 ↥(piece C x),
      Nonempty (connectedComponentIn (Canon.manifoldBoundary 3 ↥(piece C x)) z ≃ₜ Circle × Circle)
  · exact ((Manifold3.seifert_or_finiteVolume_of_isGeomAtoroidal (hP.isToralPiece htor)
      hg).resolve_left hS).nonempty
  · push Not at htor
    obtain ⟨z, hz, hzt⟩ := htor
    rw [← TopManifold.boundary_eq_other_of_other hP.isOrientableManifold.1] at hz hzt
    exact Manifold3.exists_completeStructure_compl_boundary _ hP.isOrientableManifold
      hP.isIrreducible.toManifold3 ⟨z, hz, hzt⟩ hg

/-- **Seifert vertices and Klein vertices** are over Seifert fibred pieces. -/
theorem IsTorusPiece.nonempty_seifertFibration [T2Space M] {B : Set M} (hP : IsTorusPiece C x)
    (hx : x ∈ cutSet C.collar) (γ : Path x₀ x)
    {T : SimpleGraph (Piece x₀ C.surfaceᶜ ⊕ Piece x₀ B)}
    (hT : IsTorusTree (FundamentalGroup M x₀) T)
    (hv : (∃ t : FundamentalGroup M x₀,
        IsSeifertVertex T (.inl (Piece.of (cutSet_subset_compl C hx) (qmk γ))) t) ∨
      IsKleinVertex (FundamentalGroup M x₀) T
        (.inl (Piece.of (cutSet_subset_compl C hx) (qmk γ)))) :
    Nonempty (SeifertFibration ↥(piece C x)) := by
  by_contra hS
  have := hP.compactSpace
  have := hP.connectedSpace
  obtain ⟨S⟩ := hP.exists_completeStructure hS
  obtain ⟨hΓ, ⟨f⟩⟩ := nonempty_mulEquiv_of_completeStructure hP.isOrientableManifold S
    (pieceBase hx)
  let e := ((MulEquiv.subgroupCongr (range_pieceHom_inl (B := B) hx γ)).symm.trans
    (MonoidHom.ofInjective (hP.pieceHom_injective hx γ)).symm).trans f
  rcases hv with ⟨t, hv⟩ | hv
  · obtain ⟨c, -⟩ := hv.exists_fibreClass
    exact (isEmpty_fibreClass_congr e (isEmpty_fibreClass_of_completeStructure S)).false c
  · obtain ⟨a, x, y, ha, hax, hay, hxy⟩ := hv.exists_commute hT
    refine hxy ?_
    have := commute_of_completeStructure S hΓ (fun h => ha (e.injective (h.trans (map_one e).symm)))
      (hax.map e) (hay.map e)
    exact e.injective (by rw [map_mul, map_mul]; exact this)

end UniversalPairing
