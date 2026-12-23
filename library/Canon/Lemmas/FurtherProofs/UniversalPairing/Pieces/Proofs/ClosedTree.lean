/-
The fibre classes of a closed irreducible three-manifold.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.ClosedSeifert
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.ClosedTori
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.FibreUnique
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.VertexClasses
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.FibredVertex
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.SolvableSides
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.ClosedSplit.Finiteness
import Mathlib.Algebra.Module.PUnit

/-!
# The fibre classes of closed irreducible three-manifolds

The fundamental group of a closed orientable irreducible three-manifold acts on the tree of a least
torus decomposition with finitely many orbits.  At every vertex there is at most one fibre class.
When there is no torus, the manifold is Seifert fibred or hyperbolic; when a torus has small pieces
on both sides, the tree is a line and there is no fibre class.  So fibre classes whose stabilisers
have a large intersection are equal, and there are finitely many up to conjugation.

## Main results

* `UniversalPairing.hasFibreTree_of_isInnerTorus`: the tree.
-/

open Set Function Topology MulAction
open Canon (Piece TwoSidedCut)
open LowDimensionalTopology.Chambers LowDimensionalTopology.SeifertBordered
open NormalSurfaces.TorusUniqueness (IsVirtuallyBoundary)
open Path.Homotopic.Quotient renaming mk → qmk
open scoped Manifold ContDiff commutatorElement

namespace UniversalPairing

section Group

variable {G : Type*} [Group G]

variable (G) in
/-- The group acts on a tree with finitely many orbits of vertices, one fibre class at most at each
vertex, and elements of infinite order that fix only vertices at a bounded distance. -/
def HasFibreTree : Prop :=
  ∃ (V : Type) (_ : MulAction G V) (T : SimpleGraph V) (s : Set V),
    IsFibreTree G T ∧ s.Finite ∧ ∀ v : V, ∃ g : G, g • v ∈ s

/-- A group with at most one fibre class acts on a point. -/
theorem isFibreTree_of_subsingleton [Subsingleton (FibreClass G)] :
    IsFibreTree G (⊥ : SimpleGraph PUnit) where
  isTree := .of_subsingleton
  adj_smul _ _ _ h := h
  commute _ _ h := h.elim
  noInversion _ _ _ h := h.elim
  exists_dist_le := ⟨0, fun _ _ v w _ _ => by simp [Subsingleton.elim v w]⟩
  subsingleton v := by
    have e : stabilizer G v ≃* G :=
      (MulEquiv.subgroupCongr (eq_top_iff.2 fun _ _ => Subsingleton.elim _ _)).trans
        Subgroup.topEquiv
    exact ⟨fun c d => Subtype.ext (PowerClass.map_injective (f := e.toMonoidHom) e.injective
      (congrArg Subtype.val (Subsingleton.elim (α := FibreClass G)
        ⟨_, (isFibreClass_map_equiv_iff e).2 c.2⟩ ⟨_, (isFibreClass_map_equiv_iff e).2 d.2⟩)))⟩

/-- **Groups that act on a line have no fibre class**, if the elements that fix an edge commute. -/
theorem isEmpty_fibreClass_of_line {H : Type*} [Group H] (hH : ∀ x y : H, Commute (x ^ 2) (y ^ 2))
    (f : G →* H) (hf : ∀ x y, f x = 1 → f y = 1 → Commute x y) : IsEmpty (FibreClass G) :=
  ⟨fun c => by
    obtain ⟨a, -, b, -, c, -, d, -, hnot⟩ := c.2.isLarge
    have key : ∀ x y : G, f ⁅x ^ 2, y ^ 2⁆ = 1 := fun x y => by
      rw [map_commutatorElement, map_pow, map_pow]
      exact commutatorElement_eq_one_iff_commute.2 (hH _ _)
    exact hnot (hf _ _ (key a b) (key c d))⟩

/-- Squares in a dihedral group commute. -/
theorem commute_sq_dihedral {n : ℕ} (x y : DihedralGroup n) : Commute (x ^ 2) (y ^ 2) := by
  rcases x with i | i <;> rcases y with j | j <;>
    simp [pow_two, commute_iff_eq, DihedralGroup.r_mul_r, add_comm]

end Group

section Decomposition

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [ConnectedSpace M] {x₀ : M} {C : TwoSidedCut M}
  (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : Manifold3.IsIrreducible M)
  (hbdM : (𝓡∂ 3).boundary M = ∅) {𝒯 : Set (Set M)}
  (h : Manifold3.IsTorusDecomposition (𝓡∂ 3) 𝒯) (hne : 𝒯.Nonempty) (hC : C.surface = ⋃₀ 𝒯)
include hM hirr hbdM h hne hC

/-- **The pieces of a torus decomposition have at most one fibre class.** -/
theorem subsingleton_fibreClass_stabilizer (v : Piece x₀ C.surfaceᶜ) :
    Subsingleton (FibreClass (stabilizer (FundamentalGroup M x₀) v)) := by
  obtain ⟨F⟩ : Nonempty (FibrationChoice M) := ⟨fun _ hP => hP.some⟩
  obtain ⟨x, hx, γ, rfl⟩ := exists_rep v
  rcases exists_hyperbolic_or_fibre (F := F) hM hirr hbdM h hne hC hx γ with ⟨t, ht⟩ | ⟨-, H, hH⟩
  · obtain ⟨ε, g, r, n, α, β, e, -, hn, -⟩ := exists_fibredVertex hM hirr hbdM h hne hC ht
    refine ⟨fun c d => Subtype.ext (PowerClass.map_injective (f := e.toMonoidHom) e.injective ?_)⟩
    rw [((isFibreClass_map_equiv_iff e).2 c.2).eq_mk_of_bordered hn,
      ((isFibreClass_map_equiv_iff e).2 d.2).eq_mk_of_bordered hn]
  · obtain ⟨ρ, hρ, hΓ, -⟩ := LowDimensionalTopology.exists_latticeRep_toralPiece
      (piece_facts hM hirr hbdM h hne hC hx).1 H hH (pieceBase hx)
    have h1 := isEmpty_fibreClass_of_discrete hΓ.free hΓ.finite_le
    let e := (MulEquiv.subgroupCongr (range_pieceHom hx γ)).symm.trans
      ((MonoidHom.ofInjective (pieceHom_injective hM hirr hbdM h hne hC hx γ)).symm.trans
        (MonoidHom.ofInjective hρ))
    exact ⟨fun c => (h1.false ⟨_, (isFibreClass_map_equiv_iff e).2 c.2⟩).elim⟩

/-- A torus with small pieces on both sides leaves no fibre class. -/
theorem isEmpty_fibreClass_of_small_sides
    (hleast : ∀ 𝒮 ⊂ 𝒯, ¬ Manifold3.IsTorusDecomposition (𝓡∂ 3) 𝒮) {y : C.surface}
    (hy : ∀ s : ℝ, (s = 1 ∨ s = -1) → IsVirtuallyBoundary ↥(piece C (C.collar (y, s)))) :
    IsEmpty (FibreClass (FundamentalGroup M x₀)) := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let γ : Path x₀ (y : M) := PathConnectedSpace.somePath _ _
  set d := Piece.of (W := C.surface) y.2 (qmk γ)
  have hadj := C.adj_ends exists_nhds_loops_null d
  have hall := exists_smul_eq_end hM hirr hbdM h hne hC hleast exists_nhds_loops_null γ hy
  rcases LowDimensionalTopology.Sol.exists_quotientHom_of_line (G := FundamentalGroup M x₀)
      (C.isTree_graph exists_nhds_loops_null) C.preservesAdj
      (exists_two_neighbours_all hM hirr hbdM h hne hC hleast exists_nhds_loops_null γ hy)
      hadj (R := {C.minus d, C.plus d}) (toFinite _) (fun v => by
        obtain ⟨g, hg⟩ := hall v
        exact ⟨g⁻¹, hg.elim (fun e => .inl (by rw [← e, inv_smul_smul]))
          fun e => .inr (by rw [← e, inv_smul_smul]; rfl)⟩) with
    ⟨π, -, hex⟩ | ⟨π, -, hex⟩
  · exact isEmpty_fibreClass_of_line (fun _ _ => Commute.all _ _) π fun x y hx hy =>
      commute_of_fix_adj h hC hadj ((hex x).1 hx).1 ((hex x).1 hx).2 ((hex y).1 hy).1
        ((hex y).1 hy).2
  · exact isEmpty_fibreClass_of_line commute_sq_dihedral π fun x y hx hy =>
      commute_of_fix_adj h hC hadj ((hex x).1 hx).1 ((hex x).1 hx).2 ((hex y).1 hy).1
        ((hex y).1 hy).2

end Decomposition

/-- **The tree of a closed orientable irreducible three-manifold** that contains an incompressible
torus, with finitely many orbits. -/
theorem hasFibreTree_of_isInnerTorus {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    (hor : Manifold.IsOrientableB (𝓡 3) M) (hirr : Manifold3.IsIrreducible M) {F : Set M}
    (hF : NormalSurfaces.TorusUniqueness.IsInnerTorus F) (x : M) :
    HasFibreTree (FundamentalGroup M x) := by
  have point : Subsingleton (FibreClass (FundamentalGroup M x)) →
      HasFibreTree (FundamentalGroup M x) := fun _ =>
    ⟨PUnit, inferInstance, ⊥, univ, isFibreTree_of_subsingleton, finite_univ, fun v => ⟨1, trivial⟩⟩
  have hseifert := fun S htf => point (subsingleton_fibreClass_of_seifertFibration hor S x htf)
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨_, _, hM, hbdM⟩ := exists_halfSpaceModel hor
  clear hor
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := infinite_of_isInnerTorus hF x
  have htf : ∀ g : FundamentalGroup M x, IsOfFinOrder g → g = 1 := fun g hg =>
    Manifold3.eq_one_of_isOfFinOrder_of_irreducible hM hirr hg
  obtain ⟨𝒯, h, hne, hleast⟩ := exists_isTorusDecomposition_nonempty hM hirr hbdM hF
  by_cases h0 : Manifold3.IsTorusDecomposition (𝓡∂ 3) (∅ : Set (Set M))
  · obtain ⟨S⟩ := nonempty_seifertFibration_of_empty hbdM hF h0
    exact hseifert S htf
  replace hleast : ∀ 𝒮 ⊂ 𝒯, ¬ Manifold3.IsTorusDecomposition (𝓡∂ 3) 𝒮 := fun 𝒮 hlt h' => by
    rcases 𝒮.eq_empty_or_nonempty with rfl | hS
    exacts [h0 h', hleast 𝒮 hlt hS h']
  obtain ⟨C, hC⟩ := exists_cut_of_isTorusDecomposition h
  rcases exists_small_sides_or_noncommutative (x₀ := x) hM hirr hbdM h hne hC hleast with
    ⟨y, hy⟩ | ⟨hnc, hadj⟩
  · have := isEmpty_fibreClass_of_small_sides (x₀ := x) hM hirr hbdM h hne hC hleast hy
    exact point inferInstance
  obtain ⟨F⟩ : Nonempty (FibrationChoice M) := ⟨fun _ hP => hP.some⟩
  obtain ⟨fibre, hT, -⟩ := exists_isRigidSplitting hM hirr hbdM h hne hC hleast F hnc hadj
  obtain ⟨s, hs⟩ := exists_finite_edges (x₀ := x) h hC
  refine ⟨Piece x C.surfaceᶜ, inferInstance, C.graph x, Prod.fst '' {d | d ∈ s}, ?_,
    s.finite_toSet.image _, fun v => ?_⟩
  · exact
    { isTree := hT.isTree
      adj_smul := hT.preservesAdj
      commute := fun a b hab g k h1 h2 h3 h4 =>
        hT.commute hab g trivial k trivial h1 h2 h3 h4
      noInversion := hT.noInversion
      exists_dist_le := ⟨4, fun g hg v w hv hw => hT.dist_le_of_fixed trivial
        (fun h1 => hg (by rw [h1]; exact .one)) hv hw⟩
      subsingleton := subsingleton_fibreClass_stabilizer hM hirr hbdM h hne hC }
  · obtain ⟨T, hT'⟩ := hne
    obtain ⟨e⟩ := NormalSurfaces.TorusFamily.nonempty_homeomorph
      (NormalSurfaces.TorusFamily.isIncompressibleTorus_of_mem h hT')
    have hy : (e ((1 : Circle), (1 : Circle)) : M) ∈ C.surface := hC ▸ ⟨T, hT', (e _).2⟩
    have := (C.adj_ends exists_nhds_loops_null
      (Piece.of hy (qmk (PathConnectedSpace.somePath x _)))).nontrivial
    obtain ⟨w, hw⟩ := hT.isTree.connected.preconnected.exists_adj_of_nontrivial v
    obtain ⟨g, hg⟩ := hs v w hw
    exact ⟨g, _, hg, rfl⟩

end UniversalPairing
