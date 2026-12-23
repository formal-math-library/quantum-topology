/-
Disc systems of a sutured piece and systems of properly embedded discs.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.Links2.DiscSystem.LevelDisc
import Canon.Lemmas.Links2.TopManifold.BoundaryOpen
import Canon.Lemmas.TopManifold.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossings.OneSided
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Splitting
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.SheetComponents
import Canon.Published2.DiscSystem

/-!
# Disc systems of a sutured piece

In the proofs a disc system of a piece of a three-manifold is a smooth map `ψ` that sends the piece
to the unit circle: the sheet `ψ = 1` is transversal to the edge of the piece, and its components
are discs.  For a transversal map this says that the sheet is an official system of disjoint discs,
properly embedded in the piece, which is a 3-manifold with the edge as its boundary: a flow across
the sheet that keeps the edge thickens the discs, and a compact sheet has finitely many of them.

## Main definitions and results

* `Published2.Links.DiscSystem.IsTransversalMap`: the transversal maps.
* `Published2.Links.DiscSystem.isTopologicalManifold_side`: a piece is a 3-manifold.
* `Published2.Links.DiscSystem.IsTransversalMap.exists_isOpenEmbedding`: the thickened discs.
* `Published2.Links.DiscSystem.isDiscSystem_iff`: the two notions agree.
-/

open Set Function Topology Metric Canon Canon.Sutured
open scoped Manifold ContDiff

namespace Published2.Links.DiscSystem

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The smooth map `ψ` to the plane sends the piece `P` to the unit circle, and its sheet `ψ = 1` is
a regular level that crosses the edge of the piece transversally. -/
structure IsTransversalMap (P : Piece N) (ψ : N → ℂ) : Prop where
  /-- The map is smooth. -/
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ ψ
  /-- The piece goes to the unit circle. -/
  norm_eq_one : ∀ x ∈ P.side, ‖ψ x‖ = 1
  /-- The sheet is regular. -/
  regular : ∀ x ∈ P.sheet ψ, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (ψ y).im) x ≠ 0
  /-- The sheet is transversal to the edge. -/
  transverse_edge : ∀ x ∈ P.sheet ψ, P.height x = 0 →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, (ψ y).im)) x)

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] {P : Piece N} {ψ : N → ℂ}

/-- The sheet of a transversal map is a surface whose boundary is its part on the edge. -/
theorem IsTransversalMap.isSurface (h : IsTransversalMap P ψ) :
    IsTopologicalManifoldWithBoundary 2 (P.sheet ψ) ∧
      manifoldBoundary 2 (P.sheet ψ) = {x : P.sheet ψ | P.height x = 0} := by
  have him : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (ψ y).im :=
    Complex.imCLM.contMDiff.comp h.contMDiff
  refine isTopologicalManifoldWithBoundary_levelPart (O := {x | 0 < (ψ x).re}) P.isCompactSide him
    (isOpen_lt continuous_const (Complex.continuous_re.comp h.contMDiff.continuous)) ?_
    (P.isCompact_side.inter_right (isClosed_singleton.preimage h.contMDiff.continuous)) h.regular
    fun x hx h0 => surjective_mfderiv_swap_pair (him.mdifferentiableAt (by simp))
      (P.isCompactSide.contMDiff.mdifferentiableAt (by simp)) (h.transverse_edge x hx h0)
  ext x
  constructor
  · rintro ⟨hx, h1⟩
    simp [h1, hx]
  · rintro ⟨hre, hx, him⟩
    have h1 := h.norm_eq_one x hx
    refine ⟨hx, Complex.ext ?_ him⟩
    have hre' : ψ x = (ψ x).re := Complex.ext rfl him
    rw [hre', Complex.norm_real, Real.norm_of_nonneg hre.le] at h1
    exact h1

/-- The piece without its sutures. -/
private def unmarked (P : Piece N) : Piece N where
  height := P.height
  sign _ := 2
  filled := ∅
  isCompactSide := P.isCompactSide
  contMDiff_sign := contMDiff_const
  transverse _ _ h := absurd h (by norm_num)
  isConnected := P.isConnected
  filled_subset := empty_subset _
  filled_components _ h := h.elim

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- A transversal map cuts the piece without its sutures along a sheet. -/
private theorem IsTransversalMap.isSheet (h : IsTransversalMap P ψ) :
    (unmarked P).IsSheet ψ where
  contMDiff := h.contMDiff
  norm_eq_one := h.norm_eq_one
  regular x hx h1 := h.regular x ⟨hx, h1⟩
  transverse x hx h1 := h.transverse_edge x ⟨hx.ge, h1⟩ hx
  transverse_sutures _ _ h := absurd h two_ne_zero
  ne_one_of_filled _ h := h.elim

/-- A piece is a 3-manifold whose boundary is its edge. -/
theorem isTopologicalManifold_side (P : Piece N) : TopManifold.IsTopologicalManifold 3 P.side ∧
    TopManifold.boundary 3 P.side = {x : P.side | P.height x = 0} := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨_, -, -, hbd, -⟩ := P.isCompactSide.exists_sideManifold
  have h : IsTopologicalManifoldWithBoundary 3 {x // 0 ≤ P.height x} :=
    ⟨inferInstance, IsEmbedding.subtypeVal.secondCountableTopology,
      fun x => ⟨chartAt _ x, mem_chart_source _ x⟩⟩
  exact ⟨.ofOther h, (TopManifold.boundary_eq_other_of_other h).trans hbd⟩

/-- A disc of the sheet, with its rim on the edge of the piece, is the level `0` of an open solid
cylinder in the piece. -/
theorem IsTransversalMap.exists_isOpenEmbedding (h : IsTransversalMap P ψ)
    {f : closedBall (0 : ℂ) 1 → N} (hf : IsEmbedding f) (hS : ∀ z, f z ∈ P.sheet ψ)
    (hE : ∀ z, f z ∈ P.edge ↔ ‖(z : ℂ)‖ = 1) :
    ∃ g : closedBall (0 : ℂ) 1 × ℝ → P.side, IsOpenEmbedding g ∧ ∀ z, (g (z, 0) : N) = f z := by
  obtain ⟨G, Y, η, hG, hη, hGη⟩ := h.isSheet.exists_sheet_flow
  obtain ⟨r, hr, hGr⟩ := exists_pos_forall_abs_le hGη
  let u : ℝ → ℝ := fun t => orderIsoIooNegOneOne ℝ t
  have hu : Continuous u := continuous_subtype_val.comp (orderIsoIooNegOneOne ℝ).continuous
  have hu0 : u 0 = 0 := by simp [u, orderIsoIooNegOneOne, codRestrict]
  have hui : Injective u := Subtype.val_injective.comp (orderIsoIooNegOneOne ℝ).injective
  have hrt (t : ℝ) : |r * u t| ≤ r := by
    rw [abs_mul, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (abs_lt.2 (orderIsoIooNegOneOne ℝ t).2).le
  have key (p : closedBall (0 : ℂ) 1 × ℝ) := hGr (r * u p.2) (hrt p.2) (f p.1) (hS p.1).1
    (by simp [(hS p.1).2, hη.le]) (by simp [(hS p.1).2])
  have him (p : closedBall (0 : ℂ) 1 × ℝ) : (ψ (G (r * u p.2) (f p.1))).im = r * u p.2 := by
    rw [(key p).1, (hS p.1).2, Complex.one_im, zero_add]
  have hheight (p : closedBall (0 : ℂ) 1 × ℝ) : 0 ≤ P.height (G (r * u p.2) (f p.1)) ∧
      (P.height (G (r * u p.2) (f p.1)) = 0 ↔ P.height (f p.1) = 0) := by
    obtain ⟨-, -, h1, h2⟩ := key p
    rcases le_or_gt (P.height (f p.1)) η with hp | hp
    · rw [show P.height _ = P.height _ from h1 hp]
      exact ⟨(hS p.1).1, .rfl⟩
    · have h3 : η / 2 < P.height (G (r * u p.2) (f p.1)) := h2 hp
      exact ⟨by linarith, by constructor <;> intro h4 <;> linarith⟩
  let g : closedBall (0 : ℂ) 1 × ℝ → P.side := fun p => ⟨G (r * u p.2) (f p.1), (hheight p).1⟩
  have hg : Continuous g := (hG.contMDiff.continuous.comp
    (f := fun p : closedBall (0 : ℂ) 1 × ℝ => (r * u p.2, f p.1))
      (by have := hf.continuous; fun_prop)).subtype_mk _
  have hinj : Injective g := fun p p' hp => by
    have hp : G (r * u p.2) (f p.1) = G (r * u p'.2) (f p'.1) := congrArg Subtype.val hp
    have h2 : r * u p.2 = r * u p'.2 :=
      (him p).symm.trans ((congrArg (fun y => (ψ y).im) hp).trans (him p'))
    have h1 := congrArg (G (-(r * u p.2))) hp
    rw [← h2, ← hG.map_add, ← hG.map_add, neg_add_cancel, hG.map_zero, hG.map_zero] at h1
    exact Prod.ext (hf.injective h1) (hui (mul_left_cancel₀ hr.ne' h2))
  obtain ⟨hM, hB⟩ := isTopologicalManifold_side P
  refine ⟨g, .of_continuous_injective_isOpenMap hg hinj (isOpenMap_of_preimage_boundary (n := 3)
    (fun p => ?_) hM hg hinj (ext fun p => ?_)), fun z => ?_⟩
  · exact ((TopManifold.isTopologicalManifold_complexClosedBall.prod_one
      TopManifold.isTopologicalManifold_real).2.2 p).imp id fun ⟨_, Φ, hΦ⟩ => ⟨Φ, hΦ⟩
  · rw [Published2.DiscSystem.boundary_cylinder, mem_preimage, hB]
    exact (hheight p).2.trans (hE p.1)
  · simp [g, hu0, hG.map_zero]

/-- A compact set whose components are open in it has finitely many of them. -/
private theorem finite_components {X : Type*} [TopologicalSpace X] {A : Set X} (hA : IsCompact A)
    [LocallyConnectedSpace A] : (connectedComponentIn A '' A).Finite := by
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA
  have : DiscreteTopology (ConnectedComponents A) :=
    ConnectedComponents.discreteTopology_iff.2 fun _ => isOpen_connectedComponent
  have : Finite (ConnectedComponents A) := finite_of_compact_of_discrete
  refine (finite_range fun c : ConnectedComponents A =>
    Subtype.val '' (ConnectedComponents.mk ⁻¹' {c})).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨ConnectedComponents.mk ⟨x, hx⟩, ?_⟩
  beta_reduce
  rw [connectedComponents_preimage_singleton, connectedComponentIn_eq_image hx]

/-- **The disc systems agree**: for every piece of a three-manifold, a map is a disc system in the
sense of the proofs exactly when it is transversal and its sheet is an official system of disjoint,
properly embedded discs of the piece, which is a 3-manifold with the edge as its boundary. -/
theorem isDiscSystem_iff :
    P.IsDiscSystem ψ ↔ IsTransversalMap P ψ ∧
      Published2.DiscSystem.IsDiscSystem (Subtype.val ⁻¹' P.sheet ψ : Set P.side) := by
  have hA : Subtype.val '' (Subtype.val ⁻¹' P.sheet ψ : Set P.side) = P.sheet ψ := by
    rw [Subtype.image_preimage_coe]
    exact inter_eq_right.2 fun x hx => hx.1
  have hcomp (x : P.side) (hx : (x : N) ∈ P.sheet ψ) :
      Subtype.val '' connectedComponentIn (Subtype.val ⁻¹' P.sheet ψ) x =
        connectedComponentIn (P.sheet ψ) x := by
    rw [Published2.DiscSystem.image_connectedComponentIn IsEmbedding.subtypeVal hx, hA]
  constructor
  · intro h
    have ht : IsTransversalMap P ψ := ⟨h.contMDiff, h.norm_eq_one, h.regular, h.transverse_edge⟩
    obtain ⟨hM, hB⟩ := ht.isSurface
    have := hM.locallyPathConnectedSpace
    have key : ∀ x ∈ (Subtype.val ⁻¹' P.sheet ψ : Set P.side),
        ∃ g : closedBall (0 : ℂ) 1 × ℝ → P.side, IsOpenEmbedding g ∧
          (range fun z => g (z, 0)) = connectedComponentIn (Subtype.val ⁻¹' P.sheet ψ) x := by
      intro x (hx : (x : N) ∈ P.sheet ψ)
      obtain ⟨e⟩ := h.isDisc x hx
      have hsub : connectedComponentIn (P.sheet ψ) x ⊆ P.sheet ψ := connectedComponentIn_subset _ _
      obtain ⟨g, hg, hgf⟩ := ht.exists_isOpenEmbedding
        (IsEmbedding.subtypeVal.comp e.symm.isEmbedding) (fun z => hsub (e.symm z).2) fun z => by
          have hrange : range (inclusion hsub) = connectedComponent (⟨x, hx⟩ : P.sheet ψ) := by
            rw [range_inclusion, connectedComponentIn_eq_image hx]
            exact Subtype.val_injective.preimage_image _
          have hι : IsOpenEmbedding (inclusion hsub) :=
            ⟨IsEmbedding.inclusion hsub, hrange ▸ isOpen_connectedComponent⟩
          have hz : (inclusion hsub (e.symm z)) ∈ manifoldBoundary 2 (P.sheet ψ) ↔
              P.height (e.symm z) = 0 := by
            rw [hB]
            rfl
          rw [← Frame.mem_manifoldBoundary_disc_iff, ← image_manifoldBoundary e.symm.symm,
            Homeomorph.image_symm]
          exact hz.symm.trans (mem_manifoldBoundary_iff_of_isOpenEmbedding hι _)
      refine ⟨g, hg, Subtype.val_injective.image_injective ?_⟩
      rw [hcomp x hx, ← range_comp]
      exact (congrArg range (funext hgf)).trans
        ((e.symm.surjective.range_comp Subtype.val).trans Subtype.range_coe)
    refine ⟨ht, fun x hx => ?_, fun x hx => ?_, ?_⟩
    · obtain ⟨g, hg, hr⟩ := key x hx
      exact hr ▸ Published2.DiscSystem.isProperDisc_range hg
    · obtain ⟨g, hg, hr⟩ := key x hx
      exact Published2.DiscSystem.exists_neighbourhood_of_isOpenEmbedding hg hr
    · have hc : IsCompact (P.sheet ψ) := P.isCompact_side.inter_right
        (isClosed_singleton.preimage h.contMDiff.continuous)
      have : Finite (connectedComponentIn (Subtype.val ⁻¹' P.sheet ψ : Set P.side) ''
          (Subtype.val ⁻¹' P.sheet ψ)) := by
        refine Finite.of_finite_image ((finite_components hc).subset ?_)
          Subtype.val_injective.image_injective.injOn
        rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, (hcomp x hx).symm⟩
      exact locallyFinite_of_finite _
  · rintro ⟨h, h'⟩
    refine ⟨h.contMDiff, h.norm_eq_one, h.regular, h.transverse_edge, fun x hx => ?_⟩
    obtain ⟨f, hf, hr, -⟩ := h'.isProperDisc ⟨x, hx.1⟩ hx
    refine ⟨((IsEmbedding.subtypeVal.comp hf).toHomeomorph.trans (.setCongr ?_)).symm⟩
    rw [range_comp, hr, hcomp ⟨x, hx.1⟩ hx]

end Published2.Links.DiscSystem
