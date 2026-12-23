/-
The corner arcs generate the stated SLn skein algebra of an ideal triangle.
-/
import Canon.Lemmas.FurtherTheory.CornerGeneration.Collar
import Canon.Lemmas.FurtherTheory.CornerGeneration.CutLifts
import Canon.Lemmas.FurtherTheory.CornerGeneration.DisjointTriangles
import Canon.Lemmas.FurtherTheory.CornerGeneration.Gluing
import Canon.Lemmas.FurtherTheory.CornerGeneration.LineValues
import Canon.Lemmas.QuantumTrace.SLn.TriangleMapExistence
import Canon.Lemmas.Skein.SLnCounit.HalfPlaneEvaluation
import Canon.Lemmas.Skein.SLnCut.SplittingTheorem

/-!
# The corner arcs generate the skein algebra of an ideal triangle

An ideal triangle is cut along a line parallel to one side into a bigon and a copy of itself.  The
splitting homomorphism can be computed on a web in two ways.  If the web is moved into the bigon,
its parts in the triangle are straight lines, which are products of corner arcs.  If the web is
moved away from the bigon, its parts in the triangle are the web with any states at the side, and
the coefficients, which are values of the quantum trace of the triangle on lines around a corner,
form a triangular matrix with units on the diagonal.  So every web is a combination of lines.

## Main results

* `FurtherTheory.CornerGeneration.adjoin_cornerArcs_eq_top`: the corner arcs generate the stated
  `SLₙ` skein algebra of disjoint ideal triangles.
* `FurtherTheory.CornerGeneration.eq_of_isSLnTriangleMap`: so there is at most one quantum trace of
  the triangle.
-/

open scoped Manifold ContDiff TensorProduct
open Set Function Surface

noncomputable section

namespace FurtherTheory.CornerGeneration

open Skein Skein.SLnTriangle

/-- The position in the corner of the triangle of a line of the bigon. -/
def cornerPos (y : ℝ) : ℝ :=
  1 / 2 + Real.exp y

/-- Lines at different positions go to different positions. -/
theorem injective_cornerPos : Injective cornerPos := fun _ _ h =>
  Real.exp_injective (add_left_cancel h)

/-- The line of the bigon that goes to a line around the corner. -/
theorem move_log_move (a : Line) :
    Line.move (fun y => Real.log (y - 1 / 2)) (Line.move cornerPos a) = a := by
  simp [Line.move, cornerPos]

/-- A web is collared within smaller distances. -/
theorem IsCollared.mono {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] {M : Set ℝ} {X Y : S → ℝ} {n : ℕ} {W : FramedWeb (𝓡∂ 2) S n}
    {δ δ' : ℝ} {A A' : Set Line} (h : IsCollared M X Y W δ A A') (hδ : δ' ≤ δ) :
    IsCollared M X Y W δ' A A' :=
  { h with
    left := fun x hx => h.left x (hx.trans_le hδ)
    right := fun x hx => h.right x (by linarith)
    vertices := fun p hp => ⟨hδ.trans (h.vertices p hp).1, by linarith [(h.vertices p hp).2]⟩ }

/-- In the tensor product with a quantum torus a unit does not annihilate. -/
theorem eq_zero_of_isUnit_tmul {R : Type*} [CommRing R] {q : Rˣ} {Λ : Type*} [AddCommGroup Λ]
    {β : Λ →+ Λ →+ ℤ} {M : Type*} [AddCommGroup M] [Module R M] {u : QuantumTorus R q β}
    (hu : IsUnit u) {x : M} (h : u ⊗ₜ[R] x = 0) : x = 0 := by
  obtain ⟨u, rfl⟩ := hu
  have h1 : (QuantumTorus.basis q β).coord 0 1 = 1 := by
    rw [← QuantumTorus.e_zero, Module.Basis.coord_apply, QuantumTorus.repr_e,
      Finsupp.single_eq_same]
  simpa [h1] using congrArg ((TensorProduct.lid R M).toLinearMap ∘ₗ
    ((QuantumTorus.basis q β).coord 0 ∘ₗ
      LinearMap.mulLeft R (↑u⁻¹ : QuantumTorus R q β)).rTensor M) h

namespace IsTriangleCut

variable {B T : Type} [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace 2) B]
  [IsManifold (𝓡∂ 2) ∞ B] [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]
  [IsManifold (𝓡∂ 2) ∞ T] {oB : Manifold.Orientation (𝓡∂ 2) B}
  {oT : Manifold.Orientation (𝓡∂ 2) T} {τ : IdealTriangulation T Unit (Fin 3)}
  {XB YB : B → ℝ} {PB : ℝ × ℝ → B} {XT YT : T → ℝ} {PT : ℝ × ℝ → T} {pr : B ⊕ T → T}
  {χ : B → T} {n : ℕ} {A : Set Line}

/-- Webs of the bigon can be carried into the corner of the triangle. -/
theorem isPushMap_corner (h : IsTriangleCut oB oT τ XB YB PB XT YT PT pr χ) :
    IsPushMap (𝓡∂ 2) (𝓡∂ 2) (Prod.map χ (id : ℝ → ℝ)) := by
  have hσ : IsSqueeze fun x => x := ⟨contDiff_id, fun x => by simp, rfl, rfl⟩
  have hd : ∀ y, HasDerivAt cornerPos (Real.exp y) y := fun y =>
    (Real.hasDerivAt_exp y).const_add _
  refine h.bigon.isPushMap h.triangle h.contMDiff_corner hσ (fun y => (hd y).differentiableAt)
    (fun y => by rw [(hd y).deriv]; exact (Real.exp_pos y).ne') injective_cornerPos
    (fun z => (h.corner z).1) (fun z => (h.corner z).2) fun x hx y hy hxy => ?_
  have hbd : ∀ z ∈ (𝓡∂ 2).boundary B, χ z ∈ (𝓡∂ 2).boundary T := fun z hz => by
    rw [h.triangle.boundary_iff, (h.corner z).1]
    exact (h.bigon.boundary_iff z).1 hz
  -- both points are on one edge
  have hX : XB x = XB y := by
    have hc := (isPreconnected_connectedComponentIn (F := (𝓡∂ 2).boundary T) (x := χ x)).image XT
      h.triangle.contMDiff_fst.continuous.continuousOn
    have h1 : XB x ∈ XT '' connectedComponentIn ((𝓡∂ 2).boundary T) (χ x) :=
      ⟨χ x, mem_connectedComponentIn (hbd x hx), (h.corner x).1⟩
    have h2 : XB y ∈ XT '' connectedComponentIn ((𝓡∂ 2).boundary T) (χ x) :=
      ⟨χ y, hxy ▸ mem_connectedComponentIn (hbd y hy), (h.corner y).1⟩
    have h3 : (1 / 2 : ℝ) ∉ XT '' connectedComponentIn ((𝓡∂ 2).boundary T) (χ x) := by
      rintro ⟨z, hz, hz'⟩
      rcases (h.triangle.boundary_iff z).1 (connectedComponentIn_subset _ _ hz) with h0 | h0 <;>
        norm_num [h0] at hz'
    rcases (h.bigon.boundary_iff x).1 hx with hx0 | hx0 <;>
      rcases (h.bigon.boundary_iff y).1 hy with hy0 | hy0
    · rw [hx0, hy0]
    · exact absurd (hc.Icc_subset h1 h2 (by norm_num [hx0, hy0])) h3
    · exact absurd (hc.Icc_subset h2 h1 (by norm_num [hx0, hy0])) h3
    · rw [hx0, hy0]
  -- and the edge is connected
  have hq : ∀ t, (XB x, t) ∈ stripRegion ∅ := fun t =>
    ⟨(h.bigon.mem_region x).1, fun _ => notMem_empty _⟩
  have hedge : IsPreconnected ((fun t => PB (XB x, t)) '' univ) :=
    isPreconnected_univ.image _ (h.bigon.contMDiffOn_point.continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn fun t _ => hq t)
  have hsub : (fun t => PB (XB x, t)) '' univ ⊆ (𝓡∂ 2).boundary B := by
    rintro _ ⟨t, -, rfl⟩
    rw [h.bigon.boundary_iff, h.bigon.fst_point _ (hq t)]
    exact (h.bigon.boundary_iff x).1 hx
  exact connectedComponentIn_eq (hedge.subset_connectedComponentIn
    ⟨YB x, mem_univ _, h.bigon.point_coord x⟩ hsub
    ⟨YB y, mem_univ _, by rw [hX]; exact h.bigon.point_coord y⟩)

/-- Lines of the bigon go to lines around the corner. -/
theorem pushWeb_corner_frames (h : IsTriangleCut oB oT τ XB YB PB XT YT PT pr χ)
    {W : FramedWeb (𝓡∂ 2) B n} (hW : W.frames = lineFrames XB YB A) :
    (h.isPushMap_corner.pushWeb W).frames = lineFrames XT YT (Line.move cornerPos '' A) := by
  have hd : ∀ y, HasDerivAt cornerPos (Real.exp y) y := fun y =>
    (Real.hasDerivAt_exp y).const_add _
  have key : ∀ x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (B × ℝ),
      tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map χ (id : ℝ → ℝ)) x ∈
        lineFrames XT YT (Line.move cornerPos '' A) ↔ x ∈ lineFrames XB YB A := fun x =>
    tangentPairMap_mem_lineFrames_iff (g := fun x => x) h.bigon.mdifferentiableAt_fst
      h.bigon.mdifferentiableAt_snd h.triangle.mdifferentiableAt_fst
      h.triangle.mdifferentiableAt_snd (h.contMDiff_corner.mdifferentiableAt (by simp))
      (hasDerivAt_id' _) one_pos (hd _) (Real.exp_pos _).ne' injective_cornerPos
      (.of_forall fun z => (h.corner z).1) (.of_forall fun z => (h.corner z).2)
  show tangentPairMap _ '' W.frames = _
  rw [hW]
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact (key x).2 hx
  · obtain ⟨_, ⟨a, -, rfl⟩, ha, -⟩ := h.triangle.mem_fst_image_lineFrames.1 ⟨y, hy, rfl⟩
    have hq : (XT y.1.1, a.pos) ∈ stripRegion ∅ :=
      ⟨(h.triangle.mem_region _).1, fun _ => notMem_empty _⟩
    have hy1 : χ (PB (XT y.1.1, a.pos)) = y.1.1 := h.triangle.ext
      (by rw [(h.corner _).1, h.bigon.fst_point _ hq])
      (by rw [(h.corner _).2, h.bigon.snd_point _ hq, ha]; rfl)
    obtain ⟨x, rfl⟩ := exists_tangentPairMap_eq h.isPushMap_corner
      ⟨(PB (XT y.1.1, a.pos), y.1.2), Prod.ext hy1 rfl⟩
    exact ⟨x, (key x).1 hy, rfl⟩

/-- The end points of lines around the corner. -/
theorem mem_pushWeb_corner_states (h : IsTriangleCut oB oT τ XB YB PB XT YT PT pr χ)
    {W : FramedWeb (𝓡∂ 2) B n} {a : Line} {x : ℝ} (hx : x = 0 ∨ x = 1) {k : Fin n}
    (hk : (PB (x, a.pos), a.height) ∈ W.states k) :
    (PT (x, (Line.move cornerPos a).pos), (Line.move cornerPos a).height) ∈
      (h.isPushMap_corner.pushWeb W).states k := by
  have hx' : x ∈ Icc (0 : ℝ) 1 := by rcases hx with rfl | rfl <;> simp
  have hB : (x, a.pos) ∈ stripRegion ∅ := ⟨hx', fun _ => notMem_empty _⟩
  have hT : (x, cornerPos a.pos) ∈ stripRegion {1 / 2} :=
    ⟨hx', fun _ => ((lt_add_iff_pos_right _).2 (Real.exp_pos a.pos)).ne'⟩
  refine ⟨_, hk, Prod.ext (h.triangle.ext ?_ ?_) rfl⟩
  · exact (h.corner _).1.trans ((h.bigon.fst_point _ hB).trans (h.triangle.fst_point _ hT).symm)
  · refine (h.corner _).2.trans ?_
    rw [h.bigon.snd_point _ hB]
    exact (h.triangle.snd_point _ hT).symm

variable {R : Type*} [CommRing R] {w : Rˣ}

/-- **Every web of the triangle is in the algebra of the corner arcs.** -/
theorem mk_mem_adjoin (h : IsTriangleCut oB oT τ XB YB PB XT YT PT pr χ) (hn : 2 ≤ n)
    {φ : StatedSLnSkein n oT R (w ^ n) →ₐ[R] FockGoncharovTorus R w τ n}
    (hφ : IsSLnTriangleMap w τ () φ) (U : FramedWeb (𝓡∂ 2) T n) :
    StatedSLnSkein.mk oT R (w ^ n) U ∈ Algebra.adjoin R (cornerArcs n oT (w ^ n) τ) := by
  classical
  have hn0 : 0 < n := by omega
  obtain ⟨U₀, δ₀, A, A', hδ₀, hiso, hU₀⟩ := exists_isCollared h.triangle isClosed_singleton U
  rw [StatedSLnSkein.mk_eq_of_isotopic hiso]
  obtain ⟨δ, hδ, hδ1, hδδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ≤ δ₀ :=
    ⟨min δ₀ 1, lt_min hδ₀ one_pos, min_le_right _ _, min_le_left _ _⟩
  replace hU₀ := hU₀.mono hδδ
  set L := Subalgebra.toSubmodule (Algebra.adjoin R (cornerArcs n oT (w ^ n) τ)) with hL
  obtain ⟨θ, hθ, -⟩ := h.isEdgeGluing.existsUnique_isSLnSplittingHom hn (R := R) (w ^ n)
  obtain ⟨κ, hκ⟩ := exists_algHom_pushWeb (R := R) (n := n) (v := w ^ n) h.isPushMap_corner
    h.contMDiff_corner h.preserves_corner
  have : Nonempty B := ⟨PB (0, 0)⟩
  have : Nonempty T := ⟨PT (0, 0)⟩
  have h₁ := isSummand_inl oB oT
  have h₂ := isSummand_inr oB oT
  obtain ⟨F, hF⟩ := exists_linearMap_tmul_webPart (n := n) (v := w ^ n) h₁ h₂
    isCompl_range_inl_range_inr.disjoint range_inl_union_range_inr
    (φ.toLinearMap ∘ₗ κ.toLinearMap) L.mkQ
  have hfin : ∀ V : FramedWeb (𝓡∂ 2) T n, (V.lifts pr).Nonempty → (V.lifts pr).Finite :=
    fun V hV => by
      obtain ⟨e, -⟩ := h.isCutMap.exists_liftsEquiv hV
      have := (h.isCutMap.finite_crossings hV).to_subtype
      have := Finite.of_equiv _ e
      exact toFinite _
  have hsum : ∀ (V : FramedWeb (𝓡∂ 2) T n) (hV : (V.lifts pr).Nonempty),
      F (θ (StatedSLnSkein.mk oT R (w ^ n) V)) = ∑ W ∈ (hfin V hV).toFinset,
        φ (κ (StatedSLnSkein.mk oB R (w ^ n) (h₁.webPart W))) ⊗ₜ[R]
          L.mkQ (StatedSLnSkein.mk oT R (w ^ n) (h₂.webPart W)) := fun V hV => by
    rw [hθ.2 V hV, finsum_mem_eq_finite_toFinset_sum _ (hfin V hV), map_sum]
    exact Finset.sum_congr rfl fun W _ => hF W
  -- moved into the bigon, a web consists of lines in the triangle
  have hzero : ∀ V : FramedWeb (𝓡∂ 2) T n, IsCollared {1 / 2} XT YT V δ A A' →
      F (θ (StatedSLnSkein.mk oT R (w ^ n) V)) = 0 := by
    intro V hV
    obtain ⟨σ, hσ, hσδ⟩ := exists_isSqueeze_right hδ hδ1
    rw [StatedSLnSkein.mk_eq_of_isotopic (h.triangle.isotopic_pushWeb_squeeze hσ V)]
    have hlines : ∀ x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (T × ℝ), 1 / 2 ≤ XT x.1.1 →
        (x ∈ ((h.triangle.isPushMap_squeeze hσ).pushWeb V).frames ↔ x ∈ lineFrames XT YT A') :=
      fun x hx => h.triangle.mem_pushWeb_squeeze_iff hσ (I := Ioi (1 - δ))
        (fun x hx => hV.right x hx) fun t ht => by
          by_contra hle
          rw [mem_Ioi, not_lt] at hle
          rw [hσδ t (by linarith)] at ht
          linarith
    have hvert : ∀ p ∈ ((h.triangle.isPushMap_squeeze hσ).pushWeb V).vertices, XT p.1 < 1 / 2 := by
      rintro _ ⟨p, hp, rfl⟩
      have := (hV.vertices p hp).2
      refine (h.triangle.fst_squeeze hσ p.1).trans_lt ?_
      rw [hσδ _ (by linarith)]
      linarith
    have hright : ∀ z ∈ range (pr ∘ Sum.inr), 1 / 2 ≤ XT z := by
      rintro _ ⟨y, rfl⟩
      have := (h.triangle.mem_region y).1.1
      refine le_of_le_of_eq ?_ (h.pr_inr y).1.symm
      linarith
    rw [hsum _ (h.lifts_nonempty hn0 hV.injOn_right (fun x hx hx' => (hlines x hx'.ge).1 hx)
      fun p hp => (hvert p hp).ne)]
    refine Finset.sum_eq_zero fun W hW => ?_
    rw [Finite.mem_toFinset] at hW
    have hmem : StatedSLnSkein.mk oT R (w ^ n) (h₂.webPart W) ∈ L :=
      h.mk_mem_adjoin_cornerArcs (w ^ n) hV.finite_right hV.injOn_right hV.pos_notMem
        (h.webPart_frames_eq_lineFrames h.triangle h₂ (fun z => (h.pr_inr z).1)
          (fun z => (h.pr_inr z).2) hW fun x hx => hlines x (hright _ hx))
        (webPart_vertices_eq_empty h₂ hW fun p hp hp' => (hright _ hp').not_gt (hvert p hp))
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero L).2 hmem, TensorProduct.tmul_zero]
  -- the states of a web at the side
  have hq : ∀ y : ℝ, ((0 : ℝ), y) ∈ stripRegion {1 / 2} := fun y =>
    ⟨⟨le_rfl, zero_le_one⟩, fun h0 => absurd h0 zero_ne_one⟩
  have hstate : ∀ V : FramedWeb (𝓡∂ 2) T n, IsCollared {1 / 2} XT YT V δ A A' →
      ∃ s : Line → Fin n, ∀ a ∈ A, (PT (0, a.pos), a.height) ∈ V.states (s a) := by
    intro V hV
    have hex : ∀ a, ∃ k, a ∈ A → (PT (0, a.pos), a.height) ∈ V.states k := fun a => by
      by_cases ha : a ∈ A
      · obtain ⟨x, hx, hx'⟩ := (h.triangle.mem_fst_image_lineFrames
          (p := (PT (0, a.pos), a.height))).2 ⟨a, ha, h.triangle.snd_point _ (hq _), rfl⟩
        obtain ⟨k, hk⟩ := (V.existsUnique_states ⟨x, (hV.left x (by
          rw [hx', h.triangle.fst_point _ (hq _)]; exact hδ)).2 hx, hx'⟩
          ((h.triangle.boundary_iff _).2 (.inl (h.triangle.fst_point _ (hq _))))).exists
        exact ⟨k, fun _ => hk⟩
      · exact ⟨⟨0, hn0⟩, fun ha' => absurd ha' ha⟩
    choose s hs using hex
    exact ⟨s, hs⟩
  have hstate' : ∀ V : FramedWeb (𝓡∂ 2) T n, IsCollared {1 / 2} XT YT V δ A A' →
      ∀ s : Line → Fin n, (∀ a ∈ A, (PT (0, a.pos), a.height) ∈ V.states (s a)) →
      ∀ (k : Fin n) (p : T × ℝ), XT p.1 = 0 →
        (p ∈ V.states k ↔ ∃ a ∈ A, p = (PT (0, a.pos), a.height) ∧ s a = k) := by
    intro V hV s hs k p hp
    constructor
    · intro hk
      obtain ⟨x, hx, hx'⟩ := (V.states_subset hk).1
      obtain ⟨a, ha, h1, h2⟩ := h.triangle.mem_fst_image_lineFrames.1
        ⟨x, (hV.left x (by rw [hx', hp]; exact hδ)).1 hx, rfl⟩
      obtain rfl : p = (PT (0, a.pos), a.height) := by
        rw [← h1, ← h2, hx', ← hp, h.triangle.point_coord]
      exact ⟨a, ha, rfl, (V.existsUnique_states (V.states_subset hk).1
        (V.states_subset hk).2).unique (hs a ha) hk⟩
    · rintro ⟨a, ha, rfl, rfl⟩
      exact hs a ha
  -- moved away from the bigon, a web is a lift of itself
  have key : ∀ (N : ℕ) (V : FramedWeb (𝓡∂ 2) T n) (s : Line → Fin n),
      IsCollared {1 / 2} XT YT V δ A A' →
      (∀ a ∈ A, (PT (0, a.pos), a.height) ∈ V.states (s a)) →
      ∑ a ∈ hU₀.finite_left.toFinset, (s a : ℕ) = N → StatedSLnSkein.mk oT R (w ^ n) V ∈ L := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
    intro V s hV hs hN
    obtain ⟨σ, hσ, hσδ⟩ := exists_isSqueeze_left hδ hδ1
    have hσδ' : ∀ x, δ ≤ x → σ x = (1 + x) / 2 := fun x hx => hσδ x (by linarith)
    have hVv : ∀ p ∈ V.vertices, δ ≤ XT p.1 := fun p hp => (hV.vertices p hp).1
    obtain ⟨W₀, hW₀, hW₀V⟩ := h.exists_webPart_inr_eq hn0 h₂ hσ hδ hσδ hV.injOn_left hV.left hVv
    have hlines : ∀ x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (T × ℝ), XT x.1.1 ≤ 1 / 2 →
        (x ∈ ((h.triangle.isPushMap_squeeze hσ).pushWeb V).frames ↔ x ∈ lineFrames XT YT A) :=
      fun x hx => h.triangle.mem_pushWeb_squeeze_iff hσ (I := Iio δ) (fun x hx => hV.left x hx)
        fun t ht => by
          by_contra hle
          rw [mem_Iio, not_lt] at hle
          rw [hσδ' t hle] at ht
          linarith
    have hleft : ∀ z ∈ range (pr ∘ Sum.inl), XT z ≤ 1 / 2 := by
      rintro _ ⟨y, rfl⟩
      have := (h.bigon.mem_region y).1.2
      refine (h.pr_inl y).1.trans_le ?_
      linarith
    have hpart : ∀ W ∈ ((h.triangle.isPushMap_squeeze hσ).pushWeb V).lifts pr,
        (h₂.webPart W).frames = V.frames ∧ (h₂.webPart W).vertices = V.vertices := fun W hW =>
      ⟨h.webPart_inr_frames h₂ hσ hδ hσδ hV.left hW, h.webPart_inr_vertices h₂ hσ hσδ' hVv hW⟩
    have hcoll : ∀ W ∈ ((h.triangle.isPushMap_squeeze hσ).pushWeb V).lifts pr,
        IsCollared {1 / 2} XT YT (h₂.webPart W) δ A A' := fun W hW =>
      { hV with
        left := fun x hx => (hpart W hW).1 ▸ hV.left x hx
        right := fun x hx => (hpart W hW).1 ▸ hV.right x hx
        vertices := fun p hp => hV.vertices p ((hpart W hW).2 ▸ hp) }
    -- the values of the quantum trace on the parts in the bigon
    have hval : ∀ W ∈ ((h.triangle.isPushMap_squeeze hσ).pushWeb V).lifts pr,
        ∀ t : Line → Fin n, (∀ a ∈ A, (PT (0, a.pos), a.height) ∈ (h₂.webPart W).states (t a)) →
        ((∃ a ∈ A, s a < t a) → φ (κ (StatedSLnSkein.mk oB R (w ^ n) (h₁.webPart W))) = 0) ∧
        ((∀ a ∈ A, s a = t a) →
          IsUnit (φ (κ (StatedSLnSkein.mk oB R (w ^ n) (h₁.webPart W))))) := by
      intro W hW t ht
      have hf := h.webPart_frames_eq_lineFrames (c := 0) h.bigon h₁
        (fun z => by rw [(h.pr_inl z).1, zero_add]) (fun z => (h.pr_inl z).2) hW
        fun x hx => hlines x (hleft _ hx)
      have hv : (h₁.webPart W).vertices = ∅ := by
        refine webPart_vertices_eq_empty h₁ hW ?_
        rintro _ ⟨p, hp, rfl⟩ hp'
        have h1 := hleft _ hp'
        have h2 := hVv p hp
        have h3 := (h.triangle.fst_squeeze hσ p.1).symm.trans_le h1
        rw [hσδ' _ h2] at h3
        linarith
      have hv' : (h.isPushMap_corner.pushWeb (h₁.webPart W)).vertices = ∅ := by
        show _ '' (h₁.webPart W).vertices = ∅
        rw [hv, image_empty]
      rw [hκ]
      have hlog := h.triangleMap_lines hφ (hV.finite_left.image (Line.move cornerPos))
        (s := s ∘ Line.move fun y => Real.log (y - 1 / 2))
        (t := t ∘ Line.move fun y => Real.log (y - 1 / 2)) ?_ ?_ (h.pushWeb_corner_frames hf) hv'
        ?_ ?_
      · simpa only [exists_mem_image, forall_mem_image, comp_apply, move_log_move] using hlog
      · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
        rw [hV.injOn_left ha hb hab]
      · rintro _ ⟨a, -, rfl⟩
        exact lt_add_of_pos_right _ (Real.exp_pos _)
      · rintro _ ⟨a, ha, rfl⟩
        rw [comp_apply, move_log_move]
        refine h.mem_pushWeb_corner_states (.inl rfl) ((h.mem_webPart_inl_states_left h₁ hW).2 ?_)
        rw [h.triangle.pushWeb_squeeze_states hσ]
        exact hs a ha
      · rintro _ ⟨a, ha, rfl⟩
        rw [comp_apply, move_log_move]
        exact h.mem_pushWeb_corner_states (.inr rfl)
          ((h.mem_webPart_inl_states_right h₁ h₂ hW).2 (ht a ha))
    have hF0 := hzero V hV
    rw [StatedSLnSkein.mk_eq_of_isotopic (h.triangle.isotopic_pushWeb_squeeze hσ V),
      hsum _ ⟨W₀, hW₀⟩, Finset.sum_eq_single W₀ ?_
        fun hW => absurd ((Finite.mem_toFinset _).2 hW₀) hW, hW₀V] at hF0
    · exact (Submodule.Quotient.mk_eq_zero L).1 (eq_zero_of_isUnit_tmul
        ((hval W₀ hW₀ s (by rwa [hW₀V])).2 fun _ _ => rfl) hF0)
    intro W hW hne
    rw [Finite.mem_toFinset] at hW
    obtain ⟨t, ht⟩ := hstate _ (hcoll W hW)
    by_cases hlt : ∃ a ∈ A, s a < t a
    · rw [(hval W hW t ht).1 hlt, TensorProduct.zero_tmul]
    push Not at hlt
    obtain ⟨a, ha, hat⟩ : ∃ a ∈ A, t a < s a := by
      by_contra hno
      push Not at hno
      have hts : ∀ a ∈ A, t a = s a := fun a ha => (hlt a ha).antisymm (hno a ha)
      refine hne (h.eq_of_webPart_inr_eq h₂ hW hW₀ ?_)
      rw [hW₀V]
      refine FramedWeb.ext (hpart W hW).1 (hpart W hW).2 (funext fun k => Set.ext fun p => ?_)
      by_cases hb : p.1 ∈ (𝓡∂ 2).boundary T
      · rcases (h.triangle.boundary_iff _).1 hb with hp | hp
        · rw [hstate' _ (hcoll W hW) t ht k p hp, hstate' V hV s hs k p hp]
          exact exists_congr fun a => and_congr_right fun ha => by rw [hts a ha]
        · rw [h.mem_webPart_inr_states h₂ hW hp, h.triangle.pushWeb_squeeze_states hσ]
      · exact iff_of_false (fun hk => hb (FramedWeb.states_subset _ hk).2)
          fun hk => hb (FramedWeb.states_subset _ hk).2
    have hmem := ih _ (hN ▸ Finset.sum_lt_sum (fun b hb => hlt b ((Finite.mem_toFinset _).1 hb))
      ⟨a, (Finite.mem_toFinset _).2 ha, hat⟩) (h₂.webPart W) t (hcoll W hW) ht rfl
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero L).2 hmem, TensorProduct.tmul_zero]
  obtain ⟨s, hs⟩ := hstate U₀ hU₀
  exact key _ U₀ s hU₀ hs rfl

end IsTriangleCut

/-- **The corner arcs generate the stated `SLₙ` skein algebra** of a surface which is cut into ideal
triangles none of whose sides are glued. -/
theorem adjoin_cornerArcs_eq_top {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n) (w : Rˣ)
    {D : Type*} [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
    [IsManifold (𝓡∂ 2) ∞ D] {o : Manifold.Orientation (𝓡∂ 2) D} {F E : Type*} [Finite F]
    {τ : IdealTriangulation D F E} (hτ : τ.IsSmooth (𝓡∂ 2) o)
    (hinj : Injective fun p : F × Fin 3 => τ.side p.1 p.2) :
    Algebra.adjoin R (cornerArcs n o (w ^ n) τ) = ⊤ := by
  refine adjoin_cornerArcs_of_triangle _ ?_ hτ hinj
  obtain ⟨B, _, _, _, oB, XB, YB, PB, XT, YT, PT, pr, χ, h⟩ := exists_isTriangleCut
  have : NeZero n := ⟨by omega⟩
  obtain ⟨ε, hε, -⟩ := SLnCounit.exists_isEvaluation (w ^ n) hn
  obtain ⟨-, -, φ, -, -, hφ⟩ := SLnTriangle.exists_isSLnTriangleMap hn w hε
  refine eq_top_iff.2 fun x _ => ?_
  have hx : x ∈ Submodule.span R (range (StatedSLnSkein.mk (n := n) ModelTriangle.orientation.{0} R
      (w ^ n))) := StatedSLnSkein.span_range_mk (n := n) (o := ModelTriangle.orientation.{0})
        (w ^ n) ▸ Submodule.mem_top
  refine (Submodule.span_le (p := Subalgebra.toSubmodule (Algebra.adjoin R (cornerArcs n
    ModelTriangle.orientation.{0} (w ^ n) ModelTriangle.triangulation.{0})))).2 ?_ hx
  rintro _ ⟨W, rfl⟩
  exact h.mk_mem_adjoin hn hφ W

/-- **The quantum trace of disjoint ideal triangles is unique**: at most one algebra homomorphism
takes on the corner arcs of every face the values of the quantum trace. -/
theorem eq_of_isSLnTriangleMap {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n) {w : Rˣ}
    {D : Type*} [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
    [IsManifold (𝓡∂ 2) ∞ D] {o : Manifold.Orientation (𝓡∂ 2) D} {F E : Type*} [Fintype F]
    {τ : IdealTriangulation D F E} (hτ : τ.IsSmooth (𝓡∂ 2) o)
    (hinj : Injective fun p : F × Fin 3 => τ.side p.1 p.2)
    {φ ψ : StatedSLnSkein n o R (w ^ n) →ₐ[R] FockGoncharovTorus R w τ n}
    (hφ : ∀ f, IsSLnTriangleMap w τ f φ) (hψ : ∀ f, IsSLnTriangleMap w τ f ψ) : φ = ψ := by
  have h {χ : StatedSLnSkein n o R (w ^ n) →ₐ[R] FockGoncharovTorus R w τ n}
      (hχ : ∀ f, IsSLnTriangleMap w τ f χ) (f : F) :=
    (FurtherNotions.SLnTriangleMap.iff_hasArcValues.1 (hχ f)).2.2
  refine AlgHom.ext_of_adjoin_eq_top (adjoin_cornerArcs_eq_top hn w hτ hinj) ?_
  rintro _ ⟨f, k, l, s, t, W, hkl, hW, rfl⟩
  obtain rfl | rfl :=
    (by decide : ∀ k l : Fin 3, k ≠ l → l = k + 2 ∨ k = l + 2) k l hkl
  · exact ((h hφ f k s t W).1 hW).trans ((h hψ f k s t W).1 hW).symm
  · exact ((h hφ f l t s W).2 hW).trans ((h hψ f l t s W).2 hW).symm

end FurtherTheory.CornerGeneration
