/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Supplements.GraphHQFT.Tiles.Exists
import Canon.Lemmas.Manifold.FiniteComplementJoined
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Frame
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.TileTurn
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Tiles.Existence
import Canon.Lemmas.FurtherProofs.Exterior.PointExtension

/-!
# Coloured surfaces have frames

## Main results

* `FurtherTheory.GraphHQFT.exists_isRimPattern`: surfaces with tiles have patterns.
* `FurtherTheory.GraphHQFT.nonempty_frame`: coloured surfaces have frames.
-/

open Set Function Filter Metric Topology CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT
open HQFT.StateSum
open Manifold.WhitneyPlane (oPlane)
open FurtherTheorems.GraphHQFT (closedTile exists_homeomorph_transplants exists_isTilePattern_of_tiles
  exists_tile exists_tileCharts tilePlace unitTile)
open FieldTheoryResults.CutExterior (mem_square_iff norm_slitOffset slitOffset squared
  squareMove_eq_squared squareMove_mem_square_iff)
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

open TileTurn

/-- **Surfaces with tiles have patterns.** -/
theorem exists_isRimPattern {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    (o : Manifold.Orientation (𝓡 2) S) {ι : Type} [Finite ι] {τ : ι → ℝ × ℝ → S}
    {U : ι → Set (ℝ × ℝ)} (hU : ∀ i, IsOpen (U i)) (hUt : ∀ i, closedTile ⊆ U i)
    (hτ : ∀ i, ContinuousOn (τ i) (U i)) (hτi : ∀ i, InjOn (τ i) (U i))
    (hd : Pairwise fun i j => Disjoint (τ i '' closedTile) (τ j '' closedTile))
    (hτs : ∀ i, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (τ i) (1 / 2, 0)) {ε : ι → Bool}
    (hτo : ∀ i, oPlane.PreservesAt (if ε i then o else -o) (τ i) (1 / 2, 0)) :
    ∃ (T : Type) (_ : Finite T) (tri : T → C(stdSimplex ℝ (Fin 3), S)) (positive : T → Bool)
      (mate : T × Fin 3 → Option (T × Fin 3)) (side : ι × Bool → T × Fin 3),
      IsRimPattern τ ε tri positive mate side := by
  obtain ⟨T, hT, tri, positive, mate, side, h⟩ :=
    exists_isTilePattern_of_tiles o hU hUt hτ hτi hd hτs hτo
  obtain ⟨C, hC, hCd, hCt⟩ := exists_tileCharts hU hUt hτ hτi hd
  obtain ⟨H, hH⟩ := exists_homeomorph_transplants hC hCd (fun _ => TileTurn.turn)
    (K := fun _ => closedBall 0 (6 / 25)) (fun _ => isCompact_closedBall _ _) fun _ x hx =>
      turn_of_ge (not_le.1 (mem_closedBall_zero_iff.not.1 hx)).le
  have hopen : ∀ i, τ i '' Ioo 0 1 ×ˢ Ioo (-1) 1 =
      C i '' {o | |o.re| < 1 / 8 ∧ |o.im| < 1 / 8} := fun i => by
    ext m
    constructor
    · rintro ⟨⟨x, y⟩, ⟨⟨h₁, h₂⟩, h₃, h₄⟩, rfl⟩
      simp only at h₁ h₂ h₃ h₄
      have hx : |(x - 1 / 2) / 4| < 1 / 8 := abs_lt.2 ⟨by linarith, by linarith⟩
      have hy : |-y / 8| < 1 / 8 := abs_lt.2 ⟨by linarith, by linarith⟩
      refine ⟨⟨(x - 1 / 2) / 4, -y / 8⟩, ⟨hx, hy⟩, ?_⟩
      rw [hCt i _ hx.le hy.le]
      refine congrArg (τ i) (Prod.ext ?_ ?_) <;> simp only [tilePlace] <;> ring
    · rintro ⟨o, ⟨h₁, h₂⟩, rfl⟩
      refine ⟨tilePlace o, ?_, (hCt i o h₁.le h₂.le).symm⟩
      rw [abs_lt] at h₁ h₂
      exact ⟨⟨by simp only [tilePlace]; linarith, by simp only [tilePlace]; linarith⟩,
        by simp only [tilePlace]; linarith, by simp only [tilePlace]; linarith⟩
  refine ⟨T, hT, fun t => (H : C(S, S)).comp (tri t), positive, mate, side,
    { mate_symm := h.mate_symm
      mate_ne := h.mate_ne
      mate_eq_none := h.mate_eq_none
      side_injective := h.side_injective
      tri_edge := fun a b hab q => congrArg H (h.tri_edge a b hab q)
      direction := h.direction
      glued := fun z z' hz => h.glued z z' (H.injective hz)
      iUnion_range := ?_
      tri_side := fun i κ u => ?_
      direction_side := h.direction_side }⟩
  · have : ∀ i, H '' (τ i '' Ioo 0 1 ×ˢ Ioo (-1) 1) = τ i '' Ioo 0 1 ×ˢ Ioo (-1) 1 := fun i => by
      rw [hopen, image_image]
      simp only [hH]
      rw [← image_image (C i) TileTurn.turn]
      congr 1
      ext o
      rw [← TileTurn.turn.coe_toEquiv, Equiv.image_eq_preimage_symm]
      exact (turn_lt_iff (TileTurn.turn.symm o)).symm.trans (by simp)
    calc ⋃ t, range ((H : C(S, S)).comp (tri t)) = H '' ⋃ t, range (tri t) := by
          rw [image_iUnion]
          exact iUnion_congr fun t => range_comp H (tri t)
      _ = (⋃ i, τ i '' Ioo 0 1 ×ˢ Ioo (-1) 1)ᶜ := by
          rw [h.iUnion_range, image_compl_eq H.bijective, image_iUnion]
          simp only [this]
  · have hs := mem_square_iff.1 ((squareMove_mem_square_iff (slitOffset κ u)).2
      (norm_slitOffset κ u).le)
    rw [squareMove_eq_squared (norm_slitOffset κ u)] at hs
    have ht := (turn_mem_iff _).2 hs
    show H (tri (side (i, κ)).1 _) = _
    rw [h.tri_side]
    show H (τ i (tilePlace (squared (slitOffset κ u)))) = _
    rw [← hCt i _ hs.1 hs.2, hH, hCt i _ ht.1 ht.2, tilePlace_turn]
    rfl

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- The line to the middle of a tile arrives there from the direction of the second coordinate. -/
theorem tendsto_middleLine {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] {f : ℝ × ℝ → M}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f (1 / 2, 0)) {m : M}
    (hm : f (1 / 2, 0) = m) {v : Module.Ray ℝ (TangentSpace (𝓡 2) m)}
    (h : SameRay ℝ (show EuclideanSpace ℝ (Fin 2) from
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f (1 / 2, 0) ((0, 1) : ℝ × ℝ))
        (show EuclideanSpace ℝ (Fin 2) from v.someVector))
    (h₀ : (show EuclideanSpace ℝ (Fin 2) from
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f (1 / 2, 0) ((0, 1) : ℝ × ℝ)) ≠ 0) :
    Tendsto (fun s : I => f (1 / 2, 1 - s)) (𝓝[<] 1) (approach m v) := by
  subst hm
  have hl : HasFDerivAt (fun z : ℝ => ((1 / 2, z) : ℝ × ℝ)) (ContinuousLinearMap.inr ℝ ℝ ℝ) 0 :=
    (hasFDerivAt_const (1 / 2 : ℝ) (0 : ℝ)).prodMk (hasFDerivAt_id _)
  have hg : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 2) (fun z : ℝ => f (1 / 2, z)) 0 _ :=
    HasMFDerivAt.comp (0 : ℝ) hf.hasMFDerivAt hl.hasMFDerivAt
  let D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f (1 / 2, 0)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)
  have hD : HasFDerivWithinAt (fun z => extChartAt (𝓡 2) (f (1 / 2, 0)) (f (1 / 2, z))) D
    (range 𝓘(ℝ, ℝ)) 0 := hg.2
  rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at hD
  have hu : Tendsto (fun s : I => (1 - s : ℝ)) (𝓝[<] 1) (𝓝 0) :=
    ((by fun_prop : Continuous fun s : I => (1 - s : ℝ)).tendsto' _ _ (sub_self 1)).mono_left
      nhdsWithin_le_nhds
  have hv : NormedSpace.normalize (D 1) =
      NormedSpace.normalize (show EuclideanSpace ℝ (Fin 2) from v.someVector) := by
    obtain ⟨r, hr, e⟩ := h.exists_pos_right h₀ v.someVector_ne_zero
    exact (congrArg (NormedSpace.normalize (V := EuclideanSpace ℝ (Fin 2))) e).trans
      (NormedSpace.normalize_smul_of_pos hr _)
  refine tendsto_inf.2 ⟨hg.1.tendsto.comp hu, tendsto_comap_iff.2 ?_⟩
  rw [← hv]
  refine tendsto_normalize hD hu (v := (1 : ℝ)) ?_ h₀
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : (0 : ℝ) < 1 - s := sub_pos.2 hs
  simp [NormedSpace.normalize, abs_of_pos hs', hs'.ne']

namespace Tiles

variable {M : MarkedSurface X x} (T : Tiles M)

theorem continuous_middleLine (a : M.marks) : Continuous fun s : I => T.tile a (1 / 2, 1 - s) := by
  obtain ⟨U, -, hU, hs, -⟩ := T.isTile a
  refine hs.continuousOn.comp_continuous (by fun_prop) fun s => hU ⟨by norm_num, ?_, ?_⟩
  · linarith [s.2.2]
  · linarith [s.2.1]

theorem tendsto_tile (a : M.marks) : Tendsto (fun s : I => T.tile a (1 / 2, 1 - s)) (𝓝[<] 1)
    (approach (a : M.M) (M.direction a)) := by
  obtain ⟨U, hU, hbU, hs, -, ho⟩ := T.isTile a
  have hc : ((1 / 2, 0) : ℝ × ℝ) ∈ U := hbU ⟨by norm_num, by norm_num⟩
  refine tendsto_middleLine ((hs.contMDiffAt (hU.mem_nhds hc)).mdifferentiableAt (by simp))
    (T.tile_mark a) (T.tile_direction a) fun h => ?_
  obtain ⟨A, hA, -⟩ := ho _ hc
  exact one_ne_zero (congrArg Prod.snd
    (A.injective (((hA (0, 1)).trans h).trans (map_zero A).symm)))

/-- A path to the middle of the front of a tile, continued to the marked point. -/
def arrival {p : M.Point} {a : M.marks} (δ : Path p.1 (T.front a)) : M.Arrival p a :=
  ⟨(δ.map continuous_subtype_val).trans ⟨⟨_, T.continuous_middleLine a⟩,
      congrArg (fun z => T.tile a (1 / 2, z)) (sub_zero 1),
      (congrArg (fun z => T.tile a (1 / 2, z)) (sub_self 1)).trans (T.tile_mark a)⟩,
    MarkedSurface.trans_notMem δ fun t ht => T.tile_notMem a ⟨by norm_num, by
      dsimp only
      exact ⟨by linarith [t.2.2], by linarith [t.2.1]⟩⟩ fun h =>
        (sub_pos.2 (show (t : ℝ) < 1 from ht)).ne' (Prod.ext_iff.1 h).2,
    MarkedSurface.tendsto_trans _ (T.tendsto_tile a)⟩

theorem leads_arrival {p : M.Point} {a : M.marks} (δ : Path p.1 (T.front a)) :
    T.Leads (.mk δ) (T.arrival δ).track := by
  refine ⟨δ, _, rfl, rfl, fun t ht => ?_, fun t ht => ?_⟩
  · refine (Path.trans_apply _ _ _).trans ((dif_pos ht).trans ?_)
    exact congrArg Subtype.val (δ.extend_apply _).symm
  · refine (Path.trans_apply _ _ _).trans ?_
    split_ifs with h
    · have e : (t : ℝ) = 1 / 2 := le_antisymm h ht
      refine (congrArg (fun s => (δ s : M.M)) (show _ = (1 : I) from Subtype.ext ?_)).trans
        ((congrArg Subtype.val δ.target).trans ?_)
      · show 2 * (t : ℝ) = 1
        linarith
      · show T.tile a (1 / 2, 1) = _
        rw [e]
        norm_num
    · show T.tile a (1 / 2, 1 - (2 * (t : ℝ) - 1)) = _
      ring_nf

theorem front_injective : Injective T.front := fun a b h => by
  by_contra hab
  have hf : ((1 / 2, 1) : ℝ × ℝ) ∈ unitTile := ⟨by norm_num, by norm_num⟩
  exact (T.tile_disjoint hab).ne_of_mem (mem_image_of_mem _ hf) (mem_image_of_mem _ hf)
    (congrArg Subtype.val h)

variable (M) in
/-- Every point off the marked points is joined to a base point. -/
theorem exists_point (q : ↥M.marksᶜ) : ∃ p : M.Point, Nonempty (Path p.1 q) := by
  obtain ⟨p, ⟨hp, hpq⟩, -⟩ := M.existsUnique_basepoint q
  have hpm : p ∉ M.marks := fun h => disjoint_left.1 M.disjoint_marks h hp
  have hE : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis]
    norm_num
  obtain ⟨δ, hδ⟩ := Manifold.joinedIn_compl_finite hE M.finite_marks hpm q.2
    (by rw [← connectedComponent_eq hpq]; exact mem_connectedComponent)
  exact ⟨⟨⟨p, hpm⟩, hp⟩, ⟨⟨fun s => ⟨δ s, hδ s⟩, δ.continuous.subtype_mk _⟩,
    Subtype.ext δ.source, Subtype.ext δ.target⟩⟩

end Tiles

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {γ : Grading G C} {S : BraidedGCrossed k G γ.GCentre} {T : PointedEilenbergMacLaneOne G X x}

/-- **Coloured surfaces have frames.** -/
instance nonempty_frame (M : ColouredSurface S T.fundamentalGroupEquiv) : Nonempty (Frame M) := by
  have := T.isEilenbergMacLaneOne.1
  obtain ⟨τ⟩ := nonempty_tiles M.toMarkedSurface
  have := M.finite_marks.to_subtype
  choose U hU hUt hs hi ho using τ.isTile
  have hc : ∀ a, ((1 / 2, 0) : ℝ × ℝ) ∈ U a := fun a => hUt a ⟨by norm_num, by norm_num⟩
  obtain ⟨Tri, hTri, tri, positive, mate, side, h⟩ := exists_isRimPattern
    (-M.orientation.toOrientation) hU hUt (fun a => (hs a).continuousOn) hi τ.tile_disjoint
    (fun a => (ho a _ (hc a)).isLocalDiffeomorphAt BoundarylessManifold.isInteriorPoint
      (Filter.eventually_of_mem ((hU a).mem_nhds (hc a)) fun q hq => (hs a).contMDiffAt
        ((hU a).mem_nhds hq))) (ε := M.sign) fun a => by
      have h : oPlane.PreservesAt (bif M.sign a then -M.orientation.toOrientation
        else M.orientation.toOrientation) (τ.tile a) (1 / 2, 0) := ho a _ (hc a)
      cases e : M.sign a <;> simpa [e, Manifold.Orientation.neg_neg] using h
  obtain ⟨g, hg⟩ := Quotient.exists_rep M.mapClass
  choose p hp using fun a => Tiles.exists_point M.toMarkedSurface (τ.front a)
  let way a : Path.Homotopic.Quotient (p a).1 (τ.front a) := .mk (hp a).some
  have hpath : ∀ q : ↥M.marksᶜ, ∃ P : Path (g.1 q) x, ∀ a (e : τ.front a = q),
      Path.Homotopic.Quotient.mk P =
        (((way a).map g.1).cast (g.2 _ (p a).2).symm (congrArg g.1 e).symm).symm := by
    intro q
    by_cases hq : ∃ a, τ.front a = q
    · obtain ⟨a, rfl⟩ := hq
      obtain ⟨P, hP⟩ := Quotient.exists_rep
        (((way a).map g.1).cast (g.2 _ (p a).2).symm rfl).symm
      refine ⟨P, fun b e => ?_⟩
      obtain rfl := τ.front_injective e
      exact hP
    · exact ⟨PathConnectedSpace.somePath _ _, fun a e => absurd ⟨a, e⟩ hq⟩
  choose P hP using hpath
  exact ⟨{ toTiles := τ
           map := ⟨g, hg⟩
           Tri := Tri
           finite := hTri
           tri := tri
           positive := positive
           mate := mate
           side := side
           isRimPattern := h
           path := P
           point := p
           track := fun a => (τ.arrival (hp a).some).track
           object := fun a => M.colour (τ.arrival (hp a).some).track
           objectIso := fun _ => .refl _
           way := way
           leads := fun a => τ.leads_arrival _
           path_front := fun a => hP _ a rfl }⟩

end FurtherTheory.GraphHQFT

end
