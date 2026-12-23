/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.InsertedCoupon
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cut.OpenPattern
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Regular
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Strips

/-!
# The exterior of the graph of a coloured cobordism

The triangles of two frames cover the boundary of a coloured cobordism less the ends of the arcs.
They are glued to the triangles of the sheets along the sides of the tiles.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.Choice.isRegular_region`: the exterior of the graph
  with the triangles of the sheets and of the frames is a regular region.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT RibbonGraphB
open FurtherTheorems.GraphHQFT (unitTile Region IsOpenPattern)
open FieldTheoryResults.SurgeryHQFT (box)
open FieldTheoryResults.CutOpen (edge edge_mem)
open HQFTExterior (arcOuter)
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

/-- The triangles of a pattern on a surface that is embedded, with the other signs for `o`. -/
theorem IsRimPattern.isOpenPattern {X ι T Y W : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {τ : ι → ℝ × ℝ → X} {ε : ι → Bool} {tri : T → C(stdSimplex ℝ (Fin 3), X)} {positive : T → Bool}
    {mate : T × Fin 3 → Option (T × Fin 3)} {side : ι × Bool → T × Fin 3}
    (H : IsRimPattern τ ε tri positive mate side) (o : Bool) {place : X → W}
    (hplace : Function.Injective place) {val : Y → W} (hval : Function.Injective val)
    {f : T → C(stdSimplex ℝ (Fin 3), Y)} (hf : ∀ t q, val (f t q) = place (tri t q)) :
    IsOpenPattern f (fun t => positive t != o) mate side where
  mate_symm := H.mate_symm
  mate_ne := H.mate_ne
  mate_eq_none := H.mate_eq_none
  free_injective := H.side_injective
  tri_edge a b h q :=
    hval ((hf _ _).trans ((congrArg place (H.tri_edge a b h q)).trans (hf _ _).symm))
  direction a b h := by
    have := H.direction a b h
    revert this
    cases o <;> cases positive a.1 <;> cases positive b.1 <;> simp
  glued z z' h := H.glued z z' (hplace ((hf _ _).symm.trans ((congrArg val h).trans (hf _ _))))

namespace RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W}

/-- The triangles of the sheets, if `free` lists their sides at the free ends of the arcs. -/
theorem IsSheetPattern.isOpenPattern {ρ : Γ.Flank → Bool} {positive : Γ.Flank × Bool → Bool}
    {mate : (Γ.Flank × Bool) × Fin 3 → Option ((Γ.Flank × Bool) × Fin 3)}
    (H : Γ.IsSheetPattern ρ positive mate) {E Y : Type} [TopologicalSpace Y]
    {free : E → (Γ.Flank × Bool) × Fin 3} (hfree : Function.Injective free)
    (hrange : ∀ a, a ∈ range free ↔ (∀ l : Γ.Leg, l.tip ≠ a.1.1.1) ∧ a.1.2 = true ∧ a.2 = 1)
    {val : Y → W.W} (hval : Function.Injective val)
    {f : Γ.Flank × Bool → C(stdSimplex ℝ (Fin 3), Y)}
    (hf : ∀ a q, val (f a q) = sheetFace a.1 (ρ a.1) a.2 q) :
    IsOpenPattern f positive mate free where
  mate_symm := H.mate_symm
  mate_ne := H.mate_ne
  mate_eq_none a := (H.mate_eq_none a).trans (hrange a).symm
  free_injective := hfree
  tri_edge a b h q := hval ((hf _ _).trans ((H.tri_edge a b h q).trans (hf _ _).symm))
  direction := H.direction
  glued z z' h := H.glued z z' ((hf _ _).symm.trans ((congrArg val h).trans (hf _ _)))

variable (Γ) in
theorem support_subset_body : Γ.support ⊆ Γ.body := by
  rintro _ (h | h)
  · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 h
    exact Γ.mem_body_iff.2 (.inl ⟨c, mem_image_of_mem _ (square_subset hq)⟩)
  · obtain ⟨r, q, hq, rfl⟩ := mem_iUnion.1 h
    exact Γ.mem_body_iff.2 (.inr ⟨r, mem_image_of_mem _ (line_subset hq)⟩)

/-- On the boundary of the manifold the inner points of the body are those of the ends of arcs. -/
theorem mem_interior_body_iff {w : W.W} (hw : w ∈ (𝓡∂ (2 + 1)).boundary W.W) :
    w ∈ interior Γ.body ↔ ∃ h : Fin Γ.arcs × Bool, (∀ c top, h ∉ Γ.legs c top) ∧
      w ∈ (fun q : ℝ × ℝ => Γ.arc h.1 (q.1, level h.2, q.2)) '' Ioo 0 1 ×ˢ Ioo (-1) 1 := by
  have hc : ∀ c, w ∉ Γ.coupon c '' box := by
    rintro c ⟨q, hq, rfl⟩
    obtain ⟨U, -, hbU, -, -, H⟩ := Γ.isThick_coupon c
    obtain ⟨e, he, -⟩ := (H q ⟨hbU hq, by simp [within]⟩).2.1.1 hw
    exact he.elim
  constructor
  · intro h
    obtain ⟨r, p, hp, rfl⟩ := (Γ.mem_body_iff.1 (interior_subset h)).resolve_left fun ⟨c, h⟩ =>
      hc c h
    obtain ⟨e, he, hl⟩ := level_of_mem_boundary hp hw
    have hout := (Γ.arc_mem_interior_iff r hp hc).1 h
    simp only [arcOuter, mem_ofPred_eq, hp, true_and, not_or] at hout
    obtain ⟨hx₀, hx₁, hz₀, hz₁⟩ := hout
    refine ⟨(r, e), he, (p.1, p.2.2), ⟨⟨lt_of_le_of_ne hp.1.1 (Ne.symm hx₀),
      lt_of_le_of_ne hp.1.2 hx₁⟩, ⟨lt_of_le_of_ne hp.2.2.1 (Ne.symm hz₀),
      lt_of_le_of_ne hp.2.2.2 hz₁⟩⟩, ?_⟩
    simp only [← hl]
  · rintro ⟨⟨r, e⟩, -, ⟨s, z⟩, ⟨hs, hz⟩, rfl⟩
    refine (Γ.arc_mem_interior_iff r (p := (s, level e, z)) ⟨Ioo_subset_Icc_self hs, level_mem _,
      Ioo_subset_Icc_self hz⟩ hc).2 ?_
    rintro ⟨-, h | h | h | h⟩
    exacts [hs.1.ne' h, hs.2.ne h, hz.1.ne' h, hz.2.ne h]

end RibbonGraph

namespace ColouredCobordism

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {γ : Grading G C} [RightRigidCategory γ.GCentre]
  {S : BraidedGCrossed k G γ.GCentre} {T : PointedEilenbergMacLaneOne G X x}
  {M N : ColouredSurface S T.fundamentalGroupEquiv} (P : ColouredCobordism M N) (a : Frame M)
  (b : Frame N)

/-- The tiles of both frames in the manifold. -/
def frameTile : M.marks ⊕ N.marks → ℝ × ℝ → P.space.W :=
  Sum.elim (fun m q => P.source.toFun (a.tile m q)) fun n q => P.target.toFun (b.tile n q)

theorem tip_notMem (m : M.marks ⊕ N.marks) (c : Fin P.graph.coupons) (top : Bool) :
    P.tip m ∉ P.graph.legs c top := by
  cases m
  exacts [P.source.tip_notMem _ c top, P.target.tip_notMem _ c top]

section Fits

variable {P a b} (ha : P.source.Fits a) (hb : P.target.Fits b)

include ha hb

theorem frameTile_eq (m : M.marks ⊕ N.marks) {q : ℝ × ℝ} (hq : q ∈ unitTile) :
    P.frameTile a b m q = P.graph.arc (P.tip m).1 (q.1, level (P.tip m).2, q.2) := by
  cases m
  exacts [(ha _).self_of_nhdsSet q hq, (hb _).self_of_nhdsSet q hq]

/-- The sides of the tiles are the ends of the sheets. -/
theorem frameTile_rimPoint (m : M.marks ⊕ N.marks) (κ : Bool) {ζ : ℝ} (hζ : ζ ∈ Icc (-1 : ℝ) 1) :
    P.frameTile a b m (rimPoint κ ζ) = RibbonGraph.sheet (P.tip m, κ == (P.tip m).2) (1, ζ) := by
  have h := edge_mem hζ
  have hm : rimPoint κ ζ ∈ unitTile := by
    refine ⟨?_, h.2⟩
    cases κ <;> simp only [rimPoint, outward] <;> constructor <;> norm_num <;>
      linarith [h.1.1, h.1.2]
  have hfree : ¬ ∃ l : P.graph.Leg, l.tip = P.tip m := fun h => by
    obtain ⟨c, top, h⟩ := RibbonGraph.exists_leg_iff.1 h
    exact P.tip_notMem m c top h
  rw [frameTile_eq ha hb m hm]
  change _ = RibbonGraph.block _ (1, edge ζ)
  rw [RibbonGraph.block_free hfree, RibbonGraph.armBlock]
  simp only [rimPoint, AffineMap.lineMap_apply_one]
  cases κ <;> cases (P.tip m).2 <;> rfl

/-- On the boundary the inner points of the body are those of the tiles. -/
theorem mem_interior_body_iff {w : P.space.W} (hw : w ∈ (𝓡∂ (2 + 1)).boundary P.space.W) :
    w ∈ interior P.graph.body ↔ ∃ m, w ∈ P.frameTile a b m '' Ioo 0 1 ×ˢ Ioo (-1) 1 := by
  have h : ∀ m, P.frameTile a b m '' Ioo 0 1 ×ˢ Ioo (-1) 1 =
      (fun q : ℝ × ℝ => P.graph.arc (P.tip m).1 (q.1, level (P.tip m).2, q.2)) ''
        Ioo 0 1 ×ˢ Ioo (-1) 1 := fun m => image_congr fun q hq =>
    frameTile_eq ha hb m (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hq)
  rw [RibbonGraph.mem_interior_body_iff hw]
  constructor
  · rintro ⟨e, he, h'⟩
    obtain ⟨m, rfl⟩ := P.exists_tip_eq fun h => by
      obtain ⟨c, top, h⟩ := RibbonGraph.exists_leg_iff.1 h
      exact he c top h
    exact ⟨m, h m ▸ h'⟩
  · rintro ⟨m, h'⟩
    exact ⟨P.tip m, P.tip_notMem m, h m ▸ h'⟩

/-- Where a sheet meets the boundary, it meets the side of a tile. -/
theorem exists_frameTile_eq {ρ : P.graph.Flank → Bool} {c : P.graph.Flank × Bool}
    {q : stdSimplex ℝ (Fin 3)} (h : RibbonGraph.sheetFace c.1 (ρ c.1) c.2 q ∈
      (𝓡∂ (2 + 1)).boundary P.space.W) : ∃ m κ, ∃ u : stdSimplex ℝ (Fin 2),
        P.frameTile a b m (rimPoint κ (u 1 - u 0)) = RibbonGraph.sheetFace c.1 (ρ c.1) c.2 q := by
  obtain ⟨⟨e, o⟩, near⟩ := c
  have hp : ∑ i, q i • RibbonGraph.corner (ρ (e, o)) near i ∈ RibbonGraph.stripBox :=
    ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)).sum_mem (fun i _ => q.2.1 i) q.2.2
      fun i _ => RibbonGraph.corner_mem _ _ i
  change RibbonGraph.sheet (e, o) _ ∈ _ at h
  change ∃ m κ, ∃ u : stdSimplex ℝ (Fin 2), _ = RibbonGraph.sheet (e, o) _
  generalize ∑ i, q i • RibbonGraph.corner (ρ (e, o)) near i = p at hp h ⊢
  obtain ⟨hl, h₁⟩ := (RibbonGraph.sheet_mem_boundary_iff hp).1 h
  obtain ⟨m, rfl⟩ := P.exists_tip_eq hl
  obtain ⟨s, ζ⟩ := p
  obtain rfl : s = 1 := h₁
  have hζ : ζ ∈ Icc (-1 : ℝ) 1 := hp.2
  refine ⟨m, o == (P.tip m).2, ⟨![(1 - ζ) / 2, (1 + ζ) / 2], fun i => ?_, by simp; ring⟩, ?_⟩
  · fin_cases i <;> simp <;> linarith [hζ.1, hζ.2]
  · change P.frameTile a b m (rimPoint _ ((1 + ζ) / 2 - (1 - ζ) / 2)) = _
    rw [show (1 + ζ) / 2 - (1 - ζ) / 2 = ζ by ring, frameTile_rimPoint ha hb m _ hζ]
    cases o <;> cases (P.tip m).2 <;> rfl

end Fits

theorem injective_tip : Function.Injective P.tip := by
  obtain ⟨E, hE⟩ := P.exists_equiv_tip
  exact (funext hE : _ = P.tip) ▸ Subtype.val_injective.comp E.injective

/-- The sides of the sheets at the free ends of the arcs. -/
def freeSide (m : (M.marks ⊕ N.marks) × Bool) : (P.graph.Flank × Bool) × Fin 3 :=
  (((P.tip m.1, m.2 == (P.tip m.1).2), true), 1)

theorem freeSide_injective : Function.Injective P.freeSide := by
  rintro ⟨m, κ⟩ ⟨m', κ'⟩ h
  obtain rfl := P.injective_tip (congrArg (fun a : (P.graph.Flank × Bool) × Fin 3 => a.1.1.1) h)
  have h := congrArg (fun a : (P.graph.Flank × Bool) × Fin 3 => a.1.1.2) h
  revert h
  simp only [freeSide]
  cases κ <;> cases κ' <;> cases (P.tip m).2 <;> simp

theorem mem_range_freeSide_iff (c : (P.graph.Flank × Bool) × Fin 3) : c ∈ range P.freeSide ↔
    (∀ l : P.graph.Leg, l.tip ≠ c.1.1.1) ∧ c.1.2 = true ∧ c.2 = 1 := by
  constructor
  · rintro ⟨⟨m, κ⟩, rfl⟩
    refine ⟨fun l h => ?_, rfl, rfl⟩
    obtain ⟨c, top, h⟩ := RibbonGraph.exists_leg_iff.1 ⟨l, h⟩
    exact P.tip_notMem m c top h
  · obtain ⟨⟨⟨e, o⟩, near⟩, i⟩ := c
    rintro ⟨h, rfl, rfl⟩
    obtain ⟨m, rfl⟩ := P.exists_tip_eq (not_exists.2 h)
    refine ⟨(m, o == (P.tip m).2), ?_⟩
    simp only [freeSide]
    cases o <;> cases (P.tip m).2 <;> rfl

/-- The triangles of the sheets and of the two frames. -/
abbrev Part : Option Bool → Type
  | none => P.graph.Flank × Bool
  | some false => a.Tri
  | some true => b.Tri

/-- The parts of the pattern. -/
def part : ∀ j, P.Part a b j → (P.graph.Flank × Bool) ⊕ (a.Tri ⊕ b.Tri)
  | none, c => .inl c
  | some false, t => .inr (.inl t)
  | some true, t => .inr (.inr t)

/-- The triangles by parts. -/
def partEquiv : (Σ j, P.Part a b j) ≃ (P.graph.Flank × Bool) ⊕ (a.Tri ⊕ b.Tri) where
  toFun i := P.part a b i.1 i.2
  invFun := Sum.elim (fun c => ⟨none, c⟩) <| Sum.elim (fun t => ⟨some false, t⟩) fun t =>
    ⟨some true, t⟩
  left_inv := by rintro ⟨_ | _ | _, t⟩ <;> rfl
  right_inv := by rintro (c | t | t) <;> rfl

variable (M N) in
/-- The free edges of the parts of the pattern, at the tiles. -/
abbrev PartEdge : Option Bool → Type
  | none => (M.marks ⊕ N.marks) × Bool
  | some false => M.marks × Bool
  | some true => N.marks × Bool

variable (M N) in
/-- The same side of a tile on the sheet and on the frame. -/
def swapEdge : (Σ j, PartEdge M N j) → Σ j, PartEdge M N j
  | ⟨none, (.inl m, κ)⟩ => ⟨some false, (m, κ)⟩
  | ⟨none, (.inr n, κ)⟩ => ⟨some true, (n, κ)⟩
  | ⟨some false, x⟩ => ⟨none, (.inl x.1, x.2)⟩
  | ⟨some true, x⟩ => ⟨none, (.inr x.1, x.2)⟩

variable [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]
  [PivotalCategoryB γ.GCentre]

/-- The triangles of both frames. -/
def frameTri : a.Tri ⊕ b.Tri → C(stdSimplex ℝ (Fin 3), P.space.W) :=
  Sum.elim
    (fun t => (⟨P.source.toFun, P.source.continuous_toFun⟩ : C(M.M, P.space.W)).comp (a.tri t))
    fun t => (⟨P.target.toFun, P.target.continuous_toFun⟩ : C(N.M, P.space.W)).comp (b.tri t)

variable {P a b}

/-- **The triangles of the frames** cover the rest of the boundary. -/
theorem iUnion_range_frameTri (ha : P.source.Fits a) (hb : P.target.Fits b) :
    ⋃ t, range (P.frameTri a b t) =
      P.graph.exterior ∩ (𝓡∂ (2 + 1)).boundary P.space.W := by
  have hd := P.disjoint_range
  have hs : ∀ m, P.source.toFun m ∈ P.graph.exterior ↔ ∃ t q, a.tri t q = m := fun m => by
    have h := Set.ext_iff.1 a.isRimPattern.iUnion_range m
    simp only [mem_iUnion, mem_range, mem_compl_iff] at h
    rw [h]
    refine not_congr ((mem_interior_body_iff ha hb (P.source.mem_boundary m)).trans ?_)
    constructor
    · rintro ⟨i | i, q, hq, h⟩
      · exact ⟨i, q, hq, P.source.injective h⟩
      · exact (hd.ne_of_mem (mem_range_self m) (mem_range_self _) h.symm).elim
    · rintro ⟨i, q, hq, rfl⟩
      exact ⟨.inl i, q, hq, rfl⟩
  have ht : ∀ n, P.target.toFun n ∈ P.graph.exterior ↔ ∃ t q, b.tri t q = n := fun n => by
    have h := Set.ext_iff.1 b.isRimPattern.iUnion_range n
    simp only [mem_iUnion, mem_range, mem_compl_iff] at h
    rw [h]
    refine not_congr ((mem_interior_body_iff ha hb (P.target.mem_boundary n)).trans ?_)
    constructor
    · rintro ⟨i | i, q, hq, h⟩
      · exact (hd.ne_of_mem (mem_range_self _) (mem_range_self n) h).elim
      · exact ⟨i, q, hq, P.target.injective h⟩
    · rintro ⟨i, q, hq, rfl⟩
      exact ⟨.inr i, q, hq, rfl⟩
  refine subset_antisymm (iUnion_subset ?_) ?_
  · rintro (t | t) _ ⟨q, rfl⟩
    · exact ⟨(hs _).2 ⟨t, q, rfl⟩, P.source.mem_boundary _⟩
    · exact ⟨(ht _).2 ⟨t, q, rfl⟩, P.target.mem_boundary _⟩
  · rintro w ⟨he, hw⟩
    rcases P.range_union.superset hw with ⟨m, rfl⟩ | ⟨n, rfl⟩
    · obtain ⟨t, q, rfl⟩ := (hs m).1 he
      exact mem_iUnion.2 ⟨.inl t, q, rfl⟩
    · obtain ⟨t, q, rfl⟩ := (ht n).1 he
      exact mem_iUnion.2 ⟨.inr t, q, rfl⟩

/-- **The triangles of the sheets and of the frames are a closed pattern**, in any numbering. -/
theorem exists_isClosedPattern (hP : P.graph.IsTied) (ha : P.source.Fits a) (hb : P.target.Fits b)
    (ρ : P.graph.Flank → Bool) {Y : Type} [TopologicalSpace Y] {val : Y → P.space.W}
    (hval : Function.Injective val)
    {f : (P.graph.Flank × Bool) ⊕ (a.Tri ⊕ b.Tri) → C(stdSimplex ℝ (Fin 3), Y)}
    (hs : ∀ c q, val (f (.inl c) q) = RibbonGraph.sheetFace c.1 (ρ c.1) c.2 q)
    (ht : ∀ t q, val (f (.inr t) q) = P.frameTri a b t q) (hf : ∀ p, ∃ i q, f i q = p) {n : ℕ}
    (e : Fin n ≃ (P.graph.Flank × Bool) ⊕ (a.Tri ⊕ b.Tri)) :
    ∃ positive mate, FieldTheoryResults.DeltaSurface.IsClosedPattern (fun i => f (e i)) positive mate := by
  obtain ⟨mate, H⟩ := P.graph.exists_isSheetPattern hP ρ
  have hd := P.disjoint_range
  -- the sides of the tiles
  have h₀ : ∀ m κ (u : stdSimplex ℝ (Fin 2)), val (f (.inl (P.freeSide (m, κ)).1)
      (stdSimplex.map (P.freeSide (m, κ)).2.succAbove u)) =
        P.frameTile a b m (rimPoint κ (u 1 - u 0)) := fun m κ u => by
    have hu : u 1 - u 0 ∈ Icc (-1 : ℝ) 1 := (RibbonGraph.SheetSide.point_mem true u (.stop true)).2
    rw [hs, frameTile_rimPoint ha hb m κ hu]
    refine (congrArg (RibbonGraph.sheet _)
      (RibbonGraph.SheetSide.sum_place _ (.stop true) u)).trans ?_
    simp [RibbonGraph.SheetSide.point, level, freeSide]
  have h₁ : ∀ m κ (u : stdSimplex ℝ (Fin 2)), val (f (.inr (.inl (a.side (m, κ)).1))
      (stdSimplex.map (a.side (m, κ)).2.succAbove u)) =
        P.frameTile a b (.inl m) (rimPoint κ (u 1 - u 0)) := fun m κ u =>
    (ht _ _).trans (congrArg P.source.toFun (a.isRimPattern.tri_side m κ u))
  have h₂ : ∀ m κ (u : stdSimplex ℝ (Fin 2)), val (f (.inr (.inr (b.side (m, κ)).1))
      (stdSimplex.map (b.side (m, κ)).2.succAbove u)) =
        P.frameTile a b (.inr m) (rimPoint κ (u 1 - u 0)) := fun m κ u =>
    (ht _ _).trans (congrArg P.target.toFun (b.isRimPattern.tri_side m κ u))
  have h₃ : ∀ c q, val (f (.inl c) q) ∈ (𝓡∂ (2 + 1)).boundary P.space.W → ∃ m κ,
      ∃ u : stdSimplex ℝ (Fin 2), P.frameTile a b m (rimPoint κ (u 1 - u 0)) = val (f (.inl c) q) :=
    fun c q h => by
      rw [hs] at h ⊢
      exact exists_frameTile_eq ha hb h
  let positive : ∀ j, P.Part a b j → Bool
    | none, c => c.1.2
    | some false, t => a.positive t != false
    | some true, t => b.positive t != true
  let mates : ∀ j, P.Part a b j × Fin 3 → Option (P.Part a b j × Fin 3)
    | none => mate
    | some false => a.mate
    | some true => b.mate
  let free : ∀ j, PartEdge M N j → P.Part a b j × Fin 3
    | none => P.freeSide
    | some false => a.side
    | some true => b.side
  have h₄ : ∀ m κ, (positive none (P.freeSide (.inl m, κ)).1 ==
      decide ((P.freeSide (.inl m, κ)).2 = 1)) = !(positive (some false) (a.side (m, κ)).1 ==
        decide ((a.side (m, κ)).2 = 1)) := fun m κ => by
    have h := a.isRimPattern.direction_side m κ
    rw [P.source.sign_eq] at h
    change ((κ == (P.source.tip m).2) == true) = !((a.positive _ != false) == _)
    revert h
    cases a.positive (a.side (m, κ)).1 <;> cases decide ((a.side (m, κ)).2 = 1) <;>
      cases (P.source.tip m).2 <;> cases κ <;> simp
  have h₅ : ∀ m κ, (positive none (P.freeSide (.inr m, κ)).1 ==
      decide ((P.freeSide (.inr m, κ)).2 = 1)) = !(positive (some true) (b.side (m, κ)).1 ==
        decide ((b.side (m, κ)).2 = 1)) := fun m κ => by
    have h := b.isRimPattern.direction_side m κ
    rw [P.target.sign_eq] at h
    change ((κ == (P.target.tip m).2) == true) = !((b.positive _ != true) == _)
    revert h
    cases b.positive (b.side (m, κ)).1 <;> cases decide ((b.side (m, κ)).2 = 1) <;>
      cases (P.target.tip m).2 <;> cases κ <;> simp
  have key := (IsOpenPattern.isPairedPattern (tri := fun j t => f (P.part a b j t))
    (positive := positive) (mate := mates) (free := free) (swap := swapEdge M N) ?_ ?_ ?_ ?_ ?_ ?_
      ?_).exists_isClosedPattern (e.trans (P.partEquiv a b).symm)
  · simp only [Equiv.trans_apply] at key
    rwa [show (fun i => f (P.part a b ((P.partEquiv a b).symm (e i)).1
      ((P.partEquiv a b).symm (e i)).2)) = fun i => f (e i) from funext fun i =>
        congrArg f ((P.partEquiv a b).apply_symm_apply (e i))] at key
  · rintro (_ | _ | _)
    · exact H.isOpenPattern P.freeSide_injective P.mem_range_freeSide_iff hval hs
    · exact a.isRimPattern.isOpenPattern false P.source.injective hval fun t => ht (.inl t)
    · exact b.isRimPattern.isOpenPattern true P.target.injective hval fun t => ht (.inr t)
  · rintro ⟨_ | _ | _, x⟩
    · obtain ⟨m | m, κ⟩ := x <;> rfl
    · rfl
    · rfl
  · rintro ⟨_ | _ | _, x⟩
    · obtain ⟨m | m, κ⟩ := x <;> simp [swapEdge]
    · simp [swapEdge]
    · simp [swapEdge]
  · rintro ⟨_ | _ | _, x⟩ u
    · obtain ⟨m | m, κ⟩ := x
      · exact hval ((h₀ _ _ _).trans (h₁ _ _ _).symm)
      · exact hval ((h₀ _ _ _).trans (h₂ _ _ _).symm)
    · exact hval ((h₁ _ _ _).trans (h₀ (.inl x.1) x.2 _).symm)
    · exact hval ((h₂ _ _ _).trans (h₀ (.inr x.1) x.2 _).symm)
  · rintro ⟨_ | _ | _, x⟩
    · obtain ⟨m | m, κ⟩ := x
      exacts [h₄ m κ, h₅ m κ]
    · exact ((congrArg not (h₄ x.1 x.2)).trans (Bool.not_not _)).symm
    · exact ((congrArg not (h₅ x.1 x.2)).trans (Bool.not_not _)).symm
  · rintro (_ | _ | _) (_ | _ | _) t q t' q' hj h
    · exact (hj rfl).elim
    · have h := congrArg val h
      obtain ⟨m | m, κ, u, hu⟩ := h₃ t q (h ▸ (ht _ _) ▸ P.source.mem_boundary _)
      · exact ⟨(.inl m, κ), (m, κ), u, rfl, hval ((h₀ _ _ _).trans hu)⟩
      · exact (hd.ne_of_mem (mem_range_self _) (mem_range_self _)
          (((hu.trans h).trans (ht _ _)).symm)).elim
    · have h := congrArg val h
      obtain ⟨m | m, κ, u, hu⟩ := h₃ t q (h ▸ (ht _ _) ▸ P.target.mem_boundary _)
      · exact (hd.ne_of_mem (mem_range_self _) (mem_range_self _)
          ((hu.trans h).trans (ht _ _))).elim
      · exact ⟨(.inr m, κ), (m, κ), u, rfl, hval ((h₀ _ _ _).trans hu)⟩
    · have h := (congrArg val h).symm
      obtain ⟨m | m, κ, u, hu⟩ := h₃ t' q' (h ▸ (ht _ _) ▸ P.source.mem_boundary _)
      · exact ⟨(m, κ), (.inl m, κ), u, rfl, hval ((h₁ _ _ _).trans (hu.trans h))⟩
      · exact (hd.ne_of_mem (mem_range_self _) (mem_range_self _)
          (((hu.trans h).trans (ht _ _)).symm)).elim
    · exact (hj rfl).elim
    · exact (hd.ne_of_mem (mem_range_self _) (mem_range_self _)
        ((ht _ _).symm.trans ((congrArg val h).trans (ht _ _)))).elim
    · have h := (congrArg val h).symm
      obtain ⟨m | m, κ, u, hu⟩ := h₃ t' q' (h ▸ (ht _ _) ▸ P.target.mem_boundary _)
      · exact (hd.ne_of_mem (mem_range_self _) (mem_range_self _)
          ((hu.trans h).trans (ht _ _))).elim
      · exact ⟨(m, κ), (.inr m, κ), u, rfl, hval ((h₂ _ _ _).trans (hu.trans h))⟩
    · exact (hd.ne_of_mem (mem_range_self _) (mem_range_self _)
        ((ht _ _).symm.trans ((congrArg val h).symm.trans (ht _ _)))).elim
    · exact (hj rfl).elim
  · intro p
    obtain ⟨i, q, h⟩ := hf p
    obtain ⟨⟨j, t⟩, rfl⟩ := (P.partEquiv a b).surjective i
    exact ⟨j, t, q, h⟩

/-- **The exterior of the graph of a coloured cobordism is a regular region**, with the triangles of
the sheets and of two frames. -/
theorem isRegular_region (hP : P.graph.IsTied) (ha : P.source.Fits a) (hb : P.target.Fits b)
    (ρ : P.graph.Flank → Bool) (g : C(↥P.graph.supportᶜ, X)) (η : ∀ q, Path (g q) x) :
    (P.graph.region g η (Sum.elim (fun c : P.graph.Flank × Bool =>
      RibbonGraph.sheetFace c.1 (ρ c.1) c.2) (P.frameTri a b))).IsRegular := by
  refine RibbonGraph.isRegular (P := P.graph.region g η (Sum.elim (fun c : P.graph.Flank × Bool =>
    RibbonGraph.sheetFace c.1 (ρ c.1) c.2) (P.frameTri a b))) P.graph rfl ?_ ?_
      P.graph.support_subset_body ?_
  · refine (iUnion_sum.trans (congrArg₂ _ (RibbonGraph.iUnion_range_sheetFace hP ρ)
      (iUnion_range_frameTri ha hb))).trans ?_
    exact (inter_union_distrib_left _ _ _).symm
  · obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ((P.graph.Flank × Bool) ⊕ (a.Tri ⊕ b.Tri))
    refine ⟨n, e.symm, exists_isClosedPattern hP ha hb ρ Subtype.val_injective (fun _ _ => rfl)
      (fun _ _ => rfl) ?_ e.symm⟩
    rintro ⟨p, hp⟩
    obtain ⟨i, q, h⟩ := mem_iUnion.1 hp
    exact ⟨i, q, Subtype.ext h⟩
  · rintro (c | t | t) l
    · have h : RibbonGraph.sheetFace c.1 (ρ c.1) c.2 (stdSimplex.vertex l) =
          RibbonGraph.sheet c.1 (RibbonGraph.corner (ρ c.1) c.2 l) :=
        congrArg (RibbonGraph.sheet c.1) (RibbonGraph.vertex_sum_corner _ _ _)
      change RibbonGraph.sheetFace c.1 (ρ c.1) c.2 (stdSimplex.vertex l) ∉ P.graph.support
      rw [h]
      exact RibbonGraph.sheet_corner_notMem _ _ _
    · exact fun h => a.tri_mem t _ ((P.source.mem_marks _).1 h)
    · exact fun h => b.tri_mem t _ ((P.target.mem_marks _).1 h)

/-- **The region of a choice is regular.** -/
theorem Choice.isRegular_region (d : P.Choice a b) (hP : P.graph.IsTied) (ha : P.source.Fits a)
    (hb : P.target.Fits b) : d.region.IsRegular :=
  d.isRegular_region_of_straight
    (ColouredCobordism.isRegular_region hP ha hb d.rises d.map.1.1 d.path)

end ColouredCobordism

end FurtherTheory.GraphHQFT

end
