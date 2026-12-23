/-
The boxes of the edges of a thickened graph and loose data straight through them.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.Band
import Canon.Lemmas.LatticeConjectures.Skein.Spanning.Interpolation
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.StraightThrough
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.Lemmas.RibbonDiagram.RowComparison

/-!
# The box of an edge

The cube of a ribbon diagram is carried into the chart of an edge with its height along the edge,
its row across it and its first coordinate across the sheets, so that the framing of a row points
to the top sheet. Loose data that are straight over an interval of the edge run straight through
such a box over the points of a row, whose colours and signs are constant along the interval.

## Main definitions

* `LatticeConjectures.Skein.laneY`: the places of the row of a list, by its length.
* `LatticeConjectures.Skein.BandProfile`: the two functions that define the coordinates.
* `LatticeConjectures.Skein.BandProfile.bandBox`: the box of an edge.

## Main results

* `LatticeConjectures.Skein.exists_bandProfile`: profiles through given heights and lanes.
* `LatticeConjectures.Skein.BandProfile.isBoxes_bandBox`: boxes of different edges.
* `LatticeConjectures.Skein.IsStraightOn.exists_straightThrough`: straight data run straight
  through the boxes of an edge.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB Set RibbonGraphB RibbonDiagramB
open scoped ContDiff Topology

universe v w u

noncomputable section

namespace LatticeConjectures.Skein

/-! ### The places of a row -/

/-- The second coordinate of the `i`-th point of the row of a list of length `n`. -/
def laneY : ℕ → ℕ → ℝ
  | _ + 2, 0 => 1 / 4
  | n + 2, i + 1 => 1 / 2 + laneY (n + 1) i / 2
  | _, _ => 1 / 2

/-- The places of a row lie over the open interval. -/
theorem laneY_mem : ∀ n i, laneY n i ∈ Ioo (0 : ℝ) 1
  | 0, _ => by norm_num [laneY]
  | 1, _ => by norm_num [laneY]
  | _ + 2, 0 => by norm_num [laneY]
  | n + 2, i + 1 => by
    obtain ⟨h0, h1⟩ := laneY_mem (n + 1) i
    simp only [laneY, mem_Ioo]
    constructor <;> linarith

/-- The places of a row increase. -/
theorem laneY_lt : ∀ {n i j : ℕ}, i < j → j < n → laneY n i < laneY n j
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | 1, _, _, h, h' => by omega
  | n + 2, 0, j + 1, _, _ => by
    have := (laneY_mem (n + 1) j).1
    simp only [laneY]
    linarith
  | n + 2, i + 1, j + 1, h, h' => by
    have := laneY_lt (n := n + 1) (i := i) (j := j) (by omega) (by omega)
    simp only [laneY]
    linarith
  | _ + 2, _, 0, h, _ => absurd h (Nat.not_lt_zero _)

section Row

variable {C : Type w} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The centres of the places of the row of a list depend only on its length. -/
theorem map_places_listRow : ∀ l : List (C × Bool),
    (places (listRow l)).map (fun m => (m.app (1 / 2, 1 / 2)).2) =
      (List.range l.length).map (laneY l.length)
  | [] => rfl
  | [_] => by
    simp [listRow, places, laneY, Block.one, Block.app_snd, List.range_succ]
  | a :: b :: l => by
    have ih := map_places_listRow (b :: l)
    simp only [List.length_cons] at ih ⊢
    rw [List.range_succ_eq_map (n := l.length + 1), List.map_cons, List.map_map]
    change List.map _ ([Block.one].map Block.lHalf.comp ++
      (places (listRow (b :: l))).map Block.rHalf.comp) = _
    rw [List.map_append, List.map_map, List.map_map, List.map_cons, List.map_nil,
      List.singleton_append]
    congr 1
    · simp only [Function.comp_apply, Block.app_comp, Block.lHalf, Block.app_rect]
      norm_num [Block.one, Block.app_snd, laneY]
    · have hf : ((fun m : Block => (m.app (1 / 2, 1 / 2)).2) ∘ Block.rHalf.comp) =
          (fun y => 1 / 2 + y / 2) ∘ fun m : Block => (m.app (1 / 2, 1 / 2)).2 := by
        funext m
        simp [Block.app_comp, Block.rHalf, Block.app_rect]
        ring
      rw [hf, ← List.map_map, ih, List.map_map]
      exact List.map_congr_left fun i _ => rfl

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of the row of a tuple of signed colours lie at the places of its length. -/
theorem mem_boundary_listRow_ofFn {n : ℕ} (f : Fin n → C × Bool)
    {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} :
    a ∈ (boundary (listRow (List.ofFn f))).pts ↔
      ∃ i : Fin n, a = ((1 / 2, laneY n i), (1, 0), (f i).1, (f i).2) := by
  have hl : (ends (listRow (List.ofFn f))).length = n := by rw [ends_listRow, List.length_ofFn]
  rw [mem_boundary_pts_iff]
  refine (Fin.castOrderIso hl).toEquiv.exists_congr fun j => ?_
  have hy : rowY (listRow (List.ofFn f)) j = laneY n j := by
    have h := List.getElem_of_eq (map_places_listRow (List.ofFn f)) (i := j.1)
      (by rw [List.length_map, length_places]; exact j.2)
    simpa [rowY] using h
  have he : rowEnd (listRow (List.ofFn f)) j = f ((Fin.castOrderIso hl).toEquiv j) := by
    rw [rowEnd, List.getElem_of_eq (ends_listRow (List.ofFn f)) j.2, List.getElem_ofFn]
    rfl
  rw [hy, he]
  rfl

end Row

/-! ### The coordinates -/

/-- The position across the sheets in the box of an edge. -/
def bandDepth (d : ℝ) : ℝ :=
  Real.arctan (d - 1 / 2) / 8

/-- The position across the sheets is smooth. -/
theorem contDiff_bandDepth : ContDiff ℝ ∞ bandDepth :=
  (Real.contDiff_arctan.comp (contDiff_id.sub contDiff_const)).div_const _

/-- The position across the sheets increases. -/
theorem deriv_bandDepth_pos (d : ℝ) : 0 < deriv bandDepth d := by
  rw [show deriv bandDepth d = _ from
    (((hasDerivAt_id d).sub_const (1 / 2)).arctan.div_const 8).deriv]
  positivity

/-- The position across the sheets stays in the core. -/
theorem bandDepth_mem (d : ℝ) : bandDepth d ∈ Ioo (-(1 / 4) : ℝ) (1 / 4) := by
  have h1 := Real.neg_pi_div_two_lt_arctan (d - 1 / 2)
  have h2 := Real.arctan_lt_pi_div_two (d - 1 / 2)
  have h4 := Real.pi_lt_four
  constructor <;> simp only [bandDepth] <;> linarith

/-- The middle of the cube lies in the middle sheet. -/
theorem bandDepth_half : bandDepth (1 / 2) = 0 := by
  simp [bandDepth]

/-- The functions of the coordinates of the box of an edge: along the edge and across it. -/
structure BandProfile where
  /-- The position along the edge, by the height. -/
  along : ℝ → ℝ
  /-- The position across the edge to the right, by the place in the row. -/
  across : ℝ → ℝ
  contDiff_along : ContDiff ℝ ∞ along
  contDiff_across : ContDiff ℝ ∞ across
  deriv_along_pos : ∀ h, 0 < deriv along h
  deriv_across_pos : ∀ r, 0 < deriv across r
  along_mem : ∀ h, along h ∈ Ioo (0 : ℝ) 1
  across_mem : ∀ r, across r ∈ Ioo (-(3 / 4) : ℝ) (3 / 4)

/-- Profiles send increasing heights to given increasing positions along the edge and the places
of a row to given decreasing positions across it. -/
theorem exists_bandProfile (la : List (ℝ × ℝ))
    (hla : la.Pairwise fun p q => p.1 < q.1 ∧ p.2 < q.2)
    (hmem : ∀ p ∈ la, p.2 ∈ Ioo (0 : ℝ) 1)
    {n : ℕ} {u : Fin n → ℝ} (hu : StrictAnti u) (hu' : ∀ i, u i ∈ Ioo (-(3 / 4) : ℝ) (3 / 4)) :
    ∃ P : BandProfile, (∀ p ∈ la, P.along p.1 = p.2) ∧
      ∀ i : Fin n, P.across (laneY n i) = -u i := by
  obtain ⟨a, ha, ha', ham, hal⟩ := exists_bounded_interpolation zero_lt_one la hla hmem
  obtain ⟨b, hb, hb', hbm, hbl⟩ := exists_bounded_interpolation
    (lo := -(3 / 4)) (hi := 3 / 4) (by norm_num) (List.ofFn fun i : Fin n => (laneY n i, -u i))
    (List.pairwise_ofFn.2 fun i j h => ⟨laneY_lt h j.2, neg_lt_neg (hu h)⟩)
    (fun p hp => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
      obtain ⟨h0, h1⟩ := hu' i
      exact ⟨by linarith, by linarith⟩)
  exact ⟨⟨a, b, ha, hb, ha', hb', ham, hbm⟩, hal,
    fun i => hbl (laneY n i, -u i) (List.mem_ofFn.2 ⟨i, rfl⟩)⟩

namespace BandProfile

variable (P : BandProfile)

/-- The coordinates in the chart of an edge of a point of the cube. -/
def coords (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (P.along p.2.2, -P.across p.2.1, bandDepth p.1)

/-- The coordinates lie in the core of the chart. -/
theorem coords_mem (p : ℝ × ℝ × ℝ) : P.coords p ∈ bandCoreDom :=
  ⟨P.along_mem _, ⟨neg_lt_neg (P.across_mem p.2.1).2, neg_lt.2 (P.across_mem p.2.1).1⟩,
    bandDepth_mem _⟩

/-- The coordinates are smooth. -/
theorem contDiff_coords : ContDiff ℝ ∞ P.coords :=
  (P.contDiff_along.comp (contDiff_snd.comp contDiff_snd)).prodMk
    ((P.contDiff_across.comp (contDiff_fst.comp contDiff_snd)).neg.prodMk
      (contDiff_bandDepth.comp contDiff_fst))

/-- The differential of the coordinates. -/
theorem fderiv_coords (p v : ℝ × ℝ × ℝ) : fderiv ℝ P.coords p v =
    (deriv P.along p.2.2 * v.2.2, -(deriv P.across p.2.1 * v.2.1),
      deriv bandDepth p.1 * v.1) := by
  have hA := (P.contDiff_along.differentiable (by simp) p.2.2).hasDerivAt.comp_hasFDerivAt p
    ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) (p := p)).snd)
  have hB := (P.contDiff_across.differentiable (by simp) p.2.1).hasDerivAt.comp_hasFDerivAt p
    ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) (p := p)).fst)
  have hC := (contDiff_bandDepth.differentiable (by simp) p.1).hasDerivAt.comp_hasFDerivAt p
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) (p := p))
  rw [show fderiv ℝ P.coords p = _ from (hA.prodMk (hB.neg.prodMk hC)).fderiv]
  simp

/-- The coordinates are injective. -/
theorem injective_coords : Function.Injective P.coords := by
  rintro ⟨d, r, z⟩ ⟨d', r', z'⟩ h
  simp only [coords, Prod.mk.injEq, neg_inj] at h
  rw [(strictMono_of_deriv_pos deriv_bandDepth_pos).injective h.2.2,
    (strictMono_of_deriv_pos P.deriv_across_pos).injective h.2.1,
    (strictMono_of_deriv_pos P.deriv_along_pos).injective h.1]

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*}
  {Γ : CombinatorialMapB D V E F} (G : ThickGraph Γ)

/-- The box of an edge with the profile `P`. -/
def bandBox (e : E) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  G.bandMap e ∘ P.coords

/-- The box of an edge lies in the trimmed core. -/
theorem bandBox_mem_trimmedCore (e : E) (p : ℝ × ℝ × ℝ) :
    P.bandBox G e p ∈ G.trimmedCore :=
  G.bandMap_mem_trimmedCore (P.coords_mem p)

/-- The box of an edge lies in the core. -/
theorem range_bandBox_subset_core (e : E) : range (P.bandBox G e) ⊆ G.core :=
  range_subset_iff.2 fun p => G.trimmedCore_subset_core (P.bandBox_mem_trimmedCore G e p)

/-- The differential of the box of an edge. -/
theorem fderiv_bandBox (e : E) (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ (P.bandBox G e) p v =
      fderiv ℝ (G.bandMap e) (P.coords p) (fderiv ℝ P.coords p v) := by
  rw [bandBox, fderiv_comp p (((G.bandMap_positive e).contDiffOn.contDiffAt
    (isOpen_bandDom.mem_nhds (bandCoreDom_subset (P.coords_mem p)))).differentiableAt (by simp))
    (P.contDiff_coords.differentiable (by simp) p)]
  rfl

/-- The box of an edge is a positive map. -/
theorem isPositiveMap_bandBox (e : E) : IsPositiveMap (P.bandBox G e) univ where
  contDiffOn := (G.bandMap_positive e).contDiffOn.comp P.contDiff_coords.contDiffOn
    fun p _ => bandCoreDom_subset (P.coords_mem p)
  injOn p _ q _ h := P.injective_coords ((G.bandMap_positive e).injOn
    (bandCoreDom_subset (P.coords_mem p)) (bandCoreDom_subset (P.coords_mem q)) h)
  det_pos p _ := by
    rw [P.fderiv_bandBox, P.fderiv_bandBox, P.fderiv_bandBox, det3_map]
    refine mul_pos ((G.bandMap_positive e).det_pos _ (bandCoreDom_subset (P.coords_mem p))) ?_
    have := P.deriv_along_pos p.2.2
    have := P.deriv_across_pos p.2.1
    have := deriv_bandDepth_pos p.1
    simp only [fderiv_coords, det3]
    ring_nf
    positivity

/-- The boxes of different edges are disjoint. -/
theorem disjoint_range_bandBox {e e' : E} (h : e ≠ e') (P' : BandProfile) :
    Disjoint (range (P.bandBox G e)) (range (P'.bandBox G e')) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  exact h (G.bandMap_inj (bandCoreDom_subset (P'.coords_mem q))
    (bandCoreDom_subset (P.coords_mem p)) hq).1.symm

/-- Boxes of different edges form boxes. -/
theorem isBoxes_bandBox {ι : Type} {f : ι → E} (hf : Function.Injective f)
    (P : ι → BandProfile) : IsBoxes fun i => (P i).bandBox G (f i) where
  contDiff i := contDiffOn_univ.1 ((P i).isPositiveMap_bandBox G (f i)).contDiffOn
  det_pos i x := ((P i).isPositiveMap_bandBox G (f i)).det_pos x (mem_univ x)
  injOn i := ((P i).isPositiveMap_bandBox G (f i)).injOn.mono (subset_univ _)
  disjoint i j h := ((P i).disjoint_range_bandBox G (hf.ne h) (P j)).mono
    (image_subset_range _ _) (image_subset_range _ _)

end BandProfile

/-! ### Straight data in the boxes -/

section Straight

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*}
  {Γ : CombinatorialMapB D V E F} {G : ThickGraph Γ}
  {C : Type w} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Two passages of loose data through one point have one ribbon and one velocity. -/
theorem deriv_strand_eq_of_eq {S : Shape C} (hS : S.IsLoose) {r r' : Fin S.graph.ribbons}
    {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (h : S.strand r s = S.strand r' s') :
    r = r' ∧ deriv (S.strand r) s = deriv (S.strand r') s' := by
  obtain ⟨rfl, hcase⟩ := hS.strand_injective r r' s hs s' hs' h
  refine ⟨rfl, ?_⟩
  rcases hcase with rfl | ⟨hann, habs⟩
  · rfl
  have key : ∀ x, deriv (S.strand r) (x + 1) = deriv (S.strand r) x := fun x => by
    rw [← deriv_comp_add_const]
    exact congrArg (deriv · x) (funext (hS.annular_periodic r hann).1)
  rcases abs_eq (zero_le_one' ℝ) |>.1 habs with hd | hd
  · rw [show s = s' + 1 by linarith, key]
  · rw [show s' = s + 1 by linarith, key]

/-- The times at which a strand passes a line of an edge with a velocity of given sign along it
form a closed set. -/
theorem isClosed_laneTimes {e : E} {J : Set ℝ} {S : Shape C} (hS : S.IsLoose) {p : ℝ × ℝ}
    (hdom : ∀ t ∈ J, ((t, p) : ℝ × ℝ × ℝ) ∈ bandDom) (r : Fin S.graph.ribbons) (k : ℝ) :
    IsClosed (Prod.fst '' {x : J × Icc (0 : ℝ) 1 | S.strand r x.2 = G.bandMap e (x.1.1, p) ∧
      0 ≤ k * det3 (deriv (S.strand r) x.2) (fderiv ℝ (G.bandMap e) (x.1.1, p) (0, 1, 0))
        (fderiv ℝ (G.bandMap e) (x.1.1, p) (0, 0, 1))}) := by
  have hq : Continuous fun x : J × Icc (0 : ℝ) 1 => ((x.1.1, p) : ℝ × ℝ × ℝ) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_const
  have hqm : ∀ x : J × Icc (0 : ℝ) 1, ((x.1.1, p) : ℝ × ℝ × ℝ) ∈ bandDom := fun x =>
    hdom _ x.1.2
  have hs : Continuous fun x : J × Icc (0 : ℝ) 1 => (x.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  have hB : Continuous fun x : J × Icc (0 : ℝ) 1 =>
      fderiv ℝ (G.bandMap e) (x.1.1, p) :=
    ((G.bandMap_positive e).contDiffOn.continuousOn_fderiv_of_isOpen isOpen_bandDom
      (by simp)).comp_continuous hq hqm
  have h2 : Continuous fun x : J × Icc (0 : ℝ) 1 => fderiv ℝ (G.bandMap e) (x.1.1, p) (0, 1, 0) :=
    hB.clm_apply continuous_const
  have h3 : Continuous fun x : J × Icc (0 : ℝ) 1 => fderiv ℝ (G.bandMap e) (x.1.1, p) (0, 0, 1) :=
    hB.clm_apply continuous_const
  have h1 : Continuous fun x : J × Icc (0 : ℝ) 1 => deriv (S.strand r) x.2 :=
    ((hS.strand_contDiff r).continuous_deriv (by simp)).comp hs
  refine isClosedMap_fst_of_compactSpace _ ((isClosed_eq ((hS.strand_contDiff r).continuous.comp
    hs) ((G.bandMap_positive e).contDiffOn.continuousOn.comp_continuous hq hqm)).inter
      (isClosed_le (f := fun _ => (0 : ℝ))
        (g := fun x : J × Icc (0 : ℝ) 1 => k * det3 (deriv (S.strand r) x.2.1)
          (fderiv ℝ (G.bandMap e) (x.1.1, p) (0, 1, 0))
          (fderiv ℝ (G.bandMap e) (x.1.1, p) (0, 0, 1))) continuous_const ?_))
  have hd : Continuous fun w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
      det3 w.1 w.2.1 w.2.2 := by
    simp only [det3]
    fun_prop
  exact continuous_const.mul (hd.comp (h1.prodMk (h2.prodMk h3)))

/-- A map with finite range and closed fibres is locally constant. -/
theorem isLocallyConstant_of_isClosed_fibre {α β : Type*} [TopologicalSpace α] {g : α → β}
    (hfin : (range g).Finite) (h : ∀ b, IsClosed (g ⁻¹' {b})) : IsLocallyConstant g := by
  refine IsLocallyConstant.iff_isOpen_fiber.2 fun c => ?_
  rw [← isClosed_compl_iff, show (g ⁻¹' {c})ᶜ = ⋃ c' ∈ range g \ {c}, g ⁻¹' {c'} by
    ext t
    simp only [mem_compl_iff, mem_preimage, mem_iUnion, mem_sdiff, exists_prop]
    exact ⟨fun h => ⟨g t, ⟨mem_range_self t, h⟩, rfl⟩, fun ⟨c', ⟨_, hc⟩, he⟩ hc' =>
      hc (he.symm.trans hc')⟩]
  exact hfin.sdiff.isClosed_biUnion fun c' _ => h c'

/-- **A lane has one colour and one sign**: along the line of a point of `Q` straight data are
one signed colour, read towards increasing position along the edge. -/
theorem IsStraightOn.exists_lane {e : E} {J : Set ℝ} {Q : Set (ℝ × ℝ)} {S : Shape C}
    (h : IsStraightOn G e J Q S) (hS : S.IsLoose) (hJ : _root_.IsPreconnected J)
    (hJ' : J ⊆ Ioo 0 1) {p : ℝ × ℝ} (hp : p ∈ Q) (hp' : p ∈ crossSection) :
    ∃ c : C × Bool, ∀ t ∈ J, (∃ r, ∃ s ∈ Icc (0 : ℝ) 1, S.strand r s = G.bandMap e (t, p)) ∧
      ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, S.strand r s = G.bandMap e (t, p) →
        S.colouring.ribbon r = c.1 ∧ ∃ a b k : ℝ,
          0 < outward c.2 * (outward (S.graph.dir r) * a) ∧ 0 < b ∧
          deriv (S.strand r) s = fderiv ℝ (G.bandMap e) (t, p) (a, 0, 0) ∧
          S.framing r s = fderiv ℝ (G.bandMap e) (t, p) (k, 0, b) := by
  classical
  have hdom : ∀ t ∈ J, ((t, p) : ℝ × ℝ × ℝ) ∈ bandDom := fun t ht =>
    bandCoreDom_subset ⟨hJ' ht, hp'⟩
  have hit : ∀ t ∈ J, ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, S.strand r s = G.bandMap e (t, p) := by
    intro t ht
    have hx := (h.inter_eq.superset (mem_image_of_mem _ (show (t, p) ∈ J ×ˢ Q from ⟨ht, hp⟩)))
    rcases hx.1 with hx1 | hx1 <;> obtain ⟨k, z, hz, hz'⟩ := mem_iUnion.1 hx1
    · exact ⟨k, z, hz, hz'⟩
    · exact absurd (hz' ▸ mem_image_of_mem _ (show (t, p) ∈ J ×ˢ crossSection from ⟨ht, hp'⟩))
        (h.plaque_notMem k z hz)
  let B₂ : ℝ → ℝ × ℝ × ℝ := fun t => fderiv ℝ (G.bandMap e) (t, p) (0, 1, 0)
  let B₃ : ℝ → ℝ × ℝ × ℝ := fun t => fderiv ℝ (G.bandMap e) (t, p) (0, 0, 1)
  let T : Fin S.graph.ribbons → ℝ → ℝ → ℝ := fun r t s =>
    outward (S.graph.dir r) * det3 (deriv (S.strand r) s) (B₂ t) (B₃ t)
  let val : Fin S.graph.ribbons → ℝ → ℝ → C × Bool := fun r t s =>
    (S.colouring.ribbon r, decide (0 < T r t s))
  have hT : ∀ t ∈ J, ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, S.strand r s = G.bandMap e (t, p) →
      ∃ a b k : ℝ, 0 < outward (val r t s).2 * (outward (S.graph.dir r) * a) ∧ 0 < b ∧
        deriv (S.strand r) s = fderiv ℝ (G.bandMap e) (t, p) (a, 0, 0) ∧
        S.framing r s = fderiv ℝ (G.bandMap e) (t, p) (k, 0, b) ∧ T r t s ≠ 0 := by
    intro t ht r s hs he
    obtain ⟨a, b, k, ha, hb, h1, h2⟩ := h.strand_eq r s hs (t, p) ⟨ht, hp'⟩ he
    have hdet := (G.bandMap_positive e).det_pos (t, p) (hdom t ht)
    have hTe : T r t s = outward (S.graph.dir r) * a *
        det3 (fderiv ℝ (G.bandMap e) (t, p) (1, 0, 0)) (B₂ t) (B₃ t) := by
      simp only [T, B₂, B₃, h1]
      rw [det3_map]
      simp only [det3]
      ring
    have hne : outward (S.graph.dir r) * a ≠ 0 := mul_ne_zero (outward_ne_zero _) ha
    refine ⟨a, b, k, ?_, hb, h1, h2, hTe ▸ mul_ne_zero hne hdet.ne'⟩
    by_cases hpos : 0 < T r t s
    · simp only [val, hpos, decide_true, outward, if_true, one_mul]
      exact pos_of_mul_pos_left (hTe ▸ hpos) hdet.le
    · rcases hne.lt_or_gt with hlt | hgt
      · simp only [val, hpos, decide_false, outward, Bool.false_eq_true, if_false] at hlt ⊢
        linarith
      · exact absurd (hTe ▸ mul_pos hgt hdet) hpos
  have huniq : ∀ t r s r' s', s ∈ Icc (0 : ℝ) 1 → s' ∈ Icc (0 : ℝ) 1 →
      S.strand r s = G.bandMap e (t, p) → S.strand r' s' = G.bandMap e (t, p) →
      val r t s = val r' t s' := by
    intro t r s r' s' hs hs' he he'
    obtain ⟨rfl, hd⟩ := deriv_strand_eq_of_eq hS hs hs' (he.trans he'.symm)
    simp only [val, T, hd]
  let g : J → C × Bool := fun t =>
    val (hit t t.2).choose t (hit t t.2).choose_spec.choose
  have hg : ∀ (t : J) r s, s ∈ Icc (0 : ℝ) 1 → S.strand r s = G.bandMap e (t.1, p) →
      g t = val r t s := fun t r s hs he =>
    huniq t _ _ r s (hit t t.2).choose_spec.choose_spec.1 hs
      (hit t t.2).choose_spec.choose_spec.2 he
  -- the fibres of `g` are closed and finitely many
  let H : Fin S.graph.ribbons → Bool → Set J := fun r σ =>
    Prod.fst '' {x : J × Icc (0 : ℝ) 1 |
      S.strand r x.2 = G.bandMap e (x.1.1, p) ∧ 0 ≤ outward σ * T r x.1 x.2}
  have hclosed : ∀ r σ, IsClosed (H r σ) := fun r σ => by
    have h := isClosed_laneTimes (G := G) (e := e) hS hdom r (outward σ * outward (S.graph.dir r))
    simpa only [H, T, B₂, B₃, mul_assoc] using h
  have hfib : ∀ c, g ⁻¹' {c} = ⋃ r ∈ {r | S.colouring.ribbon r = c.1}, H r c.2 := by
    intro c
    ext t
    simp only [mem_preimage, mem_singleton_iff, mem_iUnion, exists_prop, mem_ofPred_eq, H,
      mem_image]
    constructor
    · rintro rfl
      obtain ⟨r, s, hs, he⟩ := hit t t.2
      rw [hg t r s hs he]
      refine ⟨r, rfl, (t, ⟨s, hs⟩), ⟨he, ?_⟩, rfl⟩
      by_cases hpos : 0 < T r t s
      · simpa [val, hpos, outward] using hpos.le
      · simpa [val, hpos, outward] using not_lt.1 hpos
    · rintro ⟨r, hr, ⟨t', s⟩, ⟨he, hpos⟩, rfl⟩
      rw [hg t' r s s.2 he]
      obtain ⟨a, b, k, -, -, -, -, hne⟩ := hT t' t'.2 r s s.2 he
      refine Prod.ext hr ?_
      rcases hb : c.2 <;> simp only [hb, outward, Bool.false_eq_true, if_true, if_false] at hpos
      · simpa [val] using not_lt.2 (by linarith)
      · simpa [val] using lt_of_le_of_ne (by linarith) hne.symm
  have hloc : IsLocallyConstant g := isLocallyConstant_of_isClosed_fibre
    ((finite_range fun x : Fin S.graph.ribbons × Bool => (S.colouring.ribbon x.1, x.2)).subset
      (range_subset_iff.2 fun t => ⟨((hit t t.2).choose, _), rfl⟩))
    fun c => hfib c ▸ (toFinite _).isClosed_biUnion fun r _ => hclosed r _
  have : PreconnectedSpace J := Subtype.preconnectedSpace hJ
  have : Nonempty (C × Bool) := ⟨(𝟙_ C, true)⟩
  obtain ⟨c, hc⟩ := hloc.exists_eq_const
  refine ⟨c, fun t ht => ⟨hit t ht, fun r s hs he => ?_⟩⟩
  obtain ⟨a, b, k, h0, hb, h1, h2, -⟩ := hT t ht r s hs he
  have hv : val r t s = c := (hg ⟨t, ht⟩ r s hs he).symm.trans (congrFun hc _)
  exact ⟨congrArg Prod.fst hv, a, b, k, hv ▸ h0, hb, h1, h2⟩

/-- **Straight data run straight through the boxes of the edge**, over the row of the signed
colours of their lanes. -/
theorem IsStraightOn.exists_straightThrough {e : E} {J : Set ℝ} {n : ℕ} {u : Fin n → ℝ}
    {S : Shape C} (h : IsStraightOn G e J (range fun i => (u i, (0 : ℝ))) S) (hS : S.IsLoose)
    (hJ : _root_.IsPreconnected J) (hJ' : J ⊆ Ioo 0 1)
    (hu : ∀ i, u i ∈ Ioo (-(3 / 4) : ℝ) (3 / 4)) :
    ∃ L : List (C × Bool), L.length = n ∧ ∀ (P : BandProfile) (η : ℝ),
      (∀ i : Fin n, P.across (laneY n i) = -u i) →
      MapsTo P.along (Icc (-η) (1 + η)) J →
      IsStraightThrough (P.bandBox G e) (boundary (listRow L)) η (shapeFigure S) := by
  choose f hf using fun i => h.exists_lane hS hJ hJ' (mem_range_self i)
    (show (u i, (0 : ℝ)) ∈ crossSection from ⟨hu i, by norm_num⟩)
  refine ⟨List.ofFn f, List.length_ofFn, fun P η hP hη => ?_⟩
  have hbox : ∀ p ∈ collaredCube η, P.coords p ∈ J ×ˢ crossSection := fun p hp =>
    ⟨hη hp.2.2, (P.coords_mem p).2⟩
  have hlane : ∀ (i : Fin n) (z : ℝ), P.coords (1 / 2, laneY n i, z) = (P.along z, u i, 0) :=
    fun i z => by simp only [BandProfile.coords, hP i, bandDepth_half, neg_neg]
  refine ⟨?_, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨c, rfl⟩ q ⟨p, hp, hpq⟩
    exact h.plaque_notMem c q.1 q.2 ⟨P.coords p, hbox p hp, hpq⟩
  · rintro z ⟨⟨r, s, hs, a', ha', b', hb', c', rfl⟩, p, hp, hpz⟩
    have hz : S.strand r s = G.bandMap e (P.coords p) := hpz.symm
    obtain ⟨⟨t, _⟩, ⟨ht, i, rfl⟩, hq⟩ := h.inter_eq.subset
      ⟨strand_mem_shapePoints (S := S) r hs, hz ▸ mem_image_of_mem _ (hbox p hp)⟩
    have hpq : P.coords p = (t, u i, 0) :=
      (G.bandMap_inj (bandCoreDom_subset (P.coords_mem p))
        (bandCoreDom_subset ⟨hJ' ht, hu i, by norm_num⟩) (hz.symm.trans hq.symm)).2
    have hp2 : p = (1 / 2, laneY n i, p.2.2) := by
      refine P.injective_coords (hpq.trans ?_)
      rw [hlane]
      simp only [BandProfile.coords, Prod.mk.injEq] at hpq
      rw [hpq.1]
    obtain ⟨-, hl⟩ := hf i t ht
    obtain ⟨hcol, a, b, k, ha, hb, hd, hfr⟩ := hl r s hs hq.symm
    have hδ := deriv_bandDepth_pos p.1
    have hα := P.deriv_along_pos p.2.2
    refine ⟨((p : ℝ × ℝ × ℝ), (0, 0, a' * (outward (S.graph.dir r) * a) / deriv P.along p.2.2),
      (b' * b / deriv bandDepth p.1, 0, (b' * k + c' * a) / deriv P.along p.2.2),
      (f i).1), ⟨⟨((1 / 2, laneY n i), (1, 0), (f i).1, (f i).2),
        (mem_boundary_listRow_ofFn f).2 ⟨i, rfl⟩,
        a' * (outward (f i).2 * (outward (S.graph.dir r) * a)) / deriv P.along p.2.2,
        by positivity, b' * b / deriv bandDepth p.1, by positivity, ?_⟩, hp⟩, ?_⟩
    · refine ⟨congrArg Prod.fst hp2, congrArg (fun x => x.2.1) hp2, rfl, rfl, ?_,
        (mul_one _).symm, (mul_zero _).symm, rfl⟩
      linear_combination (a' * (outward (S.graph.dir r) * a) / deriv P.along p.2.2) *
        (outward_mul_self (f i).2).symm
    · simp only [P.fderiv_bandBox, P.fderiv_coords, hcol, hd, hfr, hpq, ← map_smul, ← map_add]
      refine Prod.ext hpz (Prod.ext (congrArg (fderiv ℝ (G.bandMap e) (t, u i, 0)) ?_)
        (Prod.ext (congrArg (fderiv ℝ (G.bandMap e) (t, u i, 0)) ?_) rfl))
      · simp only [Prod.smul_mk, smul_eq_mul, mul_zero, neg_zero, Prod.mk.injEq, and_true]
        field_simp
      · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, neg_zero, add_zero,
          Prod.mk.injEq, true_and]
        refine ⟨?_, ?_⟩ <;> field_simp
  · rintro _ ⟨⟨⟨d, y, z⟩, ⟨t₁, t₂, t₃⟩, ⟨n₁, n₂, n₃⟩, X⟩, ⟨hcolumn, hp⟩, rfl⟩
    obtain ⟨a₀, ha₀, x, hx, y', hy', h1, h2, h3, h4, h5, h6, h7, h8⟩ := hcolumn
    obtain ⟨i, rfl⟩ := (mem_boundary_listRow_ofFn f).1 ha₀
    simp only [mul_one, mul_zero] at h1 h2 h3 h4 h5 h6 h7 h8
    subst h1 h2 h3 h4 h5 h6 h7 h8
    have ht : P.along z ∈ J := hη hp.2.2
    obtain ⟨⟨r, s, hs, he⟩, hl⟩ := hf i _ ht
    obtain ⟨hcol, a, b, k, ha, hb, hd, hfr⟩ := hl r s hs he
    refine ⟨⟨r, s, hs, x * outward (f i).2 * deriv P.along z / (outward (S.graph.dir r) * a), ?_,
      n₁ * deriv bandDepth (1 / 2) / b, ?_,
      (n₃ * deriv P.along z - n₁ * deriv bandDepth (1 / 2) / b * k) / a, ?_⟩,
      mem_image_of_mem _ hp⟩
    · have hα := P.deriv_along_pos z
      have : x * outward (f i).2 * deriv P.along z / (outward (S.graph.dir r) * a) =
          x * deriv P.along z / (outward (f i).2 * (outward (S.graph.dir r) * a)) := by
        rw [div_eq_div_iff (mul_ne_zero_iff.1 ha.ne').2 ha.ne']
        linear_combination
          (x * deriv P.along z * (outward (S.graph.dir r) * a)) * outward_mul_self (f i).2
      rw [this]
      positivity
    · have hδ := deriv_bandDepth_pos (1 / 2)
      positivity
    · have hσ : P.bandBox G e (1 / 2, laneY n i, z) = G.bandMap e (P.along z, u i, 0) :=
        congrArg (G.bandMap e) (hlane i z)
      have hne := mul_ne_zero_iff.1 (mul_ne_zero_iff.1 ha.ne').2
      simp only [P.fderiv_bandBox, hlane, P.fderiv_coords, hcol, hd, hfr, ← map_smul, ← map_add]
      refine Prod.ext (hσ.trans he.symm)
        (Prod.ext (congrArg (fderiv ℝ (G.bandMap e) (P.along z, u i, 0)) ?_)
          (Prod.ext (congrArg (fderiv ℝ (G.bandMap e) (P.along z, u i, 0)) ?_) rfl))
      · have := hne.1
        have := hne.2
        simp only [Prod.smul_mk, smul_eq_mul, mul_zero, neg_zero, Prod.mk.injEq, and_true]
        field_simp
      · have := hne.2
        simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, neg_zero, add_zero,
          Prod.mk.injEq, true_and]
        refine ⟨?_, ?_⟩ <;> field_simp
        ring

end Straight

end LatticeConjectures.Skein
