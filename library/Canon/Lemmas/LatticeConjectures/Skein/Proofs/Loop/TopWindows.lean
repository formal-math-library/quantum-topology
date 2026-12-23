/-
The top row of a stack as the three windows of the ends of the lanes of the bands.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.StackLines

/-!
# The windows of the top row of a stack

From left to right the top row at a vertex lists, leg by leg, the ends of the lanes of the band
of that leg: the lanes in their order at the tail of the band and, with the opposite signs, in
the reverse order at its head. So it has the entries of three rows side by side, one for each
leg, and a morphism into it is carried to that row without changing the colour of its coupon.

## Main definitions

* `LatticeConjectures.Skein.ThickGraph.endList`: the signed colours of the ends of the lanes of
  a band at one of its darts.
* `LatticeConjectures.Skein.ThickGraph.windowRow`: the rows of the windows of a vertex.
* `LatticeConjectures.Skein.rowTransport`: the isomorphism of two rows with the same entries.

## Main results

* `LatticeConjectures.Skein.ThickGraph.ofFn_stackPoint_topLabelAt`: the top points are the
  windows in their order.
* `LatticeConjectures.Skein.ThickGraph.ends_topRow_eq_windows`: the entries of the top row.
* `LatticeConjectures.Skein.arrow_comp_rowTransport`: the colour of a coupon does not change.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB Set Function RibbonGraphB RibbonDiagramB

noncomputable section

namespace LatticeConjectures.Skein

universe u w v

section Transport

variable {C : Type w} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X Y : FreeMonoidalCategory (C × Bool)}

/-- The isomorphism of the objects of two rows with the same entries. -/
def rowTransport (h : ends X = ends Y) : obj X ≅ obj Y :=
  (rowIso X).symm ≪≫
    eqToIso (congrArg tensorList (by rw [endObjs_eq_map, endObjs_eq_map, h])) ≪≫ rowIso Y

/-- The colour of a coupon does not change with the bracketing of its top row. -/
theorem arrow_comp_rowTransport {Z : FreeMonoidalCategory (C × Bool)} (h : ends X = ends Y)
    (φ : obj Z ⟶ obj X) :
    Arrow.mk ((rowIso Z).hom ≫ (φ ≫ (rowTransport h).hom) ≫ (rowIso Y).inv) =
      Arrow.mk ((rowIso Z).hom ≫ φ ≫ (rowIso X).inv) := by
  have key : ∀ {A B B' : C} (f : A ⟶ B) (e : B = B'),
      Arrow.mk (f ≫ eqToHom e) = Arrow.mk f := by
    rintro A B B' f rfl
    simp
  simp only [rowTransport, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]
  rw [← Category.assoc ((rowIso Z).hom), ← Category.assoc ((rowIso Z).hom ≫ φ), key,
    Category.assoc]

end Transport

variable {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}
  {P : Type*}

namespace ThickGraph

variable (G : ThickGraph Γ) {C : Type w}

/-- The signed colours of the ends of the lanes of a band at one of its darts, from left to right
in the chart of its vertex, for lanes numbered from left to right along the band. -/
def endList {n : E → ℕ} (a : ∀ e, Fin (n e) → C × Bool) (d : D) : List (C × Bool) :=
  bif G.isHead d then List.ofFn fun j => ((a (Γ.edge d) j.rev).1, !(a (Γ.edge d) j.rev).2)
  else List.ofFn (a (Γ.edge d))

/-- The row of the window of a leg of a vertex, the legs counted from left to right. -/
def windowRow {n : E → ℕ} (a : ∀ e, Fin (n e) → C × Bool) (v : V) (i : Fin 3) :
    FreeMonoidalCategory (C × Bool) :=
  listRow (G.endList a ((G.legDarts v)[i.1]'i.2))

/-- The three windows have the ends at the three legs. -/
theorem ends_windowRow {n : E → ℕ} (a : ∀ e, Fin (n e) → C × Bool) (v : V) :
    ends ((G.windowRow a v 0).tensor ((G.windowRow a v 1).tensor (G.windowRow a v 2))) =
      ((G.legDarts v).map (G.endList a)).flatten := by
  simp [RibbonDiagramB.ends, windowRow, ends_listRow, legDarts]

variable {G} {L : PlaquetteCurves Γ P} {p : P} {v : V}

/-- The distance of a line from the middle of its edge is less than `1`. -/
theorem lineU_mem (i : LineIndex L p) : G.lineU L p i ∈ Ioo (-1 : ℝ) 1 := by
  rcases i with k | e
  · obtain ⟨h1, h2⟩ := laneU_mem_Ioo (G := G) k.2
    constructor <;> simp only [lineU, Sum.elim_inl] <;> linarith
  · simp [lineU]

/-- The entries of the top row are the ends of the lines at the vertex. -/
theorem mem_ofFn_topLabelAt_iff {K : StackProfile}
    (hK : ∀ i : TopLabel L p v, K.across (G.topPlace L p v i) = G.topPosition i.1)
    {X : C} {dir : Bool} {up : E → Bool} {col : E → C} {x : ℝ × C × Bool} :
    x ∈ (List.ofFn fun j => (G.topPosition (G.topLabelAt L p v j).1,
        G.stackPoint X dir up col (G.topLabelAt L p v j).1)) ↔
      ∃ i b, Γ.vert (G.endDart (lineEdge L p i) b) = v ∧
        x = (G.laneEndPlace (lineEdge L p i) (G.lineU L p i) b,
          Sum.elim (fun _ => X) col i, !(b == G.lineDir L p dir up i)) := by
  have hrange : ∀ i : TopLabel L p v, G.topPosition i.1 ∈ range K.across := fun i =>
    K.mem_range_across (Ioo_subset_Icc_self (topPosition_mem_box (G := G) i.1))
  have hrange' : ∀ e b i, G.laneEndPlace e (G.lineU L p i) b ∈ range K.across := fun e b i =>
    K.mem_range_across (G.laneEndPlace_mem e b (lineU_mem i))
  constructor
  · intro hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
    obtain ⟨i, b, hv, he⟩ := (G.mem_boundary_topRow_iff_line (X := X) (dir := dir)
      (up := up) (col := col) hK _).1
      ((G.mem_boundary_topRow hK).2 ⟨G.topLabelAt L p v j, rfl⟩)
    simp only [Prod.mk.injEq, true_and] at he
    obtain ⟨hr, hc, hd⟩ := he
    refine ⟨i, b, hv, Prod.ext ?_ (Prod.ext hc hd)⟩
    rw [← K.across_rowAt (hrange _), hr, K.across_rowAt (hrange' _ _ _)]
  · rintro ⟨i, b, hv, rfl⟩
    obtain ⟨l, he⟩ := (G.mem_boundary_topRow hK).1
      ((G.mem_boundary_topRow_iff_line (X := X) (dir := dir) (up := up) (col := col) hK _).2
        ⟨i, b, hv, rfl⟩)
    simp only [Prod.mk.injEq, true_and] at he
    obtain ⟨hr, hc, hd⟩ := he
    refine List.mem_ofFn.2 ⟨(G.topLabelAt L p v).symm l, ?_⟩
    rw [Equiv.apply_symm_apply]
    refine Prod.ext ?_ (Prod.ext hc.symm hd.symm)
    rw [← K.across_rowAt (hrange l), ← hr, K.across_rowAt (hrange' _ _ _)]

variable {n : E → ℕ} {line : ∀ e, Fin (n e) → LineIndex L p}
  (hline : ∀ i, ∃ k, line (lineEdge L p i) k = i)
  (hedge : ∀ e k, lineEdge L p (line e k) = e)
  (hanti : ∀ e, StrictAnti fun k => G.lineU L p (line e k))
  {X : C} {dir : Bool} {up : E → Bool} {col : E → C} {a : ∀ e, Fin (n e) → C × Bool}
  (ha : ∀ e k, a e k = (Sum.elim (fun _ => X) col (line e k), G.lineDir L p dir up (line e k)))
include hline hedge hanti ha

/-- **The top points are the ends of the lanes**, leg after leg from left to right. -/
theorem ofFn_stackPoint_topLabelAt :
    List.ofFn (fun j => G.stackPoint X dir up col (G.topLabelAt L p v j).1) =
      ((G.legDarts v).map (G.endList a)).flatten := by
  obtain ⟨K, -, hK⟩ := G.exists_topProfile (L := L) (p := p) (v := v) (top := 1)
    ⟨by norm_num, by norm_num⟩
  have hleg : ∀ d ∈ G.legDarts v, Γ.vert d = v := fun d hd => by
    simp only [legDarts, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> simp [Γ.vert_rot_apply, G.vert_base]
  -- the ends at a dart with their positions
  set ends' : ∀ e, Bool → List (ℝ × C × Bool) := fun e b => bif b then
      List.ofFn fun j => (G.laneEndPlace e (G.lineU L p (line e j.rev)) true,
        (a e j.rev).1, !(a e j.rev).2)
    else List.ofFn fun j => (G.laneEndPlace e (G.lineU L p (line e j)) false, a e j) with hends
  set win : D → List (ℝ × C × Bool) := fun d => ends' (Γ.edge d) (G.isHead d) with hwin
  have hmap : ((G.legDarts v).map win).flatten.map Prod.snd =
      ((G.legDarts v).map (G.endList a)).flatten := by
    rw [List.map_flatten, List.map_map]
    refine congrArg List.flatten (List.map_congr_left fun d _ => ?_)
    cases h : G.isHead d <;> simp [hwin, hends, endList, h, List.map_ofFn, Function.comp_def]
  have hplace : ∀ d, ∀ x ∈ win d, x.1 ∈ Ioo (legPosition Γ G.base d - 1 / 4)
      (legPosition Γ G.base d + 1 / 4) := by
    intro d x hx
    cases h : G.isHead d <;>
      simp only [hwin, hends, h, cond_true, cond_false, List.mem_ofFn] at hx <;>
      obtain ⟨j, rfl⟩ := hx <;> rw [laneEndPlace, ← h, G.endDart_isHead, h]
    · obtain ⟨h1, h2⟩ := lineU_mem (G := G) (line (Γ.edge d) j)
      simp only [outward, Bool.false_eq_true, if_false]
      constructor <;> linarith
    · obtain ⟨h1, h2⟩ := lineU_mem (G := G) (line (Γ.edge d) j.rev)
      simp only [outward, if_true]
      constructor <;> linarith
  have hwins : ∀ d, (win d).Pairwise fun x y => x.1 < y.1 := by
    intro d
    cases h : G.isHead d <;> simp only [hwin, hends, h, cond_true, cond_false, List.pairwise_ofFn]
    · intro i j hij
      have : G.lineU L p (line (Γ.edge d) j) < G.lineU L p (line (Γ.edge d) i) :=
        hanti (Γ.edge d) hij
      simp only [laneEndPlace, outward, Bool.false_eq_true, if_false]
      linarith
    · intro i j hij
      have : G.lineU L p (line (Γ.edge d) i.rev) < G.lineU L p (line (Γ.edge d) j.rev) :=
        hanti (Γ.edge d) (Fin.rev_lt_rev.2 hij)
      simp only [laneEndPlace, outward, if_true]
      linarith
  have hsorted : ((G.legDarts v).map win).flatten.Pairwise fun x y => x.1 < y.1 := by
    refine List.pairwise_flatten.2 ⟨fun l hl => ?_, ?_⟩
    · obtain ⟨d, -, rfl⟩ := List.mem_map.1 hl
      exact hwins d
    · obtain ⟨h1, h0, h2⟩ := G.legPosition_values L.trivalent v
      refine List.pairwise_map.2 (List.Pairwise.imp (R := fun d d' =>
        legPosition Γ G.base d + 1 ≤ legPosition Γ G.base d') (fun {d d'} hd x hx y hy => ?_)
        (by simp [legDarts, h1, h0, h2]))
      linarith [(hplace d x hx).2, (hplace d' y hy).1]
  set tops : List (ℝ × C × Bool) := List.ofFn fun j =>
    (G.topPosition (G.topLabelAt L p v j).1, G.stackPoint X dir up col (G.topLabelAt L p v j).1)
  have htops : tops.Pairwise fun x y => x.1 < y.1 :=
    List.pairwise_ofFn.2 fun i j hij => G.strictMono_topPosition hij
  have hmem : ∀ x, x ∈ tops ↔ x ∈ ((G.legDarts v).map win).flatten := by
    intro x
    rw [show x ∈ tops ↔ _ from G.mem_ofFn_topLabelAt_iff hK, List.mem_flatten]
    constructor
    · rintro ⟨i, b, hv, rfl⟩
      obtain ⟨k, hk⟩ := hline i
      refine ⟨win (G.endDart (lineEdge L p i) b), List.mem_map.2 ⟨_, ?_, rfl⟩, ?_⟩
      · simp only [legDarts, List.mem_cons, List.not_mem_nil, or_false]
        rcases L.trivalent.eq_or_eq_or_eq_of_vert_eq (r := G.base v)
          (hv.trans (G.vert_base v).symm) with h | h | h <;> tauto
      · change _ ∈ ends' _ _
        rw [G.edge_endDart, G.isHead_endDart]
        cases b <;> simp only [hends, cond_true, cond_false, List.mem_ofFn]
        · exact ⟨k, by rw [ha, hk]; cases G.lineDir L p dir up i <;> rfl⟩
        · exact ⟨k.rev, by rw [Fin.rev_rev, ha, hk]; cases G.lineDir L p dir up i <;> rfl⟩
    · rintro ⟨l, hl, hx⟩
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hl
      cases h : G.isHead d <;>
        simp only [hwin, hends, h, cond_true, cond_false, List.mem_ofFn] at hx <;>
        obtain ⟨j, rfl⟩ := hx
      · refine ⟨line (Γ.edge d) j, false, ?_, ?_⟩
        · rw [hedge, ← h, G.endDart_isHead, hleg d hd]
        · rw [hedge, ha]
          cases G.lineDir L p dir up (line (Γ.edge d) j) <;> rfl
      · refine ⟨line (Γ.edge d) j.rev, true, ?_, ?_⟩
        · rw [hedge, ← h, G.endDart_isHead, hleg d hd]
        · rw [hedge, ha]
          cases G.lineDir L p dir up (line (Γ.edge d) j.rev) <;> rfl
  have heq : tops = ((G.legDarts v).map win).flatten :=
    List.Perm.eq_of_pairwise (fun x y _ _ h h' => absurd h' (not_lt.2 h.le)) htops hsorted
      ((List.perm_ext_iff_of_nodup (htops.imp fun {x y} h e => h.ne (congrArg Prod.fst e))
        (hsorted.imp fun {x y} h e => h.ne (congrArg Prod.fst e))).2 hmem)
  rw [← hmap, ← heq, List.map_ofFn]
  rfl

/-- **The top row has the entries of the three windows.** -/
theorem ends_topRow_eq_windows :
    ends (G.topRow L p v X dir up col) =
      ends ((G.windowRow a v 0).tensor ((G.windowRow a v 1).tensor (G.windowRow a v 2))) := by
  rw [G.ends_windowRow, ← ofFn_stackPoint_topLabelAt (X := X) (dir := dir) (up := up) (col := col)
    hline hedge hanti ha]
  change [] ++ ends (listRow _) = _
  rw [ends_listRow]
  rfl

end ThickGraph

end LatticeConjectures.Skein
