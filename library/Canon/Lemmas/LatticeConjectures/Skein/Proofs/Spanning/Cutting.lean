/-
Loose data cut along boxes through which they run straight.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.CutPieces

/-!
# Cutting loose data along boxes

Loose data that run straight through disjoint collared boxes are cut at the faces of the boxes:
the parts outside the boxes are data outside them, with the same boundary at the bottom and at
the top of each box, and the figure is theirs joined with the images of the vertical ribbons over
the boundaries.

## Main definitions

* `LatticeConjectures.Skein.IsCutData.cutGraph`: the ribbon graph of the pieces.
* `LatticeConjectures.Skein.IsCutData.cut`: the cut data.

## Main results

* `LatticeConjectures.Skein.exists_cut`: loose data are cut along boxes.
* `LatticeConjectures.Skein.shapeFigure_eq_sup_cylinders`: the figure is that of the cut data
  with the vertical ribbons in the boxes.
-/

open CategoryTheory MonoidalCategory Set Filter Function RibbonGraphB
open RibbonGraphB.SurfaceDiagram (pieceEnd)
open scoped ContDiff Topology

universe v u

noncomputable section

namespace LatticeConjectures.Skein

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {ι : Type}
  {σ : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {A : ι → Boundary C} {η : ℝ} {S : Shape C}

variable (σ A S) in
/-- The pieces of the ribbons outside the boxes. -/
abbrev CutPiece : Type :=
  {q : Fin S.graph.ribbons × ℝ × ℝ // IsCutPiece σ A S q.1 q.2}

namespace IsCutData

/-- The pieces are finitely many. -/
theorem finite_cutPiece (h : IsCutData σ A η S) [Finite ι] : Finite (CutPiece σ A S) :=
  h.finite_pieces.to_subtype

variable (h : IsCutData σ A η S) [Finite ι]
include h

/-- An enumeration of the pieces. -/
def piece : Fin (Nat.card (CutPiece σ A S)) ≃ CutPiece σ A S :=
  have := h.finite_cutPiece
  (Finite.equivFin _).symm

/-- A leg of a coupon is the end of a piece. -/
theorem exists_legPiece {c : Fin S.graph.coupons} {top : Bool}
    {l : Fin S.graph.ribbons × Bool} (hl : l ∈ S.graph.legs c top) :
    ∃ q : CutPiece σ A S, q.1.1 = l.1 ∧ pieceEnd q.1.2 l.2 = level l.2 := by
  have hr : S.graph.annular l.1 = false :=
    Bool.eq_false_iff.2 fun hr => S.graph.annular_not_leg l.1 l.2 c top hr hl
  obtain ⟨p, hp, n, hn, hmem⟩ := h.exists_piece_of_mem
    (Icc_subset_paramDomain S l.1 (level_mem_Icc l.2))
    (Or.inl (h.level_notMem_filledBoxes hr l.2))
  refine ⟨⟨(l.1, p), hp⟩, rfl, ?_⟩
  obtain rfl := hn hr
  rw [Int.cast_zero, add_zero] at hmem
  have hd := hp.Icc_subset
  rw [paramDomain_eq_Icc hr] at hd
  have h1 := hd (left_mem_Icc.2 hp.lt.le)
  have h2 := hd (right_mem_Icc.2 hp.lt.le)
  cases hl2 : l.2 <;> rw [hl2] at hmem <;>
    simp only [level, Bool.false_eq_true, ↓reduceIte] at hmem <;>
    simp only [pieceEnd, level, Bool.false_eq_true, ↓reduceIte] <;>
    linarith [hmem.1, hmem.2, h1.1, h2.2]

omit [Finite ι] in
/-- Pieces with an end at the same base of a ribbon are equal. -/
theorem piece_ext {q q' : CutPiece σ A S} {e : Bool} (hr : q.1.1 = q'.1.1)
    (hq : pieceEnd q.1.2 e = level e) (hq' : pieceEnd q'.1.2 e = level e) : q = q' := by
  obtain ⟨⟨r, p⟩, hp⟩ := q
  obtain ⟨⟨r', p'⟩, hp'⟩ := q'
  dsimp only at hr hq hq'
  subst hr
  have hm : ∀ {p : ℝ × ℝ}, IsCutPiece σ A S r p → pieceEnd p e = level e →
      level e ∈ Icc p.1 p.2 := fun hp he => by
    rw [← he]
    cases e
    exacts [left_mem_Icc.2 hp.lt.le, right_mem_Icc.2 hp.lt.le]
  obtain ⟨rfl, -⟩ :=
    hp.eq_of_mem h hp' (hm hp hq) (hm hp' hq') ⟨0, by simp, fun _ => rfl⟩
  rfl

/-- The piece of a leg. -/
def legPiece {c : Fin S.graph.coupons} {top : Bool} {l : Fin S.graph.ribbons × Bool}
    (hl : l ∈ S.graph.legs c top) : CutPiece σ A S :=
  (h.exists_legPiece hl).choose

/-- The legs of the pieces. -/
def cutLegs (c : Fin S.graph.coupons) (top : Bool) :
    List (Fin (Nat.card (CutPiece σ A S)) × Bool) :=
  (S.graph.legs c top).attach.map fun l => (h.piece.symm (h.legPiece l.2), l.1.2)

/-- A base of a piece is a leg exactly when it lies at a leg of the data. -/
theorem mem_cutLegs {c : Fin S.graph.coupons} {top : Bool}
    {i : Fin (Nat.card (CutPiece σ A S))} {e : Bool} :
    (i, e) ∈ h.cutLegs c top ↔ ((h.piece i).1.1, e) ∈ S.graph.legs c top ∧
      pieceEnd (h.piece i).1.2 e = level e := by
  unfold cutLegs
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨⟨r, e'⟩, hl⟩, -, hie⟩
    simp only [Prod.mk.injEq] at hie
    obtain ⟨rfl, rfl⟩ := hie
    rw [Equiv.apply_symm_apply]
    obtain ⟨h1, h2⟩ := (h.exists_legPiece hl).choose_spec
    exact ⟨by rw [legPiece, h1]; exact hl, h2⟩
  · rintro ⟨hl, he⟩
    refine ⟨⟨_, hl⟩, List.mem_attach _ _, Prod.ext ?_ rfl⟩
    rw [Equiv.symm_apply_eq]
    obtain ⟨h1, h2⟩ := (h.exists_legPiece hl).choose_spec
    exact h.piece_ext h1 h2 he

open Classical in
/-- The ribbon graph of the pieces. -/
abbrev cutGraph : RibbonGraphB where
  ribbons := Nat.card (CutPiece σ A S)
  coupons := S.graph.coupons
  dir i := S.graph.dir (h.piece i).1.1
  annular i := decide (IsCutLoop σ S (h.piece i).1.1)
  legs := h.cutLegs
  legs_nodup c top := by
    refine List.Nodup.map (fun l l' e => ?_) (List.nodup_attach.2 (S.graph.legs_nodup _ _))
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at e
    refine Subtype.ext (Prod.ext ?_ e.2)
    rw [← (h.exists_legPiece l.2).choose_spec.1, ← (h.exists_legPiece l'.2).choose_spec.1]
    exact congrArg (fun q : CutPiece σ A S => q.1.1) e.1
  legs_disjoint c top c' top' hne l hl hl' := by
    obtain ⟨i, e⟩ := l
    exact S.graph.legs_disjoint c top c' top' hne (h.mem_cutLegs.1 hl).1 (h.mem_cutLegs.1 hl').1
  annular_not_leg i e c top hi hl := by
    rw [decide_eq_true_eq] at hi
    exact S.graph.annular_not_leg _ e c top hi.1 (h.mem_cutLegs.1 hl).1

/-- The object of a base of a coupon is unchanged. -/
theorem baseColour_cutGraph (c : Fin S.graph.coupons) (top : Bool) :
    h.cutGraph.baseColour (fun i => S.colouring.ribbon (h.piece i).1.1) c top =
      S.graph.baseColour S.colouring.ribbon c top := by
  refine congrArg tensorList ?_
  change (h.cutLegs c top).map _ = _
  unfold cutLegs
  conv_rhs => rw [← List.attach_map_subtype_val (S.graph.legs c top)]
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun l _ => ?_
  change RibbonGraphB.legColour h.cutGraph _ (!top)
      ((h.piece.symm (h.legPiece l.2), l.1.2) : Fin h.cutGraph.ribbons × Bool) =
    S.graph.legColour S.colouring.ribbon (!top) l.1
  have e : (h.piece (h.piece.symm (h.legPiece l.2))).1.1 = l.1.1 := by
    rw [Equiv.apply_symm_apply]
    exact (h.exists_legPiece l.2).choose_spec.1
  exact congrArg (fun r => if ((l.1.2 == S.graph.dir r) == !top)
    then S.colouring.ribbon r else (S.colouring.ribbon r)ᘁ) e

/-- The colouring of the pieces. -/
def cutColouring : h.cutGraph.Colouring C where
  ribbon i := S.colouring.ribbon (h.piece i).1.1
  coupon c := eqToHom (h.baseColour_cutGraph c false) ≫ S.colouring.coupon c ≫
    eqToHom (h.baseColour_cutGraph c true).symm

/-- The parameter of a piece. -/
def param (i : Fin (Nat.card (CutPiece σ A S))) : ℝ → ℝ :=
  (h.exists_piece_curve (h.piece i).2).choose

/-- The framing of a piece. -/
def cutFraming (i : Fin (Nat.card (CutPiece σ A S))) : ℝ → ℝ × ℝ × ℝ :=
  (h.exists_piece_curve (h.piece i).2).choose_spec.choose

/-- **The cut data.** -/
abbrev cut : Shape C :=
  Shape.mk h.cutGraph h.cutColouring
    (fun i t => S.strand (h.piece i).1.1 (h.param i t)) h.cutFraming S.plaque

variable (i : Fin (Nat.card (CutPiece σ A S)))

/-- The properties of the parameter and the framing of a piece. -/
theorem curve_spec : ContDiff ℝ ∞ (h.param i) ∧ ContDiff ℝ ∞ (h.cutFraming i) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv (h.param i) t) ∧
    (∀ e, h.param i (level e) = pieceEnd (h.piece i).1.2 e) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∃ b > (0 : ℝ), ∃ c : ℝ, h.cutFraming i t =
      b • S.framing (h.piece i).1.1 (h.param i t) +
        c • deriv (S.strand (h.piece i).1.1) (h.param i t)) ∧
    (IsCutLoop σ S (h.piece i).1.1 →
      (∀ t, h.param i t = t) ∧ h.cutFraming i = S.framing (h.piece i).1.1) ∧
    (∀ e, ¬ IsCrossing σ A (S.strand (h.piece i).1.1 (pieceEnd (h.piece i).1.2 e)) →
      h.cutFraming i (level e) =
        S.framing (h.piece i).1.1 (pieceEnd (h.piece i).1.2 e)) ∧
    ∀ e, ¬ IsCutLoop σ S (h.piece i).1.1 →
      IsCrossing σ A (S.strand (h.piece i).1.1 (pieceEnd (h.piece i).1.2 e)) →
      ∃ j top, ∃ a ∈ (A j).pts, S.colouring.ribbon (h.piece i).1.1 = a.2.2.1 ∧
        a.2.2.2 = ((e == S.graph.dir (h.piece i).1.1) == !top) ∧
          IsOuterEnd (σ j) (fun s => S.strand (h.piece i).1.1 (h.param i s)) (h.cutFraming i)
            e top a.1 a.2.1 :=
  (h.exists_piece_curve (h.piece i).2).choose_spec.choose_spec

/-- The parameter of a piece increases. -/
theorem strictMonoOn_param : StrictMonoOn (h.param i) (Icc 0 1) := by
  obtain ⟨h1, -, h2, -⟩ := h.curve_spec i
  exact strictMonoOn_of_deriv_pos (convex_Icc 0 1) h1.continuous.continuousOn
    fun t ht => h2 t (interior_subset ht)

/-- The parameter of a piece runs over the piece. -/
theorem image_param : h.param i '' Icc 0 1 = Icc (h.piece i).1.2.1 (h.piece i).1.2.2 := by
  obtain ⟨h1, -, -, h2, -⟩ := h.curve_spec i
  have e0 : h.param i 0 = (h.piece i).1.2.1 := h2 false
  have e1 : h.param i 1 = (h.piece i).1.2.2 := h2 true
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    rw [← e0, ← e1]
    exact ⟨(h.strictMonoOn_param i).monotoneOn (left_mem_Icc.2 zero_le_one) ht ht.1,
      (h.strictMonoOn_param i).monotoneOn ht (right_mem_Icc.2 zero_le_one) ht.2⟩
  · rw [← e0, ← e1]
    exact intermediate_value_Icc zero_le_one h1.continuous.continuousOn

/-- A parameter in a piece. -/
theorem param_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    h.param i t ∈ Icc (h.piece i).1.2.1 (h.piece i).1.2.2 :=
  (h.image_param i).subset (mem_image_of_mem _ ht)

/-- A parameter of a piece is a parameter of its ribbon. -/
theorem param_mem_domain {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    h.param i t ∈ paramDomain S (h.piece i).1.1 :=
  (h.piece i).2.Icc_subset (h.param_mem i ht)

/-- The velocity of a piece. -/
theorem deriv_cut_strand (t : ℝ) :
    deriv (fun s => S.strand (h.piece i).1.1 (h.param i s)) t =
      deriv (h.param i) t • deriv (S.strand (h.piece i).1.1) (h.param i t) :=
  (HasDerivAt.scomp t
    ((h.loose.strand_contDiff _).differentiable (by simp) _).hasDerivAt
    (((h.curve_spec i).1.differentiable (by simp) t).hasDerivAt)).deriv

/-- The free bases of the cut data are the ends of pieces at crossings. -/
theorem isFree_cut_iff (e : Bool) :
    h.cutGraph.IsFree (i, e) ↔ ¬ IsCutLoop σ S (h.piece i).1.1 ∧
      IsCrossing σ A (S.strand (h.piece i).1.1 (pieceEnd (h.piece i).1.2 e)) := by
  simp only [RibbonGraphB.IsFree, cutGraph, decide_eq_false_iff_not]
  constructor
  · rintro ⟨hl, hfree⟩
    refine ⟨hl, ?_⟩
    rcases (h.piece i).2 with ⟨hl', -⟩ | ⟨harc, -⟩
    · exact absurd hl' hl
    rcases harc.end_cases e with hc | ⟨hr, he⟩
    · exact hc
    · obtain ⟨c, top, hleg⟩ := h.exists_leg hr e
      exact absurd (h.mem_cutLegs.2 ⟨hleg, he⟩) (hfree c top)
  · rintro ⟨hl, hc⟩
    refine ⟨hl, fun c top hmem => ?_⟩
    obtain ⟨hleg, he⟩ := h.mem_cutLegs.1 hmem
    have hr : S.graph.annular (h.piece i).1.1 = false :=
      Bool.eq_false_iff.2 fun hr => S.graph.annular_not_leg _ _ c top hr hleg
    exact h.level_notMem_filledBoxes hr e (he ▸ hc.mem_filledBoxes)

/-- A point of the cut data in the boxes is a free base. -/
theorem exists_free_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hm : S.strand (h.piece i).1.1 (h.param i t) ∈ filledBoxes σ) :
    ∃ e, h.cutGraph.IsFree (i, e) ∧ t = level e := by
  rcases h.piece_cases (h.piece i).2 (h.param_mem i ht) with hn | ⟨hl, hc, e, he⟩
  · exact absurd hm hn
  refine ⟨e, (h.isFree_cut_iff i e).2 ⟨hl, he ▸ hc⟩,
    (h.strictMonoOn_param i).injOn ht (level_mem_Icc e) ?_⟩
  rw [(h.curve_spec i).2.2.2.1 e, he]

/-- Pieces meet only in themselves. -/
theorem cut_strand_injective {k : Fin (Nat.card (CutPiece σ A S))} {t t' : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (he : S.strand (h.piece i).1.1 (h.param i t) = S.strand (h.piece k).1.1 (h.param k t')) :
    i = k ∧ (t = t' ∨ IsCutLoop σ S (h.piece i).1.1 ∧ |t - t'| = 1) := by
  obtain ⟨hr, hn⟩ :=
    h.exists_shift_of_eq (h.param_mem_domain i ht) (h.param_mem_domain k ht') he
  have hk := (h.piece k).2
  rw [← hr] at hk
  obtain ⟨hp, hy⟩ :=
    (h.piece i).2.eq_of_mem h hk (h.param_mem i ht) (h.param_mem k ht') hn
  obtain rfl : i = k := h.piece.injective (Subtype.ext (Prod.ext hr hp))
  refine ⟨rfl, hy.imp (fun hy => (h.strictMonoOn_param i).injOn ht ht' hy) fun ⟨hl, hy⟩ => ?_⟩
  obtain ⟨hid, -⟩ := (h.curve_spec i).2.2.2.2.2.1 hl
  exact ⟨hl, by rwa [hid, hid] at hy⟩

/-- The legs of a coupon of the cut data are attached to its square. -/
theorem cut_legs_attached (c : Fin S.graph.coupons) (top : Bool) :
    ∃ xs : List ℝ, xs.SortedLT ∧ (∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1) ∧
      List.Forall₂ (fun b x => IsLegAt (h.cut.strand b.1) (h.cut.framing b.1) (h.cut.plaque c)
        b.2 top x) (h.cutLegs c top) xs := by
  obtain ⟨xs, hsort, hxs, hall⟩ := h.loose.legs_attached c top
  refine ⟨xs, hsort, hxs, ?_⟩
  rw [← List.attach_map_subtype_val (S.graph.legs c top), List.forall₂_map_left_iff] at hall
  show List.Forall₂ _ (h.cutLegs c top) xs
  unfold cutLegs
  refine List.forall₂_map_left_iff.2 (hall.imp fun l x hlx => ?_)
  obtain ⟨hlr, hend⟩ := (h.exists_legPiece l.2).choose_spec
  set i := h.piece.symm (h.legPiece l.2) with hi
  have hpi : h.piece i = h.legPiece l.2 := Equiv.apply_symm_apply _ _
  obtain ⟨-, -, hpos, hlev, -, -, hfr, -⟩ := h.curve_spec i
  have hr : (h.piece i).1.1 = l.1.1 := by rw [hpi]; exact hlr
  have he : pieceEnd (h.piece i).1.2 l.1.2 = level l.1.2 := by rw [hpi]; exact hend
  obtain ⟨hat, ⟨α, β, hβ, hvel⟩, hdet⟩ := hlx
  have hw := hpos _ (level_mem_Icc l.1.2)
  have hann : S.graph.annular l.1.1 = false :=
    Bool.eq_false_iff.2 fun hr => S.graph.annular_not_leg _ _ _ _ hr l.2
  have hnc : ¬ IsCrossing σ A (S.strand (h.piece i).1.1 (pieceEnd (h.piece i).1.2 l.1.2)) := by
    rw [hr, he]
    exact fun hc => h.level_notMem_filledBoxes hann l.1.2 hc.mem_filledBoxes
  refine ⟨?_, ⟨deriv (h.param i) (level l.1.2) * α, deriv (h.param i) (level l.1.2) * β,
    mul_pos hw hβ, ?_⟩, ?_⟩
  · change S.strand (h.piece i).1.1 (h.param i (level l.1.2)) = _
    rw [hlev, he, hr]
    exact hat
  · change -outward l.1.2 •
      deriv (fun s => S.strand (h.piece i).1.1 (h.param i s)) (level l.1.2) = _
    rw [h.deriv_cut_strand, hlev, he, hr, smul_comm, hvel, smul_add, smul_smul, smul_smul,
      mul_assoc]
  · change 0 < det3 _ _ (h.cutFraming i (level l.1.2))
    rw [hfr _ hnc, he, hr]
    exact hdet

/-- The crossings of the cut data cover the points of the boundaries. -/
theorem cut_boundary_covered (j : ι) (top : Bool) {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    (ha : a ∈ (A j).pts) :
    ∃ b, h.cutGraph.IsFree b ∧ h.cut.strand b.1 (level b.2) = σ j (facePoint top a.1) := by
  have hface := facePoint_mem (top := top) ((A j).mem_openSquare a ha)
  set z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C :=
    (facePoint top a.1, (0, 0, outward a.2.2.2), (a.2.1.1, a.2.1.2, 0), a.2.2.1) with hz
  obtain ⟨⟨r, s, hs, _, _, _, _, _, he⟩, _⟩ := (h.straight j).line.symm.subset
    ⟨z, ⟨⟨a, ha, 1, one_pos, 1, one_pos, rfl, rfl, rfl, rfl, (one_mul _).symm,
      (one_mul _).symm, (one_mul _).symm, rfl⟩, Icc_subset_collaredCube h.pos.le hface⟩, rfl⟩
  have hse : σ j (facePoint top a.1) = S.strand r s := congrArg Prod.fst he
  have hc : IsCrossing σ A (S.strand r s) := ⟨j, top, a, ha, hse.symm⟩
  obtain ⟨p, hp, n, hn, hmem⟩ :=
    h.exists_piece_of_mem (Icc_subset_paramDomain S r hs) (Or.inr hc)
  set i := h.piece.symm ⟨(r, p), hp⟩ with hi
  have hpi : h.piece i = ⟨(r, p), hp⟩ := Equiv.apply_symm_apply _ _
  have hmem' : s + n ∈ Icc (h.piece i).1.2.1 (h.piece i).1.2.2 := by rw [hpi]; exact hmem
  obtain ⟨t, ht, hte⟩ := (h.image_param i).symm.subset hmem'
  have hpt : S.strand (h.piece i).1.1 (h.param i t) = S.strand r s := by
    rw [hte, hpi]
    exact (h.strand_add_int s hn).1
  obtain ⟨e, hfree, rfl⟩ := h.exists_free_of_mem i ht (hpt ▸ hc.mem_filledBoxes)
  exact ⟨(i, e), hfree, hpt.trans hse.symm⟩

/-- **The cut data lie outside the boxes.** -/
theorem isOuter_cut : IsOuter σ A A h.cut where
  strand_contDiff i := (h.loose.strand_contDiff _).comp (h.curve_spec i).1
  framing_contDiff i := (h.curve_spec i).2.1
  plaque_contDiff := h.loose.plaque_contDiff
  framing_independent i t ht := by
    obtain ⟨-, -, hpos, -, hrel, -⟩ := h.curve_spec i
    obtain ⟨b, hb, c, hν⟩ := hrel t ht
    obtain ⟨n, hn, hnI⟩ := exists_shift (h.param_mem_domain i ht)
    obtain ⟨-, h2, h3⟩ := h.strand_add_int (h.param i t) hn
    have hind := h.loose.framing_independent (h.piece i).1.1 _ hnI
    rw [h2, h3] at hind
    change LinearIndependent ℝ ![deriv (fun s => S.strand (h.piece i).1.1 (h.param i s)) t,
      h.cutFraming i t]
    rw [h.deriv_cut_strand, hν]
    refine LinearIndependent.pair_iff.2 fun α β hαβ => ?_
    obtain ⟨h5, h6⟩ := LinearIndependent.pair_iff.1 hind (α * deriv (h.param i) t + β * c)
      (β * b) (by rw [← hαβ]; module)
    obtain rfl : β = 0 := (mul_eq_zero.1 h6).resolve_right hb.ne'
    rw [zero_mul, add_zero] at h5
    exact ⟨(mul_eq_zero.1 h5).resolve_right (hpos t ht).ne', rfl⟩
  plaque_immersion := h.loose.plaque_immersion
  annular_periodic i hi := by
    have hl : IsCutLoop σ S (h.piece i).1.1 := by simpa [cut, cutGraph] using hi
    obtain ⟨h1, h2⟩ := (h.curve_spec i).2.2.2.2.2.1 hl
    obtain ⟨h3, h4⟩ := h.loose.annular_periodic _ hl.1
    refine ⟨fun s => ?_, ?_⟩
    · change S.strand _ (h.param i (s + 1)) = S.strand _ (h.param i s)
      rw [h1, h1, h3 s]
    · change Periodic (h.cutFraming i) 1
      rw [h2]
      exact h4
  strand_injective i k t ht t' ht' he := by
    obtain ⟨h1, h2⟩ := h.cut_strand_injective i ht ht' he
    exact ⟨h1, h2.imp id fun ⟨hl, h3⟩ => ⟨by simpa [cut, cutGraph] using hl, h3⟩⟩
  plaque_injective := h.loose.plaque_injective
  strand_plaque i c t ht q hq he := by
    obtain ⟨n, hn, hnI⟩ := exists_shift (h.param_mem_domain i ht)
    obtain ⟨e, top, hleg, hlev, hq2⟩ := h.loose.strand_plaque _ _ _ hnI q hq
      ((h.strand_add_int (h.param i t) hn).1.trans he)
    have hr : S.graph.annular (h.piece i).1.1 = false :=
      Bool.eq_false_iff.2 fun hr => S.graph.annular_not_leg _ _ _ _ hr hleg
    obtain rfl := hn hr
    rw [Int.cast_zero, add_zero] at hlev
    have hd := (h.piece i).2.Icc_subset
    rw [paramDomain_eq_Icc hr] at hd
    have h1 := hd (left_mem_Icc.2 (h.piece i).2.lt.le)
    have h2 := hd (right_mem_Icc.2 (h.piece i).2.lt.le)
    have hm := h.param_mem i ht
    have hend : pieceEnd (h.piece i).1.2 e = level e := by
      rw [hlev] at hm
      cases e <;> simp only [pieceEnd, level, Bool.false_eq_true, ↓reduceIte] at hm ⊢ <;>
        linarith [hm.1, hm.2, h1.1, h2.2]
    refine ⟨e, top, h.mem_cutLegs.2 ⟨hleg, hend⟩, ?_, hq2⟩
    refine (h.strictMonoOn_param i).injOn ht (level_mem_Icc e) ?_
    rw [(h.curve_spec i).2.2.2.1 e, hend, hlev]
  legs_attached := h.cut_legs_attached
  free_end := by
    rintro ⟨i, e⟩ hb
    obtain ⟨hl, hc⟩ := (h.isFree_cut_iff i e).1 hb
    obtain ⟨j, top, a, ha, hcol, hsgn, ho⟩ := (h.curve_spec i).2.2.2.2.2.2.2 e hl hc
    exact ⟨j, top, a, by simpa using ha, hcol, hsgn, ho⟩
  boundary_covered j top _ ha := h.cut_boundary_covered j top (by simpa using ha)
  strand_box j i t ht hm := h.exists_free_of_mem i ht (mem_iUnion.2 ⟨j, hm⟩)
  plaque_box j c q hq hm :=
    (h.straight j).square (_, _) ⟨c, rfl⟩ ⟨q, hq⟩
      (image_mono (Icc_subset_collaredCube h.pos.le) hm)

omit [Finite ι] in
/-- A point of a ribbon is off the boxes without their bottoms and tops exactly when it is
outside the boxes or a crossing. -/
theorem forall_notMem_iff {r : Fin S.graph.ribbons} {x : ℝ} (hx : x ∈ paramDomain S r) :
    (∀ j, S.strand r x ∉ σ j '' (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))) ↔
      S.strand r x ∉ filledBoxes σ ∨ IsCrossing σ A (S.strand r x) := by
  constructor
  · intro hn
    by_cases hm : S.strand r x ∈ filledBoxes σ
    · refine Or.inr ((h.crossing_or_mem_openCube hx hm).resolve_right ?_)
      rintro ⟨j, p, hp, hpe⟩
      exact hn j ⟨p, ⟨Ioo_subset_Icc_self hp.1.1, Ioo_subset_Icc_self hp.1.2, hp.2⟩, hpe⟩
    · exact Or.inl hm
  · rintro (hn | ⟨i, top, a, ha, he⟩) j ⟨p, ⟨hp1, hp2, hp3⟩, hpe⟩
    · exact hn (mem_iUnion.2 ⟨j, p, mem_Icc_space_iff.2 ⟨hp1, hp2, Ioo_subset_Icc_self hp3⟩,
        hpe⟩)
    · obtain ⟨rfl, rfl⟩ := h.eq_of_mem
        (Icc_subset_collaredCube h.pos.le
          (mem_Icc_space_iff.2 ⟨hp1, hp2, Ioo_subset_Icc_self hp3⟩))
        (Icc_subset_collaredCube h.pos.le (facePoint_mem ((A i).mem_openSquare a ha)))
        (hpe.trans he)
      cases top <;> simp [facePoint, level] at hp3

/-- **The figure of the cut data is the figure off the boxes.** -/
theorem shapeFigure_cut : shapeFigure h.cut =
    ({z ∈ (shapeFigure S).1 | ∀ j,
      z.1 ∉ σ j '' (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))}, (shapeFigure S).2) := by
  refine Prod.ext (Set.ext fun z => ?_) ?_
  · constructor
    · rintro ⟨i, t, ht, a, ha, b, hb, c, rfl⟩
      obtain ⟨-, -, hpos, -, hrel, -⟩ := h.curve_spec i
      obtain ⟨b', hb', c', hν⟩ := hrel t ht
      obtain ⟨n, hn, hnI⟩ := exists_shift (h.param_mem_domain i ht)
      obtain ⟨h1, h2, h3⟩ := h.strand_add_int (h.param i t) hn
      refine ⟨⟨(h.piece i).1.1, _, hnI, a * deriv (h.param i) t, mul_pos ha (hpos t ht), b * b',
        mul_pos hb hb', b * c' + c * deriv (h.param i) t, ?_⟩, fun j => ?_⟩
      · rw [h1, h2, h3]
        refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
        · change (a * outward (S.graph.dir (h.piece i).1.1)) •
            deriv (fun s => S.strand (h.piece i).1.1 (h.param i s)) t = _
          rw [h.deriv_cut_strand]
          dsimp only
          module
        · change b • h.cutFraming i t +
            c • deriv (fun s => S.strand (h.piece i).1.1 (h.param i s)) t = _
          rw [h.deriv_cut_strand, hν]
          dsimp only
          module
      · exact (h.forall_notMem_iff (h.param_mem_domain i ht)).2
          ((h.piece_cases (h.piece i).2 (h.param_mem i ht)).imp id fun h' => h'.2.1) j
    · rintro ⟨⟨r, s, hs, a, ha, b, hb, c, rfl⟩, hout⟩
      have hs' := Icc_subset_paramDomain S r hs
      obtain ⟨p, hp, n, hn, hmem⟩ :=
        h.exists_piece_of_mem hs' ((h.forall_notMem_iff hs').1 hout)
      set i := h.piece.symm ⟨(r, p), hp⟩ with hi
      have hpi : h.piece i = ⟨(r, p), hp⟩ := Equiv.apply_symm_apply _ _
      have hmem' : s + n ∈ Icc (h.piece i).1.2.1 (h.piece i).1.2.2 := by rw [hpi]; exact hmem
      obtain ⟨t, ht, hte⟩ := (h.image_param i).symm.subset hmem'
      obtain ⟨-, -, hpos, -, hrel, -⟩ := h.curve_spec i
      obtain ⟨b', hb', c', hν⟩ := hrel t ht
      obtain ⟨h1, h2, h3⟩ := h.strand_add_int s hn
      have hd := hpos t ht
      have hri : (h.piece i).1.1 = r := by rw [hpi]
      refine ⟨i, t, ht, a / deriv (h.param i) t, div_pos ha hd, b / b', div_pos hb hb',
        (c - b / b' * c') / deriv (h.param i) t, ?_⟩
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
      · change S.strand r s = S.strand (h.piece i).1.1 (h.param i t)
        rw [hte, hri, h1]
      · change _ = (a / deriv (h.param i) t * outward (S.graph.dir (h.piece i).1.1)) •
          deriv (fun u => S.strand (h.piece i).1.1 (h.param i u)) t
        rw [h.deriv_cut_strand, hte, hri, h3, smul_smul]
        field_simp
      · change _ = (b / b') • h.cutFraming i t + _ •
          deriv (fun u => S.strand (h.piece i).1.1 (h.param i u)) t
        rw [h.deriv_cut_strand, hν, hte, hri, h2, h3]
        dsimp only
        match_scalars <;> field_simp
        ring
      · change S.colouring.ribbon r = S.colouring.ribbon (h.piece i).1.1
        rw [hri]
  · refine congrArg range (funext fun c => Prod.ext rfl ?_)
    change Arrow.mk (eqToHom (h.baseColour_cutGraph c false) ≫ S.colouring.coupon c ≫
      eqToHom (h.baseColour_cutGraph c true).symm) = _
    exact Assembly.arrow_mk_eqToHom _ _ _

end IsCutData

variable [Finite ι]

/-- **Cutting.** Loose data that run straight through disjoint collared boxes are cut into data
outside the boxes with the same figure there. -/
theorem exists_cut (hσ : IsBoxes σ) (hη : 0 < η) (hinj : ∀ j, InjOn (σ j) (collaredCube η))
    (hdisj : Pairwise fun j j' => Disjoint (σ j '' collaredCube η) (σ j' '' collaredCube η))
    (hS : S.IsLoose) (h : ∀ j, IsStraightThrough (σ j) (A j) η (shapeFigure S)) :
    ∃ P : Shape C, IsOuter σ A A P ∧ shapeFigure P =
      ({z ∈ (shapeFigure S).1 | ∀ j,
        z.1 ∉ σ j '' (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))}, (shapeFigure S).2) :=
  let hc : IsCutData σ A η S := ⟨hσ, hη, hinj, hdisj, hS, h⟩
  ⟨hc.cut, hc.isOuter_cut, hc.shapeFigure_cut⟩

omit [Finite ι] in
/-- A figure straight through the boxes is its part off the boxes joined with the images of the
vertical ribbons over the boundaries. -/
theorem shapeFigure_eq_sup_cylinders (hη : 0 ≤ η) (hinj : ∀ j, InjOn (σ j) (collaredCube η))
    (h : ∀ j, IsStraightThrough (σ j) (A j) η (shapeFigure S)) {P : Shape C}
    (hP : shapeFigure P = ({z ∈ (shapeFigure S).1 | ∀ j,
      z.1 ∉ σ j '' (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))}, (shapeFigure S).2)) :
    shapeFigure S = shapeFigure P ⊔ ⨆ j, (A j).cylinder.map (σ j) := by
  rw [hP]
  refine Prod.ext (Set.ext fun z => ?_) ?_
  · simp only [Prod.fst_sup, Prod.fst_iSup, iSup_eq_iUnion, sup_eq_union, mem_union, mem_iUnion]
    constructor
    · intro hz
      by_cases hout : ∀ j, z.1 ∉ σ j '' (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
      · exact Or.inl ⟨hz, hout⟩
      push Not at hout
      obtain ⟨j, p, ⟨hp1, hp2, hp3⟩, hpe⟩ := hout
      have hpQ : p ∈ collaredCube η := ⟨hp1, hp2, by linarith [hp3.1], by linarith [hp3.2]⟩
      obtain ⟨w, ⟨hw, hwQ⟩, rfl⟩ := (h j).line.subset ⟨hz, p, hpQ, hpe⟩
      obtain rfl := hinj j hpQ hwQ hpe
      exact Or.inr ⟨j, w, ((A j).mem_cylinder_iff w).2 ⟨Ioo_subset_Icc_self hp3, hw⟩, rfl⟩
    · rintro (hz | ⟨j, w, hw, rfl⟩)
      · exact hz.1
      obtain ⟨ht, hcol⟩ := ((A j).mem_cylinder_iff w).1 hw
      obtain ⟨a, ha, -, -, -, -, h1, h2, -⟩ := id hcol
      have hsq := (A j).mem_openSquare a ha
      exact ((h j).line.symm.subset ⟨w, ⟨hcol, by rw [h1]; exact Ioo_subset_Icc_self hsq.1,
        by rw [h2]; exact Ioo_subset_Icc_self hsq.2,
        by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩).1
  · simp only [Prod.snd_sup, Prod.snd_iSup, iSup_eq_iUnion, sup_eq_union, Figure.map,
      Boundary.cylinder, image_empty, iUnion_empty, union_empty]

end LatticeConjectures.Skein
