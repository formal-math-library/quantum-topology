/-
The value of the stack at a vertex at the end of the move.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Loop.NestedCaps
import Canon.Lemmas.LatticeConjectures.Skein.Loop.VertexContent
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.ArchValue
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.CapsValue
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.StackContent
import Canon.Lemmas.LatticeConjectures.Skein.Transfer.WindowDual

/-!
# The value of the stack at a vertex

Let labels name the points of the rows at a vertex, let bracketed rows list them from left to
right below and above the crossing, and let a rank of the labels refine the layers of the
crossing. Then the stack of the arches beside the coupon, the lanes and the caps at the vertex has
as value the coupon, the created cups of the chords, the value of the lanes and the row of the
caps of the corners.

## Main results

* `LatticeConjectures.Skein.pointCupAt_comp_eqToHom`: the cups at points are those of the ribbon
  structure.
* `LatticeConjectures.Skein.exists_eq_rowComparison_of_arrow`: a coupon value read in a row.
* `LatticeConjectures.Skein.StackProfile.presentedVal_stackContent`: the value of the stack.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB Set RibbonGraphB
open LatticeConjectures.Skein.LabelledLanes
open scoped CategoryTheory.Prod
open LatticeConjectures.Modular (isExit opposite IsCups capEval create)
open TangleB.RibbonCat (signedObj)

noncomputable section

namespace LatticeConjectures.Skein

universe u w v t m

section Points

variable {C : Type w} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {M : Type m} {α : Type t} {S : M → C} {σ : α → α}
  {pt : α → M × Bool}

/-- The cup at a point and its partner is the pairing of the ribbon structure. -/
theorem pointCupAt_comp_eqToHom (hσ : ∀ a, pt (σ a) = opposite (pt a)) (a : α)
    (h : (S (pt (σ a)).1, (pt (σ a)).2) = (S (pt a).1, !(pt a).2)) :
    pointCupAt θ S hσ a ≫ signedObj (S (pt a).1, (pt a).2) ◁ eqToHom (congrArg signedObj h) =
      (letterPairing θ (S (pt a).1, (pt a).2)).coevaluation' := by
  have key : ∀ (p q : M × Bool) (hq : q = opposite p) (h : (S q.1, q.2) = (S p.1, !p.2)),
      (pointCup θ S p ≫
          pointColour S p ◁ eqToHom (congrArg (pointColour S) hq).symm) ≫
        signedObj (S p.1, p.2) ◁ eqToHom (congrArg signedObj h) =
          (letterPairing θ (S p.1, p.2)).coevaluation' := by
    rintro ⟨s, b⟩ _ rfl h
    cases b <;> simp only [eqToHom_refl, whiskerLeft_id, Category.comp_id] <;>
      erw [eqToHom_refl, MonoidalCategory.whiskerLeft_id, Category.comp_id] <;>
      first | rfl | exact (Category.assoc _ _ _).symm
  exact key _ _ (hσ a) h

omit [BraidedCategory C] in
/-- A value with the arrow of a morphism out of the unit is, between rows, that morphism read in
the row. -/
theorem exists_eq_rowComparison_of_arrow {B : Boundary C} {Z : C}
    {f : (Boundary.empty : Boundary C).evalObj ⟶ B.evalObj} {φ : 𝟙_ C ⟶ Z}
    (h : Arrow.mk f = Arrow.mk φ) {R : FreeMonoidalCategory (C × Bool)}
    (e : B.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs R) :
    ∃ hZ, f = eqToHom Boundary.evalObj_empty ≫
      (φ ≫ eqToHom hZ ≫ (RibbonDiagramB.rowIso R).hom) ≫ (rowComparison B R e).inv := by
  obtain ⟨h₁, h₂, hf⟩ : ∃ h₁ h₂, f = eqToHom h₁ ≫ φ ≫ eqToHom h₂ := by
    exact ⟨_, _, (Arrow.mk_eq_mk_iff f φ).1 h |>.2.2⟩
  refine ⟨h₂.trans (congrArg tensorList e), ?_⟩
  rw [hf]
  simp [rowComparison]

omit [BraidedCategory C] in
/-- A boundary that lists the points of a bracketed row has the objects of the row. -/
theorem map_ptObj_eq_endObjs_labelRow {B : Boundary C} (pos : α → ℝ × ℝ)
    (W : FreeMonoidalCategory α)
    (h : B.pointList =
      (labels W).map fun a => (pos a, ((1 : ℝ), (0 : ℝ)), pointLabel S pt a)) :
    B.pointList.map Boundary.ptObj =
      RibbonDiagramB.endObjs (labelRow (pointLabel S pt) W) := by
  rw [h, List.map_map, endObjs_labelRow]
  refine List.map_congr_left fun a _ => ?_
  simp only [Function.comp_apply, Boundary.ptObj, RibbonDiagramB.signedObj, pointLabel]
  cases (pt a).2 <;> rfl

end Points

/-- Labels that name exactly the values of `f` in a word read exactly those values. -/
theorem exists_mem_read_eq_iff {α β γ : Type*} {lbl : β → α} {lab : α → β} {f : γ → β}
    {l : List α} (hlab : ∀ i, lab (lbl i) = i) (hm : ∀ a, a ∈ l ↔ ∃ q, a = lbl (f q)) (i : β) :
    (∃ a ∈ l, lab a = i) ↔ ∃ q, i = f q := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨q, rfl⟩ := (hm a).1 ha
    exact ⟨q, hlab _⟩
  · rintro ⟨q, rfl⟩
    exact ⟨_, (hm _).2 ⟨q, rfl⟩, hlab _⟩

namespace StackProfile

variable {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*} [DecidableEq V]
  {Γ : CombinatorialMapB D V E F} {P : Type*} {L : PlaquetteCurves Γ P} {p : P} {v : V}
  {C : Type w} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {K : StackProfile} {G : ThickGraph Γ} {X : C} {dir : Bool} {up : E → Bool} {col : E → C}
  {M : Type m} {S : M → C} {α : Type t} {lab : α → StackLabel L p v}
  {lbl : StackLabel L p v → α} {pt : α → M × Bool} {rank : α → ℝ} {σ τ : α → α} {n : ℕ}
  {e : Fin n ≃ StackLabel L p v}

omit [DecidableEq V] [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [Preadditive C]
  [MonoidalPreadditive C] [BraidedCategory C] in
/-- Lanes labelled by the points of a stack are labelled by names of these points. -/
theorem hasLabels_stackLanes_names (hlab : ∀ i, lab (lbl i) = i) {t : ℝ}
    {key : StackLabel L p v → ℝ} {W : FreeMonoidalCategory α}
    (h : ∀ {W₁ : FreeMonoidalCategory (StackLabel L p v)},
      (labels W₁).Pairwise (fun i j => key i < key j) → (∀ i, i ∈ labels W₁) →
        HasLabels (K.stackLanes G e) e t W₁)
    (hp : (labels W).Pairwise fun a b => key (lab a) < key (lab b))
    (hl : ∀ a ∈ labels W, a = lbl (lab a)) (hm : ∀ i, lbl i ∈ labels W) :
    HasLabels (K.stackLanes G e) (lbl ∘ e) t W := by
  obtain ⟨π, hπ, hπ'⟩ := h (W₁ := listTree ((labels W).map lab))
    (by rw [labels_listTree]; exact List.pairwise_map.2 hp)
    fun i => by rw [labels_listTree]; exact List.mem_map.2 ⟨_, hm i, hlab i⟩
  refine ⟨π, hπ, ?_⟩
  rw [labels_listTree] at hπ'
  have := congrArg (List.map lbl) hπ'
  rw [List.map_ofFn, List.map_map] at this
  rw [Function.comp_assoc, this]
  exact (List.map_congr_left fun a ha => (hl a ha).symm).trans (List.map_id _)

omit [DecidableEq V] [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [Preadditive C]
  [MonoidalPreadditive C] [BraidedCategory C] in
/-- **The words of the lanes of a stack**: the row below the crossing followed by that of the
coupon lists the lanes at the bottom, the row above the crossing those at the top, and the rank
tells the labels below apart. -/
theorem labels_stackLanes_words (hlab : ∀ i, lab (lbl i) = i)
    (hinj : Function.Injective (rank ∘ lbl)) {A WC W : FreeMonoidalCategory α}
    (hlA : (labels A).Pairwise fun a b => G.lowPosition (lab a) < G.lowPosition (lab b))
    (hmA : ∀ a, a ∈ labels A ↔ ∃ q, a = lbl (Sum.inl q))
    (hlC : (labels WC).Pairwise fun a b => G.lowPosition (lab a) < G.lowPosition (lab b))
    (hmC : ∀ a, a ∈ labels WC ↔ ∃ d, a = lbl (Sum.inr d))
    (hlW : (labels W).Pairwise fun a b => G.topPosition (lab a) < G.topPosition (lab b))
    (hmW : ∀ a, a ∈ labels W ↔ ∃ i, a = lbl i) :
    HasLabels (K.stackLanes G e) (lbl ∘ e) 0 (A.tensor WC) ∧
      HasLabels (K.stackLanes G e) (lbl ∘ e) 1 W ∧ ((labels (A.tensor WC)).map rank).Nodup := by
  have hself : ∀ a ∈ labels (A.tensor WC), a = lbl (lab a) := fun a ha => by
    rcases List.mem_append.1 ha with h | h
    · obtain ⟨q, rfl⟩ := (hmA a).1 h
      rw [hlab]
    · obtain ⟨d, rfl⟩ := (hmC a).1 h
      rw [hlab]
  have hlow : (labels (A.tensor WC)).Pairwise fun a b =>
      G.lowPosition (lab a) < G.lowPosition (lab b) :=
    List.pairwise_append.2 ⟨hlA, hlC, fun a ha b hb => by
      obtain ⟨q, rfl⟩ := (hmA a).1 ha
      obtain ⟨d, rfl⟩ := (hmC b).1 hb
      rw [hlab, hlab]
      exact ((ThickGraph.lowPosition_mem_box (G := G) _).2.1 rfl).trans
        ((ThickGraph.lowPosition_mem_box (G := G) _).2.2 rfl)⟩
  have hall : ∀ i, lbl i ∈ labels (A.tensor WC) := by
    rintro (q | d)
    · exact List.mem_append_left _ ((hmA _).2 ⟨q, rfl⟩)
    · exact List.mem_append_right _ ((hmC _).2 ⟨d, rfl⟩)
  refine ⟨hasLabels_stackLanes_names hlab (fun h h' => hasLabels_stackLanes_zero K e h h')
      hlow hself hall,
    hasLabels_stackLanes_names hlab (fun h h' => hasLabels_stackLanes_one K e h h') hlW
      (fun a ha => ?_) fun i => (hmW _).2 ⟨i, rfl⟩,
    List.Nodup.map_on (fun a ha b hb h => ?_)
      (hlow.imp fun {a b} h he => by rw [he] at h; exact lt_irrefl _ h)⟩
  · obtain ⟨i, rfl⟩ := (hmW a).1 ha
    rw [hlab]
  · rw [hself a ha, hself b hb] at h ⊢
    exact congrArg lbl (hinj h)

/-- **The value of the stack at a vertex.** -/
theorem presentedVal_stackContent (hθ : TensorCat.IsRibbon θ) (hK : 1 ≤ K.upright 1)
    {BC Y Z : Boundary C} (hBC : BC.IsCentred) (hYc : Y.IsCentred) (hZc : Z.IsCentred)
    (hBCp : ∀ a, a ∈ BC.pts ↔ ∃ d : {d : D // Γ.vert d = v},
      a = ((1 / 2, 2 * K.rowAt (legPosition Γ G.base d.1) - 1), (1, 0),
        (G.legEnd up col d.1).1, (G.legEnd up col d.1).2))
    (hY : Y.pts = range fun i : StackLabel L p v => K.topPoint G X dir up col i)
    (hZ : Z.pts = (fun i : StackLabel L p v => K.topPoint G X dir up col i) ''
      {i | i.corner = false})
    {DC : Diagram Boundary.empty BC}
    {D₁ : Diagram (Boundary.empty.tensor Boundary.empty)
      ((K.archBoundary G X dir v L p).tensor BC)}
    {D₂ : Diagram ((K.archBoundary G X dir v L p).tensor BC) Y} {D₃ : Diagram Y Z}
    {D₁₂ : Diagram (Boundary.empty.tensor Boundary.empty) Y}
    {H : Diagram (Boundary.empty.tensor Boundary.empty) Z}
    (hT : (K.archData G X dir v hK L p).diagram.IsTensor DC D₁) (hS : D₁.IsStack D₂ D₁₂)
    (hS' : D₁₂.IsStack D₃ H)
    (hD₂ : D₂.figure = (labelTracks (G.stackPoint X dir up col) (K.stackLanes G e) e).figure)
    (h0 : D₃.graph.coupons = 0) (hann : ∀ r, D₃.graph.annular r = false)
    (hplane : D₃.InCentrePlane)
    (hcrit : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (deriv (D₃.strand r) s).2.2 = 0 →
      iteratedDeriv 2 (fun s => (D₃.strand r s).2.2) s < 0)
    (hone : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      (deriv (D₃.strand r) s).2.2 = 0 → (deriv (D₃.strand r) s').2.2 = 0 → s = s')
    (hlegs : ∀ i : StackLabel L p v, i.corner = false → ∃ r e e',
      D₃.strand r (level e) = ((1 / 2 : ℝ), K.rowAt (G.topPosition i), level false) ∧
      D₃.strand r (level e') = ((1 / 2 : ℝ), K.rowAt (G.topPosition i), level true))
    (hends : ∀ i j : StackLabel L p v, i ≠ j → ∀ r e e',
      D₃.strand r (level e) = ((1 / 2 : ℝ), K.rowAt (G.topPosition i), level false) →
      D₃.strand r (level e') = ((1 / 2 : ℝ), K.rowAt (G.topPosition j), level false) →
      ∃ q q' : LoopEnd L p v, i = Sum.inl q ∧ j = Sum.inl q' ∧ q.1.2.1 = true ∧
        q'.1 = joinPoint q.1)
    (hlab : ∀ i, lab (lbl i) = i)
    (hpt : ∀ i, pointLabel S pt (lbl i) = G.stackPoint X dir up col i)
    (hσpt : ∀ a, pt (σ a) = opposite (pt a)) (hτpt : ∀ a, pt (τ a) = opposite (pt a))
    (hσ : ∀ q : LoopEnd L p v, q.1.2.1 = true →
      ∃ h, σ (lbl (Sum.inl q)) = lbl (Sum.inl ⟨joinPoint q.1, h⟩))
    (hτ : ∀ q : LoopEnd L p v, ∃ h, τ (lbl (Sum.inl q)) = lbl (Sum.inl ⟨L.chord q.1, h⟩))
    (hinj : Function.Injective (rank ∘ lbl))
    (hrank : ∀ i j, ThickGraph.stackLevel (L := L) (p := p) (v := v) i < ThickGraph.stackLevel j →
      rank (lbl i) < rank (lbl j))
    {Xb Xt WC W W' : FreeMonoidalCategory α}
    (hlA : (labels (Xb.tensor Xt)).Pairwise fun a b =>
      G.lowPosition (lab a) < G.lowPosition (lab b))
    (hmA : ∀ a, a ∈ labels (Xb.tensor Xt) ↔ ∃ q, a = lbl (Sum.inl q))
    (hlC : (labels WC).Pairwise fun a b => G.lowPosition (lab a) < G.lowPosition (lab b))
    (hmC : ∀ a, a ∈ labels WC ↔ ∃ d, a = lbl (Sum.inr d))
    (hlW : (labels W).Pairwise fun a b => G.topPosition (lab a) < G.topPosition (lab b))
    (hmW : ∀ a, a ∈ labels W ↔ ∃ i, a = lbl i)
    (hsub : (labels W').Sublist (labels W))
    (hmW' : ∀ i, lbl i ∈ labels W' ↔ StackLabel.corner i = false)
    {fB fT} (hfB : IsCups (obj := fun a => signedObj (pointLabel S pt a)) τ (pointCupAt θ S hτpt)
      (labels Xb) fB)
    (hfT : IsCups (obj := fun a => signedObj (pointLabel S pt a)) τ (pointCupAt θ S hτpt)
      (labels Xt) fT)
    {F : labelObj (pointLabel S pt) ((Xb.tensor Xt).tensor WC) ⟶ labelObj (pointLabel S pt) W}
    (hF : IsLaneValue (pointLabel S pt) hθ rank ((Xb.tensor Xt).tensor WC) W F)
    {κ : labelObj (pointLabel S pt) W ⟶ labelObj (pointLabel S pt) W'}
    (hκ : IsCapValue (pt := pointLabel S pt) σ (capEval (pointCap θ S) hσpt) W W' κ) :
    ∃ (eC : BC.pointList.map Boundary.ptObj =
        RibbonDiagramB.endObjs (labelRow (pointLabel S pt) WC))
      (eZ : Z.pointList.map Boundary.ptObj =
        RibbonDiagramB.endObjs (labelRow (pointLabel S pt) W')),
      ∀ φ, DC.presentedVal hθ Boundary.isCentred_empty hBC =
          eqToHom Boundary.evalObj_empty ≫ φ ≫ (rowComparison BC _ eC).inv →
        H.presentedVal hθ (Boundary.isCentred_empty.tensor Boundary.isCentred_empty) hZc =
          eqToHom ((Boundary.evalObj_empty_tensor _).trans Boundary.evalObj_empty) ≫ φ ≫
            create (q := (labelObj (pointLabel S pt) Xb, labelObj (pointLabel S pt) Xt))
              ((fB ≫ (flatten _ Xb).inv) ×ₘ (fT ≫ (flatten _ Xt).inv))
              (labelObj (pointLabel S pt) WC) ≫
            F ≫ κ ≫ (rowComparison Z _ eZ).inv := by
  have hA : ∀ a ∈ labels (Xb.tensor Xt), a = lbl (lab a) := fun a ha => by
    obtain ⟨q, rfl⟩ := (hmA a).1 ha; rw [hlab]
  have hC : ∀ a ∈ labels WC, a = lbl (lab a) := fun a ha => by
    obtain ⟨d, rfl⟩ := (hmC a).1 ha; rw [hlab]
  have hW : ∀ a ∈ labels W, a = lbl (lab a) := fun a ha => by
    obtain ⟨i, rfl⟩ := (hmW a).1 ha; rw [hlab]
  have hcol : ∀ a, a = lbl (lab a) → pointLabel S pt a = G.stackPoint X dir up col (lab a) :=
    fun a h => (congrArg (pointLabel S pt) h).trans (hpt _)
  -- the points of the three rows
  let ptsA : α → (ℝ × ℝ) × (ℝ × ℝ) × C × Bool := fun a =>
    ((1 / 2, Sum.elim (K.archPlace G v)
      (fun d => 2 * K.rowAt (legPosition Γ G.base d.1) - 1) (lab a)), (1, 0), pointLabel S pt a)
  let ptsT : α → (ℝ × ℝ) × (ℝ × ℝ) × C × Bool := fun a =>
    ((1 / 2, K.rowAt (G.topPosition (lab a))), (1, 0), pointLabel S pt a)
  have hmA' : ∀ i, (∃ a ∈ labels (Xb.tensor Xt), lab a = i) ↔ i.isLeft := fun i =>
    (exists_mem_read_eq_iff hlab hmA i).trans Sum.isLeft_iff.symm
  have hmC' : ∀ i, (∃ a ∈ labels WC, lab a = i) ↔ i.isRight := fun i =>
    (exists_mem_read_eq_iff hlab hmC i).trans Sum.isRight_iff.symm
  have hptsA : ∀ a ∈ labels (Xb.tensor Xt), ∀ q, lab a = Sum.inl q →
      ptsA a = ((1 / 2, K.archPlace G v q), (1, 0), X, isExit L q.1 == dir) := fun a ha q hq => by
    simp only [ptsA, hcol a (hA a ha), hq]
    rfl
  have hlistA := pointList_archBoundary (X := X) (dir := dir) hptsA hlA hmA'
  have hptsC : ∀ a ∈ labels WC, ∀ d, lab a = Sum.inr d →
      ptsA a = ((1 / 2, 2 * K.rowAt (legPosition Γ G.base d.1) - 1), (1, 0),
        G.legEnd up col d.1) := fun a ha d hd => by
    simp only [ptsA, hcol a (hC a ha), hd]
    rfl
  have hlistC := pointList_couponRow (pt := G.legEnd up col) hBCp hptsC hlC hmC'
  have hptsT : ∀ a ∈ labels W, ptsT a = K.topPoint G X dir up col (lab a) := fun a ha => by
    simp only [ptsT, hcol a (hW a ha), topPoint]
  have hmemW : ∀ i, ∃ a ∈ labels W, lab a = i := fun i => ⟨_, (hmW _).2 ⟨i, rfl⟩, hlab i⟩
  have hmemW' : ∀ a ∈ labels W, a ∈ labels W' ↔ (lab a).corner = false := fun a ha => by
    conv_lhs => rw [hW a ha]
    exact hmW' (lab a)
  have hlistY := pointList_topPoint (S := univ) (by rw [hY, image_univ]) hptsT hlW
    fun i => iff_of_true (mem_univ i) (hmemW i)
  have hlistZ := pointList_topPoint hZ (fun a ha => hptsT a (hsub.subset ha)) (hlW.sublist hsub)
    fun i => ⟨fun hi => ⟨lbl i, (hmW' i).2 hi, hlab i⟩,
      fun ⟨a, ha, h⟩ => h ▸ (hmemW' a (hsub.subset ha)).1 ha⟩
  have eA := map_ptObj_eq_endObjs_labelRow (fun a => (ptsA a).1) (Xb.tensor Xt) hlistA
  have eC := map_ptObj_eq_endObjs_labelRow (fun a => (ptsA a).1) WC hlistC
  have eY := map_ptObj_eq_endObjs_labelRow (fun a => (ptsT a).1) W hlistY
  have eZ := map_ptObj_eq_endObjs_labelRow (fun a => (ptsT a).1) W' hlistZ
  refine ⟨eC, eZ, fun φ hφ => ?_⟩
  -- the arches
  have hndA : (labels (Xb.tensor Xt)).Nodup := hlA.imp fun {a b} h he => (he ▸ h).false
  obtain ⟨f, eA', hf, hval⟩ := exists_isCups_archData (pts := ptsA) hθ hK hptsA hlA hmA' (σ := τ)
    (fun a ha q hq => by
      obtain ⟨h, hτq⟩ := hτ q
      rw [hA a ha, hq, hτq]
      exact ⟨(hmA _).2 ⟨_, rfl⟩, h, hlab _⟩)
    (pointCupAt θ S hτpt) (fun a _ h => pointCupAt_comp_eqToHom hτpt a h)
  have hu := presentedVal_cups_of_pointList hθ ptsA isCentred_archBoundary hlistA hndA hf hfB hfT
    hval eA
  -- the caps
  obtain ⟨g, e₁, e₂, hg, hval₃⟩ := exists_adjacentCaps_stackCaps hθ hY hZ hYc hZc D₃ h0 hann hplane
    hcrit hone hlegs hends hsub hptsT hlW hmemW hmemW' (σ := σ)
    (fun a ha q hq hc => by
      obtain ⟨h, hσq⟩ := hσ q hc
      rw [hW a ha, hq, hσq]
      exact ⟨(hmW _).2 ⟨_, rfl⟩, h, hlab _⟩)
    (capEval (pointCap θ S) hσpt) (fun a _ _ => exists_evaluation_eq_capEval S hσpt a)
  have hndW : (labels W).Nodup := hlW.imp fun {a b} h he => by rw [he] at h; exact lt_irrefl _ h
  have hv₃ := presentedVal_caps_of_pointList hθ ptsT hYc hZc ptsT hlistY hndW hlistZ hg hval₃
    (fun _ _ => rfl) hκ eY eZ
  -- the lanes
  obtain ⟨hL₀, hL₁, hnd⟩ :=
    labels_stackLanes_words (K := K) (G := G) (e := e) hlab hinj hlA hmA hlC hmC hlW hmW
  have htr : labelTracks (pointLabel S pt) (K.stackLanes G e) (lbl ∘ e) =
      labelTracks (G.stackPoint X dir up col) (K.stackLanes G e) e :=
    congrArg₂ (K.stackLanes G e).tracks (funext fun i => congrArg Prod.fst (hpt (e i)))
      (funext fun i => congrArg Prod.snd (hpt (e i)))
  have hlay : (K.stackLanes G e).Layered (rank ∘ (lbl ∘ e)) :=
    layered_refine (K.layered_stackLanes e) (K.stackLanes_snd_ne e) fun i j h => hrank _ _ h
  have hYp : Y.pts =
      ((labelTracks (G.stackPoint X dir up col) (K.stackLanes G e) e).boundary 1).pts := by
    rw [boundary_stackLanes_one, hY]; rfl
  exact presentedVal_layers hθ isCentred_archBoundary hBC hYc hZc hT hS hS' eA eC hu hφ hF hnd
    hL₀ hL₁ hlay (by rw [htr]; exact K.pts_archBoundary_tensor G e hBCp) (by rw [htr]; exact hYp)
    (by rw [htr]; exact hD₂) eY hv₃

end StackProfile

end LatticeConjectures.Skein
