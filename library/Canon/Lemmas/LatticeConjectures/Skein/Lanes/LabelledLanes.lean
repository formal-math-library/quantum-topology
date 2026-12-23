/-
The values of layered lanes with labels, as morphisms between the objects of rows of labels.
-/
import Canon.Lemmas.RibbonDiagram.RowComparison
import Canon.Lemmas.RibbonGraph.LaneBraid
import Canon.Lemmas.RibbonGraph.Eval.Drawing.Rows
import Canon.Lemmas.RibbonGraph.EvalLaws.JuxtaposeValue

/-!
# The values of layered lanes

Lanes whose points carry labels, each label with a colour, a direction and a rank, run between
bracketed rows of labels. When the lanes are layered by the ranks their value depends only on the
two rows, and it is a composite of rebracketings and of crossings of blocks: the braiding when the
left block is in front, its inverse when it is behind.

All names are in `LatticeConjectures.Skein.LabelledLanes`.

## Main definitions

* `HasLabels`: the labels of lanes at a time, read along the centre line.
* `labelVal`: the value of labelled lanes between two rows.
* `IsLaneValue`: the value of some layered lanes between two rows.

## Main results

* `IsLaneValue.comp`, `IsLaneValue.tensor`,
  `isLaneValue_rebracket`: composites, juxtapositions, rebracketings.
* `isLaneValue_braiding`, `isLaneValue_braidingInv`: two
  blocks that change places.
* `IsLaneValue.eq`: the value is unique.
* `IsLaneValue.presentedVal_eq`: it is the value of every diagram of layered
  lanes between the two rows.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonGraphB.Lanes

universe w v u

noncomputable section

namespace LatticeConjectures.Skein.LabelledLanes

variable {ι : Type w} {V : Type u}

/-- The labels of a bracketed row of labels, from the first to the last. -/
def labels : FreeMonoidalCategory ι → List ι
  | FreeMonoidalCategory.of a => [a]
  | FreeMonoidalCategory.unit => []
  | FreeMonoidalCategory.tensor X Y => labels X ++ labels Y

/-- The row of signed colours of a row of labels. -/
def labelRow (pt : ι → V × Bool) : FreeMonoidalCategory ι → FreeMonoidalCategory (V × Bool)
  | FreeMonoidalCategory.of a => FreeMonoidalCategory.of (pt a)
  | FreeMonoidalCategory.unit => FreeMonoidalCategory.unit
  | FreeMonoidalCategory.tensor X Y => (labelRow pt X).tensor (labelRow pt Y)

variable {k : ℕ}

/-- At the time `t` the lanes, labelled by `lab`, carry along the centre line the labels of the
row `W`. -/
def HasLabels (L : Lanes k) (lab : Fin k → ι) (t : ℝ) (W : FreeMonoidalCategory ι) : Prop :=
  ∃ e : Equiv.Perm (Fin k), StrictMono (fun i => (L.pos (e i) t).2) ∧
    List.ofFn (lab ∘ e) = labels W

/-- The moving points of labelled lanes. -/
abbrev labelTracks (pt : ι → V × Bool) (L : Lanes k) (lab : Fin k → ι) :
    MovingPoints (Fin k) V :=
  L.tracks (fun i => (pt (lab i)).1) fun i => (pt (lab i)).2

section Mirror

/-- The lanes seen from behind. -/
def mirror (L : Lanes k) : Lanes k where
  pos i t := (1 - (L.pos i t).1, (L.pos i t).2)
  contDiff_pos i := (contDiff_const.sub (L.contDiff_pos i).fst).prodMk (L.contDiff_pos i).snd
  pos_mem i t := by
    obtain ⟨⟨h1, h2⟩, h3⟩ := L.pos_mem i t
    exact ⟨⟨by linarith, by linarith⟩, h3⟩
  pos_injective i j t h := L.pos_injective i j t
    (Prod.ext (sub_right_injective (congrArg Prod.fst h)) (congrArg Prod.snd h :))
  const_near := by
    obtain ⟨δ, hδ, h⟩ := L.const_near
    exact ⟨δ, hδ, fun i t => ⟨fun ht => by rw [(h i t).1 ht], fun ht => by rw [(h i t).2 ht]⟩⟩
  fst_zero i := by rw [L.fst_zero]; norm_num
  fst_one i := by rw [L.fst_one]; norm_num

/-- Seen from behind, lanes are layered by the opposite ranks. -/
theorem layered_mirror {L : Lanes k} {rank : Fin k → ℝ} (h : L.Layered fun i => -rank i) :
    (mirror L).Layered rank := fun t i j hy hr => by
  have := h t j i hy.symm (neg_lt_neg hr)
  change 1 - _ < 1 - _
  linarith

end Mirror

/-- Lanes layered by levels, in which lanes of one level never change places, are layered by every
rank that refines the levels. -/
theorem layered_refine {L : Lanes k} {level rank : Fin k → ℝ} (h : L.Layered level)
    (hne : ∀ t i j, level i = level j → i ≠ j → (L.pos i t).2 ≠ (L.pos j t).2)
    (hr : ∀ i j, level i < level j → rank i < rank j) : L.Layered rank := fun t i j hy hij => by
  rcases lt_trichotomy (level i) (level j) with hlt | heq | hgt
  · exact h t i j hy hlt
  · exact absurd hy (hne t i j heq fun e => hij.ne (congrArg rank e))
  · exact absurd (hr j i hgt) hij.not_gt

namespace HasLabels

variable {L : Lanes k} {lab : Fin k → ι} {t : ℝ} {W W' : FreeMonoidalCategory ι}

/-- The number of lanes is the length of their row. -/
theorem length_eq (h : HasLabels L lab t W) : (labels W).length = k := by
  obtain ⟨e, -, he⟩ := h
  rw [← he, List.length_ofFn]

/-- Lanes whose row has distinct ranks have distinct ranks. -/
theorem injective_rank (h : HasLabels L lab t W) {rank : ι → ℝ}
    (hnd : ((labels W).map rank).Nodup) : Function.Injective (rank ∘ lab) := by
  obtain ⟨e, -, he⟩ := h
  rw [← he, List.map_ofFn, List.nodup_ofFn] at hnd
  intro i j hij
  have := @hnd (e.symm i) (e.symm j) (by simpa using hij)
  exact e.symm.injective this

/-- Renumbered lanes have the same labels. -/
theorem reindex (h : HasLabels L lab t W) (p : Equiv.Perm (Fin k)) :
    HasLabels (L.reindex p) (lab ∘ p) t W := by
  obtain ⟨e, he, he'⟩ := h
  exact ⟨e.trans p.symm, by simpa [Lanes.reindex] using he,
    (congrArg List.ofFn (funext fun i => by simp)).trans he'⟩

end HasLabels

variable [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- The object of a row of labels. -/
abbrev labelObj (pt : ι → V × Bool) (W : FreeMonoidalCategory ι) : V :=
  RibbonDiagramB.obj (labelRow pt W)

variable {pt : ι → V × Bool} {W W' W'' : FreeMonoidalCategory ι}

/-- The objects of the entries of the row of a row of labels. -/
theorem endObjs_labelRow : ∀ W : FreeMonoidalCategory ι,
    RibbonDiagramB.endObjs (labelRow pt W) =
      (labels W).map fun a => RibbonDiagramB.signedObj (pt a)
  | FreeMonoidalCategory.of _ => rfl
  | FreeMonoidalCategory.unit => rfl
  | FreeMonoidalCategory.tensor X Y => by
    change RibbonDiagramB.endObjs (labelRow pt X) ++ RibbonDiagramB.endObjs (labelRow pt Y) =
      (labels X ++ labels Y).map _
    rw [endObjs_labelRow X, endObjs_labelRow Y, List.map_append]

/-- The objects at a time of lanes with the labels of a row are those of the row. -/
theorem HasLabels.map_ptObj {L : Lanes k} {lab : Fin k → ι} {t : ℝ} (h : HasLabels L lab t W) :
    ((labelTracks pt L lab).boundary t).pointList.map Boundary.ptObj =
      RibbonDiagramB.endObjs (labelRow pt W) := by
  obtain ⟨e, hmono, he⟩ := h
  rw [endObjs_labelRow, ← he, List.map_ofFn,
    ← Boundary.eq_pointList _ (l := List.ofFn fun i =>
      (L.pos (e i) t, ((1 : ℝ), (0 : ℝ)), (pt (lab (e i))).1, (pt (lab (e i))).2))
      (List.pairwise_ofFn.2 fun i j hij => Or.inl (hmono hij)) fun p => ?_, List.map_ofFn]
  · refine congrArg List.ofFn (funext fun i => ?_)
    simp only [Function.comp_apply, Boundary.ptObj]
    rcases pt (lab (e i)) with ⟨X, _ | _⟩ <;> rfl
  · change p ∈ _ ↔ p ∈ range _
    rw [List.mem_ofFn, mem_range]
    exact ⟨fun ⟨i, hi⟩ => ⟨e i, hi⟩,
      fun ⟨i, hi⟩ => ⟨e.symm i, by rw [e.apply_symm_apply]; exact hi⟩⟩

/-- The evaluation of a boundary with the objects of a row, compared with the object of the
row. -/
def rowComparison (X : Boundary V) (R : FreeMonoidalCategory (V × Bool))
    (h : X.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs R) :
    X.evalObj ≅ RibbonDiagramB.obj R :=
  eqToIso (congrArg tensorList h) ≪≫ RibbonDiagramB.rowIso R

/-- The comparison is compatible with juxtaposition. -/
theorem evalObjTensor_comp_rowComparison {X Y : Boundary V}
    {R R' : FreeMonoidalCategory (V × Bool)}
    (hX : X.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs R)
    (hY : Y.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs R')
    (hXY : (X.tensor Y).pointList.map Boundary.ptObj = RibbonDiagramB.endObjs (R.tensor R')) :
    (Boundary.evalObjTensor X Y).hom ≫ (rowComparison (X.tensor Y) (R.tensor R') hXY).hom =
      ((rowComparison X R hX).hom ⊗ₘ (rowComparison Y R' hY).hom :
        X.evalObj ⊗ Y.evalObj ⟶ RibbonDiagramB.obj R ⊗ RibbonDiagramB.obj R') := by
  have key : ∀ {l m n : List V} (hn : n = l ++ m),
      ((tensorListAppend l m).hom ≫ eqToHom (congrArg tensorList hn.symm)) ≫
          eqToHom (congrArg tensorList hn) ≫ (RibbonDiagramB.tensorListAppend l m).hom =
        𝟙 _ := by
    intro l m n hn
    subst hn
    simp [RibbonDiagramB.tensorListAppend_comp_tensorListAppend]
  rw [evalObjTensor_hom_eq hX hY]
  simp only [rowComparison, Iso.trans_hom, eqToIso.hom]
  change _ ≫ eqToHom _ ≫ (RibbonDiagramB.tensorListAppend _ _).hom ≫
    ((RibbonDiagramB.rowIso R).hom ⊗ₘ (RibbonDiagramB.rowIso R').hom) = _
  have e := key (l := RibbonDiagramB.endObjs R) (m := RibbonDiagramB.endObjs R')
    (n := (X.tensor Y).pointList.map Boundary.ptObj) hXY
  simp only [Category.assoc] at e ⊢
  rw [reassoc_of% e]
  exact tensorHom_comp_tensorHom _ _ _ _

/-- The rebracketing between two rows with the same labels. -/
def rebracket (pt : ι → V × Bool) {W W' : FreeMonoidalCategory ι} (h : labels W = labels W') :
    labelObj pt W ⟶ labelObj pt W' :=
  (RibbonDiagramB.rowIso _).inv ≫
    eqToHom (congrArg tensorList (by rw [endObjs_labelRow, endObjs_labelRow, h])) ≫
      (RibbonDiagramB.rowIso _).hom

/-- A morphism of rows gives the rebracketing. -/
theorem rowMap_eq_rebracket (s : labelRow pt W ⟶ labelRow pt W') (h : labels W = labels W') :
    RibbonDiagramB.rowMap s = rebracket pt h := by
  rw [rebracket, ← RibbonDiagramB.rowIso_hom_comp_rowMap s, Iso.inv_hom_id_assoc]

variable [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] {θ : 𝟭 V ≅ 𝟭 V}
  (hθ : TensorCat.IsRibbon θ) (pt)

/-- The value of labelled lanes, between the objects of the rows of their labels. -/
def labelVal (L : Lanes k) (lab : Fin k → ι) (h₀ : HasLabels L lab 0 W)
    (h₁ : HasLabels L lab 1 W') : labelObj pt W ⟶ labelObj pt W' :=
  (rowComparison _ _ h₀.map_ptObj).inv ≫
    (labelTracks pt L lab).diagram.presentedVal hθ (L.isCentred_tracks_zero _ _)
      (L.isCentred_tracks_one _ _) ≫
    (rowComparison _ _ h₁.map_ptObj).hom

/-- Every diagram with the figure of labelled lanes has their value. -/
theorem presentedVal_eq_labelVal (L : Lanes k) (lab : Fin k → ι) (h₀ : HasLabels L lab 0 W)
    (h₁ : HasLabels L lab 1 W') {X Y : Boundary V} (hX : X.IsCentred) (hY : Y.IsCentred)
    (hXp : X.pts = ((labelTracks pt L lab).boundary 0).pts)
    (hYp : Y.pts = ((labelTracks pt L lab).boundary 1).pts)
    (eX : X.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs (labelRow pt W))
    (eY : Y.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs (labelRow pt W'))
    {D : Diagram X Y} (hD : D.figure = (labelTracks pt L lab).figure) :
    D.presentedVal hθ hX hY =
      (rowComparison X _ eX).hom ≫ labelVal pt hθ L lab h₀ h₁ ≫
        (rowComparison Y _ eY).inv := by
  obtain rfl := Boundary.eq_of_pts_eq hXp
  obtain rfl := Boundary.eq_of_pts_eq hYp
  rw [labelVal, Diagram.presentedVal_eq_of_figure_eq hθ hX hY
    (hD.trans (MovingPoints.figure_diagram _).symm)]
  simp

/-- The value does not see the numbering of the lanes. -/
theorem labelVal_reindex (L : Lanes k) (lab : Fin k → ι) (h₀ : HasLabels L lab 0 W)
    (h₁ : HasLabels L lab 1 W') (p : Equiv.Perm (Fin k)) :
    labelVal pt hθ (L.reindex p) (lab ∘ p) (h₀.reindex p) (h₁.reindex p) =
      labelVal pt hθ L lab h₀ h₁ := by
  have e := presentedVal_eq_labelVal pt hθ L lab h₀ h₁
    ((L.reindex p).isCentred_tracks_zero _ _) ((L.reindex p).isCentred_tracks_one _ _)
    (MovingPoints.boundary_reindex (labelTracks pt L lab) p 0)
    (MovingPoints.boundary_reindex (labelTracks pt L lab) p 1)
    (h₀.reindex p).map_ptObj (h₁.reindex p).map_ptObj
    (D := (labelTracks pt (L.reindex p) (lab ∘ p)).diagram)
    ((MovingPoints.figure_diagram _).trans ((labelTracks pt L lab).figure_reindex p))
  have key : ∀ {A B A' B' : V} (a : A ≅ A') (b : B ≅ B') (f : A ⟶ B) (g : A' ⟶ B'),
      f = a.hom ≫ g ≫ b.inv → a.inv ≫ f ≫ b.hom = g := by
    intros
    simp [*]
  exact key _ _ _ _ e

/-- One family after another has the composite as value. -/
theorem labelVal_concat (L M : Lanes k) (lab : Fin k → ι) (h : ∀ i, L.pos i 1 = M.pos i 0)
    (h₀ : HasLabels L lab 0 W) (h₁ : HasLabels L lab 1 W') (h₂ : HasLabels M lab 1 W'')
    (h₀' : HasLabels (L.concat M h) lab 0 W) (h₁' : HasLabels (L.concat M h) lab 1 W'')
    (hm : HasLabels M lab 0 W') :
    labelVal pt hθ (L.concat M h) lab h₀' h₁' =
      labelVal pt hθ L lab h₀ h₁ ≫ labelVal pt hθ M lab hm h₂ := by
  have key : ∀ {X Y : Boundary V} (e : X = Y) {R : FreeMonoidalCategory (V × Bool)}
      (hX : X.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs R)
      (hY : Y.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs R),
      eqToHom (congrArg Boundary.evalObj e) ≫ (rowComparison Y R hY).hom =
        (rowComparison X R hX).hom := by
    rintro X _ rfl R hX hY
    simp
  have key' : ∀ {X Y : Boundary V} (e : X = Y) {R : FreeMonoidalCategory (V × Bool)}
      (hX : X.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs R)
      (hY : Y.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs R),
      (rowComparison X R hX).inv ≫ eqToHom (congrArg Boundary.evalObj e) =
        (rowComparison Y R hY).inv := by
    rintro X _ rfl R hX hY
    simp
  rw [labelVal, presentedVal_concat]
  simp only [labelVal, Category.assoc]
  rw [reassoc_of% key' (boundary_concat _ _ L M h).1 h₀'.map_ptObj h₀.map_ptObj,
    key (boundary_concat _ _ L M h).2.2 h₂.map_ptObj h₁'.map_ptObj]
  congr 2
  rw [← key (boundary_concat _ _ L M h).2.1 h₁.map_ptObj hm.map_ptObj]
  simp

/-- Lanes that slide keeping their order have a rebracketing as value. -/
theorem labelVal_slide {a b : Fin k → ℝ} (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1)
    (hb : ∀ i, b i ∈ Ioo (0 : ℝ) 1) (hinj : Function.Injective a)
    (hab : ∀ i j, a i < a j → b i < b j) (lab : Fin k → ι)
    (h₀ : HasLabels (slide a b ha hb hinj hab) lab 0 W)
    (h₁ : HasLabels (slide a b ha hb hinj hab) lab 1 W') (hl : labels W = labels W') :
    labelVal pt hθ (slide a b ha hb hinj hab) lab h₀ h₁ = rebracket pt hl := by
  rw [labelVal, presentedVal_slide hθ _ _ ha hb hinj hab
    (h₀.map_ptObj.trans ((by rw [endObjs_labelRow, endObjs_labelRow, hl] :
      RibbonDiagramB.endObjs (labelRow pt W) = RibbonDiagramB.endObjs (labelRow pt W')).trans
        h₁.map_ptObj.symm))]
  simp [rowComparison, rebracket]

variable (rank : ι → ℝ)

/-- **A value of layered lanes**: some lanes with the labels of `W` at the bottom and of `W'` at
the top, layered by the ranks, have the value `f`. -/
def IsLaneValue (W W' : FreeMonoidalCategory ι) (f : labelObj pt W ⟶ labelObj pt W') : Prop :=
  ∃ (k : ℕ) (L : Lanes k) (lab : Fin k → ι) (h₀ : HasLabels L lab 0 W)
    (h₁ : HasLabels L lab 1 W'), L.Layered (rank ∘ lab) ∧ labelVal pt hθ L lab h₀ h₁ = f

variable {pt rank}

/-- Rebracketings are values of lanes at rest. -/
theorem isLaneValue_rebracket (h : labels W = labels W') :
    IsLaneValue pt hθ rank W W' (rebracket pt h) := by
  have hmono : ∀ t, StrictMono fun i => ((straight (labels W).length).pos i t).2 := fun t i j h =>
    by simpa [straight_pos] using strictMono_evenPos _ h
  have h₀ : HasLabels (straight (labels W).length) (labels W).get 0 W :=
    ⟨Equiv.refl _, hmono 0, List.ofFn_get _⟩
  have h₁ : HasLabels (straight (labels W).length) (labels W).get 1 W' :=
    ⟨Equiv.refl _, hmono 1, (List.ofFn_get _).trans h⟩
  exact ⟨_, straight _, (labels W).get, h₀, h₁, layered_slide _ _ _ _ _,
    labelVal_slide pt hθ _ _ _ _ _ h₀ h₁ h⟩

/-- Lanes at rest have the identity as value. -/
theorem isLaneValue_id (W : FreeMonoidalCategory ι) : IsLaneValue pt hθ rank W W (𝟙 _) := by
  have h := isLaneValue_rebracket (pt := pt) (rank := rank) hθ (rfl : labels W = labels W)
  have e : rebracket pt (rfl : labels W = labels W) = 𝟙 _ :=
    (rowMap_eq_rebracket (𝟙 _) rfl).symm.trans (RibbonDiagramB.rowMap_id _)
  rwa [e] at h

/-- Morphisms of rows give values of lanes at rest. -/
theorem isLaneValue_rowMap (s : labelRow pt W ⟶ labelRow pt W') (h : labels W = labels W') :
    IsLaneValue pt hθ rank W W' (RibbonDiagramB.rowMap s) := by
  rw [rowMap_eq_rebracket s h]
  exact isLaneValue_rebracket hθ h

/-- A slide between two orders that agree has the identity as value. -/
theorem exists_slide_id {L M : Lanes k} {lab : Fin k → ι} {t t' : ℝ}
    (hL : ∀ i, (L.pos i t).1 = 1 / 2) (hM : ∀ i, (M.pos i t').1 = 1 / 2)
    (h : HasLabels L lab t W) (h' : HasLabels M lab t' W)
    (hord : ∀ i j, (L.pos i t).2 < (L.pos j t).2 → (M.pos i t').2 < (M.pos j t').2) :
    ∃ (S : Lanes k) (h₀ : HasLabels S lab 0 W) (h₁ : HasLabels S lab 1 W),
      (∀ r, S.Layered r) ∧ (∀ i, S.pos i 0 = L.pos i t) ∧ (∀ i, S.pos i 1 = M.pos i t') ∧
        labelVal pt hθ S lab h₀ h₁ = 𝟙 _ := by
  have ha : ∀ i, (L.pos i t).2 ∈ Ioo (0 : ℝ) 1 := fun i => (L.pos_mem i t).2
  have hb : ∀ i, (M.pos i t').2 ∈ Ioo (0 : ℝ) 1 := fun i => (M.pos_mem i t').2
  have hinj := snd_injective_of_fst (L := L) (t := t) hL
  have h₀ : HasLabels (slide _ _ ha hb hinj hord) lab 0 W := by
    obtain ⟨e, he, he'⟩ := h
    exact ⟨e, by simpa only [slide_pos_zero] using he, he'⟩
  have h₁ : HasLabels (slide _ _ ha hb hinj hord) lab 1 W := by
    obtain ⟨e, he, he'⟩ := h'
    exact ⟨e, by simpa only [slide_pos_one] using he, he'⟩
  refine ⟨_, h₀, h₁, fun r => layered_slide ha hb hinj hord r,
    fun i => (slide_pos_zero ..).trans (Prod.ext (hL i).symm rfl),
    fun i => (slide_pos_one ..).trans (Prod.ext (hM i).symm rfl), ?_⟩
  rw [labelVal_slide pt hθ ha hb hinj hord lab h₀ h₁ rfl,
    ← rowMap_eq_rebracket (𝟙 _) rfl, RibbonDiagramB.rowMap_id]

variable {hθ}

/-- **Values of layered lanes compose.** -/
theorem IsLaneValue.comp {f : labelObj pt W ⟶ labelObj pt W'}
    {g : labelObj pt W' ⟶ labelObj pt W''} (hf : IsLaneValue pt hθ rank W W' f)
    (hg : IsLaneValue pt hθ rank W' W'' g) : IsLaneValue pt hθ rank W W'' (f ≫ g) := by
  obtain ⟨k, L, lab, hL0, hL1, hLlay, rfl⟩ := hf
  obtain ⟨k', M₀, lab', hM0, hM1, hMlay, rfl⟩ := hg
  obtain rfl : k' = k := hM0.length_eq.symm.trans hL1.length_eq
  -- renumber the second family by the order in the middle
  obtain ⟨e, he, hel⟩ := hL1
  obtain ⟨e', he', hel'⟩ := hM0
  set p : Equiv.Perm (Fin k') := e.symm.trans e'
  have hlab : lab' ∘ p = lab := by
    have h := List.ofFn_injective (hel'.trans hel.symm)
    funext i
    simpa [p] using congrFun h (e.symm i)
  have hord : ∀ i j, (L.pos i 1).2 < (L.pos j 1).2 →
      ((M₀.reindex p).pos i 0).2 < ((M₀.reindex p).pos j 0).2 := by
    intro i j h
    refine he' (he.lt_iff_lt.1 ?_)
    simpa using h
  rw [← labelVal_reindex pt hθ M₀ lab' ⟨e', he', hel'⟩ hM1 p]
  subst hlab
  have hMlay' : (M₀.reindex p).Layered (rank ∘ (lab' ∘ p)) := fun t i j hy hr =>
    hMlay t (p i) (p j) hy hr
  have hM0' : HasLabels M₀ lab' 0 W' := ⟨e', he', hel'⟩
  obtain ⟨S, hS0, hS1, hSlay, hSL, hSM, hSv⟩ := exists_slide_id (pt := pt) hθ
    (W := W') L.fst_one (M₀.reindex p).fst_zero ⟨e, he, hel⟩ (hM0'.reindex p) hord
  have hLS : ∀ i, L.pos i 1 = S.pos i 0 := fun i => (hSL i).symm
  have hSM' : ∀ i, (L.concat S hLS).pos i 1 = (M₀.reindex p).pos i 0 := fun i =>
    (concat_pos_one ..).trans (hSM i)
  have h₀ : HasLabels (L.concat S hLS) (lab' ∘ p) 0 W := by
    simpa only [HasLabels, concat_pos_zero] using hL0
  have h₁ : HasLabels (L.concat S hLS) (lab' ∘ p) 1 W' := by
    simpa only [HasLabels, concat_pos_one] using hS1
  refine ⟨k', (L.concat S hLS).concat (M₀.reindex p) hSM', lab' ∘ p,
    by simpa only [HasLabels, concat_pos_zero] using hL0,
    by simpa only [HasLabels, concat_pos_one] using hM1.reindex p,
    ((hLlay.concat (hSlay _) hLS).concat hMlay' hSM'), ?_⟩
  rw [labelVal_concat pt hθ _ _ _ hSM' h₀ h₁ (hM1.reindex p) _ _ (hM0'.reindex p),
    labelVal_concat pt hθ _ _ _ hLS hL0 ⟨e, he, hel⟩ hS1 _ _ hS0, hSv, Category.comp_id]

/-- Lanes side by side have the labels of the two rows side by side. -/
theorem HasLabels.juxtapose {a b : ℕ} {L : Lanes a} {M : Lanes b} {lab : Fin a → ι}
    {lab' : Fin b → ι} {t : ℝ} (h : HasLabels L lab t W) (h' : HasLabels M lab' t W') :
    HasLabels (L.juxtapose M) (Fin.append lab lab') t (W.tensor W') := by
  obtain ⟨p, hp, hpl⟩ := h
  obtain ⟨q, hq, hql⟩ := h'
  set E : Equiv.Perm (Fin (a + b)) := finSumFinEquiv.permCongr (p.sumCongr q)
  have hEl : ∀ i, E (Fin.castAdd b i) = Fin.castAdd b (p i) := fun i => by
    simp [E, Equiv.permCongr_apply]
  have hEr : ∀ j, E (Fin.natAdd a j) = Fin.natAdd a (q j) := fun j => by
    simp [E, Equiv.permCongr_apply]
  refine ⟨E, fun i j hij => ?_, ?_⟩
  · induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        have := hp (show i < j from hij)
        simp [hEl, Lanes.juxtapose, Block.lHalf, Block.app_rect]
        linarith
      | right j =>
        simp [hEl, hEr, Lanes.juxtapose, Block.lHalf, Block.rHalf, Block.app_rect]
        linarith [(L.pos_mem (p i) t).2.2, (M.pos_mem (q j) t).2.1]
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        rw [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hij
        omega
      | right j =>
        have := hq (show i < j from Fin.lt_def.2 (Nat.lt_of_add_lt_add_left (Fin.lt_def.1 hij)))
        simp [hEr, Lanes.juxtapose, Block.rHalf, Block.app_rect]
        linarith
  · change List.ofFn _ = labels W ++ labels W'
    rw [show Fin.append lab lab' ∘ E = Fin.append (lab ∘ p) (lab' ∘ q) from ?_,
      List.ofFn_fin_append, hpl, hql]
    funext i
    induction i using Fin.addCases with
    | left i => simp only [Function.comp_apply, hEl, Fin.append_left]
    | right i => simp only [Function.comp_apply, hEr, Fin.append_right]

/-- **Values of layered lanes juxtapose.** -/
theorem IsLaneValue.tensor {X X' Y Y' : FreeMonoidalCategory ι}
    {f : labelObj pt X ⟶ labelObj pt X'} {g : labelObj pt Y ⟶ labelObj pt Y'}
    (hf : IsLaneValue pt hθ rank X X' f) (hg : IsLaneValue pt hθ rank Y Y' g) :
    IsLaneValue pt hθ rank (X.tensor Y) (X'.tensor Y')
      (f ⊗ₘ g : labelObj pt X ⊗ labelObj pt Y ⟶ labelObj pt X' ⊗ labelObj pt Y') := by
  obtain ⟨a, L, lab, hL0, hL1, hLlay, rfl⟩ := hf
  obtain ⟨b, M, lab', hM0, hM1, hMlay, rfl⟩ := hg
  refine ⟨a + b, L.juxtapose M, Fin.append lab lab', hL0.juxtapose hM0, hL1.juxtapose hM1,
    layered_juxtapose (by simpa [Function.comp_def] using hLlay)
      (by simpa [Function.comp_def] using hMlay), ?_⟩
  set N := labelTracks pt (L.juxtapose M) (Fin.append lab lab')
  have hb : ∀ t, (((labelTracks pt L lab).boundary t).tensor
      ((labelTracks pt M lab').boundary t)).pts = (N.boundary t).pts := fun t => by
    ext z
    simp only [Boundary.tensor, MovingPoints.boundary, labelTracks, Lanes.tracks, mem_union,
      mem_image, mem_range, N]
    constructor
    · rintro (⟨_, ⟨i, rfl⟩, rfl⟩ | ⟨_, ⟨j, rfl⟩, rfl⟩)
      · exact ⟨Fin.castAdd b i, by
          simp [Lanes.juxtapose, Boundary.movePt, Block.lHalf, Block.app_rect, Block.lin_rect]⟩
      · exact ⟨Fin.natAdd a j, by
          simp [Lanes.juxtapose, Boundary.movePt, Block.rHalf, Block.app_rect, Block.lin_rect]⟩
    · rintro ⟨l, rfl⟩
      induction l using Fin.addCases with
      | left i => exact Or.inl ⟨_, ⟨i, rfl⟩, by
          simp [Lanes.juxtapose, Boundary.movePt, Block.lHalf, Block.app_rect, Block.lin_rect]⟩
      | right j => exact Or.inr ⟨_, ⟨j, rfl⟩, by
          simp [Lanes.juxtapose, Boundary.movePt, Block.rHalf, Block.app_rect, Block.lin_rect]⟩
  obtain ⟨H, hH⟩ := N.exists_diagram _ _ (hb 0) (hb 1)
  have hT : (labelTracks pt L lab).diagram.IsTensor (labelTracks pt M lab').diagram H := by
    change H.figure = _
    rw [hH, MovingPoints.figure_diagram, MovingPoints.figure_diagram]
    refine (figure_juxtapose L M _ _).trans ?_
    simp [labelTracks]
  have : MonoidalLinear ℤ V :=
    ⟨fun X _ _ r f => (tensorLeft X).map_zsmul, fun r _ _ f X => (tensorRight X).map_zsmul⟩
  have h0 := (L.isCentred_tracks_zero (fun i => (pt (lab i)).1) fun i => (pt (lab i)).2).tensor
    (M.isCentred_tracks_zero (fun i => (pt (lab' i)).1) fun i => (pt (lab' i)).2)
  have h1 := (L.isCentred_tracks_one (fun i => (pt (lab i)).1) fun i => (pt (lab i)).2).tensor
    (M.isCentred_tracks_one (fun i => (pt (lab' i)).1) fun i => (pt (lab' i)).2)
  have eX : (((labelTracks pt L lab).boundary 0).tensor
      ((labelTracks pt M lab').boundary 0)).pointList.map Boundary.ptObj =
      RibbonDiagramB.endObjs (labelRow pt (X.tensor Y)) := by
    rw [Boundary.eq_of_pts_eq (hb 0)]
    exact (hL0.juxtapose hM0).map_ptObj
  have eY : (((labelTracks pt L lab).boundary 1).tensor
      ((labelTracks pt M lab').boundary 1)).pointList.map Boundary.ptObj =
      RibbonDiagramB.endObjs (labelRow pt (X'.tensor Y')) := by
    rw [Boundary.eq_of_pts_eq (hb 1)]
    exact (hL1.juxtapose hM1).map_ptObj
  have e := presentedVal_eq_labelVal pt hθ _ _ (hL0.juxtapose hM0) (hL1.juxtapose hM1) h0 h1
    (hb 0) (hb 1) eX eY hH
  rw [hT.presentedVal_eq ℤ hθ (L.isCentred_tracks_zero _ _) (L.isCentred_tracks_one _ _)
    (M.isCentred_tracks_zero _ _) (M.isCentred_tracks_one _ _)] at e
  have hA := evalObjTensor_comp_rowComparison (hL0.map_ptObj (pt := pt)) hM0.map_ptObj eX
  have hB := evalObjTensor_comp_rowComparison (hL1.map_ptObj (pt := pt)) hM1.map_ptObj eY
  have square : ∀ {P Q P' Q' P'' Q'' : V} (S : P ≅ P') (T : Q ≅ Q') (R : P' ≅ P'')
      (R' : Q' ≅ Q'') (s : P ≅ P'') (t : Q ≅ Q'') (m : P ⟶ Q) (n : P'' ⟶ Q''),
      S.hom ≫ R.hom = s.hom → T.hom ≫ R'.hom = t.hom →
      S.inv ≫ m ≫ T.hom = R.hom ≫ n ≫ R'.inv → n = s.inv ≫ m ≫ t.hom := by
    intro P Q P' Q' P'' Q'' S T R R' s t m n hs ht h
    obtain rfl : S ≪≫ R = s := Iso.ext hs
    obtain rfl : T ≪≫ R' = t := Iso.ext ht
    have : n = R.inv ≫ (S.inv ≫ m ≫ T.hom) ≫ R'.hom := by simp [h]
    simp [this]
  refine (square _ _ _ _ ((rowComparison _ _ hL0.map_ptObj) ⊗ᵢ (rowComparison _ _ hM0.map_ptObj))
    ((rowComparison _ _ hL1.map_ptObj) ⊗ᵢ (rowComparison _ _ hM1.map_ptObj)) _ _ hA hB e).trans ?_
  simp only [labelVal, tensorIso_inv, tensorIso_hom, tensorHom_comp_tensorHom]

/-- A value of layered lanes beside lanes at rest on the left. -/
theorem IsLaneValue.whiskerLeft (A : FreeMonoidalCategory ι) {f : labelObj pt W ⟶ labelObj pt W'}
    (hf : IsLaneValue pt hθ rank W W' f) :
    IsLaneValue pt hθ rank (A.tensor W) (A.tensor W') (labelObj pt A ◁ f) :=
  (congrArg (IsLaneValue pt hθ rank (A.tensor W) (A.tensor W'))
    (id_tensorHom (labelObj pt A) f)).mp ((isLaneValue_id hθ A).tensor hf)

/-- A value of layered lanes beside lanes at rest on the right. -/
theorem IsLaneValue.whiskerRight (A : FreeMonoidalCategory ι)
    {f : labelObj pt W ⟶ labelObj pt W'} (hf : IsLaneValue pt hθ rank W W' f) :
    IsLaneValue pt hθ rank (W.tensor A) (W'.tensor A) (f ▷ labelObj pt A) :=
  (congrArg (IsLaneValue pt hθ rank (W.tensor A) (W'.tensor A))
    (tensorHom_id f (labelObj pt A))).mp (hf.tensor (isLaneValue_id hθ A))

variable (hθ)

/-- The associator is a value of lanes at rest. -/
theorem isLaneValue_associator (A B C : FreeMonoidalCategory ι) :
    IsLaneValue pt hθ rank ((A.tensor B).tensor C) (A.tensor (B.tensor C))
      (α_ (labelObj pt A) (labelObj pt B) (labelObj pt C)).hom :=
  isLaneValue_rowMap hθ (W := (A.tensor B).tensor C) (W' := A.tensor (B.tensor C))
    (α_ (labelRow pt A) (labelRow pt B) (labelRow pt C)).hom (List.append_assoc _ _ _)

/-- The inverse of the associator is a value of lanes at rest. -/
theorem isLaneValue_associatorInv (A B C : FreeMonoidalCategory ι) :
    IsLaneValue pt hθ rank (A.tensor (B.tensor C)) ((A.tensor B).tensor C)
      (α_ (labelObj pt A) (labelObj pt B) (labelObj pt C)).inv :=
  isLaneValue_rowMap hθ (W := A.tensor (B.tensor C)) (W' := (A.tensor B).tensor C)
    (α_ (labelRow pt A) (labelRow pt B) (labelRow pt C)).inv (List.append_assoc _ _ _).symm

/-- Two lanes that cross, the first in front, have the braiding as value. -/
theorem isLaneValue_braiding_of {p q : ι} (h : rank q < rank p) :
    IsLaneValue pt hθ rank ((FreeMonoidalCategory.of p).tensor (.of q))
      ((FreeMonoidalCategory.of q).tensor (.of p))
      (β_ (labelObj pt (.of p)) (labelObj pt (.of q))).hom := by
  have hc0 : ∀ ε : ℝ, braidLine ε 0 = (1 / 2, 1 / 2 - ε / 4, 0) := fun ε =>
    braidLine_of_le ε (by norm_num)
  have hc1 : ∀ ε : ℝ, braidLine ε 1 = (1 / 2, 1 / 2 + ε / 4, 1) := fun ε =>
    braidLine_of_ge ε (by norm_num)
  have h₀ : HasLabels crossLanes ![p, q] 0 ((FreeMonoidalCategory.of p).tensor (.of q)) :=
    ⟨Equiv.refl _, fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp [crossLanes, hc0] at hij ⊢
      norm_num, by
      simp [labels]⟩
  have h₁ : HasLabels crossLanes ![p, q] 1 ((FreeMonoidalCategory.of q).tensor (.of p)) :=
    ⟨Equiv.swap 0 1, fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp [crossLanes, hc1] at hij ⊢
      norm_num, by
      simp [labels]⟩
  refine ⟨2, crossLanes, ![p, q], h₀, h₁, layered_crossLanes h, ?_⟩
  let P : ι → Boundary V := fun i => Boundary.point (1 / 2, 1 / 2)
    ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩ (pt i).1 (pt i).2
  have hP : ∀ i, (P i).pts = {((1 / 2, 1 / 2), (1, 0), (pt i).1, (pt i).2)} := fun i => rfl
  have hPc : ∀ i, (P i).IsCentred := fun i => Boundary.isCentred_of_pts_eq_singleton (hP i)
  have hPo : ∀ i, (P i).pointList.map Boundary.ptObj =
      RibbonDiagramB.endObjs (labelRow pt (.of i)) := fun i => by
    rw [Boundary.pointList_of_pts_eq_singleton (hP i)]
    simp only [List.map_cons, List.map_nil, Boundary.ptObj, labelRow, RibbonDiagramB.endObjs]
    rcases pt i with ⟨X, _ | _⟩ <;> rfl
  have hends : ∀ (t : ℝ) (x y : ι) (i₀ i₁ : Fin 2),
      crossLanes.pos i₀ t = (1 / 2, 1 / 4) → crossLanes.pos i₁ t = (1 / 2, 3 / 4) →
      ![p, q] i₀ = x → ![p, q] i₁ = y → (∀ i, i = i₀ ∨ i = i₁) →
      ((P x).tensor (P y)).pts = ((labelTracks pt crossLanes ![p, q]).boundary t).pts := by
    intro t x y i₀ i₁ h₀ h₁ e₀ e₁ hall
    ext z
    simp only [Boundary.tensor, hP, image_singleton, mem_union, mem_singleton_iff,
      MovingPoints.boundary, labelTracks, Lanes.tracks, mem_range]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨i₀, by simp [h₀, e₀, Boundary.movePt, Block.lHalf, Block.app_rect, Block.lin_rect]
                      norm_num⟩
      · exact ⟨i₁, by simp [h₁, e₁, Boundary.movePt, Block.rHalf, Block.app_rect, Block.lin_rect]
                      norm_num⟩
    · rintro ⟨i, rfl⟩
      rcases hall i with rfl | rfl
      · left; simp [h₀, e₀, Boundary.movePt, Block.lHalf, Block.app_rect, Block.lin_rect]
        norm_num
      · right; simp [h₁, e₁, Boundary.movePt, Block.rHalf, Block.app_rect, Block.lin_rect]
        norm_num
  have hb0 := hends 0 p q 0 1 (by simp [crossLanes, hc0]; norm_num)
    (by simp [crossLanes, hc0]; norm_num) rfl rfl (fun i => by fin_cases i <;> simp)
  have hb1 := hends 1 q p 1 0 (by simp [crossLanes, hc1]; norm_num)
    (by simp [crossLanes, hc1]; norm_num) rfl rfl (fun i => by fin_cases i <;> simp)
  obtain ⟨E, hE⟩ := (labelTracks pt crossLanes ![p, q]).exists_diagram _ _ hb0 hb1
  have eX : ((P p).tensor (P q)).pointList.map Boundary.ptObj =
      RibbonDiagramB.endObjs (labelRow pt ((FreeMonoidalCategory.of p).tensor (.of q))) := by
    rw [Boundary.eq_of_pts_eq hb0]
    exact h₀.map_ptObj
  have eY : ((P q).tensor (P p)).pointList.map Boundary.ptObj =
      RibbonDiagramB.endObjs (labelRow pt ((FreeMonoidalCategory.of q).tensor (.of p))) := by
    rw [Boundary.eq_of_pts_eq hb1]
    exact h₁.map_ptObj
  have e := presentedVal_eq_labelVal pt hθ _ _ h₀ h₁ ((hPc p).tensor (hPc q))
    ((hPc q).tensor (hPc p)) hb0 hb1 eX eY hE
  rw [presentedVal_crossLanes hθ (hP p) (hP q) _ _ E (hE.trans (congrArg MovingPoints.figure (by
    unfold labelTracks
    congr 1 <;> funext i <;> fin_cases i <;> rfl)))] at e
  have hA := evalObjTensor_comp_rowComparison (hPo p) (hPo q) eX
  have hB := evalObjTensor_comp_rowComparison (hPo q) (hPo p) eY
  have square : ∀ {P Q P' Q' A B : V} (a : P ≅ A) (b : Q ≅ B) (S : P ⊗ Q ≅ P') (T : Q ⊗ P ≅ Q')
      (R : P' ≅ A ⊗ B) (R' : Q' ≅ B ⊗ A) (n : A ⊗ B ⟶ B ⊗ A),
      S.hom ≫ R.hom = (a.hom ⊗ₘ b.hom) → T.hom ≫ R'.hom = (b.hom ⊗ₘ a.hom) →
      S.inv ≫ (β_ P Q).hom ≫ T.hom = R.hom ≫ n ≫ R'.inv → n = (β_ A B).hom := by
    intro P Q P' Q' A B a b S T R R' n hs ht h
    have hn : n = (R.inv ≫ S.inv) ≫ (β_ P Q).hom ≫ T.hom ≫ R'.hom := by simp [reassoc_of% h]
    have e1 : R.inv ≫ S.inv = (a.inv ⊗ₘ b.inv) :=
      congrArg Iso.inv (Iso.ext hs : S ≪≫ R = a ⊗ᵢ b)
    rw [hn, e1, ht, BraidedCategory.braiding_naturality_assoc]
    simp
  exact square (rowComparison _ _ (hPo p)) (rowComparison _ _ (hPo q)) _ _ _ _ _ hA hB e

variable {hθ}

/-- **The value of layered lanes is unique** between rows with distinct ranks. -/
theorem IsLaneValue.eq {f g : labelObj pt W ⟶ labelObj pt W'}
    (hf : IsLaneValue pt hθ rank W W' f) (hg : IsLaneValue pt hθ rank W W' g)
    (hnd : ((labels W).map rank).Nodup) : f = g := by
  obtain ⟨k, L, lab, hL0, hL1, hLlay, rfl⟩ := hf
  obtain ⟨k', M, lab', hM0, hM1, hMlay, rfl⟩ := hg
  obtain rfl : k' = k := hM0.length_eq.symm.trans hL0.length_eq
  have hinj := hL0.injective_rank hnd
  obtain ⟨e, he, hel⟩ := hL0
  obtain ⟨d, hd, hdl⟩ := hM0
  obtain ⟨e', he', hel'⟩ := hL1
  obtain ⟨d', hd', hdl'⟩ := hM1
  set p : Equiv.Perm (Fin k') := e.symm.trans d
  have hlab : lab' ∘ p = lab := by
    have h := List.ofFn_injective (hdl.trans hel.symm)
    funext i
    simpa [p] using congrFun h (e.symm i)
  have hp' : e'.symm.trans d' = p := by
    refine Equiv.ext fun i => p.symm.injective (hinj ?_)
    have h := congrFun (List.ofFn_injective (hdl'.trans hel'.symm)) (e'.symm i)
    simp only [Function.comp_apply, Equiv.apply_symm_apply, ← hlab] at h
    simp [← hlab, h]
  have hS : ∀ i j, (L.pos i 0).2 < (L.pos j 0).2 → (M.pos (p i) 0).2 < (M.pos (p j) 0).2 :=
    fun i j h => hd (he.lt_iff_lt.1 (by simpa using h))
  have hT : ∀ i j, (M.pos (p i) 1).2 < (M.pos (p j) 1).2 → (L.pos i 1).2 < (L.pos j 1).2 :=
    fun i j h => by
      rw [← hp'] at h
      have := he' (hd'.lt_iff_lt.1 h)
      simpa using this
  rw [← labelVal_reindex pt hθ M lab' ⟨d, hd, hdl⟩ ⟨d', hd', hdl'⟩ p]
  subst hlab
  have hM0 : HasLabels (M.reindex p) (lab' ∘ p) 0 W := HasLabels.reindex ⟨d, hd, hdl⟩ p
  have hM1 : HasLabels (M.reindex p) (lab' ∘ p) 1 W' := HasLabels.reindex ⟨d', hd', hdl'⟩ p
  have hMlay' : (M.reindex p).Layered (rank ∘ (lab' ∘ p)) := fun t i j hy hr =>
    hMlay t (p i) (p j) hy hr
  obtain ⟨S, hS0, hS1, hSlay, hSL, hSM, hSv⟩ := exists_slide_id (pt := pt) hθ
    (W := W) L.fst_zero (M.reindex p).fst_zero ⟨e, he, hel⟩ hM0 hS
  obtain ⟨T, hT0, hT1, hTlay, hTM, hTL, hTv⟩ := exists_slide_id (pt := pt) hθ
    (W := W') (M.reindex p).fst_one L.fst_one hM1 ⟨e', he', hel'⟩ hT
  have hMT : ∀ i, (S.concat (M.reindex p) hSM).pos i 1 = T.pos i 0 := fun i =>
    (concat_pos_one ..).trans (hTM i).symm
  set N := (S.concat (M.reindex p) hSM).concat T hMT
  have h0 : ∀ i, L.pos i 0 = N.pos i 0 := fun i => by
    rw [concat_pos_zero, concat_pos_zero, hSL]
  have h1 : ∀ i, L.pos i 1 = N.pos i 1 := fun i => by rw [concat_pos_one, hTL]
  have hN : N.Layered (rank ∘ (lab' ∘ p)) :=
    ((hSlay _).concat hMlay' hSM).concat (hTlay _) hMT
  have hN0 : HasLabels N (lab' ∘ p) 0 W := ⟨e, by simpa only [← h0] using he, hel⟩
  have hN1 : HasLabels N (lab' ∘ p) 1 W' := ⟨e', by simpa only [← h1] using he', hel'⟩
  obtain ⟨D, hD⟩ := (labelTracks pt N (lab' ∘ p)).exists_diagram
    ((labelTracks pt L (lab' ∘ p)).boundary 0) ((labelTracks pt L (lab' ∘ p)).boundary 1)
    (by simp [MovingPoints.boundary, labelTracks, Lanes.tracks, h0])
    (by simp [MovingPoints.boundary, labelTracks, Lanes.tracks, h1])
  have hLv : labelVal pt hθ L (lab' ∘ p) ⟨e, he, hel⟩ ⟨e', he', hel'⟩ =
      labelVal pt hθ N (lab' ∘ p) hN0 hN1 := by
    have hval := presentedVal_eq_labelVal pt hθ N (lab' ∘ p) hN0 hN1
      (L.isCentred_tracks_zero _ _) (L.isCentred_tracks_one _ _)
      (by simp [MovingPoints.boundary, labelTracks, Lanes.tracks, h0])
      (by simp [MovingPoints.boundary, labelTracks, Lanes.tracks, h1])
      (HasLabels.map_ptObj ⟨e, he, hel⟩) (HasLabels.map_ptObj ⟨e', he', hel'⟩) hD
    change _ ≫ _ ≫ _ = _
    rw [presentedVal_eq_of_same_ends hθ _ _ L N hinj hLlay hN h0 h1
      (L.isCentred_tracks_zero _ _) (L.isCentred_tracks_one _ _) rfl rfl
      (MovingPoints.figure_diagram _) hD, Iso.inv_comp_eq, ← Iso.eq_comp_inv, Category.assoc]
    exact hval
  have hNs : HasLabels (S.concat (M.reindex p) hSM) (lab' ∘ p) 0 W := by
    simpa only [HasLabels, concat_pos_zero] using hS0
  have hNs' : HasLabels (S.concat (M.reindex p) hSM) (lab' ∘ p) 1 W' := by
    simpa only [HasLabels, concat_pos_one] using hM1
  rw [hLv, labelVal_concat pt hθ _ _ _ hMT hNs hNs' hT1 _ _ hT0,
    labelVal_concat pt hθ _ _ _ hSM hS0 hS1 hM1 _ _ hM0, hSv, hTv, Category.id_comp,
    Category.comp_id]

/-- **The value of every diagram of layered lanes.** -/
theorem IsLaneValue.presentedVal_eq {f : labelObj pt W ⟶ labelObj pt W'}
    (hf : IsLaneValue pt hθ rank W W' f) (hnd : ((labels W).map rank).Nodup) {L : Lanes k}
    {lab : Fin k → ι} (h₀ : HasLabels L lab 0 W) (h₁ : HasLabels L lab 1 W')
    (hlay : L.Layered (rank ∘ lab)) {X Y : Boundary V} (hX : X.IsCentred) (hY : Y.IsCentred)
    (hXp : X.pts = ((labelTracks pt L lab).boundary 0).pts)
    (hYp : Y.pts = ((labelTracks pt L lab).boundary 1).pts)
    (eX : X.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs (labelRow pt W))
    (eY : Y.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs (labelRow pt W'))
    {D : Diagram X Y} (hD : D.figure = (labelTracks pt L lab).figure) :
    D.presentedVal hθ hX hY = (rowComparison X _ eX).hom ≫ f ≫ (rowComparison Y _ eY).inv := by
  rw [presentedVal_eq_labelVal pt hθ L lab h₀ h₁ hX hY hXp hYp eX eY hD,
    IsLaneValue.eq (⟨k, L, lab, h₀, h₁, hlay, rfl⟩ : IsLaneValue pt hθ rank W W' _) hf hnd]

/-- The value of the same lanes seen from behind exists. -/
theorem IsLaneValue.exists_mirror {f : labelObj pt W ⟶ labelObj pt W'}
    (hf : IsLaneValue pt hθ (fun i => -rank i) W W' f) :
    ∃ g, IsLaneValue pt hθ rank W W' g := by
  obtain ⟨k, L, lab, h₀, h₁, hlay, -⟩ := hf
  exact ⟨_, k, mirror L, lab, h₀, h₁, layered_mirror hlay, rfl⟩

variable (hθ)

/-- Two lanes that cross, the first behind, have the inverse braiding as value. -/
theorem isLaneValue_braidingInv_of {p q : ι} (h : rank p < rank q) :
    IsLaneValue pt hθ rank ((FreeMonoidalCategory.of p).tensor (.of q))
      ((FreeMonoidalCategory.of q).tensor (.of p))
      (β_ (labelObj pt (.of q)) (labelObj pt (.of p))).inv := by
  obtain ⟨g, hg⟩ := (isLaneValue_braiding_of (pt := pt) hθ (rank := fun i => -rank i)
    (p := p) (q := q) (by linarith)).exists_mirror
  have e := (hg.comp (isLaneValue_braiding_of hθ h)).eq (isLaneValue_id hθ _)
    (by simp [labels, h.ne])
  rwa [← (Iso.comp_hom_eq_id _).1 e]

/-- A family of morphisms that crosses blocks like a braiding gives values of lanes as soon as it
does so for single lanes. -/
theorem isLaneValue_blocks (c : ∀ X Y : V, X ⊗ Y ⟶ Y ⊗ X) (R : ι → ι → Prop)
    (hl : ∀ X, c (𝟙_ V) X = (λ_ X).hom ≫ (ρ_ X).inv)
    (hr : ∀ X, c X (𝟙_ V) = (ρ_ X).hom ≫ (λ_ X).inv)
    (hl' : ∀ X Y Z, c (X ⊗ Y) Z = (α_ X Y Z).hom ≫ X ◁ c Y Z ≫ (α_ X Z Y).inv ≫
      c X Z ▷ Y ≫ (α_ Z X Y).hom)
    (hr' : ∀ X Y Z, c X (Y ⊗ Z) = (α_ X Y Z).inv ≫ c X Y ▷ Z ≫ (α_ Y X Z).hom ≫
      Y ◁ c X Z ≫ (α_ Y Z X).inv)
    (hgen : ∀ p q, R p q → IsLaneValue pt hθ rank ((FreeMonoidalCategory.of p).tensor (.of q))
      ((FreeMonoidalCategory.of q).tensor (.of p))
      (c (labelObj pt (.of p)) (labelObj pt (.of q)))) :
    ∀ X Y : FreeMonoidalCategory ι, (∀ a ∈ labels X, ∀ b ∈ labels Y, R a b) →
      IsLaneValue pt hθ rank (X.tensor Y) (Y.tensor X) (c (labelObj pt X) (labelObj pt Y)) := by
  have step : ∀ (p : ι) (Y : FreeMonoidalCategory ι), (∀ b ∈ labels Y, R p b) →
      IsLaneValue pt hθ rank ((FreeMonoidalCategory.of p).tensor Y)
        (Y.tensor (.of p)) (c (labelObj pt (.of p)) (labelObj pt Y)) := by
    intro p Y
    induction Y with
    | of q => exact fun h => hgen p q (h q (by simp [labels]))
    | unit =>
      intro _
      change IsLaneValue pt hθ rank ((FreeMonoidalCategory.of p).tensor .unit)
        (FreeMonoidalCategory.unit.tensor (.of p)) (c (labelObj pt (.of p)) (𝟙_ V))
      rw [hr]
      exact isLaneValue_rowMap hθ (W := (FreeMonoidalCategory.of p).tensor .unit)
        (W' := FreeMonoidalCategory.unit.tensor (.of p))
        ((ρ_ (labelRow pt (.of p))).hom ≫ (λ_ _).inv) (by simp [labels])
    | tensor Y Z ihY ihZ =>
      intro h
      change IsLaneValue pt hθ rank ((FreeMonoidalCategory.of p).tensor (Y.tensor Z))
        ((Y.tensor Z).tensor (.of p)) (c (labelObj pt (.of p)) (labelObj pt Y ⊗ labelObj pt Z))
      rw [hr']
      exact (isLaneValue_associatorInv hθ _ Y Z).comp
        (((ihY fun b hb => h b (by simp [labels, hb])).whiskerRight Z).comp
          ((isLaneValue_associator hθ Y _ Z).comp
            (((ihZ fun b hb => h b (by simp [labels, hb])).whiskerLeft Y).comp
              (isLaneValue_associatorInv hθ Y Z _))))
  intro X
  induction X with
  | of p => exact fun Y h => step p Y fun b hb => h p (by simp [labels]) b hb
  | unit =>
    intro Y _
    change IsLaneValue pt hθ rank (FreeMonoidalCategory.unit.tensor Y) (Y.tensor .unit)
      (c (𝟙_ V) (labelObj pt Y))
    rw [hl]
    exact isLaneValue_rowMap hθ (W := FreeMonoidalCategory.unit.tensor Y)
      (W' := Y.tensor .unit) ((λ_ (labelRow pt Y)).hom ≫ (ρ_ _).inv) (by simp [labels])
  | tensor X X' ih ih' =>
    intro Y h
    change IsLaneValue pt hθ rank ((X.tensor X').tensor Y) (Y.tensor (X.tensor X'))
      (c (labelObj pt X ⊗ labelObj pt X') (labelObj pt Y))
    rw [hl']
    exact (isLaneValue_associator hθ X X' Y).comp
      (((ih' Y fun a ha => h a (by simp [labels, ha])).whiskerLeft X).comp
        ((isLaneValue_associatorInv hθ X Y X').comp
          (((ih Y fun a ha => h a (by simp [labels, ha])).whiskerRight X').comp
            (isLaneValue_associator hθ Y X X'))))

/-- **A block that passes in front of another** has the braiding as value. -/
theorem isLaneValue_braiding (X Y : FreeMonoidalCategory ι)
    (h : ∀ a ∈ labels X, ∀ b ∈ labels Y, rank b < rank a) :
    IsLaneValue pt hθ rank (X.tensor Y) (Y.tensor X)
      (β_ (labelObj pt X) (labelObj pt Y)).hom :=
  isLaneValue_blocks hθ (fun A B => (β_ A B).hom) (fun a b => rank b < rank a)
    (fun A => by simp) (fun A => by simp)
    (fun A B C => BraidedCategory.braiding_tensor_left_hom A B C)
    (fun A B C => BraidedCategory.braiding_tensor_right_hom A B C)
    (fun p q hpq => isLaneValue_braiding_of hθ hpq) X Y h

/-- **A block that passes behind another** has the inverse braiding as value. -/
theorem isLaneValue_braidingInv (X Y : FreeMonoidalCategory ι)
    (h : ∀ a ∈ labels X, ∀ b ∈ labels Y, rank a < rank b) :
    IsLaneValue pt hθ rank (X.tensor Y) (Y.tensor X)
      (β_ (labelObj pt Y) (labelObj pt X)).inv :=
  isLaneValue_blocks hθ (fun A B => (β_ B A).inv) (fun a b => rank a < rank b)
    (fun A => by simp) (fun A => by simp)
    (fun A B C => BraidedCategory.braiding_tensor_right_inv C A B)
    (fun A B C => BraidedCategory.braiding_tensor_left_inv B C A)
    (fun p q hpq => isLaneValue_braidingInv_of hθ hpq) X Y h

end LatticeConjectures.Skein.LabelledLanes

end
