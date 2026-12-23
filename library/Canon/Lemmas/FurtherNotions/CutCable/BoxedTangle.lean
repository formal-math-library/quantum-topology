/-
A tangle with a box on some of its strands below it and one above it.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.CurlTangle
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.PlacedBoxes
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.TowerArcs
import Canon.Lemmas.FurtherNotions.CutCable.LocalChange

/-!
# Tangles with a box below and one above

A tangle of crossings stands between two boxes, one on some of the strands below it and one on as
many strands above it.  The arcs between the holes of this diagram are those of the tangle and those
that join it to the boxes, and its complex is the product of the three complexes.

## Main definitions

* `FurtherNotions.CutCable.boxedArcs`: the diagram of a tangle with its boxes.
* `FurtherNotions.CutCable.boxedFill`: complexes in the crossings and in the boxes of a diagram.
* `FurtherNotions.CutCable.tangleOp`: the complex of a diagram as a complex of tangles.

## Main results

* `FurtherNotions.CutCable.boxedArcs_cases`: the arcs between the holes.
* `FurtherNotions.CutCable.isLinked_boxedArcs`: the holes are connected.
* `FurtherNotions.CutCable.mk_tangleOp_boxedArcs`: the complex is a product.
-/

namespace FurtherNotions.CutCable

open BarNatan BarNatan.ArcDiagram CategoryTheory FurtherTheory.ColouredLink

variable {L N w l₀ l₁ : ℕ}

/-- The numbers of holes in the layers: a box, a tangle and a box. -/
abbrev layerCount (L : ℕ) : Fin 3 → ℕ := ![1, L, 1]

/-- The numbers of points on these holes. -/
abbrev layerHole (w : ℕ) : Fin 3 → ℕ := ![w + w, 4, w + w]

/-- The layers from the top: a box, a tangle and a box. -/
def layerParts (W : ArcDiagram (Fin L) (fun _ => 4) (N + N)) (σ₀ : Fin w ⊕ Fin l₀ ≃ Fin N)
    (σ₁ : Fin w ⊕ Fin l₁ ≃ Fin N) : ∀ s : Fin 3,
      ArcDiagram (Fin (layerCount L s)) (fun _ => layerHole w s) (N + N)
  | ⟨0, _⟩ => padArcs σ₁ σ₁
  | ⟨1, _⟩ => W
  | ⟨2, _⟩ => padArcs σ₀ σ₀

/-- The holes of the layers: those of the tangle, the lower box `0` and the upper box `1`. -/
def layerSlots (L : ℕ) : (Σ s : Fin 3, Fin (layerCount L s)) ≃ Fin L ⊕ₗ Fin 2 where
  toFun
    | ⟨⟨0, _⟩, _⟩ => toLex (Sum.inr 1)
    | ⟨⟨1, _⟩, p⟩ => toLex (Sum.inl (show Fin L from p))
    | ⟨⟨2, _⟩, _⟩ => toLex (Sum.inr 0)
  invFun
    | Sum.inl p => ⟨1, p⟩
    | Sum.inr ⟨0, _⟩ => ⟨2, (0 : Fin 1)⟩
    | Sum.inr ⟨1, _⟩ => ⟨0, (0 : Fin 1)⟩
  left_inv := by
    rintro ⟨⟨s, hs⟩, p⟩
    match s, hs, p with
    | 0, _, p =>
      obtain rfl : p = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      rfl
    | 1, _, p => rfl
    | 2, _, p =>
      obtain rfl : p = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      rfl
  right_inv := fun
    | Sum.inl p => rfl
    | Sum.inr ⟨0, _⟩ => rfl
    | Sum.inr ⟨1, _⟩ => rfl

/-- Their sizes. -/
theorem layerSlots_sizes (L w : ℕ) : ∀ c : Fin L ⊕ₗ Fin 2,
    layerHole w ((layerSlots L).symm c).1 = cutSizes (fun _ => 4) (fun _ => w) c
  | Sum.inl _ => rfl
  | Sum.inr ⟨0, _⟩ => rfl
  | Sum.inr ⟨1, _⟩ => rfl

/-- A tangle with a box on some strands below it and one on some strands above it. -/
def boxedArcs (W : ArcDiagram (Fin L) (fun _ => 4) (N + N)) (σ₀ : Fin w ⊕ Fin l₀ ≃ Fin N)
    (σ₁ : Fin w ⊕ Fin l₁ ≃ Fin N) :
    ArcDiagram (Fin L ⊕ₗ Fin 2) (cutSizes (fun _ => 4) fun _ => w) (N + N) :=
  joined (towerArcs 3 N) (layerParts W σ₀ σ₁) (layerSlots L) (layerSlots_sizes L w)

variable {W : ArcDiagram (Fin L) (fun _ => 4) (N + N)} {σ₀ : Fin w ⊕ Fin l₀ ≃ Fin N}
  {σ₁ : Fin w ⊕ Fin l₁ ≃ Fin N}

/-- The layers are planar. -/
theorem isDrawable_layerParts (hW : W.IsDrawable) (h₀ : (padArcs σ₀ σ₀).IsDrawable)
    (h₁ : (padArcs σ₁ σ₁).IsDrawable) : ∀ s, (layerParts W σ₀ σ₁ s).IsDrawable
  | ⟨0, _⟩ => h₁
  | ⟨1, _⟩ => hW
  | ⟨2, _⟩ => h₀

/-- The tangle with its boxes is planar. -/
theorem isDrawable_boxedArcs (hW : W.IsDrawable) (h₀ : (padArcs σ₀ σ₀).IsDrawable)
    (h₁ : (padArcs σ₁ σ₁).IsDrawable) : (boxedArcs W σ₀ σ₁).IsDrawable :=
  isDrawable_joined (isDrawable_towerArcs 2) (isDrawable_layerParts hW h₀ h₁)

/-- The marked points of the layers, as those of the tangle with its boxes. -/
abbrev layerJoin (L N w : ℕ) :
    ArcEnd (Σ s : Fin 3, Fin (layerCount L s)) (fun x => layerHole w x.1) (N + N) →
      ArcEnd (Fin L ⊕ₗ Fin 2) (cutSizes (fun _ => 4) fun _ => w) (N + N) :=
  joinEnd (ls := fun s (_ : Fin (layerCount L s)) => layerHole w s) (layerSlots L)
    (layerSlots_sizes L w)

/-- Two points on one curve are joined. -/
theorem boxedArcs_pair_of_rel
    {x y : ArcEnd (Σ s : Fin 3, Fin (layerCount L s)) (fun x => layerHole w x.1) (N + N)}
    (hne : x ≠ y)
    (h : SubstRel (towerArcs 3 N) (layerParts W σ₀ σ₁) (substIncl x) (substIncl y)) :
    (boxedArcs W σ₀ σ₁).pair (layerJoin L N w x) = layerJoin L N w y :=
  joined_pair_of_eq (subst_pair_eq_of_rel hne h)

variable (W σ₀ σ₁) in
/-- The bottom edge of the lower layer is that of the diagram. -/
theorem substRel_lower_bottom (c : Fin N) :
    SubstRel (towerArcs 3 N) (layerParts W σ₀ σ₁)
      (Sum.inr ⟨2, Sum.inl (boundaryEquiv N N (Sum.inl c))⟩)
      (substIncl (Sum.inl (boundaryEquiv N N (Sum.inl c)))) :=
  substRel_rim_out (towerArcs_pair_bot (s := (2 : Fin 3)) rfl c)

variable (W σ₀ σ₁) in
/-- The top edge of the upper layer is that of the diagram. -/
theorem substRel_upper_top (c : Fin N) :
    SubstRel (towerArcs 3 N) (layerParts W σ₀ σ₁)
      (Sum.inr ⟨0, Sum.inl (boundaryEquiv N N (Sum.inr c))⟩)
      (substIncl (Sum.inl (boundaryEquiv N N (Sum.inr c)))) :=
  substRel_rim_out (towerArcs_pair_top (s := (0 : Fin 3)) rfl c)

variable (W σ₀ σ₁) in
/-- The tangle stands on the lower layer. -/
theorem substRel_tangle_bottom (c : Fin N) :
    SubstRel (towerArcs 3 N) (layerParts W σ₀ σ₁)
      (Sum.inr ⟨1, Sum.inl (boundaryEquiv N N (Sum.inl c))⟩)
      (Sum.inr ⟨2, Sum.inl (boundaryEquiv N N (Sum.inr c))⟩) :=
  substRel_rim_rim (towerArcs_pair_between (s := (1 : Fin 3)) (t := 2) rfl c)

variable (W σ₀ σ₁) in
/-- The upper layer stands on the tangle. -/
theorem substRel_tangle_top (c : Fin N) :
    SubstRel (towerArcs 3 N) (layerParts W σ₀ σ₁)
      (Sum.inr ⟨1, Sum.inl (boundaryEquiv N N (Sum.inr c))⟩)
      (Sum.inr ⟨0, Sum.inl (boundaryEquiv N N (Sum.inl c))⟩) :=
  (substRel_rim_rim (towerArcs_pair_between (s := (0 : Fin 3)) (t := 1) rfl c)).symm

variable (W σ₀ σ₁) in
/-- The arcs of the tangle. -/
theorem substRel_tangle {x y : ArcEnd (Fin L) (fun _ => 4) (N + N)} (h : W.pair x = y) :
    SubstRel (towerArcs 3 N) (layerParts W σ₀ σ₁) (Sum.inr ⟨1, x⟩) (Sum.inr ⟨1, y⟩) :=
  substRel_arc (E := layerParts W σ₀ σ₁) (1 : Fin 3) h

variable (W σ₀ σ₁) in
/-- The arcs of the lower layer. -/
theorem substRel_lower {x y : ArcEnd (Fin 1) (fun _ => w + w) (N + N)}
    (h : padPair σ₀ σ₀ x = y) :
    SubstRel (towerArcs 3 N) (layerParts W σ₀ σ₁) (Sum.inr ⟨2, x⟩) (Sum.inr ⟨2, y⟩) :=
  substRel_arc (E := layerParts W σ₀ σ₁) (2 : Fin 3) h

variable (W σ₀ σ₁) in
/-- The arcs of the upper layer. -/
theorem substRel_upper {x y : ArcEnd (Fin 1) (fun _ => w + w) (N + N)}
    (h : padPair σ₁ σ₁ x = y) :
    SubstRel (towerArcs 3 N) (layerParts W σ₀ σ₁) (Sum.inr ⟨0, x⟩) (Sum.inr ⟨0, y⟩) :=
  substRel_arc (E := layerParts W σ₀ σ₁) (0 : Fin 3) h

/-- A point of the tangle. -/
abbrev tangleEnd (y : Σ _ : Fin L, Fin 4) :
    ArcEnd (Fin L ⊕ₗ Fin 2) (cutSizes (fun _ => 4) fun _ => w) (N + N) :=
  Sum.inr ⟨toLex (Sum.inl y.1), y.2⟩

/-- A point of one of the boxes. -/
abbrev boxEnd (j : Fin 2) (q : Fin (w + w)) :
    ArcEnd (Fin L ⊕ₗ Fin 2) (cutSizes (fun _ => 4) fun _ => w) (N + N) :=
  Sum.inr ⟨toLex (Sum.inr j), q⟩

/-- An arc between the layers is one of the tangle with its boxes. -/
theorem boxedArcs_pair_of_subst
    {x y : ArcEnd (Σ s : Fin 3, Fin (layerCount L s)) (fun x => layerHole w x.1) (N + N)}
    (h : ((towerArcs 3 N).subst (layerParts W σ₀ σ₁)).pair x = y) :
    (boxedArcs W σ₀ σ₁).pair (layerJoin L N w x) = layerJoin L N w y :=
  joined_pair_of_eq h

/-- Arcs inside the tangle stay. -/
theorem boxedArcs_pair_tangle {y y' : Σ _ : Fin L, Fin 4} (h : W.pair (Sum.inr y) = Sum.inr y') :
    (boxedArcs W σ₀ σ₁).pair (tangleEnd y) = tangleEnd y' :=
  boxedArcs_pair_of_subst (x := Sum.inr ⟨⟨1, y.1⟩, y.2⟩) (y := Sum.inr ⟨⟨1, y'.1⟩, y'.2⟩)
    (subst_pair_inner_self (E := layerParts W σ₀ σ₁) (i := (1 : Fin 3)) h)

/-- Strands of the tangle run down to the lower box. -/
theorem boxedArcs_pair_toLower {y : Σ _ : Fin L, Fin 4} {i : Fin w}
    (h : W.pair (Sum.inr y) = Sum.inl (boundaryEquiv N N (Sum.inl (σ₀ (Sum.inl i))))) :
    (boxedArcs W σ₀ σ₁).pair (tangleEnd y) = boxEnd 0 (boundaryEquiv w w (Sum.inr i)) :=
  boxedArcs_pair_of_rel (x := Sum.inr ⟨⟨1, y.1⟩, y.2⟩)
    (y := Sum.inr ⟨⟨2, (0 : Fin 1)⟩, boundaryEquiv w w (Sum.inr i)⟩) (fun e =>
      absurd (show (1 : Fin 3) = 2 from congrArg (fun z => z.1.1) (Sum.inr_injective e))
        (by decide))
    ((substRel_tangle W σ₀ σ₁ h).trans ((substRel_tangle_bottom W σ₀ σ₁ _).trans
      (substRel_lower W σ₀ σ₁ (padPair_old_top σ₀ σ₀ i))))

/-- Strands of the tangle run up to the upper box. -/
theorem boxedArcs_pair_toUpper {y : Σ _ : Fin L, Fin 4} {i : Fin w}
    (h : W.pair (Sum.inr y) = Sum.inl (boundaryEquiv N N (Sum.inr (σ₁ (Sum.inl i))))) :
    (boxedArcs W σ₀ σ₁).pair (tangleEnd y) = boxEnd 1 (boundaryEquiv w w (Sum.inl i)) :=
  boxedArcs_pair_of_rel (x := Sum.inr ⟨⟨1, y.1⟩, y.2⟩)
    (y := Sum.inr ⟨⟨0, (0 : Fin 1)⟩, boundaryEquiv w w (Sum.inl i)⟩) (fun e =>
      absurd (show (1 : Fin 3) = 0 from congrArg (fun z => z.1.1) (Sum.inr_injective e))
        (by decide))
    ((substRel_tangle W σ₀ σ₁ h).trans ((substRel_tangle_top W σ₀ σ₁ _).trans
      (substRel_upper W σ₀ σ₁ (padPair_old_bottom σ₁ σ₁ i))))

/-- The other strands of the tangle run down to the bottom edge. -/
theorem boxedArcs_pair_toBottom {y : Σ _ : Fin L, Fin 4} {t : Fin l₀}
    (h : W.pair (Sum.inr y) = Sum.inl (boundaryEquiv N N (Sum.inl (σ₀ (Sum.inr t))))) :
    (boxedArcs W σ₀ σ₁).pair (tangleEnd y) =
      Sum.inl (boundaryEquiv N N (Sum.inl (σ₀ (Sum.inr t)))) :=
  boxedArcs_pair_of_rel (x := Sum.inr ⟨⟨1, y.1⟩, y.2⟩)
    (y := Sum.inl (boundaryEquiv N N (Sum.inl (σ₀ (Sum.inr t))))) Sum.inr_ne_inl
    ((substRel_tangle W σ₀ σ₁ h).trans ((substRel_tangle_bottom W σ₀ σ₁ _).trans
      ((substRel_lower W σ₀ σ₁ (padPair_new_top σ₀ σ₀ t)).trans (substRel_lower_bottom W σ₀ σ₁ _))))

/-- The other strands of the tangle run up to the top edge. -/
theorem boxedArcs_pair_toTop {y : Σ _ : Fin L, Fin 4} {t : Fin l₁}
    (h : W.pair (Sum.inr y) = Sum.inl (boundaryEquiv N N (Sum.inr (σ₁ (Sum.inr t))))) :
    (boxedArcs W σ₀ σ₁).pair (tangleEnd y) =
      Sum.inl (boundaryEquiv N N (Sum.inr (σ₁ (Sum.inr t)))) :=
  boxedArcs_pair_of_rel (x := Sum.inr ⟨⟨1, y.1⟩, y.2⟩)
    (y := Sum.inl (boundaryEquiv N N (Sum.inr (σ₁ (Sum.inr t))))) Sum.inr_ne_inl
    ((substRel_tangle W σ₀ σ₁ h).trans ((substRel_tangle_top W σ₀ σ₁ _).trans
      ((substRel_upper W σ₀ σ₁ (padPair_new_bottom σ₁ σ₁ t)).trans
        (substRel_upper_top W σ₀ σ₁ _))))

variable (W σ₀ σ₁) in
/-- The lower box stands on the bottom edge. -/
theorem boxedArcs_pair_lower (i : Fin w) :
    (boxedArcs W σ₀ σ₁).pair (boxEnd 0 (boundaryEquiv w w (Sum.inl i))) =
      Sum.inl (boundaryEquiv N N (Sum.inl (σ₀ (Sum.inl i)))) :=
  boxedArcs_pair_of_rel (x := Sum.inr ⟨⟨2, (0 : Fin 1)⟩, boundaryEquiv w w (Sum.inl i)⟩)
    (y := Sum.inl (boundaryEquiv N N (Sum.inl (σ₀ (Sum.inl i))))) Sum.inr_ne_inl
    ((substRel_lower W σ₀ σ₁ (padPair_hole_bottom σ₀ σ₀ i)).trans (substRel_lower_bottom W σ₀ σ₁ _))

variable (W σ₀ σ₁) in
/-- The upper box hangs on the top edge. -/
theorem boxedArcs_pair_upper (i : Fin w) :
    (boxedArcs W σ₀ σ₁).pair (boxEnd 1 (boundaryEquiv w w (Sum.inr i))) =
      Sum.inl (boundaryEquiv N N (Sum.inr (σ₁ (Sum.inl i)))) :=
  boxedArcs_pair_of_rel (x := Sum.inr ⟨⟨0, (0 : Fin 1)⟩, boundaryEquiv w w (Sum.inr i)⟩)
    (y := Sum.inl (boundaryEquiv N N (Sum.inr (σ₁ (Sum.inl i))))) Sum.inr_ne_inl
    ((substRel_upper W σ₀ σ₁ (padPair_hole_top σ₁ σ₁ i)).trans (substRel_upper_top W σ₀ σ₁ _))

section Pinned

variable (hpin : ∀ p, ∃ y, W.pair (Sum.inl p) = Sum.inr y)

include hpin in
/-- **The arcs between the holes** of a tangle with boxes, when every marked point of its edges runs
into the tangle: they are the arcs of the tangle and those that join it to the boxes. -/
theorem boxedArcs_cases
    {motive : (Σ c : Fin L ⊕ₗ Fin 2, Fin (cutSizes (fun _ => 4) (fun _ => w) c)) →
      (Σ c : Fin L ⊕ₗ Fin 2, Fin (cutSizes (fun _ => 4) (fun _ => w) c)) → Prop}
    (symm : ∀ z z', motive z z' → motive z' z)
    (tangle : ∀ y y' : Σ _ : Fin L, Fin 4, W.pair (Sum.inr y) = Sum.inr y' →
      motive ⟨toLex (Sum.inl y.1), y.2⟩ ⟨toLex (Sum.inl y'.1), y'.2⟩)
    (lower : ∀ (y : Σ _ : Fin L, Fin 4) (i : Fin w),
      W.pair (Sum.inl (boundaryEquiv N N (Sum.inl (σ₀ (Sum.inl i))))) = Sum.inr y →
        motive ⟨toLex (Sum.inl y.1), y.2⟩ ⟨toLex (Sum.inr 0), boundaryEquiv w w (Sum.inr i)⟩)
    (upper : ∀ (y : Σ _ : Fin L, Fin 4) (i : Fin w),
      W.pair (Sum.inl (boundaryEquiv N N (Sum.inr (σ₁ (Sum.inl i))))) = Sum.inr y →
        motive ⟨toLex (Sum.inl y.1), y.2⟩ ⟨toLex (Sum.inr 1), boundaryEquiv w w (Sum.inl i)⟩)
    (z z' : Σ c : Fin L ⊕ₗ Fin 2, Fin (cutSizes (fun _ => 4) (fun _ => w) c))
    (h : (boxedArcs W σ₀ σ₁).pair (Sum.inr z) = Sum.inr z') : motive z z' := by
  have back : ∀ {x y}, W.pair x = y → W.pair y = x := fun h => by rw [← h, W.pair_pair]
  have back' : ∀ {x y}, (boxedArcs W σ₀ σ₁).pair x = y → (boxedArcs W σ₀ σ₁).pair y = x :=
    fun h => by rw [← h, (boxedArcs W σ₀ σ₁).pair_pair]
  rcases z with ⟨p | j, q⟩
  · let y : Σ _ : Fin L, Fin 4 := ⟨p, q⟩
    change (boxedArcs W σ₀ σ₁).pair (tangleEnd y) = _ at h
    change motive ⟨toLex (Sum.inl y.1), y.2⟩ z'
    rcases hy : W.pair (Sum.inr y) with r | y'
    · obtain ⟨c | c, rfl⟩ := (boundaryEquiv N N).surjective r
      · obtain ⟨i | t, rfl⟩ := σ₀.surjective c
        · rw [boxedArcs_pair_toLower hy] at h
          obtain rfl := Sum.inr_injective h
          exact lower y i (back hy)
        · rw [boxedArcs_pair_toBottom hy] at h
          exact absurd h Sum.inl_ne_inr
      · obtain ⟨i | t, rfl⟩ := σ₁.surjective c
        · rw [boxedArcs_pair_toUpper hy] at h
          obtain rfl := Sum.inr_injective h
          exact upper y i (back hy)
        · rw [boxedArcs_pair_toTop hy] at h
          exact absurd h Sum.inl_ne_inr
    · rw [boxedArcs_pair_tangle hy] at h
      obtain rfl := Sum.inr_injective h
      exact tangle y y' hy
  · change (boxedArcs W σ₀ σ₁).pair (boxEnd j q) = _ at h
    obtain ⟨i | i, rfl⟩ := (boundaryEquiv w w).surjective q <;> fin_cases j
    · exact absurd ((boxedArcs_pair_lower W σ₀ σ₁ i).symm.trans h) Sum.inl_ne_inr
    · obtain ⟨y, hy⟩ := hpin (boundaryEquiv N N (Sum.inr (σ₁ (Sum.inl i))))
      obtain rfl := Sum.inr_injective
        ((back' (boxedArcs_pair_toUpper (σ₀ := σ₀) (back hy))).symm.trans h)
      exact symm _ _ (upper y i hy)
    · obtain ⟨y, hy⟩ := hpin (boundaryEquiv N N (Sum.inl (σ₀ (Sum.inl i))))
      obtain rfl := Sum.inr_injective
        ((back' (boxedArcs_pair_toLower (σ₁ := σ₁) (back hy))).symm.trans h)
      exact symm _ _ (lower y i hy)
    · exact absurd ((boxedArcs_pair_upper W σ₀ σ₁ i).symm.trans h) Sum.inl_ne_inr

include hpin in
/-- Then every marked point of the edges runs into the tangle or a box. -/
theorem exists_boxedArcs_pair (p : Fin (N + N)) :
    ∃ y, (boxedArcs W σ₀ σ₁).pair (Sum.inl p) = Sum.inr y := by
  have back : ∀ {x y}, W.pair x = y → W.pair y = x := fun h => by rw [← h, W.pair_pair]
  have back' : ∀ {x y}, (boxedArcs W σ₀ σ₁).pair x = y → (boxedArcs W σ₀ σ₁).pair y = x :=
    fun h => by rw [← h, (boxedArcs W σ₀ σ₁).pair_pair]
  obtain ⟨y, hy⟩ := hpin p
  obtain ⟨c | c, rfl⟩ := (boundaryEquiv N N).surjective p
  · obtain ⟨i | t, rfl⟩ := σ₀.surjective c
    · exact ⟨_, back' (boxedArcs_pair_lower W σ₀ σ₁ i)⟩
    · exact ⟨_, back' (boxedArcs_pair_toBottom (back hy))⟩
  · obtain ⟨i | t, rfl⟩ := σ₁.surjective c
    · exact ⟨_, back' (boxedArcs_pair_upper W σ₀ σ₁ i)⟩
    · exact ⟨_, back' (boxedArcs_pair_toTop (back hy))⟩

include hpin in
/-- There are no closed arcs but those of the tangle. -/
theorem boxedArcs_loops : (boxedArcs W σ₀ σ₁).loops = W.loops := by
  rw [boxedArcs, joined_loops, subst_loops_of_rel]
  · rw [Fin.sum_univ_three]
    exact (zero_add _).trans (congrArg (· + 0) (zero_add _))
  · have key : ∀ p, ∃ x, SubstRel (towerArcs 3 N) (layerParts W σ₀ σ₁) (Sum.inr ⟨1, Sum.inl p⟩)
        (substIncl x) := fun p => by
      obtain ⟨y, hy⟩ := hpin p
      exact ⟨Sum.inr ⟨⟨1, y.1⟩, y.2⟩, substRel_tangle W σ₀ σ₁ hy⟩
    rintro ⟨s, hs⟩ p
    obtain ⟨c | c, rfl⟩ := (boundaryEquiv N N).surjective p <;> match s, hs with
    | 0, _ =>
      first
      | exact ⟨_, substRel_upper_top W σ₀ σ₁ c⟩
      | exact (key _).imp fun x hx => (substRel_tangle_top W σ₀ σ₁ c).symm.trans hx
    | 1, _ => exact key _
    | 2, _ =>
      first
      | exact ⟨_, substRel_lower_bottom W σ₀ σ₁ c⟩
      | exact (key _).imp fun x hx => (substRel_tangle_bottom W σ₀ σ₁ c).symm.trans hx

include hpin in
/-- The holes are connected when those of the tangle are and the boxes have strands. -/
theorem isLinked_boxedArcs (hl : IsLinked W) (hw : 0 < w) : IsLinked (boxedArcs W σ₀ σ₁) := by
  intro F hF
  have back : ∀ {x y}, W.pair x = y → W.pair y = x := fun h => by rw [← h, W.pair_pair]
  have h₀ := hl (fun p => F (toLex (Sum.inl p))) fun y y' h =>
    hF ⟨toLex (Sum.inl y.1), y.2⟩ ⟨toLex (Sum.inl y'.1), y'.2⟩ (boxedArcs_pair_tangle h)
  have h₁ : ∀ j : Fin 2, ∃ p, F (toLex (Sum.inr j)) = F (toLex (Sum.inl p)) := fun j => by
    fin_cases j
    · obtain ⟨y, hy⟩ := hpin (boundaryEquiv N N (Sum.inl (σ₀ (Sum.inl ⟨0, hw⟩))))
      exact ⟨y.1, (hF ⟨toLex (Sum.inl y.1), y.2⟩ ⟨toLex (Sum.inr 0), _⟩
        (boxedArcs_pair_toLower (back hy))).symm⟩
    · obtain ⟨y, hy⟩ := hpin (boundaryEquiv N N (Sum.inr (σ₁ (Sum.inl ⟨0, hw⟩))))
      exact ⟨y.1, (hF ⟨toLex (Sum.inl y.1), y.2⟩ ⟨toLex (Sum.inr 1), _⟩
        (boxedArcs_pair_toUpper (back hy))).symm⟩
  have h₂ : ∀ i : Fin L ⊕ₗ Fin 2, ∃ p, F i = F (toLex (Sum.inl p)) := fun
    | Sum.inl p => ⟨p, rfl⟩
    | Sum.inr j => h₁ j
  intro i j
  obtain ⟨p, hp⟩ := h₂ i
  obtain ⟨q, hq⟩ := h₂ j
  rw [hp, hq]
  exact h₀ p q

end Pinned

noncomputable section

attribute [local instance] additive_mapMat

variable {R : Type} [CommRing R]

/-- Complexes in the crossings and in the boxes of a diagram. -/
def boxedFill {ι κ : Type} {l : κ → ℕ} (X : ι → CochainComplex (Mat_ (ShiftedDotted R 4)) ℤ)
    (C : ∀ j, BddTangleComplex R (l j)) : ∀ i : ι ⊕ₗ κ,
      CochainComplex (Mat_ (ShiftedDotted R (cutSizes (fun _ => 4) l i))) ℤ
  | Sum.inl p => X p
  | Sum.inr j => (C j).1

/-- They are bounded above. -/
theorem boundedAbove_boxedFill {ι κ : Type} {l : κ → ℕ}
    {X : ι → CochainComplex (Mat_ (ShiftedDotted R 4)) ℤ} (hX : ∀ p, boundedAbove (X p))
    (C : ∀ j, BddTangleComplex R (l j)) : ∀ i, boundedAbove (boxedFill X C i)
  | Sum.inl p => hX p
  | Sum.inr j => (C j).2

/-- The operation of a diagram on `N + N` points, as a complex of tangles. -/
abbrev tangleOp {ι : Type} [Fintype ι] [LinearOrder ι] {ks : ι → ℕ} {W : ArcDiagram ι ks (N + N)}
    (hW : W.IsDrawable) {X : ∀ i, CochainComplex (Mat_ (ShiftedDotted R (ks i))) ℤ}
    (hX : ∀ i, boundedAbove (X i)) : BddTangleComplex R N :=
  ⟨W.aboveComplexOp hW (Or.inl rfl) X hX, boundedAbove_aboveComplexOp W hW _ hX⟩

/-- A complex among straight strands, as the operation of their diagram. -/
theorem mk_tangleOp_padArcs {l o l' : ℕ} {σ : Fin w ⊕ Fin l ≃ Fin N} (h : o + w + l' = N)
    (hσ : ∀ i, (σ (Sum.inl i) : ℕ) = o + i) (hd : (padArcs σ σ).IsDrawable)
    (C : BddTangleComplex R w) :
    StackClass.mk (tangleOp hd (X := fun _ => C.1) fun _ => C.2) = StackClass.boxAt h C := by
  have : (Functor.pi' (fun _ : Fin 1 => 𝟭 (ShiftedDotted R (w + w))) ⋙
      (padArcs σ σ).shiftedDotOp hd).Additive := oneHoleOp_additive (R := R) _ hd
  obtain ⟨e⟩ := nonempty_boundedAboveOperation_unique (isSlotAdditive_shiftedDotOp R _ hd)
    (Or.inl rfl : StepsByOne (ComplexShape.up ℤ)) C.1 C.2
  rw [← mk_placedComplex h hσ hd]
  exact StackClass.mk_eq_mk.2 ⟨HomotopyEquiv.ofIso e⟩

/-- **A tangle with a box above and one below it** is a product. -/
theorem mk_tangleOp_boxedArcs {o₀ o₁ l₀' l₁' : ℕ} (h₀ : o₀ + w + l₀' = N) (h₁ : o₁ + w + l₁' = N)
    (hσ₀ : ∀ i, (σ₀ (Sum.inl i) : ℕ) = o₀ + i) (hσ₁ : ∀ i, (σ₁ (Sum.inl i) : ℕ) = o₁ + i)
    (hW : W.IsDrawable) (hd₀ : (padArcs σ₀ σ₀).IsDrawable) (hd₁ : (padArcs σ₁ σ₁).IsDrawable)
    {X : Fin L → CochainComplex (Mat_ (ShiftedDotted R 4)) ℤ} (hX : ∀ p, boundedAbove (X p))
    (C : Fin 2 → BddTangleComplex R w) :
    StackClass.mk (tangleOp (isDrawable_boxedArcs hW hd₀ hd₁) (boundedAbove_boxedFill hX C)) =
      StackClass.boxAt h₁ (C 1) * (StackClass.mk (tangleOp hW hX) * StackClass.boxAt h₀ (C 0)) := by
  let Ω : ∀ (s : Fin 3) (_ : Fin (layerCount L s)),
      CochainComplex (Mat_ (ShiftedDotted R (layerHole w s))) ℤ := fun
    | ⟨0, _⟩ => fun _ => (C 1).1
    | ⟨1, _⟩ => X
    | ⟨2, _⟩ => fun _ => (C 0).1
  have hΩ : ∀ s j, boundedAbove (Ω s j) := fun
    | ⟨0, _⟩ => fun _ => (C 1).2
    | ⟨1, _⟩ => hX
    | ⟨2, _⟩ => fun _ => (C 0).2
  have hE := isDrawable_layerParts hW hd₀ hd₁
  obtain ⟨e⟩ := nonempty_boundedAboveOperation_compose (R := R) (towerArcs 3 N)
    (isDrawable_towerArcs 2) (layerParts W σ₀ σ₁) hE (layerSlots L) (layerSlots_sizes L w)
    (boxedArcs W σ₀ σ₁) (isDrawable_boxedArcs hW hd₀ hd₁)
    (fun _ => boxedArcs_pair_of_subst rfl) joined_loops
    (Or.inl rfl : StepsByOne (ComplexShape.up ℤ)) Ω hΩ (boxedFill X C) (boundedAbove_boxedFill hX C)
    fun
      | Sum.inl _ => HEq.rfl
      | Sum.inr ⟨0, _⟩ => HEq.rfl
      | Sum.inr ⟨1, _⟩ => HEq.rfl
  refine (StackClass.mk_eq_mk.2 ⟨HomotopyEquiv.ofIso e⟩).trans
    ((mk_tower 2 fun s => tangleOp (hE s) (hΩ s)).trans ?_)
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
    List.prod_cons, List.prod_cons, List.prod_nil, mul_one]
  exact congrArg₂ (· * ·) (mk_tangleOp_padArcs h₁ hσ₁ hd₁ (C 1))
    (congrArg (StackClass.mk (tangleOp hW hX) * ·) (mk_tangleOp_padArcs h₀ hσ₀ hd₀ (C 0)))

end

end FurtherNotions.CutCable
