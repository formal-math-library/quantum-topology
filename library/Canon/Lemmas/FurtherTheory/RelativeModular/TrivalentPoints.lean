/-
The points of a connected trivalent drawing.
-/
import Canon.Lemmas.FurtherTheory.ModifiedSixJ.GraphParts
import Canon.Lemmas.FurtherTheory.RelativeModular.TrivalentDrawing
import Canon.Lemmas.FurtherTheory.RelativeModular.TrivalentPart
import Canon.Lemmas.PlaneMaps.ConnectedPicture

/-!
# The points of a connected trivalent drawing

In a connected drawing whose vertices have three ends any two points are joined along strands and
through vertices. The points of a drawing name its strands by the classes of joined points, and in
a connected drawing there is only one name.

## Main results

* `FurtherTheory.eqvGen_isNextPoint_of_isConnectedDrawing`
-/

open CategoryTheory MonoidalCategory StringDiagram

universe v u

namespace FurtherTheory

open PivotalCategoryB GraphCut

/-- An entry of two lists, one after the other. -/
private theorem exists_of_append_eq {X : Type*} {P Y R₀ R₁ : List X} {x : X}
    (h : P ++ Y = R₀ ++ x :: R₁) : (∃ P₁, P = R₀ ++ x :: P₁ ∧ R₁ = P₁ ++ Y) ∨
      ∃ Y₀, R₀ = P ++ Y₀ ∧ Y = Y₀ ++ x :: R₁ := by
  obtain ⟨Y₀, h₁, h₂⟩ | ⟨_ | ⟨y, P₁⟩, h₁, h₂⟩ := List.append_eq_append_iff.1 h
  · exact .inr ⟨Y₀, h₁, h₂⟩
  · exact .inr ⟨[], by simpa using h₁.symm, by simpa using h₂.symm⟩
  · obtain ⟨rfl, h₃⟩ := List.cons.inj h₂
    exact .inl ⟨P₁, h₁, h₃⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

section Layer

/-- The drawing `f ≫ g` marked at a strand of the row between its two parts. -/
theorem markAt_rfl {b a : List (C × Bool)} {e : C × Bool}
    (f : drawingRow (graphCoupons C) [] ⟶ drawingRow (graphCoupons C) (b ++ e :: a))
    (g : drawingRow (graphCoupons C) (b ++ e :: a) ⟶ drawingRow (graphCoupons C) []) :
    markAt rfl f g = ⟨b, e, a, f, g⟩ := by
  simp [markAt]

/-- A piece between strands is one layer. -/
theorem among_drawingLayer (p q : List (C × Bool)) (x : DrawingPiece (id : C → C) Empty) :
    (leftStrands p).map ((rightStrands q).map (drawingLayer (graphCoupons C) [] x []
      (pieceDom (graphCoupons C) x) (pieceCod (graphCoupons C) x) (List.append_nil _)
        (List.append_nil _))) =
      drawingLayer (graphCoupons C) p x q (p ++ (pieceDom (graphCoupons C) x ++ q))
        (p ++ (pieceCod (graphCoupons C) x ++ q)) rfl rfl := by
  let l := leftStrandsHom p (rightStrandsHom q
    (⟨([], x, []), List.append_nil _, List.append_nil _⟩ :
      (show Rows (pieceDom (graphCoupons C)) (pieceCod (graphCoupons C)) from
        pieceDom (graphCoupons C) x) ⟶ pieceCod (graphCoupons C) x))
  exact (drawingLayer_eq (graphCoupons C) (List.append_nil p) (List.nil_append q) rfl rfl l.2.1
    l.2.2).trans ((Category.id_comp _).trans (Category.comp_id _))

variable {p q r r' : List (C × Bool)} {x : DrawingPiece (id : C → C) Empty}
  (hr : p ++ (pieceDom (graphCoupons C) x ++ q) = r)
  (hr' : p ++ (pieceCod (graphCoupons C) x ++ q) = r')
  (f : drawingRow (graphCoupons C) [] ⟶ drawingRow (graphCoupons C) r)
  (g : drawingRow (graphCoupons C) r' ⟶ drawingRow (graphCoupons C) [])

/-- A strand on the left of a piece. -/
theorem isNextPoint_before {b p₁ a a' : List (C × Bool)} {e : C × Bool}
    (hp : p = b ++ e :: p₁) (h : r = b ++ e :: a) (h' : r' = b ++ e :: a') :
    IsNextPoint (markAt h f (drawingLayer (graphCoupons C) p x q r r' hr hr' ≫ g))
      (markAt h' (f ≫ drawingLayer (graphCoupons C) p x q r r' hr hr') g) := by
  subst h h' hp
  obtain rfl : p₁ ++ (pieceDom (graphCoupons C) x ++ q) = a := by simpa using hr
  obtain rfl : p₁ ++ (pieceCod (graphCoupons C) x ++ q) = a' := by simpa using hr'
  rw [markAt_rfl, markAt_rfl]
  exact IsNextPoint.right (drawingLayer (graphCoupons C) p₁ x q _ _ rfl rfl) f g

/-- A strand on the right of a piece. -/
theorem isNextPoint_after {b b' q₀ a : List (C × Bool)} {e : C × Bool}
    (hq : q = q₀ ++ e :: a) (h : r = b ++ e :: a) (h' : r' = b' ++ e :: a) :
    IsNextPoint (markAt h f (drawingLayer (graphCoupons C) p x q r r' hr hr' ≫ g))
      (markAt h' (f ≫ drawingLayer (graphCoupons C) p x q r r' hr hr') g) := by
  subst h h' hq
  obtain rfl : p ++ (pieceDom (graphCoupons C) x ++ q₀) = b :=
    List.append_cancel_right (bs := e :: a) (by simpa using hr)
  obtain rfl : p ++ (pieceCod (graphCoupons C) x ++ q₀) = b' :=
    List.append_cancel_right (bs := e :: a) (by simpa using hr')
  rw [markAt_rfl, markAt_rfl]
  exact IsNextPoint.left (drawingLayer (graphCoupons C) p x q₀ _ _ rfl rfl) f g

variable {hr hr' f g} in
/-- The points at the ends of a piece are joined. -/
theorem exists_quot_mk_eq (hx : ∀ v, x = .inl v → v.1.length = 3) :
    ∃ n : Quot (IsNextPoint (C := C)),
      (∀ b e a, pieceDom (graphCoupons C) x = b ++ e :: a → ∀ b' a' (h : r = b' ++ e :: a'),
        b' = p ++ b → Quot.mk IsNextPoint
          (markAt h f (drawingLayer (graphCoupons C) p x q r r' hr hr' ≫ g)) = n) ∧
      ∀ b e a, pieceCod (graphCoupons C) x = b ++ e :: a → ∀ b' a' (h : r' = b' ++ e :: a'),
        b' = p ++ b → Quot.mk IsNextPoint
          (markAt h (f ≫ drawingLayer (graphCoupons C) p x q r r' hr hr') g) = n := by
  subst hr hr'
  have key : ∀ {c b a b' a' : List (C × Bool)} {e : C × Bool}, c = b ++ e :: a →
      p ++ (c ++ q) = b' ++ e :: a' → b' = p ++ b → a' = a ++ q := fun h h' h'' => by
    subst h h''
    simpa using h'.symm
  rw [← among_drawingLayer]
  obtain ⟨a, φ⟩ | ⟨y, i, _ | _⟩ | e := x
  · obtain ⟨x, y, z, rfl⟩ := List.length_eq_three.1 (hx _ rfl)
    refine ⟨Quot.mk _ (markAt (among_eq (b := []) rfl) (f ≫ (leftStrands p).map
      ((rightStrands q).map (vertexLayer (graphCoupons C) [x, y, z] φ))) g), fun b e a h => by
        simp [pieceDom] at h, fun b e a h b' a' h' hb => ?_⟩
    obtain rfl := key h h' hb
    subst hb
    exact (Quot.sound (IsNextPoint.vertex φ f g (b := []) rfl h)).symm
  · refine ⟨Quot.mk _ (markAt (among_eq (b := []) rfl) (f ≫ (leftStrands p).map
      ((rightStrands q).map (cupRight (graphCoupons C) y i))) g), fun b e a h => by
        simp [pieceDom] at h, fun b e a h b' a' h' hb => ?_⟩
    obtain rfl := key h h' hb
    subst hb
    rcases b with _ | ⟨_, _ | ⟨_, b⟩⟩
    · cases h
      rfl
    · cases h
      exact (Quot.sound (IsNextPoint.lowest y i f g)).symm
    · simp [pieceCod] at h
  · refine ⟨Quot.mk _ (markAt (among_eq (b := []) rfl) f ((leftStrands p).map
      ((rightStrands q).map (capRight (graphCoupons C) y i)) ≫ g)),
        fun b e a h b' a' h' hb => ?_, fun b e a h => by simp [pieceCod] at h⟩
    obtain rfl := key h h' hb
    subst hb
    rcases b with _ | ⟨_, _ | ⟨_, b⟩⟩
    · cases h
      rfl
    · cases h
      exact (Quot.sound (IsNextPoint.highest y i f g)).symm
    · simp [pieceDom] at h
  · exact e.elim

/-- The ends of a row are named by the points of the drawing `f ≫ g` at them, up to points that are
joined. -/
def HasPointNames {r : List (C × Bool)} (R : List ((C × Bool) × Quot (IsNextPoint (C := C))))
    (f : drawingRow (graphCoupons C) [] ⟶ drawingRow (graphCoupons C) r)
    (g : drawingRow (graphCoupons C) r ⟶ drawingRow (graphCoupons C) []) : Prop :=
  ∀ b y a, R = b ++ y :: a → ∀ h : r = b.map _root_.Prod.fst ++ y.1 :: a.map _root_.Prod.fst,
    y.2 = Quot.mk IsNextPoint (markAt h f g)

variable {hr hr' f g} in
/-- The names of the points below a piece give those above it. -/
theorem HasPointNames.exists_of_layer {R : List ((C × Bool) × Quot (IsNextPoint (C := C)))}
    (h : HasPointNames R f (drawingLayer (graphCoupons C) p x q r r' hr hr' ≫ g))
    (hR : R.map _root_.Prod.fst = r) (hx : ∀ v, x = .inl v → v.1.length = 3) :
    ∃ P M N Q t, R = P ++ (M ++ Q) ∧ P.map _root_.Prod.fst = p ∧ PieceHasNames Empty x M N t ∧
      Q.map _root_.Prod.fst = q ∧ (∀ i ∈ pieceNames t, ∀ j ∈ pieceNames t, i = j) ∧
      (∀ y ∈ N, y.2 ∈ pieceNames t) ∧ HasPointNames (P ++ (N ++ Q))
        (f ≫ drawingLayer (graphCoupons C) p x q r r' hr hr') g := by
  obtain ⟨n, hn, hn'⟩ := exists_quot_mk_eq (hr := hr) (hr' := hr') (f := f) (g := g) hx
  obtain ⟨t, ht, htx⟩ := exists_pieceHasNames_colour (K := graphCoupons C) (fun _ => n) x
  obtain ⟨P, R', rfl, rfl, hR'⟩ := List.map_eq_append_iff.1 (hR.trans hr.symm)
  obtain ⟨M, Q, rfl, hM, rfl⟩ := List.map_eq_append_iff.1 hR'
  have hM' : (pieceDom (graphCoupons C) x).map (fun a => (a, n)) = M := by
    rw [← hM, List.map_map]
    refine (List.map_congr_left fun y hy => ?_).trans (List.map_id M)
    obtain ⟨b, a, rfl⟩ := List.append_of_mem hy
    exact _root_.Prod.ext rfl ((h (P ++ b) y (a ++ Q) (by simp) (hR.symm.trans (by simp))).trans
      (hn _ _ _ (hM.symm.trans List.map_append) _ _ _ List.map_append)).symm
  rw [hM'] at ht
  have hN : ∀ m : List (C × Bool), ∀ y ∈ m.map fun a => (a, n), y.2 = n := fun m y hy => by
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hy
    rfl
  have htn : ∀ i ∈ pieceNames t, i = n := fun i hi => ht.eq_of_forall (hM' ▸ hN _) (hN _) hi
  refine ⟨P, M, _, Q, t, rfl, rfl, ht, rfl, fun i hi j hj => (htn i hi).trans (htn j hj).symm,
    fun y hy => ?_, fun b y a hy h' => ?_⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
    exact htx e he
  obtain ⟨P₁, rfl, rfl⟩ | ⟨N₀, rfl, hy₁⟩ := exists_of_append_eq hy
  · have h₁ : r = b.map _root_.Prod.fst ++ y.1 :: (P₁ ++ (M ++ Q)).map _root_.Prod.fst :=
      hR.symm.trans (by simp)
    exact (h b y _ (by simp) h₁).trans (Quot.sound (isNextPoint_before hr hr' f g
      (p₁ := P₁.map _root_.Prod.fst) (by simp) h₁ h'))
  obtain ⟨N₁, hy₂, rfl⟩ | ⟨Q₀, rfl, rfl⟩ := exists_of_append_eq hy₁
  · refine (hN (pieceCod (graphCoupons C) x) y (hy₂ ▸ by simp)).trans
      (hn' (N₀.map _root_.Prod.fst) y.1 (N₁.map _root_.Prod.fst) ?_ _ _ h' List.map_append).symm
    simpa [Function.comp_def] using congrArg (List.map _root_.Prod.fst) hy₂
  · have h₁ : r = (P ++ (M ++ Q₀)).map _root_.Prod.fst ++ y.1 :: a.map _root_.Prod.fst :=
      hR.symm.trans (by simp)
    exact (h _ y a (by simp) h₁).trans (Quot.sound (isNextPoint_after hr hr' f g
      (q₀ := Q₀.map _root_.Prod.fst) (by simp) h₁ h'))

end Layer

/-- The names of the points below a trivalent part give those above it. -/
theorem HasPointNames.exists_of_comp {r : List (C × Bool)}
    (f : drawingRow (graphCoupons C) [] ⟶ drawingRow (graphCoupons C) r)
    {R : List ((C × Bool) × Quot (IsNextPoint (C := C)))} (hR : R.map _root_.Prod.fst = r) :
    ∀ {r' : Drawings (graphCoupons C)} (m : drawingRow (graphCoupons C) r ⟶ r')
      (g : r' ⟶ drawingRow (graphCoupons C) []),
      IsTrivalent m → HasPointNames R f (m ≫ g) →
        ∃ R' T, HasNames (graphCoupons C) m R R' T ∧ HasPointNames R' (f ≫ m) g ∧
          (∀ t ∈ T, ∀ i ∈ pieceNames t, ∀ j ∈ pieceNames t, i = j) ∧
            ∀ y ∈ R', y ∈ R ∨ ∃ t ∈ T, y.2 ∈ pieceNames t
  | _, .nil, g, _, h => by
    refine ⟨R, [], .id_of_eq hR, ?_, by simp, fun y hy => .inl hy⟩
    exact (congrArg (HasPointNames R f) (Category.id_comp g)).mp h
  | r', .cons (b := r₀) m ⟨(p, x, q), hr, hr'⟩, g, H, h => by
    obtain ⟨Hm, hx⟩ := isTrivalent_cons.1 H
    obtain ⟨R', T, hT, h₁, h₂, h₃⟩ := HasPointNames.exists_of_comp f hR m
      (drawingLayer (graphCoupons C) p x q r₀ r' hr hr' ≫ g) Hm
      ((congrArg (HasPointNames R f) (Category.assoc m _ g)).mp h)
    obtain ⟨P, M, N, Q, t, rfl, hP, ht, hQ, h₄, h₅, h₆⟩ := h₁.exists_of_layer hT.map_eq.2 hx
    refine ⟨P ++ (N ++ Q), T ++ [t], hT.cons hP ht hQ,
      (congrArg (HasPointNames _ · g) (Category.assoc f m _)).mp h₆, ?_, ?_⟩
    · exact List.forall_mem_append.2 ⟨h₂, List.forall_mem_singleton.2 h₄⟩
    · have h₇ : ∀ y ∈ P ++ (M ++ Q), y ∈ R ∨ ∃ t' ∈ T ++ [t], y.2 ∈ pieceNames t' := fun y hy =>
        (h₃ y hy).imp id fun ⟨t', ht', h⟩ => ⟨t', List.mem_append_left _ ht', h⟩
      intro y hy
      obtain hy | hy | hy : y ∈ P ∨ y ∈ N ∨ y ∈ Q := by simpa using hy
      · exact h₇ y (by simp [hy])
      · exact .inr ⟨t, by simp, h₅ y hy⟩
      · exact h₇ y (by simp [hy])

/-- The name of a point. -/
theorem HasPointNames.exists_mem {P : MarkedDrawing C}
    {R : List ((C × Bool) × Quot (IsNextPoint (C := C)))} (h : HasPointNames R P.lower P.upper)
    (hR : R.map _root_.Prod.fst = P.before ++ P.edge :: P.after) :
    ∃ y ∈ R, y.2 = Quot.mk IsNextPoint P := by
  obtain ⟨b, e, a, f, g⟩ := P
  obtain ⟨b, R, rfl, rfl, hR⟩ := List.map_eq_append_iff.1 hR
  obtain ⟨y, a, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 hR
  exact ⟨y, by simp, (h b y a rfl rfl).trans (congrArg _ (markAt_rfl f g))⟩

/-- The names of the points in an empty row. -/
theorem hasPointNames_nil (f g : drawingRow (graphCoupons C) [] ⟶ drawingRow (graphCoupons C) []) :
    HasPointNames [] f g :=
  fun b y a h => by simp at h

private theorem quot_mk_eq_of_comp {P P' : MarkedDrawing C}
    (hc : IsConnectedDrawing (graphCoupons C) (P.lower ≫ P.upper))
    (ht : IsTrivalent (P.lower ≫ P.upper))
    (m : drawingRow (graphCoupons C) (P.before ++ P.edge :: P.after) ⟶
      drawingRow (graphCoupons C) (P'.before ++ P'.edge :: P'.after))
    (h₁ : P'.lower = P.lower ≫ m) (h₂ : P.upper = m ≫ P'.upper) :
    Quot.mk IsNextPoint P = Quot.mk IsNextPoint P' := by
  classical
  obtain ⟨ht₁, ht₂⟩ := isTrivalent_comp.1 ht
  obtain ⟨ht₂, ht₃⟩ := isTrivalent_comp.1 (h₂ ▸ ht₂)
  obtain ⟨R₁, T₁, hT₁, hR₁, hc₁, hm₁⟩ :=
    (hasPointNames_nil _ _).exists_of_comp (𝟙 _) rfl P.lower P.upper ht₁
  replace hR₁ := (congrArg (HasPointNames R₁ · P.upper) (Category.id_comp P.lower)).mp hR₁
  obtain ⟨R₂, T₂, hT₂, hR₂, hc₂, hm₂⟩ := HasPointNames.exists_of_comp P.lower hT₁.map_eq.2 m
    P'.upper ht₂ ((congrArg (HasPointNames R₁ P.lower) h₂).mp hR₁)
  replace hR₂ := (congrArg (HasPointNames R₂ · P'.upper) h₁.symm).mp hR₂
  obtain ⟨R₃, T₃, hT₃, -, hc₃, -⟩ := HasPointNames.exists_of_comp P'.lower hT₂.map_eq.2 P'.upper
    (𝟙 _) ht₃ ((congrArg (HasPointNames R₂ P'.lower) (Category.comp_id P'.upper).symm).mp hR₂)
  obtain rfl := List.map_eq_nil_iff.1 hT₃.map_eq.2
  have hT := hT₁.comp (hT₂.comp hT₃)
  rw [← h₂] at hT
  let c : Quot (IsNextPoint (C := C)) → Bool := fun n => decide (n = Quot.mk IsNextPoint P)
  have hconst := List.forall_mem_append.2 ⟨hc₁, List.forall_mem_append.2 ⟨hc₂, hc₃⟩⟩
  obtain ⟨i, hi⟩ := hc _ (hT.rename c) (List.forall_mem_map.2 fun t ht => by
    simpa [pieceNames_renamePiece] using fun i hi j hj => congrArg c (hconst t ht i hi j hj))
  have key : ∀ n, (∃ t ∈ T₁ ++ (T₂ ++ T₃), n ∈ pieceNames t) → c n = i := fun n ⟨t, ht, hn⟩ =>
    (hi _ (List.mem_map_of_mem ht)).1 _ (pieceNames_renamePiece c t ▸ List.mem_map_of_mem hn)
  have h₃ : ∀ y ∈ R₁, ∃ t ∈ T₁ ++ (T₂ ++ T₃), y.2 ∈ pieceNames t := fun y hy =>
    let ⟨t, ht, h⟩ := (hm₁ y hy).resolve_left List.not_mem_nil
    ⟨t, by simp [ht], h⟩
  obtain ⟨y, hy, e⟩ := hR₁.exists_mem hT₁.map_eq.2
  obtain ⟨y', hy', e'⟩ := hR₂.exists_mem hT₂.map_eq.2
  have h₄ : ∃ t ∈ T₁ ++ (T₂ ++ T₃), y'.2 ∈ pieceNames t := (hm₂ y' hy').elim (h₃ y')
    fun ⟨t, ht, h⟩ => ⟨t, by simp [ht], h⟩
  exact (of_decide_eq_true ((key _ (e' ▸ h₄)).trans ((key _ (e ▸ h₃ y hy)).symm.trans
    (decide_eq_true rfl)))).symm

/-- **Any two points of a connected trivalent drawing are joined.** -/
theorem eqvGen_isNextPoint_of_isConnectedDrawing {P P' : MarkedDrawing C}
    (h : P.lower ≫ P.upper = P'.lower ≫ P'.upper)
    (hc : IsConnectedDrawing (graphCoupons C) (P.lower ≫ P.upper))
    (ht : IsTrivalent (P.lower ≫ P.upper)) : Relation.EqvGen IsNextPoint P P' := by
  obtain ⟨m, h₁, h₂⟩ | ⟨m, h₁, h₂⟩ := Paths.comp_eq_comp _ _ _ _ h
  · exact Quot.eqvGen_exact (quot_mk_eq_of_comp hc ht m h₁ h₂)
  · exact Quot.eqvGen_exact (quot_mk_eq_of_comp (h ▸ hc) (h ▸ ht) m h₁ h₂).symm

end FurtherTheory
