/-
Trivalent-ambidextrous pairs by the cuts of all trivalent graphs.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.TrivalentPoints

/-!
# Trivalent-ambidextrous pairs and all trivalent graphs

The law of a trivalent-ambidextrous pair is asked for the graphs with two vertices `f` and `g`. It
holds for these if it holds for all trivalent graphs with colours in the class: the graph with the
vertices `f` and `g` is drawn with the vertex of `g` below and that of `f`, its three ends bent,
above.

## Main results

* `isTrivalentAmbidextrous_iff`: a pair is trivalent-ambidextrous if and only if the cuts of every
  trivalent graph with colours in the class give one number at all points that are joined in the
  graph.
-/

open CategoryTheory MonoidalCategory StringDiagram

universe w v u

namespace FurtherTheory

open PivotalCategoryB TensorCat GraphCut ModifiedTrace

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A part of a drawing with the first end of its upper row carried down on the left. -/
def bendFirst (x : C) (s : Bool) {r c : List (C × Bool)}
    (D : drawingRow (graphCoupons C) r ⟶ drawingRow (graphCoupons C) ((x, !s) :: c)) :
    drawingRow (graphCoupons C) ((x, s) :: r) ⟶ drawingRow (graphCoupons C) c :=
  (leftStrands [(x, s)]).map D ≫ (rightStrands c).map (capRight (graphCoupons C) x s)

/-- A trivalent part stays trivalent when an end is carried down. -/
theorem IsTrivalent.bendFirst {x : C} {s : Bool} {r c : List (C × Bool)}
    {D : drawingRow (graphCoupons C) r ⟶ drawingRow (graphCoupons C) ((x, !s) :: c)}
    (hD : IsTrivalent D) : IsTrivalent (bendFirst x s D) :=
  (hD.left [(x, s)]).comp ((highest x s).right c)

/-- A part with an end carried down has the colours of the part. -/
theorem hasColoredRow_of_bendFirst {B : ObjectProperty C} {x : C} {s : Bool}
    {r c : List (C × Bool)}
    {D : drawingRow (graphCoupons C) r ⟶ drawingRow (graphCoupons C) ((x, !s) :: c)}
    (hD : HasColoredRow B (bendFirst x s D)) : HasColoredRow B D := by
  have hx : B x → HasColoredRow B D := fun hx =>
    hasColoredRow_of_right ⟨(x, !s), List.mem_cons_self, hx⟩ D
  have hc : IsColoredRow id B c → HasColoredRow B D := fun ⟨e, he, hB⟩ =>
    hasColoredRow_of_right ⟨e, List.mem_cons_of_mem _ he, hB⟩ D
  obtain h | h := (hasColoredRow_comp _ _).1 hD
  · obtain h | h := (hasColoredRow_leftStrands [(x, s)] D).1 h
    · exact hx (isColoredRow_singleton.1 h)
    · exact h
  · obtain h | h := (hasColoredRow_rightStrands c _).1 h
    · exact hx ((hasColoredRow_turn x s).2.2.1.1 h)
    · exact hc h

/-- The ends and the pieces of a part hang together: names that are constant on each piece are the
same everywhere, and each piece has an end. -/
def IsJoined {a b : Drawings (graphCoupons C)} (d : a ⟶ b) : Prop :=
  ∀ (r s : List ((C × Bool) × Bool)) (T : List (NamedVertex id Bool ⊕ Bool)),
    HasNames (graphCoupons C) d r s T → (∀ t ∈ T, ∀ i ∈ pieceNames t, ∀ j ∈ pieceNames t, i = j) →
      ∃ i, (∀ e ∈ r ++ s, e.2 = i) ∧ ∀ t ∈ T, i ∈ pieceNames t ∧ ∀ j ∈ pieceNames t, j = i

/-- The ends of a vertex hang together. -/
theorem isJoined_vertexLayer (e : C × Bool) (a : List (C × Bool)) (φ : 𝟙_ C ⟶ rowOf (e :: a)) :
    IsJoined (vertexLayer (graphCoupons C) (e :: a) φ) := by
  intro r s T h hT
  obtain ⟨y, s', rfl, -, -⟩ := List.map_eq_cons_iff.1 h.map_eq.2
  obtain ⟨t, ht, rfl⟩ := h.exists_of_layer
  have hy : y.2 ∈ pieceNames t := ht.mem_pieceNames.2 ⟨y, by simp, rfl⟩
  have h₁ := fun j hj => hT t (List.mem_singleton_self t) j hj _ hy
  exact ⟨y.2, fun e he => h₁ _ (ht.mem_pieceNames.2 ⟨e, he, rfl⟩),
    List.forall_mem_singleton.2 ⟨hy, h₁⟩⟩

/-- A part with an end carried down hangs together. -/
theorem IsJoined.bendFirst {x : C} {s : Bool} {r c : List (C × Bool)}
    {D : drawingRow (graphCoupons C) r ⟶ drawingRow (graphCoupons C) ((x, !s) :: c)}
    (hD : IsJoined D) : IsJoined (bendFirst x s D) := by
  intro r' s' T h hT
  obtain ⟨m, T₁, T₂, h₁, h₂, rfl⟩ := h.exists_of_comp
  obtain ⟨P, r₁, m₁, hP, rfl, rfl, h₃⟩ := h₁.exists_of_leftStrands
  obtain ⟨Q, m₂, s₂, hQ, hm, rfl, h₄⟩ := h₂.exists_of_rightStrands
  obtain ⟨t, ht, rfl⟩ := h₄.exists_of_layer
  obtain ⟨y, P', rfl, -, hP'⟩ := List.map_eq_cons_iff.1 hP
  obtain ⟨y₁, m₃, rfl, -, hm₃⟩ := List.map_eq_cons_iff.1 h₄.map_eq.1
  obtain ⟨y₂, m₄, rfl, -, hm₄⟩ := List.map_eq_cons_iff.1 hm₃
  obtain rfl := List.map_eq_nil_iff.1 hP'
  obtain rfl := List.map_eq_nil_iff.1 hm₄
  obtain rfl := List.map_eq_nil_iff.1 h₄.map_eq.2
  obtain ⟨rfl, rfl⟩ := List.cons.inj hm
  obtain ⟨hT₁, hT₂⟩ := List.forall_mem_append.1 hT
  obtain ⟨i, hi, hi'⟩ := hD r₁ _ T₁ h₃ hT₁
  have hy₂ : y₂.2 = i := hi y₂ (by simp)
  have h₅ : i ∈ pieceNames t := ht.mem_pieceNames.2 ⟨y₂, by simp, hy₂⟩
  have h₆ := fun j hj => hT₂ t (List.mem_singleton_self t) j hj _ h₅
  refine ⟨i, fun e he => ?_, List.forall_mem_append.2 ⟨hi', List.forall_mem_singleton.2 ⟨h₅, h₆⟩⟩⟩
  obtain rfl | he | he : e = y ∨ e ∈ r₁ ∨ e ∈ Q := by simpa using he
  · exact h₆ _ (ht.mem_pieceNames.2 ⟨e, by simp, rfl⟩)
  · exact hi e (by simp [he])
  · exact hi e (by simp [he])

/-- Two parts that hang together and have an end in common form a connected drawing. -/
theorem IsJoined.isConnectedDrawing {e : C × Bool} {a : List (C × Bool)}
    {f : drawingRow (graphCoupons C) [] ⟶ drawingRow (graphCoupons C) (e :: a)}
    {g : drawingRow (graphCoupons C) (e :: a) ⟶ drawingRow (graphCoupons C) []}
    (hf : IsJoined f) (hg : IsJoined g) : IsConnectedDrawing (graphCoupons C) (f ≫ g) := by
  intro T h hT
  obtain ⟨m, T₁, T₂, h₁, h₂, rfl⟩ := h.exists_of_comp
  obtain ⟨hT₁, hT₂⟩ := List.forall_mem_append.1 hT
  obtain ⟨y, m, rfl, -, -⟩ := List.map_eq_cons_iff.1 h₁.map_eq.2
  obtain ⟨i, hi, hi'⟩ := hf _ _ _ h₁ hT₁
  obtain ⟨j, hj, hj'⟩ := hg _ _ _ h₂ hT₂
  obtain rfl : i = j := (hi y (by simp)).symm.trans (hj y (by simp))
  refine ⟨i, fun t ht => ?_⟩
  have := List.forall_mem_append.2 ⟨hi', hj'⟩ t ht
  exact ⟨this.2, fun h => absurd (h ▸ this.1) List.not_mem_nil⟩

variable [PivotalCategoryB C]

attribute [local instance] leftDualPairing

/-- A highest point is the evaluation of a duality between the ends of its strand. -/
theorem exists_exactPairing (x : C) (s : Bool) :
    ∃ P : ExactPairing (signedEnd id (x, !s)) (signedEnd id (x, s)),
      (denote (graphCoupons C)).map (capRight (graphCoupons C) x s) = P.evaluation := by
  cases s
  · exact ⟨inferInstanceAs (ExactPairing x (xᘁ : C)), (denote_map_turn_false x).2.2.2⟩
  · refine ⟨inferInstanceAs (ExactPairing (xᘁ : C) x), (denote_map_capRight_true x).trans ?_⟩
    exact (leftDualPairing_evaluation x).symm

omit [PivotalCategoryB C] [RightRigidCategory C] in
private theorem bend_aux {E E' R B R₁ B₁ EB : C} [P : ExactPairing E' E] (i : R₁ ≅ E ⊗ R)
    (j : B₁ ≅ E' ⊗ B) (l : EB ≅ E ⊗ B₁) (m : EB ≅ (E ⊗ E') ⊗ B) (n : B ≅ 𝟙_ C ⊗ B)
    (hn : n = (λ_ B).symm) (h : m = l ≪≫ whiskerLeftIso E j ≪≫ (α_ E E' B).symm) (w : R₁ ⟶ B)
    (D : R ⟶ B₁) (hD : D = tensorLeftHomEquiv R E' E B (i.inv ≫ w) ≫ j.inv) :
    (i.hom ≫ E ◁ D ≫ l.inv) ≫ m.hom ≫ ε_ E' E ▷ B ≫ n.inv = w := by
  subst hn h hD
  have h : E ◁ tensorLeftHomEquiv R E' E B (i.inv ≫ w) ≫ (α_ E E' B).inv ≫ ε_ E' E ▷ B ≫
      (λ_ B).hom = i.inv ≫ w := (tensorLeftHomEquiv R E' E B).symm_apply_apply (i.inv ≫ w)
  simp [h]

/-- Every morphism from a row with a first end comes from one with this end carried up. -/
theorem exists_map_bendFirst (x : C) (s : Bool) {r c : List (C × Bool)}
    (w : rowOf ((x, s) :: r) ⟶ rowOf c) : ∃ w' : rowOf r ⟶ rowOf ((x, !s) :: c),
      ∀ D : drawingRow (graphCoupons C) r ⟶ drawingRow (graphCoupons C) ((x, !s) :: c),
        (denote (graphCoupons C)).map D = w' →
          (denote (graphCoupons C)).map (bendFirst x s D) = w := by
  obtain ⟨P, hP⟩ := exists_exactPairing x s
  refine ⟨tensorLeftHomEquiv (rowOf r) (signedEnd id (x, !s)) (signedEnd id (x, s)) (rowOf c)
    ((consIso (x, s) r).inv ≫ w) ≫ (consIso (x, !s) c).inv, fun D hD => ?_⟩
  have h₁ := map_leftStrands [(x, s)] D
  rw [joinIso_singleton, joinIso_singleton] at h₁
  have h₂ := map_rightStrands c (capRight (graphCoupons C) x s)
  rw [hP] at h₂
  refine ((denote (graphCoupons C)).map_comp _ _).trans ((congrArg₂ (· ≫ ·) h₁ h₂).trans ?_)
  have h₃ := consIso_append (x, s) [(x, !s)] c
  rw [joinIso_singleton] at h₃
  have h₄ : (joinIso [(x, s), (x, !s)] c).hom ≫ (consIso (x, s) [(x, !s)]).hom ▷ rowOf c =
      (joinIso [(x, s), (x, !s)] c).hom :=
    (congrArg ((joinIso [(x, s), (x, !s)] c).hom ≫ ·) (id_whiskerRight _ _)).trans
      (Category.comp_id _)
  exact bend_aux (P := P) (consIso (x, s) r) (consIso (x, !s) c) (consIso (x, s) ((x, !s) :: c))
    (joinIso [(x, s), (x, !s)] c) (joinIso [] c) (Iso.ext (Category.id_comp _))
    (Iso.ext (h₄.symm.trans h₃)) w _ hD

/-- Every form on three ends is denoted by a part of a drawing with one vertex, of three ends. -/
theorem exists_trivalent_map_eq {V W S : C} (u : V ⊗ (W ⊗ (Sᘁ : C)) ⟶ 𝟙_ C) :
    ∃ D : drawingRow (graphCoupons C) [(V, true), (W, true), (S, false)] ⟶
        drawingRow (graphCoupons C) [],
      (denote (graphCoupons C)).map D = u ∧ IsTrivalent D ∧ IsJoined D ∧
        ∀ B : ObjectProperty C, HasColoredRow B D → B V ∨ B W ∨ B S := by
  obtain ⟨w₁, h₁⟩ := exists_map_bendFirst V true (r := [(W, true), (S, false)]) (c := []) u
  obtain ⟨w₂, h₂⟩ := exists_map_bendFirst W true (r := [(S, false)]) (c := [(V, false)]) w₁
  obtain ⟨w₃, h₃⟩ := exists_map_bendFirst S false (r := []) (c := [(W, false), (V, false)]) w₂
  refine ⟨bendFirst V true (bendFirst W true (bendFirst S false (vertexLayer (graphCoupons C)
    [(S, true), (W, false), (V, false)] w₃))), h₁ _ (h₂ _ (h₃ _ (denote_map_vertexLayer _ _))),
    (IsTrivalent.vertex _ _ _ w₃).bendFirst.bendFirst.bendFirst,
    (isJoined_vertexLayer _ _ w₃).bendFirst.bendFirst.bendFirst, fun B hB => ?_⟩
  have h := (hasColoredRow_vertexLayer _ _).1 (hasColoredRow_of_bendFirst
    (hasColoredRow_of_bendFirst (hasColoredRow_of_bendFirst hB)))
  simp only [IsColoredRow, List.mem_cons, List.not_mem_nil, or_false] at h
  aesop

section Theta

variable {V W S : C} (f : V ⊗ W ⟶ S) (g : S ⟶ V ⊗ W)

/-- The vertex `f`, as a form on the three ends of the vertex `g`. -/
def thetaForm : V ⊗ (W ⊗ (Sᘁ : C)) ⟶ 𝟙_ C :=
  (α_ V W (Sᘁ : C)).inv ≫ f ▷ (Sᘁ : C) ≫ ε_ (Sᘁ : C) S

/-- The vertex `g`, as a vector on its three ends. -/
def thetaVector : 𝟙_ C ⟶ V ⊗ (W ⊗ (Sᘁ : C)) :=
  η_ S (Sᘁ : C) ≫ g ▷ (Sᘁ : C) ≫ (α_ V W (Sᘁ : C)).hom

private theorem theta_conj : (α_ V W (Sᘁ : C)).hom ≫ (thetaForm f ≫ thetaVector g) ≫
    (α_ V W (Sᘁ : C)).inv = f ▷ (Sᘁ : C) ≫ capCupRight S ≫ g ▷ (Sᘁ : C) := by
  simp [thetaForm, thetaVector, capCupRight]

/-- The three cuts of the graph with the vertices `f` and `g`. -/
theorem ptr_theta : ptrRight (W ⊗ (Sᘁ : C)) (thetaForm f ≫ thetaVector g) = ptrRight W (f ≫ g) ∧
    ptrRight (Sᘁ : C) (ptrLeft V (thetaForm f ≫ thetaVector g)) = ptrLeft V (f ≫ g) ∧
    ptrLeft W (ptrLeft V (thetaForm f ≫ thetaVector g)) = ((g ≫ f)ᘁ : (Sᘁ : C) ⟶ (Sᘁ : C)) := by
  have h : ptrRight (Sᘁ : C) ((α_ V W (Sᘁ : C)).hom ≫ (thetaForm f ≫ thetaVector g) ≫
      (α_ V W (Sᘁ : C)).inv) = f ≫ g := by
    rw [theta_conj, ptrRight_natural, ptrRight_capCupRight, Category.id_comp]
  refine ⟨?_, ?_, ?_⟩
  · rw [ptrRight_tensor, h]
  · rw [← ptrLeft_ptrRight, h]
  · have h' : ptrLeft W (ptrLeft V (thetaForm f ≫ thetaVector g)) =
        ptrLeft (V ⊗ W) (f ▷ (Sᘁ : C) ≫ capCupRight S ≫ g ▷ (Sᘁ : C)) := by
      rw [ptrLeft_tensor, ← theta_conj]
      simp
    rw [h', ptrLeft_cyclic, Category.assoc, ← comp_whiskerRight, ptrLeft_capCupRight_whiskerRight]

end Theta

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {A : ObjectProperty C} {d : C → k}

/-- If the cuts of every connected trivalent graph with colours in `A` give one number, then they do
so for the graph with the vertices `f` and `g`. -/
theorem cut_eq_cut_of_forall_connected (hA : ∀ V, A V → IsSimple k V)
    (hA' : ∀ V, A V → IsSimple k (Vᘁ : C))
    (h : ∀ P P' : MarkedDrawing C, P.IsColouredBy A → IsTrivalent (P.lower ≫ P.upper) →
      IsConnectedDrawing (graphCoupons C) (P.lower ≫ P.upper) →
        P.lower ≫ P.upper = P'.lower ≫ P'.upper → P.cutValue k d = P'.cutValue k d)
    {V W S : C} (hV : A V) (hW : A W) (hS : A S) (f : V ⊗ W ⟶ S) (g : S ⟶ V ⊗ W) {a b c : k}
    (ha : ptrRight W (f ≫ g) = a • 𝟙 V) (hb : ptrLeft V (f ≫ g) = b • 𝟙 W)
    (hc : g ≫ f = c • 𝟙 S) : d V * a = d S * c ∧ d W * b = d S * c := by
  obtain ⟨D, hD, hD₁, hD₂, hB⟩ := exists_trivalent_map_eq (thetaForm f)
  let m : drawingRow (graphCoupons C) [] ⟶
      drawingRow (graphCoupons C) [(V, true), (W, true), (S, false)] :=
    vertexLayer (graphCoupons C) _ (thetaVector g)
  have hmD : (denote (graphCoupons C)).map D ≫ (denote (graphCoupons C)).map m =
      thetaForm f ≫ thetaVector g := congrArg₂ (· ≫ ·) hD (denote_map_vertexLayer _ _)
  let P₁ : MarkedDrawing C := ⟨[], (V, true), [(W, true), (S, false)], m, D⟩
  let P₂ : MarkedDrawing C := ⟨[(V, true)], (W, true), [(S, false)], m, D⟩
  let P₃ : MarkedDrawing C := ⟨[(V, true), (W, true)], (S, false), [], m, D⟩
  have hP : P₁.IsColouredBy A := by
    intro r' f' g' hfg e' he'
    by_contra hA'
    have hrow : HasColoredRow (fun X => ¬ A X) (m ≫ D) := ⟨r', f', g', hfg.symm, e', he', hA'⟩
    obtain h₁ | h₁ := (hasColoredRow_comp _ _).1 hrow
    · have h₂ := (hasColoredRow_vertexLayer _ _).1 h₁
      simp only [IsColoredRow, List.mem_cons, List.not_mem_nil, or_false] at h₂
      aesop
    · exact (hB _ h₁).elim (· hV) fun h₂ => h₂.elim (· hW) (· hS)
  have hlaw := fun P' => h P₁ P' hP ((IsTrivalent.vertex _ _ _ _).comp hD₁)
    ((isJoined_vertexLayer _ _ _).isConnectedDrawing hD₂)
  obtain ⟨p₁, p₂, p₃⟩ := ptr_theta f g
  obtain ⟨c₁, c₂, c₃⟩ := cutRow_three (V, true) (W, true) (S, false) (thetaForm f ≫ thetaVector g)
  have v₁ : P₁.cutValue k d = d V * a := congrArg (d V * ·) ((hA V hV).endScalar_eq
    ((cutEnd_eq_cutRow P₁).trans ((congrArg (cutRow [] _ _) hmD).trans (c₁.trans (p₁.trans ha)))))
  have v₂ : P₂.cutValue k d = d W * b := congrArg (d W * ·) ((hA W hW).endScalar_eq
    ((cutEnd_eq_cutRow P₂).trans ((congrArg (cutRow [_] _ _) hmD).trans (c₂.trans (p₂.trans hb)))))
  have v₃ : P₃.cutValue k d = d S * c := congrArg (d S * ·) ((hA' S hS).endScalar_eq
    ((cutEnd_eq_cutRow P₃).trans ((congrArg (cutRow [_, _] _ _) hmD).trans (c₃.trans (p₃.trans
      (by rw [hc]; simp [rightAdjointMate_smul]))))))
  have h₃ := (hlaw P₃ rfl).trans v₃
  exact ⟨v₁.symm.trans h₃, v₂.symm.trans ((hlaw P₂ rfl).symm.trans h₃)⟩

/-- If the cuts of every trivalent graph with colours in `A` give one number at the points that are
joined in the graph, then they do so for the graph with the vertices `f` and `g`. -/
theorem cut_eq_cut_of_forall_trivalent (hA : ∀ V, A V → IsSimple k V)
    (hA' : ∀ V, A V → IsSimple k (Vᘁ : C))
    (h : ∀ P P' : MarkedDrawing C, P.IsColouredBy A → IsTrivalent (P.lower ≫ P.upper) →
      Relation.EqvGen IsNextPoint P P' → P.cutValue k d = P'.cutValue k d)
    {V W S : C} (hV : A V) (hW : A W) (hS : A S) (f : V ⊗ W ⟶ S) (g : S ⟶ V ⊗ W) {a b c : k}
    (ha : ptrRight W (f ≫ g) = a • 𝟙 V) (hb : ptrLeft V (f ≫ g) = b • 𝟙 W)
    (hc : g ≫ f = c • 𝟙 S) : d V * a = d S * c ∧ d W * b = d S * c :=
  cut_eq_cut_of_forall_connected hA hA' (fun P P' hP ht hc hD =>
    h P P' hP ht (eqvGen_isNextPoint_of_isConnectedDrawing hD hc ht)) hV hW hS f g ha hb hc

/-- A pair is trivalent-ambidextrous if and only if its objects are simple, it is closed under
duals, the function is invariant under duals and isomorphisms, and the cuts of every trivalent graph
with colours in the class give one number at all points that are joined in the graph. -/
theorem isTrivalentAmbidextrous_iff : IsTrivalentAmbidextrous k A d ↔
    (∀ V, A V → IsSimple k V) ∧ (∀ V, A V → A (Vᘁ : C)) ∧ (∀ V, A V → d (Vᘁ : C) = d V) ∧
      (∀ V W, A V → A W → (V ≅ W) → d V = d W) ∧
      ∀ P P' : MarkedDrawing C, P.IsColouredBy A → IsTrivalent (P.lower ≫ P.upper) →
        Relation.EqvGen IsNextPoint P P' → P.cutValue k d = P'.cutValue k d := by
  refine ⟨fun h => ⟨h.isSimple, h.rightDual_mem, h.apply_rightDual, h.apply_eq_of_iso,
    fun P P' hP _ hPP' => h.cutValue_eq hP hPP'⟩, fun ⟨h₁, h₂, h₃, h₄, h₅⟩ => ⟨h₁, h₂, h₃, h₄,
    fun V W S hV hW hS f g a b c ha hb hc => ?_⟩⟩
  rw [partialTracePlus_eq_ptrRight] at ha
  rw [partialTraceMinus_eq_ptrLeft] at hb
  exact cut_eq_cut_of_forall_trivalent h₁ (fun V hV => h₁ _ (h₂ V hV)) h₅ hV hW hS f g ha hb hc

end FurtherTheory
