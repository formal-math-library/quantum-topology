/-
The map of a dot on a strand of a tower is a dot at a place of its word.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.DottedStacks
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.TowerWord
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.WordStrands

/-!
# Dots of towers in their words

Two towers that differ in the quantum shift of one straight stage have the same word.  The map of a
dot on a strand of this stage is the dot at the place of this strand in the word.

## Main definitions

* `FoamCat.IsWordDot`: maps of towers that are a dot of their common word.

## Main results

* `FoamCat.IsDotMap.exists_addsSpots`: maps of dots.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k] {n a b c : ℕ}

section Dots

variable {h h' H q q' Q r r' R : ℤ}

/-- Stacks of chain maps to shifted complexes add the dots of both factors. -/
theorem AddsSpots.stackHom {X X' Z : TangleKom k (b + c)} {Y Y' W : TangleKom k (a + b)}
    {A : SpotDot Z} {B : SpotDot W} {f : X.1 ⟶ X'.1} {g : Y.1 ⟶ Y'.1} {e : X.1 ≅ (Z.shift h q).1}
    {e' : X'.1 ≅ (Z.shift h r).1} {σ : Y.1 ≅ (W.shift h' q').1} {σ' : Y'.1 ≅ (W.shift h' r').1}
    (he : AddsSpots A e.hom (f ≫ e'.hom)) (hσ : AddsSpots B σ.hom (g ≫ σ'.hom)) (eh : h + h' = H)
    (eq : q + q' = Q) (er : r + r' = R) :
    AddsSpots (A.stack B) (stackMapIso e σ ≪≫ splitShiftIso Z W eh eq).hom
      (FoamCat.stackHom f g ≫ (stackMapIso e' σ' ≪≫ splitShiftIso Z W eh er).hom) := by
  have h₁ := he.stack hσ eh eq er
  rwa [← stackHom_comp, ← stackMapIso_hom, ← stackMapIso_hom, Category.assoc] at h₁

variable {b' c' : ℕ} {X : TangleKom k (b + c)} {Z : TangleKom k (b + b')}
  {Y Y' W : TangleKom k (a + b)}

theorem AddsSpots.stackAboveHom {X' : TangleKom k (b + c')} {hc : c = b'} {hc' : c' = b'}
    {p : c' = c} {A : SpotDot Z}
    {f : X.1 ⟶ (castTop p X').1} {e : (castTop hc X).1 ≅ (Z.shift h q).1}
    {e' : (castTop hc' X').1 ≅ (Z.shift h r).1}
    (he : AddsSpots A e.hom (castTopMap hc hc' p f ≫ e'.hom)) (σ : Y.1 ≅ (W.shift h' q').1)
    (eh : h + h' = H) (eq : q + q' = Q) (er : r + q' = R) :
    AddsSpots (A.stack (noDot W)) (stackShiftIso hc eh eq e σ).hom
      (castTopMap hc hc' p (FoamCat.stackAboveHom Y p f) ≫ (stackShiftIso hc' eh er e' σ).hom) := by
  subst hc hc'
  have h₀ : AddsSpots (noDot W) σ.hom (𝟙 _ ≫ σ.hom) := by
    rw [Category.id_comp]
    exact AddsSpots.refl σ.hom
  exact AddsSpots.stackHom he h₀ eh eq er

theorem AddsSpots.stackBelowHom {hc : c = b'} {p : c = c} {A : SpotDot W} {g : Y.1 ⟶ Y'.1}
    {σ : Y.1 ≅ (W.shift h' q').1} {σ' : Y'.1 ≅ (W.shift h' r').1}
    (hσ : AddsSpots A σ.hom (g ≫ σ'.hom)) {e : (castTop hc X).1 ≅ (Z.shift h q).1}
    {e' : (castTop hc X).1 ≅ (Z.shift h r).1} (he : AddsSpots (noDot Z) e.hom e'.hom)
    (eh : h + h' = H) (eq : q + q' = Q) (er : r + r' = R) :
    AddsSpots ((noDot Z).stack A) (stackShiftIso hc eh eq e σ).hom
      (castTopMap hc hc p (FoamCat.stackHom (𝟙 X.1) g) ≫ (stackShiftIso hc eh er e' σ').hom) := by
  subst hc
  have h₀ : AddsSpots (noDot Z) e.hom (𝟙 _ ≫ e'.hom) := by
    rw [Category.id_comp]
    exact he
  exact AddsSpots.stackHom h₀ hσ eh eq er

end Dots

theorem oneSummandHom_comp_apply {C : Type*} [Category C] [Preadditive C] {c : ComplexShape ℤ}
    (r : ℤ) {X Y : C} (f : X ⟶ Y) {L : HomologicalComplex (Mat_ C) c}
    (g : BarNatan.oneSummand c r Y ⟶ L) (i : ℤ) (y : PLift (i = r)) (z : (L.X i).ι) :
    (oneSummandHom r f ≫ g).f i y z = f ≫ g.f i y z :=
  (Mat_.comp_apply ((oneSummandHom r f).f i) (g.f i) y z).trans
    (Fintype.sum_subsingleton (fun w : PLift (i = r) => f ≫ g.f i w z) y)

/-- The identification of a straight stage has no dots. -/
theorem forget_stageWordIso (α q i : ℤ) (y : ((TowerStage.toKom (k := k) n (α, q, [])).1.X i).ι)
    (z : (((wordComplex k n []).shift α q).1.X i).ι) :
    (ShiftedDotted.forget k (n + n)).map
      (X := ShiftedDotted.of k (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n)) q)
      (Y := (ShiftedDotted.shiftBy k (n + n) q).obj
        (ShiftedDotted.of k (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n)) 0))
      ((stageWordIso n (α, q, [])).hom.f i y z) =
      𝟙 (Cob3Dotl.of k (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n))) := by
  have e : ShiftedDotted.of k (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n)) q =
    (ShiftedDotted.shiftBy k (n + n) q).obj
        (ShiftedDotted.of k (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n)) 0) :=
    ShiftedDotted.eq_of_obj_eq rfl (zero_add q).symm
  exact (congrArg (ShiftedDotted.forget k (n + n)).map
    (BarNatan.matIsoOfEquiv_hom_apply _ _ y)).trans
      (eqToHom_map (ShiftedDotted.forget k (n + n)) e)

/-- The dot on a strand of a straight stage is the dot at its place in the empty word. -/
theorem addsSpots_strandDot (α q : ℤ) {x : ℕ} (hx : x < n) :
    AddsSpots (wordDot k n [] 0 x) (stageWordIso n (α, q, [])).hom
      (oneSummandHom α (strandDot k n ⟨x, hx⟩ q) ≫ (stageWordIso n (α, q + 2, [])).hom) := by
  intro i y z
  have e : wordDot k n [] 0 x (i - α) z = dotAt _ (Sum.inl (Fin.castAdd n ⟨x, hx⟩)) := by
    simp only [wordDot, dif_pos hx]
    rfl
  have e₁ := oneSummandHom_comp_apply α (strandDot k n ⟨x, hx⟩ q)
    (stageWordIso n (α, q + 2, [])).hom i y z
  refine (congrArg (ShiftedDotted.forget k (n + n)).map e₁).trans ?_
  refine (Functor.map_comp _ _ _).trans
    ((congrArg (_ ≫ ·) (forget_stageWordIso α (q + 2) i y z)).trans ?_)
  refine Eq.trans ?_ (congrArg (· ≫ _) (forget_stageWordIso α q i y z)).symm
  refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  exact congrArg (Cob3Dotl.homMk k) e.symm

/-- The map of towers is the dot at the place `x` of the level `l` of their common word. -/
def IsWordDot {T T' : List TowerStage} (h : T ≠ []) (h' : T' ≠ [])
    {p : towerAfter n T' = towerAfter n T}
    (f : (towerComplex k n T).1 ⟶ (castTop p (towerComplex k n T')).1) (l x : ℕ) : Prop :=
  ∀ ⦃b : ℕ⦄ (hT : towerAfter n T = b) (hT' : towerAfter n T' = b) ⦃W : List PlanarPiece⦄
    (hW : stagesWord T = W) (hW' : stagesWord T' = W) (hb : wordAfter n W = b) ⦃H : ℤ⦄
    (hH : stagesHShift T = H) (hH' : stagesHShift T' = H) ⦃Q R : ℤ⦄ (hQ : stagesQShift T = Q)
    (hR : stagesQShift T' = R), AddsSpots ((wordDot k n W l x).castTop hb)
      (towerWordIso h hT hW hb hH hQ).hom
      (castTopMap hT hT' p f ≫ (towerWordIso h' hT' hW' hb hH' hR).hom)

theorem IsWordDot.cons {s t t' : TowerStage} {S S' : List TowerStage}
    {p : towerAfter (wordAfter n s.word) (t' :: S') = towerAfter (wordAfter n s.word) (t :: S)}
    {f : (towerComplex k (wordAfter n s.word) (t :: S)).1 ⟶
      (castTop p (towerComplex k (wordAfter n s.word) (t' :: S'))).1} {l x : ℕ}
    (hf : IsWordDot (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) f l x) :
    IsWordDot (n := n) (T := s :: t :: S) (T' := s :: t' :: S') (List.cons_ne_nil _ _)
      (List.cons_ne_nil _ _) (p := p) (stackAboveHom (s.toKom k n) p f) (l + s.word.length) x := by
  intro b hT hT' W hW hW' hb H hH hH' Q R hQ hR
  have h₁ := (hf hT hT' (W := W.drop s.word.length)
    (List.append_cancel_left (hW.trans (eq_append_drop_of_stagesWord hW)))
    (List.append_cancel_left (hW'.trans (eq_append_drop_of_stagesWord hW')))
    (by rw [← wordAfter_append, ← eq_append_drop_of_stagesWord hW]; exact hb)
    (eq_sub_of_add_eq' hH) (eq_sub_of_add_eq' hH') (eq_sub_of_add_eq' hQ)
    (eq_sub_of_add_eq' hR)).stackAboveHom (stageWordIso n s) (sub_add_cancel _ _)
    (sub_add_cancel _ _) (sub_add_cancel _ _)
  have h₂ := keeps_wordCutIso_upper (k := k) (eq_append_drop_of_stagesWord hW) hb
    (by rw [← wordAfter_append, ← eq_append_drop_of_stagesWord hW]; exact hb) (.inr (l, x))
  exact (congrArg (AddsSpots _ _) (Category.assoc _ _ _)).mp (h₁.comp_shiftHom h₂)

theorem addsSpots_towerWordIso {T : List TowerStage} (h : T ≠ []) (hT : towerAfter n T = b)
    {W : List PlanarPiece} (hW : stagesWord T = W) (hb : wordAfter n W = b) {H : ℤ}
    (hH : stagesHShift T = H) {Q R : ℤ} (hQ : stagesQShift T = Q) (hR : stagesQShift T = R) :
    AddsSpots (noDot _) (towerWordIso (k := k) h hT hW hb hH hQ).hom
      (towerWordIso h hT hW hb hH hR).hom := by
  obtain rfl : Q = R := hQ.symm.trans hR
  exact AddsSpots.refl _

theorem isWordDot_strandDot (α q : ℤ) {x : ℕ} (hx : x < n) : ∀ (post : List TowerStage)
    (h : towerAfter n ((α, q + 2, []) :: post) = towerAfter n ((α, q, []) :: post)),
    IsWordDot (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
      (stageBelowHom (x := (α, q, [])) (x' := (α, q + 2, [])) rfl
        (oneSummandHom α (strandDot k n ⟨x, hx⟩ q)) post h) 0 x
  | [], _ => by
    intro b hT hT' W hW hW' hb H hH hH' Q R hQ hR
    obtain rfl : [] = W := hW
    obtain rfl : α = H := (add_zero _).symm.trans hH
    obtain rfl : q = Q := (add_zero _).symm.trans hQ
    obtain rfl : q + 2 = R := (add_zero _).symm.trans hR
    subst hT
    exact addsSpots_strandDot α q hx
  | w :: S, _ => by
    intro b hT hT' W hW hW' hb H hH hH' Q R hQ hR
    have h₁ := AddsSpots.stackBelowHom (a := n) (b := n) (b' := b) (hc := hT) (p := rfl)
      (X := towerComplex k n (w :: S))
      (Y := TowerStage.toKom k n (α, q, [])) (Y' := TowerStage.toKom k n (α, q + 2, []))
      (W := wordComplex k n []) (h' := α) (q' := q) (r' := q + 2)
      (σ := stageWordIso n (α, q, [])) (σ' := stageWordIso n (α, q + 2, []))
      (g := oneSummandHom α (strandDot k n ⟨x, hx⟩ q)) (addsSpots_strandDot α q hx)
      (addsSpots_towerWordIso (T := w :: S) (List.cons_ne_nil _ _) hT (W := W) hW hb
        (eq_sub_of_add_eq' hH) (eq_sub_of_add_eq' hQ) (eq_sub_of_add_eq' hR)) (sub_add_cancel H α)
      (sub_add_cancel Q q) (sub_add_cancel R (q + 2))
    have h₂ := keeps_wordCutIso_lower (k := k) (n := n) (W := W) (v := []) (w := W) rfl hb hb
      (x := .inr (0, x)) (Nat.zero_le _)
    exact (congrArg (AddsSpots _ _) (Category.assoc _ _ _)).mp (h₁.comp_shiftHom h₂)

theorem transportHom_refl {b' : ℕ} (p : b' = b) {X : TangleKom k (a + b)}
    {X' : TangleKom k (a + b')} (f : X.1 ⟶ (castTop p X').1) :
    transportHom rfl rfl p p (Iso.refl X.1) (Iso.refl X'.1) f = f := by
  subst p
  exact (Category.id_comp _).trans (Category.comp_id _)

theorem IsWordDot.whisker {s t t' : TowerStage} {S S' : List TowerStage}
    {p : towerAfter (wordAfter n s.word) (t' :: S') = towerAfter (wordAfter n s.word) (t :: S)}
    {f : (towerComplex k (wordAfter n s.word) (t :: S)).1 ⟶
      (castTop p (towerComplex k (wordAfter n s.word) (t' :: S'))).1} {l m x : ℕ}
    (hf : IsWordDot (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) f l x)
    (hm : m = s.word.length + l) :
    IsWordDot (n := n) (T := s :: t :: S) (T' := s :: t' :: S') (List.cons_ne_nil _ _)
      (List.cons_ne_nil _ _) (p := p) (transportHom rfl rfl p p (Iso.refl _) (Iso.refl _)
        (stackAboveHom (s.toKom k n) p f)) m x := by
  have e := transportHom_refl (k := k) p (stackAboveHom (s.toKom k n) p f)
  obtain rfl : m = l + s.word.length := hm.trans (Nat.add_comm _ _)
  exact (congrArg (fun g => IsWordDot (n := n) (T := s :: t :: S) (T' := s :: t' :: S')
    (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) (p := p) g (l + s.word.length) x) e).mpr hf.cons

/-- **The map of a dot on a strand** is the dot at its place in the word of the tower. -/
theorem isWordDot_whiskerBelow : ∀ {n : ℕ} (pre post : List TowerStage) {α q : ℤ} {x : ℕ}
    (hx : x < towerAfter n pre) (h : towerAfter (towerAfter n pre) ((α, q + 2, []) :: post) =
      towerAfter (towerAfter n pre) ((α, q, []) :: post))
    (h' : towerAfter n (pre ++ (α, q + 2, []) :: post) = towerAfter n (pre ++ (α, q, []) :: post))
    (hS : pre ++ (α, q, []) :: post ≠ []) (hS' : pre ++ (α, q + 2, []) :: post ≠ []),
    IsWordDot hS hS' (whiskerBelow pre (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) h h'
      (stageBelowHom (x := (α, q, [])) (x' := (α, q + 2, [])) rfl
        (oneSummandHom α (strandDot k _ ⟨x, hx⟩ q)) post h)) (stagesWord pre).length x
  | _, [], post, α, q, _, hx, h, _, _, _ => isWordDot_strandDot α q hx post h
  | _, [_], post, α, q, _, hx, h, _, _, _ =>
    (isWordDot_strandDot α q hx post h).whisker (List.length_append ..)
  | _, _ :: t :: pre, post, _, _, _, hx, h, h', _, _ =>
    (isWordDot_whiskerBelow (t :: pre) post hx h h' (List.cons_ne_nil _ _)
      (List.cons_ne_nil _ _)).whisker (List.length_append ..)

/-- **The map of a dot** from one tower to another is the dot of their word at its place. -/
theorem IsDotMap.exists_addsSpots {S S' : List TowerStage} {h : towerAfter n S = b}
    {h' : towerAfter n S' = b} {x pos : ℕ} {f : towerObj k n S h ⟶ towerObj k n S' h'}
    (hf : IsDotMap x pos S S' h h' f) :
    ∃ F : (castTop h (towerComplex k n S)).1 ⟶ (castTop h' (towerComplex k n S')).1,
      f = (tangleClass k _).map F ∧ IsPlace n (stagesWord S) (stageOffset S pos, x) ∧
      ∀ (hS : S ≠ []) (hS' : S' ≠ []) {W : List PlanarPiece} (hW : stagesWord S = W)
        (hW' : stagesWord S' = W) (hb : wordAfter n W = b) {H : ℤ} (hH : stagesHShift S = H)
        (hH' : stagesHShift S' = H), AddsSpots ((wordDot k n W (stageOffset S pos) x).castTop hb)
          (towerWordIso hS h hW hb hH rfl).hom (F ≫ (towerWordIso hS' h' hW' hb hH' rfl).hom) := by
  obtain ⟨pre, post, a, q, hx, rfl, rfl, h₁, h₂, rfl, rfl⟩ := hf
  have e : stageOffset (pre ++ (a, q, []) :: post) pre.length = (stagesWord pre).length :=
    congrArg (fun S => (stagesWord S).length) List.take_left
  refine ⟨_, (Category.id_comp _).trans (Category.comp_id _), ⟨?_, ?_⟩,
    fun hS hS' W hW hW' hb H hH hH' => ?_⟩
  · exact e.trans_le (by simp [stagesWord])
  · have e' : (stagesWord (pre ++ (a, q, []) :: post)).take (stagesWord pre).length =
        stagesWord pre := by
      rw [show stagesWord (pre ++ (a, q, []) :: post) = stagesWord pre ++ stagesWord
        ((a, q, []) :: post) from List.flatMap_append]
      exact List.take_left
    change x < wordAfter n (List.take (stageOffset _ _) _)
    rw [e, e', wordAfter_stagesWord]
    exact hx
  · rw [e]
    exact isWordDot_whiskerBelow pre post hx h₁ h₂ hS hS' h h' hW hW' hb hH hH' rfl rfl

end FoamCat

end
