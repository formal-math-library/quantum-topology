import Canon.Lemmas.ComplementaryLemmas.OperatorNerve.Monoidal
import Canon.Lemmas.InfinityCat.LinearFunctors.Segal

/-!
# Ordered monoids that act on themselves

An ordered monoid `G` is a monoidal category with at most one morphism between two objects.  It is
left tensored over itself by the addition.  Over the operad `LM^⊗` of left modules this action is
given by the objects of `LM^⊗` with an element of `G` at each of their points.

A monotone map `F : G → G` with `c + F a ≤ F (c + a)` gives a map over `LM^⊗` that is the identity
on the algebra part.  It preserves coCartesian edges exactly if `F (c + a) = c + F a`.

## Main results

* `InfinityCat.LinearFunctors.Labelled.isLeftTensored_toLM`
* `InfinityCat.LinearFunctors.Labelled.fst_nerveMap_mapFunctor`
* `InfinityCat.LinearFunctors.Labelled.isCoCartesianEdge_nerveMap_mapFunctor_iff`
-/

open CategoryTheory SSet Simplicial Opposite Limits ComplementaryLemmas.OperatorNerve

noncomputable section

namespace InfinityCat.LinearFunctors

/-- An object of `LM^⊗` with an element of `G` at each of its points. -/
structure Labelled (G : Type) where
  /-- The object of `LM^⊗`. -/
  word : LM
  /-- The elements of `G`. -/
  label : Fin word.n → G

namespace Labelled

variable {G : Type}

/-- The point `i` with its label. -/
def point (x : Labelled G) (i : Fin x.word.n) : Labelled G :=
  ⟨LM.ofColor (x.word.col i), fun _ => x.label i⟩

/-- An object with one point is given by a colour and a label. -/
theorem exists_eq_ofColor {x : Labelled G} (h : x.word.n = 1) :
    ∃ c a, x = ⟨LM.ofColor c, fun _ => a⟩ := by
  obtain ⟨w, l⟩ := x
  obtain ⟨c, rfl⟩ := LeftModuleApproximation.exists_eq_ofColor h
  exact ⟨c, l (0 : Fin 1), congrArg (mk _) (funext fun i =>
    congrArg l (Subsingleton.elim (α := Fin 1) i 0))⟩

/-- The map `F` for the colour `m`, the identity for the colour `a`. -/
def atColor (F : G → G) (c : LM.Color) : G → G := if c = .m then F else id

/-- The object with the images under `F` of the labels at the points of colour `m`. -/
def map (F : G → G) (x : Labelled G) : Labelled G :=
  ⟨x.word, fun i => atColor F (x.word.col i) (x.label i)⟩

/-- Objects without points of colour `m` stay fixed. -/
theorem map_eq_self (F : G → G) {x : Labelled G} (h : ∀ i, x.word.col i = .a) : x.map F = x := by
  refine congrArg (mk x.word) (funext fun i => ?_)
  rw [h]
  rfl

variable [AddMonoid G]

/-- The sum of the labels of some points. -/
def total (x : Labelled G) (l : List (Fin x.word.n)) : G := (l.map x.label).sum

theorem total_singleton (x : Labelled G) (i : Fin x.word.n) : x.total [i] = x.label i :=
  List.sum_singleton

theorem total_append (x : Labelled G) (l l' : List (Fin x.word.n)) :
    x.total (l ++ l') = x.total l + x.total l' := by
  rw [total, List.map_append, List.sum_append, total, total]

theorem total_flatMap (x : Labelled G) {n : ℕ} (l : List (Fin n))
    (φ : Fin n → List (Fin x.word.n)) :
    x.total (l.flatMap φ) = (l.map fun j => x.total (φ j)).sum := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [List.flatMap_cons, total_append, List.map_cons, List.sum_cons, ih]

/-- In a list of points over a point only the label of the last one can change. -/
theorem exists_total_map (F : G → G) {x : Labelled G} {Y : LM.Color} {l : List (Fin x.word.n)}
    (h : LM.IsColoring x.word.col Y l) :
    ∃ c a, x.total l = c + a ∧ (x.map F).total l = c + atColor F Y a := by
  have key {l : List (Fin x.word.n)} {k : ℕ} (h : l.map x.word.col = List.replicate k .a) :
      (x.map F).total l = x.total l := by
    refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
    change atColor F _ _ = _
    rw [(List.eq_replicate_iff.1 h).2 _ (List.mem_map_of_mem hi)]
    rfl
  obtain ⟨k, hk⟩ := h
  cases Y with
  | a => exact ⟨0, x.total l, (zero_add _).symm, (key (hk.trans (List.append_nil _))).trans
      (zero_add _).symm⟩
  | m =>
    obtain ⟨l, l', rfl, h₁, h₂⟩ := List.map_eq_append_iff.1 hk
    obtain ⟨i, l₀, rfl, hi, h₀⟩ := List.map_eq_cons_iff.1 (h₂.trans (if_pos rfl))
    obtain rfl := List.map_eq_nil_iff.1 h₀
    exact ⟨x.total l, x.label i, by rw [total_append, total_singleton],
      ((x.map F).total_append l [i]).trans (congrArg₂ _ (key h₁)
        (((x.map F).total_singleton i).trans (congrArg (atColor F · _) hi)))⟩

variable [PartialOrder G] [AddLeftMono G] [AddRightMono G]

/-- A morphism lies over a morphism of `LM^⊗` such that the sum of the labels of each fibre is at
most the label of its point. -/
instance : Category (Labelled G) where
  Hom x y := {f : x.word ⟶ y.word // ∀ j, x.total (f.toAss.fibre j) ≤ y.label j}
  id x := ⟨𝟙 x.word, fun j => (x.total_singleton j).le⟩
  comp {x _ _} f g := ⟨f.1 ≫ g.1, fun k => ((x.total_flatMap _ _).trans_le
    (List.sum_le_sum fun j _ => f.2 j)).trans (g.2 k)⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

variable (G) in
/-- The functor to `LM^⊗` that forgets the labels. -/
def forget : Labelled G ⥤ LM where
  obj x := x.word
  map f := f.1

/-- A morphism is coCartesian over `LM^⊗` exactly if the sums are equal to the labels. -/
theorem isCocartesianOver_forget_iff {x y : Labelled G} (f : x ⟶ y) :
    IsCocartesianOver (forget G) f ↔ ∀ j, x.total (f.1.toAss.fibre j) = y.label j := by
  refine ⟨fun h j => (f.2 j).antisymm ?_, fun h z g w hw => ?_⟩
  · let z : Labelled G := ⟨y.word, fun j => x.total (f.1.toAss.fibre j)⟩
    obtain ⟨⟨_, hk⟩, ⟨rfl, -⟩, -⟩ := h (⟨f.1, fun _ => le_rfl⟩ : x ⟶ z) (𝟙 y.word)
      (Category.comp_id f.1)
    exact (y.total_singleton j).ge.trans (hk j)
  · refine ⟨⟨w, fun k => le_of_eq_of_le ?_ (g.2 k)⟩, ⟨rfl, Subtype.ext hw⟩,
      fun k hk => Subtype.ext hk.1⟩
    rw [← show f.1 ≫ w = g.1 from hw]
    exact (congrArg (fun φ => (List.map φ _).sum) (funext fun j => (h j).symm)).trans
      (x.total_flatMap _ _).symm

/-- A morphism to the object with the sums as labels is coCartesian over `LM^⊗`. -/
theorem exists_lift (x : Labelled G) {b : LM} (α : x.word ⟶ b) :
    ∃ l : Fin b.n → G, ∃ f : x ⟶ ⟨b, l⟩, f.1 = α ∧ IsCocartesianOver (forget G) f :=
  ⟨fun j => x.total (α.toAss.fibre j), ⟨α, fun _ => le_rfl⟩, rfl,
    (isCocartesianOver_forget_iff _).2 fun _ => rfl⟩

variable (G) in
/-- The left-tensored infinity-category of an ordered monoid that acts on itself. -/
def toLM : nerve (Labelled G) ⟶ lmNerve.{0} := projection (forget G)

/-- The morphism to the point `i`. -/
def component (x : Labelled G) (i : Fin x.word.n) : x ⟶ x.point i :=
  ⟨LeftModuleApproximation.component.{0} (ULift.up.{0} x.word) i, fun _ => (x.total_singleton i).le⟩

/-- An object is the product of its points over `LM^⊗`. -/
theorem isProductOver_component (x : Labelled G) : IsProductOver (forget G) (component x) := by
  intro z α g hg
  refine ⟨⟨α, fun i => ?_⟩, ⟨rfl, fun i => Subtype.ext (hg i)⟩, fun k hk => Subtype.ext hk.1⟩
  have h := (g i).2 (0 : Fin 1)
  rw [show (g i).1 = _ from (hg i).symm] at h
  exact le_of_eq_of_le (congrArg z.total (List.flatMap_singleton _ i).symm) h

/-- The objects of `LM^⊗` with labels form an infinity-operad. -/
theorem isInfinityOperad : SSet.IsInfinityOperad (toLM G ≫ lmProj) := by
  have hi {x y : Labelled G} {f : x ⟶ y} (hf : IsCocartesianOver (forget G) f)
      (hf' : FinPointed.inert ((LM.toAss ⋙ Ass.toFinPointed).map f.1)) :
      IsCocartesianOver (forget G ⋙ LM.toAss ⋙ Ass.toFinPointed) f :=
    hf.over_comp fun _ g w hw => LM.isCoCartesian_of_inert f.1 hf' g w hw
  have hc (x : Labelled G) (i) := hi (f := component x i)
    ((isCocartesianOver_forget_iff _).2 fun _ => x.total_singleton i)
      (FinPointed.inert_proj x.word.n i)
  refine isInfinityOperad_projection (P := forget G ⋙ LM.toAss ⋙ Ass.toFinPointed)
    (fun x b α hα => ?_) (fun x => ⟨_, fun _ => rfl, component x,
      (isProductOver_component x).over_comp (IsProductOver.over_comp (P := LM.toAss)
        (fun z => LeftModuleApproximation.isProductOver_component (ULift.up.{0} x.word)
          (z := ULift.up z)) (isProductOver_assocProj _)),
      fun i => ⟨hc x i, (Category.comp_id _).symm⟩⟩) fun n y hy => ?_
  · obtain ⟨⟨b⟩, rfl, α', hα'⟩ :=
      LeftModuleApproximation.exists_lift_of_inert (ULift.up.{0} x.word) α hα
    obtain ⟨l, f, rfl, hf⟩ := exists_lift x (b := b) α'
    exact ⟨⟨b, l⟩, rfl, f, hα', hi hf ((hα'.trans (Category.comp_id α)).symm ▸ hα :)⟩
  · choose c a h using fun i => exists_eq_ofColor (hy i)
    obtain rfl := funext h
    let x : Labelled G := ⟨⟨n, c⟩, a⟩
    exact ⟨x, rfl, component x, fun i =>
      ⟨hc x i, ((Category.id_comp _).trans (Category.comp_id _)).symm⟩⟩

/-- **An ordered monoid is left tensored over itself.** -/
theorem isLeftTensored_toLM : SSet.IsLeftTensored (toLM G) := by
  refine ⟨isCocartesianFibration_projection _ fun x b α => ?_, isInfinityOperad, fun e he => ?_⟩
  · obtain ⟨l, f, rfl, hf⟩ := exists_lift x α
    exact ⟨_, rfl, f, (Category.comp_id _).symm, hf⟩
  · obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    refine ⟨he.1, ?_⟩
    rw [toLM, projection_app_mk₁]
    exact isCocartesianEdge_uliftFunctor_nerveMap (LM.toAss ⋙ Ass.toFinPointed) _
      (LM.isCoCartesian_of_inert _ he.1)

variable (G) in
/-- The functor that takes `0` as the label of all points. -/
def unit : LM ⥤ Labelled G where
  obj w := ⟨w, 0⟩
  map f := ⟨f, fun j => (List.sum_eq_zero (by simp)).le⟩

/-- An edge is coCartesian over `LM^⊗` exactly if the sums are equal to the labels. -/
theorem isCoCartesianEdge_toLM_iff {x y : Labelled G} (f : x ⟶ y) :
    IsCoCartesianEdge (toLM G) (ComposableArrows.mk₁ f) ↔
      ∀ j, x.total (f.1.toAss.fibre j) = y.label j :=
  (ComplementaryLemmas.isCocartesianEdge_iff _ _).symm.trans
    ((isCocartesianEdge_projection_iff _ f).trans (isCocartesianOver_forget_iff f))

section Functor

variable {F : G → G} (hF : Monotone F) (hF' : ∀ c a, c + F a ≤ F (c + a))

/-- The functor that a monotone map `F` with `c + F a ≤ F (c + a)` gives. -/
def mapFunctor : Labelled G ⥤ Labelled G where
  obj := map F
  map {x y} f := ⟨f.1, fun j => by
    obtain ⟨c, a, h, h'⟩ := exists_total_map F (f.1.coloring j)
    have hj := f.2 j
    rw [h] at hj
    refine h'.trans_le ?_
    change _ ≤ atColor F _ _
    cases y.word.col j with
    | a => exact hj
    | m => exact (hF' c a).trans (hF hj)⟩

/-- Diagrams without points of colour `m` stay fixed. -/
theorem comp_mapFunctor {J : Type*} [Category* J] (t : J ⥤ Labelled G)
    (h : ∀ j i, (t.obj j).word.col i = .a) : t ⋙ mapFunctor hF hF' = t := by
  have key {x y x' y' : Labelled G} (hx : x = x') (hy : y = y') (f : x ⟶ y) (f' : x' ⟶ y')
      (h : HEq f.1 f'.1) : HEq f f' := by
    subst hx hy
    exact heq_of_eq (Subtype.ext (eq_of_heq h))
  exact Functor.hext (fun j => map_eq_self F (h j)) fun j j' f =>
    key (map_eq_self F (h j)) (map_eq_self F (h j')) _ _ HEq.rfl

/-- The functor of `F` is the identity on the algebra part. -/
theorem fst_nerveMap_mapFunctor : pullback.fst (toLM G) assToLM ≫ nerveMap (mapFunctor hF hF') =
    pullback.fst (toLM G) assToLM := by
  ext n s
  have hs := congrArg (fun φ : pullback (toLM G) assToLM ⟶ lmNerve.{0} => (φ.app n s).down)
    pullback.condition
  have key {w : LM} {n : ℕ} (h : w = ⟨n, fun _ => .a⟩) (i) : w.col i = .a := by
    subst h
    rfl
  exact comp_mapFunctor hF hF' _ fun j => key (Functor.congr_obj hs j)

/-- The functor of `F` preserves coCartesian edges exactly if `F (c + a) = c + F a`. -/
theorem isCoCartesianEdge_nerveMap_mapFunctor_iff : (∀ e, IsCoCartesianEdge (toLM G) e →
      IsCoCartesianEdge (toLM G) ((nerveMap (mapFunctor hF hF')).app _ e)) ↔
    ∀ c a, F (c + a) = c + F a := by
  refine ⟨fun h c a => ?_, fun h e he => ?_⟩
  · let x : Labelled G := ⟨LM.tuple 1, ![c, a]⟩
    have hx (j) : x.total ((LM.act 1).toAss.fibre j) = c + a := congrArg (c + ·) (add_zero a)
    let f : x ⟶ ⟨LM.ofColor .m, fun _ => c + a⟩ := ⟨LM.act 1, fun j => (hx j).le⟩
    have := h _ ((isCoCartesianEdge_toLM_iff f).2 hx)
    rw [nerveMap_app_mk₁, isCoCartesianEdge_toLM_iff] at this
    exact (this (0 : Fin 1)).symm.trans (congrArg (c + ·) (add_zero (F a)))
  · obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    rw [isCoCartesianEdge_toLM_iff] at he
    rw [nerveMap_app_mk₁, isCoCartesianEdge_toLM_iff]
    intro (j : Fin y.word.n)
    obtain ⟨c, a, h₁, h₂⟩ := exists_total_map F (f.1.coloring j)
    refine h₂.trans ?_
    change _ = atColor F _ _
    rw [← he, h₁]
    cases y.word.col j with
    | a => rfl
    | m => exact (h c a).symm

end Functor

end Labelled

end InfinityCat.LinearFunctors
