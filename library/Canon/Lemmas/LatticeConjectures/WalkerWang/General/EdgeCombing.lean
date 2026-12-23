import Canon.Lemmas.LatticeConjectures.Modular.Combing
import Canon.Lemmas.LatticeConjectures.Modular.PassPoint
import Canon.Lemmas.LatticeConjectures.Modular.PlanarBend
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetSlots
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.TimeWord

/-!
# Combings of the two ends of an edge

The two darts of an edge comb their points into one bundle. Off the first edge of a curve the two
combings agree, so that one followed by the adjoint of the other is the identity; on the first
edge they differ by the passage of the cut, above or below each other point as it is higher or
lower.

## Main results

* `LatticeConjectures.Modular.IsCombing.unitary`.
* `LatticeConjectures.Modular.combing_comp_adjointHom_of_eq`: equal points, equal combings.
* `LatticeConjectures.Modular.combing_comp_adjointHom_of_cut`: the cut moved to the front.
-/

open CategoryTheory MonoidalCategory FusionTheory CombinatorialMapB

universe u

namespace LatticeConjectures.Modular

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} (B : T.Braiding)
  {α : Type*} {obj : α → T.Obj}

/-- An exchange in front is unitary. -/
theorem adjointHom_swapFront (o : Bool) (x y : α) (l : List α) :
    letI := B.braidedCategory
    adjointHom (swapFront obj o x y l) = swapFront obj (!o) y x l := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  simp only [swapFront, adjointHom_comp, adjointHom_whiskerRight, adjointHom_crossMap B,
    show ∀ X Y Z : T.Obj, adjointHom (α_ X Y Z).hom = (α_ X Y Z).inv from
      isUnitaryIso_associator, show ∀ X Y Z : T.Obj, adjointHom (α_ X Y Z).inv = (α_ X Y Z).hom
        from fun X Y Z => by rw [← isUnitaryIso_associator X Y Z, adjointHom_adjointHom],
    Category.assoc]

/-- An insertion is unitary. -/
theorem IsInsertion.unitary {o : Bool} {x : α} {w w' : List α}
    {g : wordObj obj (x :: w) ⟶ wordObj obj w'}
    (h : letI := B.braidedCategory; IsInsertion obj o x w w' g) :
    g ≫ adjointHom g = 𝟙 _ ∧ adjointHom g ≫ g = 𝟙 _ := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  induction h with
  | head => simp [adjointHom_id]
  | @cons a w w' g _ ih =>
    rw [adjointHom_comp, adjointHom_swapFront B, adjointHom_whiskerLeft]
    have h₁ := swapFront_comp (obj := obj) (!o) x a w
    rw [Bool.not_not] at h₁
    constructor
    · simp only [Category.assoc, ← whiskerLeft_comp_assoc, ih.1, whiskerLeft_id, Category.id_comp]
      exact h₁
    · simp only [Category.assoc, swapFront_comp_assoc, ← MonoidalCategory.whiskerLeft_comp, ih.2,
        whiskerLeft_id]
      rfl

/-- A combing is unitary. -/
theorem IsCombing.unitary {over : α → Bool} {l w : List α} {f : wordObj obj l ⟶ wordObj obj w}
    (h : letI := B.braidedCategory; IsCombing obj over l w f) :
    f ≫ adjointHom f = 𝟙 _ ∧ adjointHom f ≫ f = 𝟙 _ := by
  induction h with
  | nil => simp [adjointHom_id]
  | cons x _ hg ih =>
    rw [adjointHom_comp, adjointHom_whiskerLeft]
    constructor
    · simp only [Category.assoc, reassoc_of% (hg.unitary B).1, ← MonoidalCategory.whiskerLeft_comp,
        ih.1, whiskerLeft_id]
      rfl
    · simp only [Category.assoc, ← whiskerLeft_comp_assoc, ih.2, whiskerLeft_id, Category.id_comp,
        (hg.unitary B).2]

/-- Combings of one list followed one by the adjoint of the other are the identity. -/
theorem combing_comp_adjointHom_of_eq {over : α → Bool} {l l' w : List α} (hw : w.Nodup)
    (e : l = l') {f : wordObj obj l ⟶ wordObj obj w} {f' : wordObj obj l' ⟶ wordObj obj w}
    (h : letI := B.braidedCategory; IsCombing obj over l w f)
    (h' : letI := B.braidedCategory; IsCombing obj over l' w f') :
    f ≫ adjointHom f' = eqToHom (congrArg (wordObj obj) e) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  subst e
  rw [h.unique hw h', (h.unitary B).1, eqToHom_refl]

/-- A combing in which a point comes first, followed by the adjoint of one in which it comes
last, is the point passed over or under the others. -/
theorem combing_comp_adjointHom_of_cut {over : α → Bool} (c : α → Bool) {x : α} {l w : List α}
    (hw : w.Nodup) {f : wordObj obj (x :: l) ⟶ wordObj obj w}
    {f' : wordObj obj (l ++ [x]) ⟶ wordObj obj w}
    (h : letI := B.braidedCategory; IsCombing obj over (x :: l) w f)
    (h' : letI := B.braidedCategory; IsCombing obj over (l ++ [x]) w f')
    (hc : ∀ a ∈ l, ([x, a].Sublist w → c a = !over a) ∧ ([a, x].Sublist w → c a = over x)) :
    letI := B.braidedCategory
    f ≫ adjointHom f' = passFront obj c x l := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  obtain ⟨g, hg, rfl⟩ := h.exists_move c x hc
  rw [Category.assoc, h'.unique hw hg, (h'.unitary B).1, Category.comp_id]

section Edge

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} (L : PlaquetteCurves Γ P) (b : {dir : E → D // Γ.IsBranching dir})

/-- The point seen from the tail is as high as the point. -/
theorem isHigher_edgePoint {x y : Γ.SidePoint L.mid L.corner} (hx : x.2.1 = false)
    (hy : y.2.1 = false) :
    L.isHigher b (edgePoint L b.1 x) (edgePoint L b.1 y) = L.isHigher b x y := by
  have key : ∀ {x : Γ.SidePoint L.mid L.corner}, x.2.1 = false →
      (edgePoint L b.1 x).2.2.1 = x.2.2.1 ∧
        L.rankFromRight b (edgePoint L b.1 x) = L.rankFromRight b x := by
    rintro ⟨d, c, top, i⟩ (rfl : c = false)
    unfold edgePoint
    by_cases h : b.1 (Γ.edge d) = d
    · rw [if_pos h]
      exact ⟨rfl, rfl⟩
    · rw [if_neg h]
      refine ⟨rfl, ?_⟩
      simp only [PlaquetteCurves.rankFromRight, joinPoint, Γ.edge_flip_apply, h, if_false]
      rw [if_pos (b.2.dir_edge_eq_flip h)]
      simp
  simp only [PlaquetteCurves.isHigher, (key hx).1, (key hx).2, (key hy).1, (key hy).2]

/-- In the bundle of an edge read as the bottom word followed by the top one, the point further
right is the higher one when it is in the top sheet, the one further left otherwise. -/
theorem pairwise_isHigher_bundleWord (act : P → Bool) (e : E) :
    (bundleWord L act b.1 e false ++ bundleWord L act b.1 e true).Pairwise fun y z =>
      L.isHigher b z y = z.2.2.1 ∧ L.isHigher b y z = !z.2.2.1 := by
  have hrank : ∀ top, (bundleWord L act b.1 e top).Pairwise fun y z =>
      y.2.2.1 = top ∧ z.2.2.1 = top ∧ L.rankFromRight b z < L.rankFromRight b y := by
    intro top
    refine List.Pairwise.filter _ ?_
    simp only [edgeWord, sideWord, cond_false, List.pairwise_reverse, List.pairwise_map]
    refine (List.pairwise_lt_finRange _).imp fun {i j} h => ⟨trivial, trivial, ?_⟩
    simp only [PlaquetteCurves.rankFromRight, b.2.1 e, if_true]
    exact h
  refine List.pairwise_append.2 ⟨(hrank false).imp ?_, (hrank true).imp ?_, ?_⟩
  · rintro y z ⟨hy, hz, h⟩
    simp [PlaquetteCurves.isHigher, hy, hz, h, le_of_lt h]
  · rintro y z ⟨hy, hz, h⟩
    simp [PlaquetteCurves.isHigher, hy, hz, h, le_of_lt h]
  · intro y hy z hz
    have h₁ := (mem_sideWord.1 (List.mem_of_mem_filter hy)).2.2
    have h₂ := (mem_sideWord.1 (List.mem_of_mem_filter hz)).2.2
    simp [PlaquetteCurves.isHigher, h₁, h₂]

/-- The bundle of an edge has no point twice in the two sheets. -/
theorem nodup_bundleWord_append (act : P → Bool) (dir : E → D) (e : E) :
    (bundleWord L act dir e false ++ bundleWord L act dir e true).Nodup := by
  refine List.nodup_append.2 ⟨nodup_bundleWord e false, nodup_bundleWord e true,
    fun y hy z hz h => ?_⟩
  have h₁ := (mem_sideWord.1 (List.mem_of_mem_filter hy)).2.2
  rw [h, (mem_sideWord.1 (List.mem_of_mem_filter hz)).2.2] at h₁
  cases h₁

/-- **The cut passes as it is higher.** Of two combings into a bundle, one with the point `x` first
and the other with it last, the first followed by the adjoint of the second passes `x` over exactly
the points that it is higher than. -/
theorem combing_cut_bundle (act : P → Bool) (pt : Γ.SidePoint L.mid L.corner → M × Bool) (e : E)
    {x : Γ.SidePoint L.mid L.corner} {l : List (Γ.SidePoint L.mid L.corner)}
    {f : pointsObj T pt (x :: l) ⟶
      pointsObj T pt (bundleWord L act b.1 e false ++ bundleWord L act b.1 e true)}
    {f' : pointsObj T pt (l ++ [x]) ⟶
      pointsObj T pt (bundleWord L act b.1 e false ++ bundleWord L act b.1 e true)}
    (h : letI := B.braidedCategory
      IsCombing (fun a => pointObj T (pt a)) (fun a => a.2.2.1) (x :: l) _ f)
    (h' : letI := B.braidedCategory
      IsCombing (fun a => pointObj T (pt a)) (fun a => a.2.2.1) (l ++ [x]) _ f') :
    letI := B.braidedCategory
    f ≫ adjointHom f' = passFront (fun a => pointObj T (pt a)) (L.isHigher b x) x l := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have hp := pairwise_isHigher_bundleWord L b act e
  exact combing_comp_adjointHom_of_cut B _ (nodup_bundleWord_append L act b.1 e) h h' fun a _ =>
    ⟨fun hs => (List.pairwise_pair.1 (hp.sublist hs)).2,
      fun hs => (List.pairwise_pair.1 (hp.sublist hs)).1⟩

end Edge

end LatticeConjectures.Modular
