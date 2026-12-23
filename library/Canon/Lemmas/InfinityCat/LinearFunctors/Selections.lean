import Canon.Lemmas.InfinityCat.LinearFunctors.Words

/-!
# Selections of points in the operad of left modules

A morphism of `LM^⊗` whose fibres are single points selects points of its source.  Between two such
morphisms out of `x` there is at most one morphism under `x`, which exists if the second selects
points of the first.  The same holds for the values of the functor `γ`, as long as the second
morphism selects a single point.

## Main definitions and results

* `InfinityCat.LeftModuleApproximation.Selections`, `.ValueSelections`, `.toSelections`.
* `InfinityCat.LeftModuleApproximation.nonempty_hom_iff`.
* `InfinityCat.LeftModuleApproximation.bijective_map`, `.exists_iso`.
-/

universe u

open CategoryTheory SimplexCategory Opposite Simplicial

attribute [local instance] uliftCategory

noncomputable section

namespace InfinityCat.LeftModuleApproximation

variable {x y z : LM} {v : x ⟶ y} {w : x ⟶ z} {l : Fin y.n → Fin x.n} {m : Fin z.n → Fin x.n}

/-- Points selected by a morphism keep their colours. -/
theorem col_eq_of_fibre {i : Fin x.n} {j : Fin y.n} (h : v.toAss.fibre j = [i]) :
    x.col i = y.col j := by
  obtain ⟨k, hk⟩ := v.coloring j
  rw [h, List.map_singleton] at hk
  have hl := congrArg List.length hk
  cases hy : y.col j
  · rw [hy, if_neg (by decide), List.append_nil] at hk hl
    obtain rfl : k = 1 := by simpa using hl.symm
    exact (List.cons.inj hk).1
  · rw [hy, if_pos rfl] at hk hl
    obtain rfl : k = 0 := by simpa using hl.symm
    exact (List.cons.inj hk).1

/-- The points selected by a morphism are different. -/
theorem injective_of_fibre (hv : ∀ j, v.toAss.fibre j = [l j]) : Function.Injective l :=
  fun i j h => Option.some_injective _
    (((v.toAss.mem_fibre (l i) i).1 (by simp [hv])).symm.trans
      ((v.toAss.mem_fibre (l i) j).1 (by simp [hv, h])))

/-- The fibres of a morphism between selections of points. -/
theorem exists_fibre_eq (hv : ∀ j, v.toAss.fibre j = [l j]) (hw : ∀ j, w.toAss.fibre j = [m j])
    {f : y ⟶ z} (hf : v ≫ f = w) (j : Fin z.n) : ∃ i, f.toAss.fibre j = [i] ∧ l i = m j := by
  have h : (f.toAss.fibre j).map l = [m j] := by
    rw [← hw, ← hf]
    refine Eq.trans ?_ (congrArg (fun φ => (f.toAss.fibre j).flatMap φ) (funext hv)).symm
    exact (List.flatMap_pure_eq_map _ _).symm
  obtain ⟨i, hi, h⟩ := List.map_eq_singleton_iff.1 h
  exact ⟨i, hi, h⟩

/-- There is at most one morphism between two selections of points. -/
theorem eq_of_comp_eq (hv : ∀ j, v.toAss.fibre j = [l j]) (hw : ∀ j, w.toAss.fibre j = [m j])
    {f g : y ⟶ z} (hf : v ≫ f = w) (hg : v ≫ g = w) : f = g := hom_ext fun j => by
  obtain ⟨i, hi, h⟩ := exists_fibre_eq hv hw hf j
  obtain ⟨i', hi', h'⟩ := exists_fibre_eq hv hw hg j
  rw [hi, hi', injective_of_fibre hv (h.trans h'.symm)]

/-- Selections of the same points are connected. -/
theorem exists_comp_eq (hv : ∀ j, v.toAss.fibre j = [l j]) (hw : ∀ j, w.toAss.fibre j = [m j])
    {k : Fin z.n → Fin y.n} (hk : ∀ j, l (k j) = m j) : ∃ f : y ⟶ z, v ≫ f = w := by
  refine ⟨select k (fun i j h => injective_of_fibre hw ?_) fun j => ?_, hom_ext fun j => ?_⟩
  · rw [← hk, ← hk, h]
  · rw [← col_eq_of_fibre (hw j), ← col_eq_of_fibre (hv _), hk]
  · change List.flatMap v.toAss.fibre [k j] = _
    rw [List.flatMap_singleton, hv, hk, hw]

section Values

variable {s t : SimplexCategoryᵒᵖ × Fin 2} {v : x ⟶ lcutGammaFunctor.obj s}
  {w : x ⟶ lcutGammaFunctor.obj t} {l : Fin _ → Fin x.n} {m : Fin _ → Fin x.n}
  (hv : ∀ j, v.toAss.fibre j = [l j]) (hw : ∀ j, w.toAss.fibre j = [m j])

/-- Where a fibre of a single point begins and ends. -/
theorem start_eq_of_fibre {f : s ⟶ t} {i j} (h : (lcutGammaFunctor.map f).toAss.fibre j = [i]) :
    start f j = i ∧ start f (j + 1) = i + 1 := by
  rw [fibre_gamma] at h
  have hl := congrArg List.length h
  rw [List.length_drop, List.length_take, List.length_finRange, List.length_singleton] at hl
  have h₁ : start f (j + 1) ≤ _ := start_le f j.isLt
  have h₀ : (List.drop (start f j) (List.take (start f (j + 1)) (List.finRange _)))[0]'(by
    rw [h]; exact Nat.one_pos) = i := by simp [h]
  rw [List.getElem_drop, List.getElem_take, List.getElem_finRange] at h₀
  have := congrArg Fin.val h₀
  simp at this
  omega

/-- A morphism to an object with one point is determined by its value under `γ`. -/
theorem eq_of_map_eq (ht : (lcutGammaFunctor.obj t).n = 1) {f g : s ⟶ t}
    (h : lcutGammaFunctor.map f = lcutGammaFunctor.map g) (i : Fin (lcutGammaFunctor.obj s).n)
    (hi : (lcutGammaFunctor.map f).toAss.fibre ⟨0, by omega⟩ = [i]) : f = g := by
  have hf := start_eq_of_fibre hi
  have hg := start_eq_of_fibre (h ▸ hi)
  have hn := gamma_n t
  refine eq_of_start_eq fun j hj => ?_
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · exact hf.1.trans hg.1.symm
  · exact hf.2.trans hg.2.symm

include hv hw in
/-- A selection in a value of `γ` maps to the selections of one of its points. -/
theorem exists_comp_map_eq (ht : (lcutGammaFunctor.obj t).n = 1) {i j} (h : l i = m j) :
    ∃ f : s ⟶ t, v ≫ lcutGammaFunctor.map f = w := by
  have hc := (col_eq_of_fibre (hv i)).symm.trans ((congrArg x.col h).trans (col_eq_of_fibre (hw j)))
  rw [gamma_col, gamma_col] at hc
  have hn := gamma_n t
  have hs := gamma_n s
  have hi := i.isLt
  have hj := j.isLt
  have hst : t.1.unop.len = 0 ↔ (i : ℕ) = s.1.unop.len := by
    constructor
    · intro h₀
      by_contra h₁
      rw [if_neg h₁, if_pos (by omega)] at hc
      exact absurd hc (by decide)
    · intro h₁
      by_contra h₀
      rw [if_pos h₁, if_neg (by omega)] at hc
      exact absurd hc (by decide)
  let f : s ⟶ t := (Quiver.Hom.op (SimplexCategory.mkHom ⟨fun k => ⟨i + k,
    show (i : ℕ) + (k : ℕ) < s.1.unop.len + 1 by
      have : (k : ℕ) < t.1.unop.len + 1 := k.isLt
      omega⟩, fun _ _ h => Nat.add_le_add_left h _⟩), homOfLE (Fin.le_def.2 (by omega)))
  have h₀ : start f 0 = i := start_of_le f (Nat.zero_le _)
  have h₁ : start f 1 = i + 1 := by
    rcases le_or_gt 1 t.1.unop.len with h' | h'
    · exact start_of_le f h'
    · rw [start_of_lt f h']
      omega
  refine ⟨f, hom_ext fun k => ?_⟩
  obtain rfl : k = j := Fin.ext (by omega)
  have hk : (k : ℕ) = 0 := by omega
  rw [fibre_comp_gamma v hv, hw, hk, h₀, h₁, List.drop_take_succ_eq_cons_getElem _ _ (by simp),
    List.getElem_ofFn, ← h]

end Values

/-- The fibres of a morphism are single points. -/
def SelectsPoints {x y : ULift.{u} LM} (f : x ⟶ y) : Prop :=
  ∃ l : Fin y.down.n → Fin x.down.n, ∀ j, (ULift.downFunctor.map f).toAss.fibre j = [l j]

section

variable (x : ULift.{u} LM)

/-- The morphisms out of `x` that select points. -/
abbrev Selections : Type u := ObjectProperty.FullSubcategory fun y : Under x => SelectsPoints y.hom

/-- The morphisms from `x` to the values of `γ` that select points. -/
abbrev ValueSelections : Type u :=
  ObjectProperty.FullSubcategory fun y : StructuredArrow x lmGamma.{u} => SelectsPoints y.hom

/-- A selection in a value of `γ`, as a selection. -/
def toSelections : ValueSelections x ⥤ Selections x :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ StructuredArrow.toUnder x lmGamma) fun y => y.property

end

variable {x : ULift.{u} LM}

/-- There is at most one morphism between two selections. -/
instance : Quiver.IsThin (Selections x) := fun y z => ⟨fun f g => by
  obtain ⟨l, hl⟩ := y.property
  obtain ⟨m, hm⟩ := z.property
  refine ObjectProperty.hom_ext _ (Under.UnderMorphism.ext ?_)
  exact eq_of_comp_eq hl hm (Under.w f.hom) (Under.w g.hom)⟩

/-- The points that a selection selects. -/
def points (y : Selections x) : Fin y.obj.right.down.n → Fin x.down.n := y.property.choose

/-- The fibres of a selection are its points. -/
theorem fibre_hom (y : Selections x) (j) :
    (ULift.downFunctor.map y.obj.hom).toAss.fibre j = [points y j] :=
  y.property.choose_spec j

/-- The points of a selection are different. -/
theorem injective_points (y : Selections x) : Function.Injective (points y) :=
  injective_of_fibre (fibre_hom y)

/-- A selection maps to the selections of some of its points, and only to them. -/
theorem nonempty_hom_iff {y z : Selections x} :
    Nonempty (y ⟶ z) ↔ Set.range (points z) ⊆ Set.range (points y) := by
  refine ⟨fun ⟨f⟩ => Set.range_subset_iff.2 fun j =>
    let ⟨i, _, h⟩ := exists_fibre_eq (fibre_hom y) (fibre_hom z) (Under.w f.hom) j
    ⟨i, h⟩, fun h => ?_⟩
  choose k hk using fun j => h ⟨j, rfl⟩
  obtain ⟨f, hf⟩ := exists_comp_eq (fibre_hom y) (fibre_hom z) hk
  exact ⟨ObjectProperty.homMk (Under.homMk (V := z.obj) f hf)⟩

/-- The selections of a single point. -/
def IsSingle : ObjectProperty (Selections x) := fun y => y.obj.right.down.n = 1

/-- The object whose value under `γ` is a single point of the given colour. -/
def single (c : LM.Color) : SimplexCategoryᵒᵖ × Fin 2 :=
  if c = .m then (op ⦋0⦌, 0) else (op ⦋1⦌, 1)

/-- Its value has one point. -/
theorem single_n (c : LM.Color) : (lcutGammaFunctor.obj (single c)).n = 1 := by
  cases c <;> rfl

/-- The point of its value has the given colour. -/
theorem single_col (c : LM.Color) (j) : (lcutGammaFunctor.obj (single c)).col j = c := by
  have hj := j.isLt.trans_eq (single_n c)
  rw [gamma_col]
  cases c
  · exact if_neg (by rintro h; change (j : ℕ) = 1 at h; omega)
  · exact if_pos (by change (j : ℕ) = 0; omega)

/-- The selection of a point, in a value of `γ`. -/
def point (i : Fin x.down.n) : ValueSelections x :=
  ⟨StructuredArrow.mk (Y := ULift.up (single (x.down.col i)))
    (show x.down ⟶ lcutGammaFunctor.obj (single (x.down.col i)) from
      select (fun _ => i) (fun j k _ => Fin.ext (by
        have := j.isLt.trans_eq (single_n _)
        have := k.isLt.trans_eq (single_n _)
        omega)) fun j => (single_col _ j).symm), fun _ => i, fun _ => rfl⟩

/-- The morphisms to the selections of single points are the same in the values of `γ`. -/
theorem bijective_map (u y : ValueSelections x) (hy : IsSingle ((toSelections x).obj y)) :
    Function.Bijective ((toSelections x).map : (u ⟶ y) → _) := by
  obtain ⟨l, hl⟩ := u.property
  obtain ⟨m, hm⟩ := y.property
  have h₀ : 0 < (lcutGammaFunctor.obj y.obj.right.down).n := Nat.one_pos.trans_eq hy.symm
  constructor
  · intro f g _
    have hf := StructuredArrow.w f.hom
    have hg := StructuredArrow.w g.hom
    obtain ⟨i, hi, -⟩ := exists_fibre_eq hl hm hf ⟨0, h₀⟩
    refine ObjectProperty.hom_ext _ (StructuredArrow.hom_ext _ _ ?_)
    exact eq_of_map_eq hy (eq_of_comp_eq hl hm hf hg) i hi
  · intro f
    obtain ⟨i, -, hi⟩ := exists_fibre_eq hl hm (Under.w f.hom) ⟨0, h₀⟩
    obtain ⟨k, hk⟩ := exists_comp_map_eq hl hm hy hi
    exact ⟨ObjectProperty.homMk (StructuredArrow.homMk k hk), Subsingleton.elim _ _⟩

/-- The point of the selection of a point. -/
theorem points_point (i : Fin x.down.n) (j) : points ((toSelections x).obj (point i)) j = i :=
  (List.singleton_inj.1 (fibre_hom ((toSelections x).obj (point i)) j)).symm

/-- The selection of a point selects a single point. -/
theorem isSingle_point (i : Fin x.down.n) : IsSingle ((toSelections x).obj (point i)) :=
  single_n _

/-- A selection of a single point selects the point at each place. -/
theorem IsSingle.range_points {y : Selections x} (hy : IsSingle y) (j) :
    Set.range (points y) = {points y j} :=
  have : Subsingleton (Fin y.obj.right.down.n) := Fin.subsingleton_iff_le_one.2 hy.le
  Set.Subset.antisymm (Set.range_subset_iff.2 fun _ => congrArg _ (Subsingleton.elim _ _))
    (Set.singleton_subset_iff.2 ⟨j, rfl⟩)

/-- A selection of a single point selects one point. -/
theorem IsSingle.exists_range_points {y : Selections x} (hy : IsSingle y) :
    ∃ i, Set.range (points y) = {i} :=
  ⟨_, hy.range_points ⟨0, Nat.one_pos.trans_eq hy.symm⟩⟩

/-- The selection of a point selects this point alone. -/
theorem range_points_point (i : Fin x.down.n) :
    Set.range (points ((toSelections x).obj (point i))) = {i} := by
  rw [(isSingle_point i).range_points ⟨0, Nat.one_pos.trans_eq (isSingle_point i).symm⟩,
    points_point]

/-- Every selection of a single point is one in a value of `γ`. -/
theorem exists_iso (y : Selections x) (hy : IsSingle y) :
    ∃ u, IsSingle ((toSelections x).obj u) ∧ Nonempty ((toSelections x).obj u ≅ y) := by
  obtain ⟨i, hi⟩ := hy.exists_range_points
  obtain ⟨f⟩ := nonempty_hom_iff.2 (hi.trans (range_points_point i).symm).le
  obtain ⟨g⟩ := nonempty_hom_iff.2 (hi.trans (range_points_point i).symm).ge
  exact ⟨_, isSingle_point i, ⟨f, g, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

/-- Morphisms between selections of single points are invertible. -/
theorem isIso_of_isSingle {y z : Selections x} (f : y ⟶ z) (hy : IsSingle y) (hz : IsSingle z) :
    IsIso f := by
  obtain ⟨i, hi⟩ := hy.exists_range_points
  obtain ⟨j, hj⟩ := hz.exists_range_points
  have h := nonempty_hom_iff.1 ⟨f⟩
  obtain rfl : j = i := by simpa [hi, hj] using h
  obtain ⟨g⟩ := nonempty_hom_iff.2 (hi.trans hj.symm).le
  exact ⟨g, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

end InfinityCat.LeftModuleApproximation
