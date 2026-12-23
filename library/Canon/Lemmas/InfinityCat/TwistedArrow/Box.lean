import Canon.Lemmas.InfinityCat.TwistedArrow.Copy
import Canon.Lemmas.InfinityCat.TwistedArrow.ToggleAnodyne

/-!
# Boxes in doubled simplices

For a simplicial subset `A` of `Δ[m]` the box is the part of the doubled simplex of the simplices
lying over `A` or in the second half, or, on request, in the first half. A map `A ⟶ sd X` with
compatible simplices on the halves is a map from the box to `X`: this turns lifting problems for
twisted arrows into extension problems in `X`.

## Main definitions and results

* `SSet.TwistedArrow.box`: the part.
* `SSet.TwistedArrow.IsValue`, `SSet.TwistedArrow.exists_boxMap`: the map on it.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace SimplexCategory

/-- The vertices of which a map to a doubled simplex meets a copy. -/
noncomputable def levelSet {d m : SimplexCategory} (y : d ⟶ edgewise.obj m) :
    Finset (Fin (m.len + 1)) := by
  classical exact Finset.univ.filter fun a =>
    ∃ i, leftCopy a = y.toOrderHom i ∨ rightCopy a = y.toOrderHom i

/-- Membership in the set of levels. -/
lemma mem_levelSet {d m : SimplexCategory} {y : d ⟶ edgewise.obj m} {a : Fin (m.len + 1)} :
    a ∈ levelSet y ↔ ∃ i, leftCopy a = y.toOrderHom i ∨ rightCopy a = y.toOrderHom i := by
  classical simp [levelSet]

/-- The set of levels is nonempty. -/
lemma levelSet_nonempty {d m : SimplexCategory} (y : d ⟶ edgewise.obj m) :
    (levelSet y).Nonempty := by
  rcases exists_copy (y.toOrderHom 0) with ⟨a, ha⟩ | ⟨a, ha⟩
  · exact ⟨a, mem_levelSet.2 ⟨0, Or.inl ha⟩⟩
  · exact ⟨a, mem_levelSet.2 ⟨0, Or.inr ha⟩⟩

end SimplexCategory

namespace SSet.TwistedArrow

open SimplexCategory

/-- Restriction of a simplex along a composite. -/
lemma map_comp_op (X : SSet.{u}) {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c)
    (x : X.obj (op c)) : X.map (f ≫ g).op x = X.map f.op (X.map g.op x) :=
  Functor.map_comp_apply X g.op f.op x

variable {m : ℕ}

/-- The simplices lying over `A`, those in the second half, and, if `left` holds, those in the
first half. -/
def box (A : (Δ[m] : SSet.{u}).Subcomplex) (left : Prop) :
    (Δ[(edgewise.obj ⦋m⦌).len] : SSet.{u}).Subcomplex where
  obj d := {y |
    (left ∧ ∀ i, ∃ a, leftCopy (m := ⦋m⦌) a = stdSimplex.asOrderHom y i) ∨
    (∀ i, ∃ a, rightCopy (m := ⦋m⦌) a = stdSimplex.asOrderHom y i) ∨
    ∃ (l : SimplexCategory) (f : l ⟶ ⦋m⦌), StrictMono f.toOrderHom ∧
      stdSimplex.objEquiv.symm f ∈ A.obj (op l) ∧
      ∀ i a, leftCopy a = stdSimplex.asOrderHom y i ∨
        rightCopy a = stdSimplex.asOrderHom y i → ∃ c, f.toOrderHom c = a}
  map g y hy := by
    rcases hy with ⟨hl, h⟩ | h | ⟨l, f, hf, hA, h⟩
    · exact Or.inl ⟨hl, fun i => h _⟩
    · exact Or.inr (Or.inl fun i => h _)
    · exact Or.inr (Or.inr ⟨l, f, hf, hA, fun i => h _⟩)

/-- The value on a simplex of the box prescribed by a map `A ⟶ sd X` and the two halves. -/
def IsValue {A : (Δ[m] : SSet.{u}).Subcomplex} {X : SSet.{u}} (left : Prop)
    (a : (A : SSet.{u}) ⟶ edgewiseSubdivision.obj X) (bL bR : X.obj (op ⦋m⦌))
    {d : SimplexCategory} (y : d ⟶ edgewise.obj ⦋m⦌) (v : X.obj (op d)) : Prop :=
  (∃ (l : SimplexCategory) (f : l ⟶ ⦋m⦌) (_ : StrictMono f.toOrderHom)
      (hA : stdSimplex.objEquiv.symm f ∈ A.obj (op l)) (z : d ⟶ edgewise.obj l),
      z ≫ edgewise.map f = y ∧
        v = X.map z.op (show X.obj (op (edgewise.obj l)) from a.app (op l) ⟨_, hA⟩)) ∨
    (left ∧ ∃ z : d ⟶ ⦋m⦌, z ≫ AugmentedSimplexCategory.inl' ⦋m⦌ ⦋m⦌ = y ∧
      v = X.map z.op bL) ∨
    ∃ z : d ⟶ ⦋m⦌, z ≫ AugmentedSimplexCategory.inr' ⦋m⦌ ⦋m⦌ = y ∧ v = X.map z.op bR

variable {A : (Δ[m] : SSet.{u}).Subcomplex} {left : Prop} {X : SSet.{u}}
  {a : (A : SSet.{u}) ⟶ edgewiseSubdivision.obj X} {bL bR : X.obj (op ⦋m⦌)}

/-- A prescribed value restricts to prescribed values. -/
lemma IsValue.map {d d' : SimplexCategory} (g : d' ⟶ d) {y : d ⟶ edgewise.obj ⦋m⦌}
    {v : X.obj (op d)} (hv : IsValue left a bL bR y v) :
    IsValue left a bL bR (g ≫ y) (X.map g.op v) := by
  rcases hv with ⟨l, f, hf, hA, z, rfl, rfl⟩ | ⟨hl, z, rfl, rfl⟩ | ⟨z, rfl, rfl⟩
  · exact Or.inl ⟨l, f, hf, hA, g ≫ z, Category.assoc _ _ _, (map_comp_op X _ _ _).symm⟩
  · exact Or.inr (Or.inl ⟨hl, g ≫ z, Category.assoc _ _ _, (map_comp_op X _ _ _).symm⟩)
  · exact Or.inr (Or.inr ⟨g ≫ z, Category.assoc _ _ _, (map_comp_op X _ _ _).symm⟩)

/-- Every simplex of the box has a prescribed value. -/
lemma exists_isValue {d : SimplexCategoryᵒᵖ}
    (y : (Δ[(edgewise.obj ⦋m⦌).len] : SSet.{u}).obj d) (hy : y ∈ (box A left).obj d) :
    ∃ v : X.obj d, IsValue left a bL bR (d := d.unop) (stdSimplex.objEquiv y) v := by
  rcases hy with ⟨hl, h⟩ | h | ⟨l, f, hf, hA, h⟩
  · obtain ⟨z, hz⟩ := exists_comp_eq_of_forall_mem_range
      (AugmentedSimplexCategory.inl' ⦋m⦌ ⦋m⦌) strictMono_inl' (stdSimplex.objEquiv y)
      fun i => by
        obtain ⟨c, hc⟩ := h i
        exact ⟨c.rev, hc⟩
    exact ⟨X.map z.op bL, Or.inr (Or.inl ⟨hl, z, hz, rfl⟩)⟩
  · obtain ⟨z, hz⟩ := exists_comp_eq_of_forall_mem_range
      (AugmentedSimplexCategory.inr' ⦋m⦌ ⦋m⦌) strictMono_inr' (stdSimplex.objEquiv y)
      fun i => by
        obtain ⟨c, hc⟩ := h i
        exact ⟨c, hc⟩
    exact ⟨X.map z.op bR, Or.inr (Or.inr ⟨z, hz, rfl⟩)⟩
  · obtain ⟨z, hz⟩ := exists_comp_edgewise_map_eq f hf (stdSimplex.objEquiv y) h
    exact ⟨_, Or.inl ⟨l, f, hf, hA, z, hz, rfl⟩⟩

/-- The values prescribed over two simplices of `A` agree. -/
lemma value_eq_of_comp_eq {l l' d : SimplexCategory} {f : l ⟶ ⦋m⦌} {f' : l' ⟶ ⦋m⦌}
    (hf : StrictMono f.toOrderHom) (hf' : StrictMono f'.toOrderHom)
    (hA : stdSimplex.objEquiv.symm f ∈ A.obj (op l))
    (hA' : stdSimplex.objEquiv.symm f' ∈ A.obj (op l')) (z : d ⟶ edgewise.obj l)
    (w : d ⟶ edgewise.obj l') (h : z ≫ edgewise.map f = w ≫ edgewise.map f') :
    X.map z.op (show X.obj (op (edgewise.obj l)) from a.app (op l) ⟨_, hA⟩) =
      X.map w.op (show X.obj (op (edgewise.obj l')) from a.app (op l') ⟨_, hA'⟩) := by
  set y := z ≫ edgewise.map f with hy
  have hcard : (levelSet y).card = (levelSet y).card - 1 + 1 :=
    (Nat.succ_pred_eq_of_pos (levelSet_nonempty y).card_pos).symm
  let g : ⦋(levelSet y).card - 1⦌ ⟶ ⦋m⦌ :=
    Hom.mk ((levelSet y).orderEmbOfFin hcard).toOrderHom
  have hg : StrictMono g.toOrderHom := fun _ _ hx =>
    ((levelSet y).orderEmbOfFin hcard).strictMono hx
  have hgy : ∀ c, g.toOrderHom c ∈ levelSet y := fun c => Finset.orderEmbOfFin_mem _ hcard c
  obtain ⟨p, hp⟩ := exists_comp_eq_of_forall_mem_range f hf g fun c => by
    obtain ⟨i, hi⟩ := mem_levelSet.1 (hgy c)
    exact exists_of_comp_edgewise_map f z i hi
  obtain ⟨p', hp'⟩ := exists_comp_eq_of_forall_mem_range f' hf' g fun c => by
    obtain ⟨i, hi⟩ := mem_levelSet.1 (hgy c)
    exact exists_of_comp_edgewise_map f' w i (h ▸ hi)
  obtain ⟨q, hq⟩ := exists_comp_edgewise_map_eq g hg y fun i c hc => by
    have := (Set.ext_iff.1 ((levelSet y).range_orderEmbOfFin hcard) c).2
      (mem_levelSet.2 ⟨i, hc⟩)
    exact this
  have hz : q ≫ edgewise.map p = z := by
    refine comp_injective _ (strictMono_edgewise_map _ hf) ?_
    rw [Category.assoc, ← Functor.map_comp, hp, hq]
  have hw : q ≫ edgewise.map p' = w := by
    refine comp_injective _ (strictMono_edgewise_map _ hf') ?_
    rw [Category.assoc, ← Functor.map_comp, hp', hq, h]
  have key : (A : SSet.{u}).map p.op (⟨_, hA⟩ : (A : SSet.{u}).obj (op l)) =
      (A : SSet.{u}).map p'.op (⟨_, hA'⟩ : (A : SSet.{u}).obj (op l')) := by
    refine Subtype.ext ?_
    change stdSimplex.objEquiv.symm (p ≫ f) = stdSimplex.objEquiv.symm (p' ≫ f')
    rw [hp, hp']
  have e := (NatTrans.naturality_apply a p.op (⟨_, hA⟩ : (A : SSet.{u}).obj (op l))).symm.trans
    ((congrArg (a.app (op _)) key).trans
      (NatTrans.naturality_apply a p'.op (⟨_, hA'⟩ : (A : SSet.{u}).obj (op l'))))
  rw [← hz, ← hw]
  exact ((map_comp_op X _ _ _).trans (congrArg (X.map q.op) e)).trans (map_comp_op X _ _ _).symm

/-- A prescribed value is unique when the halves are compatible with the values over `A`. -/
lemma IsValue.unique
    (hL : left → ∀ (l : SimplexCategory) (f : l ⟶ ⦋m⦌)
      (hA : stdSimplex.objEquiv.symm f ∈ A.obj (op l)),
      X.map (AugmentedSimplexCategory.inl' (rev.obj l) l).op
          (show X.obj (op (edgewise.obj l)) from a.app (op l) ⟨_, hA⟩) =
        X.map (rev.map f).op bL)
    (hR : ∀ (l : SimplexCategory) (f : l ⟶ ⦋m⦌)
      (hA : stdSimplex.objEquiv.symm f ∈ A.obj (op l)),
      X.map (AugmentedSimplexCategory.inr' l l).op
          (show X.obj (op (edgewise.obj l)) from a.app (op l) ⟨_, hA⟩) =
        X.map f.op bR)
    {d : SimplexCategory} {y : d ⟶ edgewise.obj ⦋m⦌} {v v' : X.obj (op d)}
    (hv : IsValue left a bL bR y v) (hv' : IsValue left a bL bR y v') : v = v' := by
  have hfL : ∀ (l : SimplexCategory) (f : l ⟶ ⦋m⦌)
      (hA : stdSimplex.objEquiv.symm f ∈ A.obj (op l)) (z : d ⟶ edgewise.obj l) (w : d ⟶ ⦋m⦌),
      left → z ≫ edgewise.map f = w ≫ AugmentedSimplexCategory.inl' ⦋m⦌ ⦋m⦌ →
        X.map z.op (show X.obj (op (edgewise.obj l)) from a.app (op l) ⟨_, hA⟩) =
          X.map w.op bL := fun l f hA z w hl h => by
    obtain ⟨z', rfl, rfl⟩ := exists_inl'_comp_eq f z w h
    exact ((map_comp_op X _ _ _).trans (congrArg (X.map z'.op) (hL hl l f hA))).trans
      (map_comp_op X _ _ _).symm
  have hfR : ∀ (l : SimplexCategory) (f : l ⟶ ⦋m⦌)
      (hA : stdSimplex.objEquiv.symm f ∈ A.obj (op l)) (z : d ⟶ edgewise.obj l) (w : d ⟶ ⦋m⦌),
      z ≫ edgewise.map f = w ≫ AugmentedSimplexCategory.inr' ⦋m⦌ ⦋m⦌ →
        X.map z.op (show X.obj (op (edgewise.obj l)) from a.app (op l) ⟨_, hA⟩) =
          X.map w.op bR := fun l f hA z w h => by
    obtain ⟨z', rfl, rfl⟩ := exists_inr'_comp_eq f z w h
    exact ((map_comp_op X _ _ _).trans (congrArg (X.map z'.op) (hR l f hA))).trans
      (map_comp_op X _ _ _).symm
  have hLR : ∀ z w : d ⟶ ⦋m⦌, z ≫ AugmentedSimplexCategory.inl' ⦋m⦌ ⦋m⦌ =
      w ≫ AugmentedSimplexCategory.inr' ⦋m⦌ ⦋m⦌ → False := fun z w h => by
    have e : leftCopy (m := ⦋m⦌) (z.toOrderHom 0).rev =
        rightCopy (m := ⦋m⦌) (w.toOrderHom 0) := by
      rw [leftCopy, Fin.rev_rev]
      exact congrArg (fun g : d ⟶ edgewise.obj ⦋m⦌ => g.toOrderHom 0) h
    exact (leftCopy_lt_rightCopy _ _).ne e
  rcases hv with ⟨l, f, hf, hA, z, rfl, rfl⟩ | ⟨hl, z, rfl, rfl⟩ | ⟨z, rfl, rfl⟩ <;>
    rcases hv' with ⟨l', f', hf', hA', w, h, rfl⟩ | ⟨hl', w, h, rfl⟩ | ⟨w, h, rfl⟩
  · exact value_eq_of_comp_eq hf hf' hA hA' z w h.symm
  · exact hfL l f hA z w hl' h.symm
  · exact hfR l f hA z w h.symm
  · exact (hfL l' f' hA' w z hl h).symm
  · rw [comp_injective _ strictMono_inl' h]
  · exact (hLR z w h.symm).elim
  · exact (hfR l' f' hA' w z h).symm
  · exact (hLR w z h).elim
  · rw [comp_injective _ strictMono_inr' h]

/-- Compatible data define a map on the box, taking the prescribed values. -/
theorem exists_boxMap
    (hL : left → ∀ (l : SimplexCategory) (f : l ⟶ ⦋m⦌)
      (hA : stdSimplex.objEquiv.symm f ∈ A.obj (op l)),
      X.map (AugmentedSimplexCategory.inl' (rev.obj l) l).op
          (show X.obj (op (edgewise.obj l)) from a.app (op l) ⟨_, hA⟩) =
        X.map (rev.map f).op bL)
    (hR : ∀ (l : SimplexCategory) (f : l ⟶ ⦋m⦌)
      (hA : stdSimplex.objEquiv.symm f ∈ A.obj (op l)),
      X.map (AugmentedSimplexCategory.inr' l l).op
          (show X.obj (op (edgewise.obj l)) from a.app (op l) ⟨_, hA⟩) =
        X.map f.op bR) :
    ∃ F : (box A left : SSet.{u}) ⟶ X,
      ∀ (d : SimplexCategoryᵒᵖ) (y : (box A left : SSet.{u}).obj d) (v : X.obj d),
        IsValue left a bL bR (d := d.unop) (stdSimplex.objEquiv y.1) v → F.app d y = v :=
  ⟨{ app := fun d => ↾fun y => (exists_isValue (a := a) (bL := bL) (bR := bR) y.1 y.2).choose
     naturality := fun d d' f => by
       apply ConcreteCategory.hom_ext
       intro y
       exact IsValue.unique hL hR (exists_isValue (a := a) (bL := bL) (bR := bR)
         ((box A left : SSet.{u}).map f y).1 ((box A left : SSet.{u}).map f y).2).choose_spec
         ((exists_isValue (a := a) (bL := bL) (bR := bR) y.1 y.2).choose_spec.map f.unop) },
    fun _ y _ hv => IsValue.unique hL hR (exists_isValue y.1 y.2).choose_spec hv⟩

/-- A map out of the doubled simplex restricts on a simplex of the box to the value of a map
that extends it. -/
lemma map_eq_of_extension {F : (box A left : SSet.{u}) ⟶ X}
    {G : Δ[(edgewise.obj ⦋m⦌).len] ⟶ X} (hG : (box A left).ι ≫ G = F) {d : SimplexCategory}
    (y : d ⟶ edgewise.obj ⦋m⦌) (hy : stdSimplex.objEquiv.symm y ∈ (box A left).obj (op d)) :
    X.map y.op (yonedaEquiv G) = F.app (op d) ⟨_, hy⟩ :=
  ((NatTrans.naturality_apply G y.op (stdSimplex.objEquiv.symm (𝟙 _))).symm.trans
    (congrArg (fun w => G.app (op d) (stdSimplex.objEquiv.symm w)) (Category.comp_id y))).trans
    (congrArg (fun φ : (box A left : SSet.{u}) ⟶ X => φ.app (op d) ⟨_, hy⟩) hG)

end SSet.TwistedArrow
