import Canon.InfinityCat.PrLTensor
import Canon.Lemmas.InfinityCat.CoherentSubcategory

/-!
# The operad of presentable infinity-categories as a subcategory

The operad `PrLTensor` is the subcategory of the Cartesian operad of infinity-categories on the
families of presentable infinity-categories and on the maps whose functors preserve small colimits
separately in each variable: its simplices are the simplices of the Cartesian operad with such
vertices and such edges.

## Main results

* `CoherentNerve.path_induction`: every path is a composite of paths without intermediate vertices.
* `InfinityCat.PrLTensor.inclusion_app_injective` and
  `InfinityCat.PrLTensor.mem_range_inclusion_iff`: the operad as a subcategory.
-/

universe w v u

open CategoryTheory Simplicial SimplicialCategory Opposite SSet

namespace CoherentNerve

/-- A property of the paths in a finite linear order that holds for the paths without intermediate
vertices and for composites of paths with the property holds for all paths. -/
theorem path_induction {J : Type v} [LinearOrder J] [Finite J]
    {Q : ∀ ⦃i j : SimplicialThickening J⦄, (i ⟶ j) → Prop}
    (edge : ∀ (i j : J) (h : i ≤ j), Q (edgePath i j h))
    (comp : ∀ ⦃i j k : SimplicialThickening J⦄ (p : i ⟶ j) (q : j ⟶ k), Q p → Q q → Q (p ≫ q))
    {i j : SimplicialThickening J} (p : i ⟶ j) : Q p := by
  obtain ⟨i⟩ := i
  obtain ⟨j⟩ := j
  induction i using (wellFounded_gt (α := J)).induction with
  | _ i ih =>
    rcases eq_or_ne i j with rfl | hij
    · have : p = edgePath i i le_rfl := SimplicialThickening.hom_ext _ _ _ _ fun k =>
        ⟨fun hk => Or.inl ((p.le_right k hk).antisymm (p.left_le k hk)), fun hk => by
          rcases hk with rfl | rfl <;> exact p.left⟩
      exact this ▸ edge _ _ _
    · obtain ⟨k, ⟨hk, hki⟩, hmin⟩ := (wellFounded_lt (α := J)).has_min {k | k ∈ p.I ∧ k ≠ i}
        ⟨j, p.right, hij.symm⟩
      have hlt : i < k := (p.left_le k hk).lt_of_ne hki.symm
      let q : SimplicialThickening.mk k ⟶ ⟨j⟩ :=
        { I := {l | l ∈ p.I ∧ k ≤ l}
          left := ⟨hk, le_rfl⟩
          right := ⟨p.right, p.le_right k hk⟩
          left_le := fun l hl => hl.2
          le_right := fun l hl => p.le_right l hl.1 }
      have : p = edgePath i k hlt.le ≫ q := SimplicialThickening.hom_ext _ _ _ _ fun l => by
        constructor
        · intro hl
          by_cases hli : l = i
          · exact Or.inl (Or.inl hli)
          · exact Or.inr ⟨hl, not_lt.1 fun h => hmin l ⟨hl, hli⟩ h⟩
        · rintro ((rfl | rfl) | hl)
          exacts [p.left, hk, hl.1]
      exact this ▸ comp _ _ (edge _ _ _) (ih k hlt q)

end CoherentNerve

namespace InfinityCat

/-- The vertices of the mapping objects of the operad are the morphisms whose operations preserve
small colimits separately. -/
private theorem isMultilinear_vertex {X Y : PresentableFamily.{w, u}}
    {y : (sHom X.toCatFamily Y.toCatFamily) _⦋0⦌}
    (hy : y ∈ (PresentableFamily.subcategory.{w, u}.hom X Y).obj (op ⦋0⦌)) :
    PresentableFamily.IsMultilinear.{w} ((homEquiv' _ _).symm y) := by
  have h := hy (𝟙 _)
  rwa [op_id, Functor.map_id_apply] at h

/-- A coherent diagram of families of infinity-categories is one of presentable infinity-categories
exactly when the members of its families are presentable and the functors along its edges preserve
small colimits separately in each variable. -/
theorem PresentableFamily.exists_comp_inclusion_eq_iff {J : Type u} [LinearOrder J] [Finite J]
    (S : EnrichedFunctor SSet.{u} (SimplicialThickening J) CatFamily.{u}) :
    (∃ T : EnrichedFunctor SSet.{u} (SimplicialThickening J) subcategory.{w, u}.Obj,
      T.comp SSet subcategory.{w, u}.inclusion = S) ↔
      (∀ (a : J) (k : Fin (S.obj ⟨a⟩).card), IsPresentable.{w} ((S.obj ⟨a⟩).member k)) ∧
        ∀ (a b : J) (h : a ≤ b),
          IsMultilinear.{w} ((CoherentNerve.underlying S).map (CoherentNerve.edgePath a b h)) := by
  constructor
  · rintro ⟨T, rfl⟩
    refine ⟨fun a k => ((T.obj ⟨a⟩).2 k).isPresentable, fun a b h => ?_⟩
    rw [CoherentNerve.underlying_map]
    exact isMultilinear_vertex
      ((T.map ⟨a⟩ ⟨b⟩).app _ (homEquiv' _ _ (CoherentNerve.edgePath a b h))).2
  · rintro ⟨h₀, h₁⟩
    refine CoherentNerve.exists_comp_eq (G := subcategory.{w, u}.inclusion)
      (fun X Y d => Subtype.val_injective) S
      (fun a => ⟨_, fun k => ⟨(S.obj ⟨a⟩).member k, inferInstance, h₀ a k⟩⟩) (fun _ => rfl)
      fun a b d s => ⟨⟨(S.map ⟨a⟩ ⟨b⟩).app d s, fun v => ?_⟩, rfl⟩
    let p : (SimplicialThickening.mk a) ⟶ ⟨b⟩ :=
      (show ComposableArrows _ 0 from (CoherentNerve.Chains a b).map v.op s).obj 0
    have hp : (CoherentNerve.Chains a b).map v.op s = homEquiv' _ _ p := ComposableArrows.ext₀ rfl
    have h : IsMultilinear.{w} ((CoherentNerve.underlying S).map p) :=
      CoherentNerve.path_induction (Q := fun _ _ q =>
        IsMultilinear.{w} ((CoherentNerve.underlying S).map q)) h₁
        (fun _ _ _ p q hp hq => by
          rw [Functor.map_comp]
          exact isMultilinear_comp hp hq) p
    rw [CoherentNerve.underlying_map, ← hp, NatTrans.naturality_apply] at h
    exact h

namespace PrLTensor

/-- Different simplices of the operad of presentable infinity-categories are different in the
Cartesian operad. -/
theorem inclusion_app_injective (d : SimplexCategoryᵒᵖ) :
    Function.Injective (PrLTensor.inclusion.{w, u}.app d) := by
  refine CoherentNerve.comp_injective (G := PresentableFamily.subcategory.{w, u}.inclusion) ?_
    fun X Y d => Subtype.val_injective
  rintro ⟨m, C⟩ ⟨n, D⟩ h
  obtain rfl : m = n := congrArg Sigma.fst h
  refine congrArg (Sigma.mk m) (funext fun i => Subtype.ext ?_)
  exact congrArg (ObjectProperty.FullSubcategory.obj (P := SSet.Quasicategory))
    (congrFun (eq_of_heq (Sigma.mk.inj h).2) i)

/-- **The operad as a subcategory.**  A simplex of the Cartesian operad belongs to the operad of
presentable infinity-categories exactly when the members of its families are presentable and the
functors along its edges preserve small colimits separately in each variable. -/
theorem mem_range_inclusion_iff {n : ℕ} (S : CatInftyTimes.{u} _⦋n⦌) :
    S ∈ Set.range (PrLTensor.inclusion.{w, u}.app (op ⦋n⦌)) ↔
      (∀ (i : ULift.{u} (Fin (n + 1))) (k : Fin (CatFamily.card (EnrichedFunctor.obj S ⟨i⟩))),
        IsPresentable.{w} (CatFamily.member (EnrichedFunctor.obj S ⟨i⟩) k)) ∧
      ∀ (i j : ULift.{u} (Fin (n + 1))) (h : i ≤ j), PresentableFamily.IsMultilinear.{w}
        ((CoherentNerve.underlying S).map (CoherentNerve.edgePath i j h)) :=
  PresentableFamily.exists_comp_inclusion_eq_iff S

end PrLTensor

end InfinityCat
