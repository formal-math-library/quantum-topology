/-
The edges of a relative nerve.
-/
import Canon.Export.Higher.RelativeNerve

/-!
# The edges of a relative nerve

An edge of the nerve of `I` relative to a diagram `F` over a morphism `g : i ⟶ j` is given by a
vertex `x` of `F i` and an edge of `F j` that starts at the image of `x`.

## Main results

* `Published3.RelativeNerveEdge.mk`: the edge with given vertex and edge.
* `Published3.RelativeNerveEdge.eq_mk`: every edge over `g` is of this form.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace Published3
namespace RelativeNerveEdge

open Export (relativeNerve RelativeNerveSimplex)

noncomputable section

variable {I : Type u} [SmallCategory I] {F : I ⥤ SSet.{u}}

/-- Transport along an identity of a chain is heterogeneously trivial. -/
theorem map_map_heq {n : ℕ} (c : ComposableArrows I n) {a b : Fin (n + 1)} (hab : a = b)
    (le : a ≤ b) {k : SimplexCategoryᵒᵖ} (y : (F.obj (c.obj a)).obj k) :
    (F.map (c.map (homOfLE le))).app k y ≍ y := by
  subst hab
  refine heq_of_eq ((congrArg (fun f => (F.map f).app k y) (c.map_id a)).trans ?_)
  rw [F.map_id]
  rfl

variable {i j : I} (g : i ⟶ j) (x : (F.obj i) _⦋0⦌) (e : (F.obj j) _⦋1⦌)

/-- The component at `θ` of the edge over `g` given by `x` and `e`, where `t` is the last value of
`θ`. -/
def component {k : SimplexCategory} (θ : k ⟶ ⦋1⦌) (t : Fin 2) :
    (F.obj ((ComposableArrows.mk₁ g).obj t)).obj (op k) :=
  match t with
  | 0 => (F.obj i).map (SimplexCategory.const k ⦋0⦌ 0).op x
  | 1 => (F.obj j).map θ.op e

/-- The components are compatible with restriction. -/
theorem component_compat (h : (F.obj j).δ 1 e = (F.map g).app _ x) {k l : SimplexCategory}
    (ψ : l ⟶ k) (θ : k ⟶ ⦋1⦌) (t' t : Fin 2)
    (ht' : θ.toOrderHom (ψ.toOrderHom (Fin.last l.len)) = t') (htt : t' ≤ t) :
    (F.map ((ComposableArrows.mk₁ g).map (homOfLE htt))).app (op l) (component g x e (ψ ≫ θ) t') =
      (F.obj ((ComposableArrows.mk₁ g).obj t)).map ψ.op (component g x e θ t) := by
  match t', t, htt with
  | 0, 0, _ =>
    refine (congrArg (fun f => (F.map f).app (op l) _) ((ComposableArrows.mk₁ g).map_id 0)).trans ?_
    rw [F.map_id]
    exact (F.obj i).map_comp_apply (SimplexCategory.const k ⦋0⦌ 0).op ψ.op x
  | 1, 1, _ =>
    refine (congrArg (fun f => (F.map f).app (op l) _) ((ComposableArrows.mk₁ g).map_id 1)).trans ?_
    rw [F.map_id]
    exact (F.obj j).map_comp_apply θ.op ψ.op e
  | 0, 1, _ =>
    change (F.map g).app (op l) ((F.obj i).map (SimplexCategory.const l ⦋0⦌ 0).op x) =
      (F.obj j).map ψ.op ((F.obj j).map θ.op e)
    rw [NatTrans.naturality_apply, ← h, ← Functor.map_comp_apply]
    change (F.obj j).map _ ((F.obj j).map _ e) = _
    rw [← Functor.map_comp_apply]
    refine congrArg (fun f : l ⟶ ⦋1⦌ => (F.obj j).map f.op e) ?_
    ext a
    have ha : (ψ ≫ θ).toOrderHom a ≤ 0 := ht' ▸ (ψ ≫ θ).toOrderHom.monotone (Fin.le_last a)
    exact congrArg Fin.val (Fin.le_zero_iff.1 ha).symm

/-- The edge over `g` given by a vertex `x` and an edge `e` that starts at the image of `x`. -/
def mk (h : (F.obj j).δ 1 e = (F.map g).app _ x) : RelativeNerveSimplex F ⦋1⦌ where
  chain := ComposableArrows.mk₁ g
  family _ θ := component g x e θ _
  compat _ _ ψ θ := component_compat g x e h ψ θ _ _ rfl (θ.toOrderHom.monotone (Fin.le_last _))

/-- The component of the edge at the vertex `0`. -/
theorem family_δ_one_mk (h : (F.obj j).δ 1 e = (F.map g).app _ x) :
    (mk g x e h).family ⦋0⦌ (𝟙 _ ≫ SimplexCategory.δ 1) = x := by
  have h₀ : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := by
    ext a
    exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
  change (F.obj i).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x
  rw [h₀]
  exact (F.obj i).map_id_apply _ _

/-- The component of the edge at the whole of `[1]`. -/
theorem family_id_mk (h : (F.obj j).δ 1 e = (F.map g).app _ x) :
    (mk g x e h).family ⦋1⦌ (𝟙 _) = e :=
  (F.obj j).map_id_apply _ _

variable {g x e} in
/-- Every edge over `g` is given by its components at the vertex `0` and at the whole of `[1]`. -/
theorem eq_mk (h : (F.obj j).δ 1 e = (F.map g).app _ x) {s : RelativeNerveSimplex F ⦋1⦌}
    (hc : s.chain = ComposableArrows.mk₁ g) (hx : s.family ⦋0⦌ (𝟙 _ ≫ SimplexCategory.δ 1) ≍ x)
    (he : s.family ⦋1⦌ (𝟙 _) ≍ e) : s = mk g x e h := by
  obtain ⟨c, f, hf⟩ := s
  change c = _ at hc
  subst hc
  obtain rfl : f ⦋0⦌ (𝟙 _ ≫ SimplexCategory.δ 1) = x := eq_of_heq hx
  obtain rfl : f ⦋1⦌ (𝟙 _) = e := eq_of_heq he
  refine RelativeNerveSimplex.ext rfl (heq_of_eq (funext fun k => funext fun θ => ?_))
  change f k θ = component g _ _ θ _
  obtain hθ | hθ : θ.toOrderHom (Fin.last k.len) = 0 ∨ θ.toOrderHom (Fin.last k.len) = 1 := by
    generalize θ.toOrderHom (Fin.last k.len) = t
    fin_cases t <;> simp
  · obtain rfl : SimplexCategory.const k ⦋0⦌ 0 ≫ 𝟙 _ ≫ SimplexCategory.δ 1 = θ := by
      ext a
      have ha : θ.toOrderHom a ≤ 0 := hθ ▸ θ.toOrderHom.monotone (Fin.le_last a)
      exact congrArg Fin.val (Fin.le_zero_iff.1 ha).symm
    refine eq_of_heq (HEq.trans (map_map_heq (ComposableArrows.mk₁ g) rfl le_rfl _).symm ?_)
    exact heq_of_eq (hf ⦋0⦌ k (SimplexCategory.const k ⦋0⦌ 0) (𝟙 _ ≫ SimplexCategory.δ 1))
  · have h₁ : component (F := F) g (f ⦋0⦌ (𝟙 _ ≫ SimplexCategory.δ 1)) (f ⦋1⦌ (𝟙 _)) θ
        (θ.toOrderHom (Fin.last k.len)) ≍ (F.obj j).map θ.op (f ⦋1⦌ (𝟙 _)) := by
      rw [hθ]
      rfl
    refine eq_of_heq (HEq.trans ?_ h₁.symm)
    refine HEq.trans ?_ (heq_of_eq (hf ⦋1⦌ k θ (𝟙 _)))
    refine HEq.trans ?_ (map_map_heq _ hθ _ _).symm
    exact (congr_arg_heq (f k) (Category.comp_id θ)).symm

end

end RelativeNerveEdge
end Published3
