import Canon.Lemmas.InfinityCat.Generation.DiscreteCoproducts
import Canon.Lemmas.InfinityCat.Limits.FinalConeUnique
import Canon.Lemmas.InfinityCat.Limits.LimitHomotopyCategory

/-!
# Limits of discrete diagrams in the homotopy category

Edges `e s` out of a vertex `x` form a product in the homotopy category when composition with
them identifies the morphisms into `x` with the families of morphisms into their targets.  The
edges of a final cone on a discrete diagram form a product, and where a final cone exists a cone
whose edges form a product is final.

## Main definitions and results

* `InfinityCat.DiscreteDiagram.IsHomotopyProduct`: products in the homotopy category.
* `InfinityCat.DiscreteDiagram.isHomotopyProduct_of_isFinalCone`: from final cones.
* `InfinityCat.DiscreteDiagram.isFinalCone_of_isHomotopyProduct`: and back.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat.DiscreteDiagram

open MapEdge (cls mapVertex component)

variable {S : Type u} {C : SSet.{u}}

/-- Edges out of `x` form a product in the homotopy category: a family of morphisms from any
vertex to their targets is the composite of one morphism into `x` with their classes. -/
def IsHomotopyProduct {x : C _⦋0⦌} {a : S → C _⦋0⦌} (e : ∀ s, Edge x (a s)) : Prop :=
  ∀ w : C _⦋0⦌, Function.Bijective
    fun (v : Truncated.HomotopyCategory.mk (V := (truncation 2).obj C) w ⟶
        Truncated.HomotopyCategory.mk x) (s : S) =>
      v ≫ Truncated.HomotopyCategory.homMk (e s).toTruncated

/-- A family of edges out of `x` is a cone on the discrete diagram of their targets. -/
theorem exists_cone {x : C _⦋0⦌} {a : S → C _⦋0⦌} (e : ∀ s, Edge x (a s)) :
    ∃ (h : sset S ⊗ Δ[1] ⟶ C) (h₀ : ι₀ ≫ h = SSet.const x) (h₁ : ι₁ ≫ h = hom a),
      ∀ s, (component h h₀ h₁ s).edge = (e s).edge := by
  obtain ⟨h, h₀, h₁, hh⟩ := exists_homotopy (p := (SSet.const x : sset S ⟶ C)) (q := hom a)
    fun s => Edge.mk (e s).edge ((e s).src_eq.trans (SSet.const_app_vertex _ _).symm)
      ((e s).tgt_eq.trans (hom_app_zero a s).symm)
  exact ⟨h, h₀, h₁, fun s => congrArg Edge.edge (hh s)⟩

/-- Renaming the ends of edges keeps products. -/
theorem IsHomotopyProduct.congr {x x' : C _⦋0⦌} {a a' : S → C _⦋0⦌} {e : ∀ s, Edge x (a s)}
    {e' : ∀ s, Edge x' (a' s)} (he : IsHomotopyProduct e) (hx : x' = x) (ha : ∀ s, a' s = a s)
    (hee : ∀ s, (e' s).edge = (e s).edge) : IsHomotopyProduct e' := by
  subst hx
  obtain rfl : a' = a := funext ha
  obtain rfl : e' = e := funext fun s => SSet.Edge.ext (hee s)
  exact he

variable [Quasicategory C] {x : C _⦋0⦌} {a : S → C _⦋0⦌} {h : sset S ⊗ Δ[1] ⟶ C}
  {h₀ : ι₀ ≫ h = SSet.const x} {h₁ : ι₁ ≫ h = hom a} {e : ∀ s, Edge x (a s)}

/-- The edges of a cone after an edge into its apex are the composites with its edges. -/
theorem homMk_edgeAt_of_constCls_comp (he : ∀ s, (component h h₀ h₁ s).edge = (e s).edge)
    {w : C _⦋0⦌} (u : Edge w x) {c : sset S ⊗ Δ[1] ⟶ C} (c₀ : ι₀ ≫ c = SSet.const w)
    (c₁ : ι₁ ≫ c = hom a) (hc : constCls (sset S) u ≫ cls h h₀ h₁ = cls c c₀ c₁) (s : S) :
    Truncated.HomotopyCategory.homMk (edgeAt c s (a := w) (b := a s)
        (by rw [c₀, SSet.const_app_vertex]) (by rw [c₁]; exact hom_app_zero a s)).toTruncated =
      Truncated.HomotopyCategory.homMk u.toTruncated ≫
        Truncated.HomotopyCategory.homMk (e s).toTruncated := by
  have hu : edgeAt (constEdge (sset S) u) s (a := w) (b := x)
      (by rw [ι₀_constEdge, SSet.const_app_vertex]) (by rw [ι₁_constEdge, SSet.const_app_vertex]) =
        u := by
    refine SSet.Edge.ext ((congrArg SSet.yonedaEquiv ?_).trans
      (Equiv.apply_symm_apply SSet.yonedaEquiv u.edge))
    rw [constEdge, ← Category.assoc, lift_snd, Category.id_comp]
  have hh : edgeAt h s (a := x) (b := a s) (by rw [h₀, SSet.const_app_vertex])
      (by rw [h₁]; exact hom_app_zero a s) = e s := SSet.Edge.ext (he s)
  refine (homMk_edgeAt_comp (x := w) (y := x) (z := a s) hc s ?_ ?_ ?_ ?_ ?_ ?_).symm.trans ?_
  · rw [ι₀_constEdge, SSet.const_app_vertex]
  · rw [ι₁_constEdge, SSet.const_app_vertex]
  · rw [h₀, SSet.const_app_vertex]
  · rw [h₁]; exact hom_app_zero a s
  · rw [hu, hh]

/-- **The edges of a final cone on a discrete diagram form a product in the homotopy
category.** -/
theorem isHomotopyProduct_of_isFinalCone
    (he : ∀ s, (component h h₀ h₁ s).edge = (e s).edge) (hh : IsFinalCone h x) :
    IsHomotopyProduct e := by
  intro w
  constructor
  · intro v v' hv
    obtain ⟨u, rfl⟩ := TwoCells.exists_homMk_eq v
    obtain ⟨u', rfl⟩ := TwoCells.exists_homMk_eq v'
    obtain ⟨c, c₀, c₁, hc⟩ := MapEdge.exists_cls_eq (constCls (sset S) u ≫ cls h h₀ h₁)
    obtain ⟨c', c₀', c₁', hc'⟩ := MapEdge.exists_cls_eq (constCls (sset S) u' ≫ cls h h₀ h₁)
    refine hh.homMk_eq_of_constCls_comp_eq h₀ h₁ u u' (hc.symm.trans (Eq.trans ?_ hc'))
    refine cls_eq_of_forall c₀ c₁ c₀' c₁' fun s => ?_
    exact homMk_eq_of_edge_eq (SSet.const_app_vertex _ _) (hom_app_zero a s) rfl rfl
      ((homMk_edgeAt_of_constCls_comp he u c₀ c₁ hc.symm s).trans ((congrFun hv s).trans
        (homMk_edgeAt_of_constCls_comp he u' c₀' c₁' hc'.symm s).symm))
  · intro m
    choose d hd using fun s => TwoCells.exists_homMk_eq (m s)
    obtain ⟨c, c₀, c₁, hcd⟩ := exists_cone d
    obtain ⟨u, hu⟩ := hh.exists_constCls_comp_cls_eq h₀ h₁ (cls c c₀ c₁)
    refine ⟨Truncated.HomotopyCategory.homMk u.toTruncated, funext fun s => ?_⟩
    refine ((homMk_edgeAt_of_constCls_comp he u c₀ c₁ hu s).symm.trans ?_).trans (hd s)
    exact congrArg (fun z => Truncated.HomotopyCategory.homMk z.toTruncated)
      (SSet.Edge.ext (hcd s) : edgeAt c s (a := w) (b := a s) _ _ = d s)

/-- **A cone whose edges form a product in the homotopy category is final**, as soon as some cone
on its diagram is. -/
theorem isFinalCone_of_isHomotopyProduct
    (he : ∀ s, (component h h₀ h₁ s).edge = (e s).edge) (hprod : IsHomotopyProduct e)
    {c : sset S ⊗ Δ[1] ⟶ C} {y : C _⦋0⦌} (c₁ : ι₁ ≫ c = hom a) (c₀ : ι₀ ≫ c = SSet.const y)
    (hc : IsFinalCone c y) : IsFinalCone h x := by
  let e' : ∀ s, Edge y (a s) := fun s => edgeAt c s (by rw [c₀, SSet.const_app_vertex])
    (by rw [c₁]; exact hom_app_zero a s)
  have he' : ∀ s, (component c c₀ c₁ s).edge = (e' s).edge := fun s => rfl
  have hprod' := isHomotopyProduct_of_isFinalCone he' hc
  obtain ⟨u, hu⟩ := hc.exists_constCls_comp_cls_eq c₀ c₁ (cls h h₀ h₁)
  have key : ∀ s, Truncated.HomotopyCategory.homMk u.toTruncated ≫
      Truncated.HomotopyCategory.homMk (e' s).toTruncated =
        Truncated.HomotopyCategory.homMk (e s).toTruncated := fun s => by
    refine (homMk_edgeAt_of_constCls_comp he' u h₀ h₁ hu s).symm.trans ?_
    exact congrArg (fun z => Truncated.HomotopyCategory.homMk z.toTruncated)
      (SSet.Edge.ext (he s) : edgeAt h s (a := x) (b := a s) _ _ = e s)
  obtain ⟨v, hv⟩ := (hprod y).2 fun s => Truncated.HomotopyCategory.homMk (e' s).toTruncated
  have hvu : v ≫ Truncated.HomotopyCategory.homMk u.toTruncated = 𝟙 _ :=
    (hprod' y).1 (funext fun s => by
      change (v ≫ _) ≫ _ = 𝟙 _ ≫ _
      rw [Category.assoc, key, Category.id_comp]
      exact congrFun hv s)
  have huv : Truncated.HomotopyCategory.homMk u.toTruncated ≫ v = 𝟙 _ :=
    (hprod x).1 (funext fun s => by
      change (_ ≫ v) ≫ _ = 𝟙 _ ≫ _
      rw [Category.assoc, Category.id_comp, show v ≫ _ = _ from congrFun hv s, key])
  obtain ⟨c', rfl, hy, -⟩ := hc.exists_isStronglyFinal c₀ c₁
  obtain ⟨h', rfl, hx⟩ := exists_coneCylinder_eq h x h₀ h₁
  obtain ⟨d, hd⟩ := exists_edge_of_constCls_comp_cls_eq hx hy u hu
  obtain ⟨I⟩ := SSet.nonempty_invStruct_of_isIso_homMk u ⟨v, huv, hvu⟩
  subst hx hy
  exact (hc.iff_of_edge (.inl d)).2
    (isInvertibleEdge_of_edge_eq (f := u) hd.symm (isInvertibleEdge_of_invStruct I))

end InfinityCat.DiscreteDiagram

end
