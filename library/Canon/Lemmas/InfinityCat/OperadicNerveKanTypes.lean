/-
Left Kan extensions from a simplicial subset of an operadic nerve, with values in sets.
-/
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.NerveTypeEdges
import Canon.Lemmas.InfinityCat.OperadicNerveOver

/-!
# Left Kan extension at an object, for values in sets

Let `C` be a topological category with underlying sets and maps `U`, in which the underlying
maps of the morphisms are injective, let `D` be a simplicial subset of the operadic nerve of
`C` that contains the edges between its vertices, and let `q : V ⟶ N(Fin_*)` be a map whose
underlying ∞-category is isomorphic to the nerve of the category of types.  Let `F` be a map
from the operadic nerve to `V` over the nerve of pointed finite sets that is, on the objects
and the morphisms of `C`, a functor `L` from `C` to types.

* `InfinityCat.OperadicNerve.isLeftKanExtendedAt_of_existsUnique_desc`: the map `F` is, at the
  object of `M`, a left Kan extension of its restriction to `D` as soon as the set `L M` is
  the colimit of the sets `L N` over the morphisms `N ⟶ M` from the objects `N` of `D`: every
  family of functions `L N → b`, one for every such morphism, that is compatible with the
  morphisms between the objects of `D` factors through exactly one function `L M → b`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite

namespace InfinityCat

namespace OperadicNerve

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  (hinj : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), Function.Injective (U.map f))

include hinj in
/-- **Left Kan extension at an object, for values in sets.**  Let the underlying ∞-category
of `q : V ⟶ N(Fin_*)` be isomorphic to the nerve of the category of types, and let `F` be a
map from the operadic nerve to `V` over the nerve of pointed finite sets that is the functor
`L` to types on the object `M` and on the morphisms of `C`.  Suppose that every family of
functions `γ N g : L N → b`, one for every morphism `g : N ⟶ M` from an object `N` of `D`,
that is compatible with the morphisms between such objects, factors through exactly one
function `L M → b`.  Then `F` is, at the object of `M`, a left Kan extension of its
restriction to `D`. -/
theorem isLeftKanExtendedAt_of_existsUnique_desc {V : SSet.{u + 1}} (q : V ⟶ NFin.{u + 1})
    (e : nerve (Type u) ≅ (underlying q : SSet.{u + 1})) (F : OperadicNerve U hC ⟶ V)
    (hq : F ≫ q = proj U hC) (L : C ⥤ Type u) (D : (OperadicNerve U hC).Subcomplex)
    (hfull : ∀ x : (OperadicNerve U hC) _⦋1⦌, (OperadicNerve U hC).δ 1 x ∈ D.obj (op ⦋0⦌) →
      (OperadicNerve U hC).δ 0 x ∈ D.obj (op ⦋0⦌) → x ∈ D.obj (op ⦋1⦌))
    {M : C} (m : (underlying (proj U hC) : SSet.{u + 1}) _⦋0⦌) (hm : m.1 = pt U hC M)
    (hF₀ : F.app _ (pt U hC M) =
      (underlying q).ι.app _ (e.hom.app (op ⦋0⦌) (nerveEquiv.symm (L.obj M))))
    (hF₁ : ∀ {N N' : C} (g : N ⟶ N'),
      F.app _ ((ofNerveUnderlying (U := U) (hC := hC) hinj).app (op ⦋1⦌)
        (ComposableArrows.mk₁ g)).1 =
          (underlying q).ι.app _ (e.hom.app (op ⦋1⦌) (ComposableArrows.mk₁ (L.map g))))
    (hL : ∀ (b : Type u)
      (γ : ∀ N : C, pt U hC N ∈ D.obj (op ⦋0⦌) → (N ⟶ M) → L.obj N → b),
      (∀ (N' N : C) (j : N' ⟶ N) (g : N ⟶ M) (hN' : pt U hC N' ∈ D.obj (op ⦋0⦌))
        (hN : pt U hC N ∈ D.obj (op ⦋0⦌)) (c : L.obj N'),
        γ N' hN' (j ≫ g) c = γ N hN g (L.map j c)) →
      ∃! f : L.obj M → b, ∀ (N : C) (hN : pt U hC N ∈ D.obj (op ⦋0⦌)) (g : N ⟶ M)
        (c : L.obj N), f (L.map g c) = γ N hN g c) :
    IsLeftKanExtendedAt q (proj U hC) D F m := by
  refine (isColimitCocone_subcomplexOverCocone_underlyingMap_iff m F hq).1 ?_
  refine (isColimitCocone_comp_iso_iff e.inv _ _).1 ?_
  -- the cocone in the nerve of the category of types
  let K : SSet.{u + 1} := (subcomplexOver (proj U hC) D m : SSet.{u + 1})
  let h₀ : K ⊗ Δ[1] ⟶ nerve (Type u) :=
    (subcomplexOverCocone (proj U hC) D m ≫ underlyingMap F hq) ≫ e.inv
  let x₀ : (nerve (Type u)) _⦋0⦌ := nerveEquiv.symm (L.obj M)
  have hval : ∀ {d : SimplexCategoryᵒᵖ} (y : (K ⊗ Δ[1]).obj d) (w : (nerve (Type u)).obj d),
      F.app d ((underlying (proj U hC)).ι.app d
        ((subcomplexOverCocone (proj U hC) D m).app d y)) =
        (underlying q).ι.app d (e.hom.app d w) → h₀.app d y = w := by
    intro d y w hy
    have h1 : (underlyingMap F hq).app d ((subcomplexOverCocone (proj U hC) D m).app d y) =
        e.hom.app d w := Subtype.ext hy
    exact (congrArg (e.inv.app d) h1).trans
      (congrArg (fun ψ : nerve (Type u) ⟶ nerve (Type u) => ψ.app d w) e.hom_inv_id)
  have hm₀ : e.inv.app _ ((underlyingMap F hq).app _ m) = x₀ := by
    have h1 : (underlyingMap F hq).app _ m = e.hom.app _ x₀ :=
      Subtype.ext ((congrArg (F.app _) hm).trans hF₀)
    exact (congrArg (e.inv.app _) h1).trans
      (congrArg (fun ψ : nerve (Type u) ⟶ nerve (Type u) => ψ.app _ x₀) e.hom_inv_id)
  rw [hm₀]
  have hleg : ∀ {N : C} (g : N ⟶ M) (hN : pt U hC N ∈ D.obj (op ⦋0⦌)),
      h₀.app _ ((K.σ 0 (overVertex hinj D m hm g hN), yonedaEquiv (𝟙 Δ[1])) :
        (K ⊗ Δ[1]) _⦋1⦌) = ComposableArrows.mk₁ (L.map g) := fun g hN => hval _ _ (by
      rw [subcomplexOverCocone_app_overVertex]
      exact hF₁ g)
  have hx₀ : ι₁ ≫ h₀ = const x₀ := by
    change ι₁ ≫ (subcomplexOverCocone (proj U hC) D m ≫ underlyingMap F hq) ≫ e.inv = _
    rw [← Category.assoc, ← Category.assoc, ι₁_subcomplexOverCocone, const_comp, const_comp, hm₀]
  obtain ⟨a, α, ha, hα, -⟩ := exists_legs_of_cocone.{u, u + 1} h₀ rfl x₀ hx₀
  obtain rfl : L.obj M = a := nerveEquiv.symm.injective ha
  refine (isColimitCocone_nerve_iff_of_legs.{u, u + 1} h₀ rfl hx₀ hα).2 fun b β hβ => ?_
  -- the leg at the vertex of a morphism is the map that `L` gives
  have key1 : ∀ (N : C) (g : N ⟶ M) (hN : pt U hC N ∈ D.obj (op ⦋0⦌)),
      ∃ hT : nerveEquiv ((ι₀ ≫ h₀).app _ (overVertex hinj D m hm g hN)) = L.obj N,
        ∀ x, α (overVertex hinj D m hm g hN) x = L.map g (cast hT x) := by
    intro N g hN
    obtain ⟨hA, hB, hx⟩ := cast_apply_of_mk₁_eq
      ((hα (overVertex hinj D m hm g hN)).symm.trans (hleg g hN))
    exact ⟨hA, fun x => hx x⟩
  choose hT hαT using key1
  -- the transition along the edge of a composable pair of morphisms
  have key2 : ∀ {N' N : C} (j : N' ⟶ N) (g : N ⟶ M) (hN' : pt U hC N' ∈ D.obj (op ⦋0⦌))
      (hN : pt U hC N ∈ D.obj (op ⦋0⦌)) (c : L.obj N'),
      β (overVertex hinj D m hm (j ≫ g) hN') (cast (hT N' (j ≫ g) hN').symm c) =
        β (overVertex hinj D m hm g hN) (cast (hT N g hN).symm (L.map j c)) := by
    intro N' N j g hN' hN c
    obtain ⟨E, hE⟩ := exists_edge_overVertex hinj D m hm hfull j g hN' hN
    have h2 : (ι₀ ≫ h₀).app _ E.edge = ComposableArrows.mk₁ (L.map j) := by
      refine hval _ _ ?_
      have h3 : (subcomplexOverCocone (proj U hC) D m).app _ (ι₀.app _ E.edge) =
          (ofNerveUnderlying (U := U) (hC := hC) hinj).app (op ⦋1⦌) (ComposableArrows.mk₁ j) :=
        (congrArg (fun ψ : K ⟶ _ => ψ.app _ E.edge)
          (ι₀_subcomplexOverCocone (proj U hC) D m)).trans hE
      exact (congrArg (fun z => F.app _ ((underlying (proj U hC)).ι.app _ z)) h3).trans (hF₁ j)
    obtain ⟨hA, hB, hx⟩ := cast_apply_of_mk₁_eq ((mk₁_homEquiv_map (ι₀ ≫ h₀) E).trans h2)
    have h4 := congrArg (fun ψ => ψ (cast (hT N' (j ≫ g) hN').symm c)) (hβ E)
    have h5 : nerve.homEquiv (E.map (ι₀ ≫ h₀)) (cast (hT N' (j ≫ g) hN').symm c) =
        cast (hT N g hN).symm (L.map j c) := by
      have h6 : cast hB (nerve.homEquiv (E.map (ι₀ ≫ h₀))
          (cast (hT N' (j ≫ g) hN').symm c)) = L.map j c :=
        (hx (cast (hT N' (j ≫ g) hN').symm c)).trans
          (congrArg (fun z => L.map j z) (cast_cast_self hA _ c))
      exact (cast_cast_self (hT N g hN).symm hB _).symm.trans
        (congrArg (cast (hT N g hN).symm) h6)
    rw [← h5]
    exact h4.symm
  -- the family of functions of the cocone
  let γ : ∀ N : C, pt U hC N ∈ D.obj (op ⦋0⦌) → (N ⟶ M) → L.obj N → b :=
    fun N hN g c => β (overVertex hinj D m hm g hN) (cast (hT N g hN).symm c)
  obtain ⟨f, hf, huniq⟩ := hL b γ fun N' N j g hN' hN c => key2 j g hN' hN c
  have hfα : ∀ k, α k ≫ ↾f = β k := by
    intro k
    obtain ⟨N, g, hN, rfl⟩ := exists_eq_overVertex hinj D m hm k
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact (congrArg f (hαT N g hN x)).trans ((hf N hN g (cast (hT N g hN) x)).trans
      (congrArg (fun z => β (overVertex hinj D m hm g hN) z)
        (cast_cast_self (hT N g hN).symm (hT N g hN) x)))
  refine ⟨↾f, hfα, fun f' hf' => ?_⟩
  have h7 : (fun x => f' x) = f := by
    refine huniq _ fun N hN g c => ?_
    have e1 : α (overVertex hinj D m hm g hN) (cast (hT N g hN).symm c) = L.map g c :=
      (hαT N g hN _).trans (congrArg (fun z => L.map g z)
        (cast_cast_self (hT N g hN) (hT N g hN).symm c))
    rw [← e1]
    exact congrArg (fun ψ => ψ (cast (hT N g hN).symm c)) (hf' (overVertex hinj D m hm g hN))
  exact ConcreteCategory.hom_ext _ _ fun x => congrFun h7 x

end OperadicNerve

end InfinityCat
