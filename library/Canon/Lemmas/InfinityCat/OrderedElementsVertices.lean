import Canon.Lemmas.InfinityCat.OrderedElementsAdjunction
import Canon.Lemmas.InfinityCat.NerveElements

/-!
# Vertices of the fibres of a family of partial orders

For a functor `F` from an arbitrary category to partial orders the vertices of the fibre of the
ordered elements over `b` are the elements of `F b`.  A coCartesian edge over `f` runs from `x` to
`F f x`, so that a functor associated to `f` is `F f` on vertices, and naturally equivalent maps
into a fibre agree on vertices.

## Main results

* `InfinityCat.OrderedElements.fibrePoint_bijective`
* `InfinityCat.OrderedElements.eq_map_of_isCoCartesianEdge`
* `InfinityCat.OrderedElements.app_fibrePoint_of_isAssociatedFunctor`
* `InfinityCat.OrderedElements.app_eq_of_areNaturallyEquivalent`
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace OrderedElements

variable {B : Type} [Category.{0} B] (F : B ⥤ PartOrd.{0})

/-- The vertices of a fibre are the elements. -/
theorem fibrePoint_bijective (b : B) :
    Function.Bijective (fibrePoint (F := F) b) :=
  ⟨fun x y h => (fibreElement_fibrePoint x).symm.trans
    ((congrArg fibreElement h).trans (fibreElement_fibrePoint y)),
    fun k => ⟨fibreElement k, fibrePoint_fibreElement k⟩⟩

/-- The ordered element of the vertex of an element. -/
theorem fibrePoint_val (b : B) (x : F.obj b) :
    (fibrePoint b x).1 = nerveEquiv.symm (⟨b, x⟩ : OrderedElements F) :=
  nerveEquiv.injective rfl

/-- A coCartesian edge over `f` runs from an element to its image under `F f`. -/
theorem eq_map_of_isCoCartesianEdge {a b : B} {f : a ⟶ b} {x : F.obj a} {y : F.obj b}
    {e : (nerve (OrderedElements F)) _⦋1⦌}
    (h₁ : (nerve (OrderedElements F)).δ 1 e = nerveEquiv.symm (⟨a, x⟩ : OrderedElements F))
    (h₀ : (nerve (OrderedElements F)).δ 0 e = nerveEquiv.symm (⟨b, y⟩ : OrderedElements F))
    (hp : (nerveMap (π F)).app _ e = ComposableArrows.mk₁ f)
    (he : IsCoCartesianEdge (nerveMap (π F)) e) : y = F.map f x := by
  obtain ⟨X, Y, g, rfl⟩ := ComposableArrows.mk₁_surjective e
  have hX : X = ⟨a, x⟩ := congrArg nerveEquiv h₁
  have hY : Y = ⟨b, y⟩ := congrArg nerveEquiv h₀
  subst hX hY
  have hp' : ComposableArrows.mk₁ ((π F).map g) = ComposableArrows.mk₁ f :=
    (nerveMap_app_mk₁ _ g).symm.trans hp
  obtain ⟨h₁', h₂', hg⟩ := (mk₁_eq_mk₁_iff _ _).1 hp'
  have hg' : g.1 = f := hg.trans ((Category.id_comp _).trans (Category.comp_id _))
  exact ((congrArg (fun φ => F.map φ x) hg').symm.trans ((isCoCartesianEdge_iff F g).1 he)).symm

/-- A functor associated to `f` is `F f` on vertices. -/
theorem app_fibrePoint_of_isAssociatedFunctor {a b : B} {f : a ⟶ b}
    {G : (fibre (nerveMap (π F)) (nerveEquiv.symm a) : SSet.{0}) ⟶
      fibre (nerveMap (π F)) (nerveEquiv.symm b)}
    (hG : IsAssociatedFunctor (nerveMap (π F)) (nerve.edgeMk f) G) (x : F.obj a) :
    G.app _ (fibrePoint (F := F) a x) = fibrePoint (F := F) b (F.map f x) := by
  obtain ⟨e, h₁, h₀, hp, he⟩ := hG.exists_isCoCartesianEdge (fibrePoint (F := F) a x)
  obtain ⟨y, hy⟩ := (fibrePoint_bijective F b).2 (G.app _ (fibrePoint (F := F) a x))
  rw [← hy, fibrePoint_val] at h₀
  rw [fibrePoint_val] at h₁
  rw [← hy, eq_map_of_isCoCartesianEdge F h₁ h₀ hp he]

/-- Naturally equivalent maps into a fibre agree on vertices. -/
theorem app_eq_of_areNaturallyEquivalent {K : SSet.{0}} {b : B}
    {f g : K ⟶ (fibre (nerveMap (π F)) (nerveEquiv.symm b) : SSet.{0})}
    (h : AreNaturallyEquivalent f g) (k : K _⦋0⦌) : f.app _ k = g.app _ k := by
  have : Quiver.IsThin (Fibre F b) := fun _ _ => inferInstance
  have e := eq_of_areNaturallyEquivalent_nerve (J := Fibre F b)
    (fun x y i => Fibre.ext (le_antisymm i.hom.down i.inv.down)) (h.comp_right (fibreIso F b).inv)
  exact congrArg (fun φ : K ⟶ _ => φ.app _ k) ((cancel_mono (fibreIso F b).inv).1 e)

end OrderedElements

end InfinityCat
