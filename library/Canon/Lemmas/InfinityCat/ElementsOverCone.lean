import Canon.Lemmas.InfinityCat.ElementsOver
import Canon.Lemmas.InfinityCat.FunctorNerve
import Canon.Lemmas.InfinityCat.UniqueLiftsLocality

/-!
# Points of elements over cones

Sections of the elements of a set-valued functor over a simplicial set with a chosen tip and
compatible edges out of it are restricted by a bijection when the elements over the tip are the
compatible families of elements over the base.

## Main results

* `InfinityCat.elementsOverVertex`: the point given by an element.
* `InfinityCat.map_eq_of_elementsOver_edge`: edges of elements act by the functor.
* `InfinityCat.isEquivalence_precomp_elementsOver_of_cone`: the criterion.
-/

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory SSet

noncomputable section

namespace InfinityCat

variable {B : Type (u + 1)} [Category.{u} B] {S : SSet.{u + 1}} (r : S ⟶ nerve B)
  (F : B ⥤ Type (u + 1))

/-- The end of an edge. -/
theorem vertexOf_edge_one {X : SSet.{u}} (y : X _⦋1⦌) : vertexOf y 1 = X.δ 0 y :=
  congrArg (fun f : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ ↦ X.map f.op y)
    (SimplexCategory.Hom.ext_zero_left _ _)

/-- The object of `B` at a vertex. -/
abbrev baseObject (s : S _⦋0⦌) : B :=
  nerveEquiv (r.app (op ⦋0⦌) s)

/-- The morphism of `B` at an edge. -/
abbrev baseHom {s s' : S _⦋0⦌} (e : SSet.Edge s s') : baseObject r s ⟶ baseObject r s' :=
  nerve.homEquiv (e.map r)

/-- The point over a vertex given by an element. -/
def elementsOverVertex (s : S _⦋0⦌) (a : F.obj (baseObject r s)) : (nerveElements r F).left _⦋0⦌ :=
  elementsOverMk r F s a

theorem hom_elementsOverVertex (s : S _⦋0⦌) (a : F.obj (baseObject r s)) :
    (nerveElements r F).hom.app _ (elementsOverVertex r F s a) = s :=
  fst_elementsOverMk r s a

/-- Every point over a vertex is given by an element. -/
theorem exists_eq_elementsOverVertex {s : S _⦋0⦌} (v : (nerveElements r F).left _⦋0⦌)
    (hv : (nerveElements r F).hom.app _ v = s) : ∃ a, v = elementsOverVertex r F s a := by
  obtain ⟨σ, a, rfl⟩ := exists_elementsOverMk r v
  have hσ : σ = s := (fst_elementsOverMk r σ a).symm.trans hv
  subst hσ
  exact ⟨a, rfl⟩

/-- The element of a point is unique. -/
theorem elementsOverVertex_injective (s : S _⦋0⦌) : Function.Injective (elementsOverVertex r F s) :=
  fun _ _ h => elementsOverMk_injective r h

/-- Equal morphisms of the base, read between equal elements. -/
theorem map_eq_of_elementsHom {x y : F.Elements} (E : x ⟶ y) {b b' : B} {a : F.obj b}
    {a' : F.obj b'} {φ : b ⟶ b'} (hx : x = ⟨b, a⟩) (hy : y = ⟨b', a'⟩) (h : E.val ≍ φ) :
    F.map φ a = a' := by
  subst hx hy
  exact (congrArg (fun ψ => F.map ψ a) (eq_of_heq h).symm).trans E.2

/-- An edge of elements over an edge of the base takes the element to its image. -/
theorem map_eq_of_elementsOver_edge {s s' : S _⦋0⦌} (e : SSet.Edge s s')
    {a : F.obj (baseObject r s)} {a' : F.obj (baseObject r s')} (y : (nerveElements r F).left _⦋1⦌)
    (hy : (nerveElements r F).hom.app _ y = e.edge)
    (h₀ : vertexOf y (0 : Fin 2) = elementsOverVertex r F s a)
    (h₁ : vertexOf y (1 : Fin 2) = elementsOverVertex r F s' a') :
    F.map (baseHom r e) a = a' := by
  let c : ComposableArrows F.Elements 1 :=
    (pullback.snd r (nerveMap (CategoryOfElements.π F))).app (op ⦋1⦌) y
  have hc : c ⋙ CategoryOfElements.π F = ComposableArrows.mk₁ (baseHom r e) := by
    refine Eq.trans ?_ (FunctorNerve.edge_eq_mk₁ (e.map r))
    refine Eq.trans ?_ (congrArg (r.app (op ⦋1⦌)) hy)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := r) (g := nerveMap (CategoryOfElements.π F))) (op ⦋1⦌)) y).symm
  have hv : ∀ (i : Fin 2) (t : S _⦋0⦌) (w : F.obj (baseObject r t)),
      vertexOf y i = elementsOverVertex r F t w → c.obj i = ⟨baseObject r t, w⟩ := fun i t w h => by
    have h' := (vertexOf_app (pullback.snd r (nerveMap (CategoryOfElements.π F))) y i).trans
      ((congrArg _ h).trans (snd_elementsOverMk r t w))
    exact (congrArg (fun z : ComposableArrows F.Elements 0 => z.obj 0) h').trans
      (liftElements_obj_zero F _ w)
  exact map_eq_of_elementsHom F (c.map (homOfLE (Fin.zero_le (1 : Fin 2)))) (hv 0 s a h₀)
    (hv 1 s' a' h₁)
    (congr_arg_heq (fun z : ComposableArrows B 1 => z.map (homOfLE (Fin.zero_le (1 : Fin 2)))) hc)

/-- **The criterion for cones.** Restriction of sections of elements from a cone is an equivalence
when the elements at the tip are the compatible families of elements at the base. -/
theorem isEquivalence_precomp_elementsOver_of_cone {K L : SSet.{u + 1}} (j : L ⟶ K) (b : K ⟶ S)
    {c : L ⟶ S} (hc : j ≫ b = c) (z : K _⦋0⦌) (e : ∀ x : K _⦋0⦌, SSet.Edge z x)
    (htri : ∀ (x x' : K _⦋0⦌) (f : SSet.Edge x x'),
      Nonempty (SSet.Edge.CompStruct (e x) f (e x')))
    (h : ∀ s : ∀ l : L _⦋0⦌, F.obj (baseObject r (b.app _ (j.app _ l))),
      (∀ (l l' : L _⦋0⦌) (f : SSet.Edge l l'),
        F.map (baseHom r ((f.map j).map b)) (s l) = s l') →
      ∃! a : F.obj (baseObject r (b.app _ z)),
        ∀ l, F.map (baseHom r ((e (j.app _ l)).map b)) a = s l) :
    IsEquivalence (mapOver.precomp j hc (nerveElements r F).hom) := by
  have hp := isDiscreteLeftFibration_nerveElements r F
  refine hp.isEquivalence_precomp_of_cone (leftFibrations_elementsOver r F) j b hc z
    (fun x => (e x).edge) (fun x => (vertexOf_zero_one _).trans (e x).src_eq)
    (fun x => (vertexOf_edge_one _).trans (e x).tgt_eq) (fun f => ?_) (fun t ht => ?_)
  · obtain ⟨σ⟩ := htri _ _
      (SSet.Edge.mk f (vertexOf_zero_one f).symm (vertexOf_edge_one f).symm)
    exact ⟨σ.simplex, σ.d₂, σ.d₁, σ.d₀⟩
  choose s hs using fun l => exists_eq_elementsOverVertex r F (t.app _ l)
    (show (nerveElements r F).hom.app _ (t.app _ l) = b.app _ (j.app _ l) by
      rw [← NatTrans.comp_app_apply, ht, ← hc]; rfl)
  have hcompat : ∀ (l l' : L _⦋0⦌) (f : SSet.Edge l l'),
      F.map (baseHom r ((f.map j).map b)) (s l) = s l' := fun l l' f =>
    map_eq_of_elementsOver_edge r F _ (t.app _ f.edge)
      (by rw [← NatTrans.comp_app_apply, ht, ← hc]; rfl)
      (by rw [vertexOf_app, vertexOf_zero_one, f.src_eq, hs])
      (by rw [vertexOf_app, vertexOf_edge_one, f.tgt_eq, hs])
  obtain ⟨a, ha, huniq⟩ := h s hcompat
  refine ⟨elementsOverVertex r F _ a, ⟨hom_elementsOverVertex r F _ a, fun l y hy hy₀ => ?_⟩,
    fun x ⟨hx, hx'⟩ => ?_⟩
  · have hv : (nerveElements r F).hom.app _ (vertexOf y (1 : Fin 2)) = b.app _ (j.app _ l) :=
      (vertexOf_app _ y 1).symm.trans ((congrArg (vertexOf · (1 : Fin 2)) hy).trans
        ((vertexOf_app b _ 1).trans
          (congrArg (b.app _) ((vertexOf_edge_one _).trans (e (j.app _ l)).tgt_eq))))
    obtain ⟨a', ha'⟩ := exists_eq_elementsOverVertex r F _ hv
    have := map_eq_of_elementsOver_edge r F ((e (j.app _ l)).map b) y hy hy₀ ha'
    rw [ha l] at this
    rw [ha', ← this, ← hs]
  · obtain ⟨a', rfl⟩ := exists_eq_elementsOverVertex r F x hx
    refine congrArg _ (huniq a' fun l => ?_)
    obtain ⟨y, ⟨hy, hy₀⟩, -⟩ := hp 1 ((e (j.app _ l)).map b).edge (elementsOverVertex r F _ a')
      (hx.trans (((vertexOf_zero_one _).trans ((e (j.app _ l)).map b).src_eq)).symm)
    exact map_eq_of_elementsOver_edge r F ((e (j.app _ l)).map b) y hy hy₀
      ((hx' l y hy hy₀).trans (hs l))

end InfinityCat

end
