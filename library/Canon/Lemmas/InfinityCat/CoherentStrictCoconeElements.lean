import Canon.Lemmas.InfinityCat.CoherentPointsCocone
import Canon.Lemmas.InfinityCat.DiscreteLeftFibration
import Mathlib.CategoryTheory.Elements

/-!
# Elements over the chains of a labelling

Let a labelling assign chains of `A` to the simplices of `K` and let `H` be a functor from `A`
to types. The simplices of `K` with a chain of elements of `H` over their label form a simplicial
set over `K`; a simplex has exactly one lift starting at a given element.

## Main definitions and results

* `CoherentNerve.PointsLabelling.elements Q H`,
  `CoherentNerve.PointsLabelling.elementsProj Q H`.
* `CoherentNerve.PointsLabelling.isDiscreteLeftFibration_elementsProj`.
* `InfinityCat.IsDiscreteLeftFibration.uliftFunctor_map`: larger universes keep discrete left
  fibrations.
-/

universe v u u₁

open CategoryTheory Simplicial Opposite

noncomputable section

namespace InfinityCat

/-- A discrete left fibration stays one in a larger universe. -/
theorem IsDiscreteLeftFibration.uliftFunctor_map {X T : SSet.{u}} {q : X ⟶ T}
    (hq : IsDiscreteLeftFibration q) :
    IsDiscreteLeftFibration (SSet.uliftFunctor.{v, u}.map q) := by
  intro n t x hx
  obtain ⟨y, ⟨hy, hy₀⟩, huniq⟩ := hq n t.down x.down (congrArg ULift.down hx)
  refine ⟨⟨y⟩, ⟨ULift.ext _ _ hy, ULift.ext _ _ hy₀⟩, fun z hz => ULift.ext _ _ ?_⟩
  exact huniq z.down ⟨congrArg ULift.down hz.1, congrArg ULift.down hz.2⟩

end InfinityCat

namespace CoherentNerve.PointsLabelling

variable {A : Type} [Category.{u} A] {C : Type u₁} [Category.{u} C] [SimplicialCategory C]
  {G : A ⥤ C} {S : C} {L : SSet.{u}} (Q : PointsLabelling G S L) (H : A ⥤ Type u)

/-- The simplices of `L` with a chain of elements over their chain. -/
def elements : SSet.{u} where
  obj d := {z : L.obj d × ComposableArrows H.Elements d.unop.len //
    z.2 ⋙ CategoryOfElements.π H = Q.chain z.1}
  map {d d'} θ := ↾fun z => ⟨(L.map θ z.1.1, θ.unop.toOrderHom.monotone.functor ⋙ z.1.2),
    ((congrArg (θ.unop.toOrderHom.monotone.functor ⋙ ·) z.2).trans (Q.chain_map θ z.1.1).symm)⟩
  map_id d := by
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    exact Subtype.ext (Prod.ext (Functor.map_id_apply L d z.1.1) rfl)
  map_comp θ θ' := by
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    exact Subtype.ext (Prod.ext (Functor.map_comp_apply L θ θ' z.1.1) rfl)

/-- The projection of the elements. -/
def elementsProj : Q.elements H ⟶ L where
  app _ := ↾fun z => z.1.1
  naturality _ _ _ := rfl

variable {H}

/-- Chains of elements over one chain with one first element are equal. -/
theorem elementsChain_ext {n : ℕ} (s t : ComposableArrows H.Elements n)
    (h : s ⋙ CategoryOfElements.π H = t ⋙ CategoryOfElements.π H) (h₀ : s.obj 0 = t.obj 0) :
    s = t := by
  have key : ∀ (τ τ' : ComposableArrows A n) (a : H.obj (τ.obj 0)) (a' : H.obj (τ'.obj 0)),
      τ = τ' → (⟨τ.obj 0, a⟩ : H.Elements) = ⟨τ'.obj 0, a'⟩ → ∀ i,
        (⟨τ.obj i, H.map (τ.map (homOfLE (Fin.zero_le i))) a⟩ : H.Elements) =
          ⟨τ'.obj i, H.map (τ'.map (homOfLE (Fin.zero_le i))) a'⟩ := by
    rintro τ τ' a a' rfl ha i
    obtain rfl : a = a' := eq_of_heq (Sigma.mk.inj_iff.1 ha).2
    rfl
  have hobj : ∀ i, s.obj i = t.obj i := fun i => by
    refine Eq.trans ?_ ((key (s ⋙ CategoryOfElements.π H) (t ⋙ CategoryOfElements.π H)
      (s.obj 0).2 (t.obj 0).2 h h₀ i).trans ?_)
    · exact congrArg (Sigma.mk (s.obj i).1) (s.map (homOfLE (Fin.zero_le i))).2.symm
    · exact congrArg (Sigma.mk (t.obj i).1) (t.map (homOfLE (Fin.zero_le i))).2
  refine CategoryTheory.Functor.ext hobj fun i j f => CategoryOfElements.ext _ _ _ ?_
  change (CategoryOfElements.π H).map (s.map f) =
    (CategoryOfElements.π H).map (eqToHom (hobj i) ≫ t.map f ≫ eqToHom (hobj j).symm)
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact Functor.congr_hom h f

variable (H)

/-- The projection of the elements has unique lifts from the first vertex. -/
theorem isDiscreteLeftFibration_elementsProj :
    InfinityCat.IsDiscreteLeftFibration (Q.elementsProj H) := by
  intro n σ x hx
  let τ : ComposableArrows A n := Q.chain σ
  have hx₀ : (x.1.2.obj 0).1 = τ.obj 0 :=
    (Functor.congr_obj x.2 0).trans ((congrArg (fun w => (Q.chain w).obj 0) hx).trans
      (Functor.congr_obj (Q.chain_map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op σ) 0))
  obtain ⟨el, hel⟩ : ∃ a, x.1.2.obj 0 = (⟨τ.obj 0, a⟩ : H.Elements) := by
    generalize x.1.2.obj 0 = y at hx₀ ⊢
    obtain ⟨b, a⟩ := y
    obtain rfl : b = τ.obj 0 := hx₀
    exact ⟨a, rfl⟩
  let s : ComposableArrows H.Elements n :=
    { obj := fun i => ⟨τ.obj i, H.map (τ.map (homOfLE (Fin.zero_le i))) el⟩
      map := fun {i j} f => ⟨τ.map f, by
        rw [← Functor.map_comp_apply, ← τ.map_comp]
        rfl⟩
      map_id := fun i => Subtype.ext (τ.map_id i)
      map_comp := fun f g => Subtype.ext (τ.map_comp f g) }
  have hs₀ : s.obj 0 = x.1.2.obj 0 := by
    refine Eq.trans (congrArg (Sigma.mk (τ.obj 0)) ?_) hel.symm
    exact (congrArg (fun g => H.map g el) (τ.map_id 0)).trans (Functor.map_id_apply H _ _)
  refine ⟨⟨(σ, s), rfl⟩, ⟨rfl, Subtype.ext (Prod.ext hx.symm ?_)⟩, fun z hz => ?_⟩
  · refine elementsChain_ext _ _ ?_ hs₀
    exact (((Q.elements H).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op ⟨(σ, s), rfl⟩).2).trans
      ((congrArg Q.chain hx.symm).trans x.2.symm)
  · obtain ⟨hzσ, hz₀⟩ := hz
    refine Subtype.ext (Prod.ext hzσ (elementsChain_ext _ _ (z.2.trans (congrArg Q.chain hzσ)) ?_))
    exact ((congrArg (fun w : (Q.elements H) _⦋0⦌ => w.1.2.obj 0) hz₀)).trans hs₀.symm

end CoherentNerve.PointsLabelling

end
