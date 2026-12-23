import Canon.Lemmas.HigherFusion.Condensation.FreeReplacement.ShapeSpace

/-!
# Restriction between disjoint unions of corepresented shapes

A diagram of sets is a disjoint union of corepresented ones when a family of elements is
universal: each element is the image of exactly one of them along exactly one arrow. Restriction
along a map that carries such a family to the images of another one along arrows is a trivial
fibration when the actions of these arrows are.

## Main results

* `HigherFusion.shapeSpace.rlp_res_of_universalFamily`
-/

open CategoryTheory Simplicial Opposite

universe u

namespace HigherFusion.shapeSpace

variable {D : Type} [SmallCategory D] {S T : D ⥤ Type u} {H : D ⥤ SSet.{u}}

/-- The value at an element, as a map out of the space of maps of a shape. -/
def evalElem {d : D} (p : T.obj d) (H : D ⥤ SSet.{u}) : shapeSpace T H ⟶ H.obj d where
  app _ := ↾fun s => value s p
  naturality _ _ _ := rfl

/-- Restriction composed with the value at an element is the value at its image. -/
theorem res_evalElem (α : S ⟶ T) {d : D} (p : S.obj d) :
    res α H ≫ evalElem p H = evalElem (α.app d p) H :=
  rfl

/-- The value at the image of an element along an arrow is the value followed by the action. -/
theorem evalElem_map {d d' : D} (h : d ⟶ d') (p : T.obj d) :
    evalElem (T.map h p) H = evalElem p H ≫ H.map h := by
  ext q s
  exact NatTrans.naturality_apply (s : T ⟶ H.flip.obj q) h p

/-- A family of elements is universal: every element is the image of exactly one of them along
exactly one arrow. -/
def IsUniversalFamily {I : Type u} {c : I → D} (e : ∀ i, T.obj (c i)) : Prop :=
  ∀ (d : D) (p : T.obj d), ∃! ih : Σ i, c i ⟶ d, T.map ih.2 (e ih.1) = p

/-- Maps into the space of maps out of a shape agree when their values at a universal family
do. -/
theorem hom_ext_of_universalFamily {I : Type u} {c : I → D} {e : ∀ i, T.obj (c i)}
    (he : IsUniversalFamily e) {K : SSet.{u}} {f g : K ⟶ shapeSpace T H}
    (w : ∀ i, f ≫ evalElem (e i) H = g ≫ evalElem (e i) H) : f = g := by
  refine SSet.hom_ext fun q => ?_
  ext x
  refine hom_ext fun d p => ?_
  obtain ⟨⟨i, h⟩, rfl, -⟩ := he d p
  have key : f ≫ evalElem (T.map h (e i)) H = g ≫ evalElem (T.map h (e i)) H := by
    rw [evalElem_map, ← Category.assoc, w, Category.assoc]
  exact congrArg (fun t => t.app q x) key

/-- Restriction along a map carrying one universal family to the images of another is a trivial
fibration when the actions of the arrows between them are. -/
theorem rlp_res_of_universalFamily {I : Type u} {c c₀ : I → D} {e : ∀ i, T.obj (c i)}
    (he : IsUniversalFamily e) {e₀ : ∀ i, S.obj (c₀ i)} (he₀ : IsUniversalFamily e₀)
    (α : S ⟶ T) (f : ∀ i, c i ⟶ c₀ i) (hα : ∀ i, α.app _ (e₀ i) = T.map (f i) (e i))
    (hf : ∀ i, (MorphismProperty.monomorphisms SSet.{u}).rlp (H.map (f i))) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (res α H) := by
  intro A L j hj
  refine ⟨fun {a b} sq => ?_⟩
  have hval : ∀ i, res α H ≫ evalElem (e₀ i) H = evalElem (e i) H ≫ H.map (f i) := fun i => by
    rw [res_evalElem, hα, evalElem_map]
  have sqi : ∀ i, CommSq (a ≫ evalElem (e i) H) j (H.map (f i)) (b ≫ evalElem (e₀ i) H) :=
    fun i => ⟨by rw [Category.assoc, ← hval, ← Category.assoc, sq.w, Category.assoc]⟩
  have := fun i => hf i j hj
  let l : ∀ i, L ⟶ H.obj (c i) := fun i => (sqi i).lift
  choose ih hih huniq using he
  let σ : L ⟶ shapeSpace T H :=
    { app := fun q => ↾fun x =>
        ({ app := fun d => ↾fun p => (l (ih d p).1 ≫ H.map (ih d p).2).app q x
           naturality := fun d d' g => by
            ext p
            have e₁ := huniq d' (T.map g p) ⟨(ih d p).1, (ih d p).2 ≫ g⟩
              (by
                change T.map ((ih d p).2 ≫ g) (e (ih d p).1) = T.map g p
                rw [Functor.map_comp, ConcreteCategory.comp_apply, hih d p])
            exact (congrArg (fun z : Σ i, c i ⟶ d' => (l z.1 ≫ H.map z.2).app q x) e₁).symm.trans
              (congrArg (fun t => (l (ih d p).1 ≫ t).app q x) (H.map_comp (ih d p).2 g)) } :
          T ⟶ H.flip.obj q)
      naturality := fun q q' θ => by
        ext x
        refine hom_ext fun d p => ?_
        exact NatTrans.naturality_apply (l (ih d p).1 ≫ H.map (ih d p).2) θ x }
  have hσ : ∀ i, σ ≫ evalElem (e i) H = l i := fun i => by
    ext q x
    have e₁ := huniq (c i) (e i) ⟨i, 𝟙 _⟩ (by
      change T.map (𝟙 (c i)) (e i) = e i
      simp)
    exact (congrArg (fun z : Σ i', c i' ⟶ c i => (l z.1 ≫ H.map z.2).app q x) e₁).symm.trans
      (congrArg (fun t : L ⟶ H.obj (c i) => t.app q x)
        ((congrArg (l i ≫ ·) (H.map_id (c i))).trans (Category.comp_id (l i))))
  have he' : IsUniversalFamily e := fun d p => ⟨ih d p, hih d p, huniq d p⟩
  refine CommSq.HasLift.mk' ⟨σ, hom_ext_of_universalFamily he' fun i => ?_,
    hom_ext_of_universalFamily he₀ fun i => ?_⟩
  · rw [Category.assoc, hσ]
    exact (sqi i).fac_left
  · rw [Category.assoc, hval, ← Category.assoc, hσ]
    exact (sqi i).fac_right

end HigherFusion.shapeSpace
