import Canon.LanglandsStatement.SatakeFunctor.RepresentationPoints
import Canon.Lemmas.InfinityCat.ElementsOver

/-!
# Edges of incidences over edges of tuples

An incidence moves along an edge of tuples as soon as its point stays in the graphs that the part
sees, which it does when the operation stays.  An incidence over the end of an edge whose point
is the point of the tuple with some label comes from the one of the label at the start.

## Main definitions and results

* `LanglandsTheory.IncidenceEdges.elementsChain_ext`: chains of elements are determined by their
  chains and their first element.
* `LanglandsTheory.IncidenceEdges.incidence_ext`: incidences are determined by their tuple and
  point.
* `LanglandsTheory.IncidenceEdges.exists_incidenceEdge`: an edge of tuples lifts to incidences.
-/

universe u v w

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement

noncomputable section

namespace LanglandsTheory.IncidenceEdges

/-- Moving an identification of targets across an equation of morphisms. -/
theorem comp_eqToHom_of_eq {B : Type v} [Category B] {a a' b b' : B} (p : a ⟶ b) (q : a' ⟶ b')
    (e : a = a') (e' : b = b') (h : p = eqToHom e ≫ q ≫ eqToHom e'.symm) :
    p ≫ eqToHom e' = eqToHom e ≫ q := by
  subst e e'
  simpa using h

/-- Chains of elements with the same chain below and the same first element are equal. -/
theorem elementsChain_ext {B : Type v} [Category B] {F : B ⥤ Type w} {d : ℕ}
    {c c' : ComposableArrows F.Elements d}
    (h : c ⋙ CategoryOfElements.π F = c' ⋙ CategoryOfElements.π F) (h₀ : c.obj 0 = c'.obj 0) :
    c = c' := by
  have key : ∀ {b b' b₁ b₁' : B} (x : F.obj b) (y : F.obj b') (e : b = b')
      (_ : (⟨b, x⟩ : F.Elements) = ⟨b', y⟩) (p : b ⟶ b₁) (q : b' ⟶ b₁') (e₁ : b₁ = b₁')
      (_ : p ≫ eqToHom e₁ = eqToHom e ≫ q),
      (⟨b₁, F.map p x⟩ : F.Elements) = ⟨b₁', F.map q y⟩ := by
    intro b b' b₁ b₁' x y e hxy p q e₁ hpq
    subst e e₁
    obtain rfl : x = y := eq_of_heq (Sigma.mk.inj hxy).2
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hpq
    rw [hpq]
  have hobj : ∀ i, c.obj i = c'.obj i := fun i => by
    have e₀ := (c.map (homOfLE (Fin.zero_le i))).2
    have e₀' := (c'.map (homOfLE (Fin.zero_le i))).2
    refine (congrArg (Sigma.mk _) e₀.symm).trans (Eq.trans ?_ (congrArg (Sigma.mk _) e₀'))
    refine key (c.obj 0).2 (c'.obj 0).2 (congrArg (fun x => x.1) h₀) h₀ _ _
      (Functor.congr_obj h i) ?_
    have hm := Functor.congr_hom h (homOfLE (Fin.zero_le i))
    exact comp_eqToHom_of_eq _ _ (Functor.congr_obj h 0) (Functor.congr_obj h i) hm
  refine CategoryTheory.Functor.ext hobj fun i j f => CategoryOfElements.ext _ _ _ ?_
  refine (Functor.congr_hom h f).trans ?_
  change _ = (CategoryOfElements.π F).map (eqToHom _ ≫ c'.map f ≫ eqToHom _)
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  rfl

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- The operation, reduced algebra and tuple of a vertex of the tuples. -/
abbrev tupleElement (s : (operationTuples X).left _⦋0⦌) : (operationTupleFunctor X).Elements :=
  ((pullback.snd (reducedChains (k := k))
    (nerveMap (CategoryOfElements.π (operationTupleFunctor X)))).app _ s :
      ComposableArrows (operationTupleFunctor X).Elements 0).obj 0

/-- The pair of a vertex of the incidences. -/
abbrev incidenceElement (z : (operationIncidence X).left _⦋0⦌) :
    (operationIncidenceProperty X).FullSubcategory :=
  ((pullback.snd (reducedChains (k := k))
    (nerveMap ((operationIncidenceProperty X).ι ⋙
      CategoryOfElements.π (operationPairFunctor X)))).app _ z :
        ComposableArrows (operationIncidenceProperty X).FullSubcategory 0).obj 0

variable (X) in
/-- The tuple of a pair. -/
abbrev incidenceTuple :
    (operationIncidenceProperty X).FullSubcategory ⥤ (operationTupleFunctor X).Elements :=
  (operationIncidenceProperty X).ι ⋙ NatTrans.mapElements (operationPairTuple X)

/-- The tuple of an incidence is that of the pair. -/
theorem tupleElement_hom (z : (operationIncidence X).left _⦋0⦌) :
    tupleElement ((operationIncidence X).hom.app _ z) =
      (incidenceTuple X).obj (incidenceElement z) := by
  have h : (operationIncidence X).hom ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ nerveMap (incidenceTuple X) := pullback.lift_snd _ _ _
  exact congrArg (fun c : ComposableArrows (operationTupleFunctor X).Elements 0 => c.obj 0)
    (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) z)

/-- Incidences over the same tuple with the same pair are equal. -/
theorem incidence_ext {z z' : (operationIncidence X).left _⦋0⦌}
    (h : (operationIncidence X).hom.app _ z = (operationIncidence X).hom.app _ z')
    (h' : incidenceElement z = incidenceElement z') : z = z' := by
  have hf : (operationIncidence X).hom ≫ pullback.fst _ _ = pullback.fst _ _ :=
    pullback.lift_fst _ _ _
  refine SSet.yonedaEquiv.symm.injective (pullback.hom_ext
    (SSet.yonedaEquiv.injective ?_) (SSet.yonedaEquiv.injective ?_))
  · erw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    rw [← hf]
    exact congrArg (fun s => (pullback.fst (reducedChains (k := k))
      (nerveMap (CategoryOfElements.π (operationTupleFunctor X)))).app _ s) h
  · erw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    exact ComposableArrows.ext₀ h'

/-- The chain of tuples of an edge. -/
abbrev tupleChain (b : (operationTuples X).left _⦋1⦌) :
    ComposableArrows (operationTupleFunctor X).Elements 1 :=
  (pullback.snd (reducedChains (k := k))
    (nerveMap (CategoryOfElements.π (operationTupleFunctor X)))).app _ b

/-- The chain of tuples starts and ends at the tuples of the ends. -/
theorem tupleElement_δ (b : (operationTuples X).left _⦋1⦌) (i : Fin 2) :
    tupleElement ((operationTuples X).left.δ i b) = (tupleChain b).obj (i.succAbove 0) :=
  congrArg (fun c : ComposableArrows (operationTupleFunctor X).Elements 0 => c.obj 0)
    (SSet.δ_naturality_apply (pullback.snd (reducedChains (k := k))
      (nerveMap (CategoryOfElements.π (operationTupleFunctor X)))) i b)

/-- **An edge of tuples lifts to incidences** along an arrow of pairs over it: the lift starts at
the given incidence and its end has the end of the arrow as its pair. -/
theorem exists_incidenceEdge (b : (operationTuples X).left _⦋1⦌)
    (z : (operationIncidence X).left _⦋0⦌)
    (hz : (operationIncidence X).hom.app _ z = (operationTuples X).left.δ 1 b)
    (q : (operationIncidenceProperty X).FullSubcategory) (m : incidenceElement z ⟶ q)
    (hm : tupleChain b = ComposableArrows.mk₁ ((incidenceTuple X).map m)) :
    ∃ e : (operationIncidence X).left _⦋1⦌, (operationIncidence X).hom.app _ e = b ∧
      (operationIncidence X).left.δ 1 e = z ∧
      incidenceElement ((operationIncidence X).left.δ 0 e) = q := by
  let γ := (pullback.fst (reducedChains (k := k))
    (nerveMap (CategoryOfElements.π (operationTupleFunctor X)))).app _ b
  let d : (nerve (operationIncidenceProperty X).FullSubcategory) _⦋1⦌ := ComposableArrows.mk₁ m
  have w : SSet.yonedaEquiv.symm γ ≫ reducedChains =
      SSet.yonedaEquiv.symm d ≫ nerveMap ((operationIncidenceProperty X).ι ⋙
        CategoryOfElements.π (operationPairFunctor X)) := by
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := reducedChains (k := k))
      (g := nerveMap (CategoryOfElements.π (operationTupleFunctor X)))) _) b).trans ?_
    refine (congrArg (fun c => (nerveMap (CategoryOfElements.π (operationTupleFunctor X))).app
      (op ⦋1⦌) c) hm).trans ?_
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  let e := SSet.yonedaEquiv (pullback.lift _ _ w)
  have he₁ : (pullback.fst (reducedChains (k := k)) (nerveMap ((operationIncidenceProperty X).ι ⋙
      CategoryOfElements.π (operationPairFunctor X)))).app _ e = γ := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  have he₂ : (pullback.snd (reducedChains (k := k)) (nerveMap ((operationIncidenceProperty X).ι ⋙
      CategoryOfElements.π (operationPairFunctor X)))).app _ e = d := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
  have hf : (operationIncidence X).hom ≫ pullback.fst _ _ = pullback.fst _ _ :=
    pullback.lift_fst _ _ _
  have hs : (operationIncidence X).hom ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ nerveMap (incidenceTuple X) := pullback.lift_snd _ _ _
  have hb : (operationIncidence X).hom.app _ e = b := by
    refine InfinityCat.elementsOver_ext _ ?_ ?_
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hf _) e).trans he₁
    · refine (ConcreteCategory.congr_hom (NatTrans.congr_app hs _) e).trans ?_
      refine (congrArg (fun c => (nerveMap (incidenceTuple X)).app (op ⦋1⦌) c) he₂).trans ?_
      refine Eq.trans ?_ hm.symm
      exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have helem : ∀ i : Fin 2, incidenceElement ((operationIncidence X).left.δ i e) =
      (ComposableArrows.mk₁ m).obj (i.succAbove 0) := fun i =>
    (congrArg (fun c : ComposableArrows (operationIncidenceProperty X).FullSubcategory 0 =>
      c.obj 0) (SSet.δ_naturality_apply (pullback.snd (reducedChains (k := k))
        (nerveMap ((operationIncidenceProperty X).ι ⋙
          CategoryOfElements.π (operationPairFunctor X)))) i e)).trans
      (congrArg (fun c : ComposableArrows (operationIncidenceProperty X).FullSubcategory 1 =>
        c.obj (i.succAbove 0)) he₂)
  refine ⟨e, hb, incidence_ext ?_ (helem 1), helem 0⟩
  erw [SSet.δ_naturality_apply, hb]
  exact hz.symm

end LanglandsTheory.IncidenceEdges

end
