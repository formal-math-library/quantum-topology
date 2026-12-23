import Canon.Lemmas.LanglandsSpectral.LS.Laft.SphereClassEdges
import Canon.Lemmas.FurtherNotions.AffineLine.Line
import Canon.Lemmas.FurtherNotions.AffineLine.Subtraction
import Canon.Lemmas.Quasicategory.MappingSpaceEdge

/-!
# Elements along a truncation

The elements of animated algebras along an edge are an edge of spaces, hence a map of Kan complexes.
If the edge is bijective on homotopy groups up to some degree, the map is bijective on classes of
maps from the spheres up to that dimension, without base points.

## Main results

* `FurtherNotions.simplexValues_valueStep`: the two readings of the values along an edge.
* `FurtherNotions.bijective_postcomp_of_edge`: classes of maps from spheres along an edge.
* `FurtherNotions.hasSubtraction_of_edge`: the target has a subtraction.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet InfinityCat DerivedGeometry HigherCat animatedAlgebras MonoidalClosed
open FurtherTheory.AnimatedEquivalence (animatedValue)

noncomputable section

namespace FurtherNotions
variable {k : Type u} [CommRing k]

/-- The morphism at a polynomial algebra along an interval. -/
abbrev valueStep (R : PolynomialAlgebraCat k) : ((0 : Fin 2), op R) ⟶ ((1 : Fin 2), op R) :=
  Prod.mkHom (homOfLE (Fin.zero_le (1 : Fin 2))) (𝟙 (op R))

/-- The values at a polynomial algebra along an edge of animated algebras. -/
theorem simplexValues_valueStep (R : PolynomialAlgebraCat k) (e : (animatedAlgebras k) _⦋1⦌) :
    (simplexValues e).app (op ⦋1⦌) (nerve.edgeMk (AsSmall.up.map (valueStep R))).edge =
      (animatedValue k R).app _ e := by
  have h : (FunctorNerve.splitMap (PolynomialAlgebraCat k)ᵒᵖ 1).app (op ⦋1⦌)
      (nerve.edgeMk (AsSmall.up.map (valueStep R))).edge =
        ((SSet.const (opVertex R) : Δ[1] ⟶ _).app (op ⦋1⦌)
          (yonedaEquiv (𝟙 _)), yonedaEquiv (𝟙 Δ[1])) := by
    refine Prod.ext ?_ ?_
    · exact ComposableArrows.ext₁ rfl rfl rfl
    · refine SSet.stdSimplex.ext _ _ fun i => ?_
      fin_cases i <;> rfl
  refine (congrArg ((uncurry (yonedaEquiv.symm e.1)).app (op ⦋1⦌)) h).trans ?_
  rw [uncurry_eq]
  exact congrArg (fun z => ((ihom.ev (opIndex (PolynomialAlgebraCat k))).app
    SSet.infinityCategoryOfSpaces.{u}).app (op ⦋1⦌)
      ((SSet.const (opVertex R) : Δ[1] ⟶ _).app (op ⦋1⦌)
        (yonedaEquiv (𝟙 _)), z)) (yonedaEquiv.apply_symm_apply e.1)

/-- The morphism at one variable along an interval. -/
abbrev variableStep : ((0 : Fin 2), op (⟨1⟩ : PolynomialAlgebraCat k)) ⟶ ((1 : Fin 2), op ⟨1⟩) :=
  valueStep ⟨1⟩

/-- The values at one variable along an edge of animated algebras. -/
theorem simplexValues_variableStep (e : (animatedAlgebras k) _⦋1⦌) :
    (simplexValues e).app (op ⦋1⦌) (nerve.edgeMk (AsSmall.up.map (variableStep (k := k)))).edge =
      (animatedValue k ⟨1⟩).app _ e :=
  simplexValues_valueStep ⟨1⟩ e

variable {e : (animatedAlgebras k) _⦋1⦌} {P Y : InfinityCat.Kan.{u}} {f : P ⟶ Y}

/-- The values of invariants along an edge whose elements are given by a map. -/
theorem exists_eqToHom_variableStep (h : (animatedValue k ⟨1⟩).app _ e =
      (CoherentNerve.ofNerve InfinityCat.Kan.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) :
    ∃ (hP : kanObj (simplexValues e) ((0 : Fin 2), op ⟨1⟩) = P)
      (hY : kanObj (simplexValues e) ((1 : Fin 2), op ⟨1⟩) = Y),
      ∀ (Q : InfinityCat.Kan.{u} ⥤ Type u) (hQ : CoherentNerve.IsConstantOnEdges Q),
        (valuesFunctor hQ (simplexValues e)).map (variableStep (k := k)) =
          Q.map (eqToHom hP ≫ f ≫ eqToHom hY.symm) := by
  let ε := (nerve.edgeMk (AsSmall.up.map (variableStep (k := k)))).map (simplexValues e)
  have hε : ε.edge =
      (CoherentNerve.ofNerve InfinityCat.Kan.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ f) :=
    (simplexValues_variableStep e).trans h
  have hP : kanObj (simplexValues e) ((0 : Fin 2), op ⟨1⟩) = P :=
    congrArg (fun v : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌ =>
      (show EnrichedFunctor SSet (SimplicialThickening (ULift.{u} (Fin 1))) InfinityCat.Kan.{u}
        from v).obj ⟨⟨0⟩⟩) (ε.src_eq.symm.trans (congrArg _ hε))
  have hY : kanObj (simplexValues e) ((1 : Fin 2), op ⟨1⟩) = Y :=
    congrArg (fun v : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌ =>
      (show EnrichedFunctor SSet (SimplicialThickening (ULift.{u} (Fin 1))) InfinityCat.Kan.{u}
        from v).obj ⟨⟨0⟩⟩) (ε.tgt_eq.symm.trans (congrArg _ hε))
  refine ⟨hP, hY, fun Q hQ => ?_⟩
  obtain ⟨m, hm, hm'⟩ := exists_kanHom (simplexValues e) (variableStep (k := k))
  refine (hm Q hQ).trans (congrArg Q.map (ObjectProperty.hom_ext _ (eq_of_heq (hm'.trans ?_))))
  have hf : SSet.infinityCategoryOfSpaces.edgeMap
      ((CoherentNerve.ofNerve InfinityCat.Kan.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) = f.hom :=
    Eq.trans (congrArg (fun p => ((homEquiv' _ _).symm (((show EnrichedFunctor SSet
      (SimplicialThickening (ULift (Fin 2))) InfinityCat.Kan.{u} from
        (CoherentNerve.ofNerve InfinityCat.Kan.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ f)).map
          ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌) p)).hom) (ComposableArrows.ext₀ rfl))
      (SSet.kanComplexNerve.edgeMap_ofNerve f)
  exact ((congr_arg_heq SSet.infinityCategoryOfSpaces.edgeMap hε).trans (heq_of_eq hf)).trans
    (heq_map_conj (ObjectProperty.ι fun Y : SSet.{u} => Y.KanComplex) hP hY.symm f).symm

/-- Classes of maps correspond under homotopy classes. -/
theorem bijective_postcomp_of_classMap {K : SSet.{u}} {X Z : InfinityCat.Kan.{u}} {g : X ⟶ Z}
    (h : Function.Bijective ((homotopyClassesFunctor K).map g)) :
    Function.Bijective (HomotopyClass.postcomp K g.hom) := by
  have : KanComplex X.obj := X.property
  have : KanComplex Z.obj := Z.property
  have key : ∀ a : K ⟶ X.obj, (homotopyClassesFunctor K).map g (classOf K a) =
      classOf K (a ≫ g.hom) := fun a => classMap_classOf K g.hom a
  refine ⟨fun a b hab => ?_, fun b => ?_⟩
  · obtain ⟨a, rfl⟩ := HomotopyClass.mk_surjective a
    obtain ⟨b, rfl⟩ := HomotopyClass.mk_surjective b
    rw [HomotopyClass.postcomp_mk, HomotopyClass.postcomp_mk] at hab
    obtain ⟨H⟩ := nonempty_homotopy_of_mk_eq hab
    have hab' : classOf K a = classOf K b :=
      h.1 ((key a).trans ((classOf_eq_of_homotopy K H).trans (key b).symm))
    exact HomotopyClass.mk_eq_of_homotopy (nonempty_homotopy_of_classOf_eq hab').some
  · obtain ⟨b, rfl⟩ := HomotopyClass.mk_surjective b
    obtain ⟨c, hc⟩ := h.2 (classOf K b)
    obtain ⟨a, rfl⟩ := classOf_surjective K c
    rw [key] at hc
    exact ⟨HomotopyClass.mk a, (HomotopyClass.postcomp_mk _ _).trans
      (HomotopyClass.mk_eq_of_homotopy (nonempty_homotopy_of_classOf_eq hc).some)⟩

/-- **Elements along a truncation.**  If the elements along an edge of animated algebras are given
by a map, and the edge is bijective on homotopy groups up to degree `n`, so is the map on classes of
maps from the spheres. -/
theorem bijective_postcomp_of_edge (h : (animatedValue k ⟨1⟩).app _ e =
      (CoherentNerve.ofNerve InfinityCat.Kan.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) {n : ℕ}
    (he : ∀ i ≤ n, Function.Bijective (homotopyGroupMap i e (Fin.zero_le (1 : Fin 2)))) {i : ℕ}
    (hi : i ≤ n) : Function.Bijective (HomotopyClass.postcomp (sphere.{u} i) f.hom) := by
  have hc : LanglandsSpectral.ClassesIso i e := (LanglandsSpectral.classesIso_iff_bijective i e
    (bijective_piZeroChain_map e _ (he 0 n.zero_le))).2 (he i hi)
  obtain ⟨hP, hY, hQ⟩ := exists_eqToHom_variableStep h
  have hb : Function.Bijective ((homotopyClassesFunctor (sphere.{u} i)).map
      (eqToHom hP ≫ f ≫ eqToHom hY.symm)) := by
    rw [← hQ _ (isProductInvariant_homotopyClassesFunctor (sphere.{u} i)).constant]
    exact hc.bijective
  subst hP hY
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at hb
  exact bijective_postcomp_of_classMap hb

/-- The target of a map that gives the elements along an edge has a subtraction. -/
theorem hasSubtraction_of_edge (h : (animatedValue k ⟨1⟩).app _ e =
      (CoherentNerve.ofNerve InfinityCat.Kan.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) :
    HasSubtraction Y.obj := by
  obtain ⟨-, rfl, -⟩ := exists_eqToHom_variableStep h
  exact hasSubtraction_lineValue e (1 : Fin 2)

end FurtherNotions
