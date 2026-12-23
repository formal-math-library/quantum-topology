import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.ColimitOfPoints
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.ConstantDiagrams
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.UniverseInitial
import Canon.Lemmas.InfinityCat.LeftStraighten.CanonicalSpan
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.PresentableTensor.InternalHom
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence

/-!
# Every space is a colimit of points

In the universe of left families every family over the point is the colimit of the constant
diagram at a family with a single member, indexed by its members.  The universe is equivalent to
the ∞-category of spaces, compatibly with the point, so colimit-preserving functors out of spaces
with isomorphic values at the point have isomorphic values at every space.

## Main results

* `FoundationalLemmas.SigmaInfinity.exists_isColimitCocone_universe`.
* `FoundationalLemmas.SigmaInfinity.exists_universe_equivalence`.
* `FoundationalLemmas.SigmaInfinity.vertexIso_app_of_vertexIso_point`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open InfinityCat InfinityCat.LeftStraighten Family InfinityFoundations

noncomputable section

namespace FoundationalLemmas.SigmaInfinity

/-- A left family over the point with a single member in each degree. -/
def IsPointFamily (E : Family (Δ[0] : SSet.{u})) : Prop :=
  ∀ (d : SimplexCategoryᵒᵖ) (o : (Δ[0] : SSet.{u}).obj d),
    Nonempty (E.Fibre o) ∧ Subsingleton (E.Fibre o)

/-- Diagrams on a shape with one simplex in each degree are members. -/
theorem isIso_lift_diagramPointsEval {C T L : SSet.{u}} (q : T ⟶ C) (l : L _⦋0⦌)
    (hL : ∀ n, Subsingleton (L.obj n)) :
    IsIso (lift (SSet.const l) (𝟙 (powers L q).left) ≫
      diagramPointsEval (𝟙 (powers L q).left)) := by
  let E : L ⊗ (powers L q).left ⟶ T := diagramPointsEval (𝟙 _)
  have hE : E ≫ q = snd _ _ ≫ (powers L q).hom := diagramPointsEval_id_comp L q
  refine ⟨diagramPointsLift (W := Over.mk q) (snd L T) q (whiskerLeft_snd _ _).symm, ?_, ?_⟩
  · refine diagramPoints_hom_ext ?_ ?_
    · rw [← diagramPointsEval_naturality, diagramPointsEval_lift]
      have hs : snd L _ ≫ lift (SSet.const l) (𝟙 (powers L q).left) = 𝟙 _ := by
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp)
        exact SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun _ =>
          @Subsingleton.elim _ (hL n) _ _
      refine (whiskerLeft_snd _ _).trans ?_
      rw [← Category.assoc, hs, Category.id_comp]
    · rw [Category.assoc, diagramPointsLift_hom, Category.id_comp]
      exact ((congrArg (lift _ (𝟙 _) ≫ ·) hE).trans (lift_snd_assoc _ _ _)).trans
        (Category.id_comp _)
  · refine ((reassoc_of% (show diagramPointsLift (W := Over.mk q) (snd L T) q
        (whiskerLeft_snd _ _).symm ≫ lift (SSet.const l) (𝟙 (powers L q).left) =
          lift (SSet.const l) (𝟙 T) ≫
            (L ◁ diagramPointsLift (W := Over.mk q) (snd L T) q (whiskerLeft_snd _ _).symm) by
      rw [lift_whiskerLeft, comp_lift, comp_const, Category.comp_id, Category.id_comp]))
        E).trans ?_
    rw [diagramPointsEval_naturality, Category.comp_id, diagramPointsEval_lift]
    exact lift_snd _ _

variable (E : Family (Δ[0] : SSet.{u})) (hE : E.IsLeft)

/-- A left family over the point, as a vertex of the universe. -/
def universeVertex : leftUniverse.{u} _⦋0⦌ :=
  ⟨E, hE⟩

/-- The vertex of a family over the point is its classifying map. -/
theorem yonedaEquiv_familyVertex :
    SSet.yonedaEquiv (familyVertex E hE) = universeVertex E hE := by
  refine Subtype.ext ((congrArg E.pull ?_).trans (Family.pull_id E))
  exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

variable {E hE}

/-- The diagram of the members of a family lies over the family. -/
theorem pointOfFamily_hom_app :
    (universalPowers _).hom.app _ (SSet.yonedaEquiv (pointOfFamily E hE)) =
      universeVertex E hE := by
  rw [← SSet.yonedaEquiv_comp, ← yonedaEquiv_familyVertex]
  exact congrArg SSet.yonedaEquiv (diagramPointsLift_hom _ _ _)

/-- A family with a single member gives a strongly initial member of the tautological family. -/
theorem exists_isStronglyInitial_of_isPointFamily (hP : IsPointFamily E) :
    ∃ t : spaceFamily.{u}.total _⦋0⦌,
      IsStronglyInitial t ∧ spaceFamily.proj.app _ t = universeVertex E hE := by
  let L := SSet.uliftFunctor.{u + 1, u}.obj E.total
  obtain ⟨v⟩ := (hP (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).1
  let l : L _⦋0⦌ := ⟨⟨_, v⟩⟩
  have hL : ∀ n, Subsingleton (L.obj n) := fun n => ⟨fun ⟨⟨o, a⟩⟩ ⟨⟨o', a'⟩⟩ => by
    have : Subsingleton ((Δ[0] : SSet.{u}).obj n) := stdSimplex.objEquiv.injective.subsingleton
    obtain rfl : o = o' := Subsingleton.elim _ _
    have := (hP n o).2
    rw [Subsingleton.elim a a']⟩
  have := isIso_lift_diagramPointsEval spaceFamily.proj l hL
  let e : (powers L spaceFamily.proj).left ⟶ spaceFamily.total :=
    lift (SSet.const l) (𝟙 _) ≫ diagramPointsEval (𝟙 _)
  let z := SSet.yonedaEquiv (pointOfFamily E hE)
  refine ⟨e.app _ z,
    (isStronglyInitial_app_iff_of_isIso e z).2 (isStronglyInitial_pointOfFamily E hE), ?_⟩
  refine Eq.trans ?_ (pointOfFamily_hom_app (E := E) (hE := hE))
  exact congrArg (fun φ : _ ⟶ leftUniverse.{u} => φ.app _ z)
    (show e ≫ spaceFamily.proj = (powers L spaceFamily.proj).hom by
      rw [Category.assoc, diagramPointsEval_id_comp, lift_snd_assoc, Category.id_comp])

/-- **Every family over the point is a colimit of copies of one with a single member.** -/
theorem exists_isColimitCocone_universe [Quasicategory leftUniverse.{u}] (hP : IsPointFamily E)
    (w : leftUniverse.{u} _⦋0⦌) :
    ∃ (K : SSet.{u + 1}) (h : K ⊗ Δ[1] ⟶ leftUniverse.{u}), (∀ n, Small.{u} (K.obj n)) ∧
      ι₀ ≫ h = SSet.const (universeVertex E hE) ∧ InfinityCat.IsColimitCocone h w := by
  obtain ⟨t, ht, htE⟩ := exists_isStronglyInitial_of_isPointFamily (hE := hE) hP
  have : Quasicategory (universeOf.{u} (fun _ e => e.IsLeft) IsLeft.property) :=
    inferInstanceAs (Quasicategory leftUniverse.{u})
  obtain ⟨h, h₀, hh⟩ := exists_isColimitCocone_const_of_isStronglyInitial
    leftFibrations_universalFamily ht (isStronglyInitial_pointOfFamily w.1 w.2)
  refine ⟨SSet.uliftFunctor.{u + 1, u}.obj w.1.total, h,
    fun n => small_of_injective ULift.down_injective, h₀.trans (congrArg SSet.const htE), ?_⟩
  exact (congrArg (InfinityCat.IsColimitCocone h)
    (pointOfFamily_hom_app (E := w.1) (hE := w.2))).mp hh

/-- **The universe of left families is the ∞-category of spaces, compatibly with the point.** -/
theorem exists_universe_equivalence :
    Quasicategory leftUniverse.{u} ∧
      ∃ (Φ : leftUniverse.{u} ⟶ infinityCategoryOfSpaces.{u}) (E : Family (Δ[0] : SSet.{u}))
        (hE : E.IsLeft), InfinityCat.IsEquivalence Φ ∧ IsPointFamily E ∧
          VertexIso infinityCategoryOfSpaces.{u} (Φ.app _ (universeVertex E hE))
            kanComplexNerve.point.{u} := by
  have : Quasicategory infinityCategoryOfSpaces.{u} := quasicategory_infinityCategoryOfSpaces
  have := isIso_pointLeftFibrationsToSpaces.{u}
  let p₀ := leftSystemsToNerve (Δ[0] : SSet.{u}) ≫ pointLeftFibrationsToSpaces
  let r₀ := leftSystemsToFunctors (Δ[0] : SSet.{u}) ≫ atPoint leftUniverse.{u}
  have hp₀ : trivialFibrations p₀ :=
    trivialFibrations_comp (trivialFibrations_leftSystemsToNerve _) (trivialFibrations_of_isIso _)
  have hL : ∀ n, Subsingleton ((SSet.uliftFunctor.{u + 1, u}.obj (Δ[0] : SSet.{u})).obj n) :=
    fun n => (stdSimplex.objEquiv.injective.comp ULift.down_injective).subsingleton
  have : IsIso (atPoint leftUniverse.{u}) := isIso_lift_const_ev _ _
  have hr₀ : trivialFibrations r₀ :=
    trivialFibrations_comp (trivialFibrations_leftSystemsToFunctors _)
      (trivialFibrations_of_isIso _)
  have := quasicategory_of_trivialFibrations hp₀
  have hW := quasicategory_target_of_trivialFibrations hr₀
  refine ⟨hW, ?_⟩
  have hp : IsEquivalence p₀ := isEquivalence_of_trivialFibration p₀ fun n =>
    hp₀ _ (MorphismProperty.monomorphisms.infer_property _)
  obtain ⟨hR, -, G, hG, hG'⟩ := isEquivalence_of_trivialFibration r₀ fun n =>
    hr₀ _ (MorphismProperty.monomorphisms.infer_property _)
  have hGe : IsEquivalence G := ⟨hW, hR, r₀, hG'.symm, hG.symm⟩
  -- a system over the point
  obtain ⟨z, hz⟩ := ((isIso_iff_bijective _).1
    (inferInstance : IsIso ((pointLeftFibrationsToSpaces.{u}).app (op ⦋0⦌)))).2
      kanComplexNerve.point.{u}
  obtain ⟨q, hq⟩ := exists_leftSystems_vertex z
  have hp₀q : p₀.app _ q = kanComplexNerve.point.{u} :=
    (congrArg ((pointLeftFibrationsToSpaces.{u}).app _) hq).trans hz
  let w : leftUniverse.{u} _⦋0⦌ := r₀.app _ q
  refine ⟨G ≫ p₀, w.1, w.2, hGe.comp hp, fun d o => ?_, ?_⟩
  · have hsub : ∀ a : (Δ[0] : SSet.{u}).obj d, a = o := fun _ =>
      out.stdSimplex_ext fun _ => Subsingleton.elim (α := Fin 1) _ _
    have hw := atPoint_familyCategoryEquiv (op ⦋0⦌)
      ⟨q.1.family, IsLeftSimplex.onSimplices _ _ q.2⟩
      (stdSimplex.obj₀Equiv.symm 0)
    have hX : (q.1.obj 0).left = (Δ[0] : SSet.{u}) :=
      congrArg (fun x : infinityCategoryOfSpaces.{u} _⦋0⦌ => (x.obj ⟨⟨0⟩⟩).obj) hp₀q
    have : Subsingleton ((q.1.obj 0).left.obj d) := by
      rw [hX]
      exact stdSimplex.objEquiv.injective.subsingleton
    obtain ⟨x⟩ : Nonempty ((q.1.obj 0).left.obj d) := by
      rw [hX]
      exact ⟨stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)⟩
    change Nonempty (w.1.Fibre o) ∧ Subsingleton (w.1.Fibre o)
    rw [show w.1 = _ from hw]
    let t := (q.1.system.map 0).app d (x, out.single 0 d)
    have ht : ∀ b : ((Δ[0] : SSet.{u}) ⊗ Δ[0]).obj d, t.1 = b := fun b =>
      Prod.ext ((hsub _).trans (hsub _).symm) ((hsub _).trans (hsub _).symm)
    refine ⟨⟨q.1.family.transport (ht _) t.2⟩, ⟨fun a a' => ?_⟩⟩
    have key : ∀ (b : ((Δ[0] : SSet.{u}) ⊗ Δ[0]).obj d) (v : q.1.family.Fibre b),
        (⟨b, v⟩ : q.1.family.total.obj d) = t := fun b v => by
      obtain ⟨y, hy, -⟩ := q.1.system.existsUnique 0 ⟨b, v⟩ ((hsub _).trans (hsub _).symm)
      obtain rfl : y = x := Subsingleton.elim _ _
      exact hy.symm
    exact eq_of_heq (Sigma.mk.inj_iff.1 ((key _ a).trans (key _ a').symm)).2
  · rw [← hp₀q]
    exact nonempty_hoIso_map p₀ ((vertexIso_app_of_areNaturallyEquivalent hG q).elim
      fun i => ⟨i.symm⟩)

/-- **Colimit-preserving functors out of spaces that agree at the point agree at every space.** -/
theorem vertexIso_app_of_vertexIso_point {D : SSet.{u + 1}} [Quasicategory D]
    {F G : infinityCategoryOfSpaces.{u} ⟶ D} (hF : PreservesSmallColimits.{u} F)
    (hG : PreservesSmallColimits.{u} G)
    (h : VertexIso D (F.app _ kanComplexNerve.point.{u}) (G.app _ kanComplexNerve.point.{u}))
    (x : infinityCategoryOfSpaces.{u} _⦋0⦌) : VertexIso D (F.app _ x) (G.app _ x) := by
  have : Quasicategory infinityCategoryOfSpaces.{u} := quasicategory_infinityCategoryOfSpaces
  obtain ⟨hW, Φ, E, hE, hΦ, hEP, hEpt⟩ := exists_universe_equivalence.{u}
  obtain ⟨-, -, Ψ, -, hΨ⟩ := id hΦ
  obtain ⟨K, c, hK, hc₀, hc⟩ := exists_isColimitCocone_universe (hE := hE) hEP (Ψ.app _ x)
  have hΦc := (preservesSmallColimits_iff Φ).1 hΦ.preservesSmallColimits K hK c _ hc
  obtain ⟨i⟩ := h
  have ha : VertexIso D (F.app _ (Φ.app _ (universeVertex E hE)))
      (G.app _ (Φ.app _ (universeVertex E hE))) := by
    obtain ⟨a⟩ := nonempty_hoIso_map F hEpt
    obtain ⟨b⟩ := nonempty_hoIso_map G hEpt
    exact ⟨a ≪≫ i ≪≫ b.symm⟩
  obtain ⟨j⟩ := vertexIso_app_of_constant_diagram hF hG hK hΦc
    (by rw [← Category.assoc, hc₀, const_comp]) ha
  have hx := vertexIso_app_of_areNaturallyEquivalent hΨ x
  obtain ⟨a⟩ := nonempty_hoIso_map F hx
  obtain ⟨b⟩ := nonempty_hoIso_map G hx
  exact ⟨a.symm ≪≫ j ≪≫ b⟩

end FoundationalLemmas.SigmaInfinity
