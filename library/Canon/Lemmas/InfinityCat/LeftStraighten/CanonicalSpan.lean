import Canon.Lemmas.CobordismGeneral.Localisation.Components
import Canon.Lemmas.InfinityCat.CodiscreteNerveProduct
import Canon.Lemmas.InfinityCat.LeftStraighten.CanonicalSystem
import Canon.Lemmas.InfinityCat.LeftStraighten.Formal.Evaluation
import Canon.Lemmas.InfinityCat.LeftStraighten.Formal.FunctorSpan
import Canon.Lemmas.InfinityCat.LeftStraighten.Formal.Point
import Canon.Lemmas.InfinityCat.LeftStraighten.MappingComplex
import Canon.Lemmas.InfinityCat.LeftStraighten.StepA
import Canon.Lemmas.InfinityCat.LeftStraighten.SystemsToNerve
import Canon.Lemmas.InfinityCat.LocalizationExistence

/-!
# Straightening on strict diagrams

Evaluated at the simplices of `S`, a chain of diagrams of Kan complexes gives chains of Kan
complexes, whose canonical systems over a point have the families of the canonical systems of
the chain.  So the equivalence of functors into spaces with left fibrations read off the span of
left systems takes the evaluation of strict diagrams to their left fibrations of sections.

## Main definitions and results

* `InfinityCat.LeftStraighten.evalChains ψ`: the evaluation of chains of diagrams.
* `InfinityCat.LeftStraighten.exists_straightening_of_diagrams`: the computation.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  SSet InfinityFoundations CobordismGeneral.Localisation

namespace InfinityCat

/-- A map `f` into functors to `Q` and a map `c` into `R` over the same functors to `U` show that
the map given by the span takes the image of `f` to that of `c`. -/
theorem areNaturallyEquivalent_comp_functorSpanMap {P Q U K R N X : SSet.{u}} {p₀ : Q ⟶ P}
    {r₀ : Q ⟶ U} {a : R ⟶ (ihom K).obj U} {b : R ⟶ N} (hp₀ : trivialFibrations p₀)
    (ha : trivialFibrations a) {f : X ⟶ (ihom K).obj Q} {c : X ⟶ R}
    (hca : c ≫ a = f ≫ (ihom K).map r₀) :
    AreNaturallyEquivalent ((f ≫ (ihom K).map p₀) ≫ functorSpanMap hp₀ r₀ ha b) (c ≫ b) := by
  have h := (areNaturallyEquivalent_of_comp_eq (trivialFibrations_functorSpanLeft (r₀ := r₀) hp₀ ha)
    (f := (f ≫ (ihom K).map p₀) ≫
      trivialFibrationSection (trivialFibrations_functorSpanLeft (r₀ := r₀) hp₀ ha))
    (g := Limits.pullback.lift f c hca.symm)
    (by rw [Category.assoc, trivialFibrationSection_comp, Category.comp_id, functorSpanLeft,
      Limits.pullback.lift_fst_assoc])).comp_right
    (Limits.pullback.snd ((ihom K).map r₀) a ≫ b)
  rw [Limits.pullback.lift_snd_assoc, Category.assoc] at h
  exact h

namespace LeftStraighten

variable {I : Type u} [SmallCategory I] {S : SSet.{u}} (ψ : S ⟶ CategoryTheory.nerve I)

/-- The chains of values of chains of diagrams at the simplices of `S`. -/
def evalChains :
    SSet.uliftFunctor.{u + 1, u}.obj S ⊗
        (CategoryTheory.nerve (I ⥤ InfinityCat.Kan.{u}) : SSet.{u + 1}) ⟶
      (CategoryTheory.nerve InfinityCat.Kan.{u} : SSet.{u + 1}) where
  app d := ↾fun p => Functor.prod' (objectsAt ψ p.1.down)
      (p.2 : ComposableArrows (I ⥤ InfinityCat.Kan.{u}) d.unop.len) ⋙
    Functor.uncurry.obj (𝟭 (I ⥤ InfinityCat.Kan.{u})).flip
  naturality d d' θ := ConcreteCategory.hom_ext _ _ fun p => by
    change Functor.prod' (objectsAt ψ (S.map θ p.1.down)) _ ⋙ _ = _
    rw [objectsAt_map]
    rfl

/-- The constant chain over a point. -/
def pointChains : (Δ[0] : SSet.{u}) ⟶ CategoryTheory.nerve (Discrete PUnit.{u + 1}) where
  app d := ↾fun _ => (Functor.const (Fin (d.unop.len + 1))).obj ⟨PUnit.unit⟩
  naturality _ _ _ := rfl

/-- The canonical systems over a point of Kan complexes. -/
def pointSystems :
    (CategoryTheory.nerve InfinityCat.Kan.{u} : SSet.{u + 1}) ⟶ leftSystems (Δ[0] : SSet.{u}) :=
  nerveMap (Functor.const (Discrete PUnit.{u + 1})) ≫ canonicalSystems pointChains

/-- The evaluation at the point of functors on a point. -/
noncomputable def atPoint (U : SSet.{u + 1}) :
    (ihom (SSet.uliftFunctor.{u + 1, u}.obj (Δ[0] : SSet.{u}))).obj U ⟶ U :=
  lift (SSet.const (ULift.up (SSet.stdSimplex.obj₀Equiv.symm 0))) (𝟙 _) ≫
    (ihom.ev (SSet.uliftFunctor.{u + 1, u}.obj (Δ[0] : SSet.{u}))).app U

/-- Evaluating a transpose at the point is putting the point in the first variable. -/
theorem curry_comp_atPoint {W U : SSet.{u + 1}}
    (g : SSet.uliftFunctor.{u + 1, u}.obj (Δ[0] : SSet.{u}) ⊗ W ⟶ U) :
    curry g ≫ atPoint U =
      lift (SSet.const (ULift.up (SSet.stdSimplex.obj₀Equiv.symm 0))) (𝟙 W) ≫ g := by
  refine Eq.trans ?_ (congrArg (lift _ (𝟙 W) ≫ ·) (uncurry_curry g))
  rw [atPoint, uncurry_eq, comp_lift_assoc]
  refine Eq.trans ?_ (lift_whiskerLeft_assoc _ _ _ _).symm
  refine congrArg (· ≫ _) ?_
  exact congrArg₂ lift (comp_const _ _) ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The functor of a family on a point, evaluated there, is the restriction to the simplex. -/
theorem atPoint_familyCategoryEquiv (n : SimplexCategoryᵒᵖ)
    (q : (Family.familyCategory (fun _ e => e.IsLeft) (Δ[0] : SSet.{u})).obj n)
    (z : (Δ[0] : SSet.{u}).obj n) :
    ((atPoint Family.leftUniverse).app n
        (Family.familyCategoryEquiv (hP := Family.IsLeft.property) n q)).1 =
      q.1.pull (yonedaEquiv.symm
        ((z, Family.tautSimplex n) : ((Δ[0] : SSet.{u}) ⊗ Δ[n.unop.len]).obj n)) := by
  have : Subsingleton ((Δ[0] : SSet.{u}).obj n) := stdSimplex.objEquiv.injective.subsingleton
  refine (congrArg (fun t => ((atPoint Family.leftUniverse).app n t).1)
    (Family.familyCategoryEquiv_apply n q)).trans ?_
  refine (congrArg Subtype.val (SSet.yonedaEquiv_comp _ _).symm).trans ?_
  refine (congrArg (fun g : SSet.stdSimplex.obj n.unop ⟶ Family.leftUniverse => (yonedaEquiv g).1)
    (curry_comp_atPoint _)).trans ?_
  exact congrArg (fun w => q.1.pull (yonedaEquiv.symm w)) (Prod.ext (Subsingleton.elim _ _) rfl)

/-- **The families of the canonical systems are those of the evaluated chains over a point.** -/
theorem canonicalSystems_toFunctors :
    canonicalSystems ψ ≫ leftSystemsToFunctors S =
      curry (evalChains ψ ≫ pointSystems ≫ leftSystemsToFunctors (Δ[0] : SSet.{u}) ≫
        atPoint Family.leftUniverse) := by
  refine NatTrans.ext <| funext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_
  change Family.familyCategoryEquiv (hP := Family.IsLeft.property) n
    ⟨systemFamily ψ ((x : ComposableArrows _ n.unop.len) ⋙ kanDiagrams), _⟩ = _
  refine (Family.familyCategoryEquiv_apply n _).trans ?_
  refine Eq.trans (congrArg yonedaEquiv ?_) ((SSet.yonedaEquiv_comp (yonedaEquiv.symm x) _).trans
    (congrArg _ (Equiv.apply_symm_apply _ x)))
  refine Eq.trans ?_ (curry_natural_left _ _)
  refine congrArg curry (NatTrans.ext <| funext fun m => ConcreteCategory.hom_ext _ _ fun p => ?_)
  obtain ⟨⟨s⟩, θ⟩ := p
  refine Subtype.ext ?_
  refine Eq.trans ?_ (atPoint_familyCategoryEquiv m _
    (stdSimplex.objEquiv.symm (SimplexCategory.const m.unop ⦋0⦌ 0))).symm
  refine (Family.ofChains_pull (systemChains ψ (x ⋙ kanDiagrams)) _).trans
    (Eq.trans ?_ (Family.ofChains_pull _ _).symm)
  refine congrArg Family.ofChains (NatTrans.ext <| funext fun l =>
    ConcreteCategory.hom_ext _ _ fun τ => ?_)
  obtain ⟨τ⟩ := τ
  obtain ⟨τ, rfl⟩ := stdSimplex.objEquiv.symm.surjective τ
  change chainAt (x ⋙ kanDiagrams) (objectsAt ψ (S.map τ.op s))
    (stdSimplex.asOrderHom ((SSet.stdSimplex.obj n.unop).map τ.op θ)) = _
  rw [objectsAt_map]
  refine CategoryTheory.Functor.hext (fun t => ?_) (fun t t' f => ?_)
  · rfl
  · refine heq_of_eq ?_
    exact (Category.id_comp _).symm

/-- Left fibrations over a point as Kan complexes. -/
def pointSpaces : SSet.LFib (Δ[0] : SSet.{u}) ⥤ InfinityCat.Kan.{u} :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ Over.forget _) fun X =>
    kanComplex_of_leftFibrations X.property

/-- A chain of maps of left fibrations over a point goes to the chain of maps of Kan complexes. -/
theorem ofNerve_pointLeftFibrationsToSpaces :
    CoherentNerve.ofNerve (SSet.LFib (Δ[0] : SSet.{u})) ≫ pointLeftFibrationsToSpaces =
      nerveMap pointSpaces ≫ CoherentNerve.ofNerve InfinityCat.Kan.{u} := by
  refine NatTrans.ext <| funext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_
  refine CoherentNerve.enrichedFunctor_ext_of_sigma fun i j d p => ?_
  rfl

/-- The sections over a point of a Kan complex. -/
abbrev pointSections : InfinityCat.Kan.{u} ⥤ InfinityCat.Kan.{u} :=
  Functor.const (Discrete PUnit.{u + 1}) ⋙ diagramsToLFib pointChains ⋙ pointSpaces

/-- The sections over a point of a Kan complex are that complex. -/
def pointSectionsIso : pointSections.{u} ≅ 𝟭 InfinityCat.Kan.{u} :=
  NatIso.ofComponents (fun K => ObjectProperty.isoMk _
    { hom :=
        { app := fun d => ↾fun p => p.2.val d.unop (𝟙 _)
          naturality := fun d d' θ => ConcreteCategory.hom_ext _ _ fun p =>
            (congrArg (fun φ => (p.2.val d'.unop φ : K.obj.obj d')) ((Category.id_comp θ.unop).trans
              (Category.comp_id θ.unop).symm)).trans (p.2.compat d.unop d'.unop θ.unop (𝟙 _)) }
      inv :=
        { app := fun d => ↾fun y => ⟨stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0),
            { val := fun k θ => K.obj.map θ.op y
              compat := fun k j φ θ => Functor.map_comp_apply K.obj θ.op φ.op y }⟩
          naturality := fun d d' θ => ConcreteCategory.hom_ext _ _ fun y => by
            refine Family.ofChains_total_ext
              (γ := diagramChains pointChains (kanDiagrams.obj ((Functor.const _).obj K))) rfl ?_
            refine ChainSection.ext (funext fun k => funext fun φ => ?_)
            exact (Functor.map_comp_apply K.obj θ φ.op y).symm }
      hom_inv_id := by
        ext d p
        refine Family.ofChains_total_ext
          (γ := diagramChains pointChains (kanDiagrams.obj ((Functor.const _).obj K)))
          (stdSimplex.objEquiv.injective (Subsingleton.elim _ _)) ?_
        refine ChainSection.ext (funext fun k => funext fun φ => ?_)
        refine (p.2.compat d.unop k φ (𝟙 _)).symm.trans ?_
        exact congrArg (β := K.obj.obj (op k)) (fun χ : k ⟶ d.unop => p.2.val k χ)
          (Category.comp_id φ)
      inv_hom_id := by
        ext d y
        exact Functor.map_id_apply K.obj d y })
    fun f => rfl

/-- The spaces of the canonical systems over a point are the sections over the point. -/
theorem pointSystems_toSpaces :
    pointSystems ≫ leftSystemsToNerve (Δ[0] : SSet.{u}) ≫ pointLeftFibrationsToSpaces =
      nerveMap pointSections ≫ CoherentNerve.ofNerve InfinityCat.Kan.{u} := by
  rw [pointSystems, Category.assoc, reassoc_of% canonicalSystems_toNerve pointChains.{u}]
  refine (congrArg (fun g => nerveMap (Functor.const (Discrete PUnit.{u + 1}) :
      InfinityCat.Kan.{u} ⥤ Discrete PUnit.{u + 1} ⥤ InfinityCat.Kan.{u}) ≫
    nerveMap (diagramsToLFib pointChains) ≫ g) ofNerve_pointLeftFibrationsToSpaces).trans ?_
  rfl

/-- Taking sections over a point is naturally equivalent to the identity on spaces. -/
theorem natEquiv_pointSections :
    SSet.NatEquiv (CoherentNerve.ofNerve InfinityCat.Kan.{u})
      (nerveMap pointSections ≫ CoherentNerve.ofNerve InfinityCat.Kan.{u}) := by
  have : (SimplicialNerve InfinityCat.Kan.{u}).Quasicategory :=
    SSet.quasicategory_infinityCategoryOfSpaces
  have h := natEquiv_nerveMap_comp
    (loc := CoherentNerve.ofNerve InfinityCat.Kan.{u}) (W := MorphismProperty.isomorphisms _)
    (fun e he => by
      have : IsIso (e : ComposableArrows InfinityCat.Kan.{u} 1).hom := he
      exact (ComposableArrows.mk₁_hom e).symm ▸
        LocalizationExistence.isInvertibleEdge_app (CoherentNerve.ofNerve InfinityCat.Kan.{u})
          (isInvertibleEdge_nerve_mk₁ (e : ComposableArrows InfinityCat.Kan.{u} 1).hom))
    pointSectionsIso.inv (fun K => (inferInstance : IsIso (pointSectionsIso.inv.app K)))
  exact h

/-- **Straightening takes evaluations of strict diagrams to their left fibrations of sections.**
An equivalence of functors from `S` into spaces with left fibrations over `S` takes the evaluation
along `ψ` of diagrams of Kan complexes to their left fibrations of sections, up to natural
equivalence. -/
theorem exists_straightening_of_diagrams :
    ∃ Φ : (ihom (SSet.uliftFunctor.{u + 1, u}.obj S)).obj SSet.infinityCategoryOfSpaces.{u} ⟶
        leftFibrationCategory S,
      InfinityCat.IsEquivalence Φ ∧
        SSet.NatEquiv
          (curry (evalChains ψ ≫ CoherentNerve.ofNerve InfinityCat.Kan.{u}) ≫ Φ)
          (nerveMap (diagramsToLFib ψ) ≫ CoherentNerve.ofNerve (SSet.LFib S)) := by
  have : SSet.infinityCategoryOfSpaces.{u}.Quasicategory :=
    SSet.quasicategory_infinityCategoryOfSpaces
  have : (leftFibrationCategory S).Quasicategory := SSet.LFib.quasicategory_nerve S
  have := isIso_pointLeftFibrationsToSpaces.{u}
  let p₀ := leftSystemsToNerve (Δ[0] : SSet.{u}) ≫ pointLeftFibrationsToSpaces
  let r₀ := leftSystemsToFunctors (Δ[0] : SSet.{u}) ≫ atPoint Family.leftUniverse
  have hp₀ : trivialFibrations p₀ :=
    trivialFibrations_comp (trivialFibrations_leftSystemsToNerve _) (trivialFibrations_of_isIso _)
  have : ∀ n, Subsingleton ((SSet.uliftFunctor.{u + 1, u}.obj (Δ[0] : SSet.{u})).obj n) := fun n =>
    (stdSimplex.objEquiv.injective.comp ULift.down_injective).subsingleton
  have : IsIso (atPoint Family.leftUniverse.{u}) := isIso_lift_const_ev _ _
  have hr₀ : trivialFibrations r₀ :=
    trivialFibrations_comp (trivialFibrations_leftSystemsToFunctors _)
      (trivialFibrations_of_isIso _)
  have ha := trivialFibrations_leftSystemsToFunctors S
  refine ⟨functorSpanMap hp₀ r₀ ha (leftSystemsToNerve S),
    isEquivalence_functorSpanMap hp₀ hr₀ ha (trivialFibrations_leftSystemsToNerve S), ?_⟩
  have h₁ := natEquiv_of_areNaturallyEquivalent (areNaturallyEquivalent_comp_functorSpanMap
    (b := leftSystemsToNerve S) hp₀ ha (f := curry (evalChains ψ ≫ pointSystems))
    (c := canonicalSystems ψ) (by
      rw [← curry_natural_right, canonicalSystems_toFunctors, Category.assoc]))
  rw [canonicalSystems_toNerve, ← curry_natural_right] at h₁
  refine natEquiv_trans (natEquiv_comp_right (natEquiv_curry ?_) _) h₁
  rw [Category.assoc, pointSystems_toSpaces]
  refine natEquiv_comp_left _ ?_
  exact natEquiv_pointSections

end LeftStraighten

end InfinityCat
