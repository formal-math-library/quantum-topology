import Canon.Lemmas.FurtherTheory.ProductTensor.InitialPieces
import Canon.Lemmas.FurtherTheory.RelativeTensor.PointTarget
import Canon.Lemmas.InfinityCat.CommutativeModules.Product
import Canon.Lemmas.InfinityCat.FunctorModule.Zero
import Canon.Lemmas.FurtherNotions.SelfModule.TrivialAction

/-!
# The trivial action

The objects of a symmetric monoidal infinity-category act on every infinity-category `N` by the
identity: the zero module times `N` is a module with underlying infinity-category `N`.  This action
does not preserve colimits in the objects that act, except if `N` is a point.

## Main results

* `InfinityCat.isCommutativeModule_trivialModule`, `InfinityCat.isActionFunctor_snd_trivialModule`
* `InfinityCat.IsCommutativeModule.isEquivalence_toPoint_of_snd`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  FurtherNotions

namespace InfinityCat

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}

/-- If the action of one object and forgetting it are the same functor, up to natural equivalence,
then all objects act by the identity. -/
theorem IsCommutativeModule.isActionFunctor_snd (h : IsCommutativeModule q s r)
    {F D : (fibre s (NMarked.pt 1) : SSet.{u}) ⟶ fibre s (NMarked.pt 0)}
    (hF : IsAssociatedFunctor s (NMarked.forgetEdge Unit 1) F)
    (hD : IsAssociatedFunctor s (nerve.edgeMk (fun _ => MarkedPos.marked () :
      MarkedFin.of.{u} (ι := Unit) 1 ⟶ MarkedFin.of 0)) D) (e : AreNaturallyEquivalent D F) :
    IsActionFunctor (associativeMonoidal q)
      (commutativeModuleRestrictionToMonoidal q s r h.comp_eq) (snd _ _) := by
  have sq : IsPullback (pullback.fst s NMarked.cut.{u})
      (commutativeModuleRestrictionToMonoidal q s r h.comp_eq ≫ associativeMonoidal q) s
      NMarked.cut := by
    rw [show commutativeModuleRestrictionToMonoidal q s r h.comp_eq ≫ associativeMonoidal q =
      pullback.snd _ _ from pullback.lift_snd _ _ _]
    exact IsPullback.of_hasPullback _ _
  have hv₀ : NMarked.cut.{u}.app _ (NDelta.pt fun _ : Fin 1 => ⦋0⦌) = NMarked.pt 0 :=
    ComposableArrows.ext₀ rfl
  have hv₁ : NMarked.cut.{u}.app _ (NDelta.pt fun _ : Fin 1 => ⦋1⦌) = NMarked.pt 1 :=
    ComposableArrows.ext₀ rfl
  obtain ⟨e₁, e₀, h₁, h₀, hF'⟩ := exists_isAssociatedFunctor_of_isPullback_named sq
    (NDelta.edgeOf (SimplexCategory.δ (0 : Fin 2))) (NMarked.forgetEdge Unit 1) hv₁ hv₀
    OrderedMonoidModule.map_cut_edge_one hF
  obtain ⟨e₁', e₀', h₁', h₀', hD'⟩ := exists_isAssociatedFunctor_of_isPullback_named sq
    (NDelta.edgeOf (SimplexCategory.δ (1 : Fin 2))) _ hv₁ hv₀
    OrderedMonoidModule.map_cut_edge_zero hD
  obtain rfl : e₁' = e₁ := Iso.ext ((cancel_mono (fibre s _).ι).1 (h₁'.trans h₁.symm))
  obtain rfl : e₀' = e₀ := Iso.ext ((cancel_mono (fibre s _).ι).1 (h₀'.trans h₀.symm))
  exact ⟨_, _, hF', hD', (congrArg (AreNaturallyEquivalent _) (lift_snd _ _)).mpr
    ((e.comp_right _).comp_left _)⟩

/-- An infinity-category all of whose objects are initial is a point. -/
theorem isEquivalence_toPoint_of_isHomInitial {Z : SSet.{u}} [Quasicategory Z] (z : Z _⦋0⦌)
    (h : ∀ x, IsHomInitial Z x) : IsEquivalence (ZeroCategory.isTerminalPoint.from Z) :=
  ⟨inferInstance, inferInstanceAs (Quasicategory (nerve _)), SSet.const z,
    FurtherTheory.areNaturallyEquivalent_of_isHomInitial (fun _ => h _) (fun _ => h _),
    Eq.mpr (congrArg _ (ZeroCategory.isTerminalPoint.hom_ext _ _)) (areNaturallyEquivalent_refl _)⟩

/-- **If all objects act by the identity and the action preserves colimits, the module is zero**: an
initial object acts by the identity and by zero. -/
theorem IsCommutativeModule.isEquivalence_toPoint_of_snd (h : IsCommutativeModule q s r)
    (hV : HasSmallColimits.{w} (underlying q : SSet.{u}))
    (hM : HasSmallColimits.{w} (fibre s (NMarked.pt 0) : SSet.{u}))
    (hT : PreservesColimitsInEachVariable.{w} (snd
      (deltaUnderlying 1 (associativeMonoidal q) : SSet.{u}) (tensoredUnderlying
        (associativeMonoidal q) (commutativeModuleRestrictionToMonoidal q s r h.comp_eq) :
          SSet.{u}))) :
    IsEquivalence (ZeroCategory.isTerminalPoint.from (fibre s (NMarked.pt 0) : SSet.{u})) := by
  obtain ⟨c, hc⟩ := h.isSymmetricMonoidal.exists_isEquivalence_deltaUnderlying
  obtain ⟨e, he⟩ := h.exists_isEquivalence_tensoredUnderlying
  have := he.1
  have := he.2.1
  have := hc.1
  have := hc.2.1
  obtain ⟨v, hv⟩ := FurtherTheory.exists_isHomInitial_of_hasSmallColimits hV
  obtain ⟨z, -⟩ := FurtherTheory.exists_isHomInitial_of_hasSmallColimits
    (he.hasSmallColimits_iff.2 hM)
  have hz := isEquivalence_toPoint_of_isHomInitial z fun x => by
    have := isHomInitial_app_of_preservesSmallColimits (hT.1 x)
      (isHomInitial_app_of_preservesSmallColimits.{w} hc.preservesSmallColimits hv)
    rw [lift_snd] at this
    exact (congrArg (IsHomInitial _) (SSet.const_app_vertex x _)).mp this
  obtain ⟨_, _, G, h₁, h₂⟩ := he
  exact (congrArg IsEquivalence (ZeroCategory.isTerminalPoint.hom_ext _ _)).mp
    ((show IsEquivalence G from ⟨inferInstance, inferInstance, _, h₂.symm, h₁.symm⟩).comp hz)

/-! ### The trivial module -/

variable (q) (N : SSet.{u})

/-- The total space of the trivial action of the objects of `q` on `N`. -/
noncomputable abbrev trivialModule : SSet.{u} := functorModule (𝟙 NFin.{u}) q ⊗ N

/-- Its map to the finite sets with a marked point. -/
noncomputable abbrev trivialModule.toBase : trivialModule q N ⟶ NMarked.{u} Unit :=
  fst _ N ≫ functorModule.toBase (𝟙 NFin.{u}) q

/-- Its map to the objects that act. -/
noncomputable abbrev trivialModule.toAlgebra : trivialModule q N ⟶ V :=
  fst _ N ≫ functorModule.toAlgebra (𝟙 NFin.{u}) q

variable {q} [Quasicategory N]

/-- It is a module. -/
theorem isCommutativeModule_trivialModule (hq : IsSymmetricMonoidal q) :
    IsCommutativeModule q (trivialModule.toBase q N) (trivialModule.toAlgebra q N) :=
  (isCommutativeModule_zeroModule hq).prodRight N

/-- The underlying infinity-category is `N`. -/
theorem isEquivalence_fibre_trivialModule (hq : IsSymmetricMonoidal q) :
    IsEquivalence ((fibre (trivialModule.toBase q N) (NMarked.pt 0)).ι ≫ snd _ N) := by
  have hi : IsIso (snd (nerve PUnit.{u + 1}) N) :=
    ⟨lift (ZeroCategory.isTerminalPoint.from N) (𝟙 N), CartesianMonoidalCategory.hom_ext _ _
      (ZeroCategory.isTerminalPoint.hom_ext _ _) (by simp), lift_snd _ _⟩
  refine (congrArg IsEquivalence ?_).mp
    (((isEquivalence_toPoint_functorModule hq).whiskerRight N).iso_comp_iso
      (SectionKan.fibreFstCompIso _ N _) (asIso (snd (nerve PUnit.{u + 1}) N)))
  simp [SectionKan.fibreFstCompIso]

/-- **All objects act by the identity.** -/
theorem isActionFunctor_snd_trivialModule (hq : IsSymmetricMonoidal q) :
    IsActionFunctor (associativeMonoidal q) (commutativeModuleRestrictionToMonoidal q
      (trivialModule.toBase q N) (trivialModule.toAlgebra q N)
      (isCommutativeModule_trivialModule N hq).comp_eq) (snd _ _) := by
  have h := (isCommutativeModule_zeroModule hq).isCoCartesianFibration
  obtain ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration h
    (NMarked.forgetEdge Unit 1)
  obtain ⟨D, hD⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration h
    (nerve.edgeMk (fun _ => MarkedPos.marked () :
      MarkedFin.of.{u} (ι := Unit) 1 ⟶ MarkedFin.of 0))
  have e : AreNaturallyEquivalent D F := areNaturallyEquivalent_of_isEquivalence_toPoint
    (isEquivalence_toPoint_functorModule hq) D F
  exact (isCommutativeModule_trivialModule N hq).isActionFunctor_snd (hF.prodRight N)
    (hD.prodRight N) (((e.whiskerRight N).comp_right _).comp_left _)

end InfinityCat
