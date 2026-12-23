import Canon.DerivedGeometry.ClassicalDeRham
import Canon.DerivedGeometry.ClassifyingMap
import Canon.LanglandsStatement.LocalSystem
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.DiscreteConerves
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.TorsorPoints
import Canon.Lemmas.DerivedGeometry.ToDeRham
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.NerveColimit
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.NerveEquivalent
import Canon.Lemmas.LanglandsTheory.LocalSystem.SquareRootTorsor

/-!
# The de Rham prestack of a classifying prestack

For a group `G` the de Rham prestack `Z` of the prestack of trivial torsors receives the
classifying prestack by reduction, and has a section over all animated algebras.  On the empty
scheme local systems with values in `Z` form the point, as `G` has one point over the zero algebra.

## Main results

* `LanglandsTheory.reductionMap`: the map `pt/G ⟶ Z` of classifying prestacks.
* `LanglandsTheory.isIso_localSystems_empty_proj`: local systems on the empty scheme.
* `LanglandsTheory.not_areNaturallyEquivalentOver_reductionMap`: for the group of order two the map
  does not extend to any derived stack under the classifying prestack.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet AlgebraicGeometry DerivedGeometry
  MonoidalCategory CartesianMonoidalCategory LanglandsStatement
open InfinityCat (mappingFibration)

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [CommRing k] (H : Type u) [CommRing H] [HopfAlgebra k H]

/-- The de Rham prestack of the classifying prestack. -/
abbrev reducedClassifying : Prestack k :=
  (ClassicalPrestack.classifying (affineGroupFunctor k H)).deRham

/-- The trivial torsor over each algebra. -/
def trivialTorsorFunctor : CommAlgCat.{u} k ⥤
    ActedFunctor.QuotientPoint (ActedFunctor.point (affineGroupFunctor k H)) where
  obj R := ⟨R, PUnit.unit⟩
  map f := ⟨f, 1, rfl⟩
  map_id _ := ActedFunctor.QuotientPoint.Hom.ext rfl rfl
  map_comp _ _ := ActedFunctor.QuotientPoint.Hom.ext rfl
    ((congrArg (fun x => (1 : (affineGroupFunctor k H).obj _) * x) (map_one _)).trans
      (one_mul _)).symm

/-- The section of the trivial torsors. -/
def reducedSection : (Prestack.point k : Prestack k) ⟶ reducedClassifying H :=
  ObjectProperty.homMk (Over.homMk
    (Subcomplex.lift (lift (animatedAlgebras.reducedPiZero k ≫ nerveMap (trivialTorsorFunctor H))
      (𝟙 _)) (by rintro d _ ⟨a, rfl⟩; rfl))
    ((Subcomplex.lift_ι_assoc _ _ _).trans (lift_snd _ _)))

/-- A group has one point over a zero algebra. -/
theorem subsingleton_groupPoints {R : CommAlgCat.{u} k} [Subsingleton R] :
    Subsingleton (HopfAlgebra.Points k H R) :=
  ⟨fun _ _ => Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ => Subsingleton.elim _ _))⟩

/-- Chains of trivial torsors over zero algebras are determined by the algebras. -/
theorem trivialTorsorChain_eq {n : ℕ} (x y : ComposableArrows
      (ActedFunctor.QuotientPoint (ActedFunctor.point (affineGroupFunctor k H))) n)
    (h : x ⋙ ActedFunctor.QuotientPoint.forget _ = y ⋙ ActedFunctor.QuotientPoint.forget _)
    (h₀ : ∀ i, Subsingleton (y.obj i).base) : x = y := by
  have ho : ∀ i, x.obj i = y.obj i := fun i => by
    have hb : (x.obj i).base = (y.obj i).base := Functor.congr_obj h i
    revert hb
    generalize x.obj i = a
    generalize y.obj i = b
    rintro hb
    obtain ⟨a, ⟨⟩⟩ := a
    obtain ⟨b, ⟨⟩⟩ := b
    obtain rfl : a = b := hb
    rfl
  refine CategoryTheory.Functor.ext ho fun i j f => ActedFunctor.QuotientPoint.Hom.ext ?_ ?_
  · have hm := Functor.congr_hom h f
    refine hm.trans ?_
    change _ = (ActedFunctor.QuotientPoint.forget _).map (eqToHom (ho i) ≫ y.map f ≫
      eqToHom (ho j).symm)
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    rfl
  · have : Subsingleton (x.obj j).base := by rw [ho j]; exact h₀ j
    exact (subsingleton_groupPoints H).elim _ _

/-- The de Rham prestack of the empty scheme lies over algebras with zero reduced components. -/
theorem subsingleton_reducedPiZero_of_empty {n : SimplexCategoryᵒᵖ}
    (P : (schemeDeRham (Over.mk (Scheme.emptyTo (Spec (CommRingCat.of k))))).points.obj n)
    (i : Fin (n.unop.len + 1)) :
    Subsingleton (((animatedAlgebras.reducedPiZero k).app n
      ((schemeDeRham (Over.mk (Scheme.emptyTo (Spec (CommRingCat.of k))))).proj.app n P)).obj i) :=
  by
  have key : ∀ (e : ((Scheme.schemePoints (CommRingCat.of k)).obj
      (Over.mk (Scheme.emptyTo (Spec (CommRingCat.of k))))).Elements), Subsingleton e.1 := by
    rintro ⟨R, f⟩
    refine not_nontrivial_iff_subsingleton.1 fun _ => ?_
    exact (IsEmpty.false (α := (∅ : Scheme.{u})) ((CommaMorphism.left f) (Classical.arbitrary
      (PrimeSpectrum R))))
  refine Eq.mp ?_ (key (P.1.1.obj i))
  exact congrArg (fun R : CommAlgCat.{u} k => Subsingleton R)
    (Functor.congr_obj (P.2 : P.1.1 ⋙ _ = _) i)

/-- Two maps to trivial torsors over reductions agree on the empty scheme. -/
theorem hom_reducedClassifying_eq {T : Over (animatedAlgebras k)}
    (g : T ⟶ (schemeDeRham (Over.mk (Scheme.emptyTo (Spec (CommRingCat.of k))))).obj)
    (a b : T ⟶ (reducedClassifying H).obj) : a = b := by
  refine Over.OverMorphism.ext (SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun t => ?_)
  have ha := ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w a) n) t
  have hb := ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w b) n) t
  have hg := ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w g) n) t
  have h : (a.left.app n t).1.2 = (b.left.app n t).1.2 := ha.trans hb.symm
  refine Subtype.ext (Prod.ext (trivialTorsorChain_eq H _ _ ?_ fun i => ?_) h)
  · exact (a.left.app n t).2.trans ((congrArg _ h).trans (b.left.app n t).2.symm)
  · have := subsingleton_reducedPiZero_of_empty (g.left.app n t) i
    refine Eq.mp ?_ this
    exact congrArg (fun R : CommAlgCat.{u} k => Subsingleton R)
      ((congrArg (fun A => ((animatedAlgebras.reducedPiZero k).app n A).obj i)
        (hg.trans hb.symm)).trans (Functor.congr_obj ((b.left.app n t).2 : _ ⋙ _ = _) i).symm)

/-- Local systems with values in a prestack with a unique map from every family over `X_dR`
form the point. -/
theorem isIso_localSystems_proj (X : Over (Spec (CommRingCat.of k))) (Z : Prestack k)
    (σ : Prestack.point k ⟶ Z)
    (h : ∀ {T : Over (animatedAlgebras k)}, (T ⟶ (schemeDeRham X).obj) →
      ∀ a b : T ⟶ Z.obj, a = b) :
    IsIso (localSystems X Z).proj := by
  have : ∀ n, IsIso ((localSystems X Z).proj.app n) := fun n =>
    (isIso_iff_bijective _).2 ⟨fun (x : InfinityCat.MappingSimplex _ _ n)
        (y : InfinityCat.MappingSimplex _ _ n)
        (hxy : SSet.yonedaEquiv x.base = SSet.yonedaEquiv y.base) =>
      InfinityCat.MappingSimplex.eq_of_map_eq (SSet.yonedaEquiv.injective hxy)
        (h (Over.homMk (pullback.snd _ _) rfl) _ _),
      fun s => ⟨InfinityCat.MappingSimplex.mk (SSet.yonedaEquiv.symm s)
        (Over.homMk ((InfinityCat.arrowsOut _).obj _).hom (Category.comp_id _) ≫ σ.hom),
        Equiv.apply_symm_apply _ _⟩⟩
  exact NatIso.isIso_of_isIso_app _

/-- Local systems on the empty scheme with values in reduced trivial torsors form the point. -/
theorem isIso_localSystems_empty_proj :
    IsIso (localSystems (Over.mk (Scheme.emptyTo (Spec (CommRingCat.of k))))
      (reducedClassifying H)).proj :=
  isIso_localSystems_proj _ _ (reducedSection H) fun g => hom_reducedClassifying_eq H g

/-- Local systems on any scheme with values in the point form the point. -/
theorem isIso_localSystems_point_proj (X : Over (Spec (CommRingCat.of k))) :
    IsIso (localSystems X (Prestack.point k)).proj :=
  isIso_localSystems_proj X _ (𝟙 _) fun _ a b => Over.OverMorphism.ext
    ((Category.comp_id a.left).symm.trans ((Over.w a).trans ((Over.w b).symm.trans
      (Category.comp_id b.left))))

/-- The trivial torsors, pushed along a natural map of algebras. -/
def pushFunctor (Ψ : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k) (θ : 𝟭 _ ⟶ Ψ) :
    ActedFunctor.QuotientPoint (ActedFunctor.point (affineGroupFunctor k H)) ⥤
      ActedFunctor.QuotientPoint (ActedFunctor.point (affineGroupFunctor k H)) where
  obj a := ⟨Ψ.obj a.base, PUnit.unit⟩
  map {_ b} f := ⟨Ψ.map f.base, (affineGroupFunctor k H).map (θ.app b.base) f.elem, rfl⟩
  map_id a := ActedFunctor.QuotientPoint.Hom.ext (Ψ.map_id _) (map_one _)
  map_comp {a b c} f g := ActedFunctor.QuotientPoint.Hom.ext (Ψ.map_comp _ _) (by
    refine (map_mul _ _ _).trans ?_
    refine congrArg ((affineGroupFunctor k H).map (θ.app c.base) g.elem * ·) ?_
    refine (DFunLike.congr_fun (congrArg GrpCat.Hom.hom
      ((affineGroupFunctor k H).map_comp g.base (θ.app c.base))) f.elem).symm.trans ?_
    refine Eq.trans ?_ (DFunLike.congr_fun (congrArg GrpCat.Hom.hom
      ((affineGroupFunctor k H).map_comp (θ.app b.base) (Ψ.map g.base))) f.elem)
    exact congrArg (fun m => (affineGroupFunctor k H).map m f.elem) (θ.naturality g.base))

variable (k) in
/-- `π₀` of discrete algebras, reduced, receives the algebras naturally. -/
theorem exists_reductionFunctor :
    ∃ (Ψ : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k) (θ : 𝟭 _ ⟶ Ψ),
      (∀ R : CommAlgCat.{u} k, IsReduced R → Function.Bijective (θ.app R).hom) ∧
      animatedAlgebras.ofAlgebraFunctor k ≫ animatedAlgebras.reducedPiZero k = nerveMap Ψ := by
  obtain ⟨Φ, ⟨e⟩, h⟩ := exists_functor_ofAlgebraFunctor_piZero k
  refine ⟨Φ ⋙ CommAlgCat.nilradicalReduction k,
    e.inv ≫ Functor.whiskerLeft Φ (CommAlgCat.toReduction k), fun R hR => ?_, ?_⟩
  · have : IsReduced ((𝟭 (CommAlgCat.{u} k)).obj R) := hR
    have : IsReduced (Φ.obj R) := isReduced_of_injective
      (CommAlgCat.algEquivOfIso (e.app R)).toRingHom (CommAlgCat.algEquivOfIso (e.app R)).injective
    exact (((Ideal.Quotient.mk_bijective_iff_eq_bot _).2 (nilradical_eq_zero _)).comp
      (ConcreteCategory.bijective_of_isIso (e.inv.app R)))
  · change _ ≫ animatedAlgebras.piZero k ≫ _ = _
    rw [reassoc_of% h]
    rfl

/-- The map of classifying prestacks to the de Rham prestack, with its functor. -/
def reductionMap (Ψ : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k) (θ : 𝟭 _ ⟶ Ψ)
    (h : animatedAlgebras.ofAlgebraFunctor k ≫ animatedAlgebras.reducedPiZero k = nerveMap Ψ) :
    classifyingPoints k H ⟶ (reducedClassifying H).obj :=
  Over.homMk
    (Subcomplex.lift (lift (nerveMap (pushFunctor H Ψ θ)) (classifyingPoints k H).hom) (by
      rintro d _ ⟨x, rfl⟩
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app h d)
        ((ClassicalPrestack.classifying (affineGroupFunctor k H)).pointsProjection.app d x)).symm))
    ((Subcomplex.lift_ι_assoc _ _ _).trans (lift_snd _ _))

/-- The counit sends every point to the trivial one. -/
theorem classifyingFunctor_counit_comp_push (Ψ : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k)
    (θ : 𝟭 _ ⟶ Ψ) :
    ActedFunctor.QuotientPoint.forget (ActedFunctor.point (affineGroupFunctor k k)) ⋙ Ψ ⋙
        trivialTorsorFunctor H =
      ((classifyingFunctor (Bialgebra.counitBialgHom k H)).toFunctor :
          ActedFunctor.QuotientPoint (ActedFunctor.point (affineGroupFunctor k k)) ⥤
            ActedFunctor.QuotientPoint (ActedFunctor.point (affineGroupFunctor k H))) ⋙
        pushFunctor H Ψ θ := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun a b f => heq_of_eq ?_
  refine ActedFunctor.QuotientPoint.Hom.ext rfl ?_
  have hs : f.elem = (1 : HopfAlgebra.Points k k b.base) :=
    Units.ext (WithConv.ofConv_injective (Subsingleton.elim (α := k →ₐ[k] b.base) _ _))
  change 1 = (affineGroupFunctor k H).map (θ.app b.base)
    (pointsPrecomp (Bialgebra.counitBialgHom k H) b.base f.elem)
  rw [hs, map_one]
  exact (map_one _).symm

/-- The section is induced by the map from the trivial group. -/
theorem isInducedClassifyingMap_reducedSection (Ψ : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k)
    (θ : 𝟭 _ ⟶ Ψ)
    (h : animatedAlgebras.ofAlgebraFunctor k ≫ animatedAlgebras.reducedPiZero k = nerveMap Ψ)
    (η' : classifyingPoints k k ⟶ (Prestack.point k).obj) :
    IsInducedClassifyingMap (Bialgebra.counitBialgHom k H) η' (reductionMap H Ψ θ h)
      (reducedSection H) := by
  have : SSet.InnerFibration (reducedClassifying (k := k) H).proj :=
    SSet.leftFibrations.innerFibration (reducedClassifying H).property
  have hη : η'.left = (classifyingPoints k k).hom := (Category.comp_id _).symm.trans (Over.w η')
  have e : η'.left ≫ (reducedSection H).hom.left =
      (classifyingPointsMap (Bialgebra.counitBialgHom k H)).left ≫
        (reductionMap H Ψ θ h).left := by
    refine (cancel_mono (Subcomplex.ι _)).1 (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · change η'.left ≫ animatedAlgebras.reducedPiZero k ≫ nerveMap (trivialTorsorFunctor H) =
        nerveMap ((classifyingFunctor (Bialgebra.counitBialgHom k H)).toFunctor :
            ActedFunctor.QuotientPoint (ActedFunctor.point (affineGroupFunctor k k)) ⥤
              ActedFunctor.QuotientPoint (ActedFunctor.point (affineGroupFunctor k H))) ≫
          nerveMap (pushFunctor H Ψ θ)
      rw [hη]
      change (nerveMap (ActedFunctor.QuotientPoint.forget _) ≫
        animatedAlgebras.ofAlgebraFunctor k) ≫ animatedAlgebras.reducedPiZero k ≫ _ = _
      rw [Category.assoc, reassoc_of% h]
      exact congrArg nerveMap (classifyingFunctor_counit_comp_push H Ψ θ)
    · change η'.left ≫ 𝟙 _ = (classifyingPointsMap (Bialgebra.counitBialgHom k H)).left ≫
        (classifyingPoints k H).hom
      exact (Category.comp_id _).trans (hη.trans
        (Over.w (classifyingPointsMap (Bialgebra.counitBialgHom k H))).symm)
  rw [IsInducedClassifyingMap, e]
  exact InfinityCat.CatTransfer.areNaturallyEquivalentOver_rfl _

section OrderTwo

variable {k : Type u} [Field k]

/-- The group of order two has only constant points over a domain. -/
theorem pointsMap_eq_self {R : CommAlgCat.{u} k} [IsDomain R] (h : R →ₐ[k] R)
    (s : HopfAlgebra.Points k (AddMonoidAlgebra k (ZMod 2)) R) :
    HopfAlgebra.pointsMap k _ h s = s := by
  refine Units.ext (WithConv.ofConv_injective (AlgHom.ext fun x => ?_))
  let φ := (s : WithConv (AddMonoidAlgebra k (ZMod 2) →ₐ[k] R)).ofConv
  change h (φ x) = φ x
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single n c => ?_
  suffices h (φ (AddMonoidAlgebra.single n 1)) = φ (AddMonoidAlgebra.single n 1) by
    rw [show AddMonoidAlgebra.single n c = c • AddMonoidAlgebra.single n (1 : k) by
      rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one], map_smul, map_smul, this]
  have e : φ (AddMonoidAlgebra.single n 1) * φ (AddMonoidAlgebra.single n 1) = 1 := by
    rw [← map_mul, AddMonoidAlgebra.single_mul_single, one_mul,
      show n + n = 0 by revert n; decide, ← AddMonoidAlgebra.one_def, map_one]
  rcases mul_self_eq_one_iff.1 e with e' | e' <;> rw [e'] <;> simp

variable [IsAlgClosed k] [CharZero k]

local instance : Algebra ℚ k := DivisionRing.toRatAlgebra

/-- **The reduction of trivial torsors does not extend to a derived stack**: a derived stack
glues the square roots to a point over the squares, and over the squares there are only trivial
torsors. -/
theorem not_areNaturallyEquivalentOver_reductionMap
    (hT : InfinityCat.IsEquivalence (toAnimated k))
    (Ψ : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k) (θ : 𝟭 _ ⟶ Ψ)
    (hθ : ∀ R : CommAlgCat.{u} k, IsReduced R → Function.Bijective (θ.app R).hom)
    (h : animatedAlgebras.ofAlgebraFunctor k ≫ animatedAlgebras.reducedPiZero k = nerveMap Ψ)
    {Y : Over (animatedAlgebras k)} (hY : IsDerivedStack Y)
    (η : classifyingPoints k (AddMonoidAlgebra k (ZMod 2)) ⟶ Y)
    (f : Y ⟶ (reducedClassifying (AddMonoidAlgebra k (ZMod 2))).obj) :
    ¬ InfinityCat.AreNaturallyEquivalentOver
      (reducedClassifying (AddMonoidAlgebra k (ZMod 2))).proj (η.left ≫ f.left)
      (reductionMap (AddMonoidAlgebra k (ZMod 2)) Ψ θ h).left := by
  intro hη
  let H := AddMonoidAlgebra k (ZMod 2)
  let Z := reducedClassifying (k := k) H
  have := animatedAlgebras.quasicategory k
  obtain ⟨ψ, hψ⟩ := exists_torsorsMap (H := H)
    (fun F hF => ⟨_, _, _, hF.isAugmentedCechConerve_ofAlgebra hT⟩) inferInstance hY η
  have : SSet.InnerFibration Z.proj := SSet.leftFibrations.innerFibration Z.property
  have h₁ := (InfinityCat.CatTransfer.areNaturallyEquivalentOver_trans
    (SSet.leftFibrations.isCoCartesianFibration (p := Z.proj) Z.property)
    (InfinityCat.CatTransfer.areNaturallyEquivalentOver_comp_right (r := Z.proj) f.left
      (Over.w f) hψ) hη).areNaturallyEquivalent.comp_right ((Subcomplex.ι _) ≫ fst _ _)
  -- the functor from torsors to trivial torsors
  let F : LocallyTrivialTorsor k H ⥤
      ActedFunctor.QuotientPoint (ActedFunctor.point (affineGroupFunctor k H)) :=
    InfinityCat.functorOfNerveMap (ψ.left ≫ f.left ≫ Subcomplex.ι _ ≫ fst _ _)
  have hF : InfinityCat.AreNaturallyEquivalent
      (nerveMap (torsorClassifyingFunctor k H ⋙ F)) (nerveMap (pushFunctor H Ψ θ)) := by
    refine Eq.mp ?_ h₁
    refine congrArg₂ InfinityCat.AreNaturallyEquivalent ?_ ?_
    · change ((nerveMap (classifyingToTorsors k H).toFunctor ≫ ψ.left) ≫ f.left) ≫ _ =
        nerveMap (classifyingToTorsors k H).toFunctor ≫ nerveMap F
      exact (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (InfinityCat.nerveMap_functorOfNerveMap _).symm))
    · change lift (nerveMap (pushFunctor H Ψ θ)) (classifyingPoints k H).hom ≫ fst _ _ = _
      exact lift_fst _ _
  obtain ⟨c⟩ := InfinityCat.nonempty_iso_of_areNaturallyEquivalent_nerveMap hF
  obtain ⟨A, U, ι, σ, hA, hισ, ⟨a⟩, hz⟩ := exists_squareRootTorsor k
  let q : ActedFunctor.QuotientPoint (ActedFunctor.point (affineGroupFunctor k H)) :=
    ⟨A, PUnit.unit⟩
  let T := torsorClassifyingFunctor k H
  let a' : U ⟶ T.obj q := ⟨ι, a⟩
  let s : q ⟶ q := ⟨σ, 1, rfl⟩
  obtain ⟨e, he, -⟩ := a.existsUnique_extend (χ := AlgHom.id k A) (χ' := (ι ≫ σ).hom)
    (fun b => by rw [hισ]; rfl) (a' ≫ T.map s).map
  let g := (fullyFaithfulClassifyingFunctor k H).preimage (⟨𝟙 A, e⟩ : T.obj q ⟶ T.obj q)
  have hag : a' ≫ T.map g = a' ≫ T.map s := by
    rw [Functor.FullyFaithful.map_preimage]
    exact LocallyTrivialTorsor.Hom.ext ((Category.comp_id ι).trans hισ.symm) he
  -- the group element of the gluing is trivial
  have hg : g.elem = 1 := by
    let m := F.map a' ≫ c.hom.app q
    have hm : m ≫ (pushFunctor H Ψ θ).map g = m ≫ (pushFunctor H Ψ θ).map s := by
      have key : ∀ x : q ⟶ q,
          m ≫ (pushFunctor H Ψ θ).map x = F.map (a' ≫ T.map x) ≫ c.hom.app q := fun x =>
        (Category.assoc _ _ _).trans ((congrArg (F.map a' ≫ ·) (c.hom.naturality x).symm).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ c.hom.app q) (F.map_comp _ _).symm)))
      rw [key, key, hag]
    have hd := hθ A inferInstance
    have : IsDomain ((𝟭 (CommAlgCat.{u} k)).obj A) := hA
    have : IsDomain (Ψ.obj A) :=
      (AlgEquiv.ofBijective (θ.app A).hom hd).symm.injective.isDomain
    have he' := congrArg ActedFunctor.QuotientPoint.Hom.elem hm
    change _ * _ = _ * _ at he'
    change HopfAlgebra.pointsMap k H (θ.app A).hom g.elem *
      HopfAlgebra.pointsMap k H (Ψ.map g.base).hom m.elem =
      HopfAlgebra.pointsMap k H (θ.app A).hom 1 *
        HopfAlgebra.pointsMap k H (Ψ.map σ).hom m.elem at he'
    have hg' : HopfAlgebra.pointsMap k H (θ.app A).hom g.elem = 1 :=
      mul_right_cancel (b := (show HopfAlgebra.Points k H (Ψ.obj A) from m.elem))
        (((congrArg (_ * ·)
            (pointsMap_eq_self (R := Ψ.obj A) (Ψ.map g.base).hom m.elem)).symm.trans he').trans
          (congrArg₂ (· * ·) (map_one _)
            (pointsMap_eq_self (R := Ψ.obj A) (Ψ.map σ).hom m.elem)))
    refine Units.ext (WithConv.ofConv_injective (AlgHom.ext fun x => hd.injective ?_))
    refine (DFunLike.congr_fun (congrArg (fun u : HopfAlgebra.Points k H (Ψ.obj A) =>
      (u : WithConv (H →ₐ[k] Ψ.obj A)).ofConv) hg') x).trans ?_
    change (1 : WithConv (H →ₐ[k] Ψ.obj A)).ofConv x =
      (θ.app A).hom ((1 : WithConv (H →ₐ[k] A)).ofConv x)
    simp [AlgHom.convOne_apply]
  have hfix : a' ≫ T.map s = a' := by
    rw [← hag, show g = 𝟙 q from ActedFunctor.QuotientPoint.Hom.ext
      (congrArg LocallyTrivialTorsor.Hom.base
        ((fullyFaithfulClassifyingFunctor k H).map_preimage
          (⟨𝟙 A, e⟩ : T.obj q ⟶ T.obj q))) hg,
      T.map_id, Category.comp_id]
  -- the unit section is moved along with the base
  obtain ⟨r, ⟨hr, hrb⟩, -⟩ :=
    (HopfAlgebra.AffineTorsor.trivialisation k H A).existsUnique_algHom
    (1 : WithConv (H →ₐ[k] A)).ofConv (AlgHom.id k A)
    fun b => ((1 : WithConv (H →ₐ[k] A)).ofConv.commutes b).trans (AlgHom.commutes _ b).symm
  have hrs : r.comp (classifyingTrivialMap k H s).toAlgHom = σ.hom.comp r := by
    refine (HopfAlgebra.AffineTorsor.trivialisation k H A).algHom_ext (fun x => ?_) fun b => ?_
    · have hs := congrArg (fun v => v.toAlgHom x) (classifyingTrivialMap_spec k H s)
      change (classifyingTrivialMap k H s).toAlgHom
        ((HopfAlgebra.AffineTorsor.trivialisation k H A).toAlgHom x) =
        (HopfAlgebra.AffineTorsor.translateLeft (1 : HopfAlgebra.Points k H A)⁻¹
          (HopfAlgebra.AffineTorsor.trivialisation k H A)).toAlgHom x at hs
      rw [inv_one, HopfAlgebra.AffineTorsor.translateLeft_one] at hs
      change r _ = σ.hom (r _)
      refine (congrArg r hs).trans ?_
      refine (DFunLike.congr_fun hr x).trans ?_
      refine Eq.trans ?_ (congrArg σ.hom (DFunLike.congr_fun hr x)).symm
      simp [AlgHom.convOne_apply]
    · change r _ = σ.hom (r _)
      refine (congrArg r ((classifyingTrivialMap k H s).map_algebraMap b)).trans ?_
      exact (DFunLike.congr_fun hrb _).trans (congrArg σ.hom (DFunLike.congr_fun hrb b).symm)
  refine hz (r.comp a.toAlgHom) (fun b => ?_) ?_
  · change r (a.toAlgHom _) = _
    rw [a.map_algebraMap]
    exact DFunLike.congr_fun hrb _
  · refine AlgHom.ext fun y => ((DFunLike.congr_fun hrs (a.toAlgHom y)).symm.trans ?_)
    exact congrArg r
      (DFunLike.congr_fun (congrArg (fun v : U ⟶ T.obj q => v.map.toAlgHom) hfix) y)

end OrderTwo

end LanglandsTheory

end
