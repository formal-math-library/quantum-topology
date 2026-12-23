import Canon.DerivedGeometry.ClassifyingMap
import Canon.DerivedGeometry.ClosedSupport
import Canon.DerivedGeometry.SupportCompatibility
import Canon.LanglandsStatement.LocalSystem
import Canon.Lemmas.DerivedGeometry.AnimatedDG.PolynomialPoints
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Exists
import Canon.Lemmas.DerivedGeometry.CorepresentedPoints
import Canon.Lemmas.DerivedGeometry.SmoothPointsInitial
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.StronglyInitialEquivalence
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.TrivialLocalSystemUnique

/-!
# A smooth point of local systems on the point

Over a `ℚ`-algebra `k` local systems on `Spec k` with values in the spectrum of the polynomials in
no variables are equivalent to that spectrum, so the image of its identity point is smooth; and
every classifying prestack maps to the spectrum.

## Main results

* `LanglandsStatement.exists_isEquivalence_localSystems`
* `LanglandsStatement.nonempty_classifyingPoints_hom`
* `LanglandsStatement.exists_smoothPoint_zeroSection`
-/

universe u

open CategoryTheory Simplicial Opposite AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  MonoidalCategory CartesianMonoidalCategory Limits SimplicialCategory
open InfinityCat (mappingFibration)

noncomputable section

namespace LanglandsStatement

/-- The de Rham prestack of the point is the point. -/
theorem isIso_schemeDeRham_proj (k : Type u) [CommRing k] :
    IsIso (schemeDeRham (Over.mk (𝟙 (Spec (CommRingCat.of k))))).proj := by
  let X : Over (Spec (CommRingCat.of k)) := Over.mk (𝟙 _)
  let P := ClassicalPrestack.ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj X)
  let F := (Scheme.schemePoints (CommRingCat.of k)).obj X
  have hu : ∀ R, Unique (F.obj R) := fun R =>
    ⟨⟨(Over.mkIdTerminal (X := Spec (CommRingCat.of k))).from _⟩,
      fun f => (Over.mkIdTerminal (X := Spec (CommRingCat.of k))).hom_ext _ _⟩
  let I : CommAlgCat.{u} k ⥤ F.Elements :=
    { obj := fun R => ⟨R, (hu R).default⟩
      map := fun f => CategoryOfElements.homMk _ _ f ((hu _).uniq _)
      map_id := fun _ => CategoryOfElements.ext F _ _ rfl
      map_comp := fun _ _ => CategoryOfElements.ext F _ _ rfl }
  have hv : ∀ (a b : F.Elements) (h : a = b),
      (eqToHom h : a ⟶ b).val = eqToHom (congrArg Sigma.fst h) := by
    rintro a _ rfl
    rfl
  have hI : CategoryOfElements.π F ⋙ I = 𝟭 _ :=
    CategoryTheory.Functor.ext (fun ⟨R, x⟩ => Sigma.ext rfl (heq_of_eq ((hu R).uniq x).symm))
      fun a b f => CategoryOfElements.ext F _ _ (by
        rw [CategoryOfElements.comp_val, CategoryOfElements.comp_val, hv, hv]
        exact ((Category.id_comp _).trans (Category.comp_id _)).symm)
  have : IsIso P.pointsProjection := by
    refine ⟨nerveMap I, ?_, ?_⟩
    · ext n (x : ComposableArrows F.Elements n.unop.len)
      exact (CategoryTheory.Functor.assoc x _ _).trans ((congrArg (x ⋙ ·) hI).trans x.comp_id)
    · rfl
  exact MorphismProperty.of_isPullback (P := MorphismProperty.isomorphisms SSet.{u + 1})
    (isPullback_fibreProduct P.pointsProjection (animatedAlgebras.reducedPiZero k)) this

/-- Local systems on the point are their values, through the trivial local systems. -/
theorem exists_isEquivalence_localSystems (k : Type u) [CommRing k] (Z : Prestack k) :
    ∃ (τ : Z.obj ⟶ (localSystems (Over.mk (𝟙 (Spec (CommRingCat.of k)))) Z).obj),
      InfinityCat.IsEquivalence τ.left := by
  let X : Over (Spec (CommRingCat.of k)) := Over.mk (𝟙 _)
  let N := (schemeDeRham X).obj
  let W := Z.obj
  let M := mappingFibration N W
  have : IsIso N.hom := isIso_schemeDeRham_proj k
  have := animatedAlgebras.quasicategory k
  obtain ⟨τ, hτ⟩ := mappingFibration.exists_uncurry_eq_fst N W Z.property
  let s : M ⟶ Over.mk (pullback.snd M.hom N.hom ≫ N.hom) :=
    Over.homMk (inv (pullback.fst M.hom N.hom)) (by
      rw [IsIso.inv_comp_eq]; exact pullback.condition.symm)
  let ev : M ⟶ W := s ≫ mappingFibration.eval N W
  have h1 : τ.left ≫ ev.left = 𝟙 _ := by
    rw [← cancel_epi (pullback.fst W.hom N.hom), Category.comp_id]
    refine Eq.trans ?_ hτ
    rw [← Category.assoc]
    change _ ≫ inv (pullback.fst M.hom N.hom) ≫ _ = _
    rw [← Category.assoc]
    refine congrArg (· ≫ (mappingFibration.eval N W).left) ?_
    rw [IsIso.comp_inv_eq]
    exact (pullback.lift_fst _ _ _).symm
  have h2 : InfinityCat.AreNaturallyEquivalentOver W.hom (mappingFibration.uncurry (ev ≫ τ)).left
      (mappingFibration.uncurry (𝟙 M)).left := by
    have := Z.property.innerFibration
    have e : (mappingFibration.uncurry (ev ≫ τ)).left = (mappingFibration.uncurry (𝟙 M)).left := by
      have e1 : (mappingFibration.uncurry (ev ≫ τ)).left =
          pullback.fst M.hom N.hom ≫ ev.left := by
        have hc : (mappingFibration.uncurry (ev ≫ τ)).left =
            pullback.lift (pullback.fst M.hom N.hom ≫ ev.left) (pullback.snd M.hom N.hom)
              (by rw [Category.assoc, Over.w ev, pullback.condition]) ≫
              (mappingFibration.uncurry τ).left := by
          simp only [mappingFibration.uncurry, Over.comp_left, Over.homMk_left]
          refine Eq.trans ?_ (Category.assoc _ _ _)
          refine congrArg (· ≫ (mappingFibration.eval N W).left) (pullback.hom_ext ?_ ?_) <;>
            simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd,
              pullback.lift_fst_assoc]
        rw [hc, hτ, pullback.lift_fst]
      rw [e1]
      change pullback.fst M.hom N.hom ≫ inv (pullback.fst M.hom N.hom) ≫ _ = _ ≫ _
      rw [IsIso.hom_inv_id_assoc]
      exact ((congrArg (· ≫ _) (pullback.hom_ext ((pullback.lift_fst _ _ _).trans
        (congrArg _ rfl)) ((pullback.lift_snd _ _ _).trans (Category.id_comp _).symm))).trans
          (Category.id_comp _)).symm
    rw [e]
    exact InfinityCat.CatTransfer.areNaturallyEquivalentOver_rfl (q := W.hom) _
  refine ⟨τ, ?_, ?_, ev.left, ?_, ?_⟩
  · have := Z.property.innerFibration
    exact SSet.quasicategory_of_innerFibration Z.proj
  · have := (localSystems X Z).property.innerFibration
    exact SSet.quasicategory_of_innerFibration (localSystems X Z).proj
  · exact (congrArg (InfinityCat.AreNaturallyEquivalent (𝟙 Z.points)) h1).mpr
      (InfinityCat.areNaturallyEquivalent_refl _)
  · exact InfinityCat.AreNaturallyEquivalentOver.areNaturallyEquivalent
      (InfinityCat.mappingFibration.areNaturallyEquivalentOver_of_uncurry
        (localSystems X Z).property Z.property h2)

variable (k : Type u) [CommRing k]

/-- The animated algebra of polynomials in no variables. -/
abbrev groundPolynomials : (animatedAlgebras k) _⦋0⦌ :=
  (toAnimated k).app _ (CoherentNerve.vertexOf ((polynomialInclusion k).obj ⟨0⟩))

/-- It maps to the discrete animated algebra of the ground ring. -/
theorem nonempty_edge_groundPolynomials [Algebra ℚ k] :
    Nonempty (SSet.Edge (groundPolynomials k) ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (CommAlgCat.of k k)))) := by
  let A := MvPolynomial (Fin 0) k
  let e : ∀ l, A ≃ₐ[k] (cycleAlgebra (CommDGAlgCat.ofAlgebra k A)).obj l := fun l =>
    AlgEquiv.ofBijective _ (bijective_tautologicalPoint (⟨0⟩ : PolynomialAlgebraCat k) l)
  let c : ∀ l, (cycleAlgebra (CommDGAlgCat.ofAlgebra k A)).obj l →ₐ[k] k := fun l =>
    (MvPolynomial.isEmptyAlgEquiv k (Fin 0)).toAlgHom.comp (e l).symm.toAlgHom
  refine animatedAlgebras.nonempty_edge_of_natTrans (G := cyclePoints (CommDGAlgCat.ofAlgebra k A))
    (G' := pointsFunctor (k := k) (CommAlgCat.of k k))
    { app := fun a => ObjectProperty.homMk
        { app := fun l => ↾fun g : a.unop.Ring →ₐ[k] _ => (c l).comp g
          naturality := fun l l' θ => by
            ext g
            refine AlgHom.ext fun x => congrArg (MvPolynomial.isEmptyAlgEquiv k (Fin 0)) ?_
            refine (e l').injective (((e l').apply_symm_apply _).trans ?_)
            refine Eq.trans ?_ (DFunLike.congr_fun
              (map_tautologicalPoint (⟨0⟩ : PolynomialAlgebraCat k) θ) _)
            exact (congrArg (((cycleAlgebra (CommDGAlgCat.ofAlgebra k A)).map θ).hom)
              ((e l).apply_symm_apply _)).symm }
      naturality := fun a b f => rfl }
    (toPresheaves_vertex _) ((homOfVertex_curry _ _).trans (algebraPointsMap_const k _))

/-- Every affine group has a map of its classifying prestack to the spectrum of the polynomials in
no variables. -/
theorem nonempty_classifyingPoints_hom [Algebra ℚ k] (H : Type u) [CommRing H] [HopfAlgebra k H] :
    Nonempty (classifyingPoints k H ⟶ (Prestack.Spec (groundPolynomials k)).obj) := by
  let A := groundPolynomials k
  have hsub : ∀ R : CommAlgCat.{u} k, Subsingleton (HopfAlgebra.Points k k R) := fun R =>
    ⟨fun f g => Units.ext (WithConv.ofConv_injective (Subsingleton.elim (α := k →ₐ[k] R) _ _))⟩
  let Q := ClassicalPrestack.classifying (affineGroupFunctor k k)
  let z : Q.obj := ⟨CommAlgCat.of k k, PUnit.unit⟩
  have hz : IsInitial z := IsInitial.ofUniqueHom
    (fun b => ⟨CommAlgCat.ofHom (Algebra.ofId k b.base), 1, rfl⟩)
    fun b f => ActedFunctor.QuotientPoint.Hom.ext
      (CommAlgCat.hom_ext (Subsingleton.elim _ _)) ((hsub b.base).elim _ _)
  obtain ⟨e⟩ := nonempty_edge_groundPolynomials k
  let w := Prestack.Spec.edgePoint e
  have hw : (SSet.const w : Δ[0] ⟶ _) ≫ (Prestack.Spec A).proj =
      (SSet.const (ComposableArrows.mk₀ z) : Δ[0] ⟶ (classifyingPoints k k).left) ≫
        (classifyingPoints k k).hom := by
    refine (SSet.const_comp _ _).trans (Eq.trans ?_ (SSet.const_comp _ _).symm)
    exact congrArg SSet.const ((SSet.yonedaEquiv_const _).trans
      (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)))
  have : HasLiftingProperty
      (SSet.const (ComposableArrows.mk₀ z) : Δ[0] ⟶ (classifyingPoints k k).left)
      (Prestack.Spec A).proj :=
    leftAnodyne_const_of_isInitial hz _ (Prestack.Spec A).property
  obtain ⟨l, -, hl⟩ : ∃ l : (classifyingPoints k k).left ⟶ (Prestack.Spec A).points,
      (SSet.const (ComposableArrows.mk₀ z) : Δ[0] ⟶ (classifyingPoints k k).left) ≫ l =
        SSet.const w ∧
        l ≫ (Prestack.Spec A).proj = (classifyingPoints k k).hom :=
    ⟨(CommSq.mk hw).lift, CommSq.fac_left _, CommSq.fac_right _⟩
  exact ⟨classifyingPointsMap (Bialgebra.unitBialgHom k H) ≫ Over.homMk l hl⟩

/-- Local systems on the point with values there have a smooth point, with a nonempty zero
section. -/
theorem exists_smoothPoint_zeroSection [Nontrivial k] :
    let Y := localSystems (Over.mk (𝟙 (Spec (CommRingCat.of k))))
      (Prestack.Spec (groundPolynomials k))
    ∃ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌,
      (DG.zeroSectionLocus (algebraOf ((smoothPoints.algebra Y).app _ y)).1).Nonempty := by
  intro Y
  let A := groundPolynomials k
  obtain ⟨τ, hτ⟩ := exists_isEquivalence_localSystems k (Prestack.Spec A)
  have := hτ.1
  have : SSet.Quasicategory Y.points := hτ.2.1
  have := animatedAlgebras.quasicategory k
  have hid := InfinityCat.HomInitial.isStronglyInitial_identity
    (X := animatedAlgebras k) A
  let z : Y.points _⦋0⦌ := τ.left.app _ (Prestack.Spec.identityPoint A)
  have hz : Y.proj.app _ z = A :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w τ) (op ⦋0⦌)) _).trans
      (Prestack.Spec.proj_identityPoint A)
  have hinit : SSet.IsHomInitial Y.points z := by
    obtain ⟨hP, hY, G, h₁, h₂⟩ := id hτ
    exact (hτ.isStronglyInitial_app (x := Prestack.Spec.identityPoint A) hid).isHomInitial
  let v := CoherentNerve.vertexOf ((polynomialInclusion k).obj ⟨0⟩)
  let y₀ : (dgPoints Y : SSet.{u + 1}) _⦋0⦌ := ⟨(z, v), hz⟩
  refine ⟨⟨y₀, Prestack.mem_smoothPoints_of_isSmoothPoint
    (Prestack.isSmoothPoint_of_isHomInitial Y hinit)⟩, ?_⟩
  have key : ∀ S : {S : CommDGAlgCat.{u} k // IsSemifree S}, S = polynomialDGAlgebra k 0 →
      (DG.zeroSectionLocus S.1).Nonempty := by
    rintro _ rfl
    have : Fact (IsSemifree (polynomialDGAlgebra k 0).1) := ⟨(polynomialDGAlgebra k 0).2⟩
    let B := MvPolynomial (Fin 0) k
    have : Nontrivial (CommDGAlgCat.zeroHomology (CommDGAlgCat.ofAlgebra k B)) := by
      refine Ideal.Quotient.nontrivial_iff.2 fun ht => ?_
      obtain ⟨y, -, hy⟩ := (ht ▸ Submodule.mem_top :
        (1 : CommDGAlgCat.zeroCycles (CommDGAlgCat.ofAlgebra k B)) ∈
          CommDGAlgCat.zeroBoundaries _)
      exact one_ne_zero (α := B) (hy.symm.trans rfl)
    obtain ⟨q⟩ : Nonempty (PrimeSpectrum (CommDGAlgCat.zeroHomology
      (CommDGAlgCat.ofAlgebra k B))) := inferInstance
    refine ⟨PrimeSpectrum.comap
      (SymmetricAlgebra.algebraMapInv : DG.SingularityRing _ →ₐ[_] _).toRingHom q, ?_⟩
    rintro _ ⟨ξ, rfl⟩
    change SymmetricAlgebra.algebraMapInv (SymmetricAlgebra.ι _ _ ξ) ∈ q.asIdeal
    rw [SymmetricAlgebra.algebraMapInv_ι]
    exact zero_mem _
  exact key _ rfl

end LanglandsStatement

end
