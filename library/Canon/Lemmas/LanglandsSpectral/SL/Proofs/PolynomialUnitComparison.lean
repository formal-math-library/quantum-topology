import Canon.Bridge.Proofs.DerivedGeometry.PolynomialDensity
import Canon.Lemmas.InfinityCat.CoherentRelative
import Canon.Lemmas.InfinityCat.Straightening.Edges
import Canon.Lemmas.LanglandsSpectral.SL.AlgebrasInSections
import Canon.Lemmas.LanglandsSpectral.SL.PolynomialPowers

/-!
# The algebra objects of polynomial algebras and their unit algebras

The algebra objects of polynomial algebras over the ground ring map, naturally and strictly, to
the polynomial algebras as algebras over themselves, by an arrow whose underlying maps of modules
are bijective at the level of the constants (Lurie, *Spectral algebraic geometry*, proof of
Proposition 25.1.2.2).

## Main results

* `LanglandsSpectral.exists_polynomialUnitComparison`: the natural arrow.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  DerivedGeometry InfinityCat
open InfinityCat.FunctorNerve (smallNerve mapOfFunctor)

noncomputable section

namespace LanglandsSpectral

variable (k : Type u) [Field k]

/-- The two diagrams and the comparison, as one diagram. -/
def comparisonFunctor :
    Fin 2 × (PolynomialAlgebraCat k × FinPtd.{u + 1}) ⥤ (moduleTuples k).Obj :=
  Functor.uncurry.obj (ComposableArrows.mk₁ (polynomialComparison k))

/-- Chains of positions, polynomial algebras and times, as chains of tuples. -/
def comparisonChains :
    NFin.{u + 1} ⊗ (smallNerve.{u} (PolynomialAlgebraCat k) ⊗ Δ[1]) ⟶
      nerve (moduleTuples k).Obj where
  app d := ↾fun z => ((SimplexCategory.toCat.map (stdSimplex.objEquiv z.2.2)).toFunctor.prod'
    (((z.2.1 : ComposableArrows (AsSmall.{u + 1} (PolynomialAlgebraCat k)) d.unop.len) ⋙
      AsSmall.down).prod' (z.1 : ComposableArrows FinPtd.{u + 1} d.unop.len)) ⋙
        comparisonFunctor k : ComposableArrows (moduleTuples k).Obj d.unop.len)
  naturality _ _ _ := rfl

/-- The tuples of the comparison. -/
def comparisonTuples :
    NFin.{u + 1} ⊗ (smallNerve.{u} (PolynomialAlgebraCat k) ⊗ Δ[1]) ⟶ moduleFamily k :=
  comparisonChains k ≫ CoherentNerve.ofNerve (moduleTuples k).Obj

/-- The algebras of the comparison. -/
def comparisonAlgebras : smallNerve.{u} (PolynomialAlgebraCat k) ⊗ Δ[1] ⟶ DGAlgebra k :=
  lift (SSet.const (NFin.pt.{u + 1} 1)) (𝟙 _) ≫ comparisonTuples k ≫ moduleFamilyToAlgebra k

variable {k}

/-- A map at the time `0` is one of the complexes. -/
theorem comparisonFunctor_map_zero {X Y : PolynomialAlgebraCat k × FinPtd.{u + 1}}
    (h : (0 : Fin 2) ⟶ 0) (F : X ⟶ Y) :
    (comparisonFunctor k).map (X := (0, X)) (Y := (0, Y)) (h, F) = (polynomialSource k).map F := by
  obtain rfl : h = 𝟙 _ := Subsingleton.elim _ _
  exact Category.id_comp _

/-- A map at the time `1` is one of the powers. -/
theorem comparisonFunctor_map_one {X Y : PolynomialAlgebraCat k × FinPtd.{u + 1}}
    (h : (1 : Fin 2) ⟶ 1) (F : X ⟶ Y) :
    (comparisonFunctor k).map (X := (1, X)) (Y := (1, Y)) (h, F) = (polynomialTarget k).map F := by
  obtain rfl : h = 𝟙 _ := Subsingleton.elim _ _
  exact Category.id_comp _

/-- A map from the time `0` to the time `1` is the comparison followed by one of the powers. -/
theorem comparisonFunctor_map_zero_one {X Y : PolynomialAlgebraCat k × FinPtd.{u + 1}}
    (h : (0 : Fin 2) ⟶ 1) (F : X ⟶ Y) :
    (comparisonFunctor k).map (X := (0, X)) (Y := (1, Y)) (h, F) =
      (polynomialComparison k).app X ≫ (polynomialTarget k).map F := by
  obtain rfl : h = homOfLE (show (0 : Fin 2) ≤ 1 by decide) := Subsingleton.elim _ _
  rfl

/-- The algebra of a map of tuples. -/
theorem underlying_toAlgebras_app {X Y : (moduleTuples k).Obj} (e : X ⟶ Y)
    (n : SimplexCategoryᵒᵖ) :
    ((CoherentNerve.underlying (moduleTuplesToAlgebras k)).map e).1.app n =
      (e.1.app n).algHom := by
  rw [CoherentNerve.underlying_map]
  rfl

/-- The algebras of the complexes do not depend on the positions. -/
theorem algHom_polynomialSource {a b : PolynomialAlgebraCat k} {p q p' q' : FinPtd.{u + 1}}
    (f : a ⟶ b) (γ : p ⟶ q) (γ' : p' ⟶ q') (n : SimplexCategoryᵒᵖ) :
    (((polynomialSource k).map (X := (a, p)) (Y := (b, q)) (f, γ)).1.app n).algHom =
      (((polynomialSource k).map (X := (a, p')) (Y := (b, q')) (f, γ')).1.app n).algHom :=
  (levelExtension_algHom (R := groundSemifree k) ((algebraOperators k).map
      (((polynomialToCommAlg k).prod (𝟭 FinPtd.{u + 1})).map (X := (a, p)) (Y := (b, q)) (f, γ)))
      n).trans
    (levelExtension_algHom (R := groundSemifree k) ((algebraOperators k).map
      (((polynomialToCommAlg k).prod (𝟭 FinPtd.{u + 1})).map (X := (a, p')) (Y := (b, q'))
        (f, γ'))) n).symm

/-- The algebras of the comparison do not depend on the positions. -/
theorem algHom_polynomialComparison (a : PolynomialAlgebraCat k) (p p' : FinPtd.{u + 1})
    (n : SimplexCategoryᵒᵖ) :
    (((polynomialComparison k).app (a, p)).1.app n).algHom =
      (((polynomialComparison k).app (a, p')).1.app n).algHom :=
  (tupleExtension_algHom (comparisonBase a p) n).trans
    (tupleExtension_algHom (comparisonBase a p') n).symm

/-- The algebra of the comparison does not depend on the positions. -/
theorem comparisonFunctor_toAlgebras :
    comparisonFunctor k ⋙ CoherentNerve.underlying (moduleTuplesToAlgebras k) =
      ((𝟭 (Fin 2)).prod ((CategoryTheory.Prod.fst _ _).prod'
        ((Functor.const _).obj (FinPtd.of.{u + 1} 1)))) ⋙
        comparisonFunctor k ⋙ CoherentNerve.underlying (moduleTuplesToAlgebras k) := by
  refine CategoryTheory.Functor.ext (fun ⟨i, a, p⟩ => by fin_cases i <;> rfl) ?_
  rintro ⟨i, a, p⟩ ⟨j, b, q⟩ ⟨h, f, γ⟩
  fin_cases i <;> fin_cases j
  · refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    refine Subtype.ext (NatTrans.ext (funext fun n => ?_))
    refine (underlying_toAlgebras_app ((comparisonFunctor k).map
      (X := ((0 : Fin 2), (a, p))) (Y := ((0 : Fin 2), (b, q))) (h, (f, γ))) n).trans
      (Eq.trans ?_ (underlying_toAlgebras_app ((comparisonFunctor k).map
        (X := ((0 : Fin 2), (a, FinPtd.of.{u + 1} 1)))
          (Y := ((0 : Fin 2), (b, FinPtd.of.{u + 1} 1)))
        (h, (f, 𝟙 _))) n).symm)
    rw [comparisonFunctor_map_zero, comparisonFunctor_map_zero]
    exact algHom_polynomialSource f γ (𝟙 _) n
  · refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    refine Subtype.ext (NatTrans.ext (funext fun n => ?_))
    refine (underlying_toAlgebras_app ((comparisonFunctor k).map
      (X := ((0 : Fin 2), (a, p))) (Y := ((1 : Fin 2), (b, q))) (h, (f, γ))) n).trans
      (Eq.trans ?_ (underlying_toAlgebras_app ((comparisonFunctor k).map
        (X := ((0 : Fin 2), (a, FinPtd.of.{u + 1} 1)))
          (Y := ((1 : Fin 2), (b, FinPtd.of.{u + 1} 1)))
        (h, (f, 𝟙 _))) n).symm)
    rw [comparisonFunctor_map_zero_one, comparisonFunctor_map_zero_one]
    exact congrArg (· ≫ ((polynomialInclusion k).map f).1.app n)
      (algHom_polynomialComparison a p (FinPtd.of.{u + 1} 1) n)
  · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom h) (by simp)
  · refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    refine Subtype.ext (NatTrans.ext (funext fun n => ?_))
    refine (underlying_toAlgebras_app ((comparisonFunctor k).map
      (X := ((1 : Fin 2), (a, p))) (Y := ((1 : Fin 2), (b, q))) (h, (f, γ))) n).trans
      (Eq.trans ?_ (underlying_toAlgebras_app ((comparisonFunctor k).map
        (X := ((1 : Fin 2), (a, FinPtd.of.{u + 1} 1)))
          (Y := ((1 : Fin 2), (b, FinPtd.of.{u + 1} 1)))
        (h, (f, 𝟙 _))) n).symm)
    rw [comparisonFunctor_map_one, comparisonFunctor_map_one]
    rfl

/-- The positions of the comparison are the given ones. -/
theorem comparisonFunctor_toFinPtd :
    comparisonFunctor k ⋙ moduleTuplesToFinPtd k =
      CategoryTheory.Prod.snd _ _ ⋙ CategoryTheory.Prod.snd _ _ := by
  refine CategoryTheory.Functor.ext (fun ⟨i, a, p⟩ => by fin_cases i <;> rfl) ?_
  rintro ⟨i, a, p⟩ ⟨j, b, q⟩ ⟨h, f, γ⟩
  fin_cases i <;> fin_cases j
  · refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    refine (congrArg (moduleTuplesToFinPtd k).map
      (comparisonFunctor_map_zero h ((f, γ) : (a, p) ⟶ (b, q)))).trans ?_
    exact levelExtension_indexHom (R := groundSemifree k) _ _
  · refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    refine (congrArg (moduleTuplesToFinPtd k).map
      (comparisonFunctor_map_zero_one h ((f, γ) : (a, p) ⟶ (b, q)))).trans ?_
    exact (congrArg (· ≫ UnitPower.indexMap γ)
      (tupleExtension_indexHom (comparisonBase a p) _)).trans (Category.id_comp _)
  · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom h) (by simp)
  · refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact congrArg (moduleTuplesToFinPtd k).map
      (comparisonFunctor_map_one h ((f, γ) : (a, p) ⟶ (b, q)))

/-- The comparison lies over its algebras and the positions. -/
theorem comparisonTuples_comp :
    comparisonTuples k ≫ moduleFamilyProj k =
      NFin.{u + 1} ◁ comparisonAlgebras k ≫ (β_ NFin.{u + 1} (DGAlgebra k)).hom := by
  have hA : comparisonTuples k ≫ moduleFamilyToAlgebra k =
      comparisonChains k ≫ nerveMap (CoherentNerve.underlying (moduleTuplesToAlgebras k)) ≫
        CoherentNerve.ofNerve (semifreeAlgebras k).Obj :=
    (Category.assoc _ _ _).trans (congrArg (comparisonChains k ≫ ·)
      (CoherentNerve.ofNerve_comp_mapOfEnriched (moduleTuplesToAlgebras k)))
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [moduleFamilyProj, Category.assoc, lift_fst, Category.assoc, braiding_hom_fst,
      whiskerLeft_snd, comparisonAlgebras, hA]
    ext d z
    refine congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app d) ?_
    exact congrArg (fun Φ => (SimplexCategory.toCat.map (stdSimplex.objEquiv z.2.2)).toFunctor.prod'
      (((z.2.1 : ComposableArrows (AsSmall.{u + 1} (PolynomialAlgebraCat k)) d.unop.len) ⋙
        AsSmall.down).prod' (z.1 : ComposableArrows FinPtd.{u + 1} d.unop.len)) ⋙ Φ)
      comparisonFunctor_toAlgebras
  · rw [moduleFamilyProj, Category.assoc, lift_snd, Category.assoc, braiding_hom_snd,
      whiskerLeft_fst]
    ext d z
    refine (CoherentNerve.toNerveApp_ofOrderFunctor (isConstantOnEdges_moduleTuplesToFinPtd k)
      d.unop.len ((comparisonChains k).app d z)).trans ?_
    exact congrArg (fun Φ => (SimplexCategory.toCat.map (stdSimplex.objEquiv z.2.2)).toFunctor.prod'
      (((z.2.1 : ComposableArrows (AsSmall.{u + 1} (PolynomialAlgebraCat k)) d.unop.len) ⋙
        AsSmall.down).prod' (z.1 : ComposableArrows FinPtd.{u + 1} d.unop.len)) ⋙ Φ)
      comparisonFunctor_toFinPtd

/-- At the time `0` the comparison is the diagram of complexes of polynomial algebras. -/
theorem comparisonTuples_zero :
    NFin.{u + 1} ◁ (ι₀ : smallNerve.{u} (PolynomialAlgebraCat k) ⟶ _) ≫ comparisonTuples k =
      NFin.{u + 1} ◁ polynomialIncl k ≫ algebraDiagramLift k ≫ (connectiveVect k).ι ≫
        (Mod (algebraVertex (groundSemifree k))).ι := by
  ext d z
  refine congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app d) ?_
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j f => heq_of_eq ?_
  exact Category.id_comp _

/-- At the time `1` the comparison is the powers of the polynomial algebras. -/
theorem comparisonTuples_one :
    NFin.{u + 1} ◁ (ι₁ : smallNerve.{u} (PolynomialAlgebraCat k) ⟶ _) ≫ comparisonTuples k =
      NFin.{u + 1} ◁ polynomialYoneda k ≫ (β_ NFin.{u + 1} (DGAlgebra k)).hom ≫
        UnitPower.section_ k := by
  ext d z
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => (Category.comp_id _).trans ?_
  ext e σ
  refine Subtype.ext (Functor.functorHom_ext fun n θ => ?_)
  let x := ((z.2 : ComposableArrows (AsSmall.{u + 1} (PolynomialAlgebraCat k)) d.unop.len) ⋙
    AsSmall.down).prod' (z.1 : ComposableArrows FinPtd.{u + 1} d.unop.len)
  have hle : i.as ≤ j.as := SimplicialThickening.Path.le
    ((show ComposableArrows (i ⟶ j) e.unop.len from σ).obj 0)
  let f : i.as.down ⟶ j.as.down := homOfLE hle
  exact congrArg (fun g : (polynomialTarget k).obj (x.obj i.as.down) ⟶
    (polynomialTarget k).obj (x.obj j.as.down) => g.1.app n)
      (comparisonFunctor_map_one (𝟙 (1 : Fin 2)) (x.map f))

/-- An inert map gives a coCartesian edge between the tuples of the comparison at one time. -/
theorem isCoCartesianEdge_comparisonTuples [CharZero k] [Algebra ℚ k]
    (y : (smallNerve.{u} (PolynomialAlgebraCat k) ⊗ Δ[1] : SSet.{u + 1}) _⦋0⦌)
    (e : NFin.{u + 1} _⦋1⦌) (he : NFin.IsInertEdge e) :
    IsCoCartesianEdge (moduleFamilyProj k)
      ((comparisonTuples k).app _ (e, (smallNerve.{u} (PolynomialAlgebraCat k) ⊗ Δ[1]).σ 0 y)) := by
  obtain ⟨p, q, α, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain ⟨x, t⟩ := y
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨a, rfl⟩ : ∃ a' : PolynomialAlgebraCat k, AsSmall.up.obj a' = a :=
    ⟨AsSmall.down.obj a, rfl⟩
  obtain ⟨t, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
  let X : PolynomialAlgebraCat k × FinPtd.{u + 1} := (a, p)
  let Y : PolynomialAlgebraCat k × FinPtd.{u + 1} := (a, q)
  let F : X ⟶ Y := (𝟙 a, α)
  have hchain : (comparisonChains k).app (op ⦋1⦌)
      (ComposableArrows.mk₁ α, (smallNerve.{u} (PolynomialAlgebraCat k) ⊗ Δ[1]).σ 0
        (nerveEquiv.symm (AsSmall.up.obj a), stdSimplex.obj₀Equiv.symm t)) =
      ComposableArrows.mk₁ ((comparisonFunctor k).map (X := (t, X)) (Y := (t, Y)) (𝟙 t, F)) := by
    refine ComposableArrows.ext₁ rfl rfl ((?_ : _ = _).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
    rfl
  change IsCoCartesianEdge (moduleFamilyProj k)
    ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌)
      ((comparisonChains k).app (op ⦋1⦌) _))
  rw [hchain]
  choose s hs hu using he
  have hfib : ∀ j : Fin q.card, Koszul.fibre (UnitPower.indexMap α) j = {s j} := fun j => by
    ext i
    exact ⟨fun h => Finset.mem_singleton.2 (hu j i (Koszul.mem_fibre.1 h)),
      fun h => Koszul.mem_fibre.2 (Finset.mem_singleton.1 h ▸ hs j)⟩
  obtain rfl | rfl : t = 0 ∨ t = 1 := (Fin.forall_fin_two (p := fun t => t = 0 ∨ t = 1)).2
    ⟨Or.inl rfl, Or.inr rfl⟩ t
  · rw [show (comparisonFunctor k).map (X := ((0 : Fin 2), X)) (Y := ((0 : Fin 2), Y)) (𝟙 0, F) = _
      from comparisonFunctor_map_zero _ F]
    let A := (polynomialToCommAlg k).obj a
    let F₀ : (algebraTuple A p : SemifreeOperators (groundAlgebra k)) ⟶ algebraTuple A q :=
      (algebraOperators k).map (((polynomialToCommAlg k).prod (𝟭 FinPtd.{u + 1})).map F)
    have key := @isCoCartesianEdge_constantForms_app k _ (groundSemifree k) (algebraTuple A p)
      (algebraTuple A q) _ F₀ s hfib
      (fun _ => Equiv.refl (Module.Free.ChooseBasisIndex k A)) (fun _ _ => rfl)
      fun j i => by
        refine (show _ = _ from ?_)
        have h : (polynomialToCommAlg k).map (𝟙 a) = 𝟙 A := (polynomialToCommAlg k).map_id a
        refine (congrArg (fun g => (productMap g (Koszul.fibre (UnitPower.indexMap α) j)).toFun _)
          h).trans ((productMap_id_singleton (A := A) (j := s j) (hfib j) _).trans ?_)
        exact congrArg DGModule.Homog.val
          (genTuple_gensSingleEquiv (algebraTuple A p).obj (s j) (hfib j) i)
    have h := (Straightening.isCoCartesianEdge_app_iff_of_isPullback
      (isCoCartesianFibration_moduleFamilyProj k)
      (Prestack.isPullback_mod (algebraVertex (groundSemifree k))) _).2 key
    refine (congrArg (IsCoCartesianEdge (moduleFamilyProj k)) ?_).mp h
    exact congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌))
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  · rw [show (comparisonFunctor k).map (X := ((1 : Fin 2), X)) (Y := ((1 : Fin 2), Y)) (𝟙 1, F) = _
      from comparisonFunctor_map_one _ F]
    exact CoherentNerve.isCoCartesianEdge_pairing.{u, u + 1} (moduleTuplesToAlgebras k)
      (moduleTuplesToFinPtd k) (isConstantOnEdges_moduleTuplesToFinPtd k) (moduleFamilyProj k)
      (moduleFamilyProj_app k) fibration_moduleTuplesToAlgebras_map _
      (UnitPower.isStrictlyCoCartesianPair_of_eq_levelHom (UnitPower.indexMap α) _
        fun n => ⟨_, rfl⟩)

variable (k) in
/-- **The algebra objects of polynomial algebras map to their unit algebras.** -/
theorem exists_polynomialUnitComparison [CharZero k] [Algebra ℚ k] :
    ∃ θ : smallNerve.{u} (PolynomialAlgebraCat k) ⊗ Δ[1] ⟶ (algebraFamily k : SSet.{u + 1}),
      NFin.{u + 1} ◁ θ ≫ algebraTuples k = comparisonTuples k ∧
      ι₀ ≫ θ ≫ algebraFamilyProj k = SSet.const (algebraVertex (groundSemifree k)) ∧
      ι₁ ≫ θ = polynomialYoneda k ≫ unitAlgebras k := by
  obtain ⟨θ, hθ, hc⟩ := exists_hom_algebraFamily (comparisonTuples k) (comparisonAlgebras k)
    comparisonTuples_comp isCoCartesianEdge_comparisonTuples
  have hu : NFin.{u + 1} ◁ unitAlgebras k ≫ algebraTuples k =
      (β_ NFin.{u + 1} (DGAlgebra k)).hom ≫ UnitPower.section_ k := by
    rw [algebraTuples, ← MonoidalClosed.uncurry_natural_left, unitAlgebras, algebraFamilyFunctor,
      Subcomplex.lift_ι_assoc, lift_fst, MonoidalClosed.uncurry_curry]
  refine ⟨θ, hθ, ?_, ?_⟩
  · rw [hc, comparisonAlgebras]
    have h := congrArg (fun φ => lift (SSet.const (NFin.pt.{u + 1} 1))
      (𝟙 (smallNerve.{u} (PolynomialAlgebraCat k))) ≫ φ ≫ moduleFamilyToAlgebra k)
      (comparisonTuples_zero (k := k))
    simp only [Category.assoc] at h
    rw [show (Mod (algebraVertex (groundSemifree k))).ι ≫ moduleFamilyToAlgebra k =
      SSet.const (algebraVertex (groundSemifree k)) from fibre_ι_comp _ _, comp_const, comp_const,
      comp_const, comp_const, lift_whiskerLeft_assoc, Category.id_comp] at h
    rw [← h, comp_lift_assoc, comp_const, Category.comp_id]
  refine algebraFamily_hom_ext ?_ ?_
  · rw [MonoidalCategory.whiskerLeft_comp_assoc, hθ, comparisonTuples_one,
      MonoidalCategory.whiskerLeft_comp_assoc, hu]
  · rw [Category.assoc, hc, Category.assoc, unitAlgebras_comp_proj, Category.comp_id,
      comparisonAlgebras]
    have h := congrArg (fun φ => lift (SSet.const (NFin.pt.{u + 1} 1))
      (𝟙 (smallNerve.{u} (PolynomialAlgebraCat k))) ≫ φ ≫ moduleFamilyToAlgebra k)
      (comparisonTuples_one (k := k))
    have hs : UnitPower.section_ k ≫ moduleFamilyToAlgebra k = fst _ _ :=
      UnitPower.section_toAlgebra k
    simp only [Category.assoc, hs, lift_whiskerLeft_assoc, Category.id_comp, braiding_hom_fst,
      lift_snd] at h
    rw [← h, comp_lift_assoc, comp_const, Category.comp_id]

end LanglandsSpectral
