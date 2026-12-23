import Canon.LanglandsStatement.DetRatio
import Canon.Lemmas.LanglandsTheory.ChainSections.Agreeing
import Canon.Lemmas.LanglandsTheory.RelativeDet.EmptyProducts
import Canon.Lemmas.LanglandsTheory.RunPush.RunPushMap
import Canon.Lemmas.LanglandsSpectral.HK.RootLines.RunDetLine
import Canon.Lemmas.LanglandsSpectral.HK.RunFamilies
import Canon.Lemmas.LanglandsStatement.TrivialGroupGrassmannian

/-!
# Relative determinants of runs of trivial bundles

In the chain of trivial bundles two adjoint sections agree off the points only if they are equal:
either member of an agreeing pair fixes the other.  So the two lattices of a run are one, all
agreeing pairs form the stage of rank zero, and the value there identifies the relative
determinant of the run with the algebra, compatibly with morphisms of such chains.

## Main definitions

* `LanglandsTheory.UnitSection.runScalar`: the relative determinant of a run as the algebra.

## Main results

* `LanglandsTheory.UnitSection.mem_agreeing_iff_eq`: agreeing sections are equal ones.
* `LanglandsTheory.UnitSection.runScalar_of_isRunPushed`: pushing applies the map of algebras.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat HopfAlgebra TensorProduct

namespace LanglandsTheory.UnitSection

open LanglandsStatement LanglandsStatement.FactorisationOperation LanglandsStatement.RankedDet
  LanglandsStatement.ChainPoint.Sanity

/-- A map of empty products is fixed by its scalar, and every scalar occurs. -/
theorem value_bijective {R : Type u} [CommRing R] (M M' : Type u) [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] : Function.Bijective (value (R := R) M M') := by
  refine ⟨fun φ ψ e => LinearMap.ext fun z => (exteriorPower.zeroEquiv R M').injective ?_,
    fun c => ⟨c • exteriorPower.map 0 0, ?_⟩⟩
  · rw [zeroEquiv_apply, zeroEquiv_apply]
    exact congrArg (· * _) e
  · refine (map_smul (value M M') c (exteriorPower.map 0 0)).trans ?_
    change c * exteriorPower.zeroEquiv R _ (exteriorPower.map 0 0 _) = c
    rw [zeroEquiv_map, LinearEquiv.apply_symm_apply, mul_one]

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]

section Free

variable {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (A : ChainPoint.{u, w} X (hopfGroup k H))
  (s : ∀ D : RootSet A.operation, A.RunDet D →ₗ[A.algebra] A.algebra)
  (hs : ∀ D, Function.Bijective (s D))

/-- The square of the free root under identifications of relative determinants with the algebra. -/
def freeSquare (D : RootSet A.operation) : A.SquareMap D (ModuleCat.of A.algebra A.algebra) :=
  (LinearEquiv.ofBijective (s D) (hs D)).symm.toLinearMap ∘ₗ (TensorProduct.lid A.algebra A.algebra).toLinearMap

omit [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom] in
/-- The scalar of a square. -/
theorem scalar_freeSquare (D : RootSet A.operation) (a b : A.algebra) :
    s D (freeSquare A s hs D (a ⊗ₜ b)) = a * b :=
  ((LinearEquiv.ofBijective (s D) (hs D)).apply_symm_apply _).trans (TensorProduct.lid_tmul b a)

/-- Over an operation without split runs, the free roots. -/
abbrev freeRooted (hns : ∀ D₁ D₂ D₃ : RootSet A.operation, ¬ RootSet.IsSplit D₁ D₂ D₃) :
    RootedChainPoint.{u, w} k H X where
  chain := A
  root _ := ModuleCat.of A.algebra A.algebra
  invertible _ := inferInstanceAs (Module.Invertible A.algebra A.algebra)
  square D := freeSquare A s hs D
  square_bijective D :=
    (LinearEquiv.ofBijective (s D) (hs D)).symm.bijective.comp (TensorProduct.lid A.algebra A.algebra).bijective
  mul h := (hns _ _ _ h).elim
  mul_bijective h := (hns _ _ _ h).elim
  square_mul h := (hns _ _ _ h).elim
  mul_mul h _ _ _ := (hns _ _ _ h).elim
  mul_swap h _ := (hns _ _ _ h).elim

variable (B : ChainPoint.{u, w} X (hopfGroup k H))
  (s' : ∀ D : RootSet B.operation, B.RunDet D →ₗ[B.algebra] B.algebra)
  (hs' : ∀ D, Function.Bijective (s' D)) (f : ChainPoint.Hom A B)

omit [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom] in
/-- Squares of free roots push to squares of the images. -/
theorem isRunPushed_freeSquare {D : RootSet A.operation} {D' : RootSet B.operation}
    (h : RootSet.IsComap f.operation D D')
    (hpush : ∀ ω, ∃ ω', ChainPoint.IsRunPushed f h ω ω')
    (hscalar : ∀ ω ω', ChainPoint.IsRunPushed f h ω ω' → s' D' ω' = f.map.hom (s D ω))
    (a b : A.algebra) :
    ChainPoint.IsRunPushed f h (freeSquare A s hs D (a ⊗ₜ b))
      (freeSquare B s' hs' D' (f.map.hom a ⊗ₜ f.map.hom b)) := by
  obtain ⟨c, hc⟩ := hpush (freeSquare A s hs D (a ⊗ₜ b))
  have : s' D' c = s' D' (freeSquare B s' hs' D' (f.map.hom a ⊗ₜ f.map.hom b)) :=
    (hscalar _ _ hc).trans ((congrArg f.map.hom (scalar_freeSquare A s hs D a b)).trans
      ((map_mul f.map.hom a b).trans
        (scalar_freeSquare B s' hs' D' (f.map.hom a) (f.map.hom b)).symm))
  exact (hs' D').1 this ▸ hc

/-- The morphism of free roots of a morphism of chains that pushes scalars to their images. -/
def freeRootedMap (A : ChainPoint.{u, w} X (hopfGroup k H))
    (s : ∀ D : RootSet A.operation, A.RunDet D →ₗ[A.algebra] A.algebra)
  (hs : ∀ D, Function.Bijective (s D))
    (hns : ∀ D₁ D₂ D₃ : RootSet A.operation, ¬ RootSet.IsSplit D₁ D₂ D₃)
    (B : ChainPoint.{u, w} X (hopfGroup k H))
    (s' : ∀ D : RootSet B.operation, B.RunDet D →ₗ[B.algebra] B.algebra)
  (hs' : ∀ D, Function.Bijective (s' D))
    (hns' : ∀ D₁ D₂ D₃ : RootSet B.operation, ¬ RootSet.IsSplit D₁ D₂ D₃)
    (f : ChainPoint.Hom A B)
    (hpush : ∀ {D : RootSet A.operation} {D' : RootSet B.operation}
      (h : RootSet.IsComap f.operation D D') (ω : A.RunDet D),
      ∃ ω', ChainPoint.IsRunPushed f h ω ω')
    (hscalar : ∀ {D : RootSet A.operation} {D' : RootSet B.operation}
      (h : RootSet.IsComap f.operation D D') (ω : A.RunDet D) (ω' : B.RunDet D'),
      ChainPoint.IsRunPushed f h ω ω' → s' D' ω' = f.map.hom (s D ω)) :
    freeRooted A s hs hns ⟶ freeRooted B s' hs' hns' where
  chain := f
  root _ :=
    { toFun := fun a => f.map.hom a
      map_add' := map_add f.map.hom
      map_smul' := map_mul f.map.hom }
  span_root _ := top_unique fun b _ => by
    have h : (b • (f.map.hom 1) : B.algebra) = b := by rw [map_one, smul_eq_mul, mul_one]
    exact h ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨(1 : A.algebra), rfl⟩)
  root_square h a b := isRunPushed_freeSquare A s hs B s' hs' f h (hpush h) (hscalar h) a b
  root_mul _ _ _ h := (hns _ _ _ h).elim

end Free

section General

variable {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {R : CommAlgCat.{u} k}
  (ρ : FactorisationOperation.{w}) (x : Label ρ → (testScheme R ⟶ X))
  (hx : IsClusterDisjoint X (colour ρ) x)

variable (H) in
/-- The chain of trivial bundles of a group over a tuple. -/
abbrev trivialChain : ChainPoint.{u, w} X (hopfGroup k H) :=
  trivialPoint (G := hopfGroup k H) ρ x hx

/-- The agreeing pairs of a run of trivial bundles. -/
abbrev runPairs (D : RootSet (trivialChain H ρ x hx).operation) :=
  (trivialChain H ρ x hx).agreeing (n := D.before) (n' := D.after) D.agreesOff_before_after

/-- Every section before a run of trivial bundles is a first member of an agreeing pair. -/
theorem map_fst_runPairs (D : RootSet (trivialChain H ρ x hx).operation) :
    (runPairs (H := H) ρ x hx D).map (LinearMap.fst _ _ _) = ⊤ :=
  top_unique fun s _ => ⟨(s, s),
    LanglandsTheory.ChainSections.diag_mem_agreeing_trivialPoint ρ x hx D.agreesOff_before_after s,
    rfl⟩

/-- Every section after a run of trivial bundles is a second member of an agreeing pair. -/
theorem map_snd_runPairs (D : RootSet (trivialChain H ρ x hx).operation) :
    (runPairs (H := H) ρ x hx D).map (LinearMap.snd _ _ _) = ⊤ :=
  top_unique fun s _ => ⟨(s, s),
    LanglandsTheory.ChainSections.diag_mem_agreeing_trivialPoint ρ x hx D.agreesOff_before_after s,
    rfl⟩

/-- All agreeing pairs form a stage of rank zero. -/
theorem isStage_runPairs (D : RootSet (trivialChain H ρ x hx).operation) :
    IsStage (trivialChain H ρ x hx).algebra
      ((trivialChain H ρ x hx).graphsSumIdeal D.labels) (runPairs ρ x hx D)
      (runPairs ρ x hx D) 0 := by
  refine ⟨le_rfl, ?_, ?_, 0, ?_, ?_⟩
  · rw [map_fst_runPairs]
    have : Subsingleton ((trivialChain H ρ x hx).SectionsOn D.labels D.before ⧸
        (⊤ : Submodule (PuncturedDiscData.functionsFunctor.obj
          ((trivialChain H ρ x hx).discOn D.labels))
          ((trivialChain H ρ x hx).SectionsOn D.labels D.before))) :=
      Submodule.Quotient.subsingleton_iff.2 rfl
    exact ⟨inferInstance, inferInstance, fun p => by
      rw [Module.rankAtStalk_eq_zero_of_subsingleton]; rfl⟩
  · rw [map_snd_runPairs]
    have : Subsingleton ((trivialChain H ρ x hx).SectionsOn D.labels D.after ⧸
        (⊤ : Submodule (PuncturedDiscData.functionsFunctor.obj
          ((trivialChain H ρ x hx).discOn D.labels))
          ((trivialChain H ρ x hx).SectionsOn D.labels D.after))) :=
      Submodule.Quotient.subsingleton_iff.2 rfl
    exact ⟨inferInstance, inferInstance, fun p => by
      rw [Module.rankAtStalk_eq_zero_of_subsingleton]; rfl⟩
  · rw [map_fst_runPairs]; exact le_top
  · rw [map_snd_runPairs]; exact le_top

/-- The stage of all agreeing pairs. -/
def topStage (D : RootSet (trivialChain H ρ x hx).operation) :
    Stage (trivialChain H ρ x hx).algebra
      ((trivialChain H ρ x hx).graphsSumIdeal D.labels) (runPairs ρ x hx D) :=
  ⟨(_, 0), isStage_runPairs ρ x hx D⟩

variable (H) in
/-- The relative determinant of a run of trivial bundles as the algebra: the scalar of the value
at the stage of all agreeing pairs. -/
def runScalar (D : RootSet (trivialChain H ρ x hx).operation) :
    (trivialChain H ρ x hx).RunDet D →ₗ[(trivialChain H ρ x hx).algebra]
      (trivialChain H ρ x hx).algebra :=
  value _ _ ∘ₗ LinearMap.proj (topStage ρ x hx D) ∘ₗ LanglandsSpectral.runFamily _ D

/-- The scalar of an element is that by which it relates empty products. -/
theorem relates_topStage_iff (D : RootSet (trivialChain H ρ x hx).operation) (ω : (trivialChain H ρ x hx).RunDet D)
    (a : ⋀[(trivialChain H ρ x hx).algebra]^0 ((trivialChain H ρ x hx).SectionsOn D.labels D.before))
    (b : ⋀[(trivialChain H ρ x hx).algebra]^0 ((trivialChain H ρ x hx).SectionsOn D.labels D.after)) :
    Relates (ChainPoint.RunDet.family ω) (topStage ρ x hx D) a b ↔
      exteriorPower.zeroEquiv _ _ b =
        runScalar H ρ x hx D ω * exteriorPower.zeroEquiv _ _ a :=
  apply_map_eq_iff _ _ _ a b

omit [Algebra.FiniteType k H] in
/-- Two chains of restrictions of discs that agree on algebras give one map of trivial bundles. -/
theorem trivialMap_functions_comp {D₀ D₁ D₂ E E' : PuncturedDiscData X} (b : D₀ ⟶ D₁)
    (a : D₁ ⟶ D₂) (e : D₀ ⟶ E) (d : E ⟶ E') (c : E' ⟶ D₂)
    (h : b.map ≫ a.map = e.map ≫ d.map ≫ c.map) :
    (trivialMap (G := hopfGroup k H) (functionsTestHom X a)).hom ≫
        (trivialMap (functionsTestHom X b)).hom =
      ((trivialMap (functionsTestHom X c)).hom ≫ (trivialMap (functionsTestHom X d)).hom) ≫
        (trivialMap (functionsTestHom X e)).hom := by
  rw [trivialMap_comp (ChainPoint.functionsTestHom_comp b a (e ≫ d ≫ c) h),
    trivialMap_comp rfl, trivialMap_comp]
  rw [ChainPoint.functionsTestHom_comp d c (d ≫ c) rfl,
    ChainPoint.functionsTestHom_comp e (d ≫ c) (e ≫ d ≫ c) rfl]

variable {S : CommAlgCat.{u} k} {ρ' : FactorisationOperation.{w}} (o : ρ ⟶ ρ') (g : R ⟶ S)
  (y : Label ρ' → (testScheme S ⟶ X)) (hy' : IsClusterDisjoint X (colour ρ') y)
  (hg : ∀ i, y i = testHom g ≫ x (labelMap o i))

variable (H) in
/-- The morphism of chains of trivial bundles over maps of operations and algebras. -/
def trivialChainMap : ChainPoint.Hom (trivialChain H ρ x hx) (trivialChain H ρ' y hy') where
  operation := o
  map := g
  points_eq := hg
  torsor m := trivialMap (functionsTestHom X (ChainPoint.liftDiscHom
    (A := trivialChain H ρ x hx) (B := trivialChain H ρ' y hy') o g hg m))
  naturality {m m'} h := by
    dsimp only [trivialChain, trivialPoint]
    with_reducible refine trivialMap_square (functionsTestHom_square _ _ _ _ ?e)
    exact (Category.comp_id g).trans (Category.id_comp g).symm

omit [Algebra.FiniteType k H] in
/-- The sections of trivial bundles push along maps of their chains by the maps of discs. -/
theorem pushTorsor_trivialChainMap {L : Set (Label ρ)} {L' : Set (Label ρ')} {n : ChainNode ρ}
    {n' : ChainNode ρ'} (h : n.around L ≤ (n'.around L').lift o) :
    (ChainPoint.pushTorsor (trivialChainMap H ρ x hx o g y hy' hg) (L := L) (L' := L') h).hom =
      (trivialMap (functionsTestHom X (ChainPoint.pushDiscHom
        (trivialChainMap H ρ x hx o g y hy' hg) (L := L) (L' := L') h.1))).hom := by
  dsimp only [trivialChain, trivialPoint, trivialChainMap, ChainPoint.pushTorsor,
    SchemeTorsor.MapOver.compOver]
  with_reducible refine trivialMap_comp (ChainPoint.functionsTestHom_comp _ _ _ ?e)
  exact Category.id_comp _

omit [Algebra.FiniteType k H] in
/-- Maps of chains of trivial bundles over one operation compose. -/
theorem trivialChainMap_comp {T : CommAlgCat.{u} k} (g' : S ⟶ T)
    (x₁ : Label ρ → (testScheme S ⟶ X)) (hx₁ : IsClusterDisjoint X (colour ρ) x₁)
    (x₂ : Label ρ → (testScheme T ⟶ X)) (hx₂ : IsClusterDisjoint X (colour ρ) x₂)
    (h₁ : ∀ i, x₁ i = testHom g ≫ x (labelMap (𝟙 ρ) i))
    (h₂ : ∀ i, x₂ i = testHom g' ≫ x₁ (labelMap (𝟙 ρ) i))
    (h₃ : ∀ i, x₂ i = testHom (g ≫ g') ≫ x (labelMap (𝟙 ρ) i)) :
    trivialChainMap H ρ x hx (𝟙 ρ) (g ≫ g') x₂ hx₂ h₃ =
      ChainPoint.Hom.comp (trivialChainMap H ρ x hx (𝟙 ρ) g x₁ hx₁ h₁)
        (trivialChainMap H ρ x₁ hx₁ (𝟙 ρ) g' x₂ hx₂ h₂) := by
  refine ChainPoint.Hom.ext' (Category.id_comp (𝟙 ρ)).symm rfl fun m => ?_
  dsimp only [trivialChain, trivialPoint, trivialChainMap, ChainPoint.Hom.comp,
    SchemeTorsor.MapOver.compOver]
  with_reducible refine trivialMap_functions_comp (X := X) (H := H) _ _ _ _ _ ?e
  exact (Category.id_comp (g ≫ g')).trans (Category.id_comp (g ≫ g')).symm

end General

section Reductive

variable [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {R : CommAlgCat.{u} k} (ρ : FactorisationOperation.{w}) (x : Label ρ → (testScheme R ⟶ X))
  (hx : IsClusterDisjoint X (colour ρ) x)

include hH

/-- **Agreeing sections of trivial bundles are equal.** -/
theorem mem_agreeing_iff_eq {L : Set (Label (trivialChain H ρ x hx).operation)}
    {n n' : ChainNode (trivialChain H ρ x hx).operation}
    (h : ChainNode.AgreesOff n n' L) (s t : (trivialChain H ρ x hx).SectionsOn L n') :
    (s, t) ∈ (trivialChain H ρ x hx).agreeing (n := n) (n' := n') h ↔ s = t := by
  refine ⟨fun hp => ?_, fun e => e ▸
    LanglandsTheory.ChainSections.diag_mem_agreeing_trivialPoint ρ x hx h s⟩
  have h₀ := (LanglandsSpectral.eq_zero_of_mem_agreeing hH (trivialChain H ρ x hx) h).1
  have hd := (sub_mem hp
    (LanglandsTheory.ChainSections.diag_mem_agreeing_trivialPoint ρ x hx h s) :)
  have := congrArg Prod.snd (h₀ _ hd (sub_self s))
  exact (sub_eq_zero.1 this).symm

/-- A stage of rank zero of a run of trivial bundles is the stage of all agreeing pairs. -/
theorem eq_topStage (D : RootSet (trivialChain H ρ x hx).operation)
    (s : Stage (trivialChain H ρ x hx).algebra
      ((trivialChain H ρ x hx).graphsSumIdeal D.labels) (runPairs ρ x hx D))
    (hs : s.1.1.map (LinearMap.fst _ _ _) = ⊤) (h0 : s.1.2 = 0) : s = topStage ρ x hx D := by
  refine Subtype.ext (Prod.ext (le_antisymm s.2.1 ?_) h0)
  rintro ⟨a, b⟩ hab
  obtain ⟨⟨a', b'⟩, hm, rfl⟩ := hs.ge (Submodule.mem_top (x := a))
  have e := (mem_agreeing_iff_eq hH ρ x hx D.agreesOff_before_after a' b).1 hab
  have e' := (mem_agreeing_iff_eq hH ρ x hx D.agreesOff_before_after a' b').1 (s.2.1 hm)
  change (a', b) ∈ s.1.1
  obtain rfl := e
  obtain rfl := e'
  exact hm

/-- The scalar is every element of the algebra once. -/
theorem runScalar_bijective (D : RootSet (trivialChain H ρ x hx).operation) :
    Function.Bijective (runScalar H ρ x hx D) :=
  (value_bijective _ _).comp ((LanglandsSpectral.bijective_atStage
    (LanglandsSpectral.eq_zero_of_mem_agreeing hH _ D.agreesOff_before_after).1
    (LanglandsSpectral.eq_zero_of_mem_agreeing hH _ D.agreesOff_before_after).2
    (LanglandsSpectral.exists_stage_le_agreeing hH _ D.agreesOff_before_after)
    (topStage ρ x hx D)).comp (LanglandsSpectral.bijective_runFamily hH _ D))

variable (H) in
/-- Over an operation without split runs, the trivial chain with free roots of square one. -/
abbrev trivialRooted (hns : ∀ D₁ D₂ D₃ : RootSet (trivialChain H ρ x hx).operation,
    ¬ RootSet.IsSplit D₁ D₂ D₃) : RootedChainPoint.{u, w} k H X :=
  freeRooted (trivialChain H ρ x hx) (fun D => runScalar H ρ x hx D)
    (fun D => runScalar_bijective hH ρ x hx D) hns

variable {R' : CommAlgCat.{u} k} (ρ' : FactorisationOperation.{w})
  (x' : Label ρ' → (testScheme R' ⟶ X)) (hx' : IsClusterDisjoint X (colour ρ') x')

include hH

/-- **Pushing along a morphism of chains of trivial bundles applies the map of algebras to the
scalars**, when it carries every section before a run into a spanning set of those of its part. -/
theorem runScalar_of_isRunPushed
    (f : ChainPoint.Hom (trivialChain H ρ x hx) (trivialChain H ρ' x' hx'))
    {D : RootSet (trivialChain H ρ x hx).operation}
    {D' : RootSet (trivialChain H ρ' x' hx').operation} (h : RootSet.IsComap f.operation D D')
    {ω : (trivialChain H ρ x hx).RunDet D} {ω' : (trivialChain H ρ' x' hx').RunDet D'}
    (hω : ChainPoint.IsRunPushed f h ω ω') :
    runScalar H ρ' x' hx' D' ω' = f.map.hom (runScalar H ρ x hx D ω) := by
  obtain ⟨K', hK', -, hrel⟩ := (isRunPushed_iff_family hH f h ω ω').1 hω (topStage ρ x hx D)
  have htop : K'.map (LinearMap.fst _ _ _) = ⊤ := by
    obtain ⟨hfin, hproj, hrank⟩ := hK'.2.1
    refine Submodule.Quotient.subsingleton_iff.1 ?_
    exact (Module.rankAtStalk_eq_zero_iff_subsingleton).1 (funext hrank)
  have e : (⟨(K', 0), hK'⟩ : Stage _ _ (runPairs (H := H) ρ' x' hx' D')) = topStage ρ' x' hx' D' :=
    eq_topStage hH ρ' x' hx' D' _ htop rfl
  let a : ⋀[(trivialChain H ρ x hx).algebra]^0
      ((trivialChain H ρ x hx).SectionsOn D.labels D.before) :=
    (exteriorPower.zeroEquiv _ _).symm 1
  let b : ⋀[(trivialChain H ρ x hx).algebra]^0
      ((trivialChain H ρ x hx).SectionsOn D.labels D.after) :=
    (exteriorPower.zeroEquiv _ _).symm (runScalar H ρ x hx D ω)
  have hab : Relates (ChainPoint.RunDet.family ω) (topStage ρ x hx D) a b :=
    (relates_topStage_iff ρ x hx D ω a b).2 (by
      simp only [a, b, LinearEquiv.apply_symm_apply, mul_one])
  obtain rfl : K' = runPairs (H := H) ρ' x' hx' D' := congrArg (fun s => s.1.1) e
  have h' := hrel a b hab
  have := (relates_topStage_iff ρ' x' hx' D' ω' _ _).1 h'
  refine (mul_one _).symm.trans (Eq.trans ?_ ((this.symm.trans (zeroEquiv_semilinearMap _ _)).trans
    (congrArg f.map.hom (LinearEquiv.apply_symm_apply _ _))))
  refine congrArg (runScalar H ρ' x' hx' D' ω' * ·) ?_
  exact ((zeroEquiv_semilinearMap _ _).trans ((congrArg f.map.hom
    (LinearEquiv.apply_symm_apply _ _)).trans (map_one _))).symm

/-- The morphism of trivial chains with free roots of a morphism of trivial chains. -/
def trivialRootedMap {hns : ∀ D₁ D₂ D₃ : RootSet (trivialChain H ρ x hx).operation,
      ¬ RootSet.IsSplit D₁ D₂ D₃}
    {hns' : ∀ D₁ D₂ D₃ : RootSet (trivialChain H ρ' x' hx').operation,
      ¬ RootSet.IsSplit D₁ D₂ D₃}
    (f : ChainPoint.Hom (trivialChain H ρ x hx) (trivialChain H ρ' x' hx'))
    (hpush : ∀ {D : RootSet (trivialChain H ρ x hx).operation}
      {E : RootSet (trivialChain H ρ' x' hx').operation} (h : RootSet.IsComap f.operation D E)
      (a : (trivialChain H ρ x hx).RunDet D), ∃ b, ChainPoint.IsRunPushed f h a b) :
    trivialRooted H hH ρ x hx hns ⟶ trivialRooted H hH ρ' x' hx' hns' :=
  freeRootedMap (trivialChain H ρ x hx) (fun D => runScalar H ρ x hx D)
    (fun D => runScalar_bijective hH ρ x hx D) hns
    (trivialChain H ρ' x' hx') (fun D => runScalar H ρ' x' hx' D)
    (fun D => runScalar_bijective hH ρ' x' hx' D) hns' f hpush
    fun h _ _ hω => runScalar_of_isRunPushed hH ρ x hx ρ' x' hx' f h hω

end Reductive

end LanglandsTheory.UnitSection

end
