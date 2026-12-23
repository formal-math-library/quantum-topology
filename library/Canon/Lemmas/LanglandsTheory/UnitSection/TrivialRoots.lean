import Canon.Lemmas.LanglandsTheory.RunMul.CompositeFamilies
import Canon.Lemmas.LanglandsTheory.UnitSection.TrivialRuns

/-!
# Roots of square one on chains of trivial bundles over any operation

Composing relative determinants of runs of trivial bundles multiplies their scalars.  So over
every operation the chain of trivial bundles has the roots of square one, with the products of
scalars as products, naturally in maps of operations and of algebras.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.1.

## Main definitions and results

* `LanglandsTheory.UnitSection.runScalar_eq_mul_of_isRunComposite`: scalars multiply.
* `LanglandsTheory.UnitSection.trivialRoots`: the roots of square one.
* `LanglandsTheory.UnitSection.trivialRootsMap`: their naturality.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  InfinityCat HopfAlgebra TensorProduct

open scoped MonObj

set_option linter.unusedSectionVars false


namespace LanglandsTheory.UnitSection

open LanglandsStatement LanglandsStatement.FactorisationOperation LanglandsStatement.RankedDet
  LanglandsStatement.ChainPoint.Sanity

section Zero

variable {R A B : Type u} [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
  {N₀ N₁ P₀ P₁ : Type u} [AddCommGroup N₀] [Module A N₀] [Module R N₀] [IsScalarTower R A N₀]
  [AddCommGroup N₁] [Module A N₁] [Module R N₁] [IsScalarTower R A N₁]
  [AddCommGroup P₀] [Module B P₀] [Module R P₀] [IsScalarTower R B P₀]
  [AddCommGroup P₁] [Module B P₁] [Module R P₁] [IsScalarTower R B P₁]
  {J : Ideal A} {Γ : Submodule A (N₀ × N₁)} {JB : Ideal B} {Δ : Submodule B (P₀ × P₁)}
  {π₀ : P₀ →ₗ[R] N₀} {π₁ : P₁ →ₗ[R] N₁}

/-- An extension relates at stages of rank zero the scalars that the element relates. -/
theorem relates_of_isExtensionOf_zero {ν : Family R JB Δ} {ω : Family R J Γ}
    (h : IsExtensionOf π₀ π₁ ν ω) {K : Submodule B (P₀ × P₁)} {K' : Submodule A (N₀ × N₁)}
    (hK : IsStage R JB Δ K 0) (hK' : IsStage R J Γ K' 0)
    (hsub : ∀ p ∈ K, (π₀ p.1, π₁ p.2) ∈ K') (a b : R)
    (hr : Relates ω ⟨(K', 0), hK'⟩ ((exteriorPower.zeroEquiv R N₀).symm a)
      ((exteriorPower.zeroEquiv R N₁).symm b)) :
    Relates ν ⟨(K, 0), hK⟩ ((exteriorPower.zeroEquiv R P₀).symm a)
      ((exteriorPower.zeroEquiv R P₁).symm b) := by
  have e : ∀ {M M' : Type u} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
      (f : M →ₗ[R] M') (c : R), exteriorPower.map 0 f ((exteriorPower.zeroEquiv R M).symm c) =
        (exteriorPower.zeroEquiv R M').symm c := fun f c => by
    rw [LinearEquiv.eq_symm_apply, zeroEquiv_map, LinearEquiv.apply_symm_apply]
  have hw : ∀ {M : Type u} [AddCommGroup M] [Module R M] (w : Fin 0 → M) (z : ⋀[R]^0 M),
      RankedDet.wedgeRight 0 w z = z := fun w z => by
    refine Subtype.ext ?_
    change (z : ExteriorAlgebra R _) * ExteriorAlgebra.ιMulti R 0 w = _
    rw [ExteriorAlgebra.ιMulti_zero_apply, mul_one]
  have := h ⟨(K', 0), hK'⟩ 0 K hK hsub Fin.elim0 (fun i => i.elim0)
    ((exteriorPower.zeroEquiv R P₀).symm a) ((exteriorPower.zeroEquiv R P₁).symm b)
    (by rw [e, e]; exact hr)
  rwa [hw, hw] at this

end Zero

section FreeRoots

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- The free roots of square one, when runs whose scalars multiply compose. -/
abbrev multiplicativeRoots (A : ChainPoint.{u, u + 1} X (hopfGroup k H))
    (s : ∀ D : RootSet A.operation, A.RunDet D →ₗ[A.algebra] A.algebra)
    (hs : ∀ D, Function.Bijective (s D))
    (hmul : ∀ {D₁ D₂ D₃ : RootSet A.operation} (h : RootSet.IsSplit D₁ D₂ D₃) a₁ a₂ a₃,
      s D₃ a₃ = s D₁ a₁ * s D₂ a₂ → A.IsRunComposite h a₁ a₂ a₃) :
    RootedChainPoint.{u, u + 1} k H X where
  chain := A
  root _ := ModuleCat.of A.algebra A.algebra
  invertible _ := inferInstanceAs (Module.Invertible A.algebra A.algebra)
  square D := freeSquare A s hs D
  square_bijective D := (LinearEquiv.ofBijective _ (hs D)).symm.bijective.comp
    (TensorProduct.lid _ _).bijective
  mul _ := (TensorProduct.lid A.algebra A.algebra).toLinearMap
  mul_bijective _ := (TensorProduct.lid _ _).bijective
  square_mul h x₁ y₁ x₂ y₂ := hmul h _ _ _ ((scalar_freeSquare A s hs _ _ _).trans
    ((mul_mul_mul_comm (x₁ : A.algebra) x₂ y₁ y₂).trans
      (congrArg₂ (· * ·) (scalar_freeSquare A s hs _ _ _).symm
        (scalar_freeSquare A s hs _ _ _).symm)))
  mul_mul _ _ _ _ a b c := mul_assoc (a : A.algebra) b c
  mul_swap _ _ a b := mul_comm (b : A.algebra) a

/-- Free roots of square one are natural in morphisms that push scalars to their images. -/
def multiplicativeRootsMap (A : ChainPoint.{u, u + 1} X (hopfGroup k H))
    (s : ∀ D : RootSet A.operation, A.RunDet D →ₗ[A.algebra] A.algebra)
    (hs : ∀ D, Function.Bijective (s D))
    (hmul : ∀ {D₁ D₂ D₃ : RootSet A.operation} (h : RootSet.IsSplit D₁ D₂ D₃) a₁ a₂ a₃,
      s D₃ a₃ = s D₁ a₁ * s D₂ a₂ → A.IsRunComposite h a₁ a₂ a₃)
    (B : ChainPoint.{u, u + 1} X (hopfGroup k H))
    (s' : ∀ D : RootSet B.operation, B.RunDet D →ₗ[B.algebra] B.algebra)
    (hs' : ∀ D, Function.Bijective (s' D))
    (hmul' : ∀ {D₁ D₂ D₃ : RootSet B.operation} (h : RootSet.IsSplit D₁ D₂ D₃) a₁ a₂ a₃,
      s' D₃ a₃ = s' D₁ a₁ * s' D₂ a₂ → B.IsRunComposite h a₁ a₂ a₃)
    (f : ChainPoint.Hom A B)
    (hpush : ∀ {D : RootSet A.operation} {D' : RootSet B.operation}
      (h : RootSet.IsComap f.operation D D') (ω : A.RunDet D),
      ∃ ω', ChainPoint.IsRunPushed f h ω ω')
    (hscalar : ∀ {D : RootSet A.operation} {D' : RootSet B.operation}
      (h : RootSet.IsComap f.operation D D') (ω : A.RunDet D) (ω' : B.RunDet D'),
      ChainPoint.IsRunPushed f h ω ω' → s' D' ω' = f.map.hom (s D ω)) :
    multiplicativeRoots A s hs hmul ⟶ multiplicativeRoots B s' hs' hmul' where
  chain := f
  root _ :=
    { toFun := fun a => f.map.hom a
      map_add' := map_add f.map.hom
      map_smul' := map_mul f.map.hom }
  span_root _ := top_unique fun (b : B.algebra) _ => by
    have h : (b • (f.map.hom 1) : B.algebra) = b := by rw [map_one, smul_eq_mul, mul_one]
    exact h ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨(1 : A.algebra), rfl⟩)
  root_square h a b := isRunPushed_freeSquare A s hs B s' hs' f h (hpush h) (hscalar h) a b
  root_mul _ _ _ _ _ a b := map_mul f.map.hom (a : A.algebra) b

end FreeRoots

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [ConnectedSpace (PrimeSpectrum H)]
  {R : CommAlgCat.{u} k} (ρ : FactorisationOperation.{u + 1})
  (x : Label ρ → (testScheme R ⟶ X)) (hx : IsClusterDisjoint X (colour ρ) x)

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- All agreeing pairs of two nodes of trivial bundles form a stage of rank zero. -/
theorem isStage_agreeing {L : Set (Label (trivialChain H ρ x hx).operation)}
    {n n' : ChainNode (trivialChain H ρ x hx).operation}
    (h : ChainNode.AgreesOff n n' L) :
    IsStage (trivialChain H ρ x hx).algebra ((trivialChain H ρ x hx).graphsSumIdeal L)
      ((trivialChain H ρ x hx).agreeing h) ((trivialChain H ρ x hx).agreeing h) 0 := by
  have h₀ : ((trivialChain H ρ x hx).agreeing h).map (LinearMap.fst _ _ _) = ⊤ :=
    top_unique fun s _ => ⟨(s, s),
      LanglandsTheory.ChainSections.diag_mem_agreeing_trivialPoint ρ x hx h s, rfl⟩
  have h₁ : ((trivialChain H ρ x hx).agreeing h).map (LinearMap.snd _ _ _) = ⊤ :=
    top_unique fun s _ => ⟨(s, s),
      LanglandsTheory.ChainSections.diag_mem_agreeing_trivialPoint ρ x hx h s, rfl⟩
  refine ⟨le_rfl, ?_, ?_, 0, ?_, ?_⟩
  · rw [h₀]
    have : Subsingleton ((trivialChain H ρ x hx).SectionsOn L n ⧸
        (⊤ : Submodule (PuncturedDiscData.functionsFunctor.obj
          ((trivialChain H ρ x hx).discOn L)) ((trivialChain H ρ x hx).SectionsOn L n))) :=
      Submodule.Quotient.subsingleton_iff.2 rfl
    exact ⟨inferInstance, inferInstance, fun p => by
      rw [Module.rankAtStalk_eq_zero_of_subsingleton]; rfl⟩
  · rw [h₁]
    have : Subsingleton ((trivialChain H ρ x hx).SectionsOn L n' ⧸
        (⊤ : Submodule (PuncturedDiscData.functionsFunctor.obj
          ((trivialChain H ρ x hx).discOn L)) ((trivialChain H ρ x hx).SectionsOn L n'))) :=
      Submodule.Quotient.subsingleton_iff.2 rfl
    exact ⟨inferInstance, inferInstance, fun p => by
      rw [Module.rankAtStalk_eq_zero_of_subsingleton]; rfl⟩
  · rw [h₀]; exact le_top
  · rw [h₁]; exact le_top

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- All agreeing pairs of trivial bundles surject to the sections. -/
theorem map_fst_agreeing {L : Set (Label (trivialChain H ρ x hx).operation)}
    {n n' : ChainNode (trivialChain H ρ x hx).operation}
    (h : ChainNode.AgreesOff n n' L) :
    ((trivialChain H ρ x hx).agreeing h).map (LinearMap.fst _ _ _) = ⊤ ∧
      ((trivialChain H ρ x hx).agreeing h).map (LinearMap.snd _ _ _) = ⊤ :=
  ⟨top_unique fun s _ => ⟨(s, s),
      LanglandsTheory.ChainSections.diag_mem_agreeing_trivialPoint ρ x hx h s, rfl⟩,
    top_unique fun s _ => ⟨(s, s),
      LanglandsTheory.ChainSections.diag_mem_agreeing_trivialPoint ρ x hx h s, rfl⟩⟩

variable (hH : IsReductive k H)

include hH

/-- **Composing runs of trivial bundles multiplies their scalars.** -/
theorem runScalar_eq_mul_of_isRunComposite
    {D₁ D₂ D₃ : RootSet (trivialChain H ρ x hx).operation} (h : RootSet.IsSplit D₁ D₂ D₃)
    {a₁ : (trivialChain H ρ x hx).RunDet D₁} {a₂ : (trivialChain H ρ x hx).RunDet D₂}
    {a₃ : (trivialChain H ρ x hx).RunDet D₃}
    (hc : (trivialChain H ρ x hx).IsRunComposite h a₁ a₂ a₃) :
    runScalar H ρ x hx D₃ a₃ = runScalar H ρ x hx D₁ a₁ * runScalar H ρ x hx D₂ a₂ := by
  rw [RunMul.isRunComposite_iff_family hH] at hc
  obtain ⟨η₁, η₂, h₁, h₂, hη⟩ := hc
  have hl : ∀ a, ¬ (a ∈ D₃.before.inputs ↔ a ∈ h.middle.inputs) →
      ∀ j, Reaches (trivialChain H ρ x hx).operation a j → j ∈ D₁.labels := fun a ha _ hj =>
    ⟨a, by_contra fun h' => ha ⟨Or.inl, fun h'' => h''.resolve_right h'⟩, hj⟩
  have hr : ∀ a, ¬ (a ∈ h.middle.inputs ↔ a ∈ D₃.after.inputs) →
      ∀ j, Reaches (trivialChain H ρ x hx).operation a j → j ∈ D₂.labels := fun a ha _ hj =>
    ⟨a, by_contra fun h' => ha ⟨fun h'' => h''.imp id fun h₁ => h.subset_left h₁,
      fun h'' => h''.imp id fun h₃ => (h.mem_or_mem h₃).resolve_right h'⟩, hj⟩
  have R₁ := RunMul.isStageRestriction_sectionsRestrict hH (trivialChain H ρ x hx) h.labels_left
    h.agreesOff_before_middle D₁.agreesOff_before_after h.before_le_left h.middle_le_left hl
  have R₂ := RunMul.isStageRestriction_sectionsRestrict hH (trivialChain H ρ x hx) h.labels_right
    h.agreesOff_middle_after D₂.agreesOff_before_after h.middle_le_right h.after_le_right hr
  have e₁ := relates_of_isExtensionOf_zero h₁
    (isStage_agreeing ρ x hx h.agreesOff_before_middle) (isStage_runPairs ρ x hx D₁)
    R₁.restrict_mem 1 (runScalar H ρ x hx D₁ a₁)
    ((relates_topStage_iff ρ x hx D₁ a₁ _ _).2 (by
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, mul_one]))
  have e₂ := relates_of_isExtensionOf_zero h₂
    (isStage_agreeing ρ x hx h.agreesOff_middle_after) (isStage_runPairs ρ x hx D₂)
    R₂.restrict_mem (runScalar H ρ x hx D₁ a₁)
    (runScalar H ρ x hx D₂ a₂ * runScalar H ρ x hx D₁ a₁)
    ((relates_topStage_iff ρ x hx D₂ a₂ _ _).2 (by
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]))
  have r := hη 0 _ _ _ (isStage_agreeing ρ x hx h.agreesOff_before_middle)
    (isStage_agreeing ρ x hx h.agreesOff_middle_after) (isStage_runPairs ρ x hx D₃)
    ((map_fst_agreeing ρ x hx _).1.trans (map_fst_runPairs ρ x hx D₃).symm)
    ((map_fst_agreeing ρ x hx _).2.trans (map_fst_agreeing ρ x hx _).1.symm)
    ((map_fst_agreeing ρ x hx _).2.trans (map_snd_runPairs ρ x hx D₃).symm) _ _ _ e₁ e₂
  have r' := (relates_topStage_iff ρ x hx D₃ a₃ _ _).1 r
  simp only [LinearEquiv.apply_symm_apply, mul_one] at r'
  exact r'.symm.trans (mul_comm _ _)

/-- Scalars whose product is a third give a composite. -/
theorem isRunComposite_of_runScalar_eq_mul
    {D₁ D₂ D₃ : RootSet (trivialChain H ρ x hx).operation} (h : RootSet.IsSplit D₁ D₂ D₃)
    {a₁ : (trivialChain H ρ x hx).RunDet D₁} {a₂ : (trivialChain H ρ x hx).RunDet D₂}
    {a₃ : (trivialChain H ρ x hx).RunDet D₃}
    (e : runScalar H ρ x hx D₃ a₃ = runScalar H ρ x hx D₁ a₁ * runScalar H ρ x hx D₂ a₂) :
    (trivialChain H ρ x hx).IsRunComposite h a₁ a₂ a₃ := by
  obtain ⟨c, -, hc⟩ := RunMul.exists_bijective_runCompositeMap hH (trivialChain H ρ x hx) h
  exact (hc _ _ _).2 ((runScalar_bijective hH ρ x hx D₃).1 (e.trans
    (runScalar_eq_mul_of_isRunComposite ρ x hx hH h ((hc a₁ a₂ _).2 rfl)).symm))

/-- **The chain of trivial bundles with the roots of square one.** -/
abbrev trivialRoots : RootedChainPoint.{u, u + 1} k H X :=
  multiplicativeRoots (trivialChain H ρ x hx) (fun D => runScalar H ρ x hx D)
    (fun D => runScalar_bijective hH ρ x hx D)
    fun h _ _ _ e => isRunComposite_of_runScalar_eq_mul ρ x hx hH h e

variable {R' : CommAlgCat.{u} k} (ρ' : FactorisationOperation.{u + 1})
  (x' : Label ρ' → (testScheme R' ⟶ X)) (hx' : IsClusterDisjoint X (colour ρ') x')

/-- Scalars push along morphisms of chains. -/
theorem exists_isRunPushed_trivialChain
    (f : ChainPoint.Hom (trivialChain H ρ x hx) (trivialChain H ρ' x' hx'))
    {D : RootSet (trivialChain H ρ x hx).operation}
    {D' : RootSet (trivialChain H ρ' x' hx').operation} (h : RootSet.IsComap f.operation D D')
    (ω : (trivialChain H ρ x hx).RunDet D) : ∃ ω', ChainPoint.IsRunPushed f h ω ω' := by
  obtain ⟨p, -, hp⟩ := exists_runPushMap hH f h
  exact ⟨p ω, (hp ω _).2 rfl⟩

/-- **Roots of square one are natural** in morphisms of chains of trivial bundles. -/
def trivialRootsMap (f : ChainPoint.Hom (trivialChain H ρ x hx) (trivialChain H ρ' x' hx')) :
    trivialRoots ρ x hx hH ⟶ trivialRoots ρ' x' hx' hH :=
  multiplicativeRootsMap (trivialChain H ρ x hx) (fun D => runScalar H ρ x hx D)
    (fun D => runScalar_bijective hH ρ x hx D)
    (fun h _ _ _ e => isRunComposite_of_runScalar_eq_mul ρ x hx hH h e)
    (trivialChain H ρ' x' hx') (fun D => runScalar H ρ' x' hx' D)
    (fun D => runScalar_bijective hH ρ' x' hx' D)
    (fun h _ _ _ e => isRunComposite_of_runScalar_eq_mul ρ' x' hx' hH h e) f
    (exists_isRunPushed_trivialChain ρ x hx hH ρ' x' hx' f)
    (runScalar_of_isRunPushed hH ρ x hx ρ' x' hx' f)

end LanglandsTheory.UnitSection

end
