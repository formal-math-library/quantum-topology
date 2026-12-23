import Canon.Lemmas.LanglandsStatement.RunDetTrivialGroup

/-!
# Chains with roots for the trivial group

For `H = k` the Lie algebra is zero, so at every set of labels the adjoint sections vanish.  The
relative determinant of two zero lattices is the free line, an element being its value at the one
stage.  Hence every tuple carries, over every operation, a chain with roots all of whose bundles
are trivial and whose lines are free.
-/

noncomputable section

universe u w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  ClassicalLanglands InfinityCat
open scoped TensorProduct MonObj

namespace LanglandsStatement.TrivialGroupChain

/-- A submodule of a zero module contains everything. -/
theorem mem_of_subsingleton {B M : Type*} [Semiring B] [AddCommMonoid M] [Module B M]
    [Subsingleton M] (S : Submodule B M) (p : M) : p ∈ S := by
  rw [Subsingleton.elim p 0]
  exact S.zero_mem

section Line

open RelativeDet

/-- Maps of exterior algebras keep the scalar part. -/
theorem algebraMapInv_map {R M M' : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] (f : M →ₗ[R] M') (x : ExteriorAlgebra R M) :
    ExteriorAlgebra.algebraMapInv (ExteriorAlgebra.map f x) =
      ExteriorAlgebra.algebraMapInv x := by
  have h : (ExteriorAlgebra.algebraMapInv (R := R) (M := M')).comp (ExteriorAlgebra.map f) =
      ExteriorAlgebra.algebraMapInv :=
    ExteriorAlgebra.hom_ext (LinearMap.ext fun m => by simp [ExteriorAlgebra.algebraMapInv])
  exact DFunLike.congr_fun h x

/-- Over a zero module the scalar part is everything. -/
theorem algebraMapInv_injective {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Subsingleton M] :
    Function.Injective (ExteriorAlgebra.algebraMapInv (R := R) (M := M)) := by
  have h : (Algebra.ofId R (ExteriorAlgebra R M)).comp ExteriorAlgebra.algebraMapInv =
      AlgHom.id R (ExteriorAlgebra R M) :=
    ExteriorAlgebra.hom_ext (LinearMap.ext fun m => by
      rw [Subsingleton.elim m 0, map_zero, map_zero])
  exact fun s t hst => (DFunLike.congr_fun h s).symm.trans
    ((congrArg (Algebra.ofId R (ExteriorAlgebra R M)) hst).trans (DFunLike.congr_fun h t))

/-- The determinant of a zero module is the whole exterior algebra. -/
theorem mem_determinant_of_subsingleton {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [Subsingleton M] (z : ExteriorAlgebra R M) : z ∈ determinant R M := fun m => by
  rw [Subsingleton.elim m 0, map_zero, zero_mul]

variable (R : Type u) [CommRing R] {A : Type u} [CommRing A] [Algebra R A] {N₀ N₁ : Type u}
  [AddCommGroup N₀] [Module A N₀] [Module R N₀] [IsScalarTower R A N₀] [AddCommGroup N₁]
  [Module A N₁] [Module R N₁] [IsScalarTower R A N₁] [Subsingleton N₀] [Subsingleton N₁]
  (J : Ideal A) (Γ : Submodule A (N₀ × N₁))

/-- Zero modules have a common lattice. -/
theorem nonempty_commonLattice : Nonempty (CommonLattice R J Γ) := by
  have key {N : Type u} [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]
      [Subsingleton N] (L : Submodule A N) : IsLattice R J L := by
    have : Subsingleton (N ⧸ L) := (Submodule.mkQ_surjective L).subsingleton
    exact ⟨inferInstance, inferInstance, 0, fun x _ => Subsingleton.elim 0 x ▸ L.zero_mem⟩
  exact ⟨⊥, bot_le, key _, key _⟩

/-- The unit keeps the scalar part. -/
theorem algebraMapInv_unitFamily (L : CommonLattice R J Γ) (z : determinant R (N₀ ⧸ L.left)) :
    ExteriorAlgebra.algebraMapInv ((multiple R J Γ 1).1 L z).1 =
      ExteriorAlgebra.algebraMapInv z.1 := by
  exact (ExteriorAlgebra.algebraMap_leftInverse _ _).trans (one_mul _)

/-- A multiple carries a product to its multiple. -/
theorem carries_multiple_iff (a : R) (L : CommonLattice R J Γ) (x : ExteriorAlgebra R N₀)
    (y : ExteriorAlgebra R N₁) :
    Carries (multiple R J Γ a).1 L x y ↔
      ExteriorAlgebra.algebraMapInv y = a * ExteriorAlgebra.algebraMapInv x := by
  have : Subsingleton (N₀ ⧸ L.left) := (Submodule.mkQ_surjective L.left).subsingleton
  have : Subsingleton (N₁ ⧸ L.right) := (Submodule.mkQ_surjective L.right).subsingleton
  have hv : ∀ z : determinant R (N₀ ⧸ L.left),
      ExteriorAlgebra.algebraMapInv ((multiple R J Γ a).1 L z).1 =
        a * ExteriorAlgebra.algebraMapInv z.1 := fun z => by
    have ha := map_smul (multiple R J Γ) a (1 : R)
    rw [smul_eq_mul, mul_one] at ha
    have h := map_smul (ExteriorAlgebra.algebraMapInv (R := R) (M := N₁ ⧸ L.right)) a
      ((multiple R J Γ 1).1 L z).1
    rw [algebraMapInv_unitFamily, smul_eq_mul] at h
    rw [ha]
    exact h
  unfold RelativeDet.Carries
  constructor
  · rintro ⟨hx, h⟩
    have h' := congrArg
      (fun t => ExteriorAlgebra.algebraMapInv (R := R) (M := N₁ ⧸ L.right) t) h
    exact (algebraMapInv_map (M' := N₁ ⧸ L.right) _ y).symm.trans (h'.symm.trans
      ((hv ⟨_, hx⟩).trans
        (congrArg (a * ·) (algebraMapInv_map (M' := N₀ ⧸ L.left) _ x))))
  · intro h
    refine ⟨mem_determinant_of_subsingleton _, algebraMapInv_injective ?_⟩
    exact (hv _).trans
      ((congrArg (a * ·) (algebraMapInv_map (M' := N₀ ⧸ L.left) _ x)).trans
        (h.symm.trans (algebraMapInv_map (M' := N₁ ⧸ L.right) _ y).symm))

/-- The same for an element known to be a multiple. -/
theorem carries_iff_of_eq {a : R} (L : CommonLattice R J Γ) {ω : relativeDetLine R J Γ}
    (hω : multiple R J Γ a = ω) (x : ExteriorAlgebra R N₀)
    (y : ExteriorAlgebra R N₁) :
    Carries ω.1 L x y ↔
      ExteriorAlgebra.algebraMapInv y = a * ExteriorAlgebra.algebraMapInv x := by
  subst hω
  exact carries_multiple_iff R J Γ a L x y

theorem multiple_injective : Function.Injective (multiple R J Γ) :=
  (multiple R J Γ).injective

theorem multiple_surjective : Function.Surjective (multiple R J Γ) :=
  (multiple R J Γ).surjective

/-- The relative determinant of zero lattices is free of rank one. -/
def lineEquiv : relativeDetLine R J Γ ≃ₗ[R] R :=
  (multiple R J Γ).symm

theorem lineEquiv_symm (a : R) :
    (lineEquiv R J Γ).symm a = multiple R J Γ a := rfl

theorem lineEquiv_multiple (a : R) :
    lineEquiv R J Γ (multiple R J Γ a) = a :=
  (lineEquiv R J Γ).apply_symm_apply a

/-- An element carries a product to its multiple by the value. -/
theorem carries_iff (L : CommonLattice R J Γ) (ω : relativeDetLine R J Γ)
    (x : ExteriorAlgebra R N₀) (y : ExteriorAlgebra R N₁) :
    Carries ω.1 L x y ↔ ExteriorAlgebra.algebraMapInv y =
      lineEquiv R J Γ ω * ExteriorAlgebra.algebraMapInv x :=
  carries_iff_of_eq R J Γ (a := lineEquiv R J Γ ω) L ((lineEquiv R J Γ).symm_apply_apply ω) x y

/-- Free lines map to the relative determinant with the same values. -/
theorem exists_equiv {P : Type*} [AddCommMonoid P] [Module R P] (f : P ≃ₗ[R] R) :
    ∃ e : P ≃ₗ[R] relativeDetLine R J Γ, ∀ p, lineEquiv R J Γ (e p) = f p :=
  ⟨f.trans (lineEquiv R J Γ).symm, fun p => (lineEquiv R J Γ).apply_symm_apply (f p)⟩

/-- Products of free lines map to the relative determinant, multiplying values. -/
theorem exists_mulEquiv {P P' : Type*} [AddCommMonoid P] [Module R P] [AddCommMonoid P']
    [Module R P'] (f : P ≃ₗ[R] R) (f' : P' ≃ₗ[R] R) :
    ∃ γ : P ⊗[R] P' ≃ₗ[R] relativeDetLine R J Γ,
      ∀ p p', lineEquiv R J Γ (γ (p ⊗ₜ[R] p')) = f p * f' p' := by
  obtain ⟨γ, hγ⟩ := exists_equiv R J Γ ((TensorProduct.congr f f').trans (TensorProduct.lid R R))
  refine ⟨γ, fun p p' => ?_⟩
  rw [hγ, LinearEquiv.trans_apply, TensorProduct.congr_tmul, TensorProduct.lid_tmul, smul_eq_mul]

end Line

variable {k : Type u} [Field k]

/-- The trivial group has no tangent vectors. -/
instance subsingleton_pointDerivation : Subsingleton (HopfAlgebra.PointDerivation k k) := by
  refine ⟨fun ξ ξ' => HopfAlgebra.PointDerivation.ext fun a => ?_⟩
  have h : ∀ ζ : HopfAlgebra.PointDerivation k k,
      HopfAlgebra.PointDerivation.toForm k k ζ a = 0 := by
    intro ζ
    have h1 : HopfAlgebra.PointDerivation.toForm k k ζ 1 = 0 := by
      simpa using ζ.toForm_mul 1 1
    rw [← mul_one a, ← smul_eq_mul, map_smul, h1, smul_zero]
  rw [h ξ, h ξ']

variable {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- The trivial group is the base. -/
theorem isTerminal_hopfGroup : Nonempty (IsTerminal (hopfGroup k k)) := by
  have : IsIso (hopfGroup k k).hom := by
    change IsIso (Spec.map (CommRingCat.ofHom (algebraMap k k)))
    rw [show CommRingCat.ofHom (algebraMap k k) = 𝟙 _ from rfl, Spec.map_id]
    infer_instance
  exact ⟨Over.mkIdTerminal.ofIso
    (Over.isoMk (asIso (hopfGroup k k).hom).symm (IsIso.inv_hom_id _))⟩

/-- The base itself as the bundle of the trivial group. -/
def torsor (Y : Over (Spec (CommRingCat.of k))) : SchemeTorsor (hopfGroup k k) Y :=
  have hG := isTerminal_hopfGroup (k := k).some
  have : IsIso (fst Y (hopfGroup k k)) :=
    ⟨lift (𝟙 Y) (hG.from Y),
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (hG.hom_ext _ _), lift_fst _ _⟩
  { tot := Y
    proj := 𝟙 Y
    action := GrpObj.RightAction.ofPoints (fst Y _) (fun x => lift_fst x _)
      (fun x g h => by simp)
    act_proj := rfl
    isPullback := (IsPullback.of_horiz_isIso ⟨rfl⟩ :
      IsPullback (fst Y (hopfGroup k k)) (fst Y (hopfGroup k k)) (𝟙 Y) (𝟙 Y))
    flat := inferInstanceAs (Flat (𝟙 Y.left))
    surjective := inferInstanceAs (Surjective (𝟙 Y.left))
    locallyOfFinitePresentation := inferInstanceAs (LocallyOfFinitePresentation (𝟙 Y.left)) }

/-- Maps of bases are maps of these bundles. -/
def mapOver {Y Y' : Over (Spec (CommRingCat.of k))} (f : Y' ⟶ Y) :
    SchemeTorsor.MapOver f (torsor Y') (torsor Y) where
  hom := f
  isPullback := (IsPullback.of_vert_isIso ⟨by simp⟩ : IsPullback f (𝟙 Y') (𝟙 Y) f)
  act_hom := by
    change fst Y' _ ≫ f = lift (fst Y' _ ≫ f) (snd Y' _) ≫ fst Y _
    rw [lift_fst]

variable (ρ : FactorisationOperation.{w}) {R : CommAlgCat.{u} k}
  (x : FactorisationOperation.Label ρ → (testScheme R ⟶ X))
  (hx : IsClusterDisjoint X (FactorisationOperation.colour ρ) x)

/-- The chain of these bundles over a tuple. -/
def chain : ChainPoint.{u, w} X (hopfGroup k k) where
  operation := ρ
  algebra := R
  points := x
  disjoint := hx
  torsor _ := torsor _
  restrict h := mapOver (functionsTestHom X (ChainNode.discHom hx h))
  restrict_refl n := by
    change functionsTestHom X (ChainNode.discHom hx (le_refl n)) = 𝟙 _
    rw [show ChainNode.discHom hx (le_refl n) = 𝟙 _ from PuncturedDiscData.Hom.ext rfl,
      functionsTestHom, CategoryTheory.Functor.map_id, PuncturedDiscData.testHom_id]
  restrict_trans h h' := ChainPoint.functionsTestHom_comp _ _ _ (Category.id_comp _)

/-- All adjoint sections vanish when there are no tangent vectors. -/
theorem subsingleton_sectionsOn_of {H : Type u} [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] [Subsingleton (HopfAlgebra.PointDerivation k H)]
    (A : ChainPoint.{u, w} X (hopfGroup k H))
    (L : Set (FactorisationOperation.Label A.operation)) (n : ChainNode A.operation) :
    Subsingleton (A.SectionsOn L n) := by
  have : Subsingleton (HopfAlgebra.adjointComodule k H) :=
    inferInstanceAs (Subsingleton (HopfAlgebra.PointDerivation k H))
  have h : ∀ {T : Type u} [AddCommGroup T] [Module k T],
      Subsingleton (T ⊗[k] HopfAlgebra.adjointComodule k H) := fun {T} _ _ => by
    refine ⟨fun a b => ?_⟩
    have h0 : ∀ z : T ⊗[k] HopfAlgebra.adjointComodule k H, z = 0 := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => rfl
      | tmul t v => rw [Subsingleton.elim v 0, TensorProduct.tmul_zero]
      | add a b ha hb => rw [ha, hb, add_zero]
    rw [h0 a, h0 b]
  exact ⟨fun s t => DiscSections.ext (h.elim _ _)⟩

/-- All adjoint sections vanish. -/
theorem subsingleton_sectionsOn (A : ChainPoint.{u, w} X (hopfGroup k k))
    (L : Set (FactorisationOperation.Label A.operation)) (n : ChainNode A.operation) :
    Subsingleton (A.SectionsOn L n) :=
  have := subsingleton_pointDerivation (k := k)
  subsingleton_sectionsOn_of A L n

attribute [local instance] subsingleton_pointDerivation subsingleton_sectionsOn_of

section Runs

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [Subsingleton (HopfAlgebra.PointDerivation k H)]
  (A : ChainPoint.{u, w} X (hopfGroup k H))

/-- The value of an element of the relative determinant of a run without sections: what it makes
of the identity of the determinant of zero. -/
def runEquiv (D : RootSet A.operation) : A.RunDet D ≃ₗ[A.algebra] A.algebra :=
  lineEquiv A.algebra (A.graphsUnionIdeal D.labels) (A.agreeing D.agreesOff_before_after)

/-- The square of the free line. -/
def square (D : RootSet A.operation) : A.SquareMap D (ModuleCat.of A.algebra A.algebra) :=
  (runEquiv A D).symm.toLinearMap ∘ₗ (TensorProduct.lid A.algebra A.algebra).toLinearMap

/-- The value of a square. -/
theorem runEquiv_square (D : RootSet A.operation) (u v : A.algebra) :
    runEquiv A D (square A D (u ⊗ₜ v)) = u * v :=
  ((runEquiv A D).apply_symm_apply _).trans (TensorProduct.lid_tmul v u)

variable {A}

/-- Elements compose when their values multiply. -/
theorem isRunComposite_iff {D₁ D₂ D₃ : RootSet A.operation} (h : RootSet.IsSplit D₁ D₂ D₃)
    {a : A.RunDet D₁} {b : A.RunDet D₂} {c : A.RunDet D₃} :
    A.IsRunComposite h a b c ↔ runEquiv A D₃ c = runEquiv A D₁ a * runEquiv A D₂ b := by
  obtain ⟨x, rfl⟩ := (runEquiv A D₁).symm.surjective a
  obtain ⟨y, rfl⟩ := (runEquiv A D₂).symm.surjective b
  obtain ⟨z, rfl⟩ := (runEquiv A D₃).symm.surjective c
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  change A.IsRunComposite h (DetRatioTrivialGroup.runMultiple A D₁ x)
    (DetRatioTrivialGroup.runMultiple A D₂ y) (DetRatioTrivialGroup.runMultiple A D₃ z) ↔ _
  exact (DetRatioTrivialGroup.isRunComposite_runMultiple_iff ..).trans (by rw [mul_comm])

/-- Morphisms of chains apply their map of algebras to the values. -/
theorem isRunPushed_iff {B : ChainPoint.{u, w} X (hopfGroup k H)}
    (f : ChainPoint.Hom A B) {D : RootSet A.operation}
    {D' : RootSet B.operation} (h : RootSet.IsComap f.operation D D') {a : A.RunDet D}
    {b : B.RunDet D'} :
    ChainPoint.IsRunPushed f h a b ↔ runEquiv B D' b = f.map.hom (runEquiv A D a) := by
  obtain ⟨x, rfl⟩ := (runEquiv A D).symm.surjective a
  obtain ⟨y, rfl⟩ := (runEquiv B D').symm.surjective b
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  change ChainPoint.IsRunPushed f h (DetRatioTrivialGroup.runMultiple A D x)
    (DetRatioTrivialGroup.runMultiple B D' y) ↔ _
  exact DetRatioTrivialGroup.isRunPushed_runMultiple_iff ..

variable (A)

/-- Free lines multiply to a free line compatibly with composition. -/
theorem isSquareMul {D₁ D₂ D₃ : RootSet A.operation} (h : RootSet.IsSplit D₁ D₂ D₃) :
    A.IsSquareMul h (square A D₁) (square A D₂) (square A D₃)
      (TensorProduct.lid A.algebra A.algebra).toLinearMap := fun x₁ y₁ x₂ y₂ =>
  (isRunComposite_iff h).2 <|
    (runEquiv_square A D₃ _ _).trans
      ((congrArg₂ (· * ·) (TensorProduct.lid_tmul x₂ x₁) (TensorProduct.lid_tmul y₂ y₁)).trans
        ((mul_mul_mul_comm _ _ _ _).trans
          (congrArg₂ (· * ·) (runEquiv_square A D₁ x₁ y₁).symm (runEquiv_square A D₂ x₂ y₂).symm)))

/-- **The free roots** of a chain without sections. -/
abbrev rootedOf : RootedChainPoint.{u, w} k H X where
  chain := A
  root _ := ModuleCat.of A.algebra A.algebra
  invertible _ := inferInstanceAs (Module.Invertible A.algebra A.algebra)
  square D := square A D
  square_bijective D :=
    (runEquiv A D).symm.bijective.comp (TensorProduct.lid A.algebra A.algebra).bijective
  mul _ := (TensorProduct.lid A.algebra A.algebra).toLinearMap
  mul_bijective _ := (TensorProduct.lid A.algebra A.algebra).bijective
  square_mul h := isSquareMul A h
  mul_mul _ _ _ _ x y z := (congrArg (· * z) (TensorProduct.lid_tmul y x)).trans (mul_assoc x y z)
  mul_swap _ _ x y := mul_comm y x

/-- The square of the unit has value one. -/
theorem runEquiv_rootedOf_square (D : RootSet A.operation) :
    runEquiv A D ((rootedOf A).square D ((1 : A.algebra) ⊗ₜ (1 : A.algebra))) = 1 :=
  (runEquiv_square A D 1 1).trans (one_mul 1)

end Runs

/-- **The chain with free roots** over a tuple. -/
abbrev rooted : RootedChainPoint.{u, w} k k X :=
  rootedOf (chain ρ x hx)

end LanglandsStatement.TrivialGroupChain

end
