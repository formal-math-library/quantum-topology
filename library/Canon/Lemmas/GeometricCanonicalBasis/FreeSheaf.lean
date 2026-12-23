import Canon.Lemmas.GeometricCanonicalBasis.HomologyMaps
import Canon.Lemmas.GeometricCanonicalBasis.OpenCover
import Canon.FurtherNotions.GeometricCanonicalBasis.AdicSheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Free sheaves of modules and the constant sheaf

Restrictions and inverse images of free sheaves of modules are free, and the rank of a free sheaf of
finite rank is determined by the sheaf. For the constant sheaf `ℚ̄_ℓ` on a scheme we show that a
section that vanishes on the members of an open cover is zero, and we compute the cohomology sheaves
of the complexes that consist of one sheaf.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

section Free

universe v₁ u₁

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}

instance [HasBinaryProducts C] (V : C) : (SheafOfModules.overFunctor.{u} R V).IsLeftAdjoint :=
  ⟨_, ⟨SheafOfModules.overPushforwardOverAdj V⟩⟩

/-- An endomorphism of the sheaf of rings, as a sheaf of modules, is determined by a section over
each object, the image of `1`. -/
noncomputable def unitEndValue (T : C) :
    (SheafOfModules.unit R ⟶ SheafOfModules.unit R) →+ R.obj.obj (op T) where
  toFun φ := φ.val.app (op T) (1 : R.obj.obj (op T))
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The identity has the value `1`. -/
theorem unitEndValue_id (T : C) : unitEndValue (R := R) T (𝟙 _) = 1 := rfl

/-- The value of a composite is the product of the values. -/
theorem unitEndValue_comp (T : C) (φ ψ : SheafOfModules.unit R ⟶ SheafOfModules.unit R) :
    unitEndValue T (φ ≫ ψ) = unitEndValue T φ * unitEndValue T ψ := by
  have h := (ψ.val.app (op T)).hom.map_smul (unitEndValue T φ) (1 : R.obj.obj (op T))
  exact (congrArg (ψ.val.app (op T)) (mul_one (unitEndValue T φ)).symm).trans h

variable [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The free sheaf of modules on the empty set is zero. -/
theorem isZero_free (I : Type u) [IsEmpty I] :
    IsZero (SheafOfModules.free I : SheafOfModules.{u} R) :=
  (IsZero.iff_id_eq_zero _).2
    (Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan _) _ _ fun i ↦ isEmptyElim i)

/-- If a free sheaf of modules is isomorphic to a free one of finite rank, then its rank is not
larger, provided that the ring of sections over some object has a homomorphism to a field. -/
theorem card_le_of_free_iso {K : Type*} [Field K] {T : C} (f : R.obj.obj (op T) →+* K)
    {I I' : Type u} [Finite I']
    (e : (SheafOfModules.free I : SheafOfModules.{u} R) ≅ SheafOfModules.free I') (s : Finset I) :
    s.card ≤ Nat.card I' := by
  classical
  have := Fintype.ofFinite I'
  let δ {I : Type u} (i : I) :
      (SheafOfModules.free I : SheafOfModules.{u} R) ⟶ SheafOfModules.unit R :=
    Sigma.desc fun i' ↦ if i' = i then 𝟙 _ else 0
  have hδ {I : Type u} (i i' : I) : SheafOfModules.ιFree i' ≫ δ i = if i' = i then 𝟙 _ else 0 :=
    Sigma.ι_desc _ _
  have h₁ : ∑ j : I', δ j ≫ SheafOfModules.ιFree j =
      𝟙 (SheafOfModules.free I' : SheafOfModules.{u} R) := by
    refine Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan I') _ _ fun i ↦ ?_
    change SheafOfModules.ιFree i ≫ _ = SheafOfModules.ιFree i ≫ _
    simp [Preadditive.comp_sum, ← Category.assoc, hδ, ite_comp]
  let A : I → I' → K := fun i j ↦ f (unitEndValue T (SheafOfModules.ιFree i ≫ e.hom ≫ δ j))
  let B : I' → I → K := fun j i ↦ f (unitEndValue T (SheafOfModules.ιFree j ≫ e.inv ≫ δ i))
  have h₂ (i i' : I) : ∑ j, A i j * B j i' = if i = i' then 1 else 0 := by
    have h₃ : ∑ j, (SheafOfModules.ιFree i ≫ e.hom ≫ δ j) ≫
        SheafOfModules.ιFree j ≫ e.inv ≫ δ i' = if i = i' then 𝟙 _ else 0 := by
      trans SheafOfModules.ιFree i ≫ e.hom ≫ (∑ j, δ j ≫ SheafOfModules.ιFree j) ≫ e.inv ≫ δ i'
      · simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
      · rw [h₁, Category.id_comp, e.hom_inv_id_assoc, hδ]
    have h₄ := congrArg (fun φ ↦ f (unitEndValue T φ)) h₃
    simp only [map_sum, unitEndValue_comp, map_mul] at h₄
    rw [h₄]
    split_ifs
    · rw [unitEndValue_id, map_one]
    · rw [map_zero, map_zero]
  have h₅ : (Matrix.of fun (i : s) j ↦ A i j) * (Matrix.of fun j (i : s) ↦ B j i) = 1 := by
    ext i i'
    simp only [Matrix.one_apply, Subtype.ext_iff]
    exact h₂ i i'
  have h₆ := (Matrix.rank_mul_le_left (Matrix.of fun (i : s) j ↦ A i j)
    (Matrix.of fun j (i : s) ↦ B j i)).trans (Matrix.rank_le_card_width _)
  rwa [h₅, Matrix.rank_one, Fintype.card_coe, ← Nat.card_eq_fintype_card] at h₆

/-- A free sheaf of modules that is isomorphic to a free one of finite rank has finite rank,
provided that the ring of sections over some object has a homomorphism to a field. -/
theorem finite_of_free_iso {K : Type*} [Field K] {T : C} (f : R.obj.obj (op T) →+* K)
    {I I' : Type u} [Finite I']
    (e : (SheafOfModules.free I : SheafOfModules.{u} R) ≅ SheafOfModules.free I') : Finite I := by
  by_contra hI
  have : Infinite I := not_finite_iff_infinite.1 hI
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq I (Nat.card I' + 1)
  exact (Nat.lt_succ_self _).not_ge (hs ▸ card_le_of_free_iso f e s)

variable [HasBinaryProducts C] [∀ V, HasSheafify (J.over V) AddCommGrpCat.{u}]
  [∀ V, (J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The restriction of a free sheaf of modules is free. -/
noncomputable def overFreeIso (V : C) (I : Type u) :
    (SheafOfModules.free I : SheafOfModules.{u} R).over V ≅ SheafOfModules.free I :=
  (SheafOfModules.mapFreeIso (SheafOfModules.overFunctor R V) I
    (Iso.refl (SheafOfModules.unit _))).symm

end Free

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}}

section Site

/-- A section that vanishes on the members of an open cover is zero. -/
theorem eq_zero_of_opens {F : AdicSheaf ℓ X} {V : X.ProEt} (s : F.val.presheaf.obj (op V))
    {ι : Type*} (W : ι → V.left.Opens) (hW : ∀ v, ∃ i, v ∈ W i)
    (hs : ∀ i, F.val.presheaf.map (proEtOpenι V (W i)).op s = 0) : s = 0 := by
  let S : Sieve V :=
    { arrows := fun _ f ↦ F.val.presheaf.map f.op s = 0
      downward_closed := fun {_ _ f} hf g ↦ by
        rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, hf, map_zero] }
  exact F.isSheaf.isSeparated V S (mem_topology_of_opens W hW S hs) s 0 fun _ f hf ↦
    hf.trans (map_zero _).symm

end Site

section Zero

variable {F : AdicSheaf ℓ X}

instance (V : X.ProEtᵒᵖ) :
    (SheafOfModules.evaluation (coefficientSheaf ℓ X) V).Additive where
  map_add := rfl

/-- The zero sheaf has no nonzero sections. -/
theorem subsingleton_of_isZero (h : IsZero F) (V : X.ProEt) : Subsingleton (F.val.obj (op V)) :=
  ModuleCat.subsingleton_of_isZero
    (Functor.map_isZero (SheafOfModules.evaluation (coefficientSheaf ℓ X) (op V)) h)

/-- A sheaf that vanishes near each point is zero. -/
theorem isZero_of_forall_subsingleton (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
    ∀ V : X.ProEt, (V ⟶ Scheme.ProEt.mk U.ι) → Subsingleton (F.val.obj (op V))) : IsZero F := by
  refine (IsZero.iff_id_eq_zero _).2 ?_
  ext ⟨V⟩ s
  choose U hU h using fun v : V.left ↦ h (V.hom v)
  exact eq_zero_of_opens s (fun v ↦ V.hom ⁻¹ᵁ U v) (fun v ↦ ⟨v, hU v⟩) fun v ↦
    (h v _ (proEtOpenPreimageHom V (U v))).elim _ _

end Zero

section Constant

/-- The inverse image of a free sheaf is free. -/
noncomputable def pullbackFreeIso {Y : Scheme.{u}} (f : Y ⟶ X) (I : Type (u + 1)) :
    (AdicSheaf.pullback ℓ f).obj (SheafOfModules.free I) ≅ SheafOfModules.free I :=
  SheafOfModules.pullbackObjFreeIso (coefficientMap ℓ f) I

/-- The constant sheaf is free of rank one. -/
noncomputable def unitIsoFree :
    SheafOfModules.unit (coefficientSheaf ℓ X) ≅ SheafOfModules.free PUnit.{u + 2} :=
  (coproductUniqueIso fun _ : PUnit.{u + 2} ↦ SheafOfModules.unit (coefficientSheaf ℓ X)).symm

/-- A sheaf that is isomorphic to a free sheaf is locally free. -/
noncomputable def overPullbackIdIso {F : AdicSheaf ℓ X} {I : Type (u + 1)}
    (e : F ≅ SheafOfModules.free I) (V : X.ProEt) :
    ((AdicSheaf.pullback ℓ (𝟙 X)).obj F).over V ≅ SheafOfModules.free I :=
  (SheafOfModules.overFunctor _ V).mapIso
    ((AdicSheaf.pullback ℓ (𝟙 X)).mapIso e ≪≫ pullbackFreeIso (𝟙 X) I) ≪≫
      overFreeIso (R := coefficientSheaf ℓ X) V I

/-- The value of a section of the constant sheaf at a point. -/
noncomputable def coefficientEval (V : X.ProEt) (v : V.left) :
    (coefficientSheaf ℓ X).obj.obj (op V) →+* PadicAlgCl ℓ where
  toFun (g : ULift.{u + 1} (adicFunctions ℓ V.left)) := g.down.1 v
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- On a nonempty scheme, `0` and `1` are different functions. -/
theorem coefficientSheaf_nontrivial (V : X.ProEt) [Nonempty V.left] :
    Nontrivial ((coefficientSheaf ℓ X).obj.obj (op V)) :=
  (coefficientEval V (Classical.arbitrary _)).domain_nontrivial

/-- A sheaf isomorphic to the constant sheaf has nonzero sections over each nonempty object. -/
theorem nontrivial_of_iso_unit {F : AdicSheaf ℓ X} (e : F ≅ SheafOfModules.unit _) (V : X.ProEt)
    [Nonempty V.left] : Nontrivial (F.val.obj (op V)) :=
  (((SheafOfModules.evaluation _ (op V)).mapIso e).toLinearEquiv.toEquiv.nontrivial_congr).2
    (coefficientSheaf_nontrivial V)

/-- The constant sheaf on a nonempty scheme is not zero. -/
theorem not_isZero_unit [Nonempty X] : ¬ IsZero (SheafOfModules.unit (coefficientSheaf ℓ X)) :=
  fun h ↦ by
    have : Nonempty (Scheme.ProEt.mk (𝟙 X)).left := ‹Nonempty X›
    have := coefficientSheaf_nontrivial (ℓ := ℓ) (Scheme.ProEt.mk (𝟙 X))
    exact not_subsingleton_iff_nontrivial.2 this (subsingleton_of_isZero h _)

variable (ℓ) in
include ℓ in
/-- A family of objects that covers a nonempty scheme has a nonempty member. -/
theorem exists_nonempty_of_coversTop [Nonempty X] {J : Type*} {V : J → X.ProEt}
    (hV : (Scheme.ProEt.topology X).CoversTop V) : ∃ j, Nonempty (V j).left := by
  by_contra! h
  let F : AdicSheaf ℓ X := SheafOfModules.unit _
  have h₁ : (1 : ULift.{u + 1} (adicFunctions ℓ X)) = 0 :=
    F.isSheaf.isSeparated (Scheme.ProEt.mk (𝟙 X)) _ (hV _) (1 : ULift.{u + 1} (adicFunctions ℓ X))
      (0 : ULift.{u + 1} (adicFunctions ℓ X)) fun W f ⟨j, ⟨g⟩⟩ ↦ by
        have := h j
        have : IsEmpty W.left := Function.isEmpty g.left
        exact ULift.down_injective (Subtype.ext (ContinuousMap.ext fun w ↦ isEmptyElim w))
  exact one_ne_zero (α := PadicAlgCl ℓ)
    (congrArg (fun g : ULift.{u + 1} (adicFunctions ℓ X) ↦ g.down.1 (Classical.arbitrary X)) h₁)

end Constant

section Complex

open DerivedCategory

/-- The cohomology of the complex that consists of one sheaf. -/
noncomputable def homologySingleIso (F : AdicSheaf ℓ X) (n : ℤ) :
    (Plus.homologyFunctor _ n).obj ((Plus.singleFunctor _ n).obj F) ≅ F :=
  (singleFunctorCompHomologyFunctorIso _ n).app F

/-- A sheaf placed in degree `n` has no cohomology in other degrees. -/
theorem isZero_homology_single (F : AdicSheaf ℓ X) {n i : ℤ} (h : i ≠ n) :
    IsZero ((Plus.homologyFunctor _ i).obj ((Plus.singleFunctor _ n).obj F)) :=
  h.lt_or_gt.elim (fun h ↦ Plus.isZero_homology_of_isGE _ n i h)
    fun h ↦ Plus.isZero_homology_of_isLE _ n i h

/-- The cohomology sheaf of the shifted constant sheaf. -/
noncomputable def homologyConstantIso (n : ℤ) : (Plus.homologyFunctor _ (-n)).obj
    ((AdicComplex.constant ℓ X)⟦n⟧) ≅ SheafOfModules.unit (coefficientSheaf ℓ X) :=
  homologyShiftIso _ n (-n) 0 (by lia) ≪≫ homologySingleIso _ 0

/-- A free sheaf of positive rank on a nonempty scheme, placed in one degree, is not zero. -/
theorem not_isZero_free [Nonempty X] {I : Type (u + 1)} [Nonempty I] (n : ℤ) :
    ¬ IsZero ((Plus.singleFunctor (AdicSheaf ℓ X) n).obj (SheafOfModules.free I)) := fun h ↦ by
  have h₁ : IsZero (SheafOfModules.free I : AdicSheaf ℓ X) :=
    (Functor.map_isZero (Plus.homologyFunctor _ n) h).of_iso (homologySingleIso _ n).symm
  refine not_isZero_unit (ℓ := ℓ) (X := X) ((IsZero.iff_id_eq_zero _).2 ?_)
  have h₂ : SheafOfModules.ιFree (Classical.arbitrary I) ≫ Sigma.desc (fun _ ↦ 𝟙 _) =
      𝟙 (SheafOfModules.unit (coefficientSheaf ℓ X)) := Sigma.ι_desc _ _
  exact h₂.symm.trans ((congrArg (· ≫ _) (h₁.eq_of_tgt _ 0)).trans zero_comp)

/-- The shifts of the constant sheaf on a nonempty scheme are not zero. -/
theorem not_isZero_constant_shift [Nonempty X] (n : ℤ) :
    ¬ IsZero ((AdicComplex.constant ℓ X)⟦n⟧) := fun h ↦
  not_isZero_unit ((Functor.map_isZero (Plus.homologyFunctor _ (-n)) h).of_iso
    (homologyConstantIso (ℓ := ℓ) n).symm)

end Complex

/-- The dimension of a nonempty space is not negative. -/
theorem topologicalKrullDim_nonneg {S : Type*} [TopologicalSpace S] [Nonempty S] :
    0 ≤ topologicalKrullDim S := by
  have : Nonempty (TopologicalSpace.IrreducibleCloseds S) :=
    ⟨⟨_, (isIrreducible_singleton (x := Classical.arbitrary S)).closure, isClosed_closure⟩⟩
  exact Order.krullDim_nonneg

/-- The empty space has dimension `⊥`. -/
theorem topologicalKrullDim_of_isEmpty {S : Type*} [TopologicalSpace S] [IsEmpty S] :
    topologicalKrullDim S = ⊥ := by
  have : IsEmpty (TopologicalSpace.IrreducibleCloseds S) :=
    ⟨fun Z ↦ isEmptyElim Z.isIrreducible.nonempty.some⟩
  exact Order.krullDim_eq_bot

end ComparisonTheorems.GeometricCanonicalBasis
