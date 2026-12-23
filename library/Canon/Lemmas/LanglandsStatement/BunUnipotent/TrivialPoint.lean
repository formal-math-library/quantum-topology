import Canon.ClassicalLanglands.BunBorel
import Canon.Lemmas.ClassicalLanglands.BunBorel.MultiplicativeGroup

/-!
# Trivial bundles of the multiplicative group with their induced bundles

For the multiplicative group `G = B = T` the trivial bundles induce one another, and left
multiplication by a point of the group is an automorphism of each trivial bundle.
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open scoped MonObj

namespace AlgebraicGeometry.SchemeTorsor

universe u

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
  {Y : Over S}

/-- Left multiplication by a point `b : Y → G` on the trivial torsor. -/
def trivialLeftMul (b : Y ⟶ G) :
    MapOver (𝟙 Y) (SchemeTorsor.trivial G Y) (SchemeTorsor.trivial G Y) :=
  MapOver.ofIso (SchemeTorsor.isoMk
    ({hom := lift (fst Y G) ((fst Y G ≫ b) * snd Y G)
      inv := lift (fst Y G) ((fst Y G ≫ b⁻¹) * snd Y G)
      hom_inv_id := by
        apply CartesianMonoidalCategory.hom_ext <;>
          simp [MonObj.comp_mul, GrpObj.comp_inv, ← mul_assoc]
      inv_hom_id := by
        apply CartesianMonoidalCategory.hom_ext <;>
          simp [MonObj.comp_mul, GrpObj.comp_inv, ← mul_assoc] } :
      Y ⊗ G ≅ Y ⊗ G)
    (lift_fst _ _) (by
      show lift (fst (Y ⊗ G) _ ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _) ≫
          lift (fst Y G) ((fst Y G ≫ b) * snd Y G) =
        lift (fst (Y ⊗ G) G ≫ lift (fst Y G) ((fst Y G ≫ b) * snd Y G)) (snd _ _) ≫
          lift (fst (Y ⊗ G) _ ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _)
      apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_mul, mul_assoc]))

theorem trivialLeftMul_hom (b : Y ⟶ G) :
    (trivialLeftMul b).hom = lift (fst Y G) ((fst Y G ≫ b) * snd Y G) :=
  rfl

end AlgebraicGeometry.SchemeTorsor

namespace ClassicalLanglands.MultiplicativeGroup

open AddMonoidAlgebra WithConv

variable (k : Type) [Field k] [IsAlgClosed k]

instance finiteType_borel : Algebra.FiniteType k (AddMonoidAlgebra k ℤ ⧸ (borelTorus k).borel) :=
  inferInstance

instance lfp_borelGroup : LocallyOfFinitePresentation (borelTorus k).borelGroup.hom :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr
    (RingHom.finitePresentation_algebraMap.mpr
      ((Algebra.FinitePresentation.of_finiteType).mp inferInstance))

instance lfp_torusGroup : LocallyOfFinitePresentation (borelTorus k).torusGroup.hom :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr
    (RingHom.finitePresentation_algebraMap.mpr
      ((Algebra.FinitePresentation.of_finiteType).mp inferInstance))

instance lfp_ambientGroup : LocallyOfFinitePresentation (borelTorus k).ambientGroup.hom :=
  lfp_torusGroup k

/-- The identification `B → T`. -/
def borelToTorus : (borelTorus k).borelGroup ⟶ (borelTorus k).torusGroup :=
  (borelTorus k).borelInclusion

omit [IsAlgClosed k] in
theorem isMonHom_asOver_specMap {A B : Type} [CommRing A] [CommRing B] [Bialgebra k A]
    [Bialgebra k B] (f : A →ₐc[k] B) :
    IsMonHom ((Spec.map (CommRingCat.ofHom (f : A →ₐ[k] B).toRingHom)).asOver
      (Spec (CommRingCat.of k)) :
        (Spec (CommRingCat.of B)).asOver (Spec (CommRingCat.of k)) ⟶
          (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of k))) :=
  ((bialgSpec (CommRingCat.of k)).map (CommBialgCat.ofHom f).op).isMonHom_hom

theorem isMonHom_borelInclusion : IsMonHom (borelTorus k).borelInclusion :=
  isMonHom_asOver_specMap k (A := AddMonoidAlgebra k ℤ)
    (B := AddMonoidAlgebra k ℤ ⧸ (borelTorus k).borel)
    (Bialgebra.Quotient.mkBialgHom (borelTorus k).borel)

theorem torusInclusion_borelToTorus :
    (borelTorus k).torusInclusion ≫ borelToTorus k = 𝟙 _ := by
  refine Over.OverMorphism.ext ((Spec.map_comp _ _).symm.trans ?_)
  exact (congrArg (fun f : AddMonoidAlgebra k ℤ →+* AddMonoidAlgebra k ℤ =>
    Spec.map (CommRingCat.ofHom f)) (RingHom.ext fun _ => rfl :
      _ = RingHom.id (AddMonoidAlgebra k ℤ))).trans (Spec.map_id _)

theorem radicalInclusion_borelToTorus :
    (borelTorus k).radicalInclusion ≫ borelToTorus k = 1 := by
  have h : ((Ideal.Quotient.mkₐ k (borelTorus k).radical) :
      AddMonoidAlgebra k ℤ →ₐ[k] _) =
      (1 : WithConv (AddMonoidAlgebra k ℤ →ₐ[k]
        AddMonoidAlgebra k ℤ ⧸ (borelTorus k).radical)).ofConv := by
    refine AlgHom.ext fun c => ?_
    rw [AlgHom.convOne_def]
    refine Ideal.Quotient.eq.mpr ?_
    simp [borelTorus, RingHom.mem_ker]
  refine (Over.OverMorphism.ext ((Spec.map_comp _ _).symm.trans ?_)).trans
    (map_one (AlgebraicGeometry.Spec.mapMulEquiv (R := k) (S := AddMonoidAlgebra k ℤ)
      (T := AddMonoidAlgebra k ℤ ⧸ (borelTorus k).radical)))
  exact congrArg (fun f : AddMonoidAlgebra k ℤ →ₐ[k] _ =>
    Spec.map (CommRingCat.ofHom f.toRingHom)) h

variable {Y Y' : Over (Spec (CommRingCat.of k))} (q : Y' ⟶ Y)

/-- The map `(y, b) ↦ (q y, b)` from the trivial `B`-torsor. -/
def trivialToTrivial : (SchemeTorsor.trivial (borelTorus k).borelGroup Y').tot ⟶
    (SchemeTorsor.trivial (borelTorus k).torusGroup Y).tot :=
  lift (fst Y' _ ≫ q) (snd Y' _ ≫ borelToTorus k)

theorem inducesTorusTorsor : HopfAlgebra.BorelTorus.InducesTorusTorsor q
    (SchemeTorsor.trivial (borelTorus k).borelGroup Y')
    (SchemeTorsor.trivial (borelTorus k).torusGroup Y) (trivialToTrivial k q) := by
  have : IsMonHom (borelToTorus k) := isMonHom_borelInclusion k
  have h1 : lift (fst (Y' ⊗ (borelTorus k).borelGroup) (borelTorus k).torusGroup) (snd _ _ ≫
      (borelTorus k).torusInclusion) ≫
      lift (fst (Y' ⊗ (borelTorus k).borelGroup) (borelTorus k).borelGroup ≫ fst _ _)
          ((fst _ _ ≫ snd _ _) * snd _ _) ≫
        lift (fst Y' (borelTorus k).borelGroup ≫ q) (snd Y' (borelTorus k).borelGroup ≫
            borelToTorus k) =
      lift (fst (Y' ⊗ (borelTorus k).borelGroup) (borelTorus k).torusGroup ≫ lift (fst Y' _ ≫
          q) (snd Y' _ ≫ borelToTorus k)) (snd _ _) ≫
        lift (fst (Y ⊗ (borelTorus k).torusGroup) _ ≫ fst _ _) ((fst _ _ ≫
            snd _ _) * snd _ _) := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [MonObj.comp_mul, MonObj.mul_comp, torusInclusion_borelToTorus]
  have h2 : lift (fst (Y' ⊗ (borelTorus k).borelGroup) (borelTorus k).radicalGroup)
      (snd _ _ ≫ (borelTorus k).radicalInclusion) ≫
      lift (fst (Y' ⊗ (borelTorus k).borelGroup) (borelTorus k).borelGroup ≫ fst _ _)
          ((fst _ _ ≫ snd _ _) * snd _ _) ≫
        lift (fst Y' (borelTorus k).borelGroup ≫ q) (snd Y' (borelTorus k).borelGroup ≫
            borelToTorus k) =
      fst (Y' ⊗ (borelTorus k).borelGroup) (borelTorus k).radicalGroup ≫
        lift (fst Y' _ ≫ q) (snd Y' _ ≫ borelToTorus k) := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [MonObj.comp_mul, MonObj.mul_comp, radicalInclusion_borelToTorus]
  exact ⟨lift_fst _ _, h1, h2⟩

/-- The map `(y, b) ↦ (q y, b)` to the trivial `G`-torsor. -/
def trivialToGroup : (SchemeTorsor.trivial (borelTorus k).borelGroup Y').tot ⟶
    (SchemeTorsor.trivial (borelTorus k).ambientGroup Y).tot :=
  lift (fst Y' _ ≫ q) (snd Y' _ ≫ (borelTorus k).borelInclusion)

theorem inducesGroupTorsor : HopfAlgebra.BorelTorus.InducesGroupTorsor q
    (SchemeTorsor.trivial (borelTorus k).borelGroup Y')
    (SchemeTorsor.trivial (borelTorus k).ambientGroup Y) (trivialToGroup k q) := by
  have := isMonHom_borelInclusion k
  refine ⟨lift_fst _ _, ?_⟩
  show lift (fst (Y' ⊗ (borelTorus k).borelGroup) _ ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _) ≫
      lift (fst Y' _ ≫ q) (snd Y' _ ≫ (borelTorus k).borelInclusion) =
    lift (fst (Y' ⊗ (borelTorus k).borelGroup) (borelTorus k).borelGroup ≫
        lift (fst Y' _ ≫ q) (snd Y' _ ≫ (borelTorus k).borelInclusion))
      (snd _ _ ≫ (borelTorus k).borelInclusion) ≫
      lift (fst (Y ⊗ (borelTorus k).ambientGroup) _ ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _)
  apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_mul, MonObj.mul_comp]

/-- The point `2` of the multiplicative group. -/
def two [CharZero k] : (Spec (CommRingCat.of k)).asOver (Spec (CommRingCat.of k)) ⟶
    (borelTorus k).torusGroup :=
  AlgebraicGeometry.Spec.mapMulEquiv (toConv (AddMonoidAlgebra.lift k k ℤ
    ((Units.coeHom k).comp (zpowersHom kˣ (Units.mk0 (2 : k) two_ne_zero)))))

theorem two_ne_one [CharZero k] : two k ≠ 1 := by
  intro h
  rw [two, ← map_one (AlgebraicGeometry.Spec.mapMulEquiv (R := k) (S := AddMonoidAlgebra k ℤ)
    (T := k))] at h
  have h1 := congrArg (fun g : WithConv (AddMonoidAlgebra k ℤ →ₐ[k] k) => g.ofConv (single 1 1))
    (AlgebraicGeometry.Spec.mapMulEquiv.injective h)
  rw [AddMonoidAlgebra.lift_single] at h1
  simp [AlgHom.convOne_def] at h1

end ClassicalLanglands.MultiplicativeGroup

end
