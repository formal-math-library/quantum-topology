import Canon.Lemmas.ClassicalLanglands.BunUnipotent.BorelPoints
import Mathlib.Algebra.DualNumber

/-!
# Maps of torsors that are equivariant for the torus and not invariant under the radical

Over the dual numbers a point of the torus can vary along the unipotent radical. So a map from a
`B`-torsor to a `T`-torsor that is equivariant for the torus does not always exhibit the induced
torsor: it must also be invariant under the radical.

## Main results

* `FurtherNotions.BorelBundle.exists_torus_equivariant_not_inducesTorusTorsor`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
open scoped MonObj TensorProduct

namespace FurtherNotions.BorelBundle

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X}

section Twist

variable [Flat P.borelGroup.hom] [LocallyOfFinitePresentation P.borelGroup.hom]
  [Flat P.torusGroup.hom] [LocallyOfFinitePresentation P.torusGroup.hom]
  (π : P.borelGroup ⟶ P.torusGroup) [IsMonHom π]

/-- A map `Y × B → T` that is not constant on the radical twists the projection `B → T` to a map of
trivial torsors that is equivariant for the torus and not invariant under the radical. -/
theorem exists_torus_equivariant (hT : P.torusInclusion ≫ π = 𝟙 _)
    (hN : P.radicalInclusion ≫ π = 1) {Y : Over (Spec (CommRingCat.of k))}
    (w : Y ⊗ P.borelGroup ⟶ P.torusGroup)
    (hw : lift (fst Y P.radicalGroup) (snd Y P.radicalGroup ≫ P.radicalInclusion) ≫ w ≠
      lift (fst Y P.radicalGroup) 1 ≫ w) :
    ∃ h : (SchemeTorsor.trivial P.borelGroup Y).tot ⟶ (SchemeTorsor.trivial P.torusGroup Y).tot,
      h ≫ (SchemeTorsor.trivial P.torusGroup Y).proj =
        (SchemeTorsor.trivial P.borelGroup Y).proj ≫ 𝟙 Y ∧
      lift (fst _ P.torusGroup) (snd _ P.torusGroup ≫ P.torusInclusion) ≫
          (SchemeTorsor.trivial P.borelGroup Y).act ≫ h =
        lift (fst _ P.torusGroup ≫ h) (snd _ P.torusGroup) ≫
          (SchemeTorsor.trivial P.torusGroup Y).act ∧
      ¬ BorelTorus.InducesTorusTorsor (𝟙 Y) (SchemeTorsor.trivial P.borelGroup Y)
        (SchemeTorsor.trivial P.torusGroup Y) h := by
  let h : Y ⊗ P.borelGroup ⟶ Y ⊗ P.torusGroup := lift (fst Y P.borelGroup)
    ((lift (fst Y P.borelGroup)
      (snd Y P.borelGroup * (snd Y P.borelGroup ≫ π ≫ P.torusInclusion)⁻¹) ≫ w) *
        (snd Y P.borelGroup ≫ π))
  have hh : ∀ {S : Over (Spec (CommRingCat.of k))} (y : S ⟶ Y) (b : S ⟶ P.borelGroup),
      lift y b ≫ h =
        lift y ((lift y (b * (b ≫ π ≫ P.torusInclusion)⁻¹) ≫ w) * (b ≫ π)) := fun y b => by
    simp [h, MonObj.comp_mul, GrpObj.comp_inv, comp_lift_assoc]
  refine ⟨h, (lift_fst _ _).trans (Category.comp_id _).symm, ?_, fun hi => hw ?_⟩
  · change lift (fst (Y ⊗ P.borelGroup) P.torusGroup) (snd _ _ ≫ P.torusInclusion) ≫
        lift (fst (Y ⊗ P.borelGroup) _ ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _) ≫ h =
      lift (fst (Y ⊗ P.borelGroup) P.torusGroup ≫ h) (snd _ _) ≫
        lift (fst (Y ⊗ P.torusGroup) _ ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _)
    have h1 : fst (Y ⊗ P.borelGroup) P.torusGroup ≫ h =
        lift (fst _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _) ≫ h := by
      rw [← comp_lift, lift_fst_snd, Category.comp_id]
    rw [comp_lift_assoc, hh, h1, hh]
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [MonObj.comp_mul, MonObj.mul_comp, reassoc_of% hT, hT, mul_assoc]
  · have hr : lift (fst (Y ⊗ P.borelGroup) P.radicalGroup) (snd _ _ ≫ P.radicalInclusion) ≫
        lift (fst (Y ⊗ P.borelGroup) _ ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _) ≫ h =
      fst (Y ⊗ P.borelGroup) P.radicalGroup ≫ h := hi.radical_invariant
    have h2 : lift (fst Y P.radicalGroup) (snd Y P.radicalGroup ≫ P.radicalInclusion) ≫ h =
        lift (fst Y P.radicalGroup) 1 ≫ h := by
      have h3 := lift (lift (fst Y P.radicalGroup) 1) (snd Y P.radicalGroup) ≫= hr
      rw [lift_fst_assoc, comp_lift_assoc, comp_lift_assoc] at h3
      simpa only [lift_fst_assoc, lift_fst, lift_snd, MonObj.comp_mul, lift_snd_assoc, one_mul]
        using h3
    have h4 := h2 =≫ snd Y P.torusGroup
    rw [hh, hh, lift_snd, lift_snd] at h4
    simpa [reassoc_of% hN, hN, MonObj.one_comp] using h4

end Twist

omit [IsAlgClosed k] [Module.Free ℤ X] [Module.Finite ℤ X] in
/-- An element of square zero gives infinitesimal points of a torus. -/
theorem exists_character_of_sq_eq_zero {A : Type*} [CommRing A] [Algebra k A] (a : X →+ k) {z : A}
    (hz : z * z = 0) : ∃ χ : Multiplicative X →* A, ∀ x, χ x = 1 + a x.toAdd • z :=
  ⟨{toFun x := 1 + a x.toAdd • z
    map_one' := by simp
    map_mul' x y := by
      rw [toAdd_mul, map_add, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_add]
      linear_combination -(algebraMap k A (a x.toAdd) * algebraMap k A (a y.toAdd)) * hz},
    fun _ => rfl⟩

omit [IsAlgClosed k] in
/-- The product of spectra is functorial in the second factor. -/
theorem specTensorHom_comp_lift {D A B : Type u} [CommRing D] [Algebra k D] [CommRing A]
    [Algebra k A] [CommRing B] [Algebra k B] (v : A →ₐ[k] B) :
    (specTensorIso D B).hom ≫ lift (fst _ _) (snd _ _ ≫ algHomEquivSpec v) =
      algHomEquivSpec (T := D ⊗[k] B) (Algebra.TensorProduct.map (AlgHom.id k D) v) ≫
        (specTensorIso D A).hom := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, Category.assoc, lift_fst, specTensorIso_hom_fst, specTensorIso_hom_fst,
      ← algHomEquivSpec_comp]
    exact congrArg algHomEquivSpec (AlgHom.ext fun d => by simp)
  · rw [Category.assoc, Category.assoc, lift_snd, specTensorIso_hom_snd_assoc,
      specTensorIso_hom_snd, ← algHomEquivSpec_comp, ← algHomEquivSpec_comp]
    exact congrArg algHomEquivSpec (AlgHom.ext fun d => by simp)

/-- Over the dual numbers the torus has points that vary along the radical. -/
theorem exists_infinitesimal [Nontrivial X] (hN : P.radicalInclusion ≠ 1) :
    ∃ w : (Spec (.of (DualNumber k))).asOver (Spec (.of k)) ⊗ P.borelGroup ⟶ P.torusGroup,
      lift (fst _ P.radicalGroup) (snd _ P.radicalGroup ≫ P.radicalInclusion) ≫ w ≠
        lift (fst _ P.radicalGroup) 1 ≫ w := by
  let ν : H ⧸ P.borel →ₐ[k] H ⧸ P.radical := Ideal.Quotient.factorₐ k P.isUnipotentRadical.1.1
  let ε : H ⧸ P.borel →ₐ[k] H ⧸ P.radical := (1 : WithConv (H ⧸ P.borel →ₐ[k] H ⧸ P.radical)).ofConv
  obtain ⟨f, hf⟩ : ∃ f : H ⧸ P.borel, ν f ≠ ε f := by
    by_contra! hc
    exact hN ((congrArg algHomEquivSpec (AlgHom.ext hc)).trans algHomEquivSpec_one)
  obtain ⟨a, x, hx⟩ : ∃ (a : X →+ k) (x : X), a x ≠ 0 := by
    let b := Module.Free.chooseBasis ℤ X
    obtain ⟨i⟩ := b.index_nonempty
    exact ⟨(Int.castAddHom k).comp (b.coord i).toAddMonoidHom, b i, by simp⟩
  obtain ⟨χ, hχ⟩ := exists_character_of_sq_eq_zero a
    (z := (DualNumber.eps ⊗ₜ f : DualNumber k ⊗[k] (H ⧸ P.borel)))
    (by rw [Algebra.TensorProduct.tmul_mul_tmul, DualNumber.eps_mul_eps, TensorProduct.zero_tmul])
  refine ⟨(specTensorIso (DualNumber k) (H ⧸ P.borel)).inv ≫
    algHomEquivSpec (AddMonoidAlgebra.lift k _ X χ), fun h => hf ?_⟩
  have h0 : (1 : (Spec (.of (DualNumber k))).asOver (Spec (.of k)) ⊗ P.radicalGroup ⟶
      P.borelGroup) = snd _ _ ≫ algHomEquivSpec ε := by
    rw [algHomEquivSpec_one, MonObj.comp_one]
  rw [h0] at h
  have h1 := (specTensorIso (DualNumber k) (H ⧸ P.radical)).hom ≫= h
  change _ ≫ lift (fst _ _) (snd _ _ ≫ algHomEquivSpec ν) ≫ _ = _ at h1
  rw [reassoc_of% specTensorHom_comp_lift ν, reassoc_of% specTensorHom_comp_lift ε,
    Iso.hom_inv_id_assoc, ← algHomEquivSpec_comp, ← algHomEquivSpec_comp] at h1
  have h2 := DFunLike.congr_fun (algHomEquivSpec.injective h1) (AddMonoidAlgebra.single x 1)
  simp only [AlgHom.comp_apply, AddMonoidAlgebra.lift_single, hχ, one_smul, map_add, map_one,
    map_smul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply] at h2
  have h3 := congrArg (TensorProduct.lid k _ ∘ (TrivSqZeroExt.sndHom k k).rTensor _)
    (smul_right_injective _ hx (add_left_cancel h2))
  simpa using h3

/-- Over the dual numbers there is a map from the trivial `B`-torsor to the trivial `T`-torsor that
lies over the base and is equivariant for the torus, and does not exhibit the induced torsor. -/
theorem exists_torus_equivariant_not_inducesTorusTorsor [Nontrivial X]
    [Flat P.borelGroup.hom] [LocallyOfFinitePresentation P.borelGroup.hom]
    [Flat P.torusGroup.hom] [LocallyOfFinitePresentation P.torusGroup.hom]
    (π : P.borelGroup ⟶ P.torusGroup) [IsMonHom π] (hT : P.torusInclusion ≫ π = 𝟙 _)
    (hN : P.radicalInclusion ≫ π = 1) (hne : P.radicalInclusion ≠ 1) :
    let Y := (Spec (.of (DualNumber k))).asOver (Spec (.of k))
    ∃ h : (SchemeTorsor.trivial P.borelGroup Y).tot ⟶ (SchemeTorsor.trivial P.torusGroup Y).tot,
      h ≫ (SchemeTorsor.trivial P.torusGroup Y).proj =
        (SchemeTorsor.trivial P.borelGroup Y).proj ≫ 𝟙 Y ∧
      lift (fst _ P.torusGroup) (snd _ P.torusGroup ≫ P.torusInclusion) ≫
          (SchemeTorsor.trivial P.borelGroup Y).act ≫ h =
        lift (fst _ P.torusGroup ≫ h) (snd _ P.torusGroup) ≫
          (SchemeTorsor.trivial P.torusGroup Y).act ∧
      ¬ BorelTorus.InducesTorusTorsor (𝟙 Y) (SchemeTorsor.trivial P.borelGroup Y)
        (SchemeTorsor.trivial P.torusGroup Y) h :=
  let ⟨w, hw⟩ := exists_infinitesimal hne
  exists_torus_equivariant π hT hN w hw

end FurtherNotions.BorelBundle
