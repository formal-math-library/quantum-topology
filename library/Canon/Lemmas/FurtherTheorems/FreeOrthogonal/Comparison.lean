import Canon.Lemmas.FurtherTheorems.FreeOrthogonal.Cast
import Canon.Lemmas.QuantumGroup.CompactMatrix.Transfer

/-!
# Corepresentations of a compact matrix quantum group and of its comultiplication

The finite-dimensional unitary corepresentations of a compact matrix quantum group `G` are those of
its comultiplication, with the same intertwiners and tensor products.  So monoidal equivalence of
compact matrix quantum groups is monoidal equivalence of their comultiplications, a transitive
relation.

## Main definitions

* `FurtherTheorems.CompactQuantumGroup.fdCorepOf G`: the comparison functor from `UnitaryCorep G`.
* `FurtherTheorems.CompactQuantumGroup.unitaryCorepOf G`: the comparison functor to `UnitaryCorep G`.

## Main results

* `FurtherTheorems.CompactQuantumGroup.IsMonoidallyEquivalent.trans`
* `FurtherTheorems.CompactQuantumGroup.IsMonoidallyEquivalent.of_matrix`
-/

noncomputable section

open CategoryTheory MonoidalCategory Matrix TensorCat CompactMatrixQuantumGroup

universe u v w

namespace FurtherTheorems.CompactQuantumGroup

/-- Composites of unitary monoidal functors are unitary. -/
theorem isUnitaryMonoidalFunctor_comp {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [Preadditive C] [Preadditive D] [Preadditive E] [Linear ℂ C] [Linear ℂ D] [Linear ℂ E]
    [DaggerCategory C] [DaggerCategory D] [DaggerCategory E] [MonoidalCategory C]
    [MonoidalCategory D] [MonoidalCategory E] {F : C ⥤ D} {F' : D ⥤ E} [F.Monoidal] [F'.Monoidal]
    (h : IsUnitaryMonoidalFunctor F) (h' : IsUnitaryMonoidalFunctor F') :
    IsUnitaryMonoidalFunctor (F ⋙ F') :=
  ⟨fun X Y f => by rw [Functor.comp_map, h.1, h'.1, Functor.comp_map],
    fun X Y => by rw [Functor.LaxMonoidal.comp_μ, Functor.OplaxMonoidal.comp_δ,
      DaggerCategory.dagger_comp, ← h'.1, h.2.1, h'.2.1],
    by rw [Functor.LaxMonoidal.comp_ε, Functor.OplaxMonoidal.comp_η,
      DaggerCategory.dagger_comp, ← h'.1, h.2.2, h'.2.2]⟩

section Trans

variable {A : Type u} [CStarAlgebra A] {B : Type v} [CStarAlgebra B] {C : Type w} [CStarAlgebra C]
  {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A} {Δ' : B →⋆ₐ[ℂ] CStarMinTensor B B}
  {Δ'' : C →⋆ₐ[ℂ] CStarMinTensor C C}

/-- Monoidal equivalence composes. -/
theorem IsMonoidallyEquivalent.trans (h : IsMonoidallyEquivalent Δ Δ')
    (h' : IsMonoidallyEquivalent Δ' Δ'') : IsMonoidallyEquivalent Δ Δ'' := by
  obtain ⟨F, _, _, _, _, hF⟩ := h
  obtain ⟨F', _, _, _, _, hF'⟩ := h'
  exact ⟨F ⋙ F', inferInstance, inferInstance, inferInstance, inferInstance,
    isUnitaryMonoidalFunctor_comp hF hF'⟩

end Trans

variable {n m : ℕ} (G : CompactMatrixQuantumGroup.{u} n)

/-- Corepresentations of a compact matrix quantum group are corepresentations of its
comultiplication. -/
def fdCorepOf : UnitaryCorep G ⥤ FdCorep G.comul where
  obj V := ⟨V.dim, V.mat, V.mat_mem_unitary, V.comul_mat⟩
  map f := ⟨f.1, f.2⟩

/-- Corepresentations of the comultiplication of a compact matrix quantum group are
corepresentations of the quantum group. -/
def unitaryCorepOf : FdCorep G.comul ⥤ UnitaryCorep G where
  obj V := ⟨V.dim, V.mat, V.isUnitaryCorepMatrix.1, V.isUnitaryCorepMatrix.2⟩
  map f := ⟨f.1, f.2⟩

/-- The comparison functor to the corepresentations of the comultiplication is monoidal. -/
instance : (fdCorepOf G).Monoidal :=
  (FdCorep.coreMonoidalOfCast (fdCorepOf G) (FdCorep.castIso rfl rfl)
    (fun _ _ => FdCorep.castIso rfl rfl) ⟨rfl, rfl⟩ (fun _ _ => ⟨rfl, rfl⟩)
    (fun _ _ => Subtype.ext (castMat_mul_eq_mul_castMat rfl rfl _ _ rfl))
    (fun _ _ => Subtype.ext (castMat_mul_eq_mul_castMat rfl rfl _ _ rfl))
    (fun X Y Z => ⟨mul_assoc X.dim Y.dim Z.dim, rfl⟩) (fun X => ⟨one_mul X.dim, rfl⟩)
    (fun X => ⟨mul_one X.dim, rfl⟩)).toMonoidal

instance : (fdCorepOf G).Additive := ⟨rfl⟩

instance : (fdCorepOf G).Linear ℂ := ⟨fun _ _ => rfl⟩

instance : (fdCorepOf G).IsEquivalence where
  faithful := ⟨fun h => Subtype.ext (congrArg Subtype.val h)⟩
  full := ⟨fun f => ⟨⟨f.1, f.2⟩, rfl⟩⟩
  essSurj := ⟨fun V => ⟨(unitaryCorepOf G).obj V, ⟨Iso.refl V⟩⟩⟩

/-- The comparison functor to the corepresentations of the comultiplication is unitary. -/
theorem isUnitaryMonoidalFunctor_fdCorepOf : IsUnitaryMonoidalFunctor (fdCorepOf G) :=
  ⟨fun _ _ _ => rfl, fun _ _ => Subtype.ext (conjTranspose_castMat rfl),
    Subtype.ext (conjTranspose_castMat rfl)⟩

/-- The comparison functor from the corepresentations of the comultiplication is monoidal. -/
instance : (unitaryCorepOf G).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := UnitaryCorep.castIso rfl rfl
      μIso := fun _ _ => UnitaryCorep.castIso rfl rfl
      μIso_hom_natural_left := fun _ _ =>
        UnitaryCorep.hom_ext (castMat_mul_eq_mul_castMat rfl rfl _ _ rfl)
      μIso_hom_natural_right := fun _ _ =>
        UnitaryCorep.hom_ext (castMat_mul_eq_mul_castMat rfl rfl _ _ rfl)
      associativity := fun X Y Z => UnitaryCorep.IsCastHom.unique
        ((isCastHom_whiskerRight _ ⟨rfl, rfl⟩).comp (.comp ⟨rfl, rfl⟩
          ⟨mul_assoc X.dim Y.dim Z.dim, rfl⟩))
        ((UnitaryCorep.isCastHom_associator _ _ _).comp
          ((isCastHom_whiskerLeft _ ⟨rfl, rfl⟩).comp ⟨rfl, rfl⟩))
      left_unitality := fun X => UnitaryCorep.IsCastHom.unique (isCastHom_leftUnitor _)
        ((isCastHom_whiskerRight _ ⟨rfl, rfl⟩).comp (.comp ⟨rfl, rfl⟩ ⟨one_mul X.dim, rfl⟩))
      right_unitality := fun X => UnitaryCorep.IsCastHom.unique (isCastHom_rightUnitor _)
        ((isCastHom_whiskerLeft _ ⟨rfl, rfl⟩).comp (.comp ⟨rfl, rfl⟩ ⟨mul_one X.dim, rfl⟩)) }

instance : (unitaryCorepOf G).Additive := ⟨rfl⟩

instance : (unitaryCorepOf G).Linear ℂ := ⟨fun _ _ => rfl⟩

instance : (unitaryCorepOf G).IsEquivalence where
  faithful := ⟨fun h => Subtype.ext (congrArg Subtype.val h)⟩
  full := ⟨fun f => ⟨⟨f.1, f.2⟩, rfl⟩⟩
  essSurj := ⟨fun V => ⟨(fdCorepOf G).obj V, ⟨Iso.refl V⟩⟩⟩

/-- The comparison functor from the corepresentations of the comultiplication is unitary. -/
theorem isUnitaryMonoidalFunctor_unitaryCorepOf : IsUnitaryMonoidalFunctor (unitaryCorepOf G) :=
  ⟨fun _ _ _ => rfl, fun _ _ => UnitaryCorep.hom_ext (conjTranspose_castMat rfl),
    UnitaryCorep.hom_ext (conjTranspose_castMat rfl)⟩

variable {G} {A : Type v} [CStarAlgebra A] {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A}

/-- A monoidal equivalence with the comultiplication of a compact matrix quantum group, as a functor
to its corepresentations. -/
theorem IsMonoidallyEquivalent.exists_functor (h : IsMonoidallyEquivalent Δ G.comul) :
    ∃ (F : FdCorep Δ ⥤ UnitaryCorep G) (_ : F.Monoidal) (_ : F.Additive),
      F.Linear ℂ ∧ F.IsEquivalence ∧ IsUnitaryMonoidalFunctor F := by
  obtain ⟨F, _, _, _, _, hF⟩ := h
  exact ⟨F ⋙ unitaryCorepOf G, inferInstance, inferInstance, inferInstance, inferInstance,
    isUnitaryMonoidalFunctor_comp hF (isUnitaryMonoidalFunctor_unitaryCorepOf G)⟩

variable {H : CompactMatrixQuantumGroup.{u} m}

/-- Monoidally equivalent compact matrix quantum groups have monoidally equivalent
comultiplications. -/
theorem IsMonoidallyEquivalent.of_matrix
    (h : CompactMatrixQuantumGroup.IsMonoidallyEquivalent G H) :
    IsMonoidallyEquivalent G.comul H.comul := by
  obtain ⟨F, _, _, _, _, hF⟩ := h
  exact ⟨unitaryCorepOf G ⋙ F ⋙ fdCorepOf H, inferInstance, inferInstance, inferInstance,
    inferInstance, isUnitaryMonoidalFunctor_comp (isUnitaryMonoidalFunctor_unitaryCorepOf G)
      (isUnitaryMonoidalFunctor_comp hF (isUnitaryMonoidalFunctor_fdCorepOf H))⟩

end FurtherTheorems.CompactQuantumGroup
