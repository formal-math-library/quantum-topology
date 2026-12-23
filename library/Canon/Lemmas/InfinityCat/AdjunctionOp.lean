import Canon.Lemmas.InfinityCat.Monadicity.OppositeAdjunction

/-!
# Adjunctions with opposite adjunctions

An adjunction `Gᵒᵖ ⊣ Fᵒᵖ` of opposite quasicategories comes from an adjunction `F ⊣ G`, as every
prism on an opposite is the opposite of a prism.

## Main results

* `InfinityCat.exists_opStdFamily_comp_eq`: prisms on the opposite are opposites of prisms.
* `InfinityCat.nonempty_adjunction_qcatOpMap_iff`: the opposite adjunction, both ways.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {A B : SSet.{u}}

instance (X Y : SSet.{u}) : IsIso (opTensor X Y) :=
  ⟨{ app := fun _ => ↾fun p => (opObjEquiv.symm (opObjEquiv p).1, opObjEquiv.symm (opObjEquiv p).2)
     naturality := fun _ _ _ => rfl }, rfl, rfl⟩

instance isIso_opStdFamily (A : SSet.{u}) (n : SimplexCategory) : IsIso (opStdFamily A n) := by
  unfold opStdFamily
  exact IsIso.comp_isIso' (whiskerLeft_isIso _ _) inferInstance

/-- Every prism on the opposite is the opposite of a prism. -/
theorem exists_opStdFamily_comp_eq {n : ℕ} (H : A.op ⊗ Δ[n] ⟶ B.op) :
    ∃ h : A ⊗ Δ[n] ⟶ B, opStdFamily A ⦋n⦌ ≫ opFunctor.map h = H :=
  let e : (A ⊗ Δ[n]).op ⟶ B.op := inv (opStdFamily A ⦋n⦌) ≫ H
  have he : opStdFamily A ⦋n⦌ ≫ e = H := IsIso.hom_inv_id_assoc _ _
  ⟨opEquivalence.fullyFaithfulFunctor.preimage e,
    (congrArg (opStdFamily A ⦋n⦌ ≫ ·) (opEquivalence.fullyFaithfulFunctor.map_preimage e)).trans he⟩

/-- Prisms with the same opposite are equal. -/
theorem opStdFamily_comp_injective {n : ℕ} {h h' : A ⊗ Δ[n] ⟶ B}
    (e : opStdFamily A ⦋n⦌ ≫ opFunctor.map h = opStdFamily A ⦋n⦌ ≫ opFunctor.map h') : h = h' :=
  have e' : opFunctor.map h = opFunctor.map h' := (cancel_epi (opStdFamily A ⦋n⦌)).1 e
  opEquivalence.fullyFaithfulFunctor.map_injective e'

variable {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}

/-- The faces of the opposite of a prism on `Δ[2]` are the opposites of its reversed faces. -/
theorem whiskerLeft_δ_opStdFamily_map {X Y : SSet.{u}} (σ : X ⊗ Δ[2] ⟶ Y) (i : Fin 3)
    {a : X ⊗ Δ[1] ⟶ Y} (h : (X ◁ stdSimplex.δ i.rev) ≫ σ = a) :
    (X.op ◁ stdSimplex.δ i) ≫ opStdFamily X ⦋2⦌ ≫ opFunctor.map σ =
      opCylinder X ≫ opFunctor.map a := by
  rw [← Category.assoc, whiskerLeft_δ_opStdFamily, Category.assoc, ← h, Functor.map_comp]
  rfl

/-- An adjunction between opposites is the opposite of an adjunction. -/
theorem Adjunction.exists_of_qcatOpMap (adj : Adjunction (qcatOpMap G) (qcatOpMap F)) :
    ∃ adj' : Adjunction F G, opStdFamily C.obj ⦋1⦌ ≫ opFunctor.map adj'.unit = adj.counit ∧
      opStdFamily D.obj ⦋1⦌ ≫ opFunctor.map adj'.counit = adj.unit := by
  obtain ⟨η, hη⟩ := exists_opStdFamily_comp_eq (A := C.obj) (B := C.obj) adj.counit
  obtain ⟨ε, hε⟩ := exists_opStdFamily_comp_eq (A := D.obj) (B := D.obj) adj.unit
  obtain ⟨τ', hτ₂, hτ₀, hτ₁⟩ := adj.left_triangle
  obtain ⟨σ', hσ₂, hσ₀, hσ₁⟩ := adj.right_triangle
  obtain ⟨σ, rfl⟩ := exists_opStdFamily_comp_eq (A := C.obj) (B := D.obj) σ'
  obtain ⟨τ, rfl⟩ := exists_opStdFamily_comp_eq (A := D.obj) (B := C.obj) τ'
  refine ⟨{ unit := η, counit := ε, ι₀_unit := ?_, ι₁_unit := ?_, ι₀_counit := ?_,
            ι₁_counit := ?_, left_triangle := ⟨σ, ?_, ?_, ?_⟩,
            right_triangle := ⟨τ, ?_, ?_, ?_⟩ }, hη, hε⟩
  · refine opEquivalence.fullyFaithfulFunctor.map_injective ?_
    exact (opFunctor.map_comp _ _).trans (((reassoc_of% ι₁_opCylinder C.obj) _).symm.trans
      ((congrArg (ι₁ ≫ ·) hη).trans (adj.ι₁_counit.trans (opFunctor.map_id _).symm)))
  · refine opEquivalence.fullyFaithfulFunctor.map_injective ?_
    exact (opFunctor.map_comp _ _).trans (((reassoc_of% ι₀_opCylinder C.obj) _).symm.trans
      ((congrArg (ι₀ ≫ ·) hη).trans (adj.ι₀_counit.trans (opFunctor.map_comp _ _).symm)))
  · refine opEquivalence.fullyFaithfulFunctor.map_injective ?_
    exact (opFunctor.map_comp _ _).trans (((reassoc_of% ι₁_opCylinder D.obj) _).symm.trans
      ((congrArg (ι₁ ≫ ·) hε).trans (adj.ι₁_unit.trans (opFunctor.map_comp _ _).symm)))
  · refine opEquivalence.fullyFaithfulFunctor.map_injective ?_
    exact (opFunctor.map_comp _ _).trans (((reassoc_of% ι₀_opCylinder D.obj) _).symm.trans
      ((congrArg (ι₀ ≫ ·) hε).trans (adj.ι₀_unit.trans (opFunctor.map_id _).symm)))
  · refine opStdFamily_comp_injective (n := 1) (Eq.trans ?_ (hσ₀.trans ?_))
    · exact (whiskerLeft_δ_opStdFamily_map σ 0 rfl).symm
    · exact (congrArg (· ≫ opFunctor.map F.hom) hη.symm).trans
        ((Category.assoc _ _ _).trans (congrArg _ (opFunctor.map_comp _ _).symm))
  · refine opStdFamily_comp_injective (n := 1) (Eq.trans ?_ (hσ₂.trans ?_))
    · exact (whiskerLeft_δ_opStdFamily_map σ 2 rfl).symm
    · exact (congrArg ((opFunctor.map F.hom ▷ Δ[1]) ≫ ·) hε.symm).trans
        (((reassoc_of% whiskerRight_opStdFamily F.hom ⦋1⦌) _).trans
          (congrArg _ (opFunctor.map_comp _ _).symm))
  · refine opStdFamily_comp_injective (n := 1) (Eq.trans ?_ (hσ₁.trans ?_))
    · exact (whiskerLeft_δ_opStdFamily_map σ 1 rfl).symm
    · rw [Functor.map_comp, ← Category.assoc, opStdFamily_fst]
      rfl
  · refine opStdFamily_comp_injective (n := 1) (Eq.trans ?_ (hτ₀.trans ?_))
    · exact (whiskerLeft_δ_opStdFamily_map τ 0 rfl).symm
    · exact (congrArg ((opFunctor.map G.hom ▷ Δ[1]) ≫ ·) hη.symm).trans
        (((reassoc_of% whiskerRight_opStdFamily G.hom ⦋1⦌) _).trans
          (congrArg _ (opFunctor.map_comp _ _).symm))
  · refine opStdFamily_comp_injective (n := 1) (Eq.trans ?_ (hτ₂.trans ?_))
    · exact (whiskerLeft_δ_opStdFamily_map τ 2 rfl).symm
    · exact (congrArg (· ≫ opFunctor.map G.hom) hε.symm).trans
        ((Category.assoc _ _ _).trans (congrArg _ (opFunctor.map_comp _ _).symm))
  · refine opStdFamily_comp_injective (n := 1) (Eq.trans ?_ (hτ₁.trans ?_))
    · exact (whiskerLeft_δ_opStdFamily_map τ 1 rfl).symm
    · rw [Functor.map_comp, ← Category.assoc, opStdFamily_fst]
      rfl

/-- **The opposite of an adjunction `F ⊣ G` is an adjunction `Gᵒᵖ ⊣ Fᵒᵖ`, and conversely.** -/
theorem nonempty_adjunction_qcatOpMap_iff :
    Nonempty (Adjunction (qcatOpMap G) (qcatOpMap F)) ↔ Nonempty (Adjunction F G) :=
  ⟨fun ⟨adj⟩ => ⟨adj.exists_of_qcatOpMap.choose⟩, fun ⟨adj⟩ => ⟨adj.op⟩⟩

end InfinityCat
