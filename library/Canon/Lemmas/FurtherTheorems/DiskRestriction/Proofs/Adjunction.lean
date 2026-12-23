/-
Left Kan extension from a part is left adjoint to restriction of symmetric monoidal functors.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.TransformationCurrying
import Canon.Lemmas.InfinityCat.FunTensorRestriction
import Canon.Lemmas.InfinityCat.HoAdjunctionRecognition
import Canon.Lemmas.FurtherTheorems.DiskRestriction.Proofs.KanFamily

/-!
# Left Kan extension is left adjoint to restriction

Let `π : X ⟶ N(Fin_*)` be a coCartesian fibration with a part on the vertices with a property
whose slices split into shapes that have colimits in `V`.  Then the restriction of symmetric
monoidal functors from `X` to the part has a left adjoint.  Its values are left Kan extensions, it
is a section of restriction, and the unit of the adjunction is invertible.

See more: Ayala–Francis, *A factorization homology primer*, Proposition 8.23; Lurie, *Higher topos
theory*, Proposition 4.3.2.17.

## Main results

* `FurtherTheorems.DiskRestriction.exists_adjunction_of_section`: sections that are left adjoints.
* `FurtherTheorems.DiskRestriction.exists_adjunction`: left Kan extensions from a part.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.Rectification InfinityCat.DiskKanExtension HomologyTheories
open FieldTheoryResults.DefectTriple

noncomputable section

namespace FurtherTheorems.DiskRestriction

/-- A section `F` of a functor `G` is left adjoint to it, with the identity as unit, when there is
a transformation from `G` followed by `F` to the identity that both functors invert. -/
theorem exists_adjunction_of_section {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}
    (h : F.hom ≫ G.hom = 𝟙 C.obj) {c : D.obj ⊗ Δ[1] ⟶ D.obj} (c₀ : ι₀ ≫ c = G.hom ≫ F.hom)
    (c₁ : ι₁ ≫ c = 𝟙 D.obj) (hF : IsInvertibleTransformation (F.hom ▷ Δ[1] ≫ c))
    (hG : IsInvertibleTransformation (c ≫ G.hom)) :
    ∃ adj : InfinityCat.Adjunction F G, adj.unit = fst C.obj Δ[1] := by
  have : Quasicategory C.obj := C.property
  have : Quasicategory D.obj := D.property
  have u₀ : ι₀ ≫ fst C.obj Δ[1] = (𝟙 C : C ⟶ C).hom := ι₀_fst _
  have u₁ : ι₁ ≫ fst C.obj Δ[1] = (F ≫ G).hom := (ι₁_fst _).trans h.symm
  have hu : ∀ x, IsIso (HoCat.component (f := 𝟙 C) (g := F ≫ G) (fst C.obj Δ[1]) u₀ u₁ x) :=
    (TwoCells.isInvertibleTransformation_iff_isIso (f := 𝟙 C) (g := F ≫ G) _ u₀ u₁).1 (by
      simpa using isInvertibleTransformation_fst (𝟙 C.obj))
  refine InfinityCat.Adjunction.exists_of_isIso_components (fst C.obj Δ[1]) c u₀ u₁ c₀ c₁
    (fun x ↦ ?_) fun y ↦ ?_
  · have := hu x
    have : IsIso (HoCat.component (f := G ≫ F) (g := 𝟙 D) c c₀ c₁ (F.hom.app _ x)) := by
      refine (Iff.of_eq (congrArg (fun m => IsIso m) ?_)).mp
        ((TwoCells.isInvertibleTransformation_iff_isIso (f := F ≫ G ≫ F) (g := F) _
          (by rw [ι₀_comp_assoc, c₀]; rfl) (by rw [ι₁_comp_assoc, c₁]; rfl)).1 hF x)
      exact congrArg (fun d => Truncated.HomotopyCategory.homMk d)
        (Truncated.Edge.ext (HoCat.component_whiskerRight c F.hom x))
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ (Functor.map_isIso _ _) this
  · -- the other composite
    have : IsIso ((HoCat.functor G).map (HoCat.component (f := G ≫ F) (g := 𝟙 D) c c₀ c₁ y)) := by
      refine (Iff.of_eq (congrArg (fun m => IsIso m) ?_)).mp
        ((TwoCells.isInvertibleTransformation_iff_isIso (f := G ≫ F ≫ G) (g := G) _
          (by rw [← Category.assoc, c₀]; rfl) (by rw [← Category.assoc, c₁]; rfl)).1 hG y)
      exact congrArg (fun d => Truncated.HomotopyCategory.homMk d)
        (Truncated.Edge.ext (HoCat.component_comp_map c G.hom y))
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ (hu _) this

variable {X D V : SSet.{u}} {π : X ⟶ NFin.{u}} {P : X _⦋0⦌ → Prop} {q : V ⟶ NFin.{u}}

/-- **Left Kan extension is left adjoint to restriction.** -/
theorem exists_adjunction [hq : IsSymmetricMonoidal q]
    (hπ : IsCoCartesianFibration π)
    (hP : ∀ (v : X _⦋0⦌) (f : NFin.{u} _⦋1⦌), NFin.δ 1 f = π.app _ v → P v →
      ∃ e : X _⦋1⦌, X.δ 1 e = v ∧ π.app _ e = f ∧ IsCoCartesianEdge π e ∧ P (X.δ 0 e))
    {Q : SSet.{u} → Prop} (hQ : (symmetricMonoidal hq).IsGoodShapes Q)
    (hQc : ∀ {K : SSet.{u}}, Q K → ∀ a : K ⟶ (symmetricMonoidal hq).underlying,
      ∃ k z, ι₀ ≫ k = a ∧ IsColimitCylinder k z)
    (hsplit : ∀ x, ¬ P x → SplitsInto π P Q x)
    (hcyl : ∀ (x : X _⦋0⦌) (f : NFin.{u} _⦋1⦌), NFin.δ 1 f = π.app _ x →
      NFin.δ 0 f = NFin.pt 1 → ∃ e : X _⦋1⦌, X.δ 1 e = x ∧ π.app _ e = f ∧
        IsCoCartesianEdge π e ∧ HasCofinalCylinder π P e)
    {j : D ⟶ X} (e : (X.fullSubcomplex_o P : SSet.{u}) ≅ D)
    (he : e.hom ≫ j = (X.fullSubcomplex_o P).ι)
    (hj : ∀ a : D _⦋1⦌, IsCoCartesianEdge (j ≫ π) a ↔ IsCoCartesianEdge π (j.app _ a)) :
    ∃ (int : (⟨(FunTensor (j ≫ π) q : SSet.{u}), inferInstance⟩ : SSet.QCat.{u}) ⟶
        (⟨(FunTensor π q : SSet.{u}), inferInstance⟩ : SSet.QCat.{u}))
      (res : (⟨(FunTensor π q : SSet.{u}), inferInstance⟩ : SSet.QCat.{u}) ⟶
        (⟨(FunTensor (j ≫ π) q : SSet.{u}), inferInstance⟩ : SSet.QCat.{u})),
      (∃ adj : InfinityCat.Adjunction int res, adj.unit = fst _ _) ∧
      res.hom ≫ (FunTensor (j ≫ π) q).ι =
        (FunTensor π q).ι ≫ (MonoidalClosed.pre j).app V ∧
      ∀ A : (FunTensor (j ≫ π) q : SSet.{u}) _⦋0⦌, ∃ F : X ⟶ V,
        homVertexEquiv X V F = (int.hom.app _ A).1 ∧ IsSymMonFunctor π q F ∧
        homVertexEquiv D V (j ≫ F) = A.1 ∧
        ∀ x₀, IsLeftKanExtendedAt q π (X.fullSubcomplex_o P) F x₀ := by
  have hin : InnerFibration q := hq.isCoCartesianFibration.1
  have : InnerFibration (show V ⟶ nerve FinPtd.{u} from q) := hin
  have : Quasicategory V := quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{u} from q)
  let L : SSet.{u} := FunTensor (j ≫ π) q
  let M : SSet.{u} := FunTensor π q
  have hL : Quasicategory L := inferInstance
  have hM : Quasicategory M := inferInstance
  let evL := MonoidalClosed.uncurry (FunTensor (j ≫ π) q).ι
  let evM := MonoidalClosed.uncurry (FunTensor π q).ι
  have hevL : evL ≫ q = fst _ L ≫ j ≫ π := uncurry_funTensor_ι_comp _ q
  have hevM : evM ≫ q = fst _ M ≫ π := uncurry_funTensor_ι_comp _ q
  have hmL : ∀ a, IsSymMonFunctor (j ≫ π) q (atVertex a ≫ evL) := fun a ↦
    (congrArg (IsSymMonFunctor (j ≫ π) q)
      (homVertexEquiv_symm_app_eq_lift_comp_uncurry _ a)).mp
      ((vertex_mem_fullSubcomplex_iff _).1 a.2.2)
  have hjs : IsSymMonFunctor (j ≫ π) π j := ⟨rfl, fun a ha ↦ (hj a).1 ha⟩
  -- restriction
  obtain ⟨res, hres⟩ : ∃ res : M ⟶ L, res ≫ (FunTensor (j ≫ π) q).ι =
      (FunTensor π q).ι ≫ (MonoidalClosed.pre j).app V :=
    ⟨Subcomplex.lift _ (range_pre_le_funTensor hjs q), Subcomplex.lift_ι _ _⟩
  have hevres : D ◁ res ≫ evL = j ▷ M ≫ evM := by
    rw [← MonoidalClosed.uncurry_natural_left, hres, MonoidalClosed.uncurry_pre_app]
  -- the left Kan extensions of all functors on the part
  obtain ⟨K, hK, hKj, memK, -⟩ := exists_kanFamily hπ hP hQ hQc hsplit hcyl e he evL hevL
    fun c a ha ↦ (hmL c).2 a ((hj a).2 ha)
  let int : L ⟶ M := Subcomplex.lift (MonoidalClosed.curry K)
    (range_curry_le_funTensor K hK fun a ↦ (memK a).1)
  have hintι : MonoidalClosed.uncurry (int ≫ (FunTensor π q).ι) = K := by
    rw [Subcomplex.lift_ι, MonoidalClosed.uncurry_curry]
  have hintval : ∀ a, (homVertexEquiv _ _).symm (int.app _ a).1 = atVertex a ≫ K := fun a ↦
    (homVertexEquiv_symm_eq_atVertex_comp int a).trans (by rw [hintι])
  have hid : int ≫ res = 𝟙 L := by
    refine (cancel_mono (FunTensor (j ≫ π) q).ι).1 (MonoidalClosed.uncurry_injective ?_)
    rw [Category.assoc, hres, ← Category.assoc, MonoidalClosed.uncurry_pre_app, hintι, hKj,
      Category.id_comp]
  -- the counit, through the extensions with the parameter in functors on `X`
  let G := X ◁ res ≫ K
  have hG : G ≫ q = fst _ M ≫ π := by
    rw [Category.assoc, hK, whiskerLeft_fst_assoc]
  have hjG : j ▷ M ≫ G = j ▷ M ≫ evM := by
    rw [← whisker_exchange_assoc, hKj, hevres]
  obtain ⟨K₁, hK₁, -, -, univ⟩ := exists_kanFamily hπ hP hQ hQc hsplit hcyl e he (j ▷ M ≫ evM)
    (by rw [Category.assoc, hevM, whiskerRight_fst_assoc]) fun d a ha ↦ by
      rw [← hevres, lift_whiskerLeft_assoc, const_comp]
      exact (hmL _).2 a ((hj a).2 ha)
  obtain ⟨T₁, T₁₀, T₁₁, T₁b, T₁i⟩ := univ G hG (by
    rw [hjG]
    exact AreNaturallyEquivalentOver.refl_of_quasicategory q _)
  obtain ⟨E, E₀, E₁, Eb, Ei⟩ := univ evM hevM (AreNaturallyEquivalentOver.refl_of_quasicategory q _)
  have hK₁G : AreNaturallyEquivalentOver q K₁ G :=
    areNaturallyEquivalentOver_of_transformation T₁ T₁₀ T₁₁
      (T₁b.trans (congrArg (_ ≫ ·) hK₁.symm))
      ((isInvertibleTransformation_iff_edges _).2 fun z ↦ T₁i z.1 z.2 (Or.inr (by
        rw [lift_whiskerLeft_assoc, const_comp]
        exact (memK _).2.2)))
  obtain ⟨T₂, T₂₀, T₂₁, T₂b, T₂i⟩ := hK₁G.symm_of_nerve.exists_invertibleTransformation
  obtain ⟨H, H₀, H₁, Hb, Hi⟩ := exists_composite_transformation (π := q) T₂ E T₂₀
    (T₂₁.trans E₀.symm) T₂b (Eb.trans (congrArg (_ ≫ ·) hG.symm))
  have hHi : ∀ x d, (P x ∨ IsExtendedFrom π P q (atVertex d ≫ evM)) →
      IsEquivalenceEdge_o (Edge.mk' (track H ((x, d) : (X ⊗ M) _⦋0⦌))) := fun x d h ↦
    Hi _ ((isInvertibleTransformation_iff_edges _).1 T₂i _) (Ei x d h)
  obtain ⟨c, c₀, c₁, hc⟩ := exists_transformation_of_family (f := res ≫ int) (g := 𝟙 M)
    (p := π) (q := q) H
    (by rw [H₀, Category.assoc, MonoidalClosed.uncurry_natural_left, hintι])
    (by rw [H₁, E₁, Category.id_comp]) (Hb.trans (congrArg (_ ≫ ·) hG))
  have hint : IsInvertibleTransformation (int ▷ Δ[1] ≫ c) := by
    refine isInvertibleTransformation_of_tracks _ (H := H) (ψ := X ◁ int) ?_ fun z ↦ ?_
    · rw [Category.assoc, MonoidalClosed.uncurry_natural_left,
        ← associator_naturality_middle_assoc, hc]
    · refine hHi z.1 (int.app _ z.2) (Or.inr ?_)
      refine (congrArg (IsExtendedFrom π P q) ?_).mpr (memK z.2).2.2
      rw [← hintval]
      exact (homVertexEquiv_symm_app_eq_lift_comp_uncurry _ _).symm
  have hcres : IsInvertibleTransformation (c ≫ res) := by
    refine isInvertibleTransformation_of_tracks _ (H := H) (ψ := j ▷ M) ?_ fun z ↦ ?_
    · rw [Category.assoc, hres, ← Category.assoc, MonoidalClosed.uncurry_pre_app,
        ← associator_naturality_left_assoc, hc]
    · refine hHi (j.app _ z.1) z.2 (Or.inl ?_)
      have hz : P (X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (e.inv.app _ z.1).1) :=
        (e.inv.app _ z.1).2 0
      rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id,
        Functor.map_id_apply] at hz
      have hj' : j = e.inv ≫ (X.fullSubcomplex_o P).ι := by rw [← he, Iso.inv_hom_id_assoc]
      rw [hj']
      exact hz
  refine ⟨ObjectProperty.homMk int, ObjectProperty.homMk res,
    exists_adjunction_of_section (C := ⟨L, hL⟩) (D := ⟨M, hM⟩) hid c₀ c₁ hint hcres, hres,
    fun A ↦ ⟨atVertex A ≫ K, ?_, (memK A).1, ?_, (memK A).2.1⟩⟩
  · rw [← hintval, Equiv.apply_symm_apply]
    rfl
  · have h : j ≫ atVertex A ≫ K = atVertex A ≫ evL := by
      rw [← hKj]
      rfl
    rw [h]
    exact ((Equiv.symm_apply_eq _).1
      (homVertexEquiv_symm_app_eq_lift_comp_uncurry (FunTensor (j ≫ π) q).ι A)).symm

end FurtherTheorems.DiskRestriction

end
