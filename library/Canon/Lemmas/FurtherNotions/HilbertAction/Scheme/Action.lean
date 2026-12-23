import Canon.Lemmas.AlgebraicGeometry.PointwiseEquivariance.Representation
import Canon.Lemmas.AlgebraicGeometry.PointwiseEquivariance.StableImage
import Canon.Lemmas.FurtherNotions.HilbertAction.Scheme.Atlas
import Canon.Lemmas.FurtherNotions.HilbertAction.Scheme.Torus

/-!
# The action of the torus on the spaces of flags

The torus scales the plane, and so it acts on the flags of ideals. For a function `f` of degree `w`
on a chart, a flag `x` and a point `τ` of the torus, `f (τ x) = character τ w * f x`.

## Main definitions and results

* the instance of `ModObj torus (flagOver s)`: the action.
* `Supplements.HilbertKTheory.isStableOpen_openChart`: the charts are stable.
* `Supplements.HilbertKTheory.appLE_chartFunctions`: the action on functions.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.SpecAction AlgebraicGeometry.GluedSpectra
open ComplementaryLemmas ComplementaryLemmas.CameralPresentation
open scoped MonObj TensorProduct

namespace Supplements.HilbertKTheory

open Functions

attribute [local instance] semilatticeSupChartSet

/-! ### The coaction -/

section Coaction

variable {M N : Finset (Finset (ℕ × ℕ))}

variable (M) in
/-- The functions of one degree in the coaction. -/
def pieceCoaction (w : ℤ × ℤ) : piece M w →ₗ[ℂ] TorusFunctions ⊗[ℂ] Functions M :=
  TensorProduct.mk ℂ TorusFunctions (Functions M) (AddMonoidAlgebra.single w 1) ∘ₗ
    (piece M w).subtype

variable (M) in
/-- The pullback of functions along the action of the torus. -/
def coaction : Functions M →ₐ[ℂ] TorusFunctions ⊗[ℂ] Functions M :=
  (DirectSum.toAlgebra ℂ (fun w => piece M w) (pieceCoaction M) rfl fun {v w} f g => by
    refine Eq.trans ?_ (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).symm
    rw [AddMonoidAlgebra.single_mul_single, one_mul]
    rfl).comp (DirectSum.decomposeAlgEquiv (piece M)).toAlgHom

theorem coaction_of_mem {w : ℤ × ℤ} {f : Functions M} (hf : f ∈ piece M w) :
    coaction M f = AddMonoidAlgebra.single w 1 ⊗ₜ f :=
  (congrArg _ (DirectSum.decompose_of_mem _ hf)).trans
    (DirectSum.toModule_lof (M := fun w => piece M w) (φ := pieceCoaction M) ℂ w ⟨f, hf⟩)

theorem counit_coaction (f : Functions M) : TensorProduct.lid ℂ (Functions M)
    (Coalgebra.counit.rTensor (Functions M) (coaction M f)) = f := by
  induction f using DirectSum.Decomposition.inductionOn (piece M) with
  | zero => simp
  | homogeneous f =>
    rw [coaction_of_mem f.2, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
      AddMonoidAlgebra.counit_single]
    exact one_smul _ _
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]

theorem coassoc_coaction (f : Functions M) :
    TensorProduct.assoc ℂ TorusFunctions TorusFunctions (Functions M)
      (Coalgebra.comul.rTensor (Functions M) (coaction M f)) =
        (coaction M).toLinearMap.lTensor TorusFunctions (coaction M f) := by
  induction f using DirectSum.Decomposition.inductionOn (piece M) with
  | zero => simp
  | homogeneous f =>
    rw [coaction_of_mem f.2, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      AddMonoidAlgebra.comul_single, CommSemiring.comul_apply, TensorProduct.map_tmul,
      TensorProduct.assoc_tmul]
    exact congrArg (TensorProduct.tmul ℂ _) (coaction_of_mem f.2).symm
  | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]

theorem coaction_res (h : M ⊆ N) (f : Functions M) :
    coaction N (res h f) = (res h).toLinearMap.lTensor TorusFunctions (coaction M f) := by
  induction f using DirectSum.Decomposition.inductionOn (piece M) with
  | zero => simp
  | homogeneous f =>
    rw [coaction_of_mem f.2, coaction_of_mem (res_mem_piece h f.2), LinearMap.lTensor_tmul]
    rfl
  | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]

/-- The value of the coaction at a point of the torus. -/
theorem comorphism_coaction {T : Over (Spec (.of ℂ))} (τ : ℂˣ × ℂˣ)
    (x : T ⟶ specOver ℂ (Functions M)) (f : Functions M) :
    comorphism (lift (constantPoint T (torusValue τ)) x ≫
      (productIso ℂ TorusFunctions (Functions M)).hom) (coaction M f) =
        comorphism x (scale (subset_refl M) τ f) := by
  induction f using DirectSum.Decomposition.inductionOn (piece M) with
  | zero => simp only [map_zero]
  | @homogeneous w f =>
    rw [coaction_of_mem f.2, f.2 τ, comorphism_lift, comorphism_constantPoint, torusValue_single,
      one_mul, Algebra.smul_def, map_mul, comorphism_algebraMap]
  | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]

end Coaction

/-! ### The action -/

variable {s : Finset ℕ}

/-- The action of the torus on a chart. -/
@[instance_reducible]
def chartAction (M : ChartSet s) : ModObj torus (specOver ℂ ((chartRings s).obj M)) :=
  modObjOfCoaction (H := TorusFunctions) (coaction M.1) counit_coaction coassoc_coaction

attribute [local instance] chartAction

theorem isModHom_restrictHom {M N : ChartSet s} (h : M ≤ N) :
    IsModHom torus (specMap (k := ℂ) (restrictHom (chartRings s) h)) :=
  ⟨coactionHom_naturality _ (coaction_res h)⟩

/-- The inclusion of a chart. -/
def chartIncl (M : ChartSet s) : specOver ℂ ((chartRings s).obj M) ⟶ flagOver s :=
  inclOver (chartRings s) ℂ M

instance (M : ChartSet s) : IsOpenImmersion (chartIncl M).left :=
  (isOverCover_inclOver (chartRings s) ℂ).isOpenImmersion M

variable (s) in
theorem exists_torusAction :
    ∃ _ : ModObj torus (flagOver s), ∀ M, IsModHom torus (chartIncl (s := s) M) :=
  exists_modObj_overGlued (chartRings s) ℂ isModHom_restrictHom

/-- **The action of the torus** on the space of flags. -/
instance : ModObj torus (flagOver s) :=
  (exists_torusAction s).choose

instance (M : ChartSet s) : IsModHom torus (chartIncl M) :=
  (exists_torusAction s).choose_spec M

/-- The charts as open sets. -/
abbrev openChart (M : ChartSet s) : (flagScheme s).Opens :=
  chart (chartRings s) M

/-- **The charts are stable.** -/
theorem isStableOpen_openChart (M : ChartSet s) : IsStableOpen torus (flagOver s) (openChart M) :=
  have h : (chartIncl M).left.opensRange = openChart M :=
    (Scheme.Hom.image_top_eq_opensRange _).symm
  h ▸ isStableOpen_opensRange (chartIncl M)

/-! ### The points of the torus -/

/-- The translation by a point of the torus. -/
def translation (s : Finset ℕ) (τ : ℂˣ × ℂˣ) : flagOver s ⟶ flagOver s :=
  pointSection (flagOver s) (torusPoint (𝟙_ _) τ) ≫ γ[torus, flagOver s]

theorem smul_torusPoint {T : Over (Spec (.of ℂ))} (τ : ℂˣ × ℂˣ) {M : ChartSet s}
    (x : T ⟶ specOver ℂ ((chartRings s).obj M)) :
    torusPoint T τ • x = x ≫ specMap (scale (subset_refl M.1) τ) := by
  refine comorphism_injective (RingHom.ext fun f => ?_)
  refine (comorphism_coactionHom (coaction M.1) _ x f).trans ?_
  refine Eq.trans ?_ (comorphism_specMap (scale (subset_refl M.1) τ) x f).symm
  exact comorphism_coaction τ x f

theorem chartIncl_translation (τ : ℂˣ × ℂˣ) (M : ChartSet s) :
    chartIncl M ≫ translation s τ = specMap (scale (subset_refl M.1) τ) ≫ chartIncl M := by
  have h : chartIncl M ≫ translation s τ = torusPoint (specOver ℂ ((chartRings s).obj M)) τ •
      (𝟙 (specOver ℂ ((chartRings s).obj M)) ≫ chartIncl M) := by
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [lift_fst, Category.assoc, pointSection_fst, ← Category.assoc]
      exact comp_constantPoint _ _
    · rw [lift_snd, Category.assoc, pointSection_snd, Category.comp_id, Category.id_comp]
  rw [h, ← IsModHom.map_smul, smul_torusPoint, Category.id_comp]
  rfl

/-- The functions on a chart as functions on the space of flags. -/
def chartFunctions (M : ChartSet s) : Functions M.1 ≃+* Γ(flagScheme s, openChart M) :=
  (chartIso (chartRings s) M).commRingCatIsoToRingEquiv

/-- **The action on functions.** -/
theorem appLE_chartFunctions (τ : ℂˣ × ℂˣ) (M : ChartSet s) (f : Functions M.1) :
    (pointSection (flagOver s) (torusPoint (𝟙_ _) τ) ≫ γ[torus, flagOver s]).left.appLE
        (openChart M) (openChart M)
        (Scheme.Modules.le_preimage_pointSection_smul (isStableOpen_openChart M) _)
        (chartFunctions M f) =
      chartFunctions M (scale (subset_refl M.1) τ f) :=
  congrArg (fun g => g.hom f) (chartIso_appLE (chartRings s)
    (φ := CommRingCat.ofHom (scale (subset_refl M.1) τ).toRingHom)
    (congrArg (fun g => g.left) (chartIncl_translation τ M)) _)

end Supplements.HilbertKTheory

end
