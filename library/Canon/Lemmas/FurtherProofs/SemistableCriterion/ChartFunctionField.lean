/-
The function field of a curve on two charts.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Charts.OpenPair
import Canon.Lemmas.ClassicalLanglands.CurveBridge.DifferentialFibre
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.SectionRowsMaps
import Canon.Lemmas.FurtherProofs.SemistableCriterion.AffineLattice
import Canon.Lemmas.FurtherProofs.SemistableCriterion.RowCohomology

/-!
# The function field of a curve on two charts

For two affine charts of a curve `Y` over a field `K` the functions on the overlap embed in the
function field of `Y`, which is their field of fractions; the functions on a chart are regular at
its points.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.exists_isFunctionField`
* `ClassicalLanglands.BunG.TwoChartTorsor.apply_res₀_mem_range`, `apply_res₁_mem_range`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits TopologicalSpace
open AlgebraicGeometry AlgebraicSet BeilinsonDrinfeldGrassmannian LanglandsSpectral
open ClassicalLanglands.BunG.Chart ClassicalLanglands.CurveBridge
open ClassicalLanglands.Picard (TwoChartCurve)
open scoped TensorProduct

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {C : TwoChartCurve k}
  {Y : Over (Spec (CommRingCat.of k))} [AlgebraicGeometry.IsIntegral Y.left]
  {j₀ : (Spec (.of (K ⊗[k] C.A₀))).asOver (Spec (.of k)) ⟶ Y}
  {j₁ : (Spec (.of (K ⊗[k] C.A₁))).asOver (Spec (.of k)) ⟶ Y}
  (hj : IsOpenPair j₀ j₁) (hpb : IsPullback (algHomEquivSpec ((C.res₀ K).restrictScalars k))
    (algHomEquivSpec ((C.res₁ K).restrictScalars k)) j₀ j₁)

omit [AlgebraicGeometry.IsIntegral Y.left] in
include hpb in
/-- The chart of the overlap maps to the overlap. -/
theorem mem_overlap (x) : (algHomEquivSpec ((C.res₀ K).restrictScalars k) ≫ j₀).left x ∈
    openLeft hj ⊓ openRight hj :=
  (coe_openLeft_inf_openRight hj hpb).ge ⟨x, rfl⟩

omit [AlgebraicGeometry.IsIntegral Y.left] in
include hpb in
/-- The overlap is affine. -/
theorem isAffineOpen_overlap : IsAffineOpen (openLeft hj ⊓ openRight hj) := by
  let g : Spec (.of (K ⊗[k] C.A)) ⟶ Y.left :=
    (algHomEquivSpec ((C.res₀ K).restrictScalars k) ≫ j₀).left
  have : IsOpenImmersion g := isOpenImmersion_inter hj hpb
  have h : openLeft hj ⊓ openRight hj = g.opensRange :=
    TopologicalSpace.Opens.ext (coe_openLeft_inf_openRight hj hpb)
  exact h ▸ isAffineOpen_opensRange g

/-- **The functions on the overlap in the function field.** -/
theorem exists_isFunctionField [Nonempty (openLeft hj ⊓ openRight hj : Y.left.Opens)]
    (s : Y ⟶ (Spec (.of K)).asOver (Spec (.of k)))
    (hs : j₀ ≫ s = algHomEquivSpec Algebra.TensorProduct.includeLeft) :
    letI := functionFieldAlgebra (k := K) s.left
    ∃ ψ : K ⊗[k] C.A →ₐ[K] Y.left.functionField, TwoChartCurve.IsFunctionField ψ ∧
      ∀ a, ψ (chartFunction _ (mem_overlap hj hpb) a) =
        Y.left.germToFunctionField (openLeft hj ⊓ openRight hj) a := by
  let _ := functionFieldAlgebra (k := K) s.left
  have := isOpenImmersion_inter hj hpb
  let e := AlgEquiv.ofBijective _ (bijective_chartFunction (mem_overlap hj hpb)
    (coe_openLeft_inf_openRight hj hpb).le)
  let g : Γ(Y.left, openLeft hj ⊓ openRight hj) →+* Y.left.functionField :=
    (Y.left.germToFunctionField (openLeft hj ⊓ openRight hj)).hom
  have he (a) : g (e.symm (chartFunction _ (mem_overlap hj hpb) a)) = g a :=
    congrArg g (e.symm_apply_apply a)
  let ψ : K ⊗[k] C.A →ₐ[K] Y.left.functionField :=
    { toRingHom := g.comp e.symm.toAlgHom.toRingHom
      commutes' := fun r ↦ by
        have w : (algHomEquivSpec ((C.res₀ K).restrictScalars k) ≫ j₀) ≫ s =
            algHomEquivSpec (Algebra.TensorProduct.includeLeft : K →ₐ[k] K ⊗[k] C.A) := by
          rw [Category.assoc, hs, ← algHomEquivSpec_comp]
          exact congrArg algHomEquivSpec (AlgHom.ext fun r ↦ (C.res₀ K).commutes r)
        have h := chartFunction_globalScalars w (mem_overlap hj hpb) r
        exact (congrArg (g ∘ e.symm) h.symm).trans ((he _).trans
          (germToFunctionField_globalScalars s.left _ r)) }
  have := functionField_isFractionRing_of_isAffineOpen Y.left _ (isAffineOpen_overlap hj hpb)
  refine ⟨ψ, ⟨(Y.left.germToFunctionField_injective _).comp e.symm.injective, fun z ↦ ?_⟩, he⟩
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective
    Γ(Y.left, openLeft hj ⊓ openRight hj) z
  exact ⟨_, _, congrArg₂ (· / ·) (he a).symm (he b).symm⟩

omit [AlgebraicGeometry.IsIntegral Y.left] in
/-- The identity pulls functions back to their restrictions. -/
theorem appLE_id_left {U V : Y.left.Opens} (h : V ≤ U) :
    (𝟙 Y : Y ⟶ Y).left.appLE U V h = Y.left.presheaf.map (homOfLE h).op := by
  refine Eq.trans ?_ (Category.id_comp (Y.left.presheaf.map (homOfLE h).op))
  exact congrArg (· ≫ Y.left.presheaf.map (homOfLE h).op) (Scheme.Hom.id_app (X := Y.left) U)

variable [Algebra K Y.left.functionField] {ψ : K ⊗[k] C.A →ₐ[K] Y.left.functionField}
  [Nonempty (openLeft hj ⊓ openRight hj : Y.left.Opens)]
  (hψ : ∀ a, ψ (chartFunction _ (mem_overlap hj hpb) a) =
    Y.left.germToFunctionField (openLeft hj ⊓ openRight hj) a)

include hψ

/-- Functions on the first chart are regular at its points. -/
theorem apply_res₀_mem_range {y : Y.left} (hy : y ∈ openLeft hj) (z : K ⊗[k] C.A₀) :
    ψ (C.res₀ K z) ∈ (algebraMap (Y.left.presheaf.stalk y) Y.left.functionField).range := by
  have : IsOpenImmersion j₀.left := hj.left
  have : Nonempty (openLeft hj) := ⟨⟨y, hy⟩⟩
  have hL (x) : j₀.left x ∈ openLeft hj := ⟨x, rfl⟩
  obtain ⟨a, rfl⟩ := (bijective_chartFunction hL fun _ h ↦ h).2 z
  have h := chartFunction_appLE (g := 𝟙 Y) (j := j₀) (φ := (C.res₀ K).restrictScalars k)
    (Category.comp_id _).symm hL (mem_overlap hj hpb) inf_le_left a
  refine ⟨Y.left.presheaf.germ _ y hy a, (Scheme.algebraMap_germ_eq_germToFunctionField Y.left hy
    a).trans (Eq.trans ?_ ((hψ _).symm.trans (congrArg ψ h)))⟩
  rw [appLE_id_left]
  exact (TopCat.Presheaf.germ_res_apply Y.left.presheaf _ _
    (genericPoint_mem (openLeft hj ⊓ openRight hj)) a).symm

/-- Functions on the second chart are regular at its points. -/
theorem apply_res₁_mem_range {y : Y.left} (hy : y ∈ openRight hj) (z : K ⊗[k] C.A₁) :
    ψ (C.res₁ K z) ∈ (algebraMap (Y.left.presheaf.stalk y) Y.left.functionField).range := by
  have : IsOpenImmersion j₁.left := hj.right
  have : Nonempty (openRight hj) := ⟨⟨y, hy⟩⟩
  have hR (x) : j₁.left x ∈ openRight hj := ⟨x, rfl⟩
  obtain ⟨a, rfl⟩ := (bijective_chartFunction hR fun _ h ↦ h).2 z
  have h := chartFunction_appLE (g := 𝟙 Y) (j := j₁) (φ := (C.res₁ K).restrictScalars k)
    (hpb.w.symm.trans (Category.comp_id _).symm) hR (mem_overlap hj hpb) inf_le_right a
  refine ⟨Y.left.presheaf.germ _ y hy a, (Scheme.algebraMap_germ_eq_germToFunctionField Y.left hy
    a).trans (Eq.trans ?_ ((hψ _).symm.trans (congrArg ψ h)))⟩
  rw [appLE_id_left]
  exact (TopCat.Presheaf.germ_res_apply Y.left.presheaf _ _
    (genericPoint_mem (openLeft hj ⊓ openRight hj)) a).symm

end ClassicalLanglands.BunG.TwoChartTorsor
