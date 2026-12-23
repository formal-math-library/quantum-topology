/-
The lattices of an associated bundle on a curve through the rows of the torsor.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Cohomology.AssociatedBundle
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunBundle
import Canon.Lemmas.FurtherProofs.SemistableCriterion.ChartFunctionField

/-!
# The lattices of an associated bundle

Let a torsor on a curve `Y` restrict to those of a two-chart family `T`. The generic fibre of the
bundle of a representation consists of the rows of `T` over the function field, and its stalks are
the lattices of `T`.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.exists_genericFibreEquiv`: the generic fibre.
* `ClassicalLanglands.BunG.TwoChartTorsor.mem_lattice_iff`,
  `ClassicalLanglands.BunG.TwoChartTorsor.exists_fibreEquiv`: the lattices.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits TopologicalSpace
open AlgebraicGeometry AlgebraicSet BeilinsonDrinfeldGrassmannian LanglandsSpectral
open ClassicalLanglands.BunG.Chart ClassicalLanglands.CurveBridge
open ClassicalLanglands.Picard (TwoChartCurve)
open HopfAlgebra (AffineTorsor)
open scoped TensorProduct

/-- Linear maps and generated lattices. -/
theorem CurveField.apply_mem_generatedLattice {k K V V' ι ι' : Type*} [Field k] [Field K]
    [Algebra k K] [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]
    [AddCommGroup V'] [Module k V'] [Module K V'] [IsScalarTower k K V'] (φ : V →ₗ[K] V')
    {w : ι → V} {w' : ι' → V'} (h : ∀ i, ∃ j, φ (w i) = w' j) {x : Place k K} {v : V}
    (hv : v ∈ generatedLattice w x) : φ v ∈ generatedLattice w' x := by
  induction hv using Submodule.span_induction with
  | zero => simp
  | add v v' _ _ hv hv' =>
    rw [map_add]
    exact add_mem hv hv'
  | smul r v _ hv =>
    rw [← algebraMap_smul K r v, map_smul, algebraMap_smul]
    exact Submodule.smul_mem _ r hv
  | mem v hv =>
    obtain ⟨f, hf, i, rfl⟩ := hv
    obtain ⟨j, hj⟩ := h i
    rw [map_smul, hj]
    exact smul_mem_generatedLattice _ hf j

/-- Equivalences and generated lattices. -/
theorem CurveField.apply_mem_generatedLattice_iff {k K V V' ι ι' : Type*} [Field k] [Field K]
    [Algebra k K] [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]
    [AddCommGroup V'] [Module k V'] [Module K V'] [IsScalarTower k K V'] (Φ : V ≃ₗ[K] V')
    {w : ι → V} {w' : ι' → V'} {σ : ι → ι'} (hσ : Function.Surjective σ)
    (h : ∀ i, Φ (w i) = w' (σ i)) {x : Place k K} {v : V} :
    Φ v ∈ generatedLattice w' x ↔ v ∈ generatedLattice w x := by
  refine ⟨fun hv ↦ ?_, apply_mem_generatedLattice Φ.toLinearMap fun i ↦ ⟨_, h i⟩⟩
  rw [← Φ.symm_apply_apply v]
  refine apply_mem_generatedLattice Φ.symm.toLinearMap (fun j ↦ ?_) hv
  obtain ⟨i, rfl⟩ := hσ j
  exact ⟨i, (LinearEquiv.symm_apply_eq Φ).2 (h i).symm⟩

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k K H : Type u} [Field k] [Field K] [Algebra k K] [CommRing H]
  [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {C : TwoChartCurve k} {T : TwoChartTorsor H C K}
  {Y : Over (Spec (CommRingCat.of k))} [AlgebraicGeometry.IsIntegral Y.left]
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y}
  {j₀ : (Spec (.of (K ⊗[k] C.A₀))).asOver (Spec (.of k)) ⟶ Y}
  {j₁ : (Spec (.of (K ⊗[k] C.A₁))).asOver (Spec (.of k)) ⟶ Y}
  (hj : IsOpenPair j₀ j₁) (hpb : IsPullback (algHomEquivSpec ((C.res₀ K).restrictScalars k))
    (algHomEquivSpec ((C.res₁ K).restrictScalars k)) j₀ j₁)
  {q₀ : T.P₀.torsor.tot ⟶ P.tot} {q₁ : T.P₁.torsor.tot ⟶ P.tot}
  (h₀ : IsBaseChange T.P₀.torsor P j₀ q₀) (h₁ : IsBaseChange T.P₁.torsor P j₁ q₁)
  (hw : T.ι₀.specMap ≫ q₀ = T.ι₁.specMap ≫ q₁)
  {V : FDComod.{u, u} k H} {n : ℕ} (b : Module.Basis (Fin n) k V)

include hw in
/-- **The generic fibre of an associated bundle** consists of rows over the field of functions. -/
theorem exists_genericFibreEquiv [IsDedekindDomain (K ⊗[k] C.A₀)] [IsDedekindDomain (K ⊗[k] C.A₁)]
    [IsAlgClosed K]
    [Nonempty (openLeft hj)] [Nonempty (openRight hj)]
    [Nonempty (openLeft hj ⊓ openRight hj : Y.left.Opens)] [Algebra K Y.left.functionField]
    [Algebra k Y.left.functionField] [IsScalarTower k K Y.left.functionField]
    {ψ : K ⊗[k] C.A →ₐ[K] Y.left.functionField} (hψ : TwoChartCurve.IsFunctionField ψ)
    (hψa : ∀ a, ψ (chartFunction _ (mem_overlap hj hpb) a) =
        Y.left.germToFunctionField (openLeft hj ⊓ openRight hj) a)
    (hM : HasFrames (P.associatedBundle V)) :
    ∃ Φ : GenericFibre (P.associatedBundle V) ≃ₗ[Y.left.functionField]
        T.Fibre ψ fun i l ↦ HopfAlgebra.antipode k (FDComod.coeff V b l i),
      (∀ s, Φ (CurveBridge.toFibre (P.associatedBundle V) (openLeft hj) s) =
        T.toFibre₀ ψ _ (bundleRows h₀ (U := openLeft hj) (fun x ↦ ⟨x, rfl⟩) b s)) ∧
      ∀ s, Φ (CurveBridge.toFibre (P.associatedBundle V) (openRight hj) s) =
        T.toFibre₁ ψ _ (bundleRows h₁ (U := openRight hj) (fun x ↦ ⟨x, rfl⟩) b s) := by
  let M := P.associatedBundle V
  let U : Y.left.Opens := openLeft hj ⊓ openRight hj
  have hq := T.ι₀.isBaseChange.comp h₀
  let rows := bundleRows hq (mem_overlap hj hpb) b
  have hrows : Function.Bijective rows := bijective_bundleRows hq (mem_overlap hj hpb) b
    (isOpenImmersion_inter hj hpb) (coe_openLeft_inf_openRight hj hpb).le
  have := P.isQuasicoherent_associatedBundle V
  have hc := (FDComod.isComatrix_coeff V b).transpose_antipode
  let g : Γ(Y.left, U) →+* Y.left.functionField := (Y.left.germToFunctionField U).hom
  have := functionField_isFractionRing_of_isAffineOpen Y.left _ (isAffineOpen_overlap hj hpb)
  have hg (z) : ∃ a b, z = g a / g b := by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective Γ(Y.left, U) z
    exact ⟨a, b, rfl⟩
  let α : Γ(M, U) →+ T.Fibre ψ fun i l ↦ HopfAlgebra.antipode k (FDComod.coeff V b l i) :=
    (T.toFibre ψ _).comp rows
  have hα (a : Γ(Y.left, U)) (s) : α (a • s) = g a • α s := by
    refine (congrArg (T.toFibre ψ _) (bundleRows_smul hq (mem_overlap hj hpb) b a s)).trans ?_
    exact (T.toFibre_smul ψ _ _).trans (congrArg (· • T.toFibre ψ _ (rows s)) (hψa a))
  have hinj : Function.Injective α := (T.toFibre_injective hψ hc).comp hrows.1
  have hspan : Submodule.span Y.left.functionField (Set.range α) = ⊤ := by
    refine top_le_iff.1 (((T.genericHom ψ).span_range_mapRows hc).ge.trans (Submodule.span_mono ?_))
    rintro _ ⟨v, rfl⟩
    obtain ⟨s, rfl⟩ := hrows.2 v
    exact ⟨s, rfl⟩
  obtain ⟨Φ, hΦ⟩ := CurveField.exists_linearEquiv_of_span hg (α := CurveBridge.toFibre M U)
    CurveBridge.toFibre_smul hα (CurveBridge.toFibre_injective hM U) hinj
    (span_range_toFibre (isAffineOpen_overlap hj hpb)) hspan
  refine ⟨Φ, fun s ↦ ?_, fun s ↦ ?_⟩
  · rw [← CurveBridge.toFibre_res (inf_le_left : U ≤ openLeft hj) s, hΦ]
    exact congrArg (T.toFibre ψ _) (bundleRows_map h₀ (U := openLeft hj) (fun x ↦ ⟨x, rfl⟩) b hq
      (mem_overlap hj hpb) T.ι₀ rfl inf_le_left s)
  · rw [← CurveBridge.toFibre_res (inf_le_right : U ≤ openRight hj) s, hΦ]
    exact congrArg (T.toFibre ψ _) (bundleRows_map h₁ (U := openRight hj) (fun x ↦ ⟨x, rfl⟩) b hq
      (mem_overlap hj hpb) T.ι₁ hw.symm inf_le_right s)

include hpb in
/-- The lattices of an associated bundle in its rows over the field of functions. -/
theorem mem_lattice_iff [IsDedekindDomain (K ⊗[k] C.A₀)] [IsDedekindDomain (K ⊗[k] C.A₁)]
    [IsAlgClosed k] [IsAlgClosed K] [Nonempty (openLeft hj)] [Nonempty (openRight hj)]
    [Nonempty (openLeft hj ⊓ openRight hj : Y.left.Opens)]
    (f : Y.left ⟶ Spec (.of K)) [IsSmoothProjectiveCurve f] :
    letI := functionFieldAlgebra f
    letI := fibreModule f (P.associatedBundle V)
    ∀ [Algebra k Y.left.functionField] [IsScalarTower k K Y.left.functionField]
      {ψ : K ⊗[k] C.A →ₐ[K] Y.left.functionField} (_ : TwoChartCurve.IsFunctionField ψ)
      (_ : ∀ a, ψ (chartFunction _ (mem_overlap hj hpb) a) =
        Y.left.germToFunctionField (openLeft hj ⊓ openRight hj) a)
      {Φ : GenericFibre (P.associatedBundle V) ≃ₗ[Y.left.functionField]
        T.Fibre ψ fun i l ↦ HopfAlgebra.antipode k (FDComod.coeff V b l i)}
      (_ : ∀ s, Φ (CurveBridge.toFibre (P.associatedBundle V) (openLeft hj) s) =
        T.toFibre₀ ψ _ (bundleRows h₀ (U := openLeft hj) (fun x ↦ ⟨x, rfl⟩) b s))
      (_ : ∀ s, Φ (CurveBridge.toFibre (P.associatedBundle V) (openRight hj) s) =
        T.toFibre₁ ψ _ (bundleRows h₁ (U := openRight hj) (fun x ↦ ⟨x, rfl⟩) b s)) x v,
      Φ v ∈ T.lattice ψ _ x ↔ v ∈ CurveBridge.lattice f (P.associatedBundle V) x := by
  let _ := functionFieldAlgebra f
  let _ := fibreModule f (P.associatedBundle V)
  have := fibreModule_isScalarTower f (P.associatedBundle V)
  intro _ _ ψ hψ hψa Φ hΦ₀ hΦ₁ x v
  have := P.isQuasicoherent_associatedBundle V
  have hc := (FDComod.isComatrix_coeff V b).transpose_antipode
  obtain ⟨y, rfl⟩ := (placeEquiv f).surjective x
  rcases hj.covers y.1 with hy | hy
  · let g : Spec (.of (K ⊗[k] C.A₀)) ⟶ Y.left := j₀.left
    have : IsOpenImmersion g := hj.left
    have hx : ψ (C.coord K) ∈ (placeEquiv f y).ring :=
      (mem_toPlace_ring_iff f y _).2 (C.res₀_tmul_t K ▸ apply_res₀_mem_range hj hpb hψa hy _)
    rw [T.lattice_eq₀ hx]
    exact (CurveField.apply_mem_generatedLattice_iff Φ (bijective_bundleRows h₀ (U := openLeft hj)
      (fun x ↦ ⟨x, rfl⟩) b hj.left fun _ h ↦ h).2 hΦ₀).trans (SetLike.ext_iff.1
        (lattice_eq_generatedLattice (U := openLeft hj) f (isAffineOpen_opensRange g) hy) v).symm
  · let g : Spec (.of (K ⊗[k] C.A₁)) ⟶ Y.left := j₁.left
    have : IsOpenImmersion g := hj.right
    have hx : (ψ (C.coord K))⁻¹ ∈ (placeEquiv f y).ring :=
      (mem_toPlace_ring_iff f y _).2 (by
        have h := apply_res₁_mem_range hj hpb hψa hy (1 ⊗ₜ C.s)
        rwa [C.res₁_tmul_s, map_units_inv] at h)
    rw [T.lattice_eq₁ hψ hc hx]
    exact (CurveField.apply_mem_generatedLattice_iff Φ (bijective_bundleRows h₁ (U := openRight hj)
      (fun x ↦ ⟨x, rfl⟩) b hj.right fun _ h ↦ h).2 hΦ₁).trans (SetLike.ext_iff.1
        (lattice_eq_generatedLattice (U := openRight hj) f (isAffineOpen_opensRange g) hy) v).symm

include hpb h₀ h₁ hw in
/-- **The lattices of an associated bundle** are those of its rows. -/
theorem exists_fibreEquiv [IsDedekindDomain (K ⊗[k] C.A₀)] [IsDedekindDomain (K ⊗[k] C.A₁)]
    [IsAlgClosed k] [IsAlgClosed K] [Nonempty (openLeft hj)] [Nonempty (openRight hj)]
    (s : Y ⟶ (Spec (.of K)).asOver (Spec (.of k))) [IsSmoothProjectiveCurve (k := K) s.left]
    (hs : j₀ ≫ s = algHomEquivSpec Algebra.TensorProduct.includeLeft)
    (hM : HasFrames (P.associatedBundle V)) :
    letI := functionFieldAlgebra (k := K) s.left
    letI := fibreModule (k := K) s.left (P.associatedBundle V)
    ∀ [Algebra k Y.left.functionField] [IsScalarTower k K Y.left.functionField],
    ∃ (ψ : K ⊗[k] C.A →ₐ[K] Y.left.functionField)
      (Φ : GenericFibre (P.associatedBundle V) ≃ₗ[Y.left.functionField]
        T.Fibre ψ fun i l ↦ HopfAlgebra.antipode k (FDComod.coeff V b l i)),
      TwoChartCurve.IsFunctionField ψ ∧ ∀ x v, Φ v ∈ T.lattice ψ _ x ↔
        v ∈ CurveBridge.lattice (k := K) s.left (P.associatedBundle V) x := by
  let _ := functionFieldAlgebra (k := K) s.left
  let _ := fibreModule (k := K) s.left (P.associatedBundle V)
  intro _ _
  have : Nonempty (openLeft hj ⊓ openRight hj : Y.left.Opens) :=
    ⟨⟨_, genericPoint_mem _, genericPoint_mem _⟩⟩
  obtain ⟨ψ, hψ, hψa⟩ := exists_isFunctionField hj hpb s hs
  obtain ⟨Φ, hΦ₀, hΦ₁⟩ := exists_genericFibreEquiv hj hpb h₀ h₁ hw b hψ hψa hM
  exact ⟨ψ, Φ, hψ, mem_lattice_iff hj hpb h₀ h₁ b (k := k) (K := K) s.left hψ hψa hΦ₀ hΦ₁⟩

end ClassicalLanglands.BunG.TwoChartTorsor
