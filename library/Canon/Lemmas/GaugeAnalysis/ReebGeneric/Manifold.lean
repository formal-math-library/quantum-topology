/-
Contact manifolds as contact submanifolds of Euclidean spaces.
-/
import Canon.Lemmas.GaugeAnalysis.ReebGeneric.Generic
import Canon.Lemmas.Manifold.DifferentialForm.FunctionWedge
import Canon.Lemmas.Manifold.DifferentialForm.Local
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.SmoothRetraction
import Canon.Lemmas.Manifold3.ReebVector
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# The Reeb flow of an embedded contact manifold

An embedding with a retraction makes a closed contact three-manifold a contact model in a
Euclidean space, whose flows give the Reeb flows of the positive multiples of the form.

## Main results

* `GaugeAnalysis.ReebGeneric.exists_contactModel`.
* `GaugeAnalysis.ReebGeneric.isNondegenerateReeb_of_model`.
-/

open Set Filter Topology Function Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

universe u

namespace GaugeAnalysis.ReebGeneric

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- A positive multiple of a contact form is one. -/
theorem isContactForm_smul (hα : Manifold3.IsContactForm o α) {g : M → ℝ}
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) (hpos : ∀ x, 0 < g x) :
    Manifold3.IsContactForm o fun x => g x • α x := by
  refine ⟨hα.1.fun_smul hg, fun x b hb => ?_⟩
  have hp := hα.2 x b hb
  let e := fun k => b (finCongr finrank_euclideanSpace_fin.symm k)
  rw [show (fun i => b (finCongr finrank_euclideanSpace_fin.symm i)) = ![e 0, e 1, e 2] by
    funext i; fin_cases i <;> rfl, Manifold.wedgeOne_apply_two] at hp ⊢
  rw [Manifold.extDeriv_fun_smul hg hα.1]
  simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, Manifold.wedgeOne_apply_one,
    ContinuousLinearMap.mul_apply', smul_eq_mul] at hp ⊢
  exact lt_of_lt_of_eq (mul_pos (mul_pos (hpos x) (hpos x)) hp) (by ring)

variable {N : ℕ} {ι : M → EuclideanSpace ℝ (Fin N)} {r : EuclideanSpace ℝ (Fin N) → M}
  {U : Set (EuclideanSpace ℝ (Fin N))}

/-- Covectors as alternating one-forms. -/
def oneForm (N : ℕ) : (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) ≃ₗᵢ[ℝ]
    EuclideanSpace ℝ (Fin N) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)

/-- The derivative of a map into a Euclidean space, between the model spaces. -/
def tangentMapCLM (ι : M → EuclideanSpace ℝ (Fin N)) (x : M) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  show EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin N) from mfderiv (𝓡 3) (𝓡 N) ι x

/-- The derivative of the retraction, between the model spaces. -/
def retractionCLM (r : EuclideanSpace ℝ (Fin N) → M) (z : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  show EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡 N) (𝓡 3) r z

omit [IsManifold (𝓡 3) ∞ M] in
/-- The retraction's derivative undoes that of the embedding. -/
theorem retractionCLM_tangentMapCLM (hι : ContMDiff (𝓡 3) (𝓡 N) ∞ ι) (hU : IsOpen U)
    (hr : ContMDiffOn (𝓡 N) (𝓡 3) ∞ r U) (hmem : ∀ x, ι x ∈ U) (hri : ∀ x, r (ι x) = x) (x : M)
    (v : EuclideanSpace ℝ (Fin 3)) :
    retractionCLM r (ι x) (tangentMapCLM ι x v) = v := by
  have h := mfderiv_comp x ((hr.contMDiffAt (hU.mem_nhds (hmem x))).mdifferentiableAt (by simp))
    (hι.mdifferentiableAt (by simp))
  rw [show r ∘ ι = id from funext hri, mfderiv_id] at h
  exact (DFunLike.congr_fun h v).symm

/-- The scaled form pulls back to the multiple of the form. -/
theorem form_pullback {C : ContactModel (EuclideanSpace ℝ (Fin N))}
    (hι : ContMDiff (𝓡 3) (𝓡 N) ∞ ι)
    (hform : ∀ x v, C.form (ι x) (tangentMapCLM ι x v) = α x fun _ => v)
    (G : SmoothFun (EuclideanSpace ℝ (Fin N))) (x : M) (v w : EuclideanSpace ℝ (Fin 3)) :
    C.scaled G (ι x) (tangentMapCLM ι x v) = Real.exp (G (ι x)) * α x (fun _ => v) ∧
      formDeriv (C.scaled G) (ι x) (tangentMapCLM ι x v) (tangentMapCLM ι x w) =
        Manifold.extDeriv (𝓡 3) (fun y => Real.exp (G (ι y)) • α y) x ![v, w] := by
  refine ⟨by simp [ContactModel.scaled, hform], ?_⟩
  set η : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) [⋀^Fin 1]→L[ℝ] ℝ :=
    fun z => oneForm N (C.scaled G z) with hη
  have hηs : ContDiff ℝ ∞ η :=
    (oneForm N).contDiff.comp (C.contDiff_scaled G)
  have hsm : Manifold.IsSmoothForm (𝓡 N) (M := EuclideanSpace ℝ (Fin N)) η :=
    (Manifold.isSmoothForm_self_iff η).2 hηs
  have hpb : Manifold.pullback (𝓡 3) (𝓡 N) ι η = fun y => Real.exp (G (ι y)) • α y := by
    funext y
    refine ContinuousAlternatingMap.ext_fin_one (E := EuclideanSpace ℝ (Fin 3)) fun u => ?_
    have e : α y ![u] = α y fun _ => u := congrArg _ (by funext i; fin_cases i; rfl)
    show C.scaled G (ι y) (tangentMapCLM ι y u) = Real.exp (G (ι y)) * α y ![u]
    simp only [ContactModel.scaled, smul_apply, smul_eq_mul, hform]
    exact congrArg _ e.symm
  rw [← hpb, Manifold.extDeriv_pullback hsm hι]
  have hd : ∀ a, fderiv ℝ (fun z => η z ![a]) (ι x) =
      (ContinuousLinearMap.apply ℝ ℝ a).comp (fderiv ℝ (C.scaled G) (ι x)) := fun a => by
    have h := (ContinuousLinearMap.apply ℝ ℝ a).hasFDerivAt.comp (ι x)
      ((C.contDiff_scaled G).differentiable (by simp) (ι x)).hasFDerivAt
    exact h.fderiv
  have key := Manifold.extDeriv_oneForm_apply (hηs.differentiable (by simp) (ι x))
    (tangentMapCLM ι x v) (tangentMapCLM ι x w)
  rw [hd, hd] at key
  have e2 : (fun i => tangentMapCLM ι x ((![v, w] : Fin 2 → EuclideanSpace ℝ (Fin 3)) i)) =
      ![tangentMapCLM ι x v, tangentMapCLM ι x w] := by funext i; fin_cases i <;> rfl
  refine (key.symm.trans ?_)
  show _ = Manifold.extDeriv (𝓡 N) (M := EuclideanSpace ℝ (Fin N)) η (ι x)
    (fun i => tangentMapCLM ι x ((![v, w] : Fin 2 → EuclideanSpace ℝ (Fin 3)) i))
  rw [e2]
  rfl

/-- A closed contact manifold is a contact model in a Euclidean space. -/
theorem exists_contactModel [T2Space M] [CompactSpace M] [Nonempty M]
    (hα : Manifold3.IsContactForm o α) :
    ∃ (N : ℕ) (ι : M → EuclideanSpace ℝ (Fin N)) (r : EuclideanSpace ℝ (Fin N) → M)
      (U : Set (EuclideanSpace ℝ (Fin N))) (C : ContactModel (EuclideanSpace ℝ (Fin N))),
      ContMDiff (𝓡 3) (𝓡 N) ∞ ι ∧ IsOpen U ∧ ContMDiffOn (𝓡 N) (𝓡 3) ∞ r U ∧ (∀ x, ι x ∈ U) ∧
        (∀ x, r (ι x) = x) ∧ C.carrier = range ι ∧
        (∀ x v, C.Tangent (ι x) (tangentMapCLM ι x v)) ∧
        ∀ x v, C.form (ι x) (tangentMapCLM ι x v) = α x fun _ => v := by
  obtain ⟨N, ι, hι, hemb, hd⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 3) (M := M)
  obtain ⟨U, r, hU, hr, hmem, hri⟩ :=
    Manifold.exists_smooth_retraction_of_embedding hι hemb.injective hd
  have hcpt : IsCompact (range ι) := isCompact_range hι.continuous
  obtain ⟨χ, hχ, -, hχU, hχ1⟩ := exists_cutoff hcpt hU (range_subset_iff.2 hmem)
  set proj := fun z => χ z • ι (r z)
  set lam := fun z => χ z • (oneForm N).symm
    (show EuclideanSpace ℝ (Fin N) [⋀^Fin 1]→L[ℝ] ℝ from
      Manifold.pullback (𝓡 N) (𝓡 3) r α z)
  have hproj : ContDiff ℝ ∞ proj := by
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases hz : z ∈ tsupport χ
    · refine hχ.contDiffAt.smul (contMDiffAt_iff_contDiffAt.1 ?_)
      exact hι.contMDiffAt.comp z (hr.contMDiffAt (hU.mem_nhds (hχU hz)))
    · refine ContDiffAt.congr_of_eventuallyEq (f := fun _ => 0) contDiffAt_const ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with y hy
      simp [proj, hy]
  have hlam : ContDiff ℝ ∞ lam := by
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases hz : z ∈ tsupport χ
    · have hs : ∀ᶠ y in 𝓝 z, ContMDiffAt (𝓡 N) (𝓡 3) ∞ r y :=
        eventually_of_mem (hU.mem_nhds (hχU hz)) fun y hy => hr.contMDiffAt (hU.mem_nhds hy)
      have h := Manifold.contDiffWithinAt_formInChart_pullback (I := 𝓡 N) hs
        (hα.1.contDiffWithinAt (r z))
      rw [Manifold.formInChart_modelSpace] at h
      simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq,
        modelWithCornersSelf_coe_symm, modelWithCornersSelf_coe, range_id] at h
      exact hχ.contDiffAt.smul
        ((oneForm N).symm.contDiff.contDiffAt.comp z h)
    · refine ContDiffAt.congr_of_eventuallyEq (f := fun _ => 0) contDiffAt_const ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with y hy
      simp [lam, hy]
  set W := U ∩ interior {z | χ z = 1}
  have hW : IsOpen W := hU.inter isOpen_interior
  have hWmem : ∀ x, ι x ∈ W := fun x =>
    ⟨hmem x, mem_interior_iff_mem_nhds.2 (hχ1 _ (mem_range_self x))⟩
  have hpW : ∀ z ∈ W, proj z = ι (r z) := fun z hz => by
    simp [proj, show χ z = 1 from interior_subset (s := {z | χ z = 1}) hz.2]
  have hP : ∀ x v, fderiv ℝ proj (ι x) v = tangentMapCLM ι x (retractionCLM r (ι x) v) := by
    intro x v
    have heq : proj =ᶠ[𝓝 (ι x)] ι ∘ r := eventually_of_mem (hW.mem_nhds (hWmem x)) hpW
    rw [Filter.EventuallyEq.fderiv_eq heq, ← mfderiv_eq_fderiv]
    rw [mfderiv_comp (ι x) (hι.mdifferentiableAt (by simp))
      ((hr.contMDiffAt (hU.mem_nhds (hmem x))).mdifferentiableAt (by simp))]
    have hcg : ∀ y, y = x → mfderiv (𝓡 3) (𝓡 N) ι y (retractionCLM r (ι x) v) =
        tangentMapCLM ι x (retractionCLM r (ι x) v) := by rintro y rfl; rfl
    exact hcg _ (hri x)
  have hleft := retractionCLM_tangentMapCLM hι hU hr hmem hri
  have htan : ∀ x v, fderiv ℝ proj (ι x) (tangentMapCLM ι x v) = tangentMapCLM ι x v := by
    intro x v; rw [hP, hleft]
  have hform : ∀ x v, lam (ι x) (tangentMapCLM ι x v) = α x fun _ => v := by
    intro x v
    have h1 : χ (ι x) = 1 := (hχ1 _ (mem_range_self x)).self_of_nhds
    have hcg : ∀ y, y = x → (α y fun _ => retractionCLM r (ι x) (tangentMapCLM ι x v)) =
        α x fun _ => v := by rintro y rfl; rw [hleft]
    simp only [lam, h1, one_smul]
    exact hcg _ (hri x)
  have hsymm : ∀ x u, fderiv ℝ proj (ι x) u = u → ∃ v, tangentMapCLM ι x v = u :=
    fun x u hu => ⟨retractionCLM r (ι x) u, (hP x u).symm.trans hu⟩
  -- the exterior derivative of the extended form
  have hdform : ∀ x v w, formDeriv lam (ι x) (tangentMapCLM ι x v) (tangentMapCLM ι x w) =
      Manifold.extDeriv (𝓡 3) α x ![v, w] := by
    intro x v w
    set η : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) [⋀^Fin 1]→L[ℝ] ℝ :=
      fun z => oneForm N (lam z)
    have hηs : ContDiff ℝ ∞ η :=
      (oneForm N).contDiff.comp hlam
    have hpb : Manifold.pullback (𝓡 3) (𝓡 N) ι η = α := by
      funext y
      refine ContinuousAlternatingMap.ext_fin_one (E := EuclideanSpace ℝ (Fin 3))
        fun u => ?_
      have e : α y ![u] = α y fun _ => u := congrArg _ (by funext i; fin_cases i; rfl)
      exact (hform y u).trans e.symm
    have hd' : ∀ a, fderiv ℝ (fun z => η z ![a]) (ι x) =
        (ContinuousLinearMap.apply ℝ ℝ a).comp (fderiv ℝ lam (ι x)) := fun a =>
      ((ContinuousLinearMap.apply ℝ ℝ a).hasFDerivAt.comp (ι x)
        (hlam.differentiable (by simp) (ι x)).hasFDerivAt).fderiv
    have key := Manifold.extDeriv_oneForm_apply (hηs.differentiable (by simp) (ι x))
      (tangentMapCLM ι x v) (tangentMapCLM ι x w)
    rw [hd', hd'] at key
    rw [← hpb, Manifold.extDeriv_pullback ((Manifold.isSmoothForm_self_iff η).2 hηs) hι]
    refine key.symm.trans ?_
    show _ = Manifold.extDeriv (𝓡 N) (M := EuclideanSpace ℝ (Fin N)) η (ι x)
      (fun i => tangentMapCLM ι x ((![v, w] : Fin 2 → EuclideanSpace ℝ (Fin 3)) i))
    rw [show (fun i => tangentMapCLM ι x ((![v, w] : Fin 2 → EuclideanSpace ℝ (Fin 3)) i)) =
      ![tangentMapCLM ι x v, tangentMapCLM ι x w] by funext i; fin_cases i <;> rfl]
    rfl
  let C : ContactModel (EuclideanSpace ℝ (Fin N)) :=
    { carrier := range ι
      proj := proj
      nhd := W
      form := lam
      isCompact_carrier := hcpt
      contDiff_proj := hproj
      isOpen_nhd := hW
      subset_nhd := range_subset_iff.2 hWmem
      proj_mem := fun z hz => (hpW z hz).symm ▸ mem_range_self _
      proj_eq := by rintro _ ⟨x, rfl⟩; rw [hpW _ (hWmem x), hri]
      contDiff_form := hlam
      finrank_tangent := by
        rintro _ ⟨x, rfl⟩
        have e : (fderiv ℝ proj (ι x)).range = (tangentMapCLM ι x).range := by
          apply le_antisymm
          · rintro _ ⟨v, rfl⟩; exact ⟨retractionCLM r (ι x) v, (hP x v).symm⟩
          · rintro _ ⟨v, rfl⟩; exact ⟨tangentMapCLM ι x v, htan x v⟩
        rw [e, LinearMap.finrank_range_of_inj
          (LeftInverse.injective (g := retractionCLM r (ι x)) (hleft x)),
          finrank_euclideanSpace_fin]
      eq_zero := by
        rintro _ ⟨x, rfl⟩ u hu h0 hd0
        obtain ⟨v, rfl⟩ := hsymm x u hu
        obtain ⟨Ω, b, hb, hΩ⟩ := Manifold3.Reeb.exists_wedge hα x
        have hv : v = 0 := Manifold3.Reeb.eq_zero_of_wedge_ne_zero (fun p => α x fun _ => p)
          (Manifold.extDeriv (𝓡 3) α x) Ω hΩ b hb.ne' v ((hform x v).symm.trans h0) fun w =>
            (hdform x v w).symm.trans (hd0 _ (htan x w))
        rw [hv, map_zero]
      exists_reeb := by
        rintro _ ⟨x, rfl⟩
        obtain ⟨R, ⟨hR1, hR2⟩, -⟩ := Manifold3.Reeb.existsUnique_isReebVector hα x
        refine ⟨tangentMapCLM ι x R, htan x R, (hform x R).trans hR1, fun v hv => ?_⟩
        obtain ⟨w, rfl⟩ := hsymm x v hv
        exact (hdform x R w).trans (hR2 w) }
  exact ⟨N, ι, r, U, C, hι, hU, hr, hmem, hri, rfl, htan, hform⟩

/-- A nondegenerate function on the model gives a nondegenerate multiple of the form. -/
theorem isNondegenerateReeb_of_model (hι : ContMDiff (𝓡 3) (𝓡 N) ∞ ι) (hU : IsOpen U)
    (hr : ContMDiffOn (𝓡 N) (𝓡 3) ∞ r U) (hmem : ∀ x, ι x ∈ U) (hri : ∀ x, r (ι x) = x)
    {C : ContactModel (EuclideanSpace ℝ (Fin N))} (hS : C.carrier = range ι)
    (htan : ∀ x v, C.Tangent (ι x) (tangentMapCLM ι x v))
    (hform : ∀ x v, C.form (ι x) (tangentMapCLM ι x v) = α x fun _ => v)
    (G : SmoothFun (EuclideanSpace ℝ (Fin N)))
    (hG : ∀ z ∈ C.carrier, ∀ T : ℝ, T ≠ 0 → C.flow G T z = z →
      ∀ v, C.InKernel z v → C.flowDeriv G T z v = v → v = 0) :
    Manifold3.IsNondegenerateReeb fun x => Real.exp (G (ι x)) • α x := by
  set φ : ℝ → M → M := fun t x => r (C.flow G t (ι x))
  have hmemS : ∀ x, ι x ∈ C.carrier := fun x => hS.symm ▸ mem_range_self x
  have hιφ : ∀ t x, ι (φ t x) = C.flow G t (ι x) := by
    intro t x
    obtain ⟨y, hy⟩ : C.flow G t (ι x) ∈ range ι := hS ▸ C.flow_mem G (hmemS x) t
    simp only [φ, ← hy, hri]
  have hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => φ p.1 p.2 := by
    refine hr.comp_contMDiff ((C.contDiff_flow G).contMDiff.comp
      (contMDiff_fst.prodMk_space (hι.comp contMDiff_snd))) fun p => ?_
    show C.flow G p.1 (ι p.2) ∈ U
    rw [← hιφ]
    exact hmem _
  have hleft := retractionCLM_tangentMapCLM hι hU hr hmem hri
  refine ⟨φ, ⟨hφ, fun x => by simp [φ, C.flow_zero, hri], fun x => ?_⟩,
    fun x T hT hp v hv hfix => ?_⟩
  · have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun t => φ t x :=
      hφ.comp (contMDiff_id.prodMk contMDiff_const)
    refine ⟨hγ.mdifferentiable (by simp), fun t => ?_⟩
    set u : EuclideanSpace ℝ (Fin 3) :=
      (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => φ t x) t) 1
    have hu : tangentMapCLM ι (φ t x) u = C.field G (ι (φ t x)) := by
      have h := mfderiv_comp t (hι.mdifferentiableAt (by simp) (x := φ t x))
        (hγ.mdifferentiableAt (by simp))
      rw [show ι ∘ (fun t => φ t x) = fun t => C.flow G t (ι x) from funext fun t => hιφ t x,
        mfderiv_eq_fderiv, (C.hasDerivAt_flow G t (ι x)).hasFDerivAt.fderiv] at h
      have h1 := DFunLike.congr_fun h (1 : ℝ)
      rw [hιφ]
      refine h1.symm.trans ?_
      exact one_smul ℝ _
    obtain ⟨h1, -⟩ := form_pullback hι hform G (φ t x) u u
    rw [hu, C.scaled_field G (hmemS _)] at h1
    refine ⟨h1.symm, fun w => ?_⟩
    obtain ⟨-, h2⟩ := form_pullback hι hform G (φ t x) u w
    rw [hu] at h2
    exact h2.symm.trans (C.formDeriv_scaled_field G.smooth (hmemS _) (htan _ _))
  · have hp' : C.flow G T (ι x) = ι x := by rw [← hιφ, hp]
    have hv' : C.InKernel (ι x) (tangentMapCLM ι x v) := by
      refine ⟨htan x v, ?_⟩
      rw [hform]
      exact (mul_eq_zero.1 hv).resolve_left (Real.exp_ne_zero _)
    have hd : tangentMapCLM ι (φ T x) (Manifold3.flowDifferential φ T x v) =
        C.flowDeriv G T (ι x) (tangentMapCLM ι x v) := by
      have hφT : ContMDiff (𝓡 3) (𝓡 3) ∞ (φ T) := hφ.comp (contMDiff_const.prodMk contMDiff_id)
      have h1 := mfderiv_comp x (hι.mdifferentiableAt (by simp) (x := φ T x))
        (hφT.mdifferentiableAt (by simp))
      have h2 := mfderiv_comp x (g := C.flow G T) (I' := 𝓡 N) (I'' := 𝓡 N)
        ((C.contDiff_flow_time G T).contMDiff.mdifferentiableAt (by simp))
        (hι.mdifferentiableAt (by simp) (x := x))
      rw [show ι ∘ φ T = C.flow G T ∘ ι from funext fun y => hιφ T y, h2, mfderiv_eq_fderiv] at h1
      exact (DFunLike.congr_fun h1 v).symm
    rw [hfix, hp] at hd
    have h0 := hG _ (hmemS x) T hT hp' _ hv' hd.symm
    have := congrArg (retractionCLM r (ι x)) h0
    rwa [hleft, map_zero] at this

end GaugeAnalysis.ReebGeneric
