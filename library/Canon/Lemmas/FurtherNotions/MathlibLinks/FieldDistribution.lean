import Canon.Lemmas.Analysis.JetBoundedForm
import Canon.Lemmas.FieldTheory.BV.Euclidean.Estimate
import Canon.Lemmas.FieldTheory.BV.Quantum.TestFunctional
import Mathlib.Analysis.Distribution.Distribution

/-!
# Functionals on fields and Mathlib's distributions

On a power of Euclidean space the functionals on fields (`BVTheory.IsDistribution`), whose
continuity is asked on smooth families, are the continuous linear forms on Mathlib's space of
test functions that see only the projection to the bundle.

## Main results

* `FurtherNotions.MathlibLinks.exists_bijective_testFunction`
* `FurtherNotions.MathlibLinks.exists_distribution`
-/

open scoped Manifold ContDiff Topology Distributions
open Set TopologicalSpace BVTheory

namespace FurtherNotions.MathlibLinks

variable {n k : ℕ} {E : FieldBundle n (EuclideanSpace ℝ (Fin n))} {F : Functional E k}

/-- Mathlib's test functions are test kernels. -/
theorem isTestKernel_testFunction
    (φ : 𝓓((⊤ : Opens (Fin k → EuclideanSpace ℝ (Fin n))), (Fin k → Fin E.size) → ℝ)) :
    IsTestKernel (E := E) (k := k) φ :=
  ⟨isSmoothKernel_iff_contDiff.2 φ.contDiff, φ.hasCompactSupport⟩

/-- On the test functions with support in a compact set a functional is continuous. -/
theorem continuous_comp_ofSupportedIn (hF : IsDistribution F)
    {K : Compacts (Fin k → EuclideanSpace ℝ (Fin n))}
    (hK : (K : Set (Fin k → EuclideanSpace ℝ (Fin n))) ⊆
      (⊤ : Opens (Fin k → EuclideanSpace ℝ (Fin n)))) :
    Continuous ((fun φ : 𝓓((⊤ : Opens (Fin k → EuclideanSpace ℝ (Fin n))),
      (Fin k → Fin E.size) → ℝ) => F φ) ∘ TestFunction.ofSupportedIn hK) := by
  have ht (φ : 𝓓_{K}(Fin k → EuclideanSpace ℝ (Fin n), (Fin k → Fin E.size) → ℝ)) :
      IsTestKernel (E := E) (k := k) φ := isTestKernel_testFunction (.ofSupportedIn hK φ)
  obtain ⟨χ, hχ, hc, -, h1⟩ := exists_pow_cutoff (n := n) K.isCompact isOpen_univ (subset_univ _)
  obtain ⟨hχF, hsub⟩ := hF.cutoff_spec hχ hc
  obtain ⟨L, -, -, N, C, hC, hb⟩ := hχF.exists_bound
    (hc.of_isClosed_subset (isClosed_distSupport _) (hsub.trans inter_subset_right)) isOpen_univ
    (subset_univ _)
  refine (ContDiffMapSupportedIn.mkCLMtoNormedSpace (𝕜 := ℝ) (fun φ => F φ)
    (fun φ ψ => hF.map_add _ _ ((ht φ).isAdmissible F) ((ht ψ).isAdmissible F))
    (fun c φ => hF.map_smul c _ ((ht φ).isAdmissible F))
    ⟨Finset.range (N + 1), C, hC, fun φ => ?_⟩).continuous
  have e : mulFunctional χ F φ = F φ := by
    rw [mulFunctional_apply (ht φ).1]
    exact hF.apply_mul_fun_of_isAdmissible ((ht φ).isAdmissible F) hχ fun x hx =>
      h1 x (φ.tsupport_subset hx.1)
  rw [← e]
  refine hb φ (ht φ).1 _ (apply_nonneg _ _) fun i hi x _ => ?_
  exact (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ).trans
    (Finset.le_sup (f := fun i => N[ℝ]_{K, i}) (Finset.mem_range.2 (by omega)) φ)

/-- A test kernel is one of Mathlib's test functions. -/
theorem exists_testFunction {s : Kernel E k} (hs : IsTestKernel s) :
    ∃ φ : 𝓓((⊤ : Opens (Fin k → EuclideanSpace ℝ (Fin n))), (Fin k → Fin E.size) → ℝ), ⇑φ = s :=
  ⟨⟨s, isSmoothKernel_iff_contDiff.1 hs.1, hs.2, subset_univ _⟩, rfl⟩

open scoped Classical in
/-- The form on arrays given by a form on test functions; it is zero on the other arrays. -/
noncomputable def formOfTestFunction
    (T : 𝓓((⊤ : Opens (Fin k → EuclideanSpace ℝ (Fin n))), (Fin k → Fin E.size) → ℝ) →L[ℝ] ℝ) :
    Functional E k :=
  fun s => if h : IsTestKernel s then T (exists_testFunction h).choose else 0

/-- Its value on a test function. -/
theorem formOfTestFunction_apply
    (T : 𝓓((⊤ : Opens (Fin k → EuclideanSpace ℝ (Fin n))), (Fin k → Fin E.size) → ℝ) →L[ℝ] ℝ)
    (φ : 𝓓((⊤ : Opens (Fin k → EuclideanSpace ℝ (Fin n))), (Fin k → Fin E.size) → ℝ)) :
    formOfTestFunction T φ = T φ := by
  rw [formOfTestFunction, dif_pos (isTestKernel_testFunction φ)]
  exact congrArg T (DFunLike.coe_injective
    (exists_testFunction (isTestKernel_testFunction φ)).choose_spec)

/-- A continuous linear form on test functions is smooth on families of test functions with
locally uniform compact support. -/
theorem isTestFunctional_formOfTestFunction
    (T : 𝓓((⊤ : Opens (Fin k → EuclideanSpace ℝ (Fin n))), (Fin k → Fin E.size) → ℝ) →L[ℝ] ℝ)
    (hT : ∀ φ ψ : 𝓓((⊤ : Opens (Fin k → EuclideanSpace ℝ (Fin n))), (Fin k → Fin E.size) → ℝ),
      ⇑ψ = E.projectKernel φ → T ψ = T φ) :
    IsTestFunctional (formOfTestFunction T) := by
  have hadd (s t : Kernel E k) (hs : IsTestKernel s) (ht : IsTestKernel t) :
      formOfTestFunction T (s + t) = formOfTestFunction T s + formOfTestFunction T t := by
    obtain ⟨φ, rfl⟩ := exists_testFunction hs
    obtain ⟨ψ, rfl⟩ := exists_testFunction ht
    rw [formOfTestFunction_apply, formOfTestFunction_apply, ← map_add]
    exact formOfTestFunction_apply T (φ + ψ)
  have hsmul (c : ℝ) (s : Kernel E k) (hs : IsTestKernel s) :
      formOfTestFunction T (c • s) = c * formOfTestFunction T s := by
    obtain ⟨φ, rfl⟩ := exists_testFunction hs
    rw [formOfTestFunction_apply, ← smul_eq_mul, ← map_smul]
    exact formOfTestFunction_apply T (c • φ)
  refine ⟨hadd, hsmul, fun s hs => ?_, fun m σ hσ hloc => contDiff_iff_contDiffAt.2 fun t₀ => ?_⟩
  · obtain ⟨φ, rfl⟩ := exists_testFunction hs
    obtain ⟨ψ, hψ⟩ := exists_testFunction hs.projectKernel
    rw [formOfTestFunction_apply, ← hT φ ψ hψ, ← formOfTestFunction_apply, hψ]
  obtain ⟨V, hV, C, hC, hVC⟩ := hloc t₀
  obtain ⟨χ, hχ, hc, -, h1⟩ := exists_pow_cutoff (n := n) hC isOpen_univ (subset_univ _)
  have hχd : ContDiff ℝ ∞ χ := contMDiff_pow_iff_contDiff.1 hχ
  let K : Compacts (Fin k → EuclideanSpace ℝ (Fin n)) := ⟨tsupport χ, hc⟩
  have hK : (K : Set (Fin k → EuclideanSpace ℝ (Fin n))) ⊆
    (⊤ : Opens (Fin k → EuclideanSpace ℝ (Fin n))) := subset_univ _
  let TK : 𝓓_{K}(Fin k → EuclideanSpace ℝ (Fin n), (Fin k → Fin E.size) → ℝ) →L[ℝ] ℝ :=
    T.comp (TestFunction.ofSupportedInCLM ℝ hK)
  obtain ⟨S, B, -, hB⟩ := Seminorm.bound_of_continuous
    (ContDiffMapSupportedIn.withSeminorms ℝ (Fin k → EuclideanSpace ℝ (Fin n))
      ((Fin k → Fin E.size) → ℝ) ⊤ K) ((normSeminorm ℝ ℝ).comp TK.toLinearMap)
    (continuous_norm.comp TK.continuous)
  obtain ⟨A, hA, hAb⟩ := exists_cutoff_jet_bound (V := (Fin k → Fin E.size) → ℝ) hχd hc (S.sup id)
  have hg {g : Kernel E k} (hg : ContDiff ℝ ∞ g) : IsTestKernel (χ • g : Kernel E k) :=
    (isSmoothKernel_iff_contDiff.2 hg).isTestKernel_mul_fun hχ hc
  have key := JetBoundedForm.contDiff_apply_family (H := fun g => formOfTestFunction T (χ • g))
    (L := tsupport χ) (N := S.sup id) (K := B * A) hc (mul_nonneg B.2 hA.le)
    (fun g g' h h' => by
      rw [smul_add, hadd _ _ (hg h) (hg h')])
    (fun c g h => by
      rw [smul_comm, hsmul _ _ (hg h)])
    (fun g h c hc0 hb => by
      let φ : 𝓓_{K}(Fin k → EuclideanSpace ℝ (Fin n), (Fin k → Fin E.size) → ℝ) :=
        ⟨χ • g, isSmoothKernel_iff_contDiff.1 (hg h).1, fun x hx => by
          simp [image_eq_zero_of_notMem_tsupport hx]⟩
      have e : formOfTestFunction T (χ • g) = TK φ :=
        formOfTestFunction_apply T (.ofSupportedIn hK φ)
      rw [e, mul_assoc]
      refine (hB φ).trans (mul_le_mul_of_nonneg_left ?_ B.2)
      have hAc : 0 ≤ A * c := mul_nonneg hA.le hc0
      exact Seminorm.finset_sup_apply_le hAc fun i hi =>
        (ContDiffMapSupportedIn.seminorm_top_le_iff ℝ hAc i φ).2 fun x _ =>
          hAb g h c hc0 hb i (Finset.le_sup (f := id) hi) x)
    (contMDiff_family_iff_contDiff.1 hσ)
  refine (key.contDiffAt (x := t₀)).congr_of_eventuallyEq ?_
  filter_upwards [hV] with t ht
  congr 1
  funext x
  by_cases hx : x ∈ tsupport (σ t)
  · simp [(h1 x (hVC t ht hx)).eq_of_nhds]
  · simp [image_eq_zero_of_notMem_tsupport hx]

/-- **Functionals on fields are the continuous linear forms on test functions** that see only the
projection to the bundle. So continuity on smooth families is continuity for Mathlib's topology on
test functions, and a functional is determined by its values on them. -/
theorem exists_bijective_testFunction :
    ∃ Φ : {F : Functional E k // IsDistribution F} →
        {T : 𝓓((⊤ : Opens (Fin k → EuclideanSpace ℝ (Fin n))), (Fin k → Fin E.size) → ℝ) →L[ℝ] ℝ //
          ∀ φ ψ : 𝓓((⊤ : Opens (Fin k → EuclideanSpace ℝ (Fin n))), (Fin k → Fin E.size) → ℝ),
            ⇑ψ = E.projectKernel φ → T ψ = T φ},
      Function.Bijective Φ ∧ ∀ F φ, (Φ F).1 φ = F.1 φ := by
  refine ⟨fun F => ⟨TestFunction.mkCLM ℝ (fun φ => F.1 φ)
    (fun φ ψ => F.2.map_add _ _ ((isTestKernel_testFunction φ).isAdmissible F.1)
      ((isTestKernel_testFunction ψ).isAdmissible F.1))
    (fun c φ => F.2.map_smul c _ ((isTestKernel_testFunction φ).isAdmissible F.1))
    fun K hK => continuous_comp_ofSupportedIn F.2 hK, fun φ ψ h => ?_⟩,
    ⟨fun F G h => Subtype.ext (F.2.ext_of_testKernel G.2 fun t ht => ?_), fun T => ?_⟩,
    fun F φ => rfl⟩
  · change F.1 ψ = F.1 φ
    rw [h, F.2.apply_projectKernel _ ((isTestKernel_testFunction φ).isAdmissible F.1)]
  · obtain ⟨φ, rfl⟩ := exists_testFunction ht
    exact DFunLike.congr_fun (congrArg Subtype.val h) φ
  · have hH := isTestFunctional_formOfTestFunction T.1 T.2
    refine ⟨⟨_, hH.extendTest_spec.1⟩, Subtype.ext (ContinuousLinearMap.ext fun φ => ?_)⟩
    exact (hH.extendTest_apply_testKernel (isTestKernel_testFunction φ)).trans
      (formOfTestFunction_apply T.1 φ)

/-- Each component of a functional is a distribution in Mathlib's sense. -/
theorem exists_distribution (hF : IsDistribution F) (α : Fin k → Fin E.size) :
    ∃ T : 𝓓'((⊤ : Opens (Fin k → EuclideanSpace ℝ (Fin n))), ℝ),
      ∀ φ, T φ = F fun x => Pi.single α (φ x) := by
  obtain ⟨Φ, -, hΦ⟩ := exists_bijective_testFunction (E := E) (k := k)
  refine ⟨(Φ ⟨F, hF⟩).1.comp (TestFunction.postcompCLM
    (ContinuousLinearMap.single ℝ (fun _ : Fin k → Fin E.size => ℝ) α)), fun φ => ?_⟩
  exact hΦ ⟨F, hF⟩ _

end FurtherNotions.MathlibLinks
