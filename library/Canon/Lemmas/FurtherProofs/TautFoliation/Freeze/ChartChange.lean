/-
Changes of a one-form inside a chart.
-/
import Canon.Lemmas.GaugeAnalysis.ContactExistence.Perturbation
import Canon.Lemmas.Manifold.CechDeRham.WedgeDifferential
import Canon.Lemmas.Manifold.Propagator.FormsOn
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Changes of a one-form in charts

A smooth one-form on a three-manifold is read in a chart as a form with compact support on
three-space.  A change of this reading inside a compact set is the reading of a change of the form,
and changes in several places are made at once.

## Main results

* `FurtherProofs.TautFoliation.exists_eq_pullback_chart`: the reading;
* `FurtherProofs.TautFoliation.exists_change_of_chart`: its changes;
* `FurtherProofs.TautFoliation.exists_form_of_changes`: changes in several places.
-/

open Set Filter IsManifold
open scoped Manifold ContDiff Topology
open GaugeAnalysis.ContactExistence (Space3)
open Manifold (pullback IsSmoothFormOn)

noncomputable section

namespace FurtherProofs.TautFoliation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  {l : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {φ : OpenPartialHomeomorph M Space3}
  {K : Set Space3}

/-- A smooth form is, near a compact part of a chart, the pull-back of a form with compact support
on three-space. -/
theorem exists_eq_pullback_chart (hl : Manifold.IsSmoothForm (𝓡 3) l)
    (hφ : φ ∈ maximalAtlas (𝓡 3) ∞ M) (hK : IsCompact K) (hKφ : K ⊆ φ.target) :
    ∃ a : Space3 → Space3 [⋀^Fin 1]→L[ℝ] ℝ, ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧
      ∃ V, IsOpen V ∧ K ⊆ V ∧ V ⊆ φ.target ∧
        ∀ x ∈ φ.source, φ x ∈ V → l x = pullback (𝓡 3) (𝓡 3) φ a x := by
  obtain ⟨L, hL, hKL, hLφ⟩ := exists_compact_between hK φ.open_target hKφ
  obtain ⟨ρ, hρ1, hρ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡 3) (n := ⊤)
    hK.isClosed hKL
  have hρL : tsupport ρ ⊆ L :=
    closure_minimal (fun z (hz : ρ z ≠ 0) => by_contra fun h => hz (hρ0 z h)) hL.isClosed
  have h1 : IsSmoothFormOn (𝓡 3) φ.target (pullback (𝓡 3) (𝓡 3) φ.symm l) :=
    (hl.isSmoothFormOn univ).pullback φ.open_target
      (fun y hy => contMDiffAt_symm_of_mem_maximalAtlas hφ hy) fun _ _ => mem_univ _
  have h2 : IsSmoothFormOn (𝓡 3) univ fun y => ρ y • pullback (𝓡 3) (𝓡 3) φ.symm l y :=
    IsSmoothFormOn.fun_smul (h1.mono inter_subset_right) ρ.contMDiff (hρL.trans hLφ)
  obtain ⟨V, hV, hKV, hVρ⟩ := mem_nhdsSet_iff_exists.1 hρ1
  refine ⟨_, (Manifold.isSmoothForm_self_iff _).1 h2.isSmoothForm,
    hL.of_isClosed_subset (isClosed_tsupport _) (?_ : tsupport _ ⊆ L), V ∩ φ.target,
    hV.inter φ.open_target, subset_inter hKV hKφ, inter_subset_right, fun x hx hxV => ?_⟩
  · refine closure_minimal (fun z hz => by_contra fun h => hz ?_) hL.isClosed
    beta_reduce
    rw [hρ0 z h]
    exact zero_smul ℝ (pullback (𝓡 3) (𝓡 3) φ.symm l z)
  · have h3 : ρ (φ x) = 1 := hVρ hxV.1
    have h4 : φ.MDifferentiable (𝓡 3) (𝓡 3) :=
      ⟨(contMDiffOn_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp),
        (contMDiffOn_symm_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp)⟩
    ext v
    have h5 : ∀ i, mfderiv (𝓡 3) (𝓡 3) φ.symm (φ x) (mfderiv (𝓡 3) (𝓡 3) φ x (v i)) = v i :=
      fun i => DFunLike.congr_fun (h4.symm_comp_deriv hx) (v i)
    rw [Manifold.pullback_apply]
    change l x v = ρ (φ x) * l (φ.symm (φ x)) fun i => mfderiv (𝓡 3) (𝓡 3) φ.symm (φ x)
      (mfderiv (𝓡 3) (𝓡 3) φ x (v i))
    rw [h3, one_mul, funext h5, φ.left_inv hx]

/-- A change of the reading of a form in a chart, inside a compact set, is the reading of a change
of the form. -/
theorem exists_change_of_chart [T2Space M] (hl : Manifold.IsSmoothForm (𝓡 3) l)
    (hφ : φ ∈ maximalAtlas (𝓡 3) ∞ M) (hK : IsCompact K)
    {a a' : Space3 → Space3 [⋀^Fin 1]→L[ℝ] ℝ} {V : Set Space3} (hV : IsOpen V) (hKV : K ⊆ V)
    (hVφ : V ⊆ φ.target) (ha : ∀ x ∈ φ.source, φ x ∈ V → l x = pullback (𝓡 3) (𝓡 3) φ a x)
    (ha' : ContDiff ℝ ∞ a') (h : ∀ y ∉ K, a' y = a y) :
    ∃ l' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ, Manifold.IsSmoothForm (𝓡 3) l' ∧
      (∀ x ∉ φ.symm '' K, ∀ᶠ z in 𝓝 x, l' z = l z) ∧
      ∀ x ∈ φ.source, φ x ∈ V → ∀ᶠ z in 𝓝 x, l' z = pullback (𝓡 3) (𝓡 3) φ a' z := by
  classical
  have hKM : IsCompact (φ.symm '' K) :=
    hK.image_of_continuousOn (φ.continuousOn_symm.mono (hKV.trans hVφ))
  have hW : IsOpen (φ.source ∩ φ ⁻¹' V) := φ.isOpen_inter_preimage hV
  let l' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ := fun x =>
    if x ∈ φ.source ∩ φ ⁻¹' V then pullback (𝓡 3) (𝓡 3) φ a' x else l x
  have h1 : ∀ x ∈ φ.source ∩ φ ⁻¹' V, l' x = pullback (𝓡 3) (𝓡 3) φ a' x := fun x hx => if_pos hx
  have h2 : ∀ x ∈ (φ.symm '' K)ᶜ, l' x = l x := fun x hx => by
    by_cases hxV : x ∈ φ.source ∩ φ ⁻¹' V
    · rw [h1 x hxV, ha x hxV.1 hxV.2]
      have h3 : a' (φ x) = a (φ x) := h _ fun hK => hx ⟨_, hK, φ.left_inv hxV.1⟩
      ext v
      exact congrArg (fun p : Space3 [⋀^Fin 1]→L[ℝ] ℝ =>
        p fun i => mfderiv (𝓡 3) (𝓡 3) φ x (v i)) h3
    · exact if_neg hxV
  refine ⟨l', IsSmoothFormOn.isSmoothForm fun x _ => ?_, fun x hx =>
    eventually_of_mem (hKM.isClosed.isOpen_compl.mem_nhds hx) h2, fun x hx hxV =>
      eventually_of_mem (hW.mem_nhds ⟨hx, hxV⟩) h1⟩
  by_cases hx : x ∈ φ.source ∩ φ ⁻¹' V
  · exact (((Manifold.isSmoothForm_self_iff a').2 ha').isSmoothFormOn univ |>.pullback hW
      (fun y hy => contMDiffAt_of_mem_maximalAtlas hφ hy.1) fun _ _ => mem_univ _).congr hW h1 x hx
  · refine ((hl.isSmoothFormOn (φ.symm '' K)ᶜ).congr hKM.isClosed.isOpen_compl h2) x
      fun hxK => hx ?_
    obtain ⟨y, hy, rfl⟩ := hxK
    exact ⟨φ.map_target (hVφ (hKV hy)), by
      rw [mem_preimage, φ.right_inv (hVφ (hKV hy))]
      exact hKV hy⟩

/-- Changes of a form in finitely many sets are made at once. -/
theorem exists_form_of_changes {ι : Type*} [Finite ι] (hl : Manifold.IsSmoothForm (𝓡 3) l)
    {T : ι → Set M} {l' : ι → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hl' : ∀ i, Manifold.IsSmoothForm (𝓡 3) (l' i))
    (h : ∀ i, ∀ x ∉ T i, ∀ᶠ z in 𝓝 x, l' i z = l z) :
    ∃ m : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ, Manifold.IsSmoothForm (𝓡 3) m ∧
      (∀ i x, (∀ j ≠ i, x ∉ T j) → ∀ᶠ z in 𝓝 x, m z = l' i z) ∧
        ∀ x, (∀ i, x ∉ T i) → ∀ᶠ z in 𝓝 x, m z = l z := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨l + ∑ i, (l' i - l), hl.add (CechDeRham.isSmoothForm_sum _ fun i _ => (hl' i).sub hl),
    fun i x hx => ?_, fun x hx => ?_⟩
  · have h1 : ∀ᶠ z in 𝓝 x, ∀ j, j ≠ i → l' j z = l z := eventually_all.2 fun j => by
      by_cases hj : j = i
      · exact Eventually.of_forall fun z h => absurd hj h
      · exact (h j x (hx j hj)).mono fun z hz _ => hz
    filter_upwards [h1] with z hz
    rw [Pi.add_apply, Finset.sum_apply, Finset.sum_eq_single i (fun j _ hj => by
      rw [Pi.sub_apply, hz j hj, sub_self]) (by simp), Pi.sub_apply, add_sub_cancel]
  · filter_upwards [eventually_all.2 fun i => h i x (hx i)] with z hz
    rw [Pi.add_apply, Finset.sum_apply, Finset.sum_eq_zero fun i _ => by
      rw [Pi.sub_apply, hz i, sub_self], add_zero]

end FurtherProofs.TautFoliation
