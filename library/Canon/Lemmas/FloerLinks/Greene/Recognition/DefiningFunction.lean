/-
A function cutting out an embedded smooth handlebody near it.
-/
import Canon.Lemmas.Manifold3.SmoothHandlebody
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Topology.Separation.Regular

/-!
# Functions cutting out handlebodies

An embedded smooth handlebody is, in an open set around it, where a smooth function is not
negative, zero being a regular value taken exactly on the frontier: minus the defect of the model,
read through the inverse of the parametrisation near the model.

## Main results

* `FloerLinks.Greene.exists_defining_function`
-/

noncomputable section

open Set Filter Topology Manifold3 Surface.StandardModel
open scoped Manifold ContDiff

namespace FloerLinks.Greene

/-- **A function cutting out a handlebody**: smooth and regular on an open set around it, not
negative exactly on the handlebody and zero exactly on its frontier. -/
theorem exists_defining_function {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {g : ℕ} {H : Set M}
    (hH : IsSmoothHandlebody g H) :
    ∃ (W : Set M) (A : M → ℝ), IsOpen W ∧ H ⊆ W ∧ ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ A W ∧
      (∀ x ∈ W, A x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) A x ≠ 0) ∧
      (∀ x ∈ W, (0 ≤ A x ↔ x ∈ H)) ∧ ∀ x ∈ W, (A x = 0 ↔ x ∈ frontier H) := by
  obtain ⟨f, hf, hinj, rfl⟩ := hH
  set K := smoothHandlebody g
  set U₀ : Set (EuclideanSpace ℝ (Fin 3)) := {y | IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f y}
  have hU₀ : IsOpen U₀ := isOpen_iff_mem_nhds.2 fun y ⟨Φ, hy, he⟩ =>
    mem_of_superset (Φ.open_source.mem_nhds hy) fun z hz => ⟨Φ, hz, he⟩
  obtain ⟨V, hV, hKV, hVinj⟩ := hinj.exists_isOpen_superset (isCompact_smoothHandlebody g)
    (fun y hy => (hf ⟨y, hy⟩).contMDiffAt.continuousAt)
    fun y hy => by
      obtain ⟨Φ, hyΦ, he⟩ := hf ⟨y, hy⟩
      exact ⟨Φ.source, Φ.open_source.mem_nhds hyΦ, fun a ha b hb hab =>
        Φ.toPartialEquiv.injOn ha hb (by rw [← he ha, ← he hb]; exact hab)⟩
  set U := V ∩ U₀
  have hU : IsOpen U := hV.inter hU₀
  have hKU : K ⊆ U := fun y hy => ⟨hKV hy, hf ⟨y, hy⟩⟩
  have hUinj : InjOn f U := hVinj.mono inter_subset_left
  set g' := Function.invFunOn f U
  have hinv : ∀ y ∈ U, g' (f y) = y := fun y hy => hUinj.leftInvOn_invFunOn hy
  have hzero : ∀ y ∈ U, (f y ∈ frontier (f '' K) ↔ defect g y = 0) := fun y hy => by
    rw [IsSmoothHandlebody.frontier_eq hf hinj, carrier_eq_zeroSet]
    refine ⟨?_, fun h => ⟨y, h, rfl⟩⟩
    rintro ⟨z, hz, hzy⟩
    have hzK : z ∈ K := by
      show z ∈ smoothHandlebody g
      rw [smoothHandlebody_eq]
      exact le_of_eq hz
    rwa [← hUinj (hKU hzK) hy hzy]
  -- near an image point the inverse is the local inverse
  have hloc : ∀ y ∈ U, ∃ Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) (EuclideanSpace ℝ (Fin 3)) M ∞,
      f y ∈ Φ.target ∧ y ∈ Φ.source ∧ EqOn f Φ Φ.source ∧ g' =ᶠ[𝓝 (f y)] Φ.symm ∧
      f '' U ∈ 𝓝 (f y) := by
    intro y hy
    obtain ⟨Φ, hyΦ, he⟩ := hy.2
    have hty : f y ∈ Φ.target := (he hyΦ) ▸ Φ.map_source' hyΦ
    have hsymm : Φ.symm (f y) = y := by rw [he hyΦ]; exact Φ.left_inv' hyΦ
    have hN : ∀ᶠ z in 𝓝 (f y), z ∈ Φ.target ∧ Φ.symm z ∈ U :=
      (Filter.eventually_mem_set.2 (Φ.open_target.mem_nhds hty)).and
        (((Φ.contMDiffOn_invFun.continuousOn.continuousAt
          (Φ.open_target.mem_nhds hty)).preimage_mem_nhds (show U ∈ 𝓝 (Φ.symm (f y)) by
            rw [hsymm]; exact hU.mem_nhds hy)))
    have hfΦ : ∀ z ∈ Φ.target, f (Φ.symm z) = z := fun z hz =>
      (he (Φ.map_target' hz)).trans (Φ.right_inv' hz)
    refine ⟨Φ, hty, hyΦ, he, hN.mono fun z hz => ?_, mem_of_superset hN fun z hz =>
      ⟨_, hz.2, hfΦ z hz.1⟩⟩
    conv_lhs => rw [← hfΦ z hz.1]
    exact hinv _ hz.2
  have hdefect : ContDiff ℝ ∞ (defect g) := by
    unfold defect profile
    fun_prop
  refine ⟨f '' U, fun x => -defect g (g' x), isOpen_iff_mem_nhds.2 ?_, image_mono hKU, ?_, ?_,
    ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact (hloc y hy).choose_spec.2.2.2.2
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨Φ, hty, -, -, heq, -⟩ := hloc y hy
    refine ContMDiffAt.contMDiffWithinAt ?_
    refine (hdefect.neg.contMDiff.contMDiffAt.comp _ ((Φ.contMDiffOn_invFun _ hty).contMDiffAt
      (Φ.open_target.mem_nhds hty))).congr_of_eventuallyEq ?_
    filter_upwards [heq] with z hz
    show -defect g (g' z) = _
    rw [hz]
    rfl
  · rintro _ ⟨y, hy, rfl⟩ h0 hd
    have hAd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun x => -defect g (g' x)) (f y) := by
      obtain ⟨Φ, hty, -, -, heq, -⟩ := hloc y hy
      exact (((hdefect.neg.contMDiff.contMDiffAt.comp _ ((Φ.contMDiffOn_invFun _ hty).contMDiffAt
        (Φ.open_target.mem_nhds hty)))).mdifferentiableAt (by simp)).congr_of_eventuallyEq
          (by filter_upwards [heq] with z hz; simp only [Function.comp_apply]; rw [hz]; rfl)
    have hcomp : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) ((fun x => -defect g (g' x)) ∘ f) y = 0 := by
      rw [mfderiv_comp y hAd (hy.2.mdifferentiableAt (by simp)), hd]
      rfl
    have heq : (fun x => -defect g (g' x)) ∘ f =ᶠ[𝓝 y] fun z => -defect g z := by
      filter_upwards [hU.mem_nhds hy] with z hz
      simp [hinv z hz]
    have h0' : defect g y = 0 := by
      have : -defect g (g' (f y)) = 0 := h0
      rw [hinv y hy] at this
      linarith
    refine fderiv_defect_ne_zero (g := g) (q := y) (by rw [carrier_eq_zeroSet]; exact h0') ?_
    have h1 := heq.mfderiv_eq (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ))
    rw [hcomp, mfderiv_eq_fderiv, fderiv_fun_neg] at h1
    exact neg_eq_zero.1 h1.symm
  · rintro _ ⟨y, hy, rfl⟩
    show 0 ≤ -defect g (g' (f y)) ↔ _
    rw [hinv y hy, neg_nonneg]
    refine ⟨fun h => mem_image_of_mem f (show y ∈ smoothHandlebody g by
      rw [smoothHandlebody_eq]; exact h), ?_⟩
    rintro ⟨z, hz, hzy⟩
    rw [← hUinj (hKU hz) hy hzy]
    rw [show K = smoothHandlebody g from rfl, smoothHandlebody_eq] at hz
    exact hz
  · rintro _ ⟨y, hy, rfl⟩
    show -defect g (g' (f y)) = 0 ↔ _
    rw [hinv y hy, neg_eq_zero, hzero y hy]

end FloerLinks.Greene
