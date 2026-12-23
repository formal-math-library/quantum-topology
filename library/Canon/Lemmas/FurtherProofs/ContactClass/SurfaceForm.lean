/-
One-forms in the coordinates of a surface.
-/
import Canon.Lemmas.Manifold.DifferentialForm.FunctionWedge
import Canon.Lemmas.Manifold.DifferentialForm.Local
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Manifold.Orientation.Transport
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# One-forms in the coordinates of a surface

* `ContactClass.exists_isSmoothForm_apply_eq`: a one-form with compact support in the coordinates
  extends by zero.
* `ContactClass.extDeriv_apply_of_eventually`: the exterior derivative in coordinates.
* `ContactClass.apply_pos_of_field`: a primitive of an area form whose Liouville field points out of
  a domain is positive on the boundary.
-/

open Set Function Filter Complex
open scoped Manifold ContDiff Topology

noncomputable section

namespace ContactClass

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]

/-- A form on a surface that is its own differential on a vector along which a function falls is
positive on the level of the function, oriented as a boundary. -/
theorem apply_pos_of_field {H : Y → ℝ} {c : ℂ → Y} {z X : ℂ}
    (hc : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ c z) (hH : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) H (c z))
    {g : ℂ → ℝ} (hg : H ∘ c =ᶠ[𝓝 z] g) (hX : fderiv ℝ g z X < 0) {κ : ℝ} (hκ : 0 < κ)
    {a : TangentSpace (𝓡 2) (c z) [⋀^Fin 1]→L[ℝ] ℝ} {D : TangentSpace (𝓡 2) (c z) [⋀^Fin 2]→L[ℝ] ℝ}
    (ha : ∀ v : ℂ, a ![mfderiv 𝓘(ℝ, ℂ) (𝓡 2) c z v] = κ * (X.re * v.im - X.im * v.re))
    (hD : ∀ u v : ℂ, D ![mfderiv 𝓘(ℝ, ℂ) (𝓡 2) c z u, mfderiv 𝓘(ℝ, ℂ) (𝓡 2) c z v] =
      κ * (u.re * v.im - u.im * v.re)) {n τ : TangentSpace (𝓡 2) (c z)}
    (hn : (show ℝ from mfderiv (𝓡 2) 𝓘(ℝ, ℝ) H (c z) n) < 0)
    (hτ : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) H (c z) τ = 0) (hnτ : 0 < D ![n, τ]) : 0 < a ![τ] := by
  obtain ⟨n, rfl⟩ := (hc.bijective_mfderiv (by simp)).2 n
  obtain ⟨τ, rfl⟩ := (hc.bijective_mfderiv (by simp)).2 τ
  have h0 : ∀ v : ℂ, fderiv ℝ g z v = v.re * fderiv ℝ g z 1 + v.im * fderiv ℝ g z I := fun v => by
    refine (congrArg (fderiv ℝ g z) (show v = v.re • (1 : ℂ) + v.im • I by simp)).trans ?_
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have h1 : ∀ v : ℂ, (show ℝ from mfderiv (𝓡 2) 𝓘(ℝ, ℝ) H (c z) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) c z v)) =
      v.re * fderiv ℝ g z 1 + v.im * fderiv ℝ g z I := fun v => by
    have h2 := mfderiv_comp_apply z hH (hc.contMDiffAt.mdifferentiableAt (by simp)) v
    rw [hg.mfderiv_eq, mfderiv_eq_fderiv] at h2
    exact h2.symm.trans (h0 v)
  rw [h0] at hX
  have hn' := (h1 n).symm.trans_lt hn
  have hτ' : τ.re * fderiv ℝ g z 1 + τ.im * fderiv ℝ g z I = 0 := (h1 τ).symm.trans hτ
  have h3 := (mul_pos_iff_of_pos_left hκ).1 (hnτ.trans_eq (hD n τ))
  refine (mul_pos hκ ?_).trans_eq (ha τ).symm
  refine pos_of_mul_neg_right (a := n.re * fderiv ℝ g z 1 + n.im * fderiv ℝ g z I) ?_ hn'.le
  have h4 := mul_neg_of_neg_of_pos hX h3
  refine lt_of_eq_of_lt ?_ h4
  linear_combination (X.re * n.im - X.im * n.re) * hτ'

section Extension

variable [T2Space Y] {c : ℂ → Y} {U K : Set ℂ} (hU : IsOpen U) (hc : InjOn c U)
  (hd : ∀ z ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ c z) (hK : IsCompact K) (hKU : K ⊆ U)

include hU hc hd hK hKU in
open Classical in
/-- A function with compact support in the coordinates of a surface extends by zero. -/
theorem exists_contMDiff_comp_eq {f : ℂ → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (h0 : ∀ z ∈ U, z ∉ K → f z = 0) :
    ∃ F : Y → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ F ∧ (∀ z ∈ U, F (c z) = f z) ∧
      ∀ y ∉ c '' U, F y = 0 := by
  let F : Y → ℝ := fun y => if y ∈ c '' U then f (invFunOn c U y) else 0
  have hF : ∀ z ∈ U, F (c z) = f z := fun z hz => by
    rw [show F (c z) = f (invFunOn c U (c z)) from if_pos (mem_image_of_mem c hz),
      hc.leftInvOn_invFunOn hz]
  have hF0 : ∀ y ∉ c '' U, F y = 0 := fun y hy => if_neg hy
  refine ⟨F, fun y => ?_, hF, hF0⟩
  by_cases hy : y ∈ c '' U
  · obtain ⟨z, hz, rfl⟩ := hy
    refine (hd z hz).contMDiffAt_comp_iff.1 ?_
    refine (hf.contDiffAt (hU.mem_nhds hz)).contMDiffAt.congr_of_eventuallyEq ?_
    exact eventually_of_mem (hU.mem_nhds hz) hF
  · have hKc : IsClosed (c '' K) := (hK.image_of_continuousOn fun z hz =>
      (hd z (hKU hz)).contMDiffAt.continuousAt.continuousWithinAt).isClosed
    refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hKc.isOpen_compl.mem_nhds fun h => hy (image_mono hKU h)] with y' hy'
    by_cases h : y' ∈ c '' U
    · obtain ⟨z, hz, rfl⟩ := h
      rw [hF z hz]
      exact h0 z hz fun hzK => hy' (mem_image_of_mem c hzK)
    · exact hF0 y' h

variable [IsManifold (𝓡 2) ∞ Y]

include hU hc hd hK hKU in
/-- A one-form with compact support in the coordinates of a surface extends by zero. -/
theorem exists_isSmoothForm_apply_eq {a b : ℂ → ℝ} (ha : ContDiffOn ℝ ∞ a U)
    (hb : ContDiffOn ℝ ∞ b U) (h0 : ∀ z ∈ U, z ∉ K → a z = 0 ∧ b z = 0) :
    ∃ lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ, Manifold.IsSmoothForm (𝓡 2) lam ∧
      (∀ z ∈ U, ∀ v : ℂ,
        lam (c z) ![mfderiv 𝓘(ℝ, ℂ) (𝓡 2) c z v] = a z * v.re + b z * v.im) ∧
      ∀ y ∉ c '' U, lam y = 0 := by
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞)) 𝓘(ℝ, ℂ)
    hK.isClosed hKL
  have hχ : ContDiff ℝ ∞ χ := χ.contMDiff.contDiff
  obtain ⟨A, hA, hAc, hA0⟩ :=
    exists_contMDiff_comp_eq hU hc hd hK hKU ha fun z hz h => (h0 z hz h).1
  obtain ⟨B, hB, hBc, hB0⟩ :=
    exists_contMDiff_comp_eq hU hc hd hK hKU hb fun z hz h => (h0 z hz h).2
  obtain ⟨X, hX, hXc, -⟩ := exists_contMDiff_comp_eq hU hc hd hL hLU
    (f := fun z => χ z * z.re) (hχ.mul reCLM.contDiff).contDiffOn fun z _ h => by simp [hχ0 z h]
  obtain ⟨Z, hZ, hZc, -⟩ := exists_contMDiff_comp_eq hU hc hd hL hLU
    (f := fun z => χ z * z.im) (hχ.mul imCLM.contDiff).contDiffOn fun z _ h => by simp [hχ0 z h]
  refine ⟨(fun y => A y • Manifold.differential (𝓡 2) X y) +
      fun y => B y • Manifold.differential (𝓡 2) Z y,
    ((Manifold.isSmoothForm_differential hX).fun_smul hA).add
      ((Manifold.isSmoothForm_differential hZ).fun_smul hB), fun z hz v => ?_, fun y hy => ?_⟩
  · have key : ∀ {l : ℂ →L[ℝ] ℝ} {W : Y → ℝ}, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ W →
        (∀ z ∈ U, W (c z) = χ z * l z) → z ∈ K →
        Manifold.differential (𝓡 2) W (c z) ![mfderiv 𝓘(ℝ, ℂ) (𝓡 2) c z v] = l v := by
      intro l W hW hWc hzK
      rw [Manifold.differential_apply (hW.mdifferentiable (by simp) _)]
      have h1 := mfderiv_comp_apply z (hW.mdifferentiable (by simp) (c z))
        ((hd z hz).contMDiffAt.mdifferentiableAt (by simp)) v
      have h2 : W ∘ c =ᶠ[𝓝 z] l := by
        filter_upwards [hU.mem_nhds hz, eventually_nhdsSet_iff_forall.1 hχ1 z hzK] with w hw hw'
        rw [comp_apply, hWc w hw, hw', one_mul]
      rw [h2.mfderiv_eq, mfderiv_eq_fderiv, l.fderiv] at h1
      exact h1.symm
    simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, hAc z hz, hBc z hz]
    by_cases hzK : z ∈ K
    · rw [key (l := reCLM) hX hXc hzK, key (l := imCLM) hZ hZc hzK]
      rfl
    · rw [(h0 z hz hzK).1, (h0 z hz hzK).2]
      ring
  · simp only [Pi.add_apply, hA0 y hy, hB0 y hy, zero_smul, add_zero]

end Extension

variable [IsManifold (𝓡 2) ∞ Y]

/-- The exterior derivative of a one-form in the coordinates of a surface. -/
theorem extDeriv_apply_of_eventually {c : ℂ → Y} {z : ℂ}
    (hc : ∀ᶠ w in 𝓝 z, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ c w)
    {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ} (hl : Manifold.IsSmoothForm (𝓡 2) lam)
    {a b : ℂ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (h : ∀ᶠ w in 𝓝 z, ∀ v : ℂ,
      lam (c w) ![mfderiv 𝓘(ℝ, ℂ) (𝓡 2) c w v] = a w * v.re + b w * v.im) (u v : ℂ) :
    Manifold.extDeriv (𝓡 2) lam (c z) ![mfderiv 𝓘(ℝ, ℂ) (𝓡 2) c z u,
      mfderiv 𝓘(ℝ, ℂ) (𝓡 2) c z v] =
        (fderiv ℝ b z 1 - fderiv ℝ a z I) * (u.re * v.im - u.im * v.re) := by
  have hre : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ fun w : ℂ => w.re := reCLM.contDiff.contMDiff
  have him : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ fun w : ℂ => w.im := imCLM.contDiff.contMDiff
  have hdre := Manifold.isSmoothForm_differential hre
  have hdim := Manifold.isSmoothForm_differential him
  have hpb : ∀ᶠ w in 𝓝 z, Manifold.pullback 𝓘(ℝ, ℂ) (𝓡 2) c lam w =
      ((fun w => a w • Manifold.differential 𝓘(ℝ, ℂ) (fun w : ℂ => w.re) w) +
        fun w => b w • Manifold.differential 𝓘(ℝ, ℂ) (fun w : ℂ => w.im) w) w := by
    filter_upwards [h] with w hw
    ext v
    obtain ⟨v, rfl⟩ : ∃ v' : ℂ, v = ![v'] :=
      ⟨v 0, funext fun k => by rw [Subsingleton.elim k 0]; rfl⟩
    have h1 : ∀ l : ℂ →L[ℝ] ℝ, Manifold.differential 𝓘(ℝ, ℂ) l w ![v] = l v := fun l =>
      (Manifold.differential_apply l.differentiableAt.mdifferentiableAt v).trans <| by
        rw [mfderiv_eq_fderiv, l.fderiv]
        rfl
    refine (Manifold.pullback_apply c lam w ![v]).trans (Eq.trans ?_ ((hw v).trans ?_))
    · exact congrArg _ (funext fun k => by rw [Subsingleton.elim k 0]; rfl)
    · exact congrArg₂ (fun p q => a w * p + b w * q) (h1 reCLM).symm (h1 imCLM).symm
  have hdd : ∀ {f : ℂ → ℝ}, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ f →
      Manifold.extDeriv 𝓘(ℝ, ℂ) (Manifold.differential 𝓘(ℝ, ℂ) f) = 0 := fun hf =>
    Manifold.extDeriv_extDeriv (Manifold.isSmoothForm_functionForm hf)
  have hD : ∀ {f : ℂ → ℝ}, ContDiff ℝ ∞ f → ∀ w : ℂ, Manifold.differential 𝓘(ℝ, ℂ) f z ![w] =
      w.re * fderiv ℝ f z 1 + w.im * fderiv ℝ f z I := fun {f} hf w => by
    refine (Manifold.differential_apply (hf.contMDiff.mdifferentiable (by simp) z) w).trans ?_
    rw [mfderiv_eq_fderiv]
    have h1 : w = w.re • (1 : ℂ) + w.im • I := by simp
    refine (congrArg (fderiv ℝ f z) h1).trans ?_
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have h1 := congrArg (fun η : ℂ [⋀^Fin 2]→L[ℝ] ℝ => η ![u, v])
    ((Manifold.extDeriv_pullback_apply hc (hl.differentiableWithinAt (c z))).symm.trans
      (Manifold.extDeriv_congr_of_eventuallyEq hpb))
  rw [Manifold.extDeriv_add (hdre.fun_smul ha.contMDiff) (hdim.fun_smul hb.contMDiff),
    Manifold.extDeriv_fun_smul ha.contMDiff hdre, Manifold.extDeriv_fun_smul hb.contMDiff hdim,
    hdd hre, hdd him] at h1
  have h2 : ∀ (f g : ℂ → ℝ), Manifold.wedgeOne 𝓘(ℝ, ℂ) (ContinuousLinearMap.mul ℝ ℝ)
      (Manifold.differential 𝓘(ℝ, ℂ) f) (Manifold.differential 𝓘(ℝ, ℂ) g) z ![u, v] =
        Manifold.differential 𝓘(ℝ, ℂ) f z ![u] * Manifold.differential 𝓘(ℝ, ℂ) g z ![v] -
          Manifold.differential 𝓘(ℝ, ℂ) f z ![v] * Manifold.differential 𝓘(ℝ, ℂ) g z ![u] :=
    fun f g => Manifold.wedgeOne_apply_one _ _ _ z u v
  refine Eq.trans (congrArg _ (funext fun k => ?_)) (h1.trans ?_)
  · fin_cases k <;> rfl
  · have h3 : ∀ w : ℂ,
        Manifold.differential 𝓘(ℝ, ℂ) (fun w : ℂ => w.re) z ![w] = w.re := fun w => by
      refine (hD reCLM.contDiff w).trans ?_
      rw [reCLM.fderiv]
      simp
    have h4 : ∀ w : ℂ,
        Manifold.differential 𝓘(ℝ, ℂ) (fun w : ℂ => w.im) z ![w] = w.im := fun w => by
      refine (hD imCLM.contDiff w).trans ?_
      rw [imCLM.fderiv]
      simp
    change (Manifold.wedgeOne 𝓘(ℝ, ℂ) (ContinuousLinearMap.mul ℝ ℝ)
        (Manifold.differential 𝓘(ℝ, ℂ) a) (Manifold.differential 𝓘(ℝ, ℂ) fun w : ℂ => w.re) z
          ![u, v] + a z * 0) +
      (Manifold.wedgeOne 𝓘(ℝ, ℂ) (ContinuousLinearMap.mul ℝ ℝ)
        (Manifold.differential 𝓘(ℝ, ℂ) b) (Manifold.differential 𝓘(ℝ, ℂ) fun w : ℂ => w.im) z
          ![u, v] + b z * 0) = _
    rw [h2, h2, hD ha, hD ha, hD hb, hD hb, h3, h3, h4, h4]
    ring

end ContactClass
