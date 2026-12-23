import Canon.Lemmas.Geometry.Manifold.PlaneMultijet
import Canon.Lemmas.Geometry.Manifold.QuarticJet

/-!
# Cusp jets of maps of the plane to the plane

Near a jet whose differential has a second coordinate that is not zero, the stratum `S[01],1` of
`J²(ℝ², ℝ²)` is the common zero set of the Jacobian determinant and of `foldQuantity`, and
`S[01],1,0` of `J³(ℝ², ℝ²)` is, where the quantity `cuspQuantity` does not vanish, the preimage
of `S[01],1`. The cusp `(x, y) ↦ (y³ + x y, x)` is the example.

## Main definitions

* `Manifold.PlaneJet.jetDetFold`: the determinant and the fold quantity of a jet of order `≥ 2`.
* `Manifold.PlaneJet.cuspQuantity`: the third order quantity that does not vanish at cusp jets.
* `Manifold.PlaneJet.cuspMap`: the map `(x, y) ↦ (y³ + x y, x)`.
-/

open Set Topology Filter
open scoped Manifold ContDiff

noncomputable section
namespace Manifold.PlaneJet

/-! ### The strata near a cusp jet -/

/-- A `2`-jet of a map of the plane whose differential has a second coordinate that is not zero
lies in `S[01],1` exactly when its Jacobian determinant and its fold quantity vanish. -/
theorem mem_planeStratumTwo_zero_one_one_iff
    {σ : JetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (ℝ × ℝ) (Fin 2 → ℝ) 2}
    (hpos : 0 < JetSpace.differential one_le_two σ (1, 0) 1 ^ 2 +
      JetSpace.differential one_le_two σ (0, 1) 1 ^ 2) :
    σ ∈ JetSpace.planeStratumTwo 0 1 1 ↔
      planeDet (JetSpace.differential one_le_two σ) = 0 ∧ foldQuantity σ = 0 := by
  have hpos' : 0 < JetSpace.differential le_rfl (JetSpace.truncate one_le_two σ) (1, 0) 1 ^ 2 +
      JetSpace.differential le_rfl (JetSpace.truncate one_le_two σ) (0, 1) 1 ^ 2 := by
    rw [differential_truncate le_rfl one_le_two σ]
    exact hpos
  have htr : JetSpace.truncate one_le_two σ ∈ JetSpace.planeStratum 0 1 ↔
      planeDet (JetSpace.differential one_le_two σ) = 0 := by
    rw [mem_planeStratum_zero_one_iff hpos', differential_truncate le_rfl one_le_two σ]
  refine ⟨fun h => ⟨htr.1 h.1, ?_⟩, fun ⟨hdet, hq⟩ => ⟨htr.2 hdet, (htr.2 hdet).2, ?_⟩⟩
  · by_contra hq
    exact notMem_planeStratumTwo_zero_one_one hpos hq h
  set A := JetSpace.differential one_le_two σ with hA
  have hz : JetSpace.iteratedDerivative 2 le_rfl σ ![kernelVector A, kernelVector A] ∈
      LinearMap.range (A : ℝ × ℝ →ₗ[ℝ] Fin 2 → ℝ) := by
    refine mem_range_of_eq hpos ?_
    unfold foldQuantity at hq
    linarith
  have hK : JetSpace.kernel one_le_two σ = Submodule.span ℝ {kernelVector A} :=
    ker_eq_span_of_planeDet_eq_zero hpos hdet
  have hv : kernelVector A ≠ 0 := by
    intro h0
    have h1 : A (0, 1) 1 = 0 := by simpa [kernelVector] using congrArg Prod.fst h0
    have h2 : A (1, 0) 1 = 0 := by simpa [kernelVector] using congrArg Prod.snd h0
    rw [h1, h2] at hpos
    simp at hpos
  have hKr : Module.finrank ℝ (JetSpace.kernel one_le_two σ) = 1 := by
    rw [hK, finrank_span_singleton hv]
  have hLr : Module.finrank ℝ (JetSpace.Cokernel one_le_two σ) = 1 := by
    have h1 := (finrank_range_eq_one_iff_planeDet hpos).2 hdet
    have h2 := Submodule.finrank_quotient_add_finrank
      (LinearMap.range (A : ℝ × ℝ →ₗ[ℝ] Fin 2 → ℝ))
    rw [Module.finrank_fin_fun] at h2
    change Module.finrank ℝ ((Fin 2 → ℝ) ⧸ LinearMap.range (A : ℝ × ℝ →ₗ[ℝ] Fin 2 → ℝ)) = 1
    omega
  have h0 : JetSpace.intrinsicSecondDerivative le_rfl σ = 0 := by
    ext ⟨x, hx⟩ ⟨y, hy⟩
    rw [hK, Submodule.mem_span_singleton] at hx hy
    obtain ⟨s, rfl⟩ := hx
    obtain ⟨t, rfl⟩ := hy
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    rw [map_vec_two_smul_left, map_vec_two_smul_right]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hz)
  rw [h0, zero_mem_corankLocus_iff, Module.finrank_linearMap, hKr, hLr]
  rfl

/-- The second order term of a point of the model at two vectors, one of its two coordinates. -/
def modelSecond (k : ℕ) (hk : 2 ≤ k) (a b : ℝ × ℝ) (i : Fin 2) :
    JetSpace.Model (ℝ × ℝ) (Fin 2 → ℝ) k →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).comp
    (JetSpace.Model.evalL k ⟨2, Nat.lt_succ_iff.2 hk⟩ ![a, b])

/-- The second derivative of a jet along the kernel vector, as a function of the coordinates. -/
def modelKernelSecond (k : ℕ) (hk : 2 ≤ k) (i : Fin 2)
    (q : JetSpace.Model (ℝ × ℝ) (Fin 2 → ℝ) k) : ℝ :=
  modelPartial k (one_le_two.trans hk) (0, 1) 1 q ^ 2 * modelSecond k hk (1, 0) (1, 0) i q -
    modelPartial k (one_le_two.trans hk) (0, 1) 1 q *
      modelPartial k (one_le_two.trans hk) (1, 0) 1 q *
      (modelSecond k hk (1, 0) (0, 1) i q + modelSecond k hk (0, 1) (1, 0) i q) +
    modelPartial k (one_le_two.trans hk) (1, 0) 1 q ^ 2 * modelSecond k hk (0, 1) (0, 1) i q

/-- The fold quantity as a function of the coordinates of a jet. -/
def modelFold (k : ℕ) (hk : 2 ≤ k) (q : JetSpace.Model (ℝ × ℝ) (Fin 2 → ℝ) k) : ℝ :=
  (modelPartial k (one_le_two.trans hk) (1, 0) 1 q ^ 2 +
      modelPartial k (one_le_two.trans hk) (0, 1) 1 q ^ 2) * modelKernelSecond k hk 0 q -
    (modelPartial k (one_le_two.trans hk) (1, 0) 0 q *
        modelPartial k (one_le_two.trans hk) (1, 0) 1 q +
      modelPartial k (one_le_two.trans hk) (0, 1) 0 q *
        modelPartial k (one_le_two.trans hk) (0, 1) 1 q) * modelKernelSecond k hk 1 q

/-- The determinant and the fold quantity of a jet of order at least `2`, with values in `ℝ^2`. -/
def jetDetFold (k : ℕ) (hk : 2 ≤ k)
    (σ : JetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (ℝ × ℝ) (Fin 2 → ℝ) k) : Fin 2 → ℝ :=
  ![planeDet (JetSpace.differential (one_le_two.trans hk) σ),
    foldQuantity (JetSpace.truncate hk σ)]

/-- The determinant and the fold quantity in the coordinates of a jet. -/
theorem jetDetFold_eq (k : ℕ) (hk : 2 ≤ k) :
    jetDetFold k hk = (fun q => ![modelDet k (one_le_two.trans hk) q, modelFold k hk q]) ∘
      JetSpace.vecChart (ℝ × ℝ) (Fin 2 → ℝ) k := by
  funext σ
  have hsnd : ∀ (a b : ℝ × ℝ) (i : Fin 2),
      modelSecond k hk a b i (JetSpace.vecChart (ℝ × ℝ) (Fin 2 → ℝ) k σ) =
        JetSpace.iteratedDerivative 2 hk σ ![a, b] i := fun a b i => by
    rw [JetSpace.iteratedDerivative_eq_vecChart hk σ]
    rfl
  simp only [jetDetFold, Function.comp_apply, modelDet_vecChart]
  congr 2
  simp only [foldQuantity, modelFold, modelKernelSecond, modelPartial_vecChart, hsnd,
    differential_truncate one_le_two hk σ, iteratedDerivative_truncate 2 le_rfl hk σ]
  set A := JetSpace.differential (one_le_two.trans hk) σ
  set D := JetSpace.iteratedDerivative 2 hk σ
  have hv : kernelVector A =
      (-A (0, 1) 1) • ((1, 0) : ℝ × ℝ) + A (1, 0) 1 • ((0, 1) : ℝ × ℝ) := by
    simp [kernelVector]
  rw [hv, map_vec_two_add_left, map_vec_two_add_right, map_vec_two_add_right]
  simp only [map_vec_two_smul_left, map_vec_two_smul_right, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

/-- The determinant and the fold quantity are smooth on the jet space. -/
theorem contMDiff_jetDetFold (k : ℕ) (hk : 2 ≤ k) :
    ContMDiff 𝓘(ℝ, JetSpace.Model (ℝ × ℝ) (Fin 2 → ℝ) k) 𝓘(ℝ, Fin 2 → ℝ) ∞ (jetDetFold k hk) := by
  rw [jetDetFold_eq]
  refine JetSpace.contMDiff_comp_vecChart k (contDiff_pi.2 fun i => ?_)
  fin_cases i
  · exact contDiff_modelDet k _
  · change ContDiff ℝ ∞ (modelFold k hk)
    unfold modelFold modelKernelSecond
    fun_prop

/-- A quantity of a `3`-jet over `S[01],1` that does not vanish exactly when the intrinsic third
derivative at the kernel vector is not zero. -/
def cuspQuantity (σ : JetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (ℝ × ℝ) (Fin 2 → ℝ) 3) : ℝ :=
  let A := JetSpace.differential (show 1 ≤ 3 by decide) σ
  let n := A (1, 0) 1 ^ 2 + A (0, 1) 1 ^ 2
  let m := A (1, 0) 0 * A (1, 0) 1 + A (0, 1) 0 * A (0, 1) 1
  let v := kernelVector A
  let D := JetSpace.iteratedDerivative 2 (show 2 ≤ 3 by decide) σ
  let T := JetSpace.iteratedDerivative 3 le_rfl σ ![v, v, v]
  let w := D ![v, v] 1 • (A (1, 0) 1, A (0, 1) 1)
  n * (n * T 0 - m * T 1) - 3 * (n * D ![v, w] 0 - m * D ![v, w] 1)

/-- The derivative of order `n` of a jet is a continuous function of the jet. -/
theorem continuous_iteratedDerivative (k n : ℕ) (hn : n ≤ k) :
    Continuous fun σ : JetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (ℝ × ℝ) (Fin 2 → ℝ) k =>
      JetSpace.iteratedDerivative n hn σ := by
  simp only [JetSpace.iteratedDerivative_eq_vecChart hn]
  exact continuous_subtype_val.comp ((continuous_apply _).comp
    (continuous_snd.comp (JetSpace.contMDiff_vecChart k).continuous))

/-- The cusp quantity is a continuous function on the space of `3`-jets. -/
theorem continuous_cuspQuantity : Continuous cuspQuantity := by
  have h2 : 2 ≤ 3 := by decide
  have h1 : 1 ≤ 3 := by decide
  have hA : ∀ (e : ℝ × ℝ) (i : Fin 2), Continuous fun σ :
      JetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (ℝ × ℝ) (Fin 2 → ℝ) 3 =>
      JetSpace.differential h1 σ e i := continuous_differential_apply 3 h1
  have hv : Continuous fun σ : JetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (ℝ × ℝ) (Fin 2 → ℝ) 3 =>
      kernelVector (JetSpace.differential h1 σ) := (hA (0, 1) 1).neg.prodMk (hA (1, 0) 1)
  have hD := continuous_iteratedDerivative 3 2 h2
  have hT := continuous_iteratedDerivative 3 3 le_rfl
  have hDv : ∀ (i : Fin 2) (w : JetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (ℝ × ℝ) (Fin 2 → ℝ) 3 →
      ℝ × ℝ), Continuous w → Continuous fun σ => JetSpace.iteratedDerivative 2 h2 σ
        ![kernelVector (JetSpace.differential h1 σ), w σ] i := fun i w hw =>
    (continuous_apply i).comp (hD.eval (continuous_pi fun j => by
      fin_cases j
      · exact hv
      · exact hw))
  have hTv : ∀ i : Fin 2, Continuous fun σ : JetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (ℝ × ℝ)
      (Fin 2 → ℝ) 3 => JetSpace.iteratedDerivative 3 le_rfl σ
        ![kernelVector (JetSpace.differential h1 σ), kernelVector (JetSpace.differential h1 σ),
          kernelVector (JetSpace.differential h1 σ)] i := fun i =>
    (continuous_apply i).comp (hT.eval (continuous_pi fun j => by fin_cases j <;> exact hv))
  have hn := ((hA (1, 0) 1).pow 2).add ((hA (0, 1) 1).pow 2)
  have hm := ((hA (1, 0) 0).mul (hA (1, 0) 1)).add ((hA (0, 1) 0).mul (hA (0, 1) 1))
  have hw := (hDv 1 _ hv).smul ((hA (1, 0) 1).prodMk (hA (0, 1) 1))
  exact (hn.mul ((hn.mul (hTv 0)).sub (hm.mul (hTv 1)))).sub
    (continuous_const.mul ((hn.mul (hDv 0 _ hw)).sub (hm.mul (hDv 1 _ hw))))

/-- Over `S[01],1`, at a `3`-jet whose cusp quantity does not vanish, the values of the intrinsic
third derivative on the kernel span the cokernel line: the jet is a cusp jet. -/
theorem finrank_span_intrinsicThirdDerivative_eq_one
    {σ : JetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (ℝ × ℝ) (Fin 2 → ℝ) 3}
    (hpos : 0 < JetSpace.differential (show 1 ≤ 3 by decide) σ (1, 0) 1 ^ 2 +
      JetSpace.differential (show 1 ≤ 3 by decide) σ (0, 1) 1 ^ 2)
    (h : JetSpace.truncate (show 2 ≤ 3 by decide) σ ∈ JetSpace.planeStratumTwo 0 1 1)
    (hT : cuspQuantity σ ≠ 0) :
    Module.finrank ℝ (Submodule.span ℝ (JetSpace.intrinsicThirdDerivative σ ''
      ((LinearMap.ker (JetSpace.intrinsicSecondDerivative (by decide) σ)).map
        (JetSpace.kernel (by decide) σ).subtype : Set (ℝ × ℝ)))) = 1 := by
  have h2 : 2 ≤ 3 := by decide
  set A := JetSpace.differential (show 1 ≤ 3 by decide) σ with hA
  have hd : JetSpace.differential one_le_two (JetSpace.truncate h2 σ) = A :=
    differential_truncate one_le_two h2 σ
  obtain ⟨hdet, hq⟩ := (mem_planeStratumTwo_zero_one_one_iff (by rw [hd]; exact hpos)).1 h
  unfold foldQuantity at hq
  rw [hd, iteratedDerivative_truncate 2 le_rfl h2 σ] at hq
  rw [hd] at hdet
  set v := kernelVector A with hv
  set D := JetSpace.iteratedDerivative 2 h2 σ with hD
  have hker := ker_eq_span_of_planeDet_eq_zero hpos hdet
  have hAv : A v = 0 := by
    have : v ∈ LinearMap.ker (A : ℝ × ℝ →ₗ[ℝ] Fin 2 → ℝ) := by
      rw [hker]
      exact Submodule.mem_span_singleton_self _
    exact this
  have hz : D ![v, v] ∈ LinearMap.range (A : ℝ × ℝ →ₗ[ℝ] Fin 2 → ℝ) :=
    mem_range_of_eq hpos (by linarith)
  have hvu : ∀ u, A u = 0 → D ![v, u] ∈ LinearMap.range (A : ℝ × ℝ →ₗ[ℝ] Fin 2 → ℝ) := by
    intro u hu
    have hu' : u ∈ LinearMap.ker (A : ℝ × ℝ →ₗ[ℝ] Fin 2 → ℝ) := hu
    rw [hker, Submodule.mem_span_singleton] at hu'
    obtain ⟨t, rfl⟩ := hu'
    change D ![v, t • v] ∈ _
    rw [map_vec_two_smul_right]
    exact Submodule.smul_mem _ _ hz
  set n := A (1, 0) 1 ^ 2 + A (0, 1) 1 ^ 2 with hn
  set m := A (1, 0) 0 * A (1, 0) 1 + A (0, 1) 0 * A (0, 1) 1 with hm
  have hlin : A (A (1, 0) 1, A (0, 1) 1) = ![m, n] := by
    funext i
    rw [plane_apply]
    fin_cases i <;> simp [hm, hn] <;> ring
  have hw : A ((n⁻¹ * D ![v, v] 1) • (A (1, 0) 1, A (0, 1) 1)) = D ![v, v] := by
    rw [map_smul, hlin]
    have h0 := eq_of_mem_range_of_planeDet_eq_zero hdet hz
    funext i
    fin_cases i
    · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
      field_simp
      linarith
    · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp
  have hne : JetSpace.intrinsicThirdDerivative σ v ≠ 0 := by
    rw [intrinsicThirdDerivative_eq hvu hw, Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
    intro hY
    have h0 := eq_of_mem_range_of_planeDet_eq_zero hdet hY
    rw [mul_smul, map_vec_two_smul_right] at h0
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h0
    apply hT
    have h0' : n * (JetSpace.iteratedDerivative 3 le_rfl σ ![v, v, v] 0 -
        3 * (n⁻¹ * D ![v, D ![v, v] 1 • (A (1, 0) 1, A (0, 1) 1)] 0)) =
        m * (JetSpace.iteratedDerivative 3 le_rfl σ ![v, v, v] 1 -
          3 * (n⁻¹ * D ![v, D ![v, v] 1 • (A (1, 0) 1, A (0, 1) 1)] 1)) := h0
    have hnn : n * n⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
    simp only [cuspQuantity]
    rw [← hA, ← hD, ← hv, ← hn, ← hm]
    linear_combination n * h0' + (3 * n * D ![v, D ![v, v] 1 • (A (1, 0) 1, A (0, 1) 1)] 0 -
      3 * m * D ![v, D ![v, v] 1 • (A (1, 0) 1, A (0, 1) 1)] 1) * hnn
  have hmem : v ∈ ((LinearMap.ker (JetSpace.intrinsicSecondDerivative h2 σ)).map
      (JetSpace.kernel (by decide) σ).subtype : Set (ℝ × ℝ)) :=
    (mem_map_ker_intrinsicSecondDerivative h2 σ v).2 ⟨hAv, hvu⟩
  refine le_antisymm ?_ (Submodule.one_le_finrank_iff.2 fun hb => hne ?_)
  · refine (Submodule.finrank_le _).trans ?_
    have h1 := (finrank_range_eq_one_iff_planeDet hpos).2 hdet
    have h3 := Submodule.finrank_quotient_add_finrank
      (LinearMap.range (A : ℝ × ℝ →ₗ[ℝ] Fin 2 → ℝ))
    rw [Module.finrank_fin_fun] at h3
    change Module.finrank ℝ ((Fin 2 → ℝ) ⧸ LinearMap.range (A : ℝ × ℝ →ₗ[ℝ] Fin 2 → ℝ)) ≤ 1
    omega
  · have := Submodule.subset_span (R := ℝ)
      (mem_image_of_mem (JetSpace.intrinsicThirdDerivative σ) hmem)
    rwa [hb, SetLike.mem_coe, Submodule.mem_bot] at this

/-- A `3`-jet whose differential has a second coordinate that is not zero and whose cusp quantity
does not vanish lies in `S[01],1,0` exactly when its `2`-jet lies in `S[01],1`. -/
theorem mem_planeStratumThree_zero_iff
    {σ : JetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (ℝ × ℝ) (Fin 2 → ℝ) 3}
    (hpos : 0 < JetSpace.differential (show 1 ≤ 3 by decide) σ (1, 0) 1 ^ 2 +
      JetSpace.differential (show 1 ≤ 3 by decide) σ (0, 1) 1 ^ 2) (hT : cuspQuantity σ ≠ 0) :
    σ ∈ JetSpace.planeStratumThree 0 ↔
      JetSpace.truncate (show 2 ≤ 3 by decide) σ ∈ JetSpace.planeStratumTwo 0 1 1 :=
  ⟨fun h => h.1, fun h =>
    ⟨h, by rw [finrank_span_intrinsicThirdDerivative_eq_one hpos h hT]⟩⟩

/-- A `3`-jet whose differential has a second coordinate that is not zero and whose cusp quantity
does not vanish is not in `S[01],1,1`. -/
theorem notMem_planeStratumThree_one
    {σ : JetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (ℝ × ℝ) (Fin 2 → ℝ) 3}
    (hpos : 0 < JetSpace.differential (show 1 ≤ 3 by decide) σ (1, 0) 1 ^ 2 +
      JetSpace.differential (show 1 ≤ 3 by decide) σ (0, 1) 1 ^ 2) (hT : cuspQuantity σ ≠ 0) :
    σ ∉ JetSpace.planeStratumThree 1 := by
  intro h
  have h1 := h.2
  rw [finrank_span_intrinsicThirdDerivative_eq_one hpos h.1 hT] at h1
  omega

/-! ### The cusp -/

/-- The cusp `(x, y) ↦ (y³ + x y, x)` of the plane. -/
def cuspMap : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ⟯ :=
  ⟨fun p => ![p.2 ^ 3 + p.1 * p.2, p.1], (contDiff_pi.2 fun i => by
    fin_cases i
    · exact (contDiff_snd.pow 3).add (contDiff_fst.mul contDiff_snd)
    · exact contDiff_fst).contMDiff⟩

/-- The derivative of `(x, y) ↦ y³ + x y`. -/
theorem hasFDerivAt_snd_pow_three_add_mul (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => q.2 ^ 3 + q.1 * q.2)
      (p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (3 * p.2 ^ 2 + p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have h := ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).pow 3).add
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).mul (hasFDerivAt_snd (𝕜 := ℝ) (p := p)))
  refine h.congr_fderiv (ContinuousLinearMap.ext fun u => ?_)
  simp
  ring

/-- The differential of the cusp. -/
theorem fderiv_cuspMap (p : ℝ × ℝ) :
    fderiv ℝ cuspMap p = ContinuousLinearMap.pi
      ![p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (3 * p.2 ^ 2 + p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ, ContinuousLinearMap.fst ℝ ℝ ℝ] :=
  (hasFDerivAt_vecTwo (hasFDerivAt_snd_pow_three_add_mul p) hasFDerivAt_fst).fderiv

/-- The Jacobian determinant of the cusp is `-(3 y² + x)`. -/
theorem planeDet_fderiv_cuspMap (p : ℝ × ℝ) :
    planeDet (fderiv ℝ cuspMap p) = -(3 * p.2 ^ 2 + p.1) := by
  rw [fderiv_cuspMap, planeDet_pi]
  simp

/-- The second derivative of the cusp at `(x, y)` along the vertical vector is `(6 y, 0)`. -/
theorem iteratedFDeriv_two_cuspMap (p : ℝ × ℝ) :
    iteratedFDeriv ℝ 2 cuspMap p ![((0, 1) : ℝ × ℝ), (0, 1)] = ![6 * p.2, 0] := by
  have hα : HasFDerivAt (fun q : ℝ × ℝ => 3 * q.2 ^ 2 + q.1)
      ((6 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ + ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    have h := (((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).pow 2).const_mul 3).add
      (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
    refine h.congr_fderiv (ContinuousLinearMap.ext fun u => ?_)
    simp
    ring
  have h := iteratedFDeriv_two_vecTwo_fst hasFDerivAt_snd_pow_three_add_mul
    (((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).add
      (hα.smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ))) (0, 1) (0, 1)
  rw [show (cuspMap : ℝ × ℝ → Fin 2 → ℝ) = fun q => ![q.2 ^ 3 + q.1 * q.2, q.1] from rfl, h]
  simp

/-- The kernel vector of the cusp is vertical. -/
theorem kernelVector_fderiv_cuspMap (p : ℝ × ℝ) :
    kernelVector (fderiv ℝ cuspMap p) = (0, 1) := by
  simp [kernelVector, fderiv_cuspMap]

/-- The second coordinate of the cusp is a submersion. -/
theorem jet_cuspMap_pos (k : ℕ) (hk : 1 ≤ k) (p : ℝ × ℝ) :
    0 < JetSpace.differential hk (jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) k cuspMap p) (1, 0) 1 ^ 2 +
      JetSpace.differential hk (jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) k cuspMap p) (0, 1) 1 ^ 2 := by
  rw [differential_jet_vec hk cuspMap p, fderiv_cuspMap]
  simp

/-- The fold quantity of the cusp at `(x, y)` is `6 y`. -/
theorem foldQuantity_jet_cuspMap (p : ℝ × ℝ) :
    foldQuantity (jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) 2 cuspMap p) = 6 * p.2 := by
  unfold foldQuantity
  rw [iteratedDerivative_jet_vec le_rfl cuspMap p, differential_jet_vec one_le_two cuspMap p,
    kernelVector_fderiv_cuspMap, iteratedFDeriv_two_cuspMap, fderiv_cuspMap]
  simp

/-- The `2`-jet of the cusp at the origin lies in `S[01],1`. -/
theorem jet_cuspMap_mem_planeStratumTwo :
    jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) 2 cuspMap 0 ∈ JetSpace.planeStratumTwo 0 1 1 := by
  rw [mem_planeStratumTwo_zero_one_one_iff (jet_cuspMap_pos 2 one_le_two 0),
    foldQuantity_jet_cuspMap, differential_jet_vec one_le_two cuspMap, planeDet_fderiv_cuspMap]
  simp

/-- The cusp restricts to a cubic on each line through the origin. -/
theorem isLineQuartic_cuspMap :
    IsLineQuartic (cuspMap : ℝ × ℝ → Fin 2 → ℝ)
      (ContinuousLinearMap.pi ![0, ContinuousLinearMap.fst ℝ ℝ ℝ])
      (fun v => ![v.1 * v.2, 0]) (fun v => ![v.2 ^ 3, 0]) 0 := by
  refine ⟨cuspMap.contMDiff.contDiff, fun v t => funext fun i => ?_⟩
  fin_cases i
  · simp [cuspMap, Matrix.vecHead]
    ring
  · simp [cuspMap, Matrix.vecHead, Matrix.vecTail]

/-- The cusp quantity of the cusp at the origin is `6`. -/
theorem cuspQuantity_jet_cuspMap :
    cuspQuantity (jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) 3 cuspMap 0) = 6 := by
  have hL := isLineQuartic_cuspMap
  simp only [cuspQuantity, hL.differential_jet, hL.iteratedDerivative_two_jet,
    hL.iteratedDerivative_three_jet]
  simp [kernelVector]

/-- The `3`-jet of the cusp at the origin lies in `S[01],1,0`: it is a cusp jet. -/
theorem jet_cuspMap_mem_planeStratumThree :
    jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) 3 cuspMap 0 ∈ JetSpace.planeStratumThree 0 := by
  rw [mem_planeStratumThree_zero_iff (jet_cuspMap_pos 3 (by decide) 0)
    (by rw [cuspQuantity_jet_cuspMap]; norm_num)]
  exact jet_cuspMap_mem_planeStratumTwo

/-- The determinant and the fold quantity along the jets of the cusp: `(-(3 y² + x), 6 y)`. -/
theorem jetDetFold_jet_cuspMap (k : ℕ) (hk : 2 ≤ k) :
    jetDetFold k hk ∘ jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) k cuspMap =
      fun p => ![-(3 * p.2 ^ 2 + p.1), 6 * p.2] := by
  funext p
  simp only [Function.comp_apply, jetDetFold, differential_jet_vec, planeDet_fderiv_cuspMap]
  rw [show JetSpace.truncate hk (jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) k cuspMap p) =
    jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) 2 cuspMap p from rfl, foldQuantity_jet_cuspMap]

end Manifold.PlaneJet
