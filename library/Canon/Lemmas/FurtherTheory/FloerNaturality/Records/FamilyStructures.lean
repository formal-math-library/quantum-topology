/-
The complex structures of a smooth family of surfaces and of their symmetric products depend
smoothly on the parameter.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Records.SmoothDependence
import Canon.Lemmas.FurtherTheory.FloerNaturality.Records.TupleCharts
import Canon.Lemmas.FurtherTheory.FloerNaturality.SurfaceFamily

/-!
# The complex structures of a smooth family

In a smooth family `R t` of complex structures on a surface `S` the multiplications by `i`, read on
`S`, depend smoothly on `t`.  Hence so do those of the symmetric products, read on that of `S` off
the tuples with a repeated point.

## Main results

* `FurtherTheory.FloerNaturality.IsSurfaceFamily.dependsSmoothly`: the surfaces.
* `FurtherTheory.FloerNaturality.IsSurfaceFamily.dependsSmoothly_map`: the symmetric products.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter FloerAnalysis

noncomputable section

namespace FurtherTheory.FloerNaturality

section Plane

/-- The complex structure of the plane that carries `1` to the vector `α`. -/
def planeStructure (α : ℂ) : ℂ →L[ℝ] ℂ :=
  Complex.reCLM.smulRight α - Complex.imCLM.smulRight (α.im⁻¹ • (1 + α.re • α))

theorem planeStructure_apply (α v : ℂ) :
    planeStructure α v = v.re • α - v.im • α.im⁻¹ • (1 + α.re • α) := rfl

/-- A linear map for which `α` goes to `i` times the image of `1` intertwines this structure with
multiplication by `i`. -/
theorem map_planeStructure {L : ℂ →L[ℝ] ℂ} {α : ℂ} (hα : α.im ≠ 0) (hL : L α = Complex.I * L 1)
    (v : ℂ) : L (planeStructure α v) = Complex.I * L v := by
  have hv : ∀ w : ℂ, L w = w.re • L 1 + w.im • L Complex.I := fun w => by
    conv_lhs => rw [← Complex.re_add_im w]
    rw [map_add, ← map_smul, ← map_smul]
    simp [mul_comm]
  have h1 : L Complex.I = α.im⁻¹ • (L α - α.re • L 1) := by
    rw [hv α, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hα, one_smul]
  rw [planeStructure_apply, map_sub, map_smul, map_smul, map_smul, map_add, map_smul, hv v, h1, hL]
  simp only [Complex.real_smul]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Such a vector `α` is not real if the map is injective. -/
theorem im_ne_zero_of_map_eq {L : ℂ →L[ℝ] ℂ} {α : ℂ} (hinj : Injective L)
    (hL : L α = Complex.I * L 1) : α.im ≠ 0 := fun h0 => by
  have hα : α = α.re • (1 : ℂ) := by
    apply Complex.ext <;> simp [h0]
  rw [hα, map_smul, Complex.real_smul] at hL
  have h1 : (α.re : ℂ) - Complex.I ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp at this
  have h2 : L 1 = 0 := by
    have h3 : ((α.re : ℂ) - Complex.I) * L 1 = 0 := by rw [sub_mul, hL, sub_self]
    exact (mul_eq_zero.1 h3).resolve_left h1
  exact one_ne_zero (hinj (h2.trans (map_zero L).symm))

/-- The structure is smooth in `α`. -/
theorem contDiffOn_planeStructure (v : ℂ) :
    ContDiffOn ℝ ∞ (fun α => planeStructure α v) {α | α.im ≠ 0} := by
  simp only [planeStructure_apply]
  have hre : ContDiff ℝ ∞ fun α : ℂ => α.re := Complex.reCLM.contDiff
  have him : ContDiffOn ℝ ∞ (fun α : ℂ => α.im⁻¹) {α | α.im ≠ 0} :=
    Complex.imCLM.contDiff.contDiffOn.inv fun _ h => h
  have h1 : ContDiff ℝ ∞ fun α : ℂ => v.re • α := contDiff_fun_id.const_smul v.re
  have h2 : ContDiff ℝ ∞ fun α : ℂ => 1 + α.re • α :=
    contDiff_const.add (hre.fun_smul contDiff_fun_id)
  have h3 : ContDiffOn ℝ ∞ (fun α : ℂ => v.im • α.im⁻¹ • (1 + α.re • α)) {α | α.im ≠ 0} :=
    (him.fun_smul h2.contDiffOn).const_smul v.im
  exact h1.contDiffOn.sub h3

end Plane

/-- Linear maps that depend smoothly on a parameter and the point of a vector space give a smooth
map of tangent bundles. -/
theorem contMDiffOn_tangent_of_contDiffOn {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K : P → E → E →L[ℝ] E} {T : Set P} {B : Set E}
    (hK : ContDiffOn ℝ ∞ (fun x : P × E => K x.1 x.2) (T ×ˢ B)) :
    ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E).tangent ∞
      (fun q : P × TangentBundle 𝓘(ℝ, E) E =>
        (⟨q.2.1, K q.1 q.2.1 q.2.2⟩ : TangentBundle 𝓘(ℝ, E) E)) (T ×ˢ {v | v.1 ∈ B}) := by
  have h1 : ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E) ∞
      fun q : P × TangentBundle 𝓘(ℝ, E) E => q.2.1 :=
    (Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, E))).comp contMDiff_snd
  have h2 : ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E) ∞
      fun q : P × TangentBundle 𝓘(ℝ, E) E => (show E from q.2.2) :=
    (contMDiff_snd_tangentBundle_modelSpace E 𝓘(ℝ, E)).comp contMDiff_snd
  have h3 := hK.contMDiffOn.comp (s := T ×ˢ {v : TangentBundle 𝓘(ℝ, E) E | v.1 ∈ B})
    (contMDiff_fst.prodMk_space h1).contMDiffOn fun q hq => hq
  have h4 := h3.clm_apply h2.contMDiffOn
  have h5 := h1.contMDiffOn.prodMk h4
  rw [chartedSpaceSelf_prod] at h5
  exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ, E))).comp_contMDiffOn h5

namespace IsSurfaceFamily

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {R : P → Type*} [∀ b, TopologicalSpace (R b)] [∀ b, ChartedSpace ℂ (R b)]
  {B : Set P} {h : ∀ b, S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ R b}

/-- In a chart of the surface the complex structures of a smooth family are given by vectors that
depend smoothly on the parameter and the point. -/
theorem exists_planeStructure (hh : IsSurfaceFamily B h) (p₀ : S) : ∃ α : P × ℂ → ℂ,
    ContDiffOn ℝ ∞ α (B ×ˢ (chartAt ℂ p₀).target) ∧
      ∀ b ∈ B, ∀ z ∈ (chartAt ℂ p₀).target, (α (b, z)).im ≠ 0 ∧ ∀ v : ℂ,
        (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h b ∘ (chartAt ℂ p₀).symm) z
          (planeStructure (α (b, z)) v)) = Complex.I *
            (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h b ∘ (chartAt ℂ p₀).symm) z v) := by
  obtain ⟨α, hα, hj⟩ := hh.exists_structure p₀
  refine ⟨α, hα, fun b hb z hz => ?_⟩
  have hd : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (h b ∘ (chartAt ℂ p₀).symm) z :=
    (isLocalDiffeomorphAt_chartAt_symm p₀ hz).comp (hg := (h b).isLocalDiffeomorph _)
  have him := im_ne_zero_of_map_eq
    (L := (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h b ∘ (chartAt ℂ p₀).symm) z : ℂ →L[ℝ] ℂ))
    (hd.mfderivToContinuousLinearEquiv (by simp)).injective (hj b hb z hz)
  exact ⟨him, map_planeStructure him (hj b hb z hz)⟩

/-- **The complex structures of a smooth family depend smoothly on the parameter.** -/
theorem dependsSmoothly (hh : IsSurfaceFamily B h) :
    DependsSmoothly (E := ℂ) (E' := fun _ => ℂ) (Y := R) (fun t => h t)
      (fun _ _ => Complex.I • ContinuousLinearMap.id ℝ ℂ) B univ := by
  refine .of_forall (fun t _ z _ => ((h t).mfderivToContinuousLinearEquiv (by simp) z).injective)
    fun p₀ _ => ?_
  obtain ⟨α, hα, hj⟩ := hh.exists_planeStructure p₀
  have hK : ContDiffOn ℝ ∞ (fun x : P × ℂ => planeStructure (α (x.1, x.2)))
      (B ×ˢ (chartAt ℂ p₀).target) := contDiffOn_clm_apply.2 fun v =>
    (contDiffOn_planeStructure v).comp hα fun x hx => (hj x.1 hx.1 x.2 hx.2).1
  obtain ⟨u, hu, H⟩ := DependsSmoothly.exists_of_comp (E := ℂ) (E' := fun _ => ℂ) (Y := R)
    (F := fun t => h t) (N := fun _ _ => Complex.I • ContinuousLinearMap.id ℝ ℂ) (T := B)
    (m := (chartAt ℂ p₀).symm) ((chartAt ℂ p₀).open_target.mem_nhds (mem_chart_target ℂ p₀))
    (isLocalDiffeomorphAt_chartAt_symm p₀ (mem_chart_target ℂ p₀))
    (fun t _ y hy => ((isLocalDiffeomorphAt_chartAt_symm p₀ hy).comp
      (hg := (h t).isLocalDiffeomorph _)).mdifferentiableAt (by simp))
    ⟨fun t z => planeStructure (α (t, z)), fun t ht z hz v => (hj t ht z hz).2 v,
      contMDiffOn_tangent_of_contDiffOn (K := fun t z => planeStructure (α (t, z))) hK⟩
  rw [(chartAt ℂ p₀).left_inv (mem_chart_source ℂ p₀)] at hu
  exact ⟨u, hu, H.mono subset_rfl inter_subset_right⟩

/-- **The complex structures of the symmetric products of a smooth family depend smoothly on the
parameter**, off the tuples with a repeated point. -/
theorem dependsSmoothly_map [Nonempty S] [∀ b, RiemannSurface (R b)] [∀ b, Nonempty (R b)]
    (hh : IsSurfaceFamily B h) (d : ℕ) :
    DependsSmoothly (E := Fin d → ℂ) (E' := fun _ => Fin d → ℂ)
      (Y := fun t => SymmetricProductSpace (R t) d) (fun t => SymmetricProductSpace.map (h t))
      (fun _ _ => Complex.I • ContinuousLinearMap.id ℝ (Fin d → ℂ)) B (repeatedTuples S d)ᶜ := by
  refine .of_forall (fun t _ z hz => ((isLocalDiffeomorphAt_map (h t)
    hz).mfderivToContinuousLinearEquiv (by simp)).injective) fun x₀ hx₀ => ?_
  obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x₀
  have hp : Injective p := not_not.1 fun hp => hx₀ ⟨p, hp, rfl⟩
  choose α hα hj using fun k => hh.exists_planeStructure (p k)
  set m : (Fin d → ℂ) → SymmetricProductSpace S d := fun y =>
    SymmetricProductSpace.mk fun k => (chartAt ℂ (p k)).symm (y k) with hm
  set y₀ : Fin d → ℂ := fun k => chartAt ℂ (p k) (p k) with hy₀
  have hpt : (fun k => (chartAt ℂ (p k)).symm (y₀ k)) = p :=
    funext fun k => (chartAt ℂ (p k)).left_inv (mem_chart_source ℂ (p k))
  have hmy : m y₀ = SymmetricProductSpace.mk p := congrArg SymmetricProductSpace.mk hpt
  set C : Set (Fin d → ℂ) := {y | ∀ k, y k ∈ (chartAt ℂ (p k)).target} with hC
  have hCn : C ∈ 𝓝 y₀ := by
    have : C = univ.pi fun k => (chartAt ℂ (p k)).target := by ext; simp [hC]
    rw [this]
    exact set_pi_mem_nhds finite_univ fun k _ =>
      (chartAt ℂ (p k)).open_target.mem_nhds (mem_chart_target ℂ (p k))
  have hcomp : ∀ t, SymmetricProductSpace.map (h t) ∘ m = fun y : Fin d → ℂ =>
      SymmetricProductSpace.mk fun k => (h t ∘ (chartAt ℂ (p k)).symm) (y k) := fun t =>
    funext fun y => SymmetricProductSpace.map_mk _ _
  have hψ : ∀ t, ∀ y ∈ C, ∀ k, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (h t ∘ (chartAt ℂ (p k)).symm) (y k) := fun t y hy k =>
    ((isLocalDiffeomorphAt_chartAt_symm (p k) (hy k)).comp
      (hg := (h t).isLocalDiffeomorph _)).contMDiffAt
  set K : P → (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] Fin d → ℂ := fun t y =>
    ContinuousLinearMap.pi fun k => (planeStructure (α k (t, y k))).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℂ) k) with hK
  have hKs : ContDiffOn ℝ ∞ (fun x : P × (Fin d → ℂ) => K x.1 x.2) (B ×ˢ C) := by
    refine contDiffOn_clm_apply.2 fun v => contDiffOn_pi.2 fun k => ?_
    have h1 : ContDiffOn ℝ ∞ (fun x : P × (Fin d → ℂ) => α k (x.1, x.2 k)) (B ×ˢ C) :=
      (hα k).comp (contDiff_fst.prodMk ((contDiff_apply ℝ ℂ k).comp contDiff_snd)).contDiffOn
        fun x hx => ⟨hx.1, hx.2 k⟩
    exact (contDiffOn_planeStructure (v k)).comp h1 fun x hx => (hj k x.1 hx.1 (x.2 k) (hx.2 k)).1
  have hint : ∀ t ∈ B, ∀ y ∈ C, ∀ v : Fin d → ℂ,
      (show Fin d → ℂ from mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
        (SymmetricProductSpace.map (h t) ∘ m) y (K t y v)) =
        Complex.I • (show Fin d → ℂ from mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
          (SymmetricProductSpace.map (h t) ∘ m) y v) := fun t ht y hy v => by
    rw [hcomp, mfderiv_mk_tuple (hψ t y hy), mfderiv_mk_tuple (hψ t y hy)]
    exact (congrArg _ (funext fun k => (hj k t ht (y k) (hy k)).2 (v k))).trans
      (mkDeriv_smul_I _ _)
  obtain ⟨u, hu, H⟩ := DependsSmoothly.exists_of_comp (E := Fin d → ℂ) (E' := fun _ => Fin d → ℂ)
    (Y := fun t => SymmetricProductSpace (R t) d) (F := fun t => SymmetricProductSpace.map (h t))
    (N := fun _ _ => Complex.I • ContinuousLinearMap.id ℝ (Fin d → ℂ)) (T := B) (m := m) hCn
    (isLocalDiffeomorphAt_mk_tuple (fun k => isLocalDiffeomorphAt_chartAt_symm (p k)
      (mem_chart_target ℂ (p k))) (by rwa [hpt]))
    (fun t _ y hy => by
      rw [hcomp]
      exact (contMDiffAt_mk_tuple (hψ t y hy)).mdifferentiableAt (by simp))
    ⟨K, hint, contMDiffOn_tangent_of_contDiffOn hKs⟩
  rw [hmy] at hu
  exact ⟨u, hu, H.mono subset_rfl inter_subset_right⟩

end IsSurfaceFamily

end FurtherTheory.FloerNaturality
