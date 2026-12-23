/-
Slices for the conjugation action on the representations of a surface group.
-/
import Canon.Lemmas.Goldman.Symplectic.Parametrization
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Analysis.RCLike.Basic

/-!
# Slices for conjugation

The stabiliser of a representation is tangent to its infinitesimal centraliser `Z` and a
neighbourhood of the identity is a transversal times the stabiliser.  When `Z` lies in the centre,
the dimension of a parametrisation is that of the cocycles and it splits into the transversal and
a slice.

## Main results

* `Goldman.exists_stabilizer_param`: the smooth germ of the stabiliser.
* `Goldman.exists_eventually_eq_transversal_mul_of_fixed`: the splitting of the group.
* `Goldman.finrank_param_add_of_fixed`: the dimension of a parametrisation.
* `Goldman.exists_slice_of_fixed`: the splitting of a parametrisation.
-/

open Set Filter Function LieGroup.ChartCalculus TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace Goldman

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G]
  {π : Type*} [Group π]

/-- A representation conjugated by a group element. -/
abbrev conjHom (k : G) (φ : π →* G) : π →* G := (MulAut.conj k).toMonoidHom.comp φ

omit [TopologicalSpace G] in
/-- Conjugations compose. -/
theorem conjHom_mul (k l : G) (φ : π →* G) : conjHom (k * l) φ = conjHom k (conjHom l φ) :=
  MonoidHom.ext fun γ => by simp [mul_assoc]

omit [TopologicalSpace G] in
/-- Conjugation by `1`. -/
@[simp] theorem conjHom_one (φ : π →* G) : conjHom 1 φ = φ := MonoidHom.ext fun γ => by simp

variable (E) in
/-- The inverse chart at the identity, based at the origin, on a subspace of the Lie algebra. -/
def transversal (C : Submodule 𝕜 E) (c : C) : G := param 𝓘(𝕜, E) G (origin 𝓘(𝕜, E) G + c)

variable [LieGroup 𝓘(𝕜, E) ∞ G]

/-- The variation of a conjugated family. -/
theorem rightLogDeriv_conjHom {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P] {f : P → G}
    {ρ : P → (π →* G)} {p : P} (hf : ContMDiffAt 𝓘(𝕜, P) 𝓘(𝕜, E) ∞ f p)
    (hρ : ∀ γ, ContMDiffAt 𝓘(𝕜, P) 𝓘(𝕜, E) ∞ (fun q => ρ q γ) p) (γ : π) (v : P) :
    rightLogDeriv 𝓘(𝕜, E) (fun q => conjHom (f q) (ρ q) γ) p v =
      rightLogDeriv 𝓘(𝕜, E) f p v + chartAd 𝓘(𝕜, E) (f p)
          (rightLogDeriv 𝓘(𝕜, E) (fun q => ρ q γ) p v) -
        chartAd 𝓘(𝕜, E) (conjHom (f p) (ρ p) γ) (rightLogDeriv 𝓘(𝕜, E) f p v) := by
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  rw [rightLogDeriv_mul 𝓘(𝕜, E) (x := fun q => f q * ρ q γ) (y := fun q => (f q)⁻¹)
    (hf.mul (hρ γ)) hf.inv, rightLogDeriv_mul 𝓘(𝕜, E) (x := f) (y := fun q => ρ q γ) hf (hρ γ)]
  have hinv : rightLogDeriv 𝓘(𝕜, E) (fun q => (f q)⁻¹) p v =
      -chartAd 𝓘(𝕜, E) (f p)⁻¹ (rightLogDeriv 𝓘(𝕜, E) f p v) := by
    have h := DFunLike.congr_fun
      (rightLogDeriv_mul 𝓘(𝕜, E) (x := fun q => (f q)⁻¹) (y := f) hf.inv hf) v
    simp only [inv_mul_cancel, rightLogDeriv_const, add_apply, zero_apply,
      ContinuousLinearMap.comp_apply] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  simp only [add_apply, ContinuousLinearMap.comp_apply, hinv, map_neg, chartAd_mul]
  abel

/-- The transversal is smooth near `0` with derivative the inclusion. -/
theorem rightLogDeriv_transversal (C : Submodule 𝕜 E) [FiniteDimensional 𝕜 C] :
    (∀ᶠ c in 𝓝 (0 : C), ContMDiffAt 𝓘(𝕜, C) 𝓘(𝕜, E) ∞ (transversal E (G := G) C) c) ∧
      transversal E (G := G) C 0 = 1 ∧
      ∀ v : C, rightLogDeriv 𝓘(𝕜, E) (transversal E (G := G) C) 0 v = v := by
  have h0 : transversal E (G := G) C 0 = 1 := by simp [transversal]
  have hc : ContDiff 𝕜 ∞ fun c : C => origin 𝓘(𝕜, E) G + (c : E) :=
    contDiff_const.add C.subtypeL.contDiff
  refine ⟨?_, h0, fun v => ?_⟩
  · have ht : ∀ᶠ c : C in 𝓝 0, origin 𝓘(𝕜, E) G + (c : E) ∈ (extChartAt 𝓘(𝕜, E) (1 : G)).target :=
      hc.continuous.continuousAt.preimage_mem_nhds
        ((isOpen_extChartAt_target (I := 𝓘(𝕜, E)) (1 : G)).mem_nhds
          (by rw [Submodule.coe_zero, add_zero]
              exact mem_extChartAt_target (I := 𝓘(𝕜, E)) (1 : G)))
    exact ht.mono fun c hcc => (contMDiffAt_param 𝓘(𝕜, E) hcc).comp c
      (f := fun c : C => origin 𝓘(𝕜, E) G + (c : E)) hc.contDiffAt.contMDiffAt
  · have hp : ContMDiffAt 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ (param 𝓘(𝕜, E) G) (origin 𝓘(𝕜, E) G + ((0 : C) : E)) :=
      contMDiffAt_param 𝓘(𝕜, E)
          (by rw [Submodule.coe_zero, add_zero]; exact mem_extChartAt_target (I := 𝓘(𝕜, E)) (1 : G))
    have hd : HasFDerivAt (fun c : C => origin 𝓘(𝕜, E) G + (c : E)) C.subtypeL 0 :=
      C.subtypeL.hasFDerivAt.const_add _
    show rightLogDeriv 𝓘(𝕜, E) (fun c : C => param 𝓘(𝕜, E) G (origin 𝓘(𝕜, E) G + (c : E))) 0 v = v
    rw [rightLogDeriv_comp 𝓘(𝕜, E) (y := param 𝓘(𝕜, E) G)
        (f := fun c : C => origin 𝓘(𝕜, E) G + (c : E)) hp
      hd.differentiableAt, hd.fderiv]
    show chartAd 𝓘(𝕜, E) (param 𝓘(𝕜, E) G _) (chartLogDeriv 𝓘(𝕜, E) G _ (v : E)) = _
    simp [chartLogDeriv_origin]

variable [FiniteDimensional 𝕜 E] {g : ℕ} (e : π ≃* SurfaceGroup g) {φ : π →* G}

section Minimal

variable (hφ : φ ∈ minimalInfinitesimalCentralizer 𝓘(𝕜, E) G π)

include hφ in
omit [FiniteDimensional 𝕜 E] in
/-- The vectors that an infinitesimal conjugation at `φ` leaves fixed are central. -/
theorem mem_center_of_forall_fixed {X : E} (h : ∀ γ, chartAd 𝓘(𝕜, E) (φ γ) X = X) :
    X ∈ centerSubmodule 𝓘(𝕜, E) G := by
  rw [minimalInfinitesimalCentralizer_eq] at hφ
  exact invariants_chartAdRep_le_center 𝓘(𝕜, E) ((hφ X).1 h)

omit [FiniteDimensional 𝕜 E] in
/-- In a connected group central vectors are fixed by every representation. -/
theorem chartAd_eq_of_mem_center [PreconnectedSpace G] {X : E}
    (h : X ∈ centerSubmodule 𝓘(𝕜, E) G) (γ : π) : chartAd 𝓘(𝕜, E) (φ γ) X = X :=
  chartAd_apply_of_mem_centerSubmodule 𝓘(𝕜, E) h (φ γ)

end Minimal

omit [LieGroup 𝓘(𝕜, E) ∞ G] [FiniteDimensional 𝕜 E] in
include e in
/-- The coordinates at a representation determine the representations near it. -/
theorem eq_of_genCoord_eq {φ₁ φ₂ : π →* G}
    (h1 : ∀ i, (genValues e φ i)⁻¹ * genValues e φ₁ i ∈ (extChartAt 𝓘(𝕜, E) (1 : G)).source)
    (h2 : ∀ i, (genValues e φ i)⁻¹ * genValues e φ₂ i ∈ (extChartAt 𝓘(𝕜, E) (1 : G)).source)
    (h : genCoord (𝕜 := 𝕜) (E := E) e (genValues e φ) φ₁ =
      genCoord (𝕜 := 𝕜) e (genValues e φ) φ₂) : φ₁ = φ₂ :=
  genValues_injective e <| funext fun i =>
    mul_left_cancel ((extChartAt 𝓘(𝕜, E) (1 : G)).injOn (h1 i) (h2 i) (congrFun h i))

variable {Z : Submodule 𝕜 E} (hφ : φ ∈ centralizerLocus G π Z)

include e hφ in
/-- **The stabiliser is tangent to the centraliser**: a smooth germ of elements fixing `φ` whose
derivative is the inclusion of the infinitesimal centraliser. -/
theorem exists_stabilizer_param :
    ∃ z : Z → G,
      ContMDiffAt 𝓘(𝕜, Z) 𝓘(𝕜, E) ∞ z 0 ∧ z 0 = 1 ∧
      (∀ v, rightLogDeriv 𝓘(𝕜, E) z 0 v = (v : E)) ∧ ∀ᶠ w in 𝓝 0, conjHom (z w) φ = φ := by
  have := FiniteDimensional.complete 𝕜 E
  let f : E → Fin g ⊕ Fin g → E := fun a =>
    genCoord (𝕜 := 𝕜) e (genValues e φ) (conjHom (param 𝓘(𝕜, E) G a) φ)
  set o := origin 𝓘(𝕜, E) G
  have hev : ∀ᶠ a in 𝓝 o,
      (∀ i, (genValues e φ i)⁻¹ * genValues e (conjHom (param 𝓘(𝕜, E) G a) φ) i ∈
      (extChartAt 𝓘(𝕜, E) (1 : G)).source) ∧ a ∈ (extChartAt 𝓘(𝕜, E) (1 : G)).target ∧
        Injective (chartLogDeriv 𝓘(𝕜, E) G a) := by
    have hsm := contMDiffAt_param 𝓘(𝕜, E) (mem_extChartAt_target (I := 𝓘(𝕜, E)) (1 : G))
    refine (eventually_all.2 fun i => ?_).and
      ((isOpen_extChartAt_target (I := 𝓘(𝕜, E)) (1 : G)).eventually_mem (mem_extChartAt_target 1)
          |>.and ?_)
    · refine eventually_mem_chart 𝓘(𝕜, E) (f := fun a =>
        (genValues e φ i)⁻¹ * genValues e (conjHom (param 𝓘(𝕜, E) G a) φ) i) ?_ ?_
      · exact (contMDiffAt_const.mul ((hsm.mul contMDiffAt_const).mul hsm.inv)).continuousAt
      · simp [genValues, o]
    · refine (contDiffAt_logDeriv 𝓘(𝕜, E) hsm).continuousAt.preimage_mem_nhds
        (ContinuousLinearMap.isOpen_injective.mem_nhds ?_)
      show Injective (chartLogDeriv 𝓘(𝕜, E) G (origin 𝓘(𝕜, E) G))
      rw [chartLogDeriv_origin]
      exact fun a b h => h
  have hval : ∀ a ∈ (extChartAt 𝓘(𝕜, E) (1 : G)).target, ∀ γ,
      ContMDiffAt 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ (fun b => conjHom (param 𝓘(𝕜, E) G b) φ γ) a := fun a ha γ =>
    ((contMDiffAt_param 𝓘(𝕜, E) ha).mul contMDiffAt_const).mul (contMDiffAt_param 𝓘(𝕜, E) ha).inv
  have hfs : ∀ᶠ a in 𝓝 o, ContDiffAt 𝕜 ∞ f a := hev.mono fun a ha => contDiffAt_pi.2 fun i =>
    contDiffAt_chart_comp 𝓘(𝕜, E) (contMDiffAt_const.mul (hval a ha.2.1 _))
      (by rw [← extChartAt_source 𝓘(𝕜, E)]; exact ha.1 i)
  have hvar : ∀ a ∈ (extChartAt 𝓘(𝕜, E) (1 : G)).target, ∀ γ v,
      rightLogDeriv 𝓘(𝕜, E) (fun b => conjHom (param 𝓘(𝕜, E) G b) φ γ) a v =
        rightLogDeriv 𝓘(𝕜, E) (param 𝓘(𝕜, E) G) a v - chartAd 𝓘(𝕜, E)
            (conjHom (param 𝓘(𝕜, E) G a) φ γ)
          (rightLogDeriv 𝓘(𝕜, E) (param 𝓘(𝕜, E) G) a v) := fun a ha γ v => by
    rw [rightLogDeriv_conjHom (ρ := fun _ => φ) (contMDiffAt_param 𝓘(𝕜, E) ha)
      (fun _ => contMDiffAt_const) γ v]
    simp
  have ho : rightLogDeriv 𝓘(𝕜, E) (param 𝓘(𝕜, E) G) o = ContinuousLinearMap.id 𝕜 E := by
    show chartAd 𝓘(𝕜, E) (param 𝓘(𝕜, E) G o) ∘L chartLogDeriv 𝓘(𝕜, E) G o = _
    simp [o, chartLogDeriv_origin]
  have hker₀ : ∀ v, fderiv 𝕜 f o v = 0 ↔ v ∈ Z := fun v => by
    have key : ∀ i, chartAd 𝓘(𝕜, E) (genValues e φ i) (fderiv 𝕜 f o v i) =
        v - chartAd 𝓘(𝕜, E) (genValues e φ i) v := fun i => by
      have h := (fderiv_genCoord e (ρ := fun a => conjHom (param 𝓘(𝕜, E) G a) φ) (p := o)
        (hval o (mem_extChartAt_target 1)) v i).symm.trans
          (hvar o (mem_extChartAt_target 1) (e.symm (PresentedGroup.of i)) v)
      simpa [o, ho, f, genValues] using h
    constructor
    · intro h
      have h' : v ∈ familyFixedSpace 𝓘(𝕜, E) (genValues e φ) (basePoint 𝓘(𝕜, E) g G) := by
        refine (mem_familyFixedSpace 𝓘(𝕜, E)).2 fun i => ?_
        have := key i
        rw [h, Pi.zero_apply, map_zero] at this
        simpa using (sub_eq_zero.1 this.symm).symm
      rwa [(mem_centralizerLocus_iff e φ).1 hφ] at h'
    · intro h
      funext i
      have := key i
      rw [genValues, (hφ v).2 h, sub_self] at this
      have h2 := congrArg (chartAd 𝓘(𝕜, E) (φ (e.symm (PresentedGroup.of i)))⁻¹) this
      simpa [← ContinuousLinearMap.comp_apply, ← chartAd_mul] using h2
  have hkerEq : LinearMap.ker (fderiv 𝕜 f o).toLinearMap = Z := by
    ext v
    simpa using hker₀ v
  have hrank : ∀ᶠ a in 𝓝 o, Module.finrank 𝕜 (LinearMap.range (fderiv 𝕜 f a).toLinearMap) ≤
      Module.finrank 𝕜 (LinearMap.range (fderiv 𝕜 f o).toLinearMap) := by
    filter_upwards [hev, hfs] with a ⟨hsrc, ha, hinj⟩ hfa
    let θ : E ≃ₗ[𝕜] E :=
      LinearEquiv.ofInjectiveEndo (chartLogDeriv 𝓘(𝕜, E) G a).toLinearMap hinj
    have hle : Z.map θ.symm.toLinearMap ≤ LinearMap.ker (fderiv 𝕜 f a).toLinearMap := by
      rintro _ ⟨z, hz, rfl⟩
      -- infinitesimal conjugation by the moved vector fixes the moved representation
      have hθz : rightLogDeriv 𝓘(𝕜, E) (param 𝓘(𝕜, E) G) a (θ.symm z) =
          chartAd 𝓘(𝕜, E) (param 𝓘(𝕜, E) G a) z :=
        congrArg (chartAd 𝓘(𝕜, E) (param 𝓘(𝕜, E) G a)) (θ.apply_symm_apply z)
      refine LinearMap.mem_ker.2 (funext fun i => ?_)
      have hzero : mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E)
          (fun b => conjHom (param 𝓘(𝕜, E) G b) φ (e.symm (PresentedGroup.of i))) a
          (θ.symm z) = 0 := by
        rw [← rightLogDeriv_eq_zero_iff 𝓘(𝕜, E) (hval a ha _), hvar a ha, hθz, sub_eq_zero,
          ← ContinuousLinearMap.comp_apply, ← chartAd_mul]
        simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
          inv_mul_cancel_right, chartAd_mul, ContinuousLinearMap.comp_apply, (hφ z).2 hz _]
      have hout : MDifferentiableAt 𝓘(𝕜, E) 𝓘(𝕜, E)
          (fun h => chart 𝓘(𝕜, E) G ((genValues e φ i)⁻¹ * h))
          (conjHom (param 𝓘(𝕜, E) G a) φ (e.symm (PresentedGroup.of i))) :=
        ((contMDiffAt_extChartAt' (n := ∞)
          (by rw [← extChartAt_source 𝓘(𝕜, E)]; exact hsrc i)).comp _
          (contMDiffAt_const.mul contMDiffAt_id)).mdifferentiableAt (by simp)
      have h1 := mfderiv_comp_apply a hout ((hval a ha _).mdifferentiableAt (by simp)) (θ.symm z)
      rw [hzero] at h1
      show fderiv 𝕜 f a (θ.symm z) i = 0
      refine (DFunLike.congr_fun (fderiv_apply (i := i) (hfa.differentiableAt (by simp)))
        (θ.symm z)).symm.trans ?_
      rw [← mfderiv_eq_fderiv]
      exact h1.trans (map_zero _)
    have hk : Module.finrank 𝕜 Z ≤
        Module.finrank 𝕜 (LinearMap.ker (fderiv 𝕜 f a).toLinearMap) :=
      (θ.symm.submoduleMap Z).finrank_eq.trans_le
          (Submodule.finrank_mono hle)
    have h1 := LinearMap.finrank_range_add_finrank_ker (fderiv 𝕜 f a).toLinearMap
    have h2 := LinearMap.finrank_range_add_finrank_ker (fderiv 𝕜 f o).toLinearMap
    rw [hkerEq] at h2
    omega
  obtain ⟨e₁, ho₁, he₁o, -, he₁t, he₁lev, he₁d⟩ := exists_levelSet_chart f o hfs hrank
  let incl : Z →L[𝕜] LinearMap.ker (fderiv 𝕜 f o).toLinearMap :=
    (LinearEquiv.ofEq _ _ hkerEq.symm).toLinearMap.toContinuousLinearMap
  let j : Z → E := fun w => e₁.symm (0, incl w)
  have hj0 : j 0 = o := by
    show e₁.symm (0, incl 0) = o
    rw [map_zero]
    exact (congrArg e₁.symm he₁o.symm).trans (e₁.left_inv ho₁)
  have h0t : ((0 : LinearMap.range (fderiv 𝕜 f o).toLinearMap), incl 0) ∈ e₁.target := by
    have := e₁.map_source ho₁
    rw [he₁o] at this
    rw [map_zero]
    exact this
  have hjs : ContDiffAt 𝕜 ∞ j 0 :=
    (he₁t.contDiffAt (e₁.open_target.mem_nhds h0t)).comp (0 : Z)
      (contDiffAt_const.prodMk incl.contDiff.contDiffAt)
  have hpj : ContMDiffAt 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ (param 𝓘(𝕜, E) G) (j 0) :=
    hj0 ▸ contMDiffAt_param 𝓘(𝕜, E) (mem_extChartAt_target (1 : G))
  refine ⟨fun w => param 𝓘(𝕜, E) G (j w), hpj.comp 0 hjs.contMDiffAt, by simp [hj0, o],
    fun v => ?_, ?_⟩
  · have hd : HasFDerivAt j ((LinearMap.ker (fderiv 𝕜 f o).toLinearMap).subtypeL ∘L incl) 0 :=
      HasFDerivAt.comp (0 : Z)
        (g := fun w => e₁.symm (0, w)) (f := incl) ((map_zero incl).symm ▸ he₁d) incl.hasFDerivAt
    rw [rightLogDeriv_comp 𝓘(𝕜, E) (y := param 𝓘(𝕜, E) G) hpj hd.differentiableAt, hd.fderiv,
      hj0, ho]
    rfl
  · have hjc : Tendsto j (𝓝 0) (𝓝 o) := hj0 ▸ hjs.continuousAt.tendsto
    have hto : ∀ᶠ w in 𝓝 (0 : Z),
        ((0 : LinearMap.range (fderiv 𝕜 f o).toLinearMap), incl w) ∈ e₁.target :=
      (continuous_const.prodMk incl.continuous).continuousAt.preimage_mem_nhds
        (e₁.open_target.mem_nhds h0t)
    filter_upwards [hjc.eventually hev, hto] with w hw hwt
    refine eq_of_genCoord_eq e hw.1 (fun i => ?_) ?_
    · rw [inv_mul_cancel]; exact mem_extChartAt_source 1
    · have := (he₁lev (j w) (e₁.map_target hwt)).2 (by
        show (e₁ (e₁.symm _)).1 = 0
        rw [e₁.right_inv hwt])
      simpa [f, o] using this

include e hφ in
/-- **A neighbourhood of the identity splits**: every element near `1` is a small element of a
complement of the centraliser times an element fixing `φ`. -/
theorem exists_eventually_eq_transversal_mul_of_fixed {C : Submodule 𝕜 E}
    (hC : IsCompl Z C) {N : Set C} (hN : N ∈ 𝓝 0) :
    ∀ᶠ k in 𝓝 (1 : G), ∃ c ∈ N, ∃ z, conjHom z φ = φ ∧ k = transversal E C c * z := by
  have := FiniteDimensional.complete 𝕜 E
  obtain ⟨z, hz, hz0, hzd, hzf⟩ := exists_stabilizer_param e hφ
  obtain ⟨hts, ht0, htd⟩ := rightLogDeriv_transversal (G := G) C
  have hft : ContMDiffAt 𝓘(𝕜, C × Z) 𝓘(𝕜, E) ∞
      (fun y : C × Z => transversal E (G := G) C y.1) 0 :=
    ContMDiffAt.comp (0 : C × Z) (g := transversal E (G := G) C)
      (f := Prod.fst) hts.self_of_nhds contDiff_fst.contDiffAt.contMDiffAt
  have hfz : ContMDiffAt 𝓘(𝕜, C × Z) 𝓘(𝕜, E) ∞
      (fun y : C × Z => z y.2) 0 :=
    ContMDiffAt.comp (0 : C × Z) (g := z) (f := Prod.snd) hz
      contDiff_snd.contDiffAt.contMDiffAt
  set h := fun y : C × Z =>
    chart 𝓘(𝕜, E) G (transversal E C y.1 * z y.2) with hh
  have hh0 : transversal E (G := G) C (0 : C × Z).1 *
      z (0 : C × Z).2 = 1 := by simp [ht0, hz0]
  have hs : ContDiffAt 𝕜 ∞ h 0 :=
    contDiffAt_chart_comp_of_eq_one 𝓘(𝕜, E) (hft.mul hfz) hh0
  have hd : ∀ y, fderiv 𝕜 h 0 y = (y.1 : E) + (y.2 : E) := by
    intro y
    have h1 : rightLogDeriv 𝓘(𝕜, E) (fun y : C × Z =>
        transversal E (G := G) C y.1 * z y.2) 0 y = fderiv 𝕜 h 0 y := by
      rw [rightLogDeriv, hh0, chartAd_one, ContinuousLinearMap.id_comp,
        logDeriv_of_eq_one 𝓘(𝕜, E)
          (x := fun y : C × Z => transversal E (G := G) C y.1 * z y.2) hh0]
    rw [rightLogDeriv_mul 𝓘(𝕜, E) hft hfz,
        rightLogDeriv_comp 𝓘(𝕜, E) (y := transversal E (G := G) C)
        (f := Prod.fst) hts.self_of_nhds differentiableAt_fst,
      rightLogDeriv_comp 𝓘(𝕜, E) (y := z) (f := Prod.snd) hz differentiableAt_snd] at h1
    refine h1.symm.trans ?_
    simp [ht0, fderiv_fst, fderiv_snd, htd, hzd]
  have hsurj : LinearMap.range (fderiv 𝕜 h 0).toLinearMap = ⊤ := by
    refine LinearMap.range_eq_top.2 fun X => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ :=
      Submodule.mem_sup.1 (hC.sup_eq_top ▸ Submodule.mem_top : X ∈ Z ⊔ C)
    exact ⟨(⟨b, hb⟩, ⟨a, ha⟩), (hd _).trans (add_comm b a)⟩
  have hmap := (hs.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj hsurj
  have hsrc := eventually_mem_chart 𝓘(𝕜, E) (hft.mul hfz).continuousAt hh0
  have hN' : ∀ᶠ y in 𝓝 (0 : C × Z), y.1 ∈ N ∧ conjHom (z y.2) φ = φ ∧
      transversal E (G := G) C y.1 * z y.2 ∈ (extChartAt 𝓘(𝕜, E) (1 : G)).source :=
    ((continuous_fst.tendsto' _ _ rfl).eventually_mem hN).and
      (((continuous_snd.tendsto' _ _ rfl).eventually hzf).and hsrc)
  have himg : h '' {y | y.1 ∈ N ∧ conjHom (z y.2) φ = φ ∧
      transversal E (G := G) C y.1 * z y.2 ∈ (extChartAt 𝓘(𝕜, E) (1 : G)).source} ∈
      𝓝 (origin 𝓘(𝕜, E) G) := by
    have := hmap ▸ Filter.image_mem_map (m := h) hN'
    rwa [show h 0 = origin 𝓘(𝕜, E) G by rw [hh]; exact congrArg _ hh0] at this
  filter_upwards [(continuousAt_extChartAt (I := 𝓘(𝕜, E)) (1 : G)).preimage_mem_nhds himg,
    extChartAt_source_mem_nhds (I := 𝓘(𝕜, E)) (1 : G)] with k ⟨y, ⟨hy, hfix, hys⟩, hyk⟩ hks
  exact ⟨y.1, hy, z y.2, hfix, ((extChartAt 𝓘(𝕜, E) (1 : G)).injOn hys hks hyk).symm⟩

variable (B : E →L[𝕜] E →L[𝕜] 𝕜)
  (hB : ∀ (k : G) (a b : E), B (chartAd 𝓘(𝕜, E) k a) (chartAd 𝓘(𝕜, E) k b) = B a b)
  (hsym : ∀ a b : E, B a b = B b a) (hnd : ∀ a, (∀ b, B a b = 0) → a = 0)
  {n : ℕ} {V : Opens (EuclideanSpace 𝕜 (Fin n))}
  {ψ : V → (π →* G)} (hψ : IsLocalParametrization 𝓘(𝕜, E) ψ) (x : V) (hx : ψ x = φ)

include e hφ B hB hsym hnd hψ hx in
/-- **The dimension of a parametrisation** at a point with central infinitesimal centraliser: the
cocycles. -/
theorem finrank_param_add_of_fixed (hZ : Z ≤ centerSubmodule 𝓘(𝕜, E) G) :
    n + Module.finrank 𝕜 E = 2 * g * Module.finrank 𝕜 E + Module.finrank 𝕜 Z := by
  have := FiniteDimensional.complete 𝕜 E
  set ρ₀ := (chartAdRep 𝓘(𝕜, E)).comp
    (translatedFamily 𝓘(𝕜, E) (genValues e φ) (basePoint 𝓘(𝕜, E) g G)) with hρ₀
  set a : Fin g → FreeGroup (Fin g ⊕ Fin g) := fun i => FreeGroup.of (Sum.inl i)
  set b : Fin g → FreeGroup (Fin g ⊕ Fin g) := fun i => FreeGroup.of (Sum.inr i)
  set D := relatorDifferential ρ₀ a b
  let A : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] (Fin g → E) × (Fin g → E) :=
    { toFun := fun v =>
        (fun i => paramVariation (E := E) ψ x v (e.symm (PresentedGroup.of (.inl i))),
        fun i => paramVariation (E := E) ψ x v (e.symm (PresentedGroup.of (.inr i))))
      map_add' := fun v w => by simp [paramVariation, Prod.ext_iff, funext_iff]
      map_smul' := fun r v => by simp [paramVariation, Prod.ext_iff, funext_iff] }
  have htr : ∀ w, translatedFamily 𝓘(𝕜, E) (genValues e φ) (basePoint 𝓘(𝕜, E) g G) w =
      FreeGroup.lift (genValues e φ) w := fun w => by simp [translatedFamily]
  have hrange : LinearMap.range A = LinearMap.ker D := by
    refine le_antisymm ?_ fun ξ hξ => ?_
    · rintro _ ⟨v, rfl⟩
      have h1 := relatorDifferential_apply_cocycle (ρ := ρ₀) (a := a) (b := b)
        (u := fun w => paramVariation (E := E) ψ x v
          (e.symm (PresentedGroup.mk {SurfaceGroup.relator g} w))) fun c d => by
          rw [map_mul, map_mul, hψ.paramVariation_mul, apply_symm_mk, hx]
          simp [hρ₀, htr]
      rw [← freeRelator, freeRelator_eq_relator, PresentedGroup.one_of_mem (mem_singleton _),
        map_one] at h1
      have hu1 : paramVariation (E := E) ψ x v 1 = 0 := by
        simpa using hψ.paramVariation_mul x v 1 1
      exact LinearMap.mem_ker.2 (h1.symm.trans hu1)
    · let act : Representation 𝕜 π E := (chartAdRep 𝓘(𝕜, E)).comp φ
      obtain ⟨u, hu, huv⟩ := exists_surfaceCocycle (ρ := act.comp e.symm.toMonoidHom) ξ (by
        refine Eq.trans ?_ hξ
        simp only [D, relatorDifferential, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [hρ₀, htr, ← apply_symm_mk, a, b, act, commutatorPrefix, surfaceA, surfaceB,
          PresentedGroup.of, map_list_prod, List.map_take, List.map_ofFn, Function.comp_def,
          map_commutatorElement])
      obtain ⟨v, hv⟩ := hψ.exists_paramVariation_eq_of_fixed e B hB hsym hnd hZ x (hx.symm ▸ hφ)
        (u := fun γ => u (e γ)) fun c d => by simp [hu, act, hx]
      refine ⟨v, Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩
      · show paramVariation (E := E) ψ x v _ = _
        rw [hv]
        simpa [surfaceA] using (huv i).1
      · show paramVariation (E := E) ψ x v _ = _
        rw [hv]
        simpa [surfaceB] using (huv i).2
  have hinj : Injective A := (injective_iff_map_eq_zero A).2 fun v hv =>
    hψ.eq_zero_of_paramVariation x v fun γ => by
      obtain ⟨w, hw⟩ := PresentedGroup.mk_surjective _ (e γ)
      rw [← e.symm_apply_apply γ, ← hw]
      clear hw
      induction w using FreeGroup.induction_on with
      | C1 => simp [paramVariation]
      | of i =>
        cases i with
        | inl i => exact congrFun (congrArg Prod.fst hv) i
        | inr i => exact congrFun (congrArg Prod.snd hv) i
      | inv_of i hi =>
        have h1 := hψ.paramVariation_mul x v (e.symm (PresentedGroup.mk _ (FreeGroup.of i)))⁻¹
          (e.symm (PresentedGroup.mk _ (FreeGroup.of i)))
        rw [inv_mul_cancel, hi, map_zero, add_zero] at h1
        rw [map_inv (PresentedGroup.mk _), map_inv e.symm, ← h1]
        simp [paramVariation]
      | mul c d hc hd =>
        rw [map_mul (PresentedGroup.mk _), map_mul e.symm, hψ.paramVariation_mul, hc, hd, map_zero,
          add_zero]
  have hD : LinearMap.range D = B.toBilinForm.orthogonal Z :=
    range_relatorDifferential_eq 𝓘(𝕜, E) B hB hsym hnd _
      ((mem_centralizerLocus_iff e φ).1 hφ)
  have hnd' : B.toBilinForm.Nondegenerate :=
    ⟨hnd, fun b hb => hnd b fun a => by rw [hsym]; exact hb a⟩
  have hrefl : B.toBilinForm.IsRefl := fun a b hab => by rw [← hab]; exact hsym b a
  have h1 := LinearMap.finrank_range_add_finrank_ker D
  have h2 : Module.finrank 𝕜 (LinearMap.ker D) = n := by
    rw [← hrange, LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin]
  rw [hD, h2, LinearMap.BilinForm.finrank_orthogonal hnd', Module.finrank_prod,
    Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at h1
  have h3 := Submodule.finrank_le Z
  have h4 : 2 * g * Module.finrank 𝕜 E = g * Module.finrank 𝕜 E + g * Module.finrank 𝕜 E := by ring
  omega

include e hφ hψ hx in
/-- **Slices.** A parametrisation at `φ` splits, near `φ`, into a transversal to the centraliser
conjugating a slice. -/
theorem exists_slice_of_fixed {C : Submodule 𝕜 E} (hC : IsCompl Z C) :
    ∃ (Q : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)))
      (F : OpenPartialHomeomorph (C × Q) (EuclideanSpace 𝕜 (Fin n))),
      Module.finrank 𝕜 C + Module.finrank 𝕜 Q = n ∧
      (0 : C × Q) ∈ F.source ∧ F 0 = x ∧
      ContDiffAt 𝕜 ∞ F 0 ∧ (∀ y ∈ F.target, ContDiffAt 𝕜 ∞ F.symm y) ∧
      ∀ y ∈ F.source, (x : EuclideanSpace 𝕜 (Fin n)) + y.2 ∈ V ∧ F y ∈ V ∧
        extendParam ψ (F y) = conjHom (transversal E C y.1)
          (extendParam ψ ((x : EuclideanSpace 𝕜 (Fin n)) + y.2)) ∧
        (y.1 = 0 → F y = (x : EuclideanSpace 𝕜 (Fin n)) + y.2) := by
  obtain ⟨hts, ht0, htd⟩ := rightLogDeriv_transversal (G := G) C
  set xe : EuclideanSpace 𝕜 (Fin n) := Subtype.val x
  -- conjugating the parametrisation by the transversal
  let ρ : C × EuclideanSpace 𝕜 (Fin n) → (π →* G) := fun y =>
    conjHom (transversal E C y.1) (extendParam ψ (xe + y.2))
  have hin : ∀ᶠ y in 𝓝 (0 : C × EuclideanSpace 𝕜 (Fin n)),
      ContMDiffAt 𝓘(𝕜, C) 𝓘(𝕜, E) ∞ (transversal E (G := G) C) y.1 ∧ xe + y.2 ∈ V :=
    ((continuous_fst.tendsto' (0 : C × EuclideanSpace 𝕜 (Fin n)) 0 rfl).eventually hts).and
      (((continuous_const.add continuous_snd).tendsto' (0 : C × EuclideanSpace 𝕜 (Fin n)) xe
        (add_zero xe)).eventually (V.isOpen.eventually_mem x.2))
  have hparts : ∀ᶠ y in 𝓝 (0 : C × EuclideanSpace 𝕜 (Fin n)),
      ContMDiffAt 𝓘(𝕜, C × EuclideanSpace 𝕜 (Fin n)) 𝓘(𝕜, E) ∞
        (fun z : C × EuclideanSpace 𝕜 (Fin n) => transversal E (G := G) C z.1) y ∧
      ∀ γ, ContMDiffAt 𝓘(𝕜, C × EuclideanSpace 𝕜 (Fin n)) 𝓘(𝕜, E) ∞
        (fun z : C × EuclideanSpace 𝕜 (Fin n) => extendParam ψ (xe + z.2) γ) y :=
    hin.mono fun y hy => ⟨hy.1.comp y contDiff_fst.contDiffAt.contMDiffAt, fun γ =>
      (hψ.contMDiffAt_extendParam γ ⟨_, hy.2⟩).comp y
        (contDiff_const.add contDiff_snd).contDiffAt.contMDiffAt⟩
  have hρsm : ∀ᶠ y in 𝓝 (0 : C × EuclideanSpace 𝕜 (Fin n)),
      ∀ γ, ContMDiffAt 𝓘(𝕜, C × EuclideanSpace 𝕜 (Fin n)) 𝓘(𝕜, E) ∞ (fun z => ρ z γ) y :=
    hparts.mono fun y hy γ => (hy.1.mul (hy.2 γ)).mul hy.1.inv
  have hρ0 : ρ 0 = ψ x := by simp [ρ, ht0, xe]
  obtain ⟨τ, hτ, hτ0, hτev⟩ :=
    hψ.exists_contDiffAt_factor e hρsm.self_of_nhds x hρ0
  set T := fderiv 𝕜 τ 0
  have hT : ∀ (y : C × EuclideanSpace 𝕜 (Fin n)) γ, paramVariation (E := E) ψ x (T y) γ =
      ((y.1 : E) - chartAd 𝓘(𝕜, E) (φ γ) (y.1 : E)) + paramVariation (E := E) ψ x y.2 γ := by
    intro y γ
    have h1 := DFunLike.congr_fun ((rightLogDeriv_congr 𝓘(𝕜, E) (x := fun z => ρ z γ)
      (y := fun z => extendParam ψ (τ z) γ) (hτev.mono fun z hz => by simp [hz.2])).trans
      (rightLogDeriv_comp 𝓘(𝕜, E) (y := fun z => extendParam ψ z γ)
        (hτ0.symm ▸ hψ.contMDiffAt_extendParam γ x) (hτ.differentiableAt (by simp)))) y
    rw [ContinuousLinearMap.comp_apply, hτ0] at h1
    refine h1.symm.trans ?_
    rw [rightLogDeriv_conjHom hparts.self_of_nhds.1 hparts.self_of_nhds.2 γ y]
    have hd1 : rightLogDeriv 𝓘(𝕜, E) (fun z : C × EuclideanSpace 𝕜 (Fin n) =>
        transversal E (G := G) C z.1) 0 y = y.1 := by
      rw [rightLogDeriv_comp 𝓘(𝕜, E) (y := transversal E (G := G) C) (f := Prod.fst)
        (q := (0 : C × EuclideanSpace 𝕜 (Fin n))) hts.self_of_nhds differentiableAt_fst]
      simp [fderiv_fst, htd]
    have hd2 : rightLogDeriv 𝓘(𝕜, E) (fun z : C × EuclideanSpace 𝕜 (Fin n) =>
        extendParam ψ (xe + z.2) γ) 0 y = paramVariation (E := E) ψ x y.2 γ := by
      rw [rightLogDeriv_comp 𝓘(𝕜, E) (y := fun z => extendParam ψ z γ) (f := fun z => xe + z.2)
        (q := (0 : C × EuclideanSpace 𝕜 (Fin n)))
        (by simpa [xe] using hψ.contMDiffAt_extendParam γ x)
        ((differentiableAt_snd : DifferentiableAt 𝕜
          (Prod.snd : C × EuclideanSpace 𝕜 (Fin n) → _) 0).const_add xe)]
      simp [fderiv_const_add, fderiv_snd, paramVariation, xe]
    rw [hd1, hd2]
    simp [ht0, xe, hx]
    abel
  -- the directions of the orbit and a complement
  set O : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)) :=
    LinearMap.range (T.comp (ContinuousLinearMap.inl 𝕜 C _)).toLinearMap with hO
  have hTinj : ∀ c : C, T (c, 0) = 0 → c = 0 := fun c hc => by
    have hz : (c : E) ∈ Z := (hφ c).1 fun γ => by
      have := hT (c, 0) γ
      rw [hc] at this
      simp only [paramVariation, map_zero, add_zero] at this
      exact (sub_eq_zero.1 this.symm).symm
    exact Subtype.ext (Submodule.disjoint_def.1 hC.disjoint _ hz c.2)
  have hTsnd : ∀ v, T (0, v) = v := fun v => by
    refine sub_eq_zero.1 (hψ.eq_zero_of_paramVariation x _ fun γ => ?_)
    have h1 := hT ((0 : C), v) γ
    simp only [paramVariation] at h1 ⊢
    rw [map_sub, h1]
    simp
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl O
  let incl : C × Q →L[𝕜] C × EuclideanSpace 𝕜 (Fin n) :=
    (ContinuousLinearMap.id 𝕜 C).prodMap Q.subtypeL
  have hτi : ContDiffAt 𝕜 ∞ (fun y => τ (incl y)) 0 :=
    ((map_zero incl).symm ▸ hτ).comp (0 : C × Q) incl.contDiff.contDiffAt
  have hL : Injective (T.comp incl) := by
    refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
    have hsplit : T (y.1, (y.2 : EuclideanSpace 𝕜 (Fin n))) = T (y.1, 0) + y.2 := by
      conv_rhs => rw [← hTsnd y.2, ← map_add]
      simp
    have h0 : T (y.1, 0) + y.2 = 0 := hsplit.symm.trans hy
    have hq : (y.2 : EuclideanSpace 𝕜 (Fin n)) ∈ O := by
      rw [eq_neg_of_add_eq_zero_right h0]
      exact O.neg_mem ⟨y.1, rfl⟩
    have hq0 : y.2 = 0 := Subtype.ext (Submodule.disjoint_def.1 hQ.disjoint _ hq y.2.2)
    rw [hq0] at h0
    exact Prod.ext (hTinj _ (by simpa using h0)) hq0
  have hOC : Module.finrank 𝕜 O = Module.finrank 𝕜 C :=
    LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun c hc => hTinj c hc)
  have hdim : Module.finrank 𝕜 C + Module.finrank 𝕜 Q = n := by
    rw [← hOC, Submodule.finrank_add_eq_of_isCompl hQ, finrank_euclideanSpace_fin]
  let L : (C × Q) ≃L[𝕜] EuclideanSpace 𝕜 (Fin n) :=
    (LinearEquiv.ofInjectiveOfFinrankEq (T.comp incl).toLinearMap hL
      (by rw [Module.finrank_prod, hdim, finrank_euclideanSpace_fin])).toContinuousLinearEquiv
  have hder : HasFDerivAt (fun y => τ (incl y)) (L : C × Q →L[𝕜] _) 0 :=
    (HasFDerivAt.comp (0 : C × Q) (g := τ) (f := incl)
      ((map_zero incl).symm ▸ (hτ.differentiableAt (by simp)).hasFDerivAt)
      incl.hasFDerivAt).congr_fderiv rfl
  let F₀ := hτi.toOpenPartialHomeomorph _ hder (by simp)
  have hmem0 : (0 : C × Q) ∈ F₀.source := hτi.mem_toOpenPartialHomeomorph_source hder (by simp)
  -- shrink to where the map is a local diffeomorphism and reads the conjugated slice
  let Inv : Set (C × Q →L[𝕜] EuclideanSpace 𝕜 (Fin n)) := range
    ((↑) : ((C × Q) ≃L[𝕜] EuclideanSpace 𝕜 (Fin n)) → C × Q →L[𝕜] EuclideanSpace 𝕜 (Fin n))
  have hinc : Tendsto incl (𝓝 0) (𝓝 0) := incl.continuous.tendsto' _ _ (map_zero incl)
  have hd : ∀ᶠ y in 𝓝 (0 : C × Q), ContDiffAt 𝕜 ∞ (fun y => τ (incl y)) y ∧
      fderiv 𝕜 (fun y => τ (incl y)) y ∈ Inv := by
    refine Eventually.and ?_ ((hτi.fderiv_right (m := ∞) le_rfl).continuousAt.preimage_mem_nhds
      (ContinuousLinearEquiv.isOpen.mem_nhds ⟨L, hder.fderiv.symm⟩))
    have hsm : ∀ᶠ y in 𝓝 (0 : C × EuclideanSpace 𝕜 (Fin n)),
        ContDiffAt 𝕜 ∞ τ y := by
      filter_upwards [hρsm.eventually_nhds, hτev.eventually_nhds] with y hy hy'
      obtain ⟨hy'', hy0⟩ := hy'.self_of_nhds
      obtain ⟨τ', hτ', hτ'0, hτ'ev⟩ :=
        hψ.exists_contDiffAt_factor e hy.self_of_nhds ⟨τ y, hy''⟩
          (by rw [← hy0]; exact (extendParam_coe ψ ⟨τ y, hy''⟩))
      refine hτ'.congr_of_eventuallyEq ?_
      filter_upwards [hy', hτ'ev] with z hz hz'
      have := (extendParam_coe ψ ⟨τ z, hz.1⟩).symm.trans
        (hz.2.trans (hz'.2.symm.trans (extendParam_coe ψ ⟨τ' z, hz'.1⟩)))
      exact congrArg Subtype.val
          ((@Topology.IsEmbedding.injective _ _ _ (homTopology π G) _ hψ.isEmbedding) this)
    exact (hinc.eventually hsm).mono fun y hy => hy.comp y incl.contDiff.contDiffAt
  have hgood : ∀ᶠ y in 𝓝 (0 : C × Q), xe + (y.2 : EuclideanSpace 𝕜 (Fin n)) ∈ V ∧
      τ (incl y) ∈ V ∧ extendParam ψ (τ (incl y)) = ρ (incl y) :=
    ((hinc.eventually hin).mono fun y hy => hy.2).and (hinc.eventually hτev)
  obtain ⟨W, hWsub, hW, hW0⟩ := eventually_nhds_iff.1 (hd.and hgood)
  let F := F₀.restrOpen W hW
  have hFsrc : ∀ y ∈ F.source, y ∈ W := fun y hy => hy.2
  have hFval : ∀ y, F y = τ (incl y) := fun y => rfl
  refine ⟨Q, F, hdim, ⟨hmem0, hW0⟩, ?_, hτi, fun z hz => ?_, fun y hy => ?_⟩
  · rw [hFval, map_zero, hτ0]
  · obtain ⟨⟨hcd, l, hl⟩, -⟩ := hWsub _ (hFsrc _ (F.map_target hz))
    exact F.contDiffAt_symm hz (f₀' := l)
      (hl ▸ (hcd.differentiableAt (by simp)).hasFDerivAt) hcd
  · obtain ⟨-, hV', hτV, heq⟩ := hWsub _ (hFsrc _ hy)
    refine ⟨hV', hτV, heq, fun h0 => ?_⟩
    have h1 : extendParam ψ (τ (incl y)) = extendParam ψ (xe + y.2) := by
      rw [heq]
      show conjHom (transversal E C y.1) _ = _
      rw [h0, ht0, conjHom_one]
      rfl
    have := (extendParam_coe ψ ⟨_, hτV⟩).symm.trans (h1.trans (extendParam_coe ψ ⟨_, hV'⟩))
    exact congrArg Subtype.val
        ((@Topology.IsEmbedding.injective _ _ _ (homTopology π G) _ hψ.isEmbedding) this)

include e in
/-- A neighbourhood of the identity splits into a transversal to the centre and the stabiliser of
a point with minimal infinitesimal centraliser. -/
theorem exists_eventually_eq_transversal_mul [PreconnectedSpace G]
    (hφ : φ ∈ minimalInfinitesimalCentralizer 𝓘(𝕜, E) G π) {C : Submodule 𝕜 E}
    (hC : IsCompl (centerSubmodule 𝓘(𝕜, E) G) C) {N : Set C} (hN : N ∈ 𝓝 0) :
    ∀ᶠ k in 𝓝 (1 : G), ∃ c ∈ N, ∃ z, conjHom z φ = φ ∧ k = transversal E C c * z := by
  rw [minimalInfinitesimalCentralizer_eq_center] at hφ
  exact exists_eventually_eq_transversal_mul_of_fixed e hφ hC hN

include e in
/-- The dimension of a parametrisation at a point with minimal centraliser: the cocycles. -/
theorem finrank_param_add [PreconnectedSpace G]
    (hφ : φ ∈ minimalInfinitesimalCentralizer 𝓘(𝕜, E) G π)
    (B : E →L[𝕜] E →L[𝕜] 𝕜)
    (hB : ∀ (k : G) (a b : E), B (chartAd 𝓘(𝕜, E) k a) (chartAd 𝓘(𝕜, E) k b) = B a b)
    (hsym : ∀ a b : E, B a b = B b a) (hnd : ∀ a, (∀ b, B a b = 0) → a = 0) {n : ℕ}
    {V : Opens (EuclideanSpace 𝕜 (Fin n))} {ψ : V → (π →* G)}
    (hψ : IsLocalParametrization 𝓘(𝕜, E) ψ) (x : V) (hx : ψ x = φ) :
    n + Module.finrank 𝕜 E =
      2 * g * Module.finrank 𝕜 E + Module.finrank 𝕜 (centerSubmodule 𝓘(𝕜, E) G) := by
  rw [minimalInfinitesimalCentralizer_eq_center] at hφ
  exact finrank_param_add_of_fixed e hφ B hB hsym hnd hψ x hx le_rfl

include e in
/-- Slices at a point with minimal centraliser, transversal to the centre. -/
theorem exists_slice [PreconnectedSpace G] (hφ : φ ∈ minimalInfinitesimalCentralizer 𝓘(𝕜, E) G π)
    {n : ℕ}
    {V : Opens (EuclideanSpace 𝕜 (Fin n))} {ψ : V → (π →* G)}
    (hψ : IsLocalParametrization 𝓘(𝕜, E) ψ) (x : V) (hx : ψ x = φ)
    {C : Submodule 𝕜 E} (hC : IsCompl (centerSubmodule 𝓘(𝕜, E) G) C) :
    ∃ (Q : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)))
      (F : OpenPartialHomeomorph (C × Q) (EuclideanSpace 𝕜 (Fin n))),
      Module.finrank 𝕜 C + Module.finrank 𝕜 Q = n ∧
      (0 : C × Q) ∈ F.source ∧ F 0 = x ∧
      ContDiffAt 𝕜 ∞ F 0 ∧ (∀ y ∈ F.target, ContDiffAt 𝕜 ∞ F.symm y) ∧
      ∀ y ∈ F.source, (x : EuclideanSpace 𝕜 (Fin n)) + y.2 ∈ V ∧ F y ∈ V ∧
        extendParam ψ (F y) = conjHom (transversal E C y.1)
          (extendParam ψ ((x : EuclideanSpace 𝕜 (Fin n)) + y.2)) ∧
        (y.1 = 0 → F y = (x : EuclideanSpace 𝕜 (Fin n)) + y.2) := by
  rw [minimalInfinitesimalCentralizer_eq_center] at hφ
  exact exists_slice_of_fixed e hφ hψ x hx hC

end Goldman
