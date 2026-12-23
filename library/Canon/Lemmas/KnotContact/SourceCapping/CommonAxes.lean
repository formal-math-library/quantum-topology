/-
Common axes of two Lagrangian subspaces.
-/
import Canon.Lemmas.KnotContact.LagrangianForms
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Common axes of two Lagrangian subspaces

Two Lagrangian subspaces of `ℂ³` that have one line in common are rotated into each other along
complex directions: one of them is spanned by a complex basis, the other one by its multiples with
unit numbers.

## Main result

* `KnotContact.exists_common_axes`
-/

open Set
open Complex (I)

noncomputable section

namespace KnotContact

open FurtherNotions.ConormalCaps

/-- A symmetric endomorphism has a basis of eigenvectors. -/
private theorem exists_eigenbasis {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {n : ℕ} (hn : Module.finrank ℝ V = n) (g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hs : ∀ x y, g x y = g y x)
    (hp : ∀ x ≠ 0, 0 < g x x) {S : V →ₗ[ℝ] V} (hS : ∀ x y, g (S x) y = g x (S y)) :
    ∃ (b : Module.Basis (Fin n) ℝ V) (μ : Fin n → ℝ), ∀ i, S (b i) = μ i • b i := by
  let core : InnerProductSpace.Core ℝ V :=
    { inner := fun x y => g x y
      conj_inner_symm := fun x y => by simp [hs y x]
      re_inner_nonneg := fun x => by
        rcases eq_or_ne x 0 with rfl | h
        · simp
        · exact (hp x h).le
      add_left := fun x y z => by simp
      smul_left := fun x y r => by simp
      definite := fun x h => by
        by_contra h0
        exact (hp x h0).ne' h }
  let : NormedAddCommGroup V := core.toNormedAddCommGroup
  let : InnerProductSpace ℝ V := InnerProductSpace.ofCore core.toCore
  have h : S.IsSymmetric := fun x y => hS x y
  exact ⟨(h.eigenvectorBasis hn).toBasis, h.eigenvalues hn, fun i => by simp⟩

/-- A basis of a plane and a vector off it. -/
private theorem exists_basis {ℓ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ} {r : Fin 3 → ℝ} (hr : ℓ r ≠ 0)
    (b : Module.Basis (Fin 2) ℝ (LinearMap.ker ℓ)) :
    ∃ c : Module.Basis (Fin 3) ℝ (Fin 3 → ℝ), c 0 = b 0 ∧ c 1 = b 1 ∧ c 2 = r := by
  have h : LinearIndependent ℝ ![(b 0 : Fin 3 → ℝ), b 1, r] := by
    refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      at hg
    have h0 (i : Fin 2) : ℓ (b i) = 0 := (b i).2
    have h2 : g 2 = 0 := by simpa [h0, hr] using congrArg ℓ hg
    have h3 := Fintype.linearIndependent_iff.1 b.linearIndependent (fun i => g i.castSucc) (by
      refine Subtype.ext ?_
      simpa [Fin.sum_univ_two, h2] using hg)
    intro i
    fin_cases i
    exacts [h3 0, h3 1, h2]
  exact ⟨basisOfLinearIndependentOfCardEqFinrank h (by simp), by simp, by simp, by simp⟩

/-- The range of a linear map is spanned by the images of a basis. -/
private theorem range_eq_span {L : (Fin 3 → ℝ) →L[ℝ] Vec} (c : Module.Basis (Fin 3) ℝ (Fin 3 → ℝ)) :
    range L = Submodule.span ℝ (range fun i => L (c i)) := by
  have h : Submodule.span ℝ (range fun i => L (c i)) = LinearMap.range L.toLinearMap := by
    rw [LinearMap.range_eq_map, ← c.span_eq, Submodule.map_span, ← range_comp]
    rfl
  rw [h]
  rfl

/-- **Common axes** of two Lagrangian subspaces with one line in common. -/
theorem exists_common_axes {Ω : Vec →L[ℝ] Vec →L[ℝ] ℝ} (hΩ : IsCompatible Ω)
    {L L' : (Fin 3 → ℝ) →L[ℝ] Vec} (hL : Function.Injective L) (hL' : Function.Injective L')
    (h0 : ∀ v w, Ω (L v) (L w) = 0) (h0' : ∀ v w, Ω (L' v) (L' w) = 0)
    {r : Vec} (hr0 : r ≠ 0) (hr : r ∈ range L) (hr' : r ∈ range L')
    (ht : ∀ v w, L v = L' w → ∃ a : ℝ, L v = a • r) :
    ∃ (e : Module.Basis (Fin 3) ℂ Vec) (t : Fin 3 → ℝ), e 2 = r ∧
      t 0 ∈ Ioo 0 Real.pi ∧ t 1 ∈ Ioo 0 Real.pi ∧ t 2 = 0 ∧
      range L = Submodule.span ℝ (range e) ∧
      range L' = Submodule.span ℝ (range fun i => Complex.exp (t i * I) • e i) := by
  obtain ⟨u, hu⟩ := hr
  obtain ⟨u', hu'⟩ := hr'
  have hr (w : Fin 3 → ℝ) : Ω r (L w) = 0 := hu ▸ h0 u w
  have hr' (w : Fin 3 → ℝ) : Ω r (L' w) = 0 := hu' ▸ h0' u' w
  have hframe {M : (Fin 3 → ℝ) →L[ℝ] Vec} (h : Function.Injective M)
      (h' : ∀ v w, Ω (M v) (M w) = 0) : LinearIndependent ℂ fun i => M (Pi.single i 1) :=
    IsLagrangianFrame.linearIndependent
      ⟨Ω, fun v w => ⟨hΩ.swap v w, hΩ.smul_I v w⟩, hΩ.pos, h, h'⟩
  have hsymm (x y : Vec) : Ω x (I • y) = Ω y (I • x) := by
    rw [← hΩ.smul_I y, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, hΩ.swap x, neg_neg]
  -- the parts of a vector in the first subspace and in its multiple by `i`
  have hE := isInvertible_extension (hframe hL h0)
  let re : Vec →ₗ[ℝ] (Fin 3 → ℝ) := LinearMap.pi fun i => Complex.reLm ∘ₗ LinearMap.proj i
  let im : Vec →ₗ[ℝ] (Fin 3 → ℝ) := LinearMap.pi fun i => Complex.imLm ∘ₗ LinearMap.proj i
  let R : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := re ∘ₗ ((extension L).inverse.comp L').toLinearMap
  let T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := im ∘ₗ ((extension L).inverse.comp L').toLinearMap
  have hRT (w : Fin 3 → ℝ) : L' w = L (R w) + I • L (T w) := by
    have h1 : extension L ((extension L).inverse (L' w)) = L' w := hE.self_apply_inverse _
    rw [← extension_ofReal (R w), ← extension_ofReal (T w), ← h1, extension_apply, extension_apply,
      extension_apply, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, ← add_smul, mul_comm I]
    exact congrArg (· • _) (Complex.re_add_im _).symm
  -- the planes across the common line
  let q : Vec →ₗ[ℝ] ℝ := (Ω r).toLinearMap ∘ₗ (DistribSMul.toLinearMap ℝ Vec I)
  have hqr : q r ≠ 0 := (hΩ.pos r hr0).ne'
  let P := LinearMap.ker (q ∘ₗ L.toLinearMap)
  let P' := LinearMap.ker (q ∘ₗ L'.toLinearMap)
  have hdim {M : (Fin 3 → ℝ) →L[ℝ] Vec} {u : Fin 3 → ℝ} (h : M u = r) :
      Module.finrank ℝ (LinearMap.ker (q ∘ₗ M.toLinearMap)) = 2 := by
    have h1 := Module.Dual.finrank_ker_add_one_of_ne_zero (f := q ∘ₗ M.toLinearMap) fun h2 =>
      hqr (by rw [← h]; exact DFunLike.congr_fun h2 u)
    simpa using h1
  have hP : Module.finrank ℝ P = 2 := hdim hu
  have hP' : Module.finrank ℝ P' = 2 := hdim hu'
  have hT (w : Fin 3 → ℝ) : T w ∈ P := by
    change Ω r (I • L (T w)) = 0
    rw [← sub_eq_of_eq_add' (hRT w), map_sub, hr, hr', sub_zero]
  have hR {w : Fin 3 → ℝ} (hw : w ∈ P') : R w ∈ P := by
    have h1 : Ω r (I • L' w) = 0 := hw
    rw [hRT, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, map_add, map_neg, hr, neg_zero,
      add_zero] at h1
    exact h1
  let φ : P' →ₗ[ℝ] P := (T.domRestrict P').codRestrict P fun w => hT w
  let ψ : P' →ₗ[ℝ] P := (R.domRestrict P').codRestrict P fun w => hR w.2
  have hφ : Function.Injective φ := by
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    have h1 : T w = 0 := congrArg Subtype.val hw
    have h2 := hRT w
    rw [h1, map_zero, smul_zero, add_zero] at h2
    obtain ⟨a, ha⟩ := ht _ _ h2.symm
    have h3 : Ω r (I • L' w) = 0 := w.2
    rw [h2, ha, smul_comm, map_smul, smul_eq_mul] at h3
    have h4 : a = 0 := (mul_eq_zero.1 h3).resolve_right hqr
    exact Subtype.ext (hL' (by rw [h2, ha, h4, zero_smul]; exact (map_zero L').symm))
  let Φ : P' ≃ₗ[ℝ] P := φ.linearEquivOfInjective hφ (hP'.trans hP.symm)
  let g : P →ₗ[ℝ] P →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun x y => Ω (L x) (I • L y))
    (fun x y z => by simp) (fun a x y => by simp) (fun x y z => by simp)
    fun a x y => by simp [smul_comm I a]
  obtain ⟨b, μ, hb⟩ := exists_eigenbasis hP g (fun x y => hsymm _ _) (fun x hx => hΩ.pos _ fun h =>
    hx (Subtype.ext (hL (h.trans (map_zero L).symm)))) (S := ψ ∘ₗ Φ.symm.toLinearMap) fun x y => by
      obtain ⟨v, rfl⟩ := Φ.surjective x
      obtain ⟨w, rfl⟩ := Φ.surjective y
      change Ω (L (R (Φ.symm (Φ v)))) (I • L (T w)) = Ω (L (T v)) (I • L (R (Φ.symm (Φ w))))
      rw [Φ.symm_apply_apply, Φ.symm_apply_apply, hsymm (L (T v))]
      have h1 := h0' v w
      rw [hRT, hRT, map_add, map_add, add_apply, add_apply, h0, hΩ.smul_I, h0] at h1
      linarith [hΩ.swap (L (R w)) (I • L (T v))]
  -- the axes and the angles
  obtain ⟨c, hc0, hc1, hc2⟩ := exists_basis (ℓ := q ∘ₗ L.toLinearMap) (r := u)
    (by rw [LinearMap.comp_apply]; exact hu.symm ▸ hqr) b
  have hμ (i : Fin 2) : (μ i + I : ℂ) ≠ 0 := fun h => by simpa using congrArg Complex.im h
  let b' := (b.map Φ.symm).isUnitSMul (w := fun i => ‖(μ i + I : ℂ)‖⁻¹) fun i =>
    (inv_ne_zero (norm_ne_zero_iff.2 (hμ i))).isUnit
  obtain ⟨c', hc0', hc1', hc2'⟩ := exists_basis (ℓ := q ∘ₗ L'.toLinearMap) (r := u')
    (by rw [LinearMap.comp_apply]; exact hu'.symm ▸ hqr) b'
  let M : (Fin 3 → ℝ) →L[ℝ] Vec := L.comp
    (c.equivFun.symm.toContinuousLinearEquiv : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ)
  have hM (i : Fin 3) : M (Pi.single i 1) = L (c i) := by
    simp [M]
  have he := hframe (M := M) (hL.comp c.equivFun.symm.injective) fun v w => h0 _ _
  simp only [hM] at he
  let e := basisOfLinearIndependentOfCardEqFinrank he (by simp)
  have hei (i : Fin 3) : e i = L (c i) := by simp [e]
  have harg (i : Fin 2) : (μ i + I : ℂ).arg ∈ Ioo 0 Real.pi := by
    have h1 : (μ i + I : ℂ).im = 1 := by simp
    refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 (by rw [h1]; exact zero_le_one)) fun h => ?_,
      Complex.arg_lt_pi_iff.2 (.inr (by rw [h1]; exact one_ne_zero))⟩
    rw [(Complex.arg_eq_zero_iff.1 h.symm).2] at h1
    exact zero_ne_one h1
  have hb' (i : Fin 2) : L' (b' i) = Complex.exp ((μ i + I : ℂ).arg * I) • L (b i) := by
    have h1 : Φ (Φ.symm (b i)) = b i := Φ.apply_symm_apply _
    have h2 : T (Φ.symm (b i)) = b i := congrArg Subtype.val h1
    have h3 : R (Φ.symm (b i)) = μ i • (b i : Fin 3 → ℝ) := congrArg Subtype.val (hb i)
    have h4 : L' (Φ.symm (b i)) = (μ i + I : ℂ) • L (b i) := by
      rw [hRT, h2, h3, map_smul, add_smul]
      rfl
    have h5 : (b' i : Fin 3 → ℝ) = ‖(μ i + I : ℂ)‖⁻¹ • (Φ.symm (b i) : Fin 3 → ℝ) := by
      simp [b', Module.Basis.isUnitSMul_apply]
    rw [h5, map_smul, h4]
    nth_rw 2 [← Complex.norm_mul_exp_arg_mul_I (μ i + I : ℂ)]
    rw [mul_smul, Complex.coe_smul, smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hμ i)),
      one_smul]
  refine ⟨e, ![(μ 0 + I : ℂ).arg, (μ 1 + I : ℂ).arg, 0], by rw [hei, hc2, hu], harg 0, harg 1, rfl,
    ?_, ?_⟩
  · rw [range_eq_span c, ← funext hei]
  · rw [range_eq_span c']
    refine congrArg (fun f : Fin 3 → Vec => (Submodule.span ℝ (range f) : Set Vec))
      (funext fun i => ?_)
    fin_cases i
    · exact (congrArg L' hc0').trans ((hb' 0).trans (by simp [hei, hc0]))
    · exact (congrArg L' hc1').trans ((hb' 1).trans (by simp [hei, hc1]))
    · exact (congrArg L' hc2').trans (hu'.trans (by simp [hei, hc2, hu]))

end KnotContact

end
