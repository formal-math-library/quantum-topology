/-
A moving arc put into a link of the sphere.
-/
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.Interface
import Canon.Knot.Sphere
import Canon.Lemmas.Manifold.SphereCurve
import Canon.Lemmas.Manifold.SphereIsometry
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Replacing an arc

An arc of a link of the sphere, all of whose other points have last coordinate at most zero, is
replaced by a moving curve of positive last coordinate that agrees with it near the two ends.  The
curve is given by vectors of four-space, pushed to the sphere.

## Main results

* `FloerLinks.SphereLoops.exists_arcLinks`: the family of links.
-/

open scoped Manifold ContDiff Topology Real
open Knot Metric Set Filter

noncomputable section

namespace FloerLinks.SphereLoops

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- Euclidean space of four dimensions. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of four-space. -/
private abbrev S₃ : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- **Replacing an arc.** -/
theorem exists_arcLinks {n : ℕ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (K : Link (𝓡 3) S₃ n) (i : Fin n) {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    (hper : b + δ < a - δ + 2 * π) (T : P × ℝ → E₄)
    (hT : ContDiffOn ℝ ∞ T (univ ×ˢ Ioo (a - δ) (b + δ)))
    (hT0 : ∀ p, ∀ θ ∈ Ioo (a - δ) (b + δ), T (p, θ) ≠ 0)
    (hout : ∀ p, ∀ θ ∈ Ioo (a - δ) (b + δ), θ ∉ Ioo a b →
      ‖T (p, θ)‖⁻¹ • T (p, θ) = (K i θ : E₄))
    (himm : ∀ p, ∀ θ ∈ Icc a b,
      LinearIndependent ℝ ![T (p, θ), deriv (fun t => T (p, t)) θ])
    (hinj : ∀ p, InjOn (fun θ => ‖T (p, θ)‖⁻¹ • T (p, θ)) (Ioo a b))
    (hpos : ∀ p, ∀ θ ∈ Ioo a b, 0 < T (p, θ) 3)
    (hrest : ∀ j θ, OffArc i a b j θ → (K j θ : E₄) 3 ≤ 0) :
    ∃ U : P → Link (𝓡 3) S₃ n, Link.IsLinkFamily U ∧
      (∀ p j θ, OffArc i a b j θ → U p j θ = K j θ) ∧
      ∀ p, ∀ θ ∈ Icc a b, (U p i θ : E₄) = ‖T (p, θ)‖⁻¹ • T (p, θ) := by
  classical
  set N : P × ℝ → E₄ := fun z => ‖T z‖⁻¹ • T z with hN
  set W : Set (P × ℝ) := univ ×ˢ Ioo (a - δ) (b + δ) with hW
  have hWo : IsOpen W := isOpen_univ.prod isOpen_Ioo
  have hNs : ContDiffOn ℝ ∞ N W :=
    ((hT.norm ℝ fun z hz => hT0 z.1 z.2 hz.2).inv fun z hz =>
      norm_ne_zero_iff.2 (hT0 z.1 z.2 hz.2)).smul hT
  have hK : ContDiff ℝ ∞ fun θ => (K i θ : E₄) :=
    ((contMDiff_coe_sphere (n := 3)).comp (K.contMDiff i)).contDiff
  -- the correction, supported in the arc
  let D : P × ℝ → E₄ := fun z => if z.2 ∈ Ioo a b then N z - K i z.2 else 0
  have hDW : EqOn D (fun z => N z - K i z.2) W := fun z hz => by
    by_cases h : z.2 ∈ Ioo a b
    · exact if_pos h
    · show D z = _
      rw [show D z = 0 from if_neg h, hN]
      exact (sub_eq_zero.2 (hout z.1 z.2 hz.2 h)).symm
  have hD : ContDiff ℝ ∞ D := contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z ∈ W
    · exact ((hNs.sub (hK.comp contDiff_snd).contDiffOn).congr hDW).contDiffAt (hWo.mem_nhds hz)
    · have hzo : z.2 ∈ (Icc a b)ᶜ := fun h => hz ⟨mem_univ _, by linarith [h.1], by linarith [h.2]⟩
      refine contDiffAt_const (c := (0 : E₄)) |>.congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_Icc.isOpen_compl.preimage continuous_snd).mem_nhds hzo] with w hw
      exact if_neg fun h => hw (Ioo_subset_Icc_self h)
  set φ : ℝ → ℝ := toIcoMod Real.two_pi_pos (a - δ) with hφd
  have hφ : ∀ θ, φ θ ∈ Ico (a - δ) (a - δ + 2 * π) := toIcoMod_mem_Ico _ _
  have hφk : ∀ θ, ∃ k : ℤ, φ θ = θ - k * (2 * π) := fun θ => by
    refine ⟨toIcoDiv Real.two_pi_pos (a - δ) θ, ?_⟩
    rw [hφd, ← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
  have hKφ : ∀ θ, K i (φ θ) = K i θ := fun θ => by
    obtain ⟨k, hk⟩ := hφk θ
    rw [hk, (K.periodic i).sub_int_mul_eq k]
  have hloc : ∀ p θ₀ (k : ℤ), φ θ₀ = θ₀ - k * (2 * π) →
      ∀ᶠ z : P × ℝ in 𝓝 (p, θ₀), D (z.1, φ z.2) = D (z.1, z.2 - k * (2 * π)) := by
    intro p θ₀ k hk
    have h0 : ∀ᶠ θ in 𝓝 θ₀, |θ - θ₀| < min δ (a - δ + 2 * π - φ θ₀) := by
      have : (0 : ℝ) < min δ (a - δ + 2 * π - φ θ₀) := lt_min hδ (by linarith [(hφ θ₀).2])
      exact (continuous_sub_right θ₀).abs.continuousAt.eventually (Iio_mem_nhds (by simpa using this))
    filter_upwards [(continuous_snd.tendsto (p, θ₀)).eventually h0] with z hz
    rw [lt_min_iff, abs_lt, abs_lt] at hz
    obtain ⟨⟨z1, z2⟩, z3, z4⟩ := hz
    by_cases hlow : a - δ ≤ z.2 - k * (2 * π)
    · rw [show φ z.2 = z.2 - k * (2 * π) from
        (toIcoMod_eq_iff _).2 ⟨⟨hlow, by linarith⟩, k, by rw [zsmul_eq_mul]; ring⟩]
    · have hφ' : φ z.2 = z.2 - k * (2 * π) + 2 * π :=
        (toIcoMod_eq_iff _).2 ⟨⟨by linarith [(hφ θ₀).1], by linarith [not_le.1 hlow]⟩, k - 1, by
          rw [zsmul_eq_mul]; push_cast; ring⟩
      rw [show D (z.1, φ z.2) = 0 from if_neg fun h => by
          rw [hφ'] at h; linarith [h.2, (hφ θ₀).1],
        show D (z.1, z.2 - k * (2 * π)) = 0 from if_neg fun h => by
          linarith [h.1, not_le.1 hlow]]
  set F : P × ℝ → E₄ := fun z => K i z.2 + D (z.1, φ z.2) with hF
  have hFs : ContDiff ℝ ∞ F := contDiff_iff_contDiffAt.2 fun z => by
    obtain ⟨k, hk⟩ := hφk z.2
    exact ((hK.comp contDiff_snd).add
      (hD.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)))).contDiffAt
      |>.congr_of_eventuallyEq ((hloc z.1 z.2 k hk).mono fun w hw =>
        congrArg ((K i w.2 : E₄) + ·) hw)
  have hFin : ∀ p θ, φ θ ∈ Ioo a b → F (p, θ) = N (p, φ θ) := fun p θ h => by
    show (K i θ : E₄) + D (p, φ θ) = _
    rw [show D (p, φ θ) = N (p, φ θ) - K i (φ θ) from if_pos h, hKφ, add_sub_cancel]
  have hFout : ∀ p θ, φ θ ∉ Ioo a b → F (p, θ) = K i θ := fun p θ h => by
    show (K i θ : E₄) + D (p, φ θ) = _
    rw [show D (p, φ θ) = 0 from if_neg h, add_zero]
  have hwin : ∀ {θ}, θ ∈ Icc a b → θ ∈ Ioo (a - δ) (b + δ) := fun h =>
    ⟨by linarith [h.1], by linarith [h.2]⟩
  have hmem : ∀ p θ, ‖F (p, θ)‖ = 1 := fun p θ => by
    by_cases h : φ θ ∈ Ioo a b
    · rw [hFin p θ h]
      exact norm_smul_inv_norm (hT0 p _ (hwin (Ioo_subset_Icc_self h)))
    · rw [hFout p θ h]
      exact norm_eq_of_mem_sphere _
  have hφadd : ∀ θ, φ (θ + 2 * π) = φ θ := toIcoMod_add_right _ _
  let γ : P → Fin n → ℝ → E₄ := fun p j θ => if j = i then F (p, θ) else K j θ
  have hγi : ∀ p, γ p i = fun θ => F (p, θ) := fun p => funext fun θ => if_pos rfl
  have hγj : ∀ p j, j ≠ i → γ p j = fun θ => (K j θ : E₄) := fun p j hj => funext fun θ =>
    if_neg hj
  have hγs : ∀ p j, ContDiff ℝ ∞ (γ p j) := fun p j => by
    rcases eq_or_ne j i with rfl | hj
    · rw [hγi]; exact hFs.comp (contDiff_const.prodMk contDiff_id)
    · rw [hγj p j hj]; exact ((contMDiff_coe_sphere (n := 3)).comp (K.contMDiff j)).contDiff
  have hγn : ∀ p j θ, γ p j θ ∈ sphere (0 : E₄) 1 := fun p j θ => mem_sphere_zero_iff_norm.2 (by
    rcases eq_or_ne j i with rfl | hj
    · rw [hγi]; exact hmem p θ
    · rw [hγj p j hj]; exact norm_eq_of_mem_sphere _)
  have hγp : ∀ p j, Function.Periodic (γ p j) (2 * π) := fun p j θ => by
    rcases eq_or_ne j i with rfl | hj
    · rw [hγi]
      show (K j (θ + 2 * π) : E₄) + D (p, φ (θ + 2 * π)) = _
      rw [hφadd, K.periodic j θ]
    · rw [hγj p j hj]
      exact congrArg Subtype.val (K.periodic j θ)
  have hKd : ∀ j θ, deriv (fun t => (K j t : E₄)) θ ≠ 0 := fun j θ =>
    Manifold.deriv_coe_ne_zero_of_mfderiv_sphere_ne_zero
      ((K.contMDiff j).mdifferentiableAt (by simp)) (K.mfderiv_ne_zero j θ)
  have hγd : ∀ p j θ, deriv (γ p j) θ ≠ 0 := fun p j θ => by
    rcases eq_or_ne j i with rfl | hj
    · rw [hγi]
      obtain ⟨k, hk⟩ := hφk θ
      have he : (fun t => F (p, t)) =ᶠ[𝓝 θ]
          fun t => (K j (t - k * (2 * π)) : E₄) + D (p, t - k * (2 * π)) :=
        (((continuous_const.prodMk continuous_id).tendsto θ).eventually (hloc p θ k hk)).mono
          fun t ht => by
            show (K j t : E₄) + D (p, φ t) = (K j (t - k * (2 * π)) : E₄) + D (p, t - k * (2 * π))
            rw [(K.periodic j).sub_int_mul_eq k]
            exact congrArg _ ht
      rw [he.deriv_eq, deriv_comp_sub_const (f := fun t => (K j t : E₄) + D (p, t)), ← hk]
      by_cases h : φ θ ∈ Icc a b
      · have he' : (fun t => (K j t : E₄) + D (p, t)) =ᶠ[𝓝 (φ θ)] fun t => N (p, t) := by
          filter_upwards [isOpen_Ioo.mem_nhds (hwin h)] with t ht
          rw [hDW (show (p, t) ∈ W from ⟨mem_univ _, ht⟩), add_sub_cancel]
        rw [he'.deriv_eq]
        intro h0
        have hTd : ContDiffAt ℝ ∞ (fun t => T (p, t)) (φ θ) :=
          (hT.contDiffAt (hWo.mem_nhds ⟨mem_univ _, hwin h⟩)).comp _
            (contDiffAt_const.prodMk contDiffAt_id)
        have hNd : ContDiffAt ℝ ∞ (fun t => N (p, t)) (φ θ) :=
          (hNs.contDiffAt (hWo.mem_nhds ⟨mem_univ _, hwin h⟩)).comp _
            (contDiffAt_const.prodMk contDiffAt_id)
        have hne := hT0 p _ (hwin h)
        have hr := hTd.norm ℝ hne
        have eT : (fun t => T (p, t)) =ᶠ[𝓝 (φ θ)] fun t => ‖T (p, t)‖ • N (p, t) := by
          filter_upwards [isOpen_Ioo.mem_nhds (hwin h)] with t ht
          rw [hN, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (hT0 p t ht)), one_smul]
        have hd := ((hr.differentiableAt (by simp)).hasDerivAt.smul
          (hNd.differentiableAt (by simp)).hasDerivAt).congr_of_eventuallyEq eT
        rw [h0, smul_zero, zero_add] at hd
        have := LinearIndependent.pair_iff.1 (himm p _ h)
          (deriv (fun t => ‖T (p, t)‖) (φ θ) * ‖T (p, φ θ)‖⁻¹) (-1) (by
            rw [hd.deriv, hN]
            simp [smul_smul])
        exact absurd this.2 (by norm_num)
      · have he' : (fun t => (K j t : E₄) + D (p, t)) =ᶠ[𝓝 (φ θ)] fun t => (K j t : E₄) := by
          filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds h] with t ht
          rw [show D (p, t) = 0 from if_neg fun h' => ht (Ioo_subset_Icc_self h'), add_zero]
        rw [he'.deriv_eq]
        exact hKd j _
    · rw [hγj p j hj]
      exact hKd j θ
  -- points in the arc and the others
  have hval : ∀ p j θ, (j = i ∧ φ θ ∈ Ioo a b ∧ γ p j θ = N (p, φ θ) ∧ 0 < γ p j θ 3) ∨
      γ p j θ = (K j θ : E₄) ∧ γ p j θ 3 ≤ 0 := fun p j θ => by
    rcases eq_or_ne j i with rfl | hj
    · by_cases h : φ θ ∈ Ioo a b
      · refine Or.inl ⟨rfl, h, by rw [hγi]; exact hFin p θ h, ?_⟩
        rw [hγi]
        show 0 < F (p, θ) 3
        rw [hFin p θ h]
        exact mul_pos (inv_pos.2 (norm_pos_iff.2 (hT0 p _ (hwin (Ioo_subset_Icc_self h)))))
          (hpos p _ h)
      · refine Or.inr ⟨by rw [hγi]; exact hFout p θ h, ?_⟩
        rw [hγi]
        show F (p, θ) 3 ≤ 0
        rw [hFout p θ h]
        obtain ⟨h1, h2⟩ := hφ θ
        rcases le_or_gt b (φ θ) with h3 | h3
        · rw [← hKφ]
          exact hrest j _ (Or.inr ⟨h3, by linarith⟩)
        · have : φ θ ≤ a := not_lt.1 fun h4 => h ⟨h4, h3⟩
          have e : K j θ = K j (φ θ + 2 * π) := by rw [K.periodic j, hKφ]
          rw [e]
          exact hrest j _ (Or.inr ⟨by linarith, by linarith⟩)
    · rw [hγj p j hj]
      exact Or.inr ⟨rfl, hrest j θ (Or.inl hj)⟩
  have hγinj : ∀ p j j' s t, γ p j s = γ p j' t → j = j' ∧ ∃ k : ℤ, s - t = k * (2 * π) := by
    intro p j j' s t e
    rcases hval p j s with ⟨rfl, hs, es, ps⟩ | ⟨es, ps⟩ <;>
      rcases hval p j' t with ⟨ej, ht, et, pt⟩ | ⟨et, pt⟩
    · subst ej
      obtain ⟨k, hk⟩ := hφk s
      obtain ⟨k', hk'⟩ := hφk t
      have := hinj p hs ht (es.symm.trans (e.trans et))
      exact ⟨rfl, k - k', by push_cast; linarith⟩
    · rw [e] at ps; linarith
    · rw [e] at ps; linarith
    · exact K.injective (Subtype.ext (es.symm.trans (e.trans et)))
  let U : P → Link (𝓡 3) S₃ n := fun p =>
    Link.ofSphereCurve (γ p) (hγs p) (hγn p) (hγp p) (hγd p) (hγinj p)
  refine ⟨U, fun j => ?_, fun p j θ h => Subtype.ext ?_, fun p θ hθ => ?_⟩
  · have hs : ContDiff ℝ ∞ fun z : P × ℝ => γ z.1 j z.2 := by
      rcases eq_or_ne j i with rfl | hj
      · simpa only [hγi] using hFs
      · have := (((contMDiff_coe_sphere (n := 3)).comp (K.contMDiff j)).contDiff.comp
          (contDiff_snd (E := P) (F := ℝ) (𝕜 := ℝ) (n := ∞)))
        rw [show (fun z : P × ℝ => γ z.1 j z.2) = fun z => (K j z.2 : E₄) from
          funext fun z => by rw [hγj z.1 j hj]]
        exact this
    have h := hs.contMDiff.codRestrict_sphere (n := 3) fun z : P × ℝ => hγn z.1 j z.2
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact h
  · show γ p j θ = _
    rcases hval p j θ with ⟨rfl, h', e, -⟩ | ⟨e, -⟩
    · rcases h with h | h
      · exact absurd rfl h
      · exfalso
        obtain ⟨k, hk⟩ := hφk θ
        rw [hk] at h'
        rcases le_or_gt k 0 with hk0 | hk0
        · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
          nlinarith [h.1, h'.2, Real.pi_pos]
        · have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
          nlinarith [h.2, h'.1, Real.pi_pos]
    · exact e
  · show γ p i θ = _
    have hφθ : φ θ = θ :=
      (toIcoMod_eq_self _).2
          ⟨sub_le_iff_le_add.2 (le_add_of_le_of_nonneg hθ.1 hδ.le), by linarith [hθ.2]⟩
    rw [hγi]
    show (K i θ : E₄) + D (p, φ θ) = _
    rw [hφθ, hDW (show (p, θ) ∈ W from ⟨mem_univ _, hwin hθ⟩)]
    exact add_sub_cancel _ _

end FloerLinks.SphereLoops

end
