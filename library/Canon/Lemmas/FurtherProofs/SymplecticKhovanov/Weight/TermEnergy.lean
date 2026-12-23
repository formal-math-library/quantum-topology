/-
Solutions with a Hamiltonian term on a long rectangle satisfy the energy bounds of a neck.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.NeckEnergy
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.NeckTerm

/-!
# The energy of solutions with a term

Let a solution with a small term map a long rectangle to a manifold in a Hermitian space, with both
edges in one subset, where the vector field is the Hamiltonian field of a function.  After the time
`S` the term is a multiple of the coordinate across the rectangle.  Then the solution is a neck: its
energy density, the area form less the derivative of the potential, bounds its derivatives.

## Main results

* `SymplecticKhovanov.exists_forall_isNeck`: such solutions are necks, with one constant for all.
-/

open Set Filter HeegaardFloer EmbeddedKahler FloerAnalysis SeidelSmith
open scoped Manifold ContDiff InnerProductSpace Topology

noncomputable section

namespace SymplecticKhovanov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem abs_symplecticForm_le (v w : E) : |symplecticForm v w| ≤ ‖v‖ * ‖w‖ :=
  (Complex.abs_im_le_norm _).trans (norm_inner_le_norm v w)

theorem symplecticForm_add_smul_self (v w : E) (r : ℝ) :
    symplecticForm w (v + r • w) = symplecticForm w v := by
  have h1 : (⟪w, w⟫_ℂ).im = 0 := inner_self_im (𝕜 := ℂ) w
  rw [symplecticForm, inner_add_right, inner_smul_right_eq_smul, Complex.add_im, Complex.smul_im,
    h1, smul_zero, add_zero, symplecticForm]

/-- The energy density of a solution with a term. -/
theorem density_eq (A B y : E) (a b x : ℝ) :
    symplecticForm (a • y - B) (A + b • y) - x * symplecticForm y (A + b • y) =
      symplecticForm A B + b * symplecticForm y B + (a - x) * symplecticForm y A := by
  have h1 (v w : E) : symplecticForm v w = -symplecticForm w v := by
    rw [symplecticForm, symplecticForm, ← inner_conj_symm, Complex.conj_im]
  have h2 (r : ℝ) (v w : E) : symplecticForm (r • v) w = r * symplecticForm v w := by
    rw [h1, h1 v, symplecticForm, symplecticForm, inner_smul_right_eq_smul]
    simp
  have h3 (u v w : E) : symplecticForm (u - v) w = symplecticForm u w - symplecticForm v w := by
    simp [symplecticForm, inner_sub_left]
  have h4 : symplecticForm B (A + b • y) = symplecticForm B A + b * symplecticForm B y := by
    rw [h1 B y, mul_neg, ← mul_neg, ← h1, h1 B y, mul_neg, ← h2, ← h1]
    simp [symplecticForm, inner_add_right]
  rw [h3, h2, symplecticForm_add_smul_self, h4, h1 A B, h1 y B]
  ring

/-- The density bounds the derivatives up to the square of the size of the term. -/
theorem density_bounds {A B y : E} {c l σ a b x : ℝ} (hc : 0 < c)
    (hl : c * (c ^ 3 + 2 * c ^ 2) ^ 2 + 1 ≤ l) (hσ : 0 ≤ σ) (hA : ‖A‖ ^ 2 ≤ c * symplecticForm A B)
    (hB : ‖B‖ ≤ c * ‖A‖) (hy : ‖y‖ ≤ c) (ha : |a| ≤ c * σ) (hb : |b| ≤ c * σ) (hx : |x| ≤ c) :
    (x * symplecticForm y (A + b • y)) ^ 2 ≤ (2 * c ^ 5 + 4 * c ^ 3 + 4 * c ^ 4) *
        (symplecticForm (a • y - B) (A + b • y) - σ * x * symplecticForm y (A + b • y) +
          (l * σ) ^ 2) ∧
      ‖a • y - B‖ ^ 2 ≤ (2 * c ^ 5 + 4 * c ^ 3 + 4 * c ^ 4) *
        (symplecticForm (a • y - B) (A + b • y) - σ * x * symplecticForm y (A + b • y) +
          (l * σ) ^ 2) := by
  set n := ‖A‖ with hn
  set P := symplecticForm A B with hP
  have hn0 : 0 ≤ n := norm_nonneg A
  have hα : |symplecticForm y A| ≤ c * n := (abs_symplecticForm_le y A).trans (by gcongr)
  have hβ : |symplecticForm y B| ≤ c * (c * n) := (abs_symplecticForm_le y B).trans (by gcongr)
  have h1 : |b * symplecticForm y B| ≤ c * σ * (c * (c * n)) := by
    rw [abs_mul]
    gcongr
  have h2 : |(a - σ * x) * symplecticForm y A| ≤ (c * σ + σ * c) * (c * n) := by
    rw [abs_mul]
    have h3 : |a - σ * x| ≤ c * σ + σ * c := (abs_sub _ _).trans (by
      rw [abs_mul, abs_of_nonneg hσ]
      gcongr)
    gcongr
  have h3 := density_eq A B y a b (σ * x)
  set ε := symplecticForm (a • y - B) (A + b • y) - σ * x * symplecticForm y (A + b • y)
  set m := c ^ 3 + 2 * c ^ 2 with hm
  have h4 : P - m * σ * n ≤ ε := by
    rw [h3, hm]
    linarith [(abs_le.1 h1).1, (abs_le.1 h2).1]
  have h5 : 2 * (m * σ * n) ≤ P + c * m ^ 2 * σ ^ 2 := by
    have h7 : c * (2 * (m * σ * n)) ≤ c * (P + c * m ^ 2 * σ ^ 2) := by
      linarith [sq_nonneg (n - c * m * σ)]
    exact le_of_mul_le_mul_left h7 hc
  have hP0 : 0 ≤ P := nonneg_of_mul_nonneg_right ((sq_nonneg n).trans hA) hc
  have hl1 : 1 ≤ l := le_trans (by linarith [mul_nonneg hc.le (sq_nonneg m)]) hl
  have h6 : P + σ ^ 2 ≤ 2 * (ε + (l * σ) ^ 2) := by
    have h7 : (c * m ^ 2 + 1) * σ ^ 2 ≤ l ^ 2 * σ ^ 2 := by
      gcongr
      exact hl.trans (le_self_pow₀ hl1 two_ne_zero)
    linarith [sq_nonneg (l * σ)]
  have h7 : ‖a • y - B‖ ≤ c * σ * c + c * n := (norm_sub_le _ _).trans (by
    rw [norm_smul, Real.norm_eq_abs]
    gcongr)
  have h8 : n ^ 2 ≤ c * (2 * (ε + (l * σ) ^ 2)) := hA.trans (by
    gcongr
    linarith [sq_nonneg σ])
  have h9 : 0 ≤ ε + (l * σ) ^ 2 := by linarith [sq_nonneg σ]
  constructor
  · rw [symplecticForm_add_smul_self]
    have h10 : (x * symplecticForm y A) ^ 2 ≤ (c * (c * n)) ^ 2 := by
      rw [← sq_abs, abs_mul]
      gcongr
    calc (x * symplecticForm y A) ^ 2 ≤ c ^ 4 * n ^ 2 := h10.trans_eq (by ring)
      _ ≤ c ^ 4 * (c * (2 * (ε + (l * σ) ^ 2))) := by gcongr
      _ = 2 * c ^ 5 * (ε + (l * σ) ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [pow_pos hc 3, pow_pos hc 4]) h9
  · calc ‖a • y - B‖ ^ 2 ≤ (c * σ * c + c * n) ^ 2 := by gcongr
      _ ≤ 2 * c ^ 4 * σ ^ 2 + 2 * c ^ 2 * n ^ 2 := by linarith [sq_nonneg (c * σ * c - c * n)]
      _ ≤ 2 * c ^ 4 * (2 * (ε + (l * σ) ^ 2)) + 2 * c ^ 2 * (c * (2 * (ε + (l * σ) ^ 2))) := by
        gcongr
        linarith
      _ = (4 * c ^ 4 + 4 * c ^ 3) * (ε + (l * σ) ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [pow_pos hc 5]) h9

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {X : Type*} [TopologicalSpace X]
  [ChartedSpace F X]

/-- The derivative within the rectangle of a map that is differentiable in the plane. -/
theorem rectDeriv_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : X → G}
    (hf : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, G) ∞ f) {v : ℝ × ℝ → X} {a b : ℝ} (hab : a < b) {z : ℝ × ℝ}
    (hz : z ∈ timeRect a b) (hv : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, F) v z) (ξ : ℝ × ℝ) :
    rectDeriv (f ∘ v) a b ξ z = derivAt f (v z) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, F) v z ξ) := by
  have h1 := ((hf (v z)).mdifferentiableAt (by simp)).comp z hv
  have h2 : UniqueDiffWithinAt ℝ (timeRect a b) z :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc hab) z hz
  rw [rectDeriv, (mdifferentiableAt_iff_differentiableAt.1 h1).fderivWithin h2,
    ← mfderiv_eq_fderiv, mfderiv_comp z ((hf (v z)).mdifferentiableAt (by simp)) hv]
  rfl

/-- **Solutions with a term are necks**, with one constant for all small terms, lengths and
solutions. -/
theorem exists_forall_isNeck {c : ℝ} (hc : 0 < c) : ∃ C₀ > 0, ∃ l > 0, ∀ {e : X → E},
    ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ e → ∀ {Y : ∀ x : X, TangentSpace 𝓘(ℝ, F) x} {h : X → ℝ},
    ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ h →
    (∀ x (a : TangentSpace 𝓘(ℝ, F) x), symplecticForm (derivAt e x (Y x)) (derivAt e x a) =
      derivAt h x a) →
    ∀ {V : Set X} {J : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, F) x →L[ℝ] TangentSpace 𝓘(ℝ, F) x}
      {κ : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} {v : ℝ × ℝ → X} {χ : ℝ → ℝ} {C σ S T : ℝ},
      IsTermSolution V V J Y κ D v → ContDiff ℝ ∞ χ → 0 ≤ σ → 0 < T → timeRect 0 T ⊆ D →
      C₀ ≤ C →
      (∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ Icc 0 T, |deriv χ z.1| ≤ c ∧ ‖derivAt e (v z) (Y (v z))‖ ≤ c ∧
        |fderiv ℝ κ z (1, 0)| ≤ c * σ ∧ |fderiv ℝ κ z (0, 1)| ≤ c * σ ∧
        ∀ a : TangentSpace 𝓘(ℝ, F) (v z),
          ‖derivAt e (v z) (J z (v z) a)‖ ≤ c * ‖derivAt e (v z) a‖ ∧ ‖derivAt e (v z) a‖ ^ 2 ≤
            c * symplecticForm (derivAt e (v z) a) (derivAt e (v z) (J z (v z) a))) →
      (∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ Icc 0 T, S ≤ z.2 →
        fderiv ℝ κ z (1, 0) = σ * deriv χ z.1 ∧ fderiv ℝ κ z (0, 1) = 0) →
      IsNeck (e '' V) C (l * σ) S T (e ∘ v) fun z => l⁻¹ * (deriv χ z.1 * h (v z)) := by
  refine ⟨2 * c ^ 5 + 4 * c ^ 3 + 4 * c ^ 4, by positivity, c * (c ^ 3 + 2 * c ^ 2) ^ 2 + 1,
    by positivity, ?_⟩
  set l := c * (c ^ 3 + 2 * c ^ 2) ^ 2 + 1 with hl
  intro e he Y h hh hY V J κ D v χ C σ S T hv hχ hσ hT hTD hC hbd hS
  have hl1 : 1 ≤ l := by rw [hl]; linarith [mul_nonneg hc.le (sq_nonneg (c ^ 3 + 2 * c ^ 2))]
  have hl0 : 0 < l := by linarith
  have hsub : timeRect 0 T ⊆ D ∩ Icc (0 : ℝ) 1 ×ˢ univ := fun z hz => ⟨hTD hz, hz.1, mem_univ _⟩
  have hvs := hv.contMDiffOn.mono hsub
  have hu : ContDiffOn ℝ ∞ (e ∘ v) (timeRect 0 T) :=
    contMDiffOn_iff_contDiffOn.1 (he.comp_contMDiffOn hvs)
  have hhv : ContDiffOn ℝ ∞ (h ∘ v) (timeRect 0 T) :=
    contMDiffOn_iff_contDiffOn.1 (hh.comp_contMDiffOn hvs)
  have hχ' : ContDiff ℝ ∞ fun z : ℝ × ℝ => deriv χ z.1 :=
    (contDiff_infty_iff_deriv.1 hχ).2.comp contDiff_fst
  set φ : ℝ × ℝ → ℝ := fun z => l⁻¹ * (deriv χ z.1 * h (v z)) with hφ
  have hφs : ContDiffOn ℝ ∞ φ (timeRect 0 T) := contDiffOn_const.mul (hχ'.contDiffOn.mul hhv)
  -- the estimates inside
  have hin : ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ Icc 0 T,
      (S ≤ z.2 → 0 ≤ areaDensity (e ∘ v) 0 T z - l * σ * rectDeriv φ 0 T (0, 1) z) ∧
      rectDeriv φ 0 T (0, 1) z ^ 2 ≤
        C * (areaDensity (e ∘ v) 0 T z - l * σ * rectDeriv φ 0 T (0, 1) z + (l * σ) ^ 2) ∧
      ‖rectDeriv (e ∘ v) 0 T (1, 0) z‖ ^ 2 ≤
        C * (areaDensity (e ∘ v) 0 T z - l * σ * rectDeriv φ 0 T (0, 1) z + (l * σ) ^ 2) := by
    intro z hz
    have hzr : z ∈ timeRect 0 T := ⟨Ioo_subset_Icc_self hz.1, hz.2⟩
    have hzD : z ∈ D ∩ Ioo (0 : ℝ) 1 ×ˢ univ := ⟨hTD hzr, hz.1, mem_univ _⟩
    have hvd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, F) v z :=
      (hv.contMDiffOn.contMDiffAt (inter_mem (hv.isOpen.mem_nhds hzD.1)
        (Icc_prod_univ_mem_nhds hzD.2))).mdifferentiableAt (by simp)
    obtain ⟨hx, hy, ha, hb, hJ⟩ := hbd z hz
    set p := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, F) v z (0, 1) - fderiv ℝ κ z (0, 1) • Y (v z) with hp
    have hu₁ : rectDeriv (e ∘ v) 0 T (1, 0) z = fderiv ℝ κ z (1, 0) • derivAt e (v z) (Y (v z)) -
        derivAt e (v z) (J z (v z) p) := by
      rw [rectDeriv_comp he hT hzr hvd, ← map_smul, ← map_sub]
      refine congrArg _ (eq_sub_of_add_eq ?_)
      rw [← sub_eq_zero, ← hv.equation z hzD]
      abel
    have hu₂ : rectDeriv (e ∘ v) 0 T (0, 1) z = derivAt e (v z) p +
        fderiv ℝ κ z (0, 1) • derivAt e (v z) (Y (v z)) := by
      rw [rectDeriv_comp he hT hzr hvd, ← map_smul, ← map_add, hp, sub_add_cancel]
    have hφ₂ : rectDeriv φ 0 T (0, 1) z = l⁻¹ * (deriv χ z.1 *
        symplecticForm (derivAt e (v z) (Y (v z))) (rectDeriv (e ∘ v) 0 T (0, 1) z)) := by
      rw [rectDeriv_comp he hT hzr hvd, hY, ← rectDeriv_comp hh hT hzr hvd]
      have h1 : HasFDerivWithinAt (h ∘ v) (fderivWithin ℝ (h ∘ v) (timeRect 0 T) z)
          (timeRect 0 T) z := (hhv.differentiableOn (by simp) z hzr).hasFDerivWithinAt
      have h2 : HasFDerivWithinAt (fun z : ℝ × ℝ => deriv χ z.1)
          (deriv (deriv χ) z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) (timeRect 0 T) z :=
        (((contDiff_infty_iff_deriv.1 hχ).2.differentiable (by simp)
          z.1).hasDerivAt.comp_hasFDerivAt z hasFDerivAt_fst).hasFDerivWithinAt
      have h3 : HasFDerivWithinAt φ _ (timeRect 0 T) z := (h2.mul h1).const_mul l⁻¹
      rw [rectDeriv, h3.fderivWithin
        ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc hT) z hzr)]
      simp [rectDeriv]
    have hlφ : l * σ * rectDeriv φ 0 T (0, 1) z = σ * deriv χ z.1 *
        symplecticForm (derivAt e (v z) (Y (v z))) (rectDeriv (e ∘ v) 0 T (0, 1) z) := by
      rw [hφ₂]
      field_simp
    obtain ⟨h1, h2⟩ := density_bounds hc hl.ge hσ (hJ p).2 (hJ p).1 hy ha hb hx
    rw [← hu₁, ← hu₂, ← hlφ] at h1 h2
    have h3 : 0 ≤ areaDensity (e ∘ v) 0 T z - l * σ * rectDeriv φ 0 T (0, 1) z + (l * σ) ^ 2 :=
      nonneg_of_mul_nonneg_right ((sq_nonneg _).trans h1) (by positivity)
    refine ⟨fun hSz => ?_, ?_, h2.trans (mul_le_mul_of_nonneg_right hC h3)⟩
    · obtain ⟨h4, h5⟩ := hS z hz hSz
      rw [areaDensity, hlφ, hu₁, hu₂, density_eq, h4, h5]
      simpa using nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (hJ p).2) hc
    · refine le_trans ?_ (h1.trans (mul_le_mul_of_nonneg_right hC h3))
      rw [hφ₂, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _)
        (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hl1))
  -- the estimates on the edges
  have hcl {f g : ℝ × ℝ → ℝ} (hf : ContinuousOn f (timeRect 0 T))
      (hg : ContinuousOn g (timeRect 0 T)) {z : ℝ × ℝ} (hz : z ∈ timeRect 0 T)
      (hfg : ∀ s ∈ Ioo (0 : ℝ) 1, f (s, z.2) ≤ g (s, z.2)) : f z ≤ g z := by
    have h1 : closure (Ioo (0 : ℝ) 1 ×ˢ {z.2}) = Icc (0 : ℝ) 1 ×ˢ {z.2} := by
      rw [closure_prod_eq, closure_Ioo zero_ne_one, closure_singleton]
    have h2 : Icc (0 : ℝ) 1 ×ˢ {z.2} ⊆ timeRect 0 T := prod_mono_right (singleton_subset_iff.2 hz.2)
    refine le_on_closure (s := Ioo (0 : ℝ) 1 ×ˢ {z.2}) (fun w hw => ?_) (h1 ▸ hf.mono h2)
      (h1 ▸ hg.mono h2) (h1 ▸ ⟨hz.1, rfl⟩)
    have h3 := hfg w.1 hw.1
    rwa [← show w.2 = z.2 from hw.2] at h3
  have hc₁ := continuousOn_rectDeriv hT (hu.of_le (by simp)) (1, 0)
  have hc₂ := continuousOn_rectDeriv hT (hu.of_le (by simp)) (0, 1)
  have hc₃ := continuousOn_rectDeriv hT (hφs.of_le (by simp)) (0, 1)
  have hc₄ : ContinuousOn (areaDensity (e ∘ v) 0 T) (timeRect 0 T) := by
    unfold areaDensity symplecticForm
    fun_prop
  have hc₅ : ContinuousOn (fun z => areaDensity (e ∘ v) 0 T z - l * σ * rectDeriv φ 0 T (0, 1) z)
      (timeRect 0 T) := hc₄.sub (continuousOn_const.mul hc₃)
  have hc₆ : ContinuousOn (fun z => C * (areaDensity (e ∘ v) 0 T z -
      l * σ * rectDeriv φ 0 T (0, 1) z + (l * σ) ^ 2)) (timeRect 0 T) :=
    continuousOn_const.mul (hc₅.add continuousOn_const)
  exact ⟨hT, hu.of_le (WithTop.coe_le_coe.2 le_top), hφs.of_le (by simp),
    fun t ht => mem_image_of_mem e (hv.edge_zero t (hTD ⟨by simp, ht⟩)),
    fun t ht => mem_image_of_mem e (hv.edge_one t (hTD ⟨by simp, ht⟩)),
    fun z hz hSz => hcl continuousOn_const hc₅ hz fun s hs => (hin (s, z.2) ⟨hs, hz.2⟩).1 hSz,
    fun z hz => hcl (hc₃.fun_pow 2) hc₆ hz fun s hs => (hin (s, z.2) ⟨hs, hz.2⟩).2.1,
    fun z hz => hcl (hc₁.norm.fun_pow 2) hc₆ hz fun s hs => (hin (s, z.2) ⟨hs, hz.2⟩).2.2⟩

end SymplecticKhovanov
