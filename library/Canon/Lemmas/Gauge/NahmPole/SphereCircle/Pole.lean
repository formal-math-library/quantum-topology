/-
The Nahm pole of the rotationally symmetric fields.
-/
import Canon.Lemmas.Gauge.NahmPole.SphereCircle.Fields

/-!
# The Nahm pole of the rotationally symmetric fields

The fields `-T (n × dn)` and `K^(-1/2) (f T(dn) + h T(n) dθ)` on the product of a sphere, a circle
and an interval have a Nahm pole at both ends when `f` and `h` differ from `1 / y` by bounded
functions.

## Main results

* `KapustinWitten.SphereCircle.isNahmPole_fields`: the boundary condition.
* `KapustinWitten.SphereCircle.exists_norm_higgsIn`: the size of the one-form along normal lines.
-/

open Set Filter Matrix
open scoped Manifold ContDiff Topology

noncomputable section

namespace KapustinWitten.SphereCircle

section Bounds

variable {x : Fin 3 → ℝ}

/-- A coordinate is at most the length. -/
theorem abs_le_sqrt_dotProduct (x : Fin 3 → ℝ) (a : Fin 3) : |x a| ≤ √(x ⬝ᵥ x) :=
  Real.abs_le_sqrt (by
    rw [pow_two]
    exact Finset.single_le_sum (f := fun a => x a * x a) (fun a _ => mul_self_nonneg _)
      (Finset.mem_univ a))

/-- The connection is bounded by `1 / |x|`. -/
theorem norm_connectionVector_le (hx : 0 < x ⬝ᵥ x) (μ : Fin 4) :
    ‖connectionVector x (tangent μ)‖ ≤ (√(x ⬝ᵥ x))⁻¹ := by
  have hs := Real.sqrt_pos.2 hx
  have hc : ‖x ⨯₃ tangent μ‖ ≤ √(x ⬝ᵥ x) := (pi_norm_le_iff_of_nonneg hs.le).2 fun a => by
    have h0 := abs_le_sqrt_dotProduct x 0
    have h1 := abs_le_sqrt_dotProduct x 1
    have h2 := abs_le_sqrt_dotProduct x 2
    rw [Real.norm_eq_abs]
    fin_cases μ <;> fin_cases a <;> simp [cross_apply, tangent, Fin.init, h0, h1, h2, hs.le]
  rw [connectionVector, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hx)]
  refine (mul_le_mul_of_nonneg_left hc (inv_pos.2 hx).le).trans_eq ?_
  rw [inv_mul_eq_div, Real.sqrt_div_self]

/-- The one-form differs from its pole by a bounded function. -/
theorem norm_higgsVector_sub_le {K : ℝ} (hK : 0 < K) (hx : 0 < x ⬝ᵥ x) {f h y C : ℝ}
    (hf : |f - y⁻¹| ≤ C) (hh : |h - y⁻¹| ≤ C) (μ : Fin 4) :
    ‖higgsVector K f h x (tangent μ) - (y⁻¹ * (√(K * (x ⬝ᵥ x)))⁻¹) • tangent μ‖ ≤
      (√(K * (x ⬝ᵥ x)))⁻¹ * (3 * C) := by
  have hs := Real.sqrt_pos.2 hx
  have hr := inv_pos.2 (Real.sqrt_pos.2 (mul_pos hK hx))
  have hv : ‖tangent μ‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun a => by
    fin_cases μ <;> fin_cases a <;> simp [tangent, Fin.init]
  have hxv : |x ⬝ᵥ tangent μ| ≤ √(x ⬝ᵥ x) := by
    have h0 := abs_le_sqrt_dotProduct x 0
    have h1 := abs_le_sqrt_dotProduct x 1
    have h2 := abs_le_sqrt_dotProduct x 2
    have e : x ⬝ᵥ tangent μ = ∑ a, x a * tangent μ a := rfl
    rw [e]
    fin_cases μ <;> simp [tangent, Fin.init, Fin.sum_univ_three, h0, h1, h2]
  have hn : ‖x‖ ≤ √(x ⬝ᵥ x) := (pi_norm_le_iff_of_nonneg hs.le).2 (abs_le_sqrt_dotProduct x)
  have e : higgsVector K f h x (tangent μ) - (y⁻¹ * (√(K * (x ⬝ᵥ x)))⁻¹) • tangent μ =
      (√(K * (x ⬝ᵥ x)))⁻¹ • ((f - y⁻¹) • tangent μ +
        (((h - y⁻¹) - (f - y⁻¹)) * (x ⬝ᵥ tangent μ) * (x ⬝ᵥ x)⁻¹) • x) := by
    rw [higgsVector]
    module
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hr.le
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have hC : 0 ≤ C := (abs_nonneg _).trans hf
  have h1 : |f - y⁻¹| * ‖tangent μ‖ ≤ C * 1 := mul_le_mul hf hv (norm_nonneg _) hC
  have h2 : |(h - y⁻¹ - (f - y⁻¹)) * (x ⬝ᵥ tangent μ) * (x ⬝ᵥ x)⁻¹| * ‖x‖ ≤ 2 * C := by
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 hx)]
    calc _ ≤ (C + C) * √(x ⬝ᵥ x) * (x ⬝ᵥ x)⁻¹ * √(x ⬝ᵥ x) := by
          gcongr
          exact (abs_sub _ _).trans (add_le_add hh hf)
      _ = 2 * C := by
          rw [mul_right_comm, mul_assoc (C + C), Real.mul_self_sqrt hx.le]
          field_simp
          ring
  linarith

end Bounds

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} {t : Fin 3 → 𝔸}
  {f h : ℝ → ℝ}

/-- **The fields have a Nahm pole** at both ends when `f` and `h` differ from `1 / y` by bounded
functions. -/
theorem isNahmPole_fields {K : ℝ} (hK : 0 < K)
    (ht : ∀ c, Fintype.linearCombination ℝ t c ∈ Gauge.lieAlgebra G)
    (h01 : t 0 * t 1 - t 1 * t 0 = t 2) (h12 : t 1 * t 2 - t 2 * t 1 = t 0)
    (h20 : t 2 * t 0 - t 0 * t 2 = t 1)
    (hf : ContDiffOn ℝ ∞ f (Ioo 0 1)) (hh : ContDiffOn ℝ ∞ h (Ioo 0 1))
    (hsf : ∀ y, f (1 - y) = f y) (hsh : ∀ y, h (1 - y) = -h y)
    (hb : ∃ C, ∀ y ∈ Ioc (0 : ℝ) (1 / 2), |f y - y⁻¹| ≤ C ∧ |h y - y⁻¹| ≤ C) :
    IsNahmPole (metric K hK) orientation t (fields K ht hf hh) := by
  have hta : ∀ a, t a ∈ Submodule.span ℝ (Gauge.lieAlgebra G) := fun a =>
    Submodule.subset_span (by simpa using ht (Pi.single a 1))
  refine ⟨⟨hta, h01, h12, h20⟩, 1, one_pos, fun _ => by norm_num, fun p hp => ?_⟩
  obtain ⟨C, hC⟩ := hb
  obtain ⟨s, φ₀, hp₀, hφ₀⟩ := exists_isStandardChart p
  -- a smaller chart, in which the tangential coordinates are bounded below
  have hc := half_pos (hφ₀.dotProduct_pos (coords_mem_domain hp₀))
  set c := (Fin.init (coords φ₀ p) ⬝ᵥ Fin.init (coords φ₀ p) : ℝ) / 2
  let U : Set Coord := {w | c < (Fin.init w : Fin 3 → ℝ) ⬝ᵥ Fin.init w ∧ w 3 < 1 / 2}
  have hU : IsOpen U := by
    have h1 : Continuous fun w : Coord => (Fin.init w : Fin 3 → ℝ) ⬝ᵥ Fin.init w := by
      simp only [dotProduct, Fin.init]
      fun_prop
    exact (isOpen_lt continuous_const h1).inter
      (isOpen_lt (f := fun w : Coord => w 3) (by fun_prop) continuous_const)
  have hpU : coords φ₀ p ∈ U := by
    refine ⟨half_lt_self (hφ₀.dotProduct_pos (coords_mem_domain hp₀)), ?_⟩
    rw [coords_boundary hφ₀.mem hp₀ hp]
    norm_num
  let N : Set Space := φ₀.source ∩ coords φ₀ ⁻¹' U
  have hN : IsOpen N := (contMDiffOn_coords hφ₀.mem).continuousOn.isOpen_inter_preimage
    φ₀.open_source hU
  have hφ := hφ₀.restr hN
  have hdU : ∀ z ∈ domain (φ₀.restr N), z ∈ U := fun z hz => by
    obtain ⟨h1, h2⟩ := (domain_restr φ₀ hN).subset hz
    have h3 : coords φ₀ (param φ₀ z) ∈ U := h2.2
    rwa [coords_param h1] at h3
  obtain ⟨i⟩ : Nonempty (bundle G).ι := ⟨PUnit.unit⟩
  refine ⟨φ₀.restr N, i, fun _ => 1, fun _ => 1,
    fun x => (√(K * (x ⬝ᵥ x)))⁻¹ • 1, ‖combination t‖ * ((√c)⁻¹ + (√(K * c))⁻¹ * (3 * C)),
    ⟨?_, hφ.isOrientedChart, hφ.isProductChart hK, subset_univ _⟩,
    ⟨contDiffOn_const, contDiffOn_const, fun _ _ => ⟨G.one_mem, G.one_mem, one_mul _, one_mul _⟩⟩,
    ⟨fun a b => ?_, fun z hz => ?_⟩, fun z hz hpos μ => ?_, fun ℓ hℓ z₀ hz₀ _ => ?_⟩
  · rw [φ₀.restr_source' _ hN]
    exact ⟨hp₀, hp₀, hpU⟩
  · have h1 : ContDiffOn ℝ ∞ (fun x : Fin 3 → ℝ => (√(K * (x ⬝ᵥ x)))⁻¹)
        (Fin.init '' domain (φ₀.restr N)) := by
      have h2 : ContDiff ℝ ∞ fun x : Fin 3 → ℝ => K * (x ⬝ᵥ x) := by
        simp only [dotProduct]
        fun_prop
      have h3 : ∀ x ∈ Fin.init '' domain (φ₀.restr N), 0 < K * (x ⬝ᵥ x) := by
        rintro _ ⟨z, hz, rfl⟩
        exact mul_pos hK (hφ.dotProduct_pos hz)
      exact (h2.contDiffOn.sqrt fun x hx => (h3 x hx).ne').inv fun x hx =>
        (Real.sqrt_pos.2 (h3 x hx)).ne'
    exact h1.mul contDiffOn_const
  · have hr := inv_pos.2 (Real.sqrt_pos.2 (mul_pos hK (hφ.dotProduct_pos hz)))
    refine ⟨?_, ?_⟩
    · rw [det_smul, det_one, mul_one]
      exact pow_pos hr _
    rw [hφ.gram_metric hK hz]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [pow_two]
  · have hx := hφ.dotProduct_pos hz
    obtain ⟨hcz, hyz⟩ := hdU z hz
    have hCz := hC (z 3) ⟨hpos, hyz.le⟩
    have hC0 : 0 ≤ C := (abs_nonneg _).trans hCz.1
    have hT : ∀ u, ‖combination t u‖ ≤ ‖combination t‖ * ‖u‖ := (combination t).le_opNorm
    have h1 : (√(Fin.init z ⬝ᵥ Fin.init z))⁻¹ ≤ (√c)⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.2 hc) (Real.sqrt_le_sqrt hcz.le)
    have h2 : (√(K * (Fin.init z ⬝ᵥ Fin.init z)))⁻¹ ≤ (√(K * c))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.2 (mul_pos hK hc))
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hcz.le hK.le))
    have hD : ∀ D : ℝ, D * z 3 ^ ((1 : ℝ) - 1) = D := fun D => by simp
    rw [connectionIn_fields hφ hz hpos, higgsIn_fields hK hsf hsh hφ hz hpos, hD]
    constructor
    · have e : (1 : 𝔸) * combination t (connectionVector (Fin.init z) (tangent μ)) * 1 +
          1 * fderiv ℝ (fun _ : Coord => (1 : 𝔸)) z (Pi.single μ 1) =
            combination t (connectionVector (Fin.init z) (tangent μ)) := by simp
      refine (congrArg norm e).trans_le ((hT _).trans (mul_le_mul_of_nonneg_left
        (((norm_connectionVector_le hx μ).trans h1).trans (le_add_of_nonneg_right ?_))
          (norm_nonneg _)))
      positivity
    · have e : (1 : 𝔸) * combination t (higgsVector K (f (z 3)) (h (z 3)) (Fin.init z)
          (tangent μ)) * 1 - (z 3)⁻¹ • (Fin.snoc (fun b => ∑ a,
            ((√(K * (Fin.init z ⬝ᵥ Fin.init z)))⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) a b • t a) 0 :
              Fin 4 → 𝔸) μ =
          combination t (higgsVector K (f (z 3)) (h (z 3)) (Fin.init z) (tangent μ) -
            ((z 3)⁻¹ * (√(K * (Fin.init z ⬝ᵥ Fin.init z)))⁻¹) • tangent μ) := by
        rw [map_sub, one_mul, mul_one, map_smul, mul_smul]
        congr 2
        refine Fin.lastCases ?_ (fun b => ?_) μ
        · rw [Fin.snoc_last, show tangent (Fin.last 3) = 0 from tangent_three.trans (by simp),
            map_zero, smul_zero]
        · rw [Fin.snoc_castSucc]
          fin_cases b <;>
            simp [tangent, Fin.init, Fin.sum_univ_three, Fintype.linearCombination_apply]
      refine (congrArg norm e).trans_le ((hT _).trans (mul_le_mul_of_nonneg_left
        (((norm_higgsVector_sub_le hK hx hCz.1 hCz.2 μ).trans (mul_le_mul_of_nonneg_right h2
          (by positivity))).trans (le_add_of_nonneg_left ?_)) (norm_nonneg _)))
      positivity
  · have ht0 : ∀ u, ℓ (Fintype.linearCombination ℝ t u) = 0 := fun u => by
      have h0 : ℓ (t 0) = 0 := h12 ▸ hℓ 1 _ (hta 2)
      have h1 : ℓ (t 1) = 0 := h20 ▸ hℓ 2 _ (hta 0)
      have h2 : ℓ (t 2) = 0 := h01 ▸ hℓ 0 _ (hta 1)
      simp [Fintype.linearCombination_apply, Fin.sum_univ_three, h0, h1, h2]
    refine ⟨fun a => ?_, ?_⟩ <;>
      refine tendsto_const_nhds.congr' ((eventually_nhdsWithin_of_forall fun z hz => ?_))
    · simp only [connectionIn_fields hφ hz.1 hz.2]
      simp [ht0]
    · simp only [higgsIn_fields hK hsf hsh hφ hz.1 hz.2]
      simp [ht0]

/-- A combination of the triple vanishes only when its coefficients do. -/
theorem combination_ne_zero (h01 : t 0 * t 1 - t 1 * t 0 = t 2)
    (h12 : t 1 * t 2 - t 2 * t 1 = t 0) (h20 : t 2 * t 0 - t 0 * t 2 = t 1) (ht : t ≠ 0)
    {v : Fin 3 → ℝ} (hv : v ≠ 0) : combination t v ≠ 0 := by
  intro h0
  have h1 : ∀ w, combination t (v ⨯₃ w) = 0 := fun w => by
    have h := linearCombination_commutator h01 h12 h20 v w
    rw [show Fintype.linearCombination ℝ t v = 0 from h0, zero_mul, mul_zero, sub_zero] at h
    exact h.symm
  have hq : v ⬝ᵥ v ≠ 0 := fun h => hv (dotProduct_self_eq_zero.1 h)
  refine ht (funext fun a => ?_)
  have h2 := h1 (v ⨯₃ Pi.single a 1)
  rw [cross_cross_eq_smul_sub_smul', map_sub, map_smul, map_smul, h0, smul_zero, zero_sub,
    neg_eq_zero, smul_eq_zero, or_iff_right hq] at h2
  simpa using h2

/-- **The one-form along a normal line**: near every boundary point a constant combination of its
components has a norm proportional to the function `f`. -/
theorem exists_norm_higgsIn {K : ℝ} (hK : 0 < K)
    (ht : ∀ c, Fintype.linearCombination ℝ t c ∈ Gauge.lieAlgebra G)
    (h01 : t 0 * t 1 - t 1 * t 0 = t 2) (h12 : t 1 * t 2 - t 2 * t 1 = t 0)
    (h20 : t 2 * t 0 - t 0 * t 2 = t 1) (hne : t ≠ 0)
    (hf : ContDiffOn ℝ ∞ f (Ioo 0 1)) (hh : ContDiffOn ℝ ∞ h (Ioo 0 1))
    (hsf : ∀ y, f (1 - y) = f y) (hsh : ∀ y, h (1 - y) = -h y)
    (hpos : ∀ y ∈ Ioo (0 : ℝ) 1, 0 < f y) {p : Space} (hp : p ∈ (𝓡∂ 4).boundary Space) :
    ∃ (φ : OpenPartialHomeomorph Space (EuclideanHalfSpace 4)) (i : (bundle G).ι) (v : Fin 4 → ℝ)
      (c : ℝ), p ∈ φ.source ∧ IsOrientedChart orientation φ ∧ φ.source ⊆ (bundle G).baseSet i ∧
        coords φ p 3 = 0 ∧ 0 < c ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ),
          ‖∑ μ, v μ • (fields K ht hf hh).higgsIn φ i (coords φ p + Pi.single 3 s) μ‖ =
            c * f s := by
  obtain ⟨σ, φ, hpφ, hφ⟩ := exists_isStandardChart p
  obtain ⟨i⟩ : Nonempty (bundle G).ι := ⟨PUnit.unit⟩
  have hz := coords_mem_domain hpφ
  have hx := hφ.dotProduct_pos hz
  have h0 := coords_boundary hφ.mem hpφ hp
  set z := coords φ p
  set x : Fin 3 → ℝ := Fin.init z with hxdef
  obtain ⟨w, hw, hxw⟩ : ∃ w : Fin 3 → ℝ, w ≠ 0 ∧ x ⬝ᵥ w = 0 := by
    by_cases h1 : x 0 = 0
    · exact ⟨Pi.single 0 1, by simp, by simp [h1]⟩
    · exact ⟨![-x 1, x 0, 0], fun h => h1 (by simpa using congrFun h 1), by
        simp [dotProduct, Fin.sum_univ_three, mul_comm]⟩
  refine ⟨φ, i, Fin.snoc w 0, (√(K * (x ⬝ᵥ x)))⁻¹ * ‖combination t w‖, hpφ, hφ.isOrientedChart,
    subset_univ _, h0, mul_pos (inv_pos.2 (Real.sqrt_pos.2 (mul_pos hK hx)))
      (norm_pos_iff.2 (combination_ne_zero h01 h12 h20 hne hw)), ?_⟩
  obtain ⟨U, hU, hUe⟩ := exists_isOpen_domain_eq φ
  have hcont : ContinuousAt (fun s : ℝ => z + Pi.single 3 s) 0 :=
    (continuous_const.add (continuous_single 3)).continuousAt
  have hnear : ∀ᶠ s in 𝓝 (0 : ℝ), z + Pi.single 3 s ∈ U :=
    hcont.eventually (hU.mem_nhds (by simpa using (hUe.subset hz).1))
  filter_upwards [nhdsWithin_le_nhds hnear, Ioo_mem_nhdsGT one_pos] with s hs hs1
  have h3 : (z + Pi.single 3 s : Coord) 3 = s := by simp [h0]
  have hinit : (Fin.init (z + Pi.single 3 s : Coord) : Fin 3 → ℝ) = x := funext fun a => by
    have h4 : (a.castSucc : Fin 4) ≠ 3 := (Fin.castSucc_lt_last a).ne
    simp [Fin.init, hxdef, Pi.single_eq_of_ne h4]
  have hz' : z + Pi.single 3 s ∈ domain φ := hUe.superset ⟨hs, by
    rw [mem_ofPred_eq, h3]; exact hs1.1.le⟩
  have e : ∑ μ, (Fin.snoc w 0 : Fin 4 → ℝ) μ •
      (fields K ht hf hh).higgsIn φ i (z + Pi.single 3 s) μ =
        ((√(K * (x ⬝ᵥ x)))⁻¹ * f s) • combination t w := by
    simp only [higgsIn_fields hK hsf hsh hφ hz' (by rw [h3]; exact hs1.1), h3, hinit]
    rw [Fin.sum_univ_castSucc, Fin.snoc_last, zero_smul, add_zero]
    simp only [Fin.snoc_castSucc, ← map_smul, ← map_sum]
    have h4 : w = w 0 • ![1, 0, 0] + w 1 • ![0, 1, 0] + w 2 • ![0, 0, 1] := by
      funext a
      fin_cases a <;> simp
    refine congrArg _ (Eq.trans ?_
      (show higgsVector K (f s) (h s) x w = _ by rw [higgsVector, hxw]; module))
    rw [Fin.sum_univ_three]
    show w 0 • higgsVector K (f s) (h s) x (tangent 0) +
      w 1 • higgsVector K (f s) (h s) x (tangent 1) +
        w 2 • higgsVector K (f s) (h s) x (tangent 2) = _
    rw [tangent_zero, tangent_one, tangent_two]
    conv_rhs => rw [h4]
    simp only [higgsVector, dotProduct_add, dotProduct_smul, smul_eq_mul]
    module
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos (inv_pos.2 (Real.sqrt_pos.2
    (mul_pos hK hx))) (hpos s hs1)), mul_right_comm]

end KapustinWitten.SphereCircle

end
