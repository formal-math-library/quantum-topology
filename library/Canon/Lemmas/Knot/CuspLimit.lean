/-
The shape of the cusp of a hyperbolic knot is not real.
-/
import Canon.FockGoncharov.HigherTeichmuller.Hitchin
import Canon.Lemmas.APolynomial.PeripheralLift
import Canon.Lemmas.Knot.PeripheralCommute

/-!
# The eigenvalues of meridian and longitude near the complete structure

A discrete faithful representation of the group of a knot takes the meridian and the longitude to
two translations, whose ratio is not real.  When the representation is deformed, the ratio governs
how the eigenvalues `m` of the meridian and `l` of the longitude leave `-1`.

## Main results

* `Knot.im_ne_zero_of_isDiscreteFaithful`: the ratio of two translations in a discrete group.
* `Knot.IsPeripheralPair.exists_tendsto_im_ne_zero`: the limit of `(l + 1) / (m ^ 2 - 1)`.
-/

open Filter Matrix Topology
open scoped Manifold MatrixGroups

namespace Knot

/-- In a discrete group of Möbius transformations two commuting translations that are independent
have a ratio that is not real. -/
theorem im_ne_zero_of_isDiscreteFaithful {G : Type*} [Group G] {μ ℓ : G} {ρ : G →* SL(2, ℂ)}
    (hρ : FockGoncharov.IsDiscreteFaithful
      ((QuotientGroup.mk' (Subgroup.center SL(2, ℂ))).comp ρ))
    {φ : G →* Multiplicative ℤ} (hφμ : φ μ = .ofAdd 1) (hφℓ : φ ℓ = 1) {a b : ℂ} (ha : a ≠ 0)
    (hμ : (ρ μ : Matrix (Fin 2) (Fin 2) ℂ) = -!![1, a; 0, 1])
    (hℓ : (ρ ℓ : Matrix (Fin 2) (Fin 2) ℂ) = -!![1, b; 0, 1]) : (b / a).im ≠ 0 := by
  intro him
  set t : ℝ := (b / a).re
  have hb : b = t * a := by
    rw [← div_eq_iff ha]
    exact Complex.ext rfl (by simpa using him)
  set π := QuotientGroup.mk' (Subgroup.center SL(2, ℂ))
  -- the translations by real multiples of `a`
  obtain ⟨N, hN, hc⟩ : ∃ N : Multiplicative ℝ →* SL(2, ℂ),
      (∀ s : ℝ, (N (.ofAdd s) : Matrix (Fin 2) (Fin 2) ℂ) = !![1, s * a; 0, 1]) ∧
        Continuous fun s : ℝ => N (.ofAdd s) := by
    choose f hf using fun s : Multiplicative ℝ =>
      (⟨⟨!![1, s.toAdd * a; 0, 1], by simp [det_fin_two]⟩, rfl⟩ :
        ∃ A : SL(2, ℂ), (A : Matrix (Fin 2) (Fin 2) ℂ) = !![1, s.toAdd * a; 0, 1])
    refine ⟨MonoidHom.mk' f fun s s' => Subtype.ext ((hf _).trans (Eq.trans ?_
      (congrArg₂ (· * ·) (hf s) (hf s')).symm)), fun s => hf _, ?_⟩
    · simp [add_mul, add_comm]
    · refine Continuous.subtype_mk (f := fun s : ℝ => (f (.ofAdd s)).1) ?_ fun s => (f _).2
      simp_rw [hf]
      refine continuous_matrix fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  have hneg : ∀ (g : G) (s : ℝ), (ρ g : Matrix (Fin 2) (Fin 2) ℂ) = -!![1, s * a; 0, 1] →
      π (ρ g) = π.comp N (.ofAdd s) := fun g s h => by
    have h1 : ρ g = -1 * N (.ofAdd s) := Subtype.ext (by rw [h, ← hN]; simp)
    have h2 : π (-1) = 1 :=
      (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_center_iff.2 fun g => by simp)
    rw [h1, map_mul, h2, one_mul, MonoidHom.comp_apply]
  have h1 : π.comp ρ μ = π.comp N (.ofAdd 1) := hneg μ 1 (by rw [hμ]; simp)
  have h2 : π.comp ρ ℓ = π.comp N (.ofAdd t) := hneg ℓ t (by rw [hℓ, hb])
  let H : AddSubgroup ℝ :=
    { carrier := {s | ∃ g, π.comp ρ g = π.comp N (.ofAdd s)}
      zero_mem' := ⟨1, by rw [map_one, ofAdd_zero, map_one]⟩
      add_mem' := by
        rintro s s' ⟨g, hg⟩ ⟨g', hg'⟩
        exact ⟨g * g', by rw [map_mul, hg, hg', ofAdd_add, map_mul]⟩
      neg_mem' := by
        rintro s ⟨g, hg⟩
        exact ⟨g⁻¹, by rw [map_inv, hg, ofAdd_neg, map_inv]⟩ }
  rcases H.dense_or_cyclic with hd | ⟨e, he⟩
  · have := hρ.2
    obtain ⟨U, hU, hU1⟩ := isOpen_induced_iff.1
      (isOpen_discrete ({1} : Set (π.comp ρ).range))
    have hV : IsOpen ((fun s : ℝ => π.comp N (.ofAdd s)) ⁻¹' U) :=
      hU.preimage (continuous_quotient_mk'.comp hc)
    have h0 : ((1 : (π.comp ρ).range) : SL(2, ℂ) ⧸ Subgroup.center SL(2, ℂ)) ∈ U :=
      hU1.ge (Set.mem_singleton _)
    obtain ⟨s, ⟨⟨g, hg⟩, hs⟩, hsU⟩ := (hd.sdiff_singleton 0).exists_mem_open hV
      ⟨0, by simpa using h0⟩
    have h3 : (⟨π.comp ρ g, g, rfl⟩ : (π.comp ρ).range) ∈ ({1} : Set (π.comp ρ).range) :=
      hU1.le (show π.comp ρ g ∈ U from hg ▸ hsU)
    have h4 : π (N (.ofAdd s)) = 1 := hg.symm.trans (congrArg Subtype.val h3)
    obtain ⟨r, -, hr⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1
      ((QuotientGroup.eq_one_iff (N (.ofAdd s))).1 h4)
    have h5 := congrFun (congrFun hr 0) 1
    rw [hN] at h5
    exact hs (by simpa [ha] using h5)
  · have hH1 : (1 : ℝ) ∈ H := ⟨μ, h1⟩
    have hHt : t ∈ H := ⟨ℓ, h2⟩
    rw [he] at hH1 hHt
    obtain ⟨j, hj⟩ := AddSubgroup.mem_closure_singleton.1 hH1
    obtain ⟨k, hk⟩ := AddSubgroup.mem_closure_singleton.1 hHt
    rw [zsmul_eq_mul] at hj hk
    have hjt : j • t = k • (1 : ℝ) := by
      rw [zsmul_eq_mul, zsmul_eq_mul]
      linear_combination (k : ℝ) * hj - j * hk
    have h3 : ℓ ^ j = μ ^ k := hρ.1 <| by
      rw [map_zpow, map_zpow, h1, h2, ← map_zpow (π.comp N), ← map_zpow (π.comp N), ← ofAdd_zsmul,
        ← ofAdd_zsmul, hjt]
    have h4 := congrArg φ h3
    rw [map_zpow, map_zpow, hφℓ, hφμ, _root_.one_zpow, ← ofAdd_zsmul] at h4
    have h5 : k = 0 := by simpa using h4.symm
    have h6 : t = 0 := by rw [← hk, h5, Int.cast_zero, zero_mul]
    have h7 : ℓ = 1 := hρ.1 (by rw [h2, h6, ofAdd_zero, map_one, map_one])
    rw [h7, map_one] at hℓ
    have h8 := congrFun (congrFun hℓ 0) 0
    norm_num at h8

variable {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {y : K.complement}
  {μ ℓ : FundamentalGroup K.complement y}

/-- **The shape of the cusp is not real.**  When a discrete faithful representation of the group of
a knot is deformed, the eigenvalues `l` of the longitude and `m` of the meridian leave `-1` in such
a way that `(l + 1) / (m ^ 2 - 1)` has a limit, and this is not real: it is `-1 / 2` times the ratio
of the translations by which longitude and meridian act. -/
theorem IsPeripheralPair.exists_tendsto_im_ne_zero {X : Type*} [TopologicalSpace X]
    (hp : IsPeripheralPair K μ ℓ) {ρ : X → (FundamentalGroup K.complement y →* SL(2, ℂ))}
    {x l : X → ℂ} {c : X} (hρ : ∀ γ, ContinuousAt (fun p => ρ p γ) c)
    (hd : FockGoncharov.IsDiscreteFaithful
      ((QuotientGroup.mk' (Subgroup.center SL(2, ℂ))).comp (ρ c)))
    (hμ : ρ c μ 0 0 = -1) (hℓ : ρ c ℓ 0 0 = -1)
    (h : ∀ᶠ p in 𝓝 c, (ρ p ℓ) 1 0 = 0 ∧ (ρ p μ) 1 0 = 0 ∧ (ρ p ℓ) 0 0 = l p ∧
      (ρ p μ) 0 0 ^ 2 = x p)
    (hx : ∀ᶠ p in 𝓝[≠] c, x p ≠ 1) :
    ∃ τ : ℂ, τ.im ≠ 0 ∧ Tendsto (fun p => (l p + 1) / (x p - 1)) (𝓝[≠] c) (𝓝 τ) := by
  have hdet : ∀ A : SL(2, ℂ), A 1 0 = 0 → A 0 0 * A 1 1 = 1 := fun A hA => by
    have h1 := A.det_coe
    rwa [det_fin_two, hA, mul_zero, sub_zero] at h1
  have hmat : ∀ A : SL(2, ℂ), A 1 0 = 0 → A 0 0 = -1 →
      (A : Matrix (Fin 2) (Fin 2) ℂ) = -!![1, -A 0 1; 0, 1] := fun A hA hA' => by
    have h1 := hdet A hA
    rw [hA'] at h1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hA, hA']
    linear_combination -h1
  obtain ⟨hℓ0, hμ0, -, -⟩ := h.self_of_nhds
  have ha : ρ c μ 0 1 ≠ 0 := fun h1 => by
    have h2 : ρ c μ = -1 := Subtype.ext <| by
      rw [hmat _ hμ0 hμ, h1]
      simp [one_fin_two]
    have h3 : μ = 1 := hd.1 <| by
      rw [map_one, MonoidHom.comp_apply, h2]
      exact (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_center_iff.2 fun g => by simp)
    rw [h3, map_one] at hμ
    norm_num at hμ
  obtain ⟨φ, hφ, hφ'⟩ := hp.exists_hom_int
  have him := im_ne_zero_of_isDiscreteFaithful hd hφ hφ' (neg_ne_zero.2 ha) (hmat _ hμ0 hμ)
    (hmat _ hℓ0 hℓ)
  rw [neg_div_neg_eq] at him
  have hent : ∀ γ (i j : Fin 2), Tendsto (fun p => (ρ p γ) i j) (𝓝[≠] c) (𝓝 ((ρ c γ) i j)) :=
    fun γ i j => by
      have h1 : Continuous fun A : SL(2, ℂ) => A i j :=
        (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
      exact (h1.continuousAt.comp (hρ γ)).tendsto.mono_left nhdsWithin_le_nhds
  have hne : ρ c μ 0 1 * ρ c μ 0 0 * (ρ c ℓ 0 0 - 1) ≠ 0 := by
    rw [hμ, hℓ]
    exact mul_ne_zero (mul_ne_zero ha (by norm_num)) (by norm_num)
  refine ⟨_, ?_, (((hent ℓ 0 1).mul (hent ℓ 0 0)).div (((hent μ 0 1).mul (hent μ 0 0)).mul
    ((hent ℓ 0 0).sub_const 1)) ?_).congr' ?_⟩
  · rw [hμ, hℓ]
    have e : ρ c ℓ 0 1 * -1 / (ρ c μ 0 1 * -1 * (-1 - 1)) = ((-1 / 2 : ℝ) : ℂ) *
        (ρ c ℓ 0 1 / ρ c μ 0 1) := by
      push_cast
      field_simp
      ring
    rw [e, Complex.im_ofReal_mul]
    exact mul_ne_zero (by norm_num) him
  · exact hne
  · filter_upwards [h.filter_mono nhdsWithin_le_nhds, hx,
      (((hent μ 0 1).mul (hent μ 0 0)).mul ((hent ℓ 0 0).sub_const 1)).eventually_ne hne]
      with p ⟨h1, h2, h3, h4⟩ h5 h6
    have h7 := congrArg (fun A : SL(2, ℂ) => A 0 1)
      ((commute_of_isPeripheralPair hp).map (ρ p)).eq
    have h8 := hdet _ h1
    have h9 := hdet _ h2
    simp only [Matrix.SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two] at h7
    refine (div_eq_div_iff h6 (sub_ne_zero.2 h5)).2 ?_
    rw [← h3, ← h4]
    linear_combination ρ p μ 0 0 * ρ p ℓ 0 0 * h7 - ρ p μ 0 1 * ρ p μ 0 0 * h8 +
      ρ p ℓ 0 1 * ρ p ℓ 0 0 * h9

end Knot
