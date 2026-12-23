/-
Maps near buildings with a middle disc.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Branch
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.NormalDiscs

/-!
# Maps near a branch

Maps nearer and nearer to a building with a middle disc converge to it, and the lengths of their
necks tend to infinity.  Discs that converge to the building are normalised near each of its discs
by near symmetries, which change the length a little.

## Main results

* `KnotContact.Gluing.tendstoBranch_of_hasBranch`: convergence to a building.
* `KnotContact.Gluing.hasBranchAt_add`: the change of the length.
* `KnotContact.Gluing.IsBranch.eventually_hasBranch`: discs that converge to a building have necks.
-/

open Filter Set Topology

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target Cylinders cylinderMaps)

variable {ι : Type*} {N : Phase → Phase} {ρ ε ε' σ : ℝ} {k₀ k₁ n₀ n₁ : ℕ} {k' n' : ι → ℕ}
  {D₀ : MarkedDisc k₀ n₀} {D₁ : MarkedDisc k₁ n₁} {E : ∀ i, MarkedDisc (k' i) (n' i)} {p₀ : Fin k₀}
  {p : ι → Fin k₁} {S : Subgroup ℝˣ} {u : HalfMap} {R c a₀ b₀ a₁ b₁ : ℝ} {a' b' : ι → ℝ}

/-- Maps near a building are near for larger bounds. -/
theorem HasBranchAt.mono (h : HasBranchAt N ρ D₀ D₁ E p₀ p S σ ε u R c a₀ b₀ a₁ b₁ a' b')
    (hε : 0 < ε) (hε' : ε ≤ ε') :
    HasBranchAt N ρ D₀ D₁ E p₀ p S σ ε' u R c a₀ b₀ a₁ b₁ a' b' where
  inv_lt := (inv_anti₀ hε hε').trans_lt h.inv_lt
  eq_zero := h.eq_zero
  isNormal := h.isNormal.mono hε hε'
  isNormal_middle := h.isNormal_middle.mono hε hε'
  isNormal_last i := (h.isNormal_last i).mono hε hε'
  near_middle := ⟨h.near_middle.1.trans_le (neg_le_neg (inv_anti₀ hε hε')),
    h.near_middle.2.trans_le hε'⟩
  near_last i := ⟨(h.near_last i).1.trans_le (neg_le_neg (inv_anti₀ hε hε')),
    (h.near_last i).2.trans_le hε'⟩

/-- Maps near a building are near for larger bounds, with necks of the same length. -/
theorem HasBranch.mono (h : HasBranch N ρ D₀ D₁ E p₀ p S σ ε u R) (hε : 0 < ε) (hε' : ε ≤ ε') :
    HasBranch N ρ D₀ D₁ E p₀ p S σ ε' u R := by
  obtain ⟨c, a₀, b₀, a₁, b₁, a', b', h⟩ := h
  exact ⟨c, a₀, b₀, a₁, b₁, a', b', h.mono hε hε'⟩

/-- The necks of a map near a building are long. -/
theorem HasBranch.inv_lt (h : HasBranch N ρ D₀ D₁ E p₀ p S σ ε u R) : ε⁻¹ < R := by
  obtain ⟨c, a₀, b₀, a₁, b₁, a', b', h⟩ := h
  exact h.inv_lt

/-- Maps nearer and nearer to a building converge to its discs, where they hang. -/
theorem tendsto_of_hasBranchAt {ε R c a₀ b₀ a₁ b₁ : ℕ → ℝ} {a' b' : ℕ → ι → ℝ} {u : ℕ → HalfMap}
    (hε : Tendsto ε atTop (𝓝[>] 0)) (h : ∀ m, HasBranchAt N ρ D₀ D₁ E p₀ p S σ (ε m) (u m) (R m)
      (c m) (a₀ m) (b₀ m) (a₁ m) (b₁ m) (a' m) (b' m)) : Tendsto R atTop atTop ∧
    TendstoLocallyUniformlyOn (fun m => (u m).moved (a₀ m) (b₀ m) (c m)) D₀.map atTop
      {z | 0 < z.im} ∧
    TendstoLocallyUniformlyOn (fun m => (u m).moved (a₁ m) (b₁ m) (c m + σ * R m)) D₁.map atTop
      {z | 0 < z.im} ∧
    (∀ i, TendstoLocallyUniformlyOn (fun m => (u m).moved (a' m i) (b' m i) (c m)) (E i).map atTop
      {z | 0 < z.im}) ∧
    Tendsto (fun m => a₁ m - a₀ m) atTop atBot ∧
    Tendsto (fun m => Real.exp (-a₀ m) * (b₁ m - b₀ m)) atTop (𝓝 (D₀.point p₀)) ∧
    ∀ i, Tendsto (fun m => a' m i - a₁ m) atTop atBot ∧
      Tendsto (fun m => Real.exp (-a₁ m) * (b' m i - b₁ m)) atTop (𝓝 (D₁.point (p i))) := by
  obtain ⟨hε0, hε1⟩ := tendsto_nhdsWithin_iff.1 hε
  have hinv : Tendsto (fun m => (ε m)⁻¹) atTop atTop := tendsto_inv_nhdsGT_zero.comp hε
  have hbot : Tendsto (fun m => -(ε m)⁻¹) atTop atBot := tendsto_neg_atTop_atBot.comp hinv
  have hpt {f : ℕ → ℝ} {x : ℝ} (hf : ∀ m, |f m - x| < ε m) : Tendsto f atTop (𝓝 x) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun m => (hf m).le) hε0)
  exact ⟨tendsto_atTop_mono (fun m => (h m).inv_lt.le) hinv,
    MarkedDisc.tendstoLocallyUniformlyOn hε fun m => (h m).isNormal,
    MarkedDisc.tendstoLocallyUniformlyOn hε fun m => (h m).isNormal_middle,
    fun i => MarkedDisc.tendstoLocallyUniformlyOn hε fun m => (h m).isNormal_last i,
    tendsto_atBot_mono (fun m => (h m).near_middle.1.le) hbot, hpt fun m => (h m).near_middle.2,
    fun i => ⟨tendsto_atBot_mono (fun m => ((h m).near_last i).1.le) hbot,
      hpt fun m => ((h m).near_last i).2⟩⟩

/-- Maps nearer and nearer to a building converge to it. -/
theorem tendstoBranch_of_hasBranch {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝[>] 0)) {u : ℕ → HalfMap}
    {R : ℕ → ℝ} (h : ∀ m, HasBranch N ρ D₀ D₁ E p₀ p S σ (ε m) (u m) (R m)) :
    TendstoBranch D₀ D₁ E p₀ p S σ u := by
  choose c a₀ b₀ a₁ b₁ a' b' h using h
  obtain ⟨h1, h2⟩ := tendsto_of_hasBranchAt hε h
  exact ⟨R, c, a₀, b₀, a₁, b₁, a', b', h1, fun h0 m => (h m).eq_zero h0, h2⟩

/-- The place of a disc after symmetries of this disc and of the one where it hangs. -/
theorem exp_mul_sub_add (a₀ b₀ a₁ b₁ α₀ β₀ β₁ : ℝ) :
    Real.exp (-(a₀ + α₀)) * ((Real.exp a₁ * β₁ + b₁) - (Real.exp a₀ * β₀ + b₀)) =
      Real.exp (-α₀) * (Real.exp (a₁ - a₀) * β₁ + Real.exp (-a₀) * (b₁ - b₀) - β₀) := by
  rw [neg_add, Real.exp_add, Real.exp_sub, Real.exp_neg a₀]
  field_simp
  ring

/-- Symmetries near each of the discs of a building change the length of the necks. -/
theorem hasBranchAt_add {α₀ β₀ χ₀ α₁ β₁ χ₁ : ℝ} {α' β' : ι → ℝ} (hσ : σ * σ = 1)
    (h₀ : S = ⊥ → c + χ₀ = 0) (hR : ε⁻¹ < R + σ * (χ₁ - χ₀))
    (hD₀ : D₀.IsNormal N ρ ε (u.moved (a₀ + α₀) (Real.exp a₀ * β₀ + b₀) (c + χ₀)))
    (hD₁ : D₁.IsNormal N ρ ε (u.moved (a₁ + α₁) (Real.exp a₁ * β₁ + b₁) (c + σ * R + χ₁)))
    (hE : ∀ i, (E i).IsNormal N ρ ε
      (u.moved (a' i + α' i) (Real.exp (a' i) * β' i + b' i) (c + χ₀)))
    (h₁ : (a₁ + α₁) - (a₀ + α₀) < -ε⁻¹ ∧ |Real.exp (-α₀) * (Real.exp (a₁ - a₀) * β₁ +
      Real.exp (-a₀) * (b₁ - b₀) - β₀) - D₀.point p₀| < ε)
    (h' : ∀ i, (a' i + α' i) - (a₁ + α₁) < -ε⁻¹ ∧ |Real.exp (-α₁) * (Real.exp (a' i - a₁) * β' i +
      Real.exp (-a₁) * (b' i - b₁) - β₁) - D₁.point (p i)| < ε) :
    HasBranchAt N ρ D₀ D₁ E p₀ p S σ ε u (R + σ * (χ₁ - χ₀)) (c + χ₀) (a₀ + α₀)
      (Real.exp a₀ * β₀ + b₀) (a₁ + α₁) (Real.exp a₁ * β₁ + b₁) (fun i => a' i + α' i)
      fun i => Real.exp (a' i) * β' i + b' i where
  inv_lt := hR
  eq_zero := h₀
  isNormal := hD₀
  isNormal_middle := by
    convert hD₁ using 2
    linear_combination (χ₁ - χ₀) * hσ
  isNormal_last := hE
  near_middle := by rwa [exp_mul_sub_add]
  near_last i := by
    rw [exp_mul_sub_add]
    exact h' i

/-- Places of discs after small symmetries, when the discs get small. -/
theorem eventually_near {X : Type*} {l : Filter X} {a₀ a₁ α₀ β₀ α₁ β₁ x : X → ℝ} {x₀ : ℝ}
    (hε : 0 < ε) (ha : Tendsto (fun m => a₁ m - a₀ m) l atBot) (hx : Tendsto x l (𝓝 x₀))
    (hα₀ : Tendsto α₀ l (𝓝 0)) (hβ₀ : Tendsto β₀ l (𝓝 0)) (hα₁ : Tendsto α₁ l (𝓝 0))
    (hβ₁ : Tendsto β₁ l (𝓝 0)) : ∀ᶠ m in l, (a₁ m + α₁ m) - (a₀ m + α₀ m) < -ε⁻¹ ∧
      |Real.exp (-α₀ m) * (Real.exp (a₁ m - a₀ m) * β₁ m + x m - β₀ m) - x₀| < ε := by
  refine .and ?_ ?_
  · have h1 : Tendsto (fun m => (a₁ m - a₀ m) + (α₁ m - α₀ m)) l atBot :=
      ha.atBot_add (hα₁.sub hα₀)
    filter_upwards [h1.eventually_lt_atBot (-ε⁻¹)] with m hm
    linarith
  · have h1 := ((Real.continuous_exp.tendsto _).comp hα₀.neg).mul
      ((((Real.tendsto_exp_atBot.comp ha).mul hβ₁).add hx).sub hβ₀)
    simp only [neg_zero, Real.exp_zero, mul_zero, zero_add, sub_zero, one_mul] at h1
    exact Metric.tendsto_nhds.1 h1 ε hε

/-- Places of discs after small symmetries. -/
theorem eventually_near_of_lt {X : Type*} {l : Filter X} {α₀ β₀ α₁ β₁ : X → ℝ} {x₀ : ℝ}
    (h : a₁ - a₀ < -ε⁻¹ ∧ |Real.exp (-a₀) * (b₁ - b₀) - x₀| < ε) (hα₀ : Tendsto α₀ l (𝓝 0))
    (hβ₀ : Tendsto β₀ l (𝓝 0)) (hα₁ : Tendsto α₁ l (𝓝 0)) (hβ₁ : Tendsto β₁ l (𝓝 0)) :
    ∀ᶠ t in l, (a₁ + α₁ t) - (a₀ + α₀ t) < -ε⁻¹ ∧ |Real.exp (-α₀ t) * (Real.exp (a₁ - a₀) * β₁ t +
      Real.exp (-a₀) * (b₁ - b₀) - β₀ t) - x₀| < ε := by
  refine .and ?_ ?_
  · have h1 := (hα₁.const_add a₁).sub (hα₀.const_add a₀)
    rw [add_zero, add_zero] at h1
    exact h1.eventually_lt_const h.1
  · have h1 := ((((Real.continuous_exp.tendsto _).comp hα₀.neg).mul
      (((hβ₁.const_mul (Real.exp (a₁ - a₀))).add_const (Real.exp (-a₀) * (b₁ - b₀))).sub
        hβ₀)).sub_const x₀).abs
    simp only [neg_zero, Real.exp_zero, mul_zero, zero_add, sub_zero, one_mul] at h1
    exact h1.eventually_lt_const h.2

variable {𝒯 : Set Target} {L : Set Phase} {B δ : ℝ} {ν : Type*} {V : Cylinders ν} {x : ν}
  {e₀ : Fin k₀ → ν} {e₁ : Fin k₁ → ν} {e' : ∀ i, Fin (k' i) → ν} {T : Target} {K : ℕ}
  {e : Fin K → ν}

/-- **Discs that converge to a building have necks**: they are normalised by near symmetries. -/
theorem IsBranch.eventually_hasBranch [Finite ι]
    (h : IsBranch 𝒯 L B V N D₀ D₁ E p₀ p x e₀ e₁ e' σ T) (hG : IsGluingSetting 𝒯 L B V N δ)
    (hD₀ : D₀.IsSlice N S) (hD₁ : D₁.IsSlice N (Units.posSubgroup ℝ))
    (hE : ∀ i, (E i).IsSlice N S) (hS : S = ⊥ ∨ IsEmpty ι) {v : ℕ → HalfMap}
    (hv : ∀ m, v m ∈ cylinderMaps T L B V x e) (hlim : TendstoBranch D₀ D₁ E p₀ p S σ v)
    (hρ : 0 < ρ) (hε : 0 < ε) : ∀ᶠ m in atTop, ∃ R, HasBranch N ρ D₀ D₁ E p₀ p S σ ε (v m) R := by
  have hV := hG.toIsSetting
  have hN := hG.isRetraction
  obtain ⟨hT, hT₀, hT₁, hTE⟩ := h.mem
  obtain ⟨hr₀, hr₁, hrE⟩ := h.isRegular
  have hσ : σ * σ = 1 := by rcases h.sign with rfl | rfl <;> norm_num
  obtain ⟨R, c, a₀, b₀, a₁, b₁, a', b', hR, hc, hl₀, hl₁, hl, hm, hm', hlast⟩ := hlim
  obtain ⟨α₀, β₀, χ₀, hα₀, hβ₀, hχ₀, hS₀, hn₀⟩ :=
    hD₀.exists_isNormal_moved hV hN hr₀.1 hT₀ h.isEndDisc hT hv hl₀
  obtain ⟨α₁, β₁, χ₁, hα₁, hβ₁, hχ₁, -, hn₁⟩ :=
    hD₁.exists_isNormal_moved hV hN hr₁.1 hT₁ h.isEndDisc_middle hT hv hl₁
  choose α' β' χ' hα' hβ' hχ' hS' hn' using fun i =>
    (hE i).exists_isNormal_moved hV hN (hrE i).1 (hTE i) (h.isEndDisc_last i) hT hv (hl i)
  have h1 : Tendsto (fun m => R m + σ * (χ₁ m - χ₀ m)) atTop atTop :=
    hR.atTop_add ((hχ₁.sub hχ₀).const_mul σ)
  filter_upwards [hn₀ ρ hρ ε hε, hn₁ ρ hρ ε hε, eventually_all.2 fun i => hn' i ρ hρ ε hε,
    h1.eventually_gt_atTop ε⁻¹, eventually_near hε hm hm' hα₀ hβ₀ hα₁ hβ₁, eventually_all.2 fun i =>
      eventually_near hε (hlast i).1 (hlast i).2 hα₁ hβ₁ (hα' i) (hβ' i)]
    with m h2 h3 h4 h5 h6 h7
  refine ⟨_, _, _, _, _, _, _, _, hasBranchAt_add hσ (fun h0 => ?_) h5 h2 h3 (fun i => ?_) h6 h7⟩
  · rw [hc h0, hS₀ h0, add_zero]
  · rcases hS with h0 | h0
    · rw [hS₀ h0, ← hS' i h0 m]
      exact h4 i
    · exact h0.elim i

end KnotContact.Gluing

end
