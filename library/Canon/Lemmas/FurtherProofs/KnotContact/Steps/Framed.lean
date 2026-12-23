/-
Small changes of the structure: exactly one curve is near a map that is nearly holomorphic.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.EndWeight
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Family
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Pairs
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.FramedMaps

/-!
# Small changes of the structure

A map of the half plane whose linearised equation is invertible keeps this property under small
changes of the almost complex structure and of the map.  If the changed map is nearly holomorphic,
exactly one holomorphic curve is near it.

## Main results

* `KnotContact.Gluing.eventually_exists_curve`,
  `KnotContact.Gluing.eventually_exists_curve_of_scaled`: there is a near curve.
* `KnotContact.Gluing.exists_eventually_eq`, `KnotContact.Gluing.exists_eventually_eq_of_scaled`:
  there is only one.
-/

open MeasureTheory Set Filter Topology Bornology
open scoped ContDiff ENNReal

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target IsFamily IsLagrangianCone IsCurve TendstoTarget relDist)
open ScaledHalfPlane (IsMarking IsWeight area scale)

variable {𝒯 : Set Target} {L : Set Phase} {N : Phase → Phase} {U : Type} [Fintype U] [DecidableEq U]
  {T : ℕ → Target} {T₀ : Target} {X : Finset ℂ} {Z : Finset ℝ} {u₀ : ℂ → Phase} {u : ℕ → ℂ → Phase}
  {m : Motion U} {k : ℕ} {C M δ : ℝ}

/-- The pair of a section and of a motion near the maps `u n`, with its size. -/
theorem exists_eventually_isNearby (hδ : 0 < δ) (h𝒯 : IsFamily 𝒯) (hL : IsLagrangianCone L)
    (hN : IsRetraction L N) (hT : ∀ n, T n ∈ 𝒯) (hT₀ : T₀ ∈ 𝒯)
    (hlim : ∀ s : ℕ → ℝ, (∀ n, 0 < s n) → TendstoTarget (fun n => (T n).scale (s n)) T₀)
    (hm : m.IsMotion Z) (hXZ : ∀ a : ℝ, (a : ℂ) ∈ X → a ∈ Z) (hu₀ : IsBoundedMap L X C u₀)
    (hadm : (linearised N T₀.acs X (endWeight X δ δ) u₀ m Fin.elim0).IsAdmissible k C)
    (hinv : (linearised N T₀.acs X (endWeight X δ δ) u₀ m Fin.elim0).IsInvertible M)
    (hu : ∀ n, ContDiffOn ℝ ∞ (u n) (upperHalf \ X))
    (huL : ∀ n, ∀ s : ℝ, (s : ℂ) ∉ X → u n s ∈ L)
    (hlim' : ∀ η > 0, ∀ᶠ n in atTop, ∀ z ∈ upperHalf \ X, ∃ s : ℝ, 0 < s ∧
      jetDist (scale X z) (fun y => scaleFibre s (u₀ y)) (u n) z ≤ η)
    (hdef : Tendsto (fun n => eLpNorm (defect N (T n).acs X (u n)) 4 (area X (endWeight X δ δ)))
      atTop (𝓝 0)) :
    ∃ C' M' ρ : ℝ, 0 < ρ ∧ ∀ᶠ n in atTop, IsBoundedMap L X C' (u n) ∧
      IsWeight X C' (endWeight X δ δ) ∧ ∃ (v : ℂ → Vec) (q : U → ℝ),
        IsNearby N (T n).acs X (endWeight X δ δ) (u n) m ρ v q ∧
        (∀ v' q', IsNearby N (T n).acs X (endWeight X δ δ) (u n) m ρ v' q' →
          EqOn v' v (upperHalf \ X) ∧ q' = q) ∧
        ∀ ε, 0 ≤ ε → eLpNorm (defect N (T n).acs X (u n)) 4 (area X (endWeight X δ δ)) ≤
            ENNReal.ofReal ε →
          (∀ z ∈ upperHalf \ X, ‖v z‖ ≤ M' * ε) ∧ ∀ z, ‖m.part z q‖ ≤ M' * ε := by
  have hX : IsMarking X := hadm.isMarking
  have hw : IsWeight X C (endWeight X δ δ) := hadm.isWeight
  obtain ⟨κ, hκ, hκw⟩ := exists_le_endWeight hX.1 hδ.le
  obtain ⟨C₁, M₁, h1⟩ := exists_eventually_isInvertible_of_scaled h𝒯 hL hN hT hT₀ hlim hm hXZ hu₀
    hadm hinv hu huL hlim'
  obtain ⟨K, hK, -, h0⟩ := hm.support
  obtain ⟨C₂, hC₂⟩ := hm.continuous_part.bounded_above_of_compact_support
    (HasCompactSupport.intro hK fun z hz => h0 z hz)
  let S : ℝ := ∑ j, (eLpNorm (fun z => m.part z (Pi.single j 1)) 4
    (area X (endWeight X δ δ))).toReal
  set C' := max C₁ (max C₂ S)
  obtain ⟨ρ, hρ, s, hs, M', h2⟩ := exists_family (U := U) (Q := Fin 0) h𝒯 hL hN k hκ C' M₁
  refine ⟨C', M', ρ, hρ, ?_⟩
  filter_upwards [h1, hdef.eventually_le_const (ENNReal.ofReal_pos.2 hs)] with n hn hn'
  obtain ⟨h3, h4, h5⟩ := hn
  have h4' := h4.mono le_rfl (le_max_left C₁ (max C₂ S))
  have h3' : IsBoundedMap L X C' (u n) := ⟨h3.contDiffOn, h3.fibre_ne_zero,
    fun z hz => (h3.norm_le z hz).trans (le_max_left _ _),
    fun z hz => (h3.gradient_le z hz).trans (le_max_left _ _), h3.boundary⟩
  obtain ⟨v, q, h6, -⟩ := h2 (T n) (hT n) X Z (endWeight X δ δ) (u n) m Fin.elim0 h4' h5 h3'
    hκw hm hXZ (fun z => (hC₂ z).trans ((le_max_left _ _).trans (le_max_right _ _))) (fun j => by
      rw [← ENNReal.ofReal_toReal (hm.memLp_part hXZ hX hw (Pi.single j 1)).2.ne]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ ((le_max_right C₂ S).trans (le_max_right C₁ _)))
      exact Finset.single_le_sum (f := fun j => (eLpNorm (fun z => m.part z (Pi.single j 1)) 4
        (area X (endWeight X δ δ))).toReal) (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ j))
    hn'
  obtain ⟨h7, -, h8, h9⟩ := h6 0 (norm_zero.trans_le hs.le)
  exact ⟨h3', h4'.isWeight, v 0, q 0, h7, fun v' q' h => h8 v' q' h fun i => i.elim0,
    fun ε hε h => h9 ε (norm_zero.trans_le hε) h⟩

/-- **There is a near curve**, if the maps `u n` tend to `u₀` up to the scalings of the covectors
and are nearly holomorphic for `T n`. -/
theorem eventually_exists_curve_of_scaled (hδ : 0 < δ) (h𝒯 : IsFamily 𝒯) (hL : IsLagrangianCone L)
    (hN : IsRetraction L N) (hT : ∀ n, T n ∈ 𝒯) (hT₀ : T₀ ∈ 𝒯)
    (hlim : ∀ s : ℕ → ℝ, (∀ n, 0 < s n) → TendstoTarget (fun n => (T n).scale (s n)) T₀)
    (hm : m.IsMotion Z) (hXZ : ∀ a : ℝ, (a : ℂ) ∈ X → a ∈ Z) (hu₀ : IsBoundedMap L X C u₀)
    (hadm : (linearised N T₀.acs X (endWeight X δ δ) u₀ m Fin.elim0).IsAdmissible k C)
    (hinv : (linearised N T₀.acs X (endWeight X δ δ) u₀ m Fin.elim0).IsInvertible M)
    (hu : ∀ n, ContDiffOn ℝ ∞ (u n) (upperHalf \ X))
    (huL : ∀ n, ∀ s : ℝ, (s : ℂ) ∉ X → u n s ∈ L)
    (hlim' : ∀ η > 0, ∀ᶠ n in atTop, ∀ z ∈ upperHalf \ X, ∃ s : ℝ, 0 < s ∧
      jetDist (scale X z) (fun y => scaleFibre s (u₀ y)) (u n) z ≤ η)
    (hdef : Tendsto (fun n => eLpNorm (defect N (T n).acs X (u n)) 4 (area X (endWeight X δ δ)))
      atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∃ (u' : ℂ → Phase) (q : U → ℝ),
      IsCurve (T n).acs L upperHalf {z | ∀ a : ℝ, (a : ℂ) ∈ X → z ≠ m.map q a} u' ∧
      (∀ z, ‖m.part z q‖ ≤ η) ∧ (∀ z ∈ upperHalf \ X, relDist (u' (m.map q z)) (u n z) ≤ η) ∧
      (∀ a : ℝ, (a : ℂ) ∈ X → Tendsto (fun z => relDist (u' (m.map q z)) (u n z))
        (𝓝[upperHalf \ X] (a : ℂ)) (𝓝 0)) ∧
      Tendsto (fun z => relDist (u' (m.map q z)) (u n z)) (cobounded ℂ ⊓ 𝓟 upperHalf) (𝓝 0) := by
  have hX : IsMarking X := hadm.isMarking
  obtain ⟨κ, hκ, hκw⟩ := exists_le_endWeight hX.1 hδ.le
  obtain ⟨C', M', ρ, hρ, h⟩ := exists_eventually_isNearby hδ h𝒯 hL hN hT hT₀ hlim hm hXZ hu₀ hadm
    hinv hu huL hlim' hdef
  obtain ⟨ρ₁, hρ₁, h1⟩ := exists_isCurve_of_isNearby h𝒯 hL hN C' hκ
  obtain ⟨r, hr, K, hK, h2⟩ := hN.exists_chart h𝒯 hL C'
  have hK0 : 0 < K := one_pos.trans_le hK
  set ε := min (min ρ₁ r) (η / K) / (|M'| + 1) with hε
  have hε0 : 0 < ε := by positivity
  have hMε : M' * ε ≤ min (min ρ₁ r) (η / K) := by
    refine (mul_le_mul_of_nonneg_right ((le_abs_self M').trans (lt_add_one _).le)
      hε0.le).trans_eq ?_
    exact mul_div_cancel₀ _ (by positivity)
  filter_upwards [h, hdef.eventually_le_const (ENNReal.ofReal_pos.2 hε0)] with n hn hn'
  obtain ⟨hb, hw, v, q, h3, -, h4⟩ := hn
  obtain ⟨h5, h6⟩ := h4 ε hε0.le hn'
  have h7 : IsNearby N (T n).acs X (endWeight X δ δ) (u n) m ρ₁ v q := { h3 with
    norm_le := fun z hz => (h5 z hz).trans (hMε.trans ((min_le_left _ _).trans (min_le_left _ _)))
    norm_part_le := fun z => (h6 z).trans (hMε.trans ((min_le_left _ _).trans (min_le_left _ _))) }
  obtain ⟨u', h8, h9, h10, h11⟩ := h1 (T n) (hT n) X Z _ (u n) m v q hX hw hκw
    hb hm h7
  refine ⟨u', q, h9, fun z => (h6 z).trans (hMε.trans ((min_le_right _ _).trans
    (div_le_self hη.le hK))), fun z hz => ?_, h10, h11⟩
  have h12 := ((h2 (T n) (hT n) (u n z) (hb.fibre_ne_zero z hz) (hb.norm_le z hz)).2.1 (v z) 0
    ((h5 z hz).trans (hMε.trans ((min_le_left _ _).trans (min_le_right _ _))))
    (norm_zero.trans_le hr.le)).2
  rw [nearby_zero, sub_zero, ← h8 z hz] at h12
  refine h12.trans ((mul_le_mul_of_nonneg_left ((h5 z hz).trans (hMε.trans (min_le_right _ _)))
    hK0.le).trans_eq ?_)
  exact mul_div_cancel₀ η hK0.ne'

/-- **There is a near curve**, if the maps `u n` are nearly holomorphic for `T n`. -/
theorem eventually_exists_curve (hδ : 0 < δ) (h𝒯 : IsFamily 𝒯) (hL : IsLagrangianCone L)
    (hN : IsRetraction L N) (hT : ∀ n, T n ∈ 𝒯) (hT₀ : T₀ ∈ 𝒯)
    (hlim : ∀ s : ℕ → ℝ, (∀ n, 0 < s n) → TendstoTarget (fun n => (T n).scale (s n)) T₀)
    (hm : m.IsMotion Z) (hXZ : ∀ a : ℝ, (a : ℂ) ∈ X → a ∈ Z) (hu₀ : IsBoundedMap L X C u₀)
    (hadm : (linearised N T₀.acs X (endWeight X δ δ) u₀ m Fin.elim0).IsAdmissible k C)
    (hinv : (linearised N T₀.acs X (endWeight X δ δ) u₀ m Fin.elim0).IsInvertible M)
    (hu : ∀ n, ContDiffOn ℝ ∞ (u n) (upperHalf \ X))
    (huL : ∀ n, ∀ s : ℝ, (s : ℂ) ∉ X → u n s ∈ L)
    (hlim' : ∀ η > 0, ∀ᶠ n in atTop, ∀ z ∈ upperHalf \ X, jetDist (scale X z) u₀ (u n) z ≤ η)
    (hdef : Tendsto (fun n => eLpNorm (defect N (T n).acs X (u n)) 4 (area X (endWeight X δ δ)))
      atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∃ (u' : ℂ → Phase) (q : U → ℝ),
      IsCurve (T n).acs L upperHalf {z | ∀ a : ℝ, (a : ℂ) ∈ X → z ≠ m.map q a} u' ∧
      (∀ z, ‖m.part z q‖ ≤ η) ∧ (∀ z ∈ upperHalf \ X, relDist (u' (m.map q z)) (u n z) ≤ η) ∧
      (∀ a : ℝ, (a : ℂ) ∈ X → Tendsto (fun z => relDist (u' (m.map q z)) (u n z))
        (𝓝[upperHalf \ X] (a : ℂ)) (𝓝 0)) ∧
      Tendsto (fun z => relDist (u' (m.map q z)) (u n z)) (cobounded ℂ ⊓ 𝓟 upperHalf) (𝓝 0) :=
  eventually_exists_curve_of_scaled hδ h𝒯 hL hN hT hT₀ hlim hm hXZ hu₀ hadm hinv hu huL
    (fun _ => eventually_exists_jetDist_le hlim') hdef hη

/-- **There is only one near curve**, if the maps `u n` tend to `u₀` up to scalings. -/
theorem exists_eventually_eq_of_scaled (hδ : 0 < δ) (h𝒯 : IsFamily 𝒯) (hL : IsLagrangianCone L)
    (hN : IsRetraction L N) (hT : ∀ n, T n ∈ 𝒯) (hT₀ : T₀ ∈ 𝒯)
    (hlim : ∀ s : ℕ → ℝ, (∀ n, 0 < s n) → TendstoTarget (fun n => (T n).scale (s n)) T₀)
    (hm : m.IsMotion Z) (hXZ : ∀ a : ℝ, (a : ℂ) ∈ X → a ∈ Z) (hu₀ : IsBoundedMap L X C u₀)
    (hadm : (linearised N T₀.acs X (endWeight X δ δ) u₀ m Fin.elim0).IsAdmissible k C)
    (hinv : (linearised N T₀.acs X (endWeight X δ δ) u₀ m Fin.elim0).IsInvertible M)
    (hu : ∀ n, ContDiffOn ℝ ∞ (u n) (upperHalf \ X))
    (huL : ∀ n, ∀ s : ℝ, (s : ℂ) ∉ X → u n s ∈ L)
    (hlim' : ∀ η > 0, ∀ᶠ n in atTop, ∀ z ∈ upperHalf \ X, ∃ s : ℝ, 0 < s ∧
      jetDist (scale X z) (fun y => scaleFibre s (u₀ y)) (u n) z ≤ η)
    (hdef : Tendsto (fun n => eLpNorm (defect N (T n).acs X (u n)) 4 (area X (endWeight X δ δ)))
      atTop (𝓝 0)) :
    ∃ η > 0, ∀ᶠ n in atTop, ∀ (u' u'' : ℂ → Phase) (q q' : U → ℝ),
      IsNearCurve L (T n).acs X (u n) m δ η u' q → IsNearCurve L (T n).acs X (u n) m δ η u'' q' →
        q = q' ∧ ∀ z ∈ upperHalf, (∀ a : ℝ, (a : ℂ) ∈ X → z ≠ m.map q a) → u' z = u'' z := by
  have hX : IsMarking X := hadm.isMarking
  obtain ⟨C', M', ρ, hρ, h⟩ := exists_eventually_isNearby hδ h𝒯 hL hN hT hT₀ hlim hm hXZ hu₀ hadm
    hinv hu huL hlim' hdef
  obtain ⟨η, hη, h1⟩ := exists_isNearby h𝒯 hL hN C' hρ
  refine ⟨min η (1 / 4), by positivity, ?_⟩
  filter_upwards [h] with n hn u' u'' q q' h2 h3
  obtain ⟨hb, hw, v, p, -, h4, -⟩ := hn
  have key {u' : ℂ → Phase} {q : U → ℝ}
      (h : IsNearCurve L (T n).acs X (u n) m δ (min η (1 / 4)) u' q) :
      q = p ∧ ∀ z ∈ upperHalf \ X, u' (m.map q z) = nearby N (T n).acs (u n z) (v z) := by
    obtain ⟨v', h5, h6⟩ := h1 (T n) (hT n) X Z δ (u n) u' m q hX hb hm
      (fun z => (h.norm_part_le z).trans (min_le_left _ _)) h.isCurve
      (fun z hz => (h.relDist_le z hz).trans (min_le_left _ _)) h.isBigO h.isBigO_top
    obtain ⟨h7, h8⟩ := h4 v' q h5
    exact ⟨h8, fun z hz => by rw [← h7 hz, h6 z hz]⟩
  obtain ⟨rfl, h5⟩ := key h2
  obtain ⟨rfl, h6⟩ := key h3
  refine ⟨rfl, fun z hz hza => ?_⟩
  obtain ⟨y, hy, rfl⟩ := (hm.bijOn q' fun z =>
    (h2.norm_part_le z).trans (min_le_right _ _)).surjOn hz
  have hyX : y ∉ X := fun hyX => by
    have h7 : (y.re : ℂ) = y := Complex.ext rfl (le_antisymm hy (hX.2 y hyX))
    exact hza y.re (h7.symm ▸ hyX) (by rw [h7])
  rw [h5 y ⟨hy, hyX⟩, h6 y ⟨hy, hyX⟩]

/-- **There is only one near curve.** -/
theorem exists_eventually_eq (hδ : 0 < δ) (h𝒯 : IsFamily 𝒯) (hL : IsLagrangianCone L)
    (hN : IsRetraction L N) (hT : ∀ n, T n ∈ 𝒯) (hT₀ : T₀ ∈ 𝒯)
    (hlim : ∀ s : ℕ → ℝ, (∀ n, 0 < s n) → TendstoTarget (fun n => (T n).scale (s n)) T₀)
    (hm : m.IsMotion Z) (hXZ : ∀ a : ℝ, (a : ℂ) ∈ X → a ∈ Z) (hu₀ : IsBoundedMap L X C u₀)
    (hadm : (linearised N T₀.acs X (endWeight X δ δ) u₀ m Fin.elim0).IsAdmissible k C)
    (hinv : (linearised N T₀.acs X (endWeight X δ δ) u₀ m Fin.elim0).IsInvertible M)
    (hu : ∀ n, ContDiffOn ℝ ∞ (u n) (upperHalf \ X))
    (huL : ∀ n, ∀ s : ℝ, (s : ℂ) ∉ X → u n s ∈ L)
    (hlim' : ∀ η > 0, ∀ᶠ n in atTop, ∀ z ∈ upperHalf \ X, jetDist (scale X z) u₀ (u n) z ≤ η)
    (hdef : Tendsto (fun n => eLpNorm (defect N (T n).acs X (u n)) 4 (area X (endWeight X δ δ)))
      atTop (𝓝 0)) :
    ∃ η > 0, ∀ᶠ n in atTop, ∀ (u' u'' : ℂ → Phase) (q q' : U → ℝ),
      IsNearCurve L (T n).acs X (u n) m δ η u' q → IsNearCurve L (T n).acs X (u n) m δ η u'' q' →
        q = q' ∧ ∀ z ∈ upperHalf, (∀ a : ℝ, (a : ℂ) ∈ X → z ≠ m.map q a) → u' z = u'' z :=
  exists_eventually_eq_of_scaled hδ h𝒯 hL hN hT hT₀ hlim hm hXZ hu₀ hadm hinv hu huL
    (fun _ => eventually_exists_jetDist_le hlim') hdef

end KnotContact.Gluing

end
