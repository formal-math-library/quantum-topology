/-
Three maps of the half plane in a chain are joined to one.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.ScaledTargets
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.FramedGlue.Near
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Preglue

/-!
# Pregluing of chains

Pieces are put into a middle one, and this into an outer one.  If all are holomorphic, the map that
arises is holomorphic off the necks, and its defect is small.

## Main results

* `KnotContact.Gluing.exists_isJoined_chain`: the joined map and the rate of its defect.
-/

open Filter MeasureTheory Set Topology
open scoped ContDiff

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target IsFamily IsLagrangianCone relDist)
open ScaledHalfPlane (area mapsTo_affine mul_sub_div_add scale scale_nonneg)

variable {𝒯 : Set Target} {L : Set Phase} {N : Phase → Phase} {ι : Type*} [Fintype ι]

/-- Points beyond the inner half of a neck. -/
private theorem exp_neg_mul_lt {Λ s t : ℝ} (hΛ : 1 < Λ) (hs : 0 < s) (h : s ≤ Real.exp 1 * t) :
    Real.exp (-Λ) * s < t := by
  have h1 : Real.exp (-Λ) * Real.exp 1 < 1 := by
    rw [← Real.exp_add]
    exact Real.exp_lt_one_iff.2 (by linarith)
  have h2 : 0 < t := pos_of_mul_pos_right (hs.trans_le h) (Real.exp_pos 1).le
  calc Real.exp (-Λ) * s ≤ Real.exp (-Λ) * (Real.exp 1 * t) := by gcongr
    _ = Real.exp (-Λ) * Real.exp 1 * t := (mul_assoc _ _ _).symm
    _ < t := (mul_lt_iff_lt_one_left h2).2 h1

section
variable {X : Finset ℂ} {Y : ι → Finset ℂ} {x lam c τ : ι → ℝ} {n : ℕ} {C r Λ : ℝ} {D : ℂ → Phase}
  {E : ι → ℂ → Phase} {u : ℂ → Phase} {z : ℂ}

private theorem mem_inner {i : ι} (hl : 0 < lam i)
    (hz : z ∈ upperHalf \ gluedMarks X Y x lam) : (z - x i) / lam i ∈ upperHalf \ Y i :=
  ⟨mapsTo_affine hl (x i) hz.1, fun h => hz.2 (mem_gluedMarks.2 (.inr ⟨i, _, h,
    (mul_sub_div_add hl _ _).symm⟩))⟩

private theorem mem_outer (hn : IsMarkNest X Y x lam n C r)
    (hz : z ∈ upperHalf \ gluedMarks X Y x lam) (hS : ∀ i, √(lam i) ≤ Real.exp 1 * ‖z - x i‖) :
    z ∈ upperHalf \ X :=
  ⟨hz.1, fun h1 => hz.2 (mem_gluedMarks.2 (.inl ⟨h1, fun i h2 => by
    have h3 := hS i
    rw [h2, sub_self, norm_zero, mul_zero] at h3
    exact h3.not_gt (Real.sqrt_pos.2 (hn.pos i))⟩))⟩

/-- The values of a joined map are bounded. -/
private theorem IsJoined.bounds (h : IsJoined L D E x lam c τ |C| r Λ u)
    (hn : IsMarkNest X Y x lam n C r) (hΛ : 1 < Λ) (hc : ∀ i, 0 < c i) (hτ : ∀ i, τ i ≤ 1 / 2)
    (hD : IsBoundedMap L X C D) (hE : ∀ i, IsBoundedMap L (Y i) C (E i))
    (hz : z ∈ upperHalf \ gluedMarks X Y x lam) : (u z).2 ≠ 0 ∧ ‖(u z).1‖ ≤ C + 1 := by
  by_cases hS : ∀ i, √(lam i) ≤ Real.exp 1 * ‖z - x i‖
  · have hzX := mem_outer hn hz hS
    have h1 : jetDist (scale X z) D u z ≤ 1 / 2 := by
      obtain h2 | ⟨i, -, h2⟩ := h.jetDist_outer_le hn hz.1 hzX.2 fun i =>
        exp_neg_mul_lt hΛ (Real.sqrt_pos.2 (hn.pos i)) (hS i)
      · exact h2.le.trans (by norm_num)
      · exact h2.trans (hτ i)
    obtain ⟨h2, h3, -⟩ := bounds_of_jetDist (scale_nonneg X z) (hD.fibre_ne_zero z hzX)
      (hD.norm_le z hzX) (hD.gradient_le z hzX) h1 le_rfl
    exact ⟨h2, h3⟩
  · push Not at hS
    obtain ⟨i, hi⟩ := hS
    have hζ := mem_inner (hn.pos i) hz
    rw [h.eq_inner i z hi.le]
    exact ⟨smul_ne_zero (hc i).ne' ((hE i).fibre_ne_zero _ hζ),
      ((hE i).norm_le _ hζ).trans (lt_add_one C).le⟩

omit [Fintype ι] in
theorem IsJoined.mono {R : ℝ} {τ' : ι → ℝ} (h : IsJoined L D E x lam c τ R r Λ u)
    (hτ : ∀ i, τ i ≤ τ' i) : IsJoined L D E x lam c τ' R r Λ u :=
  { h with
    outer := fun i z hz h1 h2 => (h.outer i z hz h1 h2).trans (hτ i)
    inner := fun i z hz h1 => (h.inner i z hz h1).trans (hτ i) }

end

private theorem area_endWeight_le (X : Finset ℂ) {δ : ℝ} (hδ : 0 ≤ δ) :
    area X (endWeight X δ 0) ≤ area X (endWeight X δ δ) := by
  refine withDensity_mono (.of_forall fun z => ENNReal.ofReal_le_ofReal ?_)
  have h1 : 0 ≤ scale X z ^ (-δ) := Real.rpow_nonneg (scale_nonneg X z) _
  have h2 : 0 ≤ ScaledHalfPlane.density X z := Finset.sum_nonneg fun a _ => by positivity
  have h3 : 1 ≤ (1 + ‖z‖ ^ 2) ^ δ := Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) hδ
  rw [endWeight, endWeight, Real.rpow_zero]
  gcongr

/-- **The defect of a joined map** on a set `S`, if the outer one of the maps is holomorphic. -/
private theorem exists_eLpNorm_defect_le (h𝒯 : IsFamily 𝒯) (hN : IsRetraction L N) (n : ℕ) (C : ℝ)
    {r δ Λ : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ) (hΛ : 1 < Λ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (X : Finset ℂ) (Y : ι → Finset ℂ) (x lam c τ : ι → ℝ) (D : ℂ → Phase)
      (E : ι → ℂ → Phase) (u : ℂ → Phase) (T₀ T : Target) (T' : ι → Target) (S : Set ℂ),
      IsMarkNest X Y x lam n C r → IsJoined L D E x lam c τ |C| r Λ u →
      (∀ i, 0 < c i ∧ 0 ≤ τ i ∧ τ i ≤ 1 / 2) → T₀ ∈ 𝒯 → T ∈ 𝒯 → (∀ i, T' i ∈ 𝒯) →
      IsBoundedMap L X C D → (∀ i, ContDiffOn ℝ ∞ (E i) (upperHalf \ Y i)) →
      (∀ i, ∀ z ∈ upperHalf \ Y i, (E i z).2 ≠ 0 ∧ ‖(E i z).1‖ ≤ C) →
      (∀ z ∈ upperHalf \ X, defect N T₀.acs X D z = 0) →
      (∀ z ∈ upperHalf \ X, z ∈ S → (∀ i, √(lam i) ≤ Real.exp 1 * ‖z - x i‖) →
        T₀.acs (D z) = T.acs (D z)) →
      (∀ i, ∀ z ∈ upperHalf \ Y i, Real.exp 1 * (√(lam i) * ‖z‖) < 1 →
        (T' i).acs (E i z) = (T.scale (c i)).acs (E i z)) →
      eLpNorm (S.indicator (defect N T.acs (gluedMarks X Y x lam) u)) 4
          (area (gluedMarks X Y x lam) (endWeight (gluedMarks X Y x lam) δ δ)) ≤
        ENNReal.ofReal K * ∑ i, (ENNReal.ofReal (τ i * √(lam i) ^ (-δ)) +
          ENNReal.ofReal (lam i ^ (-δ)) * eLpNorm
            ({z : ℂ | Real.exp 1 * (√(lam i) * ‖z‖) < 1}.indicator
              (defect N (T' i).acs (Y i) (E i))) 4 (area (Y i) (endWeight (Y i) δ 0))) := by
  obtain ⟨A₁, hA₁, hA₁'⟩ := exists_norm_defect_le h𝒯 hN C (k := 2 * √n) (by positivity)
  obtain ⟨A₂, hA₂, hA₂'⟩ := exists_norm_defect_affine_le h𝒯 hN C (k := √n) (by positivity)
  obtain ⟨K, hK, hnorm⟩ := exists_eLpNorm_glued_le (ι := ι) n C hr hδ (A₁ + A₂) (by positivity)
  refine ⟨K, hK, fun X Y x lam c τ D E u T₀ T T' S hn hu hcτ hT₀ hT hT' hD hE hE' h0 hJ hJ' => ?_⟩
  refine (hnorm X Y x lam τ _ 0 (fun i => {z : ℂ | Real.exp 1 * (√(lam i) * ‖z‖) < 1}.indicator
    (defect N (T' i).acs (Y i) (E i))) hn (fun i => (hcτ i).2.1) ?_ ?_).trans_eq ?_
  · intro z hz hzX hzg hS
    have h1 (i : ι) : 0 ≤ (neckAnnulus x lam i).indicator (fun _ => τ i) z :=
      indicator_nonneg (fun _ _ => (hcτ i).2.1) z
    have h2 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => h1 i
    rw [Pi.zero_apply, norm_zero, zero_add]
    by_cases hzS : z ∈ S
    swap
    · rw [indicator_of_notMem hzS, norm_zero]
      positivity
    rw [indicator_of_mem hzS]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hA₂) h2)
    have key (σ : ℝ) (h3 : jetDist (scale X z) D u z ≤ σ) (h4 : σ ≤ 1 / 2) :=
      hA₁' T₀ hT₀ T hT X (gluedMarks X Y x lam) D u z σ (hD.fibre_ne_zero z ⟨hz, hzX⟩)
        (hD.norm_le z ⟨hz, hzX⟩) (hD.gradient_le z ⟨hz, hzX⟩) (hJ z ⟨hz, hzX⟩ hzS hS)
        (hn.scale_outer hzX hzg hS).1 h3 h4
    rw [h0 z ⟨hz, hzX⟩, norm_zero] at key
    simp only [zero_add] at key
    obtain h3 | ⟨i, hi, h3⟩ := hu.jetDist_outer_le hn hz hzX fun i =>
      exp_neg_mul_lt hΛ (Real.sqrt_pos.2 (hn.pos i)) (hS i)
    · exact (key 0 h3.le (by norm_num)).trans (mul_le_mul_of_nonneg_left h2 hA₁)
    · refine (key _ h3 (hcτ i).2.2).trans (mul_le_mul_of_nonneg_left ?_ hA₁)
      have h4 := Finset.single_le_sum (fun i _ => h1 i) (Finset.mem_univ i)
      rwa [indicator_of_mem (show z ∈ neckAnnulus x lam i from ⟨hS i, hi⟩)] at h4
  · intro i z hz hzg hz'
    have hl := hn.pos i
    have hζ := mem_inner hl ⟨hz, hzg⟩
    have hs := Real.sqrt_pos.2 hl
    have hζ' : Real.exp 1 * (√(lam i) * ‖(z - x i) / lam i‖) < 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hl.le, mul_div_assoc', mul_div_assoc',
        div_lt_one hl, mul_left_comm]
      nth_rw 2 [← Real.mul_self_sqrt hl.le]
      exact mul_lt_mul_of_pos_left hz' hs
    rw [indicator_of_mem (show (z - x i) / lam i ∈ {z : ℂ | Real.exp 1 * (√(lam i) * ‖z‖) < 1}
      from hζ')]
    refine (norm_indicator_le_norm_self _ _).trans ?_
    have hzr : ‖z - x i‖ ≤ r := by
      have h1 := hn.sqrt_lt_radius i
      have h2 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      nlinarith [norm_nonneg (z - x i)]
    have hd : DifferentiableWithinAt ℝ (E i) upperHalf ((z - x i) / lam i) :=
      ((hE i _ hζ).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin
        (inter_mem_nhdsWithin _ ((Y i).finite_toSet.isClosed.isOpen_compl.mem_nhds hζ.2))
    exact (hA₂' (T' i) (hT' i) T hT (Y i) _ (E i) u z (c i) (lam i) (x i) hz (hcτ i).1 hl
      (hE' i _ hζ).1 (hE' i _ hζ).2 hd (hJ' i _ hζ hζ') (hn.scale_inner hzg hzr).1
      (nhdsWithin_le_nhds (hu.eventuallyEq_inner hz'))).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA₁) (norm_nonneg _))
  · rw [eLpNorm_zero, zero_add]

/-- The scales at which three pieces in a chain are joined. -/
private theorem exists_small {lam₁ : ι → ℝ} {lam₂ : ℝ} (h₁ : ∀ i, 0 < lam₁ i) (h₂ : 0 < lam₂)
    (C K Λ : ℝ) {r ε η : ℝ} (hr : 0 < r) (hε : 0 < ε) (hη : 0 < η) :
    ∃ lam₀ > 0, ∀ l, 0 < l → l < lam₀ → (∀ i, l < lam₁ i) ∧ l < lam₂ ∧
      2 * Real.exp 1 * (2 * C) * √l < 1 ∧ 2 * C * l < r ∧ Real.exp Λ * √l < r ∧ K * √l ^ ε < η := by
  have h0 {f : ℝ → ℝ} {b : ℝ} (hf : Continuous f) (hf0 : f 0 = 0) (hb : 0 < b) :
      ∀ᶠ l in 𝓝[>] (0 : ℝ), f l < b :=
    nhdsWithin_le_nhds (hf.continuousAt.eventually_lt_const (by rwa [hf0]))
  have hp : Continuous fun l : ℝ => √l ^ ε := Real.continuous_sqrt.rpow_const fun _ => .inr hε.le
  have h := (eventually_all.2 fun i => h0 continuous_id rfl (h₁ i)).and
    ((h0 continuous_id rfl h₂).and ((h0 (Real.continuous_sqrt.const_mul (2 * Real.exp 1 * (2 * C)))
      (by simp) one_pos).and ((h0 (continuous_const_mul (2 * C)) (mul_zero _) hr).and
        ((h0 (Real.continuous_sqrt.const_mul (Real.exp Λ)) (by simp) hr).and
          (h0 (hp.const_mul K) (by rw [Real.sqrt_zero, Real.zero_rpow hε.ne', mul_zero]) hη)))))
  obtain ⟨lam₀, h1, h2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  exact ⟨lam₀, h1, fun l h3 h4 => h2 ⟨h3, h4⟩⟩

/-- **Holomorphic pieces in a chain are joined to one map**, which is nearly holomorphic.  The
target need agree with that of the middle piece only up to the necks. -/
theorem exists_isJoined_chain (h𝒯 : IsFamily 𝒯) (hL : IsLagrangianCone L) (hN : IsRetraction L N)
    {U₀ Q₀ U₁ Q₁ : Type*} {U' Q' : ι → Type*} {V₀ : ℂ → Phase} {κ₀ : ℝ} (hV₀ : IsConicMap L V₀ κ₀)
    {V : ι → ℂ → Phase} {κ : ι → ℝ} (hV : ∀ i, IsConicMap L (V i) (κ i)) (n : ℕ) {C r δ ε Λ η : ℝ}
    (hC : 1 ≤ C) (hr : 0 < r) (hδ : 0 < δ) (hε : δ < ε) (hΛ : 1 < Λ) (hη : 0 < η) :
    ∃ lam₀ > 0, ∃ C' : ℝ, ∀ (P₀ : Piece U₀ Q₀) (P₁ : Piece U₁ Q₁) (P : ∀ i, Piece (U' i) (Q' i))
        (x₀ a₀ a₀' l₀ c₀ : ℝ) (x a a' lam c : ι → ℝ) (T : Target),
      P₀.target ∈ 𝒯 ∧ P₁.target ∈ 𝒯 ∧ (∀ i, (P i).target ∈ 𝒯) ∧ T ∈ 𝒯 →
      ScaledHalfPlane.IsMarking P₀.marks ∧ ScaledHalfPlane.IsMarking P₁.marks ∧
        (∀ i, ScaledHalfPlane.IsMarking (P i).marks) →
      P₀.marks.card ≤ n ∧ P₁.marks.card ≤ n ∧ (∀ i, (P i).marks.card ≤ n) →
      IsBoundedMap L P₀.marks C P₀.map → IsBoundedMap L P₁.marks C P₁.map →
      (∀ i, IsBoundedMap L (P i).marks C (P i).map) →
      IsNest P₀ (fun _ : Unit => P₁) (fun _ => x₀) r C → IsNest P₁ P x r C →
      HasNecks P₀ (fun _ : Unit => P₁) (fun _ => x₀) (fun _ => V₀) (fun _ => a₀) (fun _ => a₀') r C
        ε →
      HasNecks P₁ P x V a a' r C ε →
      0 < l₀ ∧ l₀ < lam₀ ∧ c₀ = a₀ / a₀' * l₀ ^ κ₀ →
      (∀ i, 0 < lam i ∧ lam i < lam₀ ∧ c i = a i / a' i * lam i ^ κ i) →
      AgreeAlong P₀.target T P₀.map {z ∈ upperHalf \ P₀.marks | Real.exp (-Λ) * √l₀ < ‖z - x₀‖} →
      AgreeAlong P₁.target (T.scale c₀) P₁.map {z ∈ upperHalf \ P₁.marks |
        √l₀ * ‖z‖ < Real.exp Λ ∧ ∀ i, Real.exp (-Λ) * √(lam i) < ‖z - x i‖} →
      (∀ i, AgreeAlong (P i).target (T.scale (c₀ * c i)) (P i).map
        {z ∈ upperHalf \ (P i).marks | √(lam i) * ‖z‖ < Real.exp Λ}) →
      (∀ z ∈ upperHalf \ P₀.marks, defect N P₀.target.acs P₀.marks P₀.map z = 0) →
      (∀ z ∈ upperHalf \ P₁.marks, defect N P₁.target.acs P₁.marks P₁.map z = 0) →
      (∀ i, ∀ z ∈ upperHalf \ (P i).marks, defect N (P i).target.acs (P i).marks (P i).map z = 0) →
      ∃ v u : ℂ → Phase,
        IsJoined L P₁.map (fun i => (P i).map) x lam c (fun _ => η) C r Λ v ∧
        IsJoined L P₀.map (fun _ : Unit => v) (fun _ => x₀) (fun _ => l₀) (fun _ => c₀) (fun _ => η)
          (2 * C) r Λ u ∧
        let X := (P₀.glue (fun _ : Unit => P₁.glue P x lam δ T v) (fun _ => x₀) (fun _ => l₀) δ T
          u).marks
        eLpNorm (defect N T.acs X u) 4 (area X (endWeight X δ δ)) ≤
          ENNReal.ofReal (C' * (√l₀ ^ (ε - δ) + l₀ ^ (-δ) * ∑ i, √(lam i) ^ (ε - δ))) := by
  have hε0 := hδ.trans hε
  have hC0 : 0 < C := one_pos.trans_le hC
  obtain ⟨lam₁, K₁, hlam₁, hK₁, hjoin⟩ := exists_isJoined (U := U₁) (Q := Q₁) (U' := U') (Q' := Q')
    hL hN hV hr hε0 C Λ hΛ.le
  obtain ⟨lam₂, hlam₂, K₂, hK₂, hneck⟩ := exists_neck_near hL hN hV₀ hr hε0 C Λ (R := 2 * C)
    (by positivity)
  obtain ⟨B₁, hB₁, hdef₁⟩ := exists_eLpNorm_defect_le (L := L) (ι := ι) h𝒯 hN n C hr hδ.le hΛ
  obtain ⟨B₀, hB₀, hdef₀⟩ := exists_eLpNorm_defect_le (L := L) (ι := Unit) h𝒯 hN
    (n + Fintype.card ι * n) (2 * C) hr hδ.le hΛ
  set K := K₂ + ∑ i, K₁ i
  have hKi (i : ι) : K₁ i ≤ K := (Finset.single_le_sum (fun i _ => hK₁ i) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_left hK₂)
  have hK2 : K₂ ≤ K := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hK₁ i)
  have hK : 0 ≤ K := hK₂.trans hK2
  obtain ⟨lam₀, hlam₀, hsmall⟩ := exists_small hlam₁ hlam₂ C K Λ (η := min η (1 / 2)) hr hε0
    (by positivity)
  refine ⟨lam₀, hlam₀, B₀ * (K + B₁ * K), fun P₀ P₁ P x₀ a₀ a₀' l₀ c₀ x a a' lam c T
    ⟨hT₀, hT₁, hT', hT⟩ ⟨hX₀, hX₁, hX'⟩ ⟨hn₀, hn₁, hn'⟩ hb₀ hb₁ hb' hnest₀ hnest₁ hneck₀ hneck₁ hl₀
    hlam hag₀ hag₁ hag' hd₀ hd₁ hd' => ?_⟩
  have hs₀ := hsmall l₀ hl₀.1 hl₀.2.1
  have hs (i : ι) := hsmall (lam i) (hlam i).1 (hlam i).2.1
  have hexp : Real.exp 1 < Real.exp Λ := Real.exp_lt_exp.2 hΛ
  have hc₀ : 0 < c₀ := by
    rw [hl₀.2.2]
    exact mul_pos (div_pos (hneck₀.pos ()).1 (hneck₀.pos ()).2) (Real.rpow_pos_of_pos hl₀.1 _)
  have hc (i : ι) : 0 < c i := by
    rw [(hlam i).2.2]
    exact mul_pos (div_pos (hneck₁.pos i).1 (hneck₁.pos i).2) (Real.rpow_pos_of_pos (hlam i).1 _)
  have hτ (i : ι) : 0 ≤ K₁ i * √(lam i) ^ ε ∧ K₁ i * √(lam i) ^ ε ≤ min η (1 / 2) :=
    ⟨mul_nonneg (hK₁ i) (by positivity), (mul_le_mul_of_nonneg_right (hKi i) (by positivity)).trans
      (hs i).2.2.2.2.2.le⟩
  have hτ₀ : 0 ≤ K₂ * √l₀ ^ ε ∧ K₂ * √l₀ ^ ε ≤ min η (1 / 2) :=
    ⟨mul_nonneg hK₂ (by positivity), (mul_le_mul_of_nonneg_right hK2 (by positivity)).trans
      hs₀.2.2.2.2.2.le⟩
  -- the middle piece with those that are put in
  obtain ⟨v, hv⟩ := hjoin P₁ P x a a' lam c hb₁ hb' hnest₁ hneck₁
    (fun i => ⟨(hlam i).1, (hs i).1 i, (hlam i).2.2⟩) fun i => (hs i).2.2.2.2.1
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hsC (i : ι) : Real.exp 1 * √(lam i) < 1 ∧ lam i ≤ 1 := by
    have h1 := (hs i).2.2.1
    have h2 : 0 ≤ Real.exp 1 * √(lam i) := by positivity
    have h3 : Real.exp 1 * √(lam i) < 1 := by nlinarith
    have h4 : √(lam i) ≤ 1 := by nlinarith [Real.sqrt_nonneg (lam i)]
    exact ⟨h3, (Real.sqrt_le_iff.1 h4).2.trans_eq (one_pow 2)⟩
  have hm₁ : IsMarkNest P₁.marks (fun i => (P i).marks) x lam n C r :=
    { nonempty := hX₁.1
      nonempty_inner := fun i => (hX' i).1
      card_le := hn₁
      card_inner_le := hn'
      norm_le := hnest₁.norm_le_marks
      injective := hnest₁.injective
      mem := hnest₁.mem
      abs_le := hnest₁.abs_le
      apart := hnest₁.apart
      pos := fun i => (hlam i).1
      small := fun i => by
        have h1 : 0 ≤ Real.exp 1 * C * √(lam i) := by positivity
        linarith [(hs i).2.2.1]
      le_radius := fun i => by linarith [(hs i).2.2.2.1, mul_pos hC0 (hlam i).1]
      sqrt_lt_radius := fun i => lt_of_le_of_lt (by gcongr) (hs i).2.2.2.2.1 }
  set G := gluedMarks P₁.marks (fun i => (P i).marks) x lam
  have hvG : ∀ z ∈ upperHalf \ G, (v z).2 ≠ 0 ∧ ‖(v z).1‖ ≤ 2 * C := fun z hz => by
    obtain ⟨h1, h2⟩ := hv.bounds hm₁ hΛ hc (fun i => (hτ i).2.trans (min_le_right _ _)) hb₁ hb' hz
    exact ⟨h1, by linarith⟩
  have hvs := hv.contDiffOn hm₁ hb₁.contDiffOn fun i => (hb' i).contDiffOn
  have hGC : ∀ a ∈ G, ‖a‖ ≤ 2 * C := fun a ha => by
    obtain ⟨h1, -⟩ | ⟨i, b, hb, rfl⟩ := mem_gluedMarks.1 ha
    · linarith [hnest₀.norm_le_marks () a h1]
    · refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hlam i).1.le,
        Real.norm_eq_abs]
      nlinarith [hnest₁.norm_le_marks i b hb, hnest₁.abs_le i, (hsC i).2, (hlam i).1, norm_nonneg b]
  have hvi {z : ℂ} (hz : 2 * C < ‖z‖) : v =ᶠ[𝓝 z] P₁.map := hv.eventuallyEq_outer fun i => by
    have h1 := norm_sub_norm_le z (x i)
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    linarith [hnest₁.abs_le i, (hsC i).1]
  -- the outer piece
  have hx₀ {z : ℂ} (h1 : z ≠ x₀) (h2 : ‖z - x₀‖ < r) : z ∉ P₀.marks := fun h => by
    linarith [hnest₀.apart () z h h1]
  have hx₀' (s : ℝ) : ‖(s - x₀ : ℂ)‖ = |s - x₀| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  obtain ⟨u, h1, h2, h3, h4, h5, h6⟩ := hneck P₀.map v x₀ a₀ a₀' l₀ (hneck₀.pos ()).1
    (hneck₀.pos ()).2 (hb₀.contDiffOn.mono fun z hz => ⟨hz.1, hx₀ hz.2.1 hz.2.2⟩)
    (fun s h1 h2 => hb₀.boundary s (hx₀ (Complex.ofReal_injective.ne h1) (by rwa [hx₀'])))
    (hneck₀.outer ()) (hvs.mono fun z hz => ⟨hz.1, fun h => hz.2.not_ge (hGC z h)⟩)
    (fun s h => by
      have h1 : 2 * C < ‖(s : ℂ)‖ := by rwa [Complex.norm_real, Real.norm_eq_abs]
      rw [(hvi h1).self_of_nhds]
      exact hb₁.boundary s fun h2 => by linarith [hnest₀.norm_le_marks () s h2])
    (fun z hz h => by
      rw [jetDist_congr hz (nhdsWithin_le_nhds (hvi h)) .rfl]
      exact hneck₀.inner () z hz (by linarith)) hl₀.1 hs₀.2.1
  rw [← hl₀.2.2] at h2 h6
  have hu : IsJoined L P₀.map (fun _ : Unit => v) (fun _ => x₀) (fun _ => l₀) (fun _ => c₀)
      (fun _ => K₂ * √l₀ ^ ε) (2 * C) r Λ u :=
    { eq_outer := fun z hz => h1 z (hz ())
      eq_inner := fun _ z hz => h2 z hz
      contDiffWithinAt := fun _ z hz h7 h8 => by
        have h9 : Continuous fun w : ℂ => ‖w - x₀‖ := by fun_prop
        refine (h3 z ⟨hz, h7, h8⟩).mono_of_mem_nhdsWithin ?_
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (h9.continuousAt.eventually_const_lt h7),
          nhdsWithin_le_nhds (h9.continuousAt.eventually_lt_const h8)] with w h1 h2 h3
          using ⟨h1, h2, h3⟩
      boundary := fun _ => h4
      outer := fun _ => h5
      inner := fun _ => h6 }
  have hm₀ : IsMarkNest P₀.marks (fun _ : Unit => G) (fun _ => x₀) (fun _ => l₀)
      (n + Fintype.card ι * n) (2 * C) r :=
    { nonempty := hX₀.1
      nonempty_inner := fun _ => hm₁.nonempty_glued
      card_le := hn₀.trans (Nat.le_add_right _ _)
      card_inner_le := fun _ => card_gluedMarks_le hn₁ hn'
      norm_le := fun _ => hGC
      injective := fun _ _ _ => rfl
      mem := hnest₀.mem
      abs_le := fun i => (hnest₀.abs_le i).trans (by linarith)
      apart := hnest₀.apart
      pos := fun _ => hl₀.1
      small := fun _ => hs₀.2.2.1.le
      le_radius := fun _ => hs₀.2.2.2.1.le
      sqrt_lt_radius := fun _ => lt_of_le_of_lt (by gcongr) hs₀.2.2.2.2.1 }
  have hS (l : ℝ) (z : ℂ) (h : Real.exp 1 * (√l * ‖z‖) < 1) : √l * ‖z‖ < Real.exp Λ := by
    have h1 : 0 ≤ √l * ‖z‖ := by positivity
    nlinarith
  have hself (y : Phase) : relDist y y ≤ 1 / 2 := by simp [relDist]
  -- the defect
  have e₁ := hdef₁ P₁.marks (fun i => (P i).marks) x lam c (fun i => K₁ i * √(lam i) ^ ε) P₁.map
    (fun i => (P i).map) v P₁.target (T.scale c₀) (fun i => (P i).target)
    {z | Real.exp 1 * (√l₀ * ‖z‖) < 1} hm₁ hv
    (fun i => ⟨hc i, (hτ i).1, (hτ i).2.trans (min_le_right _ _)⟩) hT₁
    (h𝒯.scale_mem T hT c₀ hc₀) hT' hb₁ (fun i => (hb' i).contDiffOn)
    (fun i z hz => ⟨(hb' i).fibre_ne_zero z hz, (hb' i).norm_le z hz⟩) hd₁
    (fun z hz h7 h8 => hag₁ z ⟨hz, hS l₀ z h7, fun i =>
      exp_neg_mul_lt hΛ (Real.sqrt_pos.2 (hlam i).1) (h8 i)⟩ _ (hself _))
    fun i z hz h7 => by
      rw [Target.scale_scale]
      exact hag' i z ⟨hz, hS (lam i) z h7⟩ _ (hself _)
  have hb₀' : IsBoundedMap L P₀.marks (2 * C) P₀.map :=
    { hb₀ with
      norm_le := fun z hz => (hb₀.norm_le z hz).trans (by linarith)
      gradient_le := fun z hz => (hb₀.gradient_le z hz).trans (by linarith) }
  have e₀ := hdef₀ P₀.marks (fun _ => G) (fun _ => x₀) (fun _ => l₀) (fun _ => c₀)
    (fun _ => K₂ * √l₀ ^ ε) P₀.map (fun _ => v) u P₀.target T (fun _ => T.scale c₀) univ hm₀
    (by rwa [abs_of_pos (by positivity)]) (fun _ => ⟨hc₀, hτ₀.1, hτ₀.2.trans (min_le_right _ _)⟩)
    hT₀ hT (fun _ => h𝒯.scale_mem T hT c₀ hc₀) hb₀' (fun _ => hvs) (fun _ => hvG) hd₀
    (fun z hz _ h8 => hag₀ z ⟨hz, exp_neg_mul_lt hΛ (Real.sqrt_pos.2 hl₀.1) (h8 ())⟩ _ (hself _))
    fun _ _ _ _ => rfl
  refine ⟨v, u, ?_, hu.mono fun _ => hτ₀.2.trans (min_le_left _ _), ?_⟩
  · rw [abs_of_pos hC0] at hv
    exact hv.mono fun i => (hτ i).2.trans (min_le_left _ _)
  rw [indicator_univ, Fintype.sum_unique] at e₀
  refine e₀.trans ?_
  have hp (a : ℝ) {l : ℝ} (hl : 0 < l) : a * √l ^ ε * √l ^ (-δ) = a * √l ^ (ε - δ) := by
    rw [mul_assoc, ← Real.rpow_add (Real.sqrt_pos.2 hl), ← sub_eq_add_neg]
  have e₂ : eLpNorm ({z : ℂ | Real.exp 1 * (√l₀ * ‖z‖) < 1}.indicator
      (defect N (T.scale c₀).acs G v)) 4 (area G (endWeight G δ 0)) ≤
        ENNReal.ofReal (B₁ * (K * ∑ i, √(lam i) ^ (ε - δ))) := by
    refine (eLpNorm_mono_measure _ (area_endWeight_le G hδ.le)).trans (e₁.trans ?_)
    have h7 (i : ι) : eLpNorm ({z : ℂ | Real.exp 1 * (√(lam i) * ‖z‖) < 1}.indicator
        (defect N (P i).target.acs (P i).marks (P i).map)) 4
          (area (P i).marks (endWeight (P i).marks δ 0)) = 0 := by
      rw [eLpNorm_congr_ae (g := 0) ?_, eLpNorm_zero]
      filter_upwards [ae_area] with z hz
      exact indicator_apply_eq_zero.2 fun _ => hd' i z hz
    simp only [h7, mul_zero, add_zero, hp _ (hlam _).1]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hK₁ i) (by positivity),
      ← ENNReal.ofReal_mul hB₁, Finset.mul_sum Finset.univ _ K]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hKi i) (by positivity)) hB₁)
  refine (mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' le_rfl e₂))).trans ?_
  have h7 : 0 ≤ l₀ ^ (-δ) := Real.rpow_nonneg hl₀.1.le _
  have h8 : 0 ≤ ∑ i, √(lam i) ^ (ε - δ) := Finset.sum_nonneg fun i _ => by positivity
  have h9 : 0 ≤ √l₀ ^ (ε - δ) := by positivity
  rw [hp _ hl₀.1, ← ENNReal.ofReal_mul h7, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul hB₀, mul_assoc]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hB₀)
  have h10 := mul_le_mul_of_nonneg_right hK2 h9
  have h11 := mul_nonneg (mul_nonneg hB₁ hK) h9
  have h12 := mul_nonneg hK (mul_nonneg h7 h8)
  linarith

end KnotContact.Gluing
