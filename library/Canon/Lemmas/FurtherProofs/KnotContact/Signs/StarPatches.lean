/-
Stars of linear problems are patched operators.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.StarOperators
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Supports
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.NeckBounds

/-!
# Stars as patched operators

In the weighted spaces of the half plane a star of linear problems is patched from its centre and
its pieces, with their added unknowns and equations.

## Main definitions

* `KnotContact.DiscProblem.IsCentre P X δ f K d B`: the size of the centre of a star.
* `KnotContact.DiscProblem.starPieces`, `KnotContact.DiscProblem.starOperator`: the operators.

## Main results

* `KnotContact.DiscProblem.HasEnds.exists_isCentre`: the size of a problem with ends.
* `KnotContact.DiscProblem.exists_isPatched`: stars are patched.
-/

open MeasureTheory Set Topology
open scoped ENNReal ContDiff

noncomputable section

namespace KnotContact.DiscProblem

open Gluing (endWeight)
open ScaledHalfPlane (BorderedOperator IsMarking area mem_replacedPoints replacedPoints scale
  weightRatio)

/-- The added right-hand sides of `P` and the equations `f` live in the set `K`, which is bounded
and away from the punctures, like the other marked points.  Small functions on `K` are small in
`L⁴`. -/
structure IsCentre (P : DiscProblem) (X : Finset ℂ) (δ : ℝ) {n : ℕ}
    (f : Fin n → ℂ →₀ (Vec →L[ℝ] ℝ)) (K : Set ℂ) (d B : ℝ) : Prop where
  subset : K ⊆ upperHalf \ X
  support_subset : ∀ i, ((f i).support : Set ℂ) ⊆ K
  image_eq_zero : ∀ j, ∀ z ∈ upperHalf, z ∉ K → P.image j =ᶠ[𝓝 z] 0
  norm_le : ∀ z ∈ K ∪ X, ‖z‖ ≤ d⁻¹
  le_norm_sub : ∀ z ∈ K ∪ X, ∀ i, z ≠ P.puncture i → d ≤ ‖z - P.puncture i‖
  eLpNorm_le : ∀ (D : ℂ → Vec) (η : ℝ), 0 ≤ η → (∀ z, ‖D z‖ ≤ η) →
    (∀ z ∈ upperHalf, z ∉ K → D z = 0) →
      eLpNorm (fun z => scale X z • D z) 4 (area X (endWeight X δ 0)) ≤ ENNReal.ofReal (B * η)

variable {P : DiscProblem} {X : Finset ℂ} {n : ℕ} {f : Fin n → ℂ →₀ (Vec →L[ℝ] ℝ)}
  {K : Set ℂ} {d B δ : ℝ}

theorem HasEnds.exists_isCentre {top : EndOperator} {C : Fin P.arity → EndOperator}
    (h : P.HasEnds top C) (hX : P.IsMarkedBy X) (δ : ℝ)
    (hf : ∀ i, ∀ z ∈ (f i).support, z ∈ puncturedHalf P.puncture) :
    ∃ K, ∃ d > 0, ∃ B ≥ 0, P.IsCentre X δ f K d B := by
  obtain ⟨K₀, hK₀, hK₀X, hK₀v⟩ := h.exists_isCompact hX
  have hK : IsCompact (K₀ ∪ ⋃ i, ((f i).support : Set ℂ)) :=
    hK₀.union (isCompact_iUnion fun i => (f i).support.finite_toSet.isCompact)
  have hKX : K₀ ∪ ⋃ i, ((f i).support : Set ℂ) ⊆ upperHalf \ X :=
    union_subset hK₀X (iUnion_subset fun i z hz => hX.sdiff_eq ▸ hf i z hz)
  obtain ⟨d, hd, hdK⟩ := hX.exists_le_norm_sub hK hKX
  obtain ⟨_, hw⟩ := Gluing.isWeight_endWeight hX.1 δ 0
  obtain ⟨B, hB, hBK⟩ := exists_eLpNorm_scale_smul_le hX.1 hw hK hKX
  exact ⟨_, d, hd, B, hB, hKX, fun i => (subset_iUnion (fun i => ((f i).support : Set ℂ)) i).trans
    subset_union_right, fun j z hz hzK => hK₀v j z hz fun h => hzK (.inl h),
    fun z hz => (hdK z hz).1, fun z hz => (hdK z hz).2, hBK⟩

theorem IsCentre.le_norm_sub_of_mem (h : P.IsCentre X δ f K d B) (hX : P.IsMarkedBy X) {z : ℂ}
    (hz : z ∈ K) (i : Fin P.arity) : d ≤ ‖z - P.puncture i‖ :=
  h.le_norm_sub z (.inl hz) i fun h' => (h.subset hz).2 (h' ▸ (hX.2 _).2 ⟨i, rfl⟩)

variable {N N₁ : ℕ} {Q : Fin n → (ℂ → Vec) → ℝ} {Z : Fin P.arity → EndProblem}
  {y lam ρ : Fin P.arity → ℝ} {Λ η A L : ℝ} {R : EndProblem}
  {eU : Fin P.unknowns ⊕ₗ (Σₗ i, Fin (Z i).unknowns) ≃o Fin R.unknowns}
  {eQ : Fin n ⊕ₗ (Σₗ i, Fin (Z i).equations) ≃o Fin R.equations} {Y : Fin P.arity → Finset ℂ}
  {v : ∀ i, Fin (Z i).unknowns → ℂ → Vec}
  {g : ∀ i, Fin (Z i).equations → ℂ →₀ (Vec →L[ℝ] ℝ)}

/-- The pieces of a star at their places. -/
def starPieces (Y : Fin P.arity → Finset ℂ) (δ : ℝ) (v : ∀ i, Fin (Z i).unknowns → ℂ → Vec)
    (g : ∀ i, Fin (Z i).equations → ℂ →₀ (Vec →L[ℝ] ℝ)) (y lam : Fin P.arity → ℝ)
    (i : Fin P.arity) : BorderedOperator 3 (Fin (Z i).unknowns) (Fin (Z i).equations) :=
  ((Z i).bordered (Y i) δ (v i) (g i)).placed (y i) (lam i) (lam i ^ δ)

/-- The operator of a star, with the added equations `f` of its centre and the added unknowns and
equations of the operators `S i` of its pieces, whose marked points replace the punctures. -/
def starOperator (X : Finset ℂ) (δ : ℝ) (f : Fin n → ℂ →₀ (Vec →L[ℝ] ℝ))
    (S : ∀ i, BorderedOperator 3 (Fin (Z i).unknowns) (Fin (Z i).equations)) (R : EndProblem)
    (eU : Fin P.unknowns ⊕ₗ (Σₗ i, Fin (Z i).unknowns) ≃o Fin R.unknowns) :
    BorderedOperator 3 (Fin P.unknowns ⊕ Σ i, Fin (Z i).unknowns)
      (Fin n ⊕ Σ i, Fin (Z i).equations) :=
  R.bordered (replacedPoints X P.puncture fun i => (S i).marks) δ
    (Sum.elim (fun j => R.image (eU (toLex (.inl j)))) fun k => (S k.1).vector k.2)
    (Sum.elim f fun k => (S k.1).form k.2)

private theorem le_of_mul_exp_le (hΛ : 2 * max A 1 * Real.exp L ≤ Real.exp Λ) : L ≤ Λ :=
  Real.exp_le_exp.1 ((le_mul_of_one_le_left (Real.exp_pos L).le
    (by linarith [le_max_right A 1])).trans hΛ)

/-- The marked points of a star. -/
theorem IsStar.im_neg_and_norm_le (h : P.IsStar X Q Z y lam ρ Λ η R eU eQ) (hX : P.IsMarkedBy X)
    (hP : P.IsCentre X δ f K d B) (hL : 0 < L) (hΛ : 2 * max A 1 * Real.exp L ≤ Real.exp Λ)
    (hY : ∀ i, ∀ x ∈ Y i, x.im < 0 ∧ ‖x‖ ≤ A) :
    ∀ x ∈ (starOperator X δ f (starPieces Y δ v g y lam) R eU).marks,
      x.im < 0 ∧ ‖x‖ ≤ d⁻¹ + 1 := by
  intro x hx
  obtain ⟨hx, hx'⟩ | ⟨i, hx⟩ := mem_replacedPoints.1 hx
  · refine ⟨(hX.1.2 x hx).lt_of_ne fun h' => ?_, by linarith [hP.norm_le x (.inr hx)]⟩
    have h₁ : ((x.re : ℝ) : ℂ) = x := Complex.ext rfl h'.symm
    obtain ⟨i, hi⟩ := (hX.2 x.re).1 (h₁ ▸ hx)
    exact hx' i (h₁ ▸ congrArg _ hi)
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    have h₁ : Real.exp (-L) * ρ i ≤ 1 := (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.2 (by linarith [le_of_mul_exp_le hΛ])) (h.radius_pos i).le).trans (h.outer i)
    refine ⟨by simpa using mul_neg_of_pos_of_neg (h.lam_pos i) (hY i a ha).1, ?_⟩
    linarith [h.two_mul_norm_le hΛ (i := i) (hY i a ha).2, h₁,
      hP.norm_le _ (.inr ((hX.2 _).2 ⟨i, rfl⟩)),
      norm_nonneg (lam i * a + y i - P.puncture i : ℂ),
      norm_le_norm_add_norm_sub' (lam i * a + y i : ℂ) (P.puncture i)]

theorem card_marks_starOperator_le (hY : ∀ i, (Y i).card ≤ N) (hN : X.card + P.arity * N ≤ N₁) :
    (starOperator X δ f (starPieces Y δ v g y lam) R eU).marks.card ≤ N₁ :=
  (ScaledHalfPlane.card_replacedPoints_le fun i => Finset.card_image_le.trans (hY i)).trans
    (by rwa [Fintype.card_fin])

/-- **Stars are patched** from their centres and pieces. -/
theorem exists_isPatched (hX : P.IsMarkedBy X) (hP : Function.Injective P.puncture) {A₀ C₀ : ℝ}
    (hF : IsTameFrame X A₀ P.frame) (hc : P.IsCentre X δ f K d B) (hd : 0 < d) (hB : 0 ≤ B)
    (hδ : 0 ≤ δ) (h₀ : (P.bordered X (endWeight X δ 0) f).IsAdmissible N₁ C₀)
    (hN : X.card + P.arity * N ≤ N₁) (A : ℝ) : ∃ c ≥ 1, ∀ {Q : Fin n → (ℂ → Vec) → ℝ}
      {Z : Fin P.arity → EndProblem} {y lam ρ : Fin P.arity → ℝ} {Λ η L : ℝ} {R : EndProblem}
      {eU : Fin P.unknowns ⊕ₗ (Σₗ i, Fin (Z i).unknowns) ≃o Fin R.unknowns}
      {eQ : Fin n ⊕ₗ (Σₗ i, Fin (Z i).equations) ≃o Fin R.equations} {Y : Fin P.arity → Finset ℂ}
      {v : ∀ i, Fin (Z i).unknowns → ℂ → Vec}
      {g : ∀ i, Fin (Z i).equations → ℂ →₀ (Vec →L[ℝ] ℝ)},
      P.IsStar X Q Z y lam ρ Λ η R eU eQ → 0 ≤ η → 0 < L → 2 * max A 1 * Real.exp L ≤ Real.exp Λ →
      4 * Real.exp L ≤ d * Real.exp Λ → ContDiff ℝ ∞ R.frame →
      (∀ j, ContinuousOn (R.image j) upperHalf) →
      (∀ i, (Y i).Nonempty ∧ (Y i).card ≤ N ∧ ∀ x ∈ Y i, x.im < 0 ∧ ‖x‖ ≤ A) →
      (∀ i, ((Z i).bordered (Y i) δ (v i) (g i)).HasBorderIn (Metric.closedBall 0 A)) →
      BorderedOperator.IsPatched (P.bordered X (endWeight X δ 0) f) (starPieces Y δ v g y lam)
        (starOperator X δ f (starPieces Y δ v g y lam) R eU) P.puncture ρ L (weightRatio N₁ δ)
          (c * η) := by
  obtain ⟨c, hc₁, hcG⟩ := exists_isNear_centre A₀
  have hκ : 1 ≤ weightRatio N₁ δ :=
    ScaledHalfPlane.one_le_weightRatio (hX.1.1.card_pos.trans_le (by lia)) hδ
  have hκB : 0 ≤ weightRatio N₁ δ ^ 3 * B := by positivity
  refine ⟨c + weightRatio N₁ δ ^ 3 * B, by linarith, fun {Q Z y lam ρ Λ η L R eU eQ Y v g}
    h hη hL hΛ hΛd hR hRi hY hv => ?_⟩
  have hL' : L ≤ Λ := le_of_mul_exp_le hΛ
  have hrep := h.isReplacement hX hP hΛ hΛd hd.le (fun i a ha => hc.le_norm_sub a (.inr ha) i)
    fun i => ⟨(hY i).1, fun x hx => ((hY i).2.2 x hx).2⟩
  have hN₂ : (starOperator X δ f (starPieces Y δ v g y lam) R eU).marks.card ≤ N₁ :=
    card_marks_starOperator_le (fun i => (hY i).2.1) hN
  have hEρ (i : Fin P.arity) : 0 < Real.exp L * ρ i := mul_pos (Real.exp_pos L) (h.radius_pos i)
  have hρd (i : Fin P.arity) : 4 * (Real.exp L * ρ i) ≤ d := h.radius_le hΛd hd.le i
  have hKx {i : Fin P.arity} {z : ℂ} (hz : z ∈ K) : Real.exp L * ρ i ≤ ‖z - P.puncture i‖ := by
    linarith [hc.le_norm_sub_of_mem hX hz i, hρd i, hEρ i]
  have hn₀ : (P.bordered X (endWeight X δ 0) f).IsNear
      (starOperator X δ f (starPieces Y δ v g y lam) R eU)
      {z | ∀ i, Real.exp (-L) * ρ i < ‖z - P.puncture i‖} (weightRatio N₁ δ) (c * η) :=
    hcG h hX hη (le_trans (by gcongr; linarith [le_max_right A 1]) hΛ) hF hR fun z hz hz' =>
      hrep.compare_outer hX.1.1 (by lia) hN₂ hδ hz' hz
  refine ⟨fun i => (hX.2 _).2 ⟨i, rfl⟩, h.radius_pos, fun i j hij => ?_,
    hn₀.mono Subset.rfl (by nlinarith), fun i => ?_, ⟨fun j z hz hzO => ?_, fun j z hz i =>
      hKx (hc.support_subset j hz)⟩, fun i => ⟨fun j z hz hzO => ?_, fun j z hz => ?_⟩, fun j => ?_,
    rfl⟩
  · have h₁ := hc.le_norm_sub _ (.inr ((hX.2 _).2 ⟨i, rfl⟩)) j fun h' =>
      hij (hP (Complex.ofReal_injective h'))
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h₁
    linarith [hρd i, hρd j]
  · exact h.isNear_piece (by positivity) hL' i fun z hz hz' =>
      hrep.compare_inner hL.le (Finset.card_image_le.trans ((hY i).2.1.trans
        (by nlinarith [i.pos]))) hN₂ hδ hz' hz
  · exact (hc.image_eq_zero j z hz fun h' => hzO fun i => hKx h').self_of_nhds
  · have h₁ := (hv i).1 j _ (ScaledHalfPlane.mapsTo_affine (h.lam_pos i) (y i) hz) fun h' =>
      (h.lt_norm_div hΛ (not_le.1 hzO)).not_ge (mem_closedBall_zero_iff.1 h')
    change (lam i ^ δ * (lam i)⁻¹) • v i j ((z - y i) / lam i) = 0
    rw [show v i j ((z - y i) / lam i) = 0 from h₁, smul_zero]
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support (Finsupp.support_smul hz))
    have h₁ := h.two_mul_norm_le hΛ (i := i) (mem_closedBall_zero_iff.1 ((hv i).2 j hw))
    exact (by linarith [norm_nonneg (lam i * w + y i - P.puncture i : ℂ)] :
      ‖(lam i * w + y i - P.puncture i : ℂ)‖ ≤ Real.exp (-L) * ρ i)
  · rcases j with j | j
    · have hR₁ : IsMarking (starOperator X δ f (starPieces Y δ v g y lam) R eU).marks :=
        ⟨ScaledHalfPlane.replacedPoints_nonempty hX.1.1 hrep.nonempty, fun x hx =>
          (h.im_neg_and_norm_le hX hc hL hΛ (fun i => (hY i).2.2) x hx).1.le⟩
      obtain ⟨_, hw⟩ := Gluing.isWeight_endWeight hR₁ δ 0
      have hD : ∀ z ∈ upperHalf, z ∉ K → R.image (eU (toLex (.inl j))) z - P.image j z = 0 :=
        fun z hz hzK => by
          have h₁ := hc.image_eq_zero j z hz hzK
          rw [h.image_eq_zero j z h₁, h₁.self_of_nhds]
          exact sub_zero _
      refine (hn₀.eLpNorm_scale_smul_le h₀ hR₁ hw hκ (((hRi _).mono sdiff_subset).sub
        (h₀.continuousOn_vector j)) fun z hz hzO => hD z hz fun hzK => hzO fun i => ?_).trans ?_
      · exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (Real.exp_lt_exp.2 (by linarith))
          (h.radius_pos i)) (hKx hzK)
      · refine (mul_le_mul_right (hc.eLpNorm_le _ η hη (h.norm_image_sub_le j) hD) _).trans ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by nlinarith)
    · simp [starOperator, EndProblem.bordered]

/-- The border of a star lives in a bounded set. -/
theorem IsStar.hasBorderIn_starOperator (h : P.IsStar X Q Z y lam ρ Λ η R eU eQ)
    (hX : P.IsMarkedBy X) (hc : P.IsCentre X δ f K d B) (hL : 0 ≤ L) (hΛ : L ≤ Λ)
    (hv : ∀ i, (starPieces Y δ v g y lam i).HasBorderIn
      {z | ‖z - P.puncture i‖ ≤ Real.exp (-L) * ρ i}) :
    (starOperator X δ f (starPieces Y δ v g y lam) R eU).HasBorderIn (Metric.ball 0 (d⁻¹ + 2)) := by
  have h₁ (i : Fin P.arity) {z : ℂ} (hz : ‖z - P.puncture i‖ ≤ Real.exp (-L) * ρ i) :
      z ∈ Metric.ball 0 (d⁻¹ + 2) := by
    have h₂ : Real.exp (-L) * ρ i ≤ 1 := (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.2 (by linarith)) (h.radius_pos i).le).trans (h.outer i)
    rw [mem_ball_zero_iff]
    linarith [hc.norm_le _ (.inr ((hX.2 _).2 ⟨i, rfl⟩)),
      norm_le_norm_add_norm_sub' z (P.puncture i)]
  have h₂ {z : ℂ} (hz : z ∈ K) : z ∈ Metric.ball 0 (d⁻¹ + 2) := by
    rw [mem_ball_zero_iff]
    linarith [hc.norm_le z (.inl hz)]
  refine ⟨fun j z hz hz' => ?_, fun j z hz => ?_⟩
  · rcases j with j | ⟨i, j⟩
    · exact h.image_eq_zero j z (hc.image_eq_zero j z hz fun h' => hz' (h₂ h'))
    · exact (hv i).1 j z hz fun h' => hz' (h₁ i h')
  · rcases j with j | ⟨i, j⟩
    · exact h₂ (hc.support_subset j hz)
    · exact h₁ i ((hv i).2 j hz)

/-- The frame of a star is tame for its marked points. -/
theorem IsStar.isTameFrame_starOperator (h : P.IsStar X Q Z y lam ρ Λ η R eU eQ)
    (hX : P.IsMarkedBy X) (hP : Function.Injective P.puncture) {A₀ : ℝ}
    (hF : IsTameFrame X A₀ P.frame) (hc : P.IsCentre X δ f K d B) (hd : 0 < d) (hδ : 0 ≤ δ)
    (hN : X.card + P.arity * N ≤ N₁) (hη : 0 ≤ η) (hη₁ : η ≤ 1) (hηA : 4 * A₀ * η ≤ 1) (hL : 0 < L)
    (hΛ : 2 * max A 1 * Real.exp L ≤ Real.exp Λ) (hΛd : 4 * Real.exp L ≤ d * Real.exp Λ)
    (hR : ContDiff ℝ ∞ R.frame) (hZ : ∀ i, IsTameFrame (Y i) A (Z i).frame)
    (hY : ∀ i, (Y i).Nonempty ∧ (Y i).card ≤ N ∧ ∀ x ∈ Y i, x.im < 0 ∧ ‖x‖ ≤ A) :
    IsTameFrame (starOperator X δ f (starPieces Y δ v g y lam) R eU).marks
      (weightRatio N₁ δ * (2 * |A₀| + |A| + 1)) R.frame := by
  have hκ : 1 ≤ weightRatio N₁ δ :=
    ScaledHalfPlane.one_le_weightRatio (hX.1.1.card_pos.trans_le (by lia)) hδ
  have hN₂ : (starOperator X δ f (starPieces Y δ v g y lam) R eU).marks.card ≤ N₁ :=
    card_marks_starOperator_le (fun i => (hY i).2.1) hN
  have hrep := h.isReplacement hX hP hΛ hΛd hd.le (fun i a ha => hc.le_norm_sub a (.inr ha) i)
    fun i => ⟨(hY i).1, fun x hx => ((hY i).2.2 x hx).2⟩
  have hm (s : ℝ) : (s : ℂ) ∉ (starOperator X δ f (starPieces Y δ v g y lam) R eU).marks :=
    fun hs => (h.im_neg_and_norm_le hX hc hL hΛ (fun i => (hY i).2.2) s hs).1.ne
      (Complex.ofReal_im s)
  refine h.isTameFrame hX hF hR hZ (fun i x hx => ((hY i).2.2 x hx).1) hL (le_of_mul_exp_le hΛ) hη
    hη₁ hηA hκ (fun s hs => (hrep.compare_outer hX.1.1 (by lia) hN₂ hδ hs fun h' => ?_).2.1)
    fun i s hs => (hrep.compare_inner hL.le (Finset.card_image_le.trans ((hY i).2.1.trans
      (by nlinarith [i.pos]))) hN₂ hδ hs fun h' => ?_).2.1
  · obtain h' | h' := Finset.mem_union.1 h'
    · obtain ⟨i, rfl⟩ := (hX.2 s).1 h'
      have h₁ := hs i
      rw [sub_self, norm_zero] at h₁
      exact h₁.not_ge (mul_pos (Real.exp_pos _) (h.radius_pos i)).le
    · exact hm s h'
  · obtain h' | h' := Finset.mem_union.1 h'
    · exact hm s (mem_replacedPoints.2 (.inr ⟨i, h'⟩))
    · exact hm s h'

end KnotContact.DiscProblem

end
