/-
The numbers of solutions of two families which agree far out are homotopic.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrix
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Paths
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.SidesOfFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.GluedSigns

/-!
# Comparison of families

Let two families of metrics and perturbations on a bordism have the same parameters and agree far
out.  They are joined by a homotopy, and the solutions over its boundary are those of the two
families.  So the difference of their numbers is homotopic to zero.  The homotopy is the number of
the solutions over the interior.

## Main definitions

* `FurtherProofs.InstantonKnot.Bordism.SignSystem`: orientations for all families on a bordism.
* `FurtherProofs.InstantonKnot.Bordism.boundarySign`,
  `FurtherProofs.InstantonKnot.Bordism.homotopySign`: the signs of boundaries.
* `FurtherProofs.InstantonKnot.Bordism.ComparisonLaws`: what the comparison uses of the analysis.

## Main result

* `FurtherProofs.InstantonKnot.Bordism.ComparisonLaws.exists_sub_eq`: **the homotopy**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter Metric Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.Bordism

variable {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- Coherent orientations for all families on a bordism with the ends `W`.  The incoming ends have
the order `r`, the outgoing ones the order `r'`. -/
abbrev SignSystem (W : F.Ends (slice N N') (endSign ι κ)) (Q : Perturbation F)
    (o₀ : ∀ N : FloerSlice, N.datum.Signs) (r : ι → ℕ) (r' : κ → ℕ) : Type _ :=
  W.SignSystem Q (Sum.elim r r') (fun e => (Sum.elim N N' e).degree)
    fun e => o₀ (Sum.elim N N' e)

variable {W : F.Ends (slice N N') (endSign ι κ)} {Q : Perturbation F}
  {o₀ : ∀ N : FloerSlice, N.datum.Signs} {r : ι → ℕ} {r' : κ → ℕ}

/-- The sign of the boundary formula for families with parameters in `Λ`. -/
def boundarySign (Λ : Type) [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] : ℤ :=
  productSign Unit ℝ * (-1) ^ finrank ℝ Λ

/-- The sign of the boundary of a homotopy between families with parameters in `Λ`. -/
def homotopySign (Λ : Type) [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] : ℤ :=
  lastSign Λ * lastSign Unit * boundarySign (Λ × ℝ)

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

open Classical in
/-- **What the comparison of families uses** of the analysis of the equation: the boundary formula,
and regular families with values in `𝒟` which do not change where they are regular already. -/
structure ComparisonLaws (σ : SignSystem W Q o₀ r r')
    (𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))) : Prop where
  isPathClosed : Q.IsPathClosed 𝒟
  number_level_eq : ∀ {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    {P : Family F Λ} (hP : P.IsOver W Q) {φ : Λ → ℝ} {c : ℝ}, ContDiff ℝ ∞ φ → 0 < c →
      IsCompact {l | φ l ≤ c} →
      let P' := P.problem fun _ _ => ()
      (∀ x, P'.IsRegularTo {z | z.2 ∈ W.withLimits x ∧ φ z.1 ≤ c} 1) →
      (∀ x, (P'.level (fun l _ => φ l) 0).IsRegularTo {z | z.2 ∈ W.withLimits x} 0) → ∀ x y,
        Finite (Quotient ((P'.level (fun l _ => φ l) 0).setoid
          (W.ofDimension P' (limits x y) 1))) ∧
        let K : Entries N N' := entries (σ.signs hP) P' {l | φ l < 0}
        ((P'.level (fun l _ => φ l) 0).number {z | z.2 ∈ W.withLimits (limits x y)}
          (σ.signs hP (limits x y)).sgn : ℂ) =
            boundarySign Λ *
              (K.differentialRight r x y + (-1) ^ (finrank ℝ Λ + 1) * K.differentialLeft r' x y)
  exists_isRegularTo : ∀ {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [FiniteDimensional ℝ Λ] {P₀ : Family F Λ}, P₀.IsIn W Q 𝒟 → ∀ {U V : Set Λ}, IsOpen U →
      IsCompact (closure U) → IsOpen V → frontier U ⊆ V → ∀ {k : ℤ}, k ≤ 1 →
      (∀ x, (P₀.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ V} k) →
      ∃ P : Family F Λ, P.IsIn W Q 𝒟 ∧ (∃ K ⊆ U, IsCompact K ∧ ∀ l ∉ K, P.AgreesAt l P₀ l) ∧
        ∀ x, (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ closure U} k

omit [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ] [BoundarylessManifold I M]
  [SigmaCompactSpace M] [T2Space M] in
/-- Where a family does not depend on the last parameter it is regular if the family without this
parameter is. -/
theorem isRegularTo_singleton {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {R : Family F (Λ × ℝ)} {P : Family F Λ} {z : Λ × ℝ}
    (h : ∀ᶠ m in 𝓝 z, R.AgreesAt m P m.1) {S : Set (M → FormSpace)} {k : ℤ}
    (hr : (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ S} k) {A : M → FormSpace} (hA : A ∈ S) :
    (R.problem fun _ _ => ()).IsRegularTo {(z, A)} (k + 1) := by
  have h1 : (R.problem fun _ _ => ()).AgreesNear ((P.problem fun _ _ => ()).comp Prod.fst) z :=
    h.mono fun m hm => ⟨hm.1, hm.2, rfl⟩
  exact h1.isRegularTo_iff.2 (hr.mono (singleton_subset_iff.2 hA))

omit [DecidableEq κ] [Fintype κ] in
private theorem differentialRight_smul (a : ℂ) (K : Entries N N') (x y) :
    (a • K).differentialRight r x y = a * K.differentialRight r x y := by
  simp [Entries.differentialRight, signedSum, Finset.mul_sum, mul_left_comm]

omit [DecidableEq ι] [Fintype ι] in
private theorem differentialLeft_smul (a : ℂ) (K : Entries N N') (x y) :
    (a • K).differentialLeft r' x y = a * K.differentialLeft r' x y := by
  simp [Entries.differentialLeft, signedSum, Finset.mul_sum, mul_left_comm]

variable {σ : SignSystem W Q o₀ r r'} {𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))}
  (h : ComparisonLaws σ 𝒟)
include h

namespace ComparisonLaws

/-- **The boundary of a homotopy** `R` between the families `P 1` and `P (-1)`. -/
theorem sub_eq_of_homotopy {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [FiniteDimensional ℝ Λ] {R : Family F (Λ × ℝ)} (hR : R.IsOver W Q) {P : ℤˣ → Family F Λ}
    (hP : ∀ i, (P i).IsOver W Q)
    (hRP : ∀ i l, ∀ᶠ m in 𝓝 (l, ((i : ℤ) : ℝ)), R.AgreesAt m (P i) m.1)
    (hRr : ∀ x, (R.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x} 1) {ρ : ℝ}
    (hρ : 0 < ρ)
    (hd : ∀ x, ∀ z ∈ (R.problem fun _ _ => ()).solutions {z | z.2 ∈ W.withLimits x}, ∀ d ≤ 1,
      (R.problem fun _ _ => ()).HasDimension z d → ‖z.1.1‖ < ρ)
    (hd0 : ∀ x, ∀ z ∈ (R.problem fun _ _ => ()).solutions {z | z.2 ∈ W.withLimits x},
      (R.problem fun _ _ => ()).HasDimension z 0 → |z.1.2| < 1) (x y) :
    (∀ i, ((P i).problem fun _ _ => ()).IsCounted {z | z.2 ∈ W.withLimits (limits x y)} fun z =>
      (σ.signs (hP i) (limits x y)).sgn z (((P i).problem fun _ _ => ()).linearization z)) ∧
    let K : Entries N N' := fun x y => σ.number hR univ (limits x y)
    (σ.number (hP 1) univ (limits x y) : ℂ) - σ.number (hP (-1)) univ (limits x y) =
      homotopySign Λ *
        (K.differentialRight r x y + (-1) ^ finrank ℝ Λ * K.differentialLeft r' x y) := by
  let f : ContDiffBump (0 : Λ) := ⟨ρ, ρ + 1, hρ, by linarith⟩
  let g (l : Λ) : ℝ := 2 * (1 - f l)
  have h3 (x) : ∀ z ∈ (R.problem fun _ _ => ()).solutions {z | z.2 ∈ W.withLimits x}, ∀ d ≤ 1,
      (R.problem fun _ _ => ()).HasDimension z d → g =ᶠ[𝓝 z.1.1] 0 := by
    intro z hz d hd1 hzd
    have h4 := hd x z hz d hd1 hzd
    filter_upwards [continuous_norm.continuousAt.eventually_lt_const h4] with l hl
    have h4 : f l = 1 := f.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hl.le)
    simp [g, h4]
  have h4 : ContDiff ℝ ∞ fun z : Λ × ℝ => g z.1 + z.2 ^ 2 - 1 := by
    have h4 : ContDiff ℝ ∞ fun z : Λ × ℝ => f z.1 := f.contDiff.comp contDiff_fst
    exact ((contDiff_const.mul (contDiff_const.sub h4)).add (contDiff_snd.pow 2)).sub contDiff_const
  have h5 : IsCompact {z : Λ × ℝ | g z.1 + z.2 ^ 2 - 1 ≤ 1 / 2} := by
    refine ((isCompact_closedBall (0 : Λ) (ρ + 1)).prod (isCompact_closedBall (0 : ℝ)
      2)).of_isClosed_subset (isClosed_le h4.continuous continuous_const) fun z hz => ?_
    have hz : 2 * (1 - f z.1) + z.2 ^ 2 - 1 ≤ 1 / 2 := hz
    refine ⟨?_, mem_closedBall_zero_iff.2 (abs_le_of_sq_le_sq (by
      linarith [f.le_one (x := z.1)]) zero_le_two)⟩
    by_contra hc
    rw [f.zero_of_le_dist (not_le.1 hc).le] at hz
    nlinarith
  have h6 (i : ℤˣ) (l : Λ) : (R.problem fun _ _ => ()).AgreesNear
      (((P i).problem fun _ _ => ()).comp Prod.fst) (l, ((i : ℤ) : ℝ)) :=
    (hRP i l).mono fun m hm => ⟨hm.1, hm.2, rfl⟩
  have h7 (i : ℤˣ) (x) : ((P i).problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x} 0 :=
    fun z hz => (h6 i z.1).isRegularTo_iff (k := 0) (A := z.2).1
      ((hRr x).mono (singleton_subset_iff.2 hz.2)) z ⟨hz.1, rfl⟩
  obtain ⟨h7, h8⟩ := h.number_level_eq hR h4 one_half_pos h5
    (fun x => (hRr x).mono fun z hz => hz.1) (fun x => Problem.isRegularTo_level
      (P := fun i => (P i).problem fun _ _ => ()) h6 (h3 x) fun i => h7 i x) x y
  obtain ⟨h9, h10⟩ := σ.number_level_eq hR hP hRP _ (h3 _) h7
  refine ⟨h9, ?_⟩
  intro K
  have h11 : ((lastSign Λ * lastSign Unit : ℤ) : ℂ) * (lastSign Λ * lastSign Unit : ℤ) = 1 := by
    rcases lastSign_eq Λ with h | h <;> rcases lastSign_eq Unit with h' | h' <;> simp [h, h']
  have h12 : entries (σ.signs hR) (R.problem fun _ _ => ()) {z | g z.1 + z.2 ^ 2 - 1 < 0} =
      fun x y => (σ.number hR univ (limits x y) : ℂ) := by
    funext x y
    refine congrArg _ (σ.number_congr hR (U' := univ) fun z hz hz0 => ⟨fun _ => trivial,
      fun _ => ?_⟩)
    have h13 : g z.1.1 = 0 := (h3 _ z hz 0 zero_le_one hz0).self_of_nhds
    have h14 := (sq_lt_one_iff_abs_lt_one z.1.2).2 (hd0 _ z hz hz0)
    show g z.1.1 + z.1.2 ^ 2 - 1 < 0
    linarith
  rw [h10, h12, finrank_prod, finrank_self, add_assoc, pow_add, one_add_one_eq_two, neg_one_sq,
    mul_one, Int.cast_mul, Int.cast_sub] at h8
  rw [homotopySign, Int.cast_mul, mul_assoc]
  exact ((mul_assoc _ _ _).symm.trans ((congrArg (· * _) h11).trans (one_mul _))).symm.trans
    (congrArg _ h8)

variable {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  {P : ℤˣ → Family F Λ} (hP : ∀ i, (P i).IsIn W Q 𝒟)

/-- **The numbers of solutions of two families which agree far out** are homotopic. -/
theorem exists_sub_eq {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hPP : ∀ l, ρ < ‖l‖ → (P (-1)).AgreesAt l (P 1) l)
    (hr : ∀ i x, ((P i).problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x} 0)
    (hd : ∀ i x, ∀ z ∈ ((P i).problem fun _ _ => ()).solutions {z | z.2 ∈ W.withLimits x},
      ((P i).problem fun _ _ => ()).HasDimension z 0 → ‖z.1‖ ≤ ρ) :
    ∃ K : Entries N N', ∀ x y,
      (σ.number (hP 1).toIsOver univ (limits x y) : ℂ) -
          σ.number (hP (-1)).toIsOver univ (limits x y) =
        K.differentialRight r x y + (-1) ^ finrank ℝ Λ * K.differentialLeft r' x y := by
  obtain ⟨R₀, hR₀, hR₀'⟩ := Family.exists_homotopy h.isPathClosed (hP (-1)) (hP 1) hρ hPP
  -- near the boundary the homotopy is one of the two families
  have h1 (i : ℤˣ) {z : Λ × ℝ} (hz : 1 / 2 < (i : ℤ) * z.2 ∨ ρ + 1 < ‖z.1‖) :
      ∀ᶠ m in 𝓝 z, R₀.AgreesAt m (P i) m.1 := by
    have h2 : ∀ᶠ m : Λ × ℝ in 𝓝 z, 1 / 2 < (i : ℤ) * m.2 ∨ ρ + 1 < ‖m.1‖ := by
      have h3 : Continuous fun m : Λ × ℝ => ((i : ℤ) : ℝ) * m.2 := by fun_prop
      exact hz.elim (fun hz => (h3.continuousAt.eventually_const_lt hz).mono fun _ => .inl)
        fun hz => (continuous_fst.norm.continuousAt.eventually_const_lt hz).mono fun _ => .inr
    refine h2.mono fun m hm => ?_
    rcases Int.units_eq_one_or i with rfl | rfl
    · exact (hR₀' m.1 m.2).2 (hm.imp (fun h => by simpa using h.le) le_of_lt)
    · exact (hR₀' m.1 m.2).1 (hm.imp (fun h => by
        rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at h
        linarith) le_of_lt)
  let U : Set (Λ × ℝ) := ball 0 (ρ + 3 / 2) ×ˢ ball 0 (3 / 4)
  let V : Set (Λ × ℝ) := (closedBall 0 (ρ + 1) ×ˢ closedBall 0 (1 / 2))ᶜ
  have hU : IsOpen U := isOpen_ball.prod isOpen_ball
  have hUc : IsCompact (closure U) := ((isCompact_closedBall _ _).prod
    (isCompact_closedBall _ _)).closure_of_subset (prod_mono ball_subset_closedBall
      ball_subset_closedBall)
  have hV : IsOpen V := (isClosed_closedBall.prod isClosed_closedBall).isOpen_compl
  have hUV {z : Λ × ℝ} (hz : z ∉ U) : z ∈ V := fun hc => hz ⟨closedBall_subset_ball
    (by linarith) hc.1, closedBall_subset_ball (by norm_num) hc.2⟩
  have h2 {z : Λ × ℝ} (hz : z ∈ V) : ∃ i : ℤˣ, 1 / 2 < (i : ℤ) * z.2 ∨ ρ + 1 < ‖z.1‖ := by
    by_cases hz' : ρ + 1 < ‖z.1‖
    · exact ⟨1, .inr hz'⟩
    have h3 : 1 / 2 < |z.2| := by
      by_contra! h3
      exact hz ⟨mem_closedBall_zero_iff.2 (not_lt.1 hz'), mem_closedBall_zero_iff.2 h3⟩
    rcases lt_abs.1 h3 with h3 | h3
    · exact ⟨1, .inl (by simpa using h3)⟩
    · exact ⟨-1, .inl (by simpa using h3)⟩
  obtain ⟨R, hR, ⟨K, hKU, hK, hRK⟩, hRr⟩ := h.exists_isRegularTo hR₀ hU hUc hV
    (fun z hz => hUV (hU.frontier_eq ▸ hz).2) le_rfl fun x z hz => by
      obtain ⟨i, hi⟩ := h2 hz.2.2
      exact isRegularTo_singleton (h1 i hi) (hr i x) hz.2.1 z ⟨hz.1, rfl⟩
  have h3 (i : ℤˣ) {z : Λ × ℝ} (hz : z ∉ K) (hi : 1 / 2 < (i : ℤ) * z.2 ∨ ρ + 1 < ‖z.1‖) :
      ∀ᶠ m in 𝓝 z, R.AgreesAt m (P i) m.1 := by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hz, h1 i hi] with m hm hm'
    exact (hRK m hm).trans hm'
  have h4 (i : ℤˣ) (l : Λ) : ∀ᶠ m in 𝓝 (l, ((i : ℤ) : ℝ)), R.AgreesAt m (P i) m.1 := by
    have h4 : ((i : ℤ) : ℝ) * (i : ℤ) = 1 ∧ ‖((i : ℤ) : ℝ)‖ = 1 := by
      rcases Int.units_eq_one_or i with rfl | rfl <;> norm_num
    refine h3 i (fun hc => ?_) (.inl (by rw [h4.1]; norm_num))
    have h5 := mem_ball_zero_iff.1 (hKU hc).2
    rw [h4.2] at h5
    norm_num at h5
  have h5 (x) : (R.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x} 1 := by
    intro z hz
    by_cases hzU : z.1 ∈ U
    · exact hRr x z ⟨hz.1, hz.2, subset_closure hzU⟩
    · obtain ⟨i, hi⟩ := h2 (hUV hzU)
      exact isRegularTo_singleton (h3 i (fun hc => hzU (hKU hc)) hi) (hr i x) hz.2 z ⟨hz.1, rfl⟩
  refine ⟨(homotopySign Λ : ℂ) • fun x y => (σ.number hR.toIsOver univ (limits x y) : ℂ),
    fun x y => ?_⟩
  have h7 := h.sub_eq_of_homotopy hR.toIsOver (fun i => (hP i).toIsOver) h4 h5 (ρ := ρ + 2)
    (by linarith) (fun x z hz d hd1 hzd => ?_) (fun x z hz hz0 => ?_) x y
  · rw [differentialRight_smul, differentialLeft_smul, mul_left_comm, ← mul_add]
    exact h7.2
  · by_contra! hc
    have h7 : (R.problem fun _ _ => ()).AgreesNear (((P 1).problem fun _ _ => ()).comp Prod.fst)
        (z.1.1, z.1.2) := (h3 1 (z := z.1) (fun hz => by
      linarith [mem_ball_zero_iff.1 (hKU hz).1]) (.inr (by linarith))).mono
        fun m hm => ⟨hm.1, hm.2, rfl⟩
    have h8 := h7.hasDimension_iff.1 ((sub_add_cancel d 1).symm ▸ hzd)
    have h9 : (z.1.1, z.2) ∈ ((P 1).problem fun _ _ => ()).solutions
        {z | z.2 ∈ W.withLimits x} := ⟨h7.isSolution_iff.1 hz.1, hz.2⟩
    obtain rfl : d = 1 := by linarith [(hr 1 x).nonneg h9 h8 (by linarith)]
    linarith [hd 1 x _ h9 h8]
  · by_contra! hc
    have hzU : z.1 ∉ U := fun hz => by
      have h7 : |z.1.2| < 3 / 4 := mem_ball_zero_iff.1 hz.2
      linarith
    obtain ⟨i, hi⟩ := h2 (hUV hzU)
    have h7 : (R.problem fun _ _ => ()).AgreesNear (((P i).problem fun _ _ => ()).comp Prod.fst)
        (z.1.1, z.1.2) := (h3 i (fun hz => hzU (hKU hz)) hi).mono fun m hm => ⟨hm.1, hm.2, rfl⟩
    have h8 := h7.hasDimension_iff.1 ((sub_add_cancel (0 : ℤ) 1).symm ▸ hz0)
    linarith [(hr i x).nonneg (z := (z.1.1, z.2)) ⟨h7.isSolution_iff.1 hz.1, hz.2⟩ h8 (by norm_num)]

end ComparisonLaws

end FurtherProofs.InstantonKnot.Bordism
