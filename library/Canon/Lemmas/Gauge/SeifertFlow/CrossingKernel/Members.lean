/-
The invariant kernel as holomorphic and antiholomorphic parts.
-/
import Canon.Lemmas.Gauge.SeifertFlow.CrossingKernel.Parts

/-!
# The equations on the parts

If the fibre components in the column `j` differ by `k` and the others by no integer, an invariant
pair lives in the column `j`. It is killed by the horizontal part exactly if its holomorphic parts
are covariantly holomorphic for the shifted lines and its antiholomorphic parts for the opposite
lines; conversely a pair with such entries is invariant and killed.

* `Gauge.SeifertFlow.isCovariantHolomorphicAt_holoParts`: the equations of a kernel element.
* `Gauge.SeifertFlow.liePair_eq_zero_of_entries`: pairs turning with the fibre are invariant.
* `Gauge.SeifertFlow.horizontalPart_eq_zero_of_entries`: the converse.
-/

open Set Function Filter Topology Manifold3.SeifertBlocks
open scoped Manifold ContDiff ComplexConjugate Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.SeifertFlow

/-- The conjugate of a covariantly antiholomorphic section is holomorphic for the opposite
line. -/
theorem isCovariantHolomorphicAt_neg_conj {n β : Fin 3 → ℤ} {S : ℂ → ℂ} {z : ℂ}
    (h : IsCovariantAntiholomorphicAt (connectionForm n β) S z) :
    IsCovariantHolomorphicAt (connectionForm (-n) β) (fun y => conj (S y)) z := by
  rw [show connectionForm (-n) β = fun y => -connectionForm n β y from
    funext (connectionForm_neg n β)]
  exact (isCovariantAntiholomorphicAt_iff_conj _ _ _).1 h

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  {B : Manifold3.SeifertBlocks o α β a b} (hβ : ∀ i, 0 < β i)
  {n n' : Fin 3 → Fin 2 → ℤ} {c c' : Fin 2 → ℝ} {G G' : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ}
  (hG : IsPantsFrame α β a b n G) (hG' : IsPantsFrame α β a b n' G')
  {f f' : skewHermitianForms (𝓡 3) M} (hf : HasReading B G (lineForm α β n c) f.1)
  (hf' : HasReading B G' (lineForm α β n' c') f'.1)
  (hF : ∀ (x : M) (v : TangentSpace (𝓡 3) x),
    twistedCurvature (matrixPair (𝓡 3) M (f, f')).1 x ((B.fibreData hβ).field x) v = 0)
  (hΦ : Manifold.IsSmoothForm (𝓡 3) (matrixPair (𝓡 3) M (f, f')).1)
  {v : valuedForms (𝓡 3) M MatrixValues 1 × valuedForms (𝓡 3) M MatrixValues 3}
  {j : Fin 2} {k : ℤ}

include hG hG' hf hf' in
/-- The equations on the slices of four invariant readings. -/
theorem slice_equations {sh sf su sw : ℝ × ℂ → MatrixValues}
    (hh : IsInvariantReading B (matrixPair (𝓡 3) M (f, f')).1 sh)
    (hf₀ : IsInvariantReading B (matrixPair (𝓡 3) M (f, f')).1 sf)
    (hu : IsInvariantReading B (matrixPair (𝓡 3) M (f, f')).1 su)
    (hw : IsInvariantReading B (matrixPair (𝓡 3) M (f, f')).1 sw) {i : Fin 2}
    (hk : c i - c' j = k) {z : ℂ} (hz : z ∈ ({0, 1}ᶜ : Set ℂ))
    (e1 : ∀ u : ℂ, chartDeriv B (matrixPair (𝓡 3) M (f, f')).1 sh ((0 : ℝ), z) ((0 : ℝ), u) =
      chartDeriv B (matrixPair (𝓡 3) M (f, f')).1 sf ((0 : ℝ), z) ((0 : ℝ), Complex.I * u))
    (e2 : chartDeriv B (matrixPair (𝓡 3) M (f, f')).1 sw ((0 : ℝ), z) ((0 : ℝ), 1) =
      chartDeriv B (matrixPair (𝓡 3) M (f, f')).1 su ((0 : ℝ), z) ((0 : ℝ), Complex.I))
    (e3 : chartDeriv B (matrixPair (𝓡 3) M (f, f')).1 su ((0 : ℝ), z) ((0 : ℝ), 1) +
      chartDeriv B (matrixPair (𝓡 3) M (f, f')).1 sw ((0 : ℝ), z) ((0 : ℝ), Complex.I) = 0) :
    (IsCovariantHolomorphicAt (connectionForm (entryLine α n n' k i j) β)
        (fun y => sliceEntry G G' i j sh y + Complex.I * sliceEntry G G' i j sf y) z ∧
      IsCovariantHolomorphicAt (connectionForm (entryLine α n n' k i j) β)
        (fun y => sliceEntry G G' i j su y + -Complex.I * sliceEntry G G' i j sw y) z) ∧
      IsCovariantHolomorphicAt (connectionForm (-entryLine α n n' k i j) β)
        (fun y => conj (sliceEntry G G' i j sh y + -Complex.I * sliceEntry G G' i j sf y)) z ∧
      IsCovariantHolomorphicAt (connectionForm (-entryLine α n n' k i j) β)
        (fun y => conj (sliceEntry G G' i j su y + - -Complex.I * sliceEntry G G' i j sw y)) z := by
  have hp : ((0 : ℝ), z).2 ∈ ({0, 1}ᶜ : Set ℂ) := hz
  have key : ∀ {s : ℝ × ℂ → MatrixValues},
      IsInvariantReading B (matrixPair (𝓡 3) M (f, f')).1 s →
      DifferentiableAt ℝ (sliceEntry G G' i j s) z ∧ ∀ u : ℂ,
        frameEntry (G ((0 : ℝ), z)) (G' ((0 : ℝ), z)) i j
            (chartDeriv B (matrixPair (𝓡 3) M (f, f')).1 s ((0 : ℝ), z) ((0 : ℝ), u)) =
          covariantDeriv (connectionForm (entryLine α n n' k i j) β)
            (sliceEntry G G' i j s) z u := fun {s} hs => by
    have hy := differentiableAt_sliceEntry hG hG' hz (hs.differentiableAt _ hp) i j
    refine ⟨hy, fun u => ?_⟩
    rw [frameEntry_chartDeriv_of_exp hG hG' hf hf' hk hp (hs.differentiableAt _ hp) hy
      (fun q hq => hs.frameEntry_eq hG hG' hf hf' hk hq)]
    simp
  obtain ⟨dh, kh⟩ := key hh
  obtain ⟨df, kf⟩ := key hf₀
  obtain ⟨du, ku⟩ := key hu
  obtain ⟨dv, kv⟩ := key hw
  have E : ∀ {X X' : MatrixValues}, X = X' → frameEntry (G ((0 : ℝ), z)) (G' ((0 : ℝ), z)) i j X =
      frameEntry (G ((0 : ℝ), z)) (G' ((0 : ℝ), z)) i j X' :=
    fun h => by rw [h]
  obtain ⟨a1, a2⟩ := (covariantDeriv_rotate_iff
    (connectionForm (entryLine α n n' k i j) β) df dh).1
    fun u => (kh u).symm.trans ((E (e1 u)).trans (kf _))
  obtain ⟨b1, b2⟩ := (covariantDeriv_closed_coclosed_iff
    (connectionForm (entryLine α n n' k i j) β) du dv).1
    ⟨sub_eq_zero.2 ((kv _).symm.trans ((E e2).trans (ku _))),
      (congrArg₂ (· + ·) (ku _).symm (kv _).symm).trans
        ((map_add _ _ _).symm.trans ((E e3).trans (map_zero _)))⟩
  refine ⟨⟨a1, b1⟩, isCovariantHolomorphicAt_neg_conj a2, isCovariantHolomorphicAt_neg_conj ?_⟩
  simp only [neg_neg]
  exact b2

include hG hG' hf hf' in
/-- **The equations of a kernel element.** Its parts are covariantly holomorphic for the shifted
lines and their opposites. -/
theorem isCovariantHolomorphicAt_holoParts
    (hv : ((B.fibreData hβ).circleCalculus hF hΦ).liePair v = 0)
    (hh : ((B.fibreData hβ).circleCalculus hF hΦ).horizontalPart v = 0) {i : Fin 2}
    (hk : c i - c' j = k) {z : ℂ} (hz : z ∈ ({0, 1}ᶜ : Set ℂ)) :
    (IsCovariantHolomorphicAt (connectionForm (entryLine α n n' k i j) β)
        (holoParts B hβ G G' j v i).1 z ∧
      IsCovariantHolomorphicAt (connectionForm (entryLine α n n' k i j) β)
        (holoParts B hβ G G' j v i).2 z) ∧
      IsCovariantHolomorphicAt (connectionForm (-entryLine α n n' k i j) β)
        (antiParts B hβ G G' j v i).1 z ∧
      IsCovariantHolomorphicAt (connectionForm (-entryLine α n n' k i j) β)
        (antiParts B hβ G G' j v i).2 z := by
  have hp : ((0 : ℝ), z).2 ∈ ({0, 1}ᶜ : Set ℂ) := hz
  obtain ⟨e1, e2, e3⟩ := (horizontalPart_chart_eq_zero_iff hβ hF hΦ
    (B.isStarInvariant_fibreData hβ hF hΦ) hv hp).1 (by rw [hh]; exact ⟨rfl, rfl⟩)
  exact slice_equations hG hG' hf hf' (isInvariantReading_chartFunction hβ hF hΦ hv)
    (isInvariantReading_chartValue hβ hF hΦ hv ((1 : ℝ), 0))
    (isInvariantReading_chartLift hβ hF hΦ hv 1)
    (isInvariantReading_chartLift hβ hF hΦ hv Complex.I) hk hz e1 e2 e3

section Converse

variable {H F U V : Fin 2 → ℂ → ℂ}
  (dH : ∀ i, ∀ z ∈ ({0, 1}ᶜ : Set ℂ), DifferentiableAt ℝ (H i) z)
  (dF : ∀ i, ∀ z ∈ ({0, 1}ᶜ : Set ℂ), DifferentiableAt ℝ (F i) z)
  (dU : ∀ i, ∀ z ∈ ({0, 1}ᶜ : Set ℂ), DifferentiableAt ℝ (U i) z)
  (dV : ∀ i, ∀ z ∈ ({0, 1}ᶜ : Set ℂ), DifferentiableAt ℝ (V i) z)
  (eH : ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1}ᶜ : Set ℂ) → ∀ i l : Fin 2,
    frameEntry (G p) (G' p) i l (densityReading B hβ v.2 p) =
      if l = j then Complex.exp (-(k * p.1 : ℝ) * Complex.I) * H i p.2 else 0)
  (eη : ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1}ᶜ : Set ℂ) → ∀ (u : ℝ × ℂ) (i l : Fin 2),
    frameEntry (G p) (G' p) i l (chartValue B v.1.1 u p) =
      if l = j then Complex.exp (-(k * p.1 : ℝ) * Complex.I) *
        ((chartForm α β p.2 u : ℝ) * F i p.2 + u.2.re * U i p.2 + u.2.im * V i p.2) else 0)
  (hk : ∀ i, c i - c' j = k)

include hG hG' hf hf' hk in
/-- The twisted derivative of a reading which turns with the fibre in the column `j`. -/
theorem frameEntry_chartDeriv_column {s : ℝ × ℂ → MatrixValues} {y : Fin 2 → ℂ → ℂ}
    (hs : ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1}ᶜ : Set ℂ) → DifferentiableAt ℝ s p)
    (hy : ∀ i, ∀ z ∈ ({0, 1}ᶜ : Set ℂ), DifferentiableAt ℝ (y i) z)
    (he : ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1}ᶜ : Set ℂ) → ∀ i l : Fin 2,
      frameEntry (G p) (G' p) i l (s p) =
        if l = j then Complex.exp (-(k * p.1 : ℝ) * Complex.I) * y i p.2 else 0)
    {p : ℝ × ℂ} (hp : p.2 ∈ ({0, 1}ᶜ : Set ℂ)) (u : ℝ × ℂ) (i l : Fin 2) :
    frameEntry (G p) (G' p) i l (chartDeriv B (matrixPair (𝓡 3) M (f, f')).1 s p u) =
      if l = j then Complex.exp (-(k * p.1 : ℝ) * Complex.I) *
        covariantDeriv (connectionForm (entryLine α n n' k i j) β) (y i) p.2 u.2 else 0 := by
  by_cases hl : l = j
  · subst hl
    rw [if_pos rfl]
    exact frameEntry_chartDeriv_of_exp hG hG' hf hf' (hk i) hp (hs p hp) (hy i _ hp)
      (fun q hq => (he q hq i l).trans (if_pos rfl)) u
  · have hz : (fun q => frameEntry (G q) (G' q) i l (s q)) =ᶠ[𝓝 p] fun _ => 0 :=
      eventually_of_mem (((toFinite ({0, 1} : Set ℂ)).isClosed.isOpen_compl.preimage
        continuous_snd).mem_nhds hp) fun q hq => (he q hq i l).trans (if_neg hl)
    rw [if_neg hl, frameEntry_chartDeriv hG hG' hf hf' hp (hs p hp), hz.fderiv_eq, hz.eq_of_nhds]
    simp

include hG hG' hf hf' hk dH dF dU dV eH eη in
/-- **Invariance.** A pair whose entries turn with the fibre in the column `j` is killed by the
Lie derivative. -/
theorem liePair_eq_zero_of_entries :
    ((B.fibreData hβ).circleCalculus hF hΦ).liePair v = 0 := by
  have hunit : ∀ {p : ℝ × ℂ}, p.2 ∈ ({0, 1}ᶜ : Set ℂ) → ∀ {X X' : MatrixValues},
      (∀ i l, frameEntry (G p) (G' p) i l X = frameEntry (G p) (G' p) i l X') → X = X' :=
    fun {p} hp => eq_of_frameEntry_eq (hG.mem_unitaryGroup p.1 p.2 hp)
      (hG'.mem_unitaryGroup p.1 p.2 hp)
  have h1 : ((B.fibreData hβ).circleCalculus hF hΦ).lie 0 v.1 = 0 := by
    refine Subtype.ext (B.eq_zero_of_forall_chart hβ
      (((B.fibreData hβ).circleCalculus hF hΦ).lie 0 v.1).2 fun p hp => ?_)
    refine ContinuousAlternatingMap.ext fun w => ?_
    obtain ⟨u, hu⟩ : ∃ u : ℝ × ℂ, chartVector B p u = w 0 :=
      (B.bijective_mfderiv_chart hβ hp).2 (w 0)
    rw [show w = ![chartVector B p u] from funext fun i => by fin_cases i; exact hu.symm]
    refine (lie_chart hβ hF hΦ v.1 hp u).trans (hunit hp fun i l => ?_)
    have hy : ∀ i, ∀ z ∈ ({0, 1}ᶜ : Set ℂ), DifferentiableAt ℝ
        (fun y => ((chartForm α β y u : ℝ) : ℂ) * F i y + u.2.re * U i y + u.2.im * V i y) z :=
      fun i z hz => by
        obtain ⟨h0, h1⟩ : z ≠ 0 ∧ z ≠ 1 := by simpa using hz
        have hA : DifferentiableAt ℝ (fun y => connectionForm α β y u.2) z :=
          ((contDiffAt_connectionForm h0 h1).differentiableAt (by simp)).clm_apply
            (differentiableAt_const _)
        simp only [chartForm, _root_.add_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
        exact (((Complex.ofRealCLM.differentiableAt.comp z (hA.const_add u.1)).mul (dF i z hz)).add
          ((dU i z hz).const_mul _)).add ((dV i z hz).const_mul _)
    rw [frameEntry_chartDeriv_column hG hG' hf hf' hk
      (fun q hq => (contDiffAt_chartValue hβ v.1.2 u hq).differentiableAt (by simp)) hy
      (fun q hq i l => eη q hq u i l) hp]
    simp
  have h2 : ((B.fibreData hβ).circleCalculus hF hΦ).lie 2 v.2 = 0 := by
    have h0 : ((B.fibreData hβ).circleCalculus hF hΦ).lieZero
        (((B.fibreData hβ).circleCalculus hF hΦ).star 3 0 v.2) = 0 := by
      refine Subtype.ext (B.eq_zero_of_forall_chart hβ
        (((B.fibreData hβ).circleCalculus hF hΦ).lieZero
          (((B.fibreData hβ).circleCalculus hF hΦ).star 3 0 v.2)).2 fun p hp =>
            FibreData.ext_zero ?_)
      refine (lieZero_chart hβ hF hΦ _ hp).trans (hunit hp fun i l => ?_)
      rw [frameEntry_chartDeriv_column hG hG' hf hf' hk
        (fun q hq => (contDiffAt_chartFunction hβ
          (((B.fibreData hβ).circleCalculus hF hΦ).star 3 0 v.2).2 hq).differentiableAt (by simp))
        dH eH hp]
      simp
    rw [← ((B.fibreData hβ).circleCalculus hF hΦ).star_star 3 0
        (((B.fibreData hβ).circleCalculus hF hΦ).lie 2 v.2) rfl,
      ← (B.isStarInvariant_fibreData hβ hF hΦ).lieZero_star, h0, map_zero]
  exact Prod.ext h1 h2

include hG hG' hf hf' hk dH dF dU dV eH eη in
/-- **The converse.** With holomorphic combinations the pair is killed by the horizontal part. -/
theorem horizontalPart_eq_zero_of_entries
    (hol : ∀ i, ∀ z ∈ ({0, 1}ᶜ : Set ℂ),
      (IsCovariantHolomorphicAt (connectionForm (entryLine α n n' k i j) β)
          (fun y => H i y + Complex.I * F i y) z ∧
        IsCovariantAntiholomorphicAt (connectionForm (entryLine α n n' k i j) β)
          (fun y => H i y + -Complex.I * F i y) z) ∧
        IsCovariantHolomorphicAt (connectionForm (entryLine α n n' k i j) β)
          (fun y => U i y + -Complex.I * V i y) z ∧
        IsCovariantAntiholomorphicAt (connectionForm (entryLine α n n' k i j) β)
          (fun y => U i y + Complex.I * V i y) z) :
    ((B.fibreData hβ).circleCalculus hF hΦ).horizontalPart v = 0 := by
  have hv := liePair_eq_zero_of_entries hβ hG hG' hf hf' hF hΦ dH dF dU dV eH eη hk
  have hC := B.isStarInvariant_fibreData hβ hF hΦ
  have eF : ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1}ᶜ : Set ℂ) → ∀ i l : Fin 2,
      frameEntry (G p) (G' p) i l (chartValue B v.1.1 ((1 : ℝ), 0) p) =
        if l = j then Complex.exp (-(k * p.1 : ℝ) * Complex.I) * F i p.2 else 0 :=
    fun p hp i l => (eη p hp _ i l).trans (by simp [chartForm])
  have eL : ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1}ᶜ : Set ℂ) → ∀ (x : ℂ) (i l : Fin 2),
      frameEntry (G p) (G' p) i l (chartLift B v.1.1 x p) =
        if l = j then Complex.exp (-(k * p.1 : ℝ) * Complex.I) *
          (x.re * U i p.2 + x.im * V i p.2) else 0 := fun p hp x i l => by
    rw [chartLift, map_sub, map_smul, eη p hp, eF p hp]
    split_ifs <;> simp [chartForm, Complex.real_smul]
    ring
  have point : ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1}ᶜ : Set ℂ) →
      (((B.fibreData hβ).circleCalculus hF hΦ).horizontalPart v).1.1 (B.chart p) = 0 ∧
        (((B.fibreData hβ).circleCalculus hF hΦ).horizontalPart v).2.1 (B.chart p) = 0 := by
    intro p hp
    have hunit : ∀ {X X' : MatrixValues},
        (∀ i l, frameEntry (G p) (G' p) i l X = frameEntry (G p) (G' p) i l X') → X = X' :=
      eq_of_frameEntry_eq (hG.mem_unitaryGroup p.1 p.2 hp) (hG'.mem_unitaryGroup p.1 p.2 hp)
    have kH := fun u i l => frameEntry_chartDeriv_column hG hG' hf hf' hk
      (fun q hq => (contDiffAt_chartFunction hβ
        (((B.fibreData hβ).circleCalculus hF hΦ).star 3 0 v.2).2 hq).differentiableAt (by simp))
      dH eH hp u i l
    have kF := fun u i l => frameEntry_chartDeriv_column hG hG' hf hf' hk
      (fun q hq => (contDiffAt_chartValue hβ v.1.2 ((1 : ℝ), 0) hq).differentiableAt (by simp))
      dF eF hp u i l
    have kU := fun u i l => frameEntry_chartDeriv_column hG hG' hf hf' hk
      (fun q hq => differentiableAt_chartLift hβ v.1.2 1 hq)
      dU (fun q hq i l => (eL q hq 1 i l).trans (by simp)) hp u i l
    have kV := fun u i l => frameEntry_chartDeriv_column hG hG' hf hf' hk
      (fun q hq => differentiableAt_chartLift hβ v.1.2 Complex.I hq)
      dV (fun q hq i l => (eL q hq Complex.I i l).trans (by simp)) hp u i l
    have hh : ∀ i, _ := fun i => (covariantDeriv_rotate_iff
      (connectionForm (entryLine α n n' k i j) β) (dF i _ hp) (dH i _ hp)).2 (hol i _ hp).1
    have hc := fun i => (covariantDeriv_closed_coclosed_iff
      (connectionForm (entryLine α n n' k i j) β) (dU i _ hp) (dV i _ hp)).2 (hol i _ hp).2
    refine (horizontalPart_chart_eq_zero_iff hβ hF hΦ hC hv hp).2
      ⟨fun u => hunit fun i l => ?_, hunit fun i l => ?_, hunit fun i l => ?_⟩
    · rw [kH, kF]
      split_ifs
      · rw [hh i u]
      · rfl
    · rw [kV, kU]
      split_ifs
      · rw [sub_eq_zero.1 (hc i).1]
      · rfl
    · rw [map_add, map_zero, kU, kV]
      split_ifs
      · rw [← mul_add, (hc i).2, mul_zero]
      · rw [add_zero]
  refine Prod.ext (Subtype.ext (B.eq_zero_of_forall_chart hβ ?_ fun p hp => (point p hp).1))
    (Subtype.ext (B.eq_zero_of_forall_chart hβ ?_ fun p hp => (point p hp).2))
  · exact (((B.fibreData hβ).circleCalculus hF hΦ).horizontalPart v).1.2
  · exact (((B.fibreData hβ).circleCalculus hF hΦ).horizontalPart v).2.2

end Converse

end Gauge.SeifertFlow

end
