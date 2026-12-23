/-
The ends of a Riemannian manifold, begun later.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Clock
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.EndNeck
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.CloseCuts
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.EndNeck

/-!
# Cuts of later ends

The ends of a manifold may begin later.  An end which is cut far out is cut at nearly the same place
as the later end.  So orientations which are compatible with glueing are so for the later ends.

## Main definition

* `FurtherProofs.Orbifold.MetricFrame.End.later Ψ hR`: the end `Ψ` from the time `R` on.

## Main results

* `FurtherProofs.Orbifold.IsEndSystem.later`: the later ends make up the manifold far out.
* `FurtherProofs.Orbifold.IsEndSystem.eventually_isClose_later`: the places of the cuts.
* `FurtherProofs.Orbifold.IsEndSystem.isGlued_later`,
  `FurtherProofs.Orbifold.IsEndSystem.isGlued_swap_later`: orientations which are compatible
  with glueing.
* `FurtherProofs.Orbifold.IsEndSystem.isGlued_of_later`,
  `FurtherProofs.Orbifold.IsEndSystem.isGlued_swap_of_later`: the converse.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Manifold MeasureTheory
open FurtherProofs.PropertyP (lateTime lateTime_of_ge lateTime_nonpos lateTime_of_nonpos
  lateTime_lt_iff monotone_lateTime neckLeft neckLeft_eq_one neckLeft_eq_zero)

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (IsExhausting IsSplitting Orientation Pieces)

open FurtherProofs.InstantonKnot (abs_deriv_neckLeft_le neckSlope neckSlope_nonneg)

open FurtherProofs.InstantonKnot (translate)

section Cut

/-- The cut-off of a neck varies slowly. -/
private theorem abs_neckLeft_sub_le (x y : ℝ) :
    |neckLeft x - neckLeft y| ≤ neckSlope * |x - y| := by
  have h1 : Differentiable ℝ neckLeft := PropertyP.contDiff_neckLeft.differentiable (by simp)
  exact convex_univ.norm_image_sub_le_of_norm_deriv_le (fun z _ => h1 z)
    (fun z _ => abs_deriv_neckLeft_le z) (mem_univ y) (mem_univ x)

/-- The places of the cuts of an end and of the end which begins later by the time `R`. -/
private theorem abs_neckLeft_late_sub_le {R r : ℝ} (hR : 0 ≤ R) (hr : 0 < r) (hRr : 2 * R ≤ r)
    (t : ℝ) :
    |neckLeft ((lateTime (t - R - 1) - r) / r) -
      neckLeft ((lateTime (t - 1) - (r + R / 2)) / (r + R / 2))| ≤ neckSlope * (R / r) ∧
    |neckLeft (-(lateTime (t - R - 1) - r) / r) -
      neckLeft (-(lateTime (t - 1) - (r + R / 2)) / (r + R / 2))| ≤ neckSlope * (R / r) := by
  have h0 : 0 ≤ neckSlope * (R / r) := mul_nonneg neckSlope_nonneg (by positivity)
  have hr' : 0 < r + R / 2 := by positivity
  generalize ha : (lateTime (t - R - 1) - r) / r = a
  generalize hb : (lateTime (t - 1) - (r + R / 2)) / (r + R / 2) = b
  rw [neg_div, neg_div, ha, hb]
  rw [sub_div, div_self hr.ne', sub_eq_iff_eq_add] at ha
  rw [sub_div, div_self hr'.ne', sub_eq_iff_eq_add] at hb
  rcases lt_or_ge t (R + 3) with ht | ht
  · have h1 : a ≤ -1 := by
      have h1 := div_nonpos_of_nonpos_of_nonneg (lateTime_nonpos (t := t - R - 1) (by linarith))
        hr.le
      linarith
    have h2 : b ≤ -1 / 2 := by
      have h2 : lateTime (t - 1) ≤ R := (monotone_lateTime (by linarith : t - 1 ≤ R + 2)).trans_eq
        (by rw [lateTime_of_ge (by linarith), add_sub_cancel_right])
      have h3 : lateTime (t - 1) / (r + R / 2) ≤ 1 / 2 := by
        rw [div_le_iff₀ hr']
        linarith
      linarith
    rw [neckLeft_eq_one (by linarith), neckLeft_eq_one h2, neckLeft_eq_zero (by linarith),
      neckLeft_eq_zero (by linarith)]
    simpa using h0
  · rw [lateTime_of_ge (by linarith)] at ha hb
    rcases le_or_gt t (R + 3 + 4 * r) with h4 | h4
    · have h5 : |a - b| ≤ R / r := by
        have h6 : a - b = R * (t - R - 3 - 2 * r) / (2 * r * (r + R / 2)) := by
          have h7 : a - b = (t - R - 1 - 2) / r - (t - 1 - 2) / (r + R / 2) := by linarith
          rw [h7]
          field_simp
          ring
        rw [h6, abs_div, abs_of_pos (by positivity : 0 < 2 * r * (r + R / 2)),
          div_le_div_iff₀ (by positivity) hr, abs_mul, abs_of_nonneg hR]
        have h7 : |t - R - 3 - 2 * r| ≤ 2 * r := abs_le.2 ⟨by linarith, by linarith⟩
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hR
        exact (mul_le_mul h7 (by linarith) hr.le (by positivity)).trans_eq rfl
      refine ⟨(abs_neckLeft_sub_le _ _).trans (mul_le_mul_of_nonneg_left h5 neckSlope_nonneg),
        (abs_neckLeft_sub_le _ _).trans (mul_le_mul_of_nonneg_left ?_ neckSlope_nonneg)⟩
      rwa [neg_sub_neg, abs_sub_comm]
    · have h5 : 1 ≤ a := by
        have h5 : 2 ≤ (t - R - 1 - 2) / r := by
          rw [le_div_iff₀ hr]
          linarith
        linarith
      have h6 : 1 ≤ b := by
        have h5 : 2 ≤ (t - 1 - 2) / (r + R / 2) := by
          rw [le_div_iff₀ hr']
          linarith
        linarith
      rw [neckLeft_eq_zero (by linarith), neckLeft_eq_zero (by linarith),
        neckLeft_eq_one (by linarith), neckLeft_eq_one (by linarith)]
      simpa using h0

end Cut

section Glued

variable {E F Z E₁ F₁ Z₁ E₂ F₂ Z₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Z] [NormedAddCommGroup E₁]
  [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [TopologicalSpace Z₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  [TopologicalSpace Z₂] {D : Z → E →L[ℝ] F} {D₁ : Z₁ → E₁ →L[ℝ] F₁} {D₂ : Z₂ → E₂ →L[ℝ] F₂}
  {P P' : Ioi (0 : ℝ) → Pieces E F (E₁ × E₂) (F₁ × F₂)} {χ : Z₁ → Z₂ → ℤ} {o : Orientation D}
  {o₁ : Orientation D₁} {o₂ : Orientation D₂} {R : ℝ}

/-- The place on an end where a later end is cut at the place `r`. -/
private def later (hR : 0 ≤ R) (r : Ioi (0 : ℝ)) : Ioi (0 : ℝ) := ⟨r + R / 2, mem_Ioi.2
  (add_pos_of_pos_of_nonneg (mem_Ioi.1 r.2) (by positivity))⟩

private theorem tendsto_later (hR : 0 ≤ R) : Tendsto (later hR) atTop atTop :=
  tendsto_atTop_mono (fun r => Subtype.coe_le_coe.1
    (le_add_of_nonneg_right (by positivity : 0 ≤ R / 2))) tendsto_id

/-- All places far out are places where a later end is cut. -/
private theorem eventually_of_later (hR : 0 ≤ R) {p : Ioi (0 : ℝ) → Prop}
    (h : ∀ᶠ r in atTop, p (later hR r)) : ∀ᶠ r in atTop, p r := by
  obtain ⟨r, hr⟩ := eventually_atTop.1 h
  refine eventually_atTop.2 ⟨later hR r, fun r' hr' => ?_⟩
  have h1 : (r : ℝ) ≤ r' - R / 2 := le_sub_iff_add_le.2 hr'
  obtain ⟨r'', h2, rfl⟩ : ∃ r'', r ≤ r'' ∧ later hR r'' = r' :=
    ⟨⟨r' - R / 2, mem_Ioi.2 ((mem_Ioi.1 r.2).trans_le h1)⟩, h1, Subtype.ext (sub_add_cancel _ _)⟩
  exact hr r'' h2

/-- The differences of the cuts tend to zero. -/
private theorem eventually_isClose (hR : 0 ≤ R)
    (hPP' : ∀ r r' : Ioi (0 : ℝ), (r' : ℝ) = r + R / 2 → 2 * R ≤ r → (P r').IsClose (P' r)
      (2 * (2 * (neckSlope * (R / r)) + neckSlope / r' + neckSlope / r))) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ r in atTop, (P (later hR r)).IsClose (P' r) η := by
  have hr : Tendsto (fun r : Ioi (0 : ℝ) => (r : ℝ)) atTop atTop := (map_val_Ioi_atTop 0).le
  have hψ : Tendsto (fun r => (later hR r : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ hr
  have h1 : Tendsto (fun r : Ioi (0 : ℝ) => 2 * (2 * (neckSlope * (R / r)) +
      neckSlope / later hR r + neckSlope / r)) atTop (𝓝 (2 * (2 * (neckSlope * 0) + 0 + 0))) :=
    (((((hr.const_div_atTop R).const_mul neckSlope).const_mul 2).add
      (hψ.const_div_atTop neckSlope)).add (hr.const_div_atTop neckSlope)).const_mul 2
  filter_upwards [h1.eventually_le_const (by simpa using hη), hr.eventually_ge_atTop (2 * R)]
    with r h2 h3
  have h4 := hPP' r (later hR r) rfl h3
  exact ⟨fun u => (h4.1 u).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg u)),
    fun u => (h4.2 u).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg u)),
    fun u => (h4.3 u).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg u)),
    fun u => (h4.4 u).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg u))⟩

/-- Operators which split far out on the later end split far out on the end. -/
private theorem isSplitting_late {U U' : Ioi (0 : ℝ) → E →L[ℝ] F} {S : E₁ × E₂ →L[ℝ] F₁ × F₂}
    (h : IsSplitting atTop P' U S) (hP' : IsExhausting atTop P') (hR : 0 ≤ R)
    (hU : ∀ r r' : Ioi (0 : ℝ), (r' : ℝ) = r + R / 2 → U' r' = U r)
    (hPP' : ∀ r r' : Ioi (0 : ℝ), (r' : ℝ) = r + R / 2 → 2 * R ≤ r → (P r').IsClose (P' r)
      (2 * (2 * (neckSlope * (R / r)) + neckSlope / r' + neckSlope / r))) :
    IsSplitting atTop P U' S := by
  intro ε hε
  refine eventually_of_later hR ((h.of_isClose hP' (fun η hη => eventually_isClose hR hPP' hη) ε
    hε).mono fun r hr => ?_)
  rwa [hU r _ rfl]

/-- Orientations which are compatible with glueing if the end is cut a little later. -/
private theorem isGlued_late [CompleteSpace E] [CompleteSpace F]
    (h : InstantonKnot.Orientation.IsGlued atTop P (fun _ => χ) (fun _ => o) o₁ o₂)
    (hP : IsExhausting atTop P) (hR : 0 ≤ R)
    (hPP' : ∀ r r' : Ioi (0 : ℝ), (r' : ℝ) = r + R / 2 → 2 * R ≤ r → (P r').IsClose (P' r)
      (2 * (2 * (neckSlope * (R / r)) + neckSlope / r' + neckSlope / r))) :
    InstantonKnot.Orientation.IsGlued atTop P' (fun _ => χ) (fun _ => o) o₁ o₂ :=
  InstantonKnot.Orientation.IsGlued.of_isClose (P := fun r => P (later hR r))
    (fun z₁ z₂ p₁ q₁ p₂ q₂ S₁ S₂ h₁ h₂ hS₁ hS₂ => (h z₁ z₂ p₁ q₁ p₂ q₂ S₁ S₂ h₁ h₂ hS₁ hS₂).imp
      fun _ h => ⟨h.1, (tendsto_later hR).eventually h.2⟩)
    ⟨hP.exists_isBoundedBy.imp fun _ h => (tendsto_later hR).eventually h,
      fun w => (hP.tendsto_glueF w).comp (tendsto_later hR),
      fun φ => (hP.tendsto_comp φ).comp (tendsto_later hR)⟩
    fun _ hη => eventually_isClose hR hPP' hη

/-- Orientations which are compatible with glueing if the end is cut a little earlier. -/
private theorem isGlued_of_late [CompleteSpace E] [CompleteSpace F]
    (h : InstantonKnot.Orientation.IsGlued atTop P' (fun _ => χ) (fun _ => o) o₁ o₂)
    (hP' : IsExhausting atTop P') (hR : 0 ≤ R)
    (hPP' : ∀ r r' : Ioi (0 : ℝ), (r' : ℝ) = r + R / 2 → 2 * R ≤ r → (P r').IsClose (P' r)
      (2 * (2 * (neckSlope * (R / r)) + neckSlope / r' + neckSlope / r))) :
    InstantonKnot.Orientation.IsGlued atTop P (fun _ => χ) (fun _ => o) o₁ o₂ :=
  have h1 := h.of_isClose (P' := fun r => P (later hR r)) hP' fun _ hη =>
    (eventually_isClose hR hPP' hη).mono fun _ h => h.symm
  fun z₁ z₂ p₁ q₁ p₂ q₂ S₁ S₂ h₁ h₂ hS₁ hS₂ => (h1 z₁ z₂ p₁ q₁ p₂ q₂ S₁ S₂ h₁ h₂ hS₁ hS₂).imp
    fun _ h => ⟨h.1, eventually_of_later hR h.2⟩

end Glued

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {n : ℕ} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {T : MetricFrame I M (n + 1)} {κ : Type*} {τ : M → ℝ} {Φ : κ → T.End J} {R : ℝ} (hR : 0 ≤ R)

namespace MetricFrame.End

open FurtherProofs.InstantonKnot (IsExhausting IsSplitting Orientation Pieces)

open FurtherProofs.InstantonKnot (abs_deriv_neckLeft_le neckSlope neckSlope_nonneg)

open FurtherProofs.InstantonKnot (translate)

variable (Ψ : T.End J)

private theorem sign_mul_add_mul (R t : ℝ) : Ψ.sign * (t + Ψ.sign * R) = Ψ.sign * t + R := by
  rw [mul_add, ← mul_assoc, Ψ.sign_mul_self, one_mul]

/-- The end from the time `R` on. -/
def later : T.End J :=
  { Ψ with
    map := ((translate Ψ.Slice (Ψ.sign * R)).trans Ψ.map).restrOpen {p | 0 < Ψ.sign * p.1}
      (isOpen_lt continuous_const (by fun_prop))
    mem_source_map := fun p => and_iff_right_of_imp fun hp => ⟨trivial, (Ψ.mem_source_map _).2 <| by
      change 0 < Ψ.sign * p.1 at hp
      change 0 < Ψ.sign * (p.1 + Ψ.sign * R)
      rw [Ψ.sign_mul_add_mul]
      positivity⟩
    isIdentification := (((Ψ.frame.isIdentification_translate _).trivial (V := ℝ)).trans
      Ψ.isIdentification.trivial).restrOpen _ |>.toIsIdentification }

/-- Bundles on the end and on the later end. -/
theorem isIdentification_later {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {F : MetricBundle T V} {F' : MetricBundle Ψ.frame.cylinder V}
    (hF' : ∀ c, F'.IsIdentification F' (translate Ψ.Slice c)) (hF : F'.IsIdentification F Ψ.map) :
    F'.IsIdentification F (Ψ.later hR).map :=
  ((hF' _).trans hF).restrOpen (isOpen_lt continuous_const (by fun_prop))

end MetricFrame.End

namespace IsEndSystem

open FurtherProofs.InstantonKnot (IsExhausting IsSplitting Orientation Pieces)

open FurtherProofs.InstantonKnot (abs_deriv_neckLeft_le neckSlope neckSlope_nonneg)

open FurtherProofs.InstantonKnot (translate)

variable (h : IsEndSystem τ Φ)
include h

/-- The times on the later ends. -/
private theorem apply_later_map {k : κ} {p : ℝ × (Φ k).Slice} (hp : 0 < (Φ k).sign * p.1) :
    τ (((Φ k).later hR).map p) = (Φ k).sign * p.1 + R := by
  refine (h.apply_map k (p.1 + (Φ k).sign * R, p.2) (((Φ k).mem_source_map _).2 ?_)).trans
    ((Φ k).sign_mul_add_mul R p.1)
  rw [(Φ k).sign_mul_add_mul]
  positivity

/-- The points of an end which are on the later end. -/
theorem mem_target_later (k : κ) {y : M} :
    y ∈ ((Φ k).later hR).map.target ↔ y ∈ (Φ k).map.target ∧ R < τ y := by
  constructor
  · intro hy
    obtain ⟨p, hp, rfl⟩ : ∃ p, 0 < (Φ k).sign * p.1 ∧ ((Φ k).later hR).map p = y :=
      ⟨_, (((Φ k).later hR).mem_source_map _).1 (((Φ k).later hR).map.map_target hy),
        ((Φ k).later hR).map.right_inv hy⟩
    refine ⟨(Φ k).map.map_source (((Φ k).mem_source_map _).2 ?_), ?_⟩
    · change 0 < (Φ k).sign * (p.1 + (Φ k).sign * R)
      rw [(Φ k).sign_mul_add_mul]
      positivity
    · rw [h.apply_later_map hR hp]
      exact lt_add_of_pos_left R hp
  · rintro ⟨hy, hR'⟩
    obtain ⟨p, hp, rfl⟩ : ∃ p ∈ (Φ k).map.source, (Φ k).map p = y :=
      ⟨_, (Φ k).map.map_target hy, (Φ k).map.right_inv hy⟩
    rw [h.apply_map k p hp] at hR'
    have h1 : ((Φ k).later hR).map (p.1 - (Φ k).sign * R, p.2) = (Φ k).map p :=
      congrArg (fun t => (Φ k).map (t, p.2)) (sub_add_cancel p.1 _)
    rw [← h1]
    refine ((Φ k).later hR).map.map_source ((((Φ k).later hR).mem_source_map _).2 ?_)
    have h2 := (Φ k).sign_mul_add_mul R (p.1 - (Φ k).sign * R)
    rw [sub_add_cancel] at h2
    change 0 < (Φ k).sign * (p.1 - (Φ k).sign * R)
    linarith

/-- **The later ends** make up the manifold far out. -/
theorem later : IsEndSystem (fun x => τ x - R) fun k => (Φ k).later hR where
  contMDiff := h.contMDiff.sub contMDiff_const
  isCompact_le r := by simpa only [sub_le_iff_le_add] using h.isCompact_le (r + R)
  apply_map k p hp := sub_eq_of_eq_add
    (h.apply_later_map hR ((((Φ k).later hR).mem_source_map p).1 hp))
  iUnion_target := by
    ext x
    have h1 := Set.ext_iff.1 h.iUnion_target x
    simp only [mem_iUnion, h.mem_target_later hR, exists_and_right] at h1 ⊢
    rw [h1]
    change 0 < τ x ∧ R < τ x ↔ 0 < τ x - R
    rw [sub_pos]
    exact ⟨fun hx => hx.2, fun hx => ⟨hR.trans_lt hx, hx⟩⟩
  disjoint j k hjk := (h.disjoint hjk).mono (fun _ hy => ((h.mem_target_later hR j).1 hy).1)
    fun _ hy => ((h.mem_target_later hR k).1 hy).1

/-- The times on an end and on the later end. -/
private theorem exists_lateTimeOn_eq (k : κ) (y : M) : ∃ t,
    lateTimeOn τ Φ {k} y = lateTime (t - 1) ∧
      lateTimeOn (fun x => τ x - R) (fun k => (Φ k).later hR) {k} y = lateTime (t - R - 1) := by
  have h1 : y ∈ ⋃ j ∈ ({k} : Set κ), (Φ j).map.target ↔ y ∈ (Φ k).map.target := by
    rw [biUnion_singleton]
  have h2 : y ∈ ⋃ j ∈ ({k} : Set κ), ((Φ j).later hR).map.target ↔
      y ∈ (Φ k).map.target ∧ R < τ y := by
    rw [biUnion_singleton]
    exact h.mem_target_later hR k
  by_cases hy : y ∈ (Φ k).map.target
  · refine ⟨τ y, ?_, ?_⟩
    · rw [lateTimeOn, indicator_of_mem (h1.2 hy), add_sub_cancel_right]
    · by_cases hyR : R < τ y
      · rw [lateTimeOn, indicator_of_mem (h2.2 ⟨hy, hyR⟩), add_sub_cancel_right]
      · rw [lateTimeOn, indicator_of_notMem (fun h => hyR (h2.1 h).2),
          lateTime_of_nonpos (by linarith), zero_sub]
  · refine ⟨0, ?_, ?_⟩
    · rw [lateTimeOn, indicator_of_notMem (fun h => hy (h1.1 h)), lateTime_of_nonpos (by norm_num),
        zero_sub]
    · rw [lateTimeOn, indicator_of_notMem (fun h => hy (h2.1 h).1),
        lateTime_of_nonpos (by linarith), zero_sub]

private theorem neck_left_apply {k : κ} {r : ℝ} (hr : 0 < r) (x : M) :
    (h.neck k hr).left x = x := rfl

section Necks

variable (k : κ) (r r' : Ioi (0 : ℝ)) (hr' : (r' : ℝ) = r + R / 2)
include hr'

private theorem left_later : ∀ x ∈ ((h.later hR).neck k r.2).left.source,
    x ∈ (h.neck k r'.2).left.source ∧
      ((h.later hR).neck k r.2).left x = (h.neck k r'.2).left x := by
  intro x hx
  have hr0 : 0 < (r : ℝ) := r.2
  have hr0' : 0 < (r' : ℝ) := r'.2
  obtain ⟨t, h2, h3⟩ := h.exists_lateTimeOn_eq hR k x
  have hx : lateTime (t - R - 1) < 2 * r := h3.symm.trans_lt hx
  rw [lateTime_lt_iff (by positivity)] at hx
  refine ⟨h2.trans_lt (?_ : _ < 2 * (r' : ℝ)),
    ((h.later hR).neck_left_apply r.2 x).trans (h.neck_left_apply r'.2 x).symm⟩
  rw [lateTime_lt_iff (by positivity)]
  linarith

private theorem right_later : ∀ x ∈ ((h.later hR).neck k r.2).right.source,
    x ∈ (h.neck k r'.2).right.source ∧
      ((h.later hR).neck k r.2).right x = (h.neck k r'.2).right x := by
  intro p hp
  rw [((h.later hR).neck k r.2).isNeckHalf_right.source_eq] at hp
  rw [(h.neck k r'.2).isNeckHalf_right.source_eq]
  have hp : -(Φ k).sign * p.1 < 2 * r := hp
  refine ⟨(?_ : -(Φ k).sign * p.1 < 2 * r'), ?_⟩
  · linarith
  · refine congrArg (fun t => (Φ k).map (t, p.2)) ?_
    change p.1 + (Φ k).sign * (2 * r + 3) + (Φ k).sign * R = p.1 + (Φ k).sign * (2 * r' + 3)
    rw [hr']
    ring

private theorem abs_time_later_sub_le (hr : 2 * R ≤ r) (y : M) :
    |neckLeft (((h.later hR).neck k r.2).time y / r) - neckLeft ((h.neck k r'.2).time y / r')| ≤
        neckSlope * (R / r) ∧
      |neckLeft (-((h.later hR).neck k r.2).time y / r) -
        neckLeft (-(h.neck k r'.2).time y / r')| ≤ neckSlope * (R / r) := by
  obtain ⟨t, h2, h3⟩ := h.exists_lateTimeOn_eq hR k y
  have h4 := abs_neckLeft_late_sub_le hR r.2 hr t
  rw [← h2, ← h3, ← hr'] at h4
  exact h4

end Necks

variable [I.Boundaryless] [J.Boundaryless] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [MeasurableSpace E'] [BorelSpace E'] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F : MetricBundle T V} {W : Type*} [NormedAddCommGroup W]
  [NormedSpace ℝ W] {k : κ} {F' : MetricBundle (Φ k).frame.cylinder V}
  (hF' : ∀ c, F'.IsIdentification F' (translate (Φ k).Slice c))
  (hF : F'.IsIdentification F (Φ k).map) (hF₂ : F'.IsIdentification F ((Φ k).later hR).map)

/-- Ends are cut at nearly the same places as later ends. -/
private theorem isClose_later (r r' : Ioi (0 : ℝ)) (hr' : (r' : ℝ) = r + R / 2) (hr : 2 * R ≤ r) :
    (h.pieces k W hF' hF r').IsClose ((h.later hR).pieces k W hF' hF₂ r)
        (2 * (2 * (neckSlope * (R / r)) + neckSlope / r' + neckSlope / r)) ∧
      (h.piecesSwap k W hF' hF r').IsClose ((h.later hR).piecesSwap k W hF' hF₂ r)
        (2 * (2 * (neckSlope * (R / r)) + neckSlope / r' + neckSlope / r)) := by
  have h0 : 0 ≤ neckSlope * (R / r) := mul_nonneg neckSlope_nonneg (div_nonneg hR (le_of_lt r.2))
  have h1 := h.left_later hR k r r' hr'
  have h2 := h.right_later hR k r r' hr'
  have h3 := h.abs_time_later_sub_le hR k r r' hr' hr
  refine ⟨LongNeck.isClose_pieces h1 h2 h0 (fun y => (h3 y).1) fun y => (h3 y).2,
    LongNeck.isClose_pieces (X := (h.neck k r'.2).swap)
      (X₂ := ((h.later hR).neck k r.2).swap) h2 h1 h0 (fun y => (h3 y).2) fun y => ?_⟩
  have h5 := (h3 y).1
  rw [← neg_neg (LongNeck.time _ y), ← neg_neg ((h.neck k r'.2).time y)] at h5
  exact h5

/-- **The later end is cut at nearly the same places** as the end. -/
theorem eventually_isClose_later {η : ℝ} (hη : 0 < η) : ∀ᶠ r : Ioi (0 : ℝ) in atTop,
    ∀ r' : Ioi (0 : ℝ), (r' : ℝ) = r + R / 2 →
      (h.pieces k W hF' hF r').IsClose ((h.later hR).pieces k W hF' hF₂ r) η := by
  filter_upwards [eventually_isClose hR
    (fun r r' hr' hr => (h.isClose_later (W := W) hR hF' hF hF₂ r r' hr' hr).1) hη] with r hr r' hr'
  obtain rfl : Orbifold.later hR r = r' := Subtype.ext hr'.symm
  exact hr

/-- **Operators which split far out** on the later end split far out on the end. -/
theorem isSplitting_of_later {U U' : Ioi (0 : ℝ) → F.jets →L[ℝ] Lp W 2 T.volume}
    {S : F.jets × F'.jets →L[ℝ] Lp W 2 T.volume × Lp W 2 (Φ k).frame.cylinder.volume}
    (hS : IsSplitting atTop ((h.later hR).pieces k W hF' hF₂) U S)
    (hU : ∀ r r' : Ioi (0 : ℝ), (r' : ℝ) = r + R / 2 → U' r' = U r) :
    IsSplitting atTop (h.pieces k W hF' hF) U' S :=
  isSplitting_late hS ((h.later hR).isExhausting_pieces k W hF' hF₂) hR hU fun r r' hr' hr =>
    (h.isClose_later hR hF' hF hF₂ r r' hr' hr).1

variable [CompleteSpace W] {Z Z₁ Z₂ : Type*} [TopologicalSpace Z] [TopologicalSpace Z₁]
  [TopologicalSpace Z₂] {D : Z → F.jets →L[ℝ] Lp W 2 T.volume}
  {D₁ : Z₁ → F.jets →L[ℝ] Lp W 2 T.volume}
  {D₂ : Z₂ → F'.jets →L[ℝ] Lp W 2 (Φ k).frame.cylinder.volume} {o : Orientation D}
  {o₁ : Orientation D₁} {o₂ : Orientation D₂}

/-- **Orientations which are compatible with glueing** on an end are so on the later end. -/
theorem isGlued_later {χ : Z₁ → Z₂ → ℤ}
    (hG : InstantonKnot.Orientation.IsGlued atTop (h.pieces k W hF' hF) (fun _ => χ) (fun _ => o) o₁
        o₂) :
    InstantonKnot.Orientation.IsGlued atTop ((h.later hR).pieces k W hF' hF₂) (fun _ => χ)
        (fun _ => o) o₁ o₂ :=
  isGlued_late hG (h.isExhausting_pieces k W hF' hF) hR fun r r' hr' hr =>
    (h.isClose_later hR hF' hF hF₂ r r' hr' hr).1

/-- The same with the cylinder in the first place. -/
theorem isGlued_swap_later {χ : Z₂ → Z₁ → ℤ}
    (hG : InstantonKnot.Orientation.IsGlued atTop (h.piecesSwap k W hF' hF) (fun _ => χ)
        (fun _ => o) o₂ o₁) :
    InstantonKnot.Orientation.IsGlued atTop ((h.later hR).piecesSwap k W hF' hF₂) (fun _ => χ)
        (fun _ => o) o₂
      o₁ :=
  isGlued_late hG (h.isExhausting_piecesSwap k W hF' hF) hR fun r r' hr' hr =>
    (h.isClose_later hR hF' hF hF₂ r r' hr' hr).2

/-- **Orientations which are compatible with glueing** on the later end are so on the end. -/
theorem isGlued_of_later {χ : Z₁ → Z₂ → ℤ}
    (hG : InstantonKnot.Orientation.IsGlued atTop ((h.later hR).pieces k W hF' hF₂) (fun _ => χ)
        (fun _ => o) o₁ o₂) :
    InstantonKnot.Orientation.IsGlued atTop (h.pieces k W hF' hF) (fun _ => χ) (fun _ => o) o₁ o₂ :=
  isGlued_of_late hG ((h.later hR).isExhausting_pieces k W hF' hF₂) hR fun r r' hr' hr =>
    (h.isClose_later hR hF' hF hF₂ r r' hr' hr).1

/-- The same with the cylinder in the first place. -/
theorem isGlued_swap_of_later {χ : Z₂ → Z₁ → ℤ}
    (hG : InstantonKnot.Orientation.IsGlued atTop ((h.later hR).piecesSwap k W hF' hF₂)
        (fun _ => χ) (fun _ => o) o₂ o₁) :
    InstantonKnot.Orientation.IsGlued atTop (h.piecesSwap k W hF' hF) (fun _ => χ) (fun _ => o) o₂
      o₁ :=
  isGlued_of_late hG ((h.later hR).isExhausting_piecesSwap k W hF' hF₂) hR fun r r' hr' hr =>
    (h.isClose_later hR hF' hF hF₂ r r' hr' hr).2

end IsEndSystem

end FurtherProofs.Orbifold
