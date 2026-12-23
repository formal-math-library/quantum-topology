/-
Families of Cauchy-Riemann problems with one end as pieces.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Bridge
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.CapIndex
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.FamilyBounds
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.NearFrames
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.NearInvertible
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Values

/-!
# Families of pieces

The problems of a family change little in a short time, and far out they do not change.  So if one
of them is framed, those at near times are pieces with the same bounds.

## Main results

* `KnotContact.EndFamily.eventually_isClose`: the problems at near times are near.
* `KnotContact.EndFamily.exists_isPiece`: they are pieces with the same bounds.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

open Gluing (endWeight)
open ScaledHalfPlane (BorderedOperator IsMarking IsWeight area scale)

/-- Maps that depend continuously on a parameter, and do not change far out, are near if the
parameters are. -/
theorem eventually_forall_norm_sub_le {T X E : Type*} [TopologicalSpace T] [NormedAddCommGroup X]
    [ProperSpace X] [NormedAddCommGroup E] {S : Set X} (hS : IsClosed S) {f : T → X → E}
    (hf : ContinuousOn (fun x : T × X => f x.1 x.2) (univ ×ˢ S)) {ρ : ℝ} {t₀ : T}
    (hfar : ∀ t, ∀ x ∈ S, ρ ≤ ‖x‖ → f t x = f t₀ x) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t in 𝓝 t₀, ∀ x ∈ S, ‖f t x - f t₀ x‖ ≤ η := by
  have hK : IsCompact (S ∩ Metric.closedBall (0 : X) ρ) := (isCompact_closedBall _ _).inter_left hS
  have h1 := hK.eventually_forall_of_forall_eventually (x₀ := t₀)
    (P := fun t x => x ∈ S → ‖f t x - f t₀ x‖ ≤ η) fun y hy => by
      have h2 : ContinuousWithinAt (fun x : T × X => f x.1 x.2 - f t₀ x.2) (univ ×ˢ S) (t₀, y) :=
        (hf (t₀, y) ⟨mem_univ _, hy.1⟩).sub (ContinuousWithinAt.comp (x := (t₀, y))
          (f := fun x : T × X => (t₀, x.2)) (hf (t₀, y) ⟨mem_univ _, hy.1⟩)
            (by fun_prop : Continuous fun x : T × X => (t₀, x.2)).continuousWithinAt
              fun x hx => ⟨mem_univ _, hx.2⟩)
      have h3 := h2.norm.eventually_lt_const (u := η) (by simpa using hη)
      filter_upwards [eventually_nhdsWithin_iff.1 h3] with x hx hxS using (hx ⟨mem_univ _, hxS⟩).le
  filter_upwards [h1] with t h1 x hx
  rcases le_total ‖x‖ ρ with h2 | h2
  · exact h1 x ⟨hx, mem_closedBall_zero_iff.2 h2⟩ hx
  · rw [hfar t x hx h2, sub_self, norm_zero]
    exact hη.le

namespace EndFamily

variable {top : EndOperator} {r : Vec} (Z : EndFamily top)

/-- **Near times.**  The problems of a family at near times are near. -/
theorem eventually_isClose (t₀ : ℝ) {η : ℝ} (hη : 0 < η) : ∀ᶠ t in 𝓝 t₀,
    IsClose {-Complex.I} univ η (Z.frame t₀) (Z.frame t) (Z.potential t₀) (Z.potential t) ∧
      ∀ j, ∀ z ∈ upperHalf, ‖Z.image t j z - Z.image t₀ j z‖ ≤ η := by
  have hs {z : ℂ} : 0 ≤ scale {-Complex.I} z := inv_nonneg.2 (Real.sqrt_nonneg _)
  have hc : Continuous (scale {-Complex.I}) := by
    simp only [funext (scale_singleton (-Complex.I))]
    fun_prop
  have h1 := eventually_forall_norm_sub_le (t₀ := t₀) isClosed_univ
    (f := Z.frame) (ρ := Z.radius) Z.contDiff_frame.continuous.continuousOn
    (fun t s _ hs => (Z.frame_far t s hs).trans (Z.frame_far t₀ s hs).symm) hη
  have h2 := eventually_forall_norm_sub_le (t₀ := t₀) isClosed_univ
    (f := fun t (s : ℝ) => scale {-Complex.I} s • deriv (Z.frame t) s) (ρ := Z.radius + 1)
    ((hc.comp (Complex.continuous_ofReal.comp continuous_snd)).smul
      Z.continuous_deriv_frame).continuousOn (fun t s _ hs => by
        have h3 : Z.frame t =ᶠ[𝓝 s] Z.frame t₀ := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
            (lt_of_lt_of_le (lt_add_one _) hs : Z.radius < ‖s‖)] with s' hs'
          exact (Z.frame_far t s' hs'.le).trans (Z.frame_far t₀ s' hs'.le).symm
        rw [h3.deriv_eq]) hη
  have h3 := eventually_forall_norm_sub_le (t₀ := t₀) ScaledHalfPlane.isClosed_upperHalf
    (f := fun t z => scale {-Complex.I} z • Z.potential t z) (ρ := Z.radius)
    ((hc.comp continuous_snd).continuousOn.smul Z.contDiffOn_potential.continuousOn)
    (fun t z hz hr => by rw [Z.potential_far t z hz hr, Z.potential_far t₀ z hz hr]) hη
  have h4 := eventually_all.2 fun j => eventually_forall_norm_sub_le (t₀ := t₀)
    ScaledHalfPlane.isClosed_upperHalf (f := fun t => Z.image t j) (ρ := Z.radius)
    (Z.continuousOn_image j)
    (fun t z hz hr => (Z.image_far t j z hz hr).trans (Z.image_far t₀ j z hz hr).symm) hη
  filter_upwards [h1, h2, h3, h4] with t h1 h2 h3 h4
  refine ⟨⟨fun s _ => h1 s (mem_univ _), fun s _ => ?_, fun z hz => ?_⟩, h4⟩
  · have := h2 s (mem_univ _)
    rwa [← smul_sub _ (deriv (Z.frame t) s), norm_smul, Real.norm_of_nonneg hs] at this
  · have := h3 z hz.1.2
    rwa [← smul_sub _ (Z.potential t z), norm_smul, Real.norm_of_nonneg hs] at this

/-- **Pieces.**  If the problem at a time is framed, those at near times are pieces with the same
bounds. -/
theorem exists_isPiece (htop : top.IsCap r) {t₀ : ℝ} (h : (Z.at t₀).IsComparable top r) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀, ∃ (n : ℕ) (A M : ℝ), ∀ᶠ t in 𝓝 t₀,
      (Z.at t).IsPiece n A M δ := by
  obtain ⟨f, hf, hfN⟩ := Z.exists_form
  obtain ⟨k, hk, -⟩ := htop.exists_hasIndex h.isOver h.isFramed.1
  have hX : ((Z.at t₀).problem r).IsMarkedBy {-Complex.I} := ⟨isMarking_neg_I, fun a =>
    ⟨fun ha => absurd (congrArg Complex.im (Finset.mem_singleton.1 ha)) (by simp),
      fun ⟨i, _⟩ => i.elim0⟩⟩
  obtain ⟨δ₀, hδ₀, hB⟩ := hk.isFramedBy_iff hX
  refine ⟨δ₀, hδ₀, fun δ hδ => ?_⟩
  obtain ⟨A, hA⟩ := Z.exists_isAdmissible htop.exists_isStatic hf
    (isCompact_Icc (a := t₀ - 1) (b := t₀ + 1)) r δ
  have ht₀ : t₀ ∈ Icc (t₀ - 1) (t₀ + 1) := by constructor <;> linarith
  obtain ⟨M₀, hM₀⟩ := (hB δ hδ Z.equations (f t₀) fun i z hz => ⟨((hA t₀ ht₀).2.2.1 i z hz).1,
    fun i => i.elim0⟩).1 (by
      simp only [← hf]
      exact h.isFramed)
  obtain ⟨η, M₁, hη, hM₁⟩ := BorderedOperator.exists_isInvertible_of_isNear (U := Fin Z.unknowns)
    (Q := Fin Z.equations) 3 1 A 1 M₀
  obtain ⟨c, hc⟩ := exists_frameField A
  obtain ⟨A', hA'⟩ := exists_eLpNorm_smul_le Z.radius δ
  set η' := η / (1 + |c| + |A'|) with hη'def
  have hη' : 0 < η' := by positivity
  have hle {b : ℝ} (hb : b ≤ 1 + |c| + |A'|) : b * η' ≤ η :=
    (mul_le_mul_of_nonneg_right hb hη'.le).trans_eq (mul_div_cancel₀ _ (by positivity))
  have h1 := Z.eventually_isClose t₀ hη'
  -- the equations
  have h2 : ∀ᶠ t in 𝓝 t₀, ∀ i (F : ℝ → Submodule ℝ Vec)
      (ξ : ScaledHalfPlane.sections {-Complex.I} (endWeight {-Complex.I} δ 0) F) (v : ℂ → Vec),
      ContinuousOn v (upperHalf \ ({-Complex.I} : Finset ℂ)) →
        (fun z => (ξ.1 z).1) =ᵐ[area {-Complex.I} (endWeight {-Complex.I} δ 0)] v →
          |((f t i).sum fun z ℓ => ℓ (v z)) - (f t₀ i).sum fun z ℓ => ℓ (v z)| ≤
            (1 + |M₁|)⁻¹ / 2 * ‖ξ‖ := eventually_all.2 fun i => by
    obtain ⟨N, z, l, h3, h4⟩ := hfN i
    have h5 := ScaledHalfPlane.eventually_sum_value_sub_le isMarking_neg_I
      (hA t₀ ht₀).2.2.2.isWeight (fun k => (h3 k).1) (fun k => (h3 k).2.1)
      (fun k t => ⟨(h3 k).2.2 t, notMem_neg_I ((h3 k).2.2 t)⟩) t₀
      (by positivity : 0 < (1 + |M₁|)⁻¹ / 2)
    filter_upwards [h5] with t h5 F ξ v hv hξ
    rw [h4, h4, sum_sum_single, sum_sum_single]
    exact h5 F ξ v hv hξ
  have h3 : ∀ᶠ t in 𝓝 t₀, t ∈ Icc (t₀ - 1) (t₀ + 1) :=
    Icc_mem_nhds (by linarith) (by linarith)
  refine ⟨max 1 (max Z.unknowns Z.equations), max 1 A, 2 * M₁, ?_⟩
  filter_upwards [h1, h2, h3] with t h1 h2 h3
  obtain ⟨hF, hi, hf', hP⟩ := hA t h3
  have hP₀ := (hA t₀ ht₀).2.2.2
  obtain ⟨G, hG, hGF, hGb⟩ := hc (O' := univ) ⟨_, Finset.mem_singleton_self _⟩ isOpen_univ
    (fun _ _ _ => mem_univ _) hη'.le (hA t₀ ht₀).1 (hF.contDiffOn.mono fun s hs => hs.2) h1.1
  let R : BorderedOperator 3 (Fin Z.unknowns) (Fin Z.equations) :=
    ((Z.at t).problem r).bordered {-Complex.I} (endWeight {-Complex.I} δ 0) (f t₀)
  have hR : R.IsAdmissible 1 A := { hP with
    form_mem := hP₀.form_mem
    sum_form_le := hP₀.sum_form_le }
  have hRi : R.IsInvertible M₁ := by
    refine hM₁ _ R hP₀ hR hM₀ ⟨fun z _ => ?_, G, hG, fun s hs => ?_, fun z hz => ⟨?_, ?_, ?_⟩⟩
      (fun j => ?_) rfl
    · simp only [one_mul]
      exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
    · exact (LinearMap.range_comp _ _).symm.trans
        (congrArg LinearMap.range (LinearMap.ext (hGF s hs)))
    · exact (hGb z hz).1.trans (hle (by linarith [le_abs_self c, abs_nonneg A']))
    · exact (hGb z hz).2.trans (hle (by linarith [le_abs_self c, abs_nonneg A']))
    · exact (h1.1.potential z hz).trans ((one_mul η').symm.trans_le
        (hle (by linarith [abs_nonneg c, abs_nonneg A'])))
    · refine (hA' _ _ hη'.le (h1.2 j) fun z hz hr => ?_).trans (ENNReal.ofReal_le_ofReal
        (hle (by linarith [le_abs_self A', abs_nonneg c])))
      rw [Z.image_far t j z hz hr, Z.image_far t₀ j z hz hr, sub_zero]
  have hRf := hRi.of_form (f := f t) (ε := (1 + |M₁|)⁻¹ / 2) isMarking_neg_I hP.isWeight
    hP₀.form_mem hP.form_mem (by positivity) (by
      rw [← mul_div_assoc]
      gcongr
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      linarith [le_abs_self M₁]) fun i => h2 i _
  have hmax : A ≤ max 1 A := le_max_right _ _
  refine ⟨(le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _),
    {-Complex.I}, f t, fun _ => 1, fun _ => 1, fun x hx => ?_, hF.mono hmax, fun _ => one_pos,
    fun _ => one_pos, fun j z hz h => hi j z hz (hmax.trans h),
    fun i z hz => ⟨(hf' i z hz).1, (hf' i z hz).2.trans hmax⟩, hf t, ?_⟩
  · rw [Finset.mem_singleton.1 hx]
    simp
  · simp only [one_smul]
    exact ⟨hP.mono (le_max_left _ _) hmax, hRf⟩

end EndFamily

end KnotContact

end
