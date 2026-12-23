/-
Bounds of all derivatives for solutions near a connection, with gauge fixing for a moving metric.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.Pointwise
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.MovingMetric
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.SmoothKernel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.AlmostQuadratic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.FamilyField
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.FamilyTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.LeibnizSum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.Continuity.Core

/-!
# Solutions for a moving metric

On a closed four-manifold let connections `A + a i` solve the equations of a family for parameters
which tend to `l₀`, and let each `a i` satisfy the gauge fixing condition of `A` for the metric of
its parameter.  If the forms `a i` converge with their first derivatives in the mean, then all their
derivatives are bounded.

## Main result

* `FurtherProofs.InstantonKnot.Family.exists_orderSize_le_of_tendsto`
-/

open scoped Manifold ContDiff Topology ENNReal NNReal Quaternion
open Set Manifold MeasureTheory Module Filter
open FurtherProofs.PropertyP (FormSpace formBracket)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Sums of products of two numbers whose indices add up to `m`. -/
theorem sum_add_mul_add_le (N : ℕ → ℝ≥0∞) (c : ℝ≥0) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), (N j + c) * (N (m - j) + c) ≤ ((m + 1) * (1 + c) ^ 2 : ℝ≥0) *
      (1 + ∑ j ∈ Finset.range (m + 1), (1 + N j) * N (m - j)) := by
  set S := ∑ j ∈ Finset.range (m + 1), (1 + N j) * N (m - j)
  have h1 (j : ℕ) (hj : j ≤ m) : (1 + N j) * N (m - j) ≤ S :=
    Finset.single_le_sum (f := fun j => (1 + N j) * N (m - j)) (fun _ _ => zero_le)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  have h2 (j : ℕ) (hj : j ≤ m) : N (m - j) ≤ S := by
    refine le_trans ?_ (h1 j hj)
    rw [add_mul, one_mul]
    exact le_self_add
  refine (Finset.sum_le_card_nsmul _ _ ((1 + c) ^ 2 * (1 + S)) fun j hj => ?_).trans_eq ?_
  · have hj' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have h3 : N j ≤ S := by simpa only [Nat.sub_sub_self hj'] using h2 (m - j) (Nat.sub_le m j)
    have h4 : N j * N (m - j) ≤ S := le_trans (by gcongr; exact le_add_self) (h1 j hj')
    calc (N j + c) * (N (m - j) + c) = N j * N (m - j) + c * N j + c * N (m - j) + c ^ 2 := by ring
      _ ≤ S + c * S + c * S + c ^ 2 := by gcongr; exact h2 j hj'
      _ ≤ (S + c * S + c * S + c ^ 2) + (1 + 2 * c + c ^ 2 * S) := le_self_add
      _ = (1 + c) ^ 2 * (1 + S) := by ring
  · rw [Finset.card_range, nsmul_eq_mul]
    push_cast
    ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]

section Fields

variable {n : ℕ} {T : MetricFrame I M n} {V W : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] {F : MetricBundle T V} {F' : MetricBundle T W} {Λ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {K : Set M} {Y : Λ → M → V →L[ℝ] W}

/-- The images under the fields near one which vanishes. -/
private theorem eventually_orderSize_le (hY : F.IsFieldFamily F' K Y) {l₀ : Λ} (h0 : Y l₀ = 0)
    (m : ℕ) {ε : ℝ≥0} (hε : 0 < ε) : ∀ᶠ l in 𝓝 l₀, ∀ u, F.IsSmooth u → ∀ x,
      F'.orderSize m (fun y => Y l y (u y)) x ≤ ε * F.orderSize m u x :=
  (MetricBundle.eventually_orderSize_field_le (fun k _ => (hY.contMDiffOn_comp k).clm_apply
    contMDiffOn_const) h0 isCompact_univ m hε).mono fun _ h u hu x => h u hu x (mem_univ x)

/-- The images under the fields near a given one. -/
private theorem exists_eventually_orderSize_le (hY : F.IsFieldFamily F' K Y) (l₀ : Λ) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ᶠ l in 𝓝 l₀, ∀ u, F.IsSmooth u → ∀ x,
      F'.orderSize m (fun y => Y l y (u y)) x ≤ C * F.orderSize m u x := by
  have h1 (l : Λ) {u : M → V} (hu : F.IsSmooth u) : F'.IsSmooth fun y => Y l y (u y) :=
    (hY.isSmoothFamily hu).isSmooth (mem_univ l)
  obtain ⟨C, hC⟩ := MetricBundle.exists_orderSize_field_le (fun u => h1 l₀ (u := u))
    isCompact_univ m
  have h2 : F.IsFieldFamily F' K fun l x => Y l x - Y l₀ x := ⟨hY.isCompact, fun l x hx => by
    rw [hY.eq_zero l hx, hY.eq_zero l₀ hx, sub_zero], fun hw =>
      (hY.isSmoothFamily hw).sub (h1 l₀ hw).isSmoothFamily⟩
  refine ⟨1 + C, (eventually_orderSize_le h2 (funext fun x => sub_self _) m
    one_pos).mono fun l hl u hu x => ?_⟩
  have h3 : (fun y => Y l y (u y)) = fun y => (Y l y - Y l₀ y) (u y) + Y l₀ y (u y) :=
    funext fun y => (sub_add_cancel _ _).symm
  rw [h3, ENNReal.coe_add, add_mul]
  exact (MetricBundle.orderSize_add_le m ((h2.isSmoothFamily hu).isSmooth (mem_univ l))
    (h1 l₀ hu) x).trans (add_le_add (hl u hu x) (hC u hu x (mem_univ x)))

end Fields

variable {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ]

/-- The quadratic part of the equation. -/
private theorem exists_orderSize_bracket_le {G : Λ → T.Stretch} (hG : MetricFrame.IsSmoothFamily G)
    (l₀ : Λ) (m : ℕ) : ∃ C : ℝ≥0, ∀ᶠ l in 𝓝 l₀, ∀ a, F.forms.IsSmooth a → ∀ x,
      F.values.orderSize m (fun y => (1 / 2 : ℝ) •
        formBracket ((G l).components a y) ((G l).components a y)) x ≤ C *
          ∑ j ∈ Finset.range (m + 1), F.forms.orderSize j a x * F.forms.orderSize (m - j) a x := by
  obtain ⟨C, hC⟩ := (F.isParallelPairing_formBracket.const_smul (1 / 2)).exists_orderSize_le_sum m
  have h2 : F.forms.IsFieldFamily F.forms univ fun l => (G l).componentMap ℍ[ℝ] :=
    ⟨isCompact_univ, fun _ _ hx => (hx (mem_univ _)).elim, fun hw =>
      (hG.isSmoothFamily_components hw.isSmoothFamily).congr fun l _ x =>
        (G l).componentMap_apply _ x⟩
  choose D hD using fun j => exists_eventually_orderSize_le h2 l₀ j
  set B := ∑ j ∈ Finset.range (m + 1), D j
  have hB {j : ℕ} (hj : j ≤ m) : D j ≤ B := Finset.single_le_sum (f := D) (fun _ _ => zero_le)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  refine ⟨C * B ^ 2, ((Finset.range (m + 1)).eventually_all.2 fun j _ => hD j).mono
    fun l hl a ha x => ?_⟩
  have h3 : (G l).components a = fun y => (G l).componentMap ℍ[ℝ] y (a y) :=
    funext fun y => ((G l).componentMap_apply a y).symm
  have h4 : F.forms.IsSmooth ((G l).components a) := by
    rw [h3]
    exact (h2.isSmoothFamily ha).isSmooth (mem_univ l)
  have h5 {j : ℕ} (hj : j ≤ m) :
      F.forms.orderSize j ((G l).components a) x ≤ B * F.forms.orderSize j a x := by
    rw [h3]
    exact (hl j (Finset.mem_range.2 (Nat.lt_succ_of_le hj)) a ha x).trans
      (mul_le_mul' (ENNReal.coe_le_coe.2 (hB hj)) le_rfl)
  refine (hC _ _ h4 h4 x).trans ?_
  rw [ENNReal.coe_mul, mul_assoc]
  refine mul_le_mul' le_rfl ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  refine (mul_le_mul' (h5 hj') (h5 (Nat.sub_le m j))).trans_eq ?_
  push_cast
  ring

variable {A : M → FormSpace}

/-- The part of the equation which contains no derivatives of the form. -/
private theorem exists_orderSize_equation_le [BoundarylessManifold I M] {G : Λ → T.Stretch}
    (hG : MetricFrame.IsSmoothFamily G) (hA : F.IsConnection A) (l₀ : Λ) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ᶠ l in 𝓝 l₀, ∀ a, F.forms.IsSmooth a →
      F.values.IsSmooth (fun y => F.theory.equation (G l) A y +
        (1 / 2 : ℝ) • formBracket ((G l).components a y) ((G l).components a y)) ∧
      ∀ x, F.values.orderSize m (fun y => F.theory.equation (G l) A y +
        (1 / 2 : ℝ) • formBracket ((G l).components a y) ((G l).components a y)) x ≤ C * (1 +
          ∑ j ∈ Finset.range (m + 1), F.forms.orderSize j a x * F.forms.orderSize (m - j) a x) := by
  have h1 := QuaternionBundle.isSmoothFamily_equation hG hA.1
  have s1 (l : Λ) := h1.isSmooth (mem_univ l)
  obtain ⟨e, he⟩ := (s1 l₀).exists_orderSize_le m
  obtain ⟨C, hC⟩ := exists_orderSize_bracket_le (F := F) hG l₀ m
  refine ⟨1 + e + C, ?_⟩
  filter_upwards [h1.isSmoothLimit isOpen_univ (mem_univ l₀) univ isCompact_univ m 1 one_pos, hC]
    with l hl hl' a ha
  have s2 : F.forms.IsSmooth ((G l).components a) :=
    (hG.isSmoothFamily_components ha.isSmoothFamily).isSmooth (mem_univ l)
  have s3 := (F.isParallelPairing_formBracket.isSmooth s2 s2).const_smul (1 / 2)
  refine ⟨(s1 l).add s3, fun x => (MetricBundle.orderSize_add_le m (s1 l) s3 x).trans ?_⟩
  have h2 := MetricBundle.orderSize_add_le m ((s1 l).sub (s1 l₀)) (s1 l₀) x
  simp only [sub_add_cancel] at h2
  set S := ∑ j ∈ Finset.range (m + 1), F.forms.orderSize j a x * F.forms.orderSize (m - j) a x
  calc _ ≤ 1 + (e : ℝ≥0∞) + C * S := add_le_add (h2.trans (add_le_add (hl x (mem_univ x)) (he x)))
        (hl' a ha x)
    _ ≤ 1 + (e : ℝ≥0∞) + C * S + (C + (1 + e) * S) := le_self_add
    _ = _ := by
      push_cast
      ring

/-- The linear part of the equation, up to an operator of Dirac type. -/
private theorem exists_orderSize_deformation_le {β : Λ → M → ImaginaryForm 4 →L[ℝ] ImaginaryForm 4}
    {Z : Λ → M → (PiLp 2 fun _ : Fin 4 => ImaginaryForm 4) →L[ℝ] ImaginaryForm 4} {K : Set M}
    (hβ : F.imaginaryForms.IsFieldFamily F.imaginaryValues K β)
    (hZ : F.imaginaryForms.forms.IsFieldFamily F.imaginaryValues K Z) {l₀ : Λ} (h0 : Z l₀ = 0)
    (m : ℕ) : ∃ C : ℝ≥0, ∀ ε : ℝ≥0, 0 < ε → ∀ᶠ l in 𝓝 l₀, ∀ w, F.imaginaryForms.IsSmooth w →
      F.values.IsSmooth (fun y => toForm (β l y (w y) + Z l y (F.imaginaryForms.gradient w y))) ∧
      ∀ x, F.values.orderSize m
        (fun y => toForm (β l y (w y) + Z l y (F.imaginaryForms.gradient w y))) x ≤
          C * F.imaginaryForms.orderSize m w x + ε * F.imaginaryForms.orderSize (m + 1) w x := by
  obtain ⟨C, hC⟩ := exists_eventually_orderSize_le hβ l₀ m
  refine ⟨C, fun ε hε => (hC.and (eventually_orderSize_le hZ h0 m hε)).mono fun l hl w hw => ?_⟩
  have hw' := MetricBundle.isSmooth_gradient hw
  have s1 := (hβ.isSmoothFamily hw).isSmooth (mem_univ l)
  have s2 := (hZ.isSmoothFamily hw').isSmooth (mem_univ l)
  refine ⟨QuaternionBundle.isParallel_toForm_values.isSmooth (s1.add s2), fun x => ?_⟩
  refine (QuaternionBundle.isParallel_toForm_values.orderSize_le (fun v => (toForm.norm_map v).le) m
    (s1.add s2) x).trans ((MetricBundle.orderSize_add_le m s1 s2 x).trans
      (add_le_add (hl.1 w hw x) ((hl.2 _ hw' x).trans (mul_le_mul' le_rfl ?_))))
  rw [MetricBundle.orderSize_succ]
  exact le_add_self

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M]

/-- **Solutions for a moving metric** which converge with their first derivatives in the mean have
bounded derivatives of all orders. -/
theorem Family.exists_orderSize_le_of_tendsto (P : Family F Λ) {l₀ : Λ}
    (h₀ : ∀ x, (P.metric l₀).toFun x = 1) (hA : F.IsConnection A) {ι : Type*} {𝓕 : Filter ι}
    {l : ι → Λ} (hl : Tendsto l 𝓕 (𝓝 l₀)) {w : ι → M → ImaginaryForm 4}
    (hw : ∀ i, F.imaginaryForms.IsSmooth (w i)) {w₀ : M → ImaginaryForm 4}
    (hw₀ : F.imaginaryForms.IsSmooth w₀)
    (hu : Tendsto (fun i => eLpNorm (F.imaginaryForms.orderSize 1 fun x => w i x - w₀ x) 2 T.volume)
      𝓕 (𝓝 0))
    (he : ∀ i x, F.theory.equation (P.metric (l i)) (A + fun y => toForm (w i y)) x +
      P.term (l i) (A + fun y => toForm (w i y)) x +
        F.theory.fixing (P.metric (l i)) A (fun y => toForm (w i y)) x = 0) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ᶠ i in 𝓕, ∀ x, F.imaginaryForms.orderSize m (w i) x ≤ C := by
  obtain _ | _ := isEmpty_or_nonempty M
  · exact ⟨0, .of_forall fun i x => isEmptyElim x⟩
  have hf := CompactSpace.isFiniteMeasure (μ := T.volume)
  obtain ⟨β, hβ, hZ, hd⟩ := QuaternionBundle.exists_isFieldFamily_deformation
    P.isSmoothFamily_metric isCompact_univ (fun l x hx => (hx (mem_univ x)).elim)
    (hA.1.isSmoothFamily (U := univ)) (fun _ => hA) QuaternionBundle.isConnection_zero
    fun l x hx => (hx (mem_univ x)).elim
  have hZ0 : (fun x => metricSymbol ((P.metric l₀).toFun x) - symbolMap imaginarySymbol) = 0 :=
    funext fun x => by
      rw [h₀ x, metricSymbol_one, sub_self]
      rfl
  set a : ι → M → FormSpace := fun i y => toForm (w i y)
  set a₀ : M → FormSpace := fun y => toForm (w₀ y)
  have ha (i : ι) : F.IsConnection (a i) := QuaternionBundle.isConnection_toForm (hw i)
  have ha₀ : F.IsConnection a₀ := QuaternionBundle.isConnection_toForm hw₀
  have hua (i : ι) : F.forms.IsSmooth (a i - a₀) := (ha i).1.sub ha₀.1
  -- the forms and their differences
  have n1 (j : ℕ) (i : ι) (x : M) : F.imaginaryForms.orderSize j (w i) x ≤
      F.forms.orderSize j (a i) x := by
    have h := QuaternionBundle.isParallel_imaginaryPart.orderSize_le norm_imaginaryPart_le j
      (ha i).1 x
    simpa only [ContinuousLinearMap.coe_coe, a, imaginaryPart_toForm] using h
  have n2 (m : ℕ) : ∃ c : ℝ≥0, ∀ j ≤ m, ∀ i x, F.forms.orderSize j (a i) x ≤
      F.forms.orderSize j (a i - a₀) x + c := by
    obtain ⟨c, hc⟩ := ha₀.1.exists_orderSize_le m
    refine ⟨c, fun j hj i x => ?_⟩
    have h := MetricBundle.orderSize_add_le j (hua i) ha₀.1 x
    simp only [Pi.sub_apply, sub_add_cancel] at h
    exact h.trans (add_le_add le_rfl ((MetricBundle.orderSize_le_orderSize hj).trans (hc x)))
  suffices h : ∃ C : ℝ≥0, ∀ᶠ i in 𝓕, ∀ x, F.forms.orderSize m (a i - a₀) x ≤ C by
    obtain ⟨C, hC⟩ := h
    obtain ⟨c, hc⟩ := n2 m
    exact ⟨C + c, hC.mono fun i hi x => (n1 m i x).trans ((hc m le_rfl i x).trans
      ((add_le_add (hi x) le_rfl).trans_eq (ENNReal.coe_add C c).symm))⟩
  refine F.isParallelSymbol_valueSymbol.exists_orderSize_le_of_tendsto isDiracSymbol_valueSymbol hua
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ => zero_le) fun i =>
      eLpNorm_mono_enorm fun x => ?_)
    (g := fun m i => F.values.orderSize m (P.term (l i) (A + a i)))
    (fun m i => MetricBundle.measurable_orderSize m (isSmooth_term (hA.add (ha i))))
    (fun m B => ?_) (fun m => ?_) m
  · have h := QuaternionBundle.isParallel_toForm.orderSize_le (fun v => (toForm.norm_map v).le) 1
      ((hw i).sub hw₀) x
    simp only [LinearIsometry.coe_toLinearMap, map_sub] at h
    rw [enorm_eq_self, enorm_eq_self]
    exact h
  · -- the terms
    obtain ⟨c, hc⟩ := n2 m
    obtain ⟨c', hc'⟩ := hA.1.exists_orderSize_le m
    obtain ⟨V, hV⟩ : ∃ V : ℝ≥0, eLpNorm (fun _ : M => ((c' + c : ℝ≥0) : ℝ≥0∞)) 2 T.volume = V :=
      ⟨_, (ENNReal.coe_toNNReal (memLp_const_enorm (by simp)).2.ne).symm⟩
    obtain ⟨D, hD⟩ := P.exists_eLpNorm_orderSize_term_le T.finrank_eq l₀ m (V + B)
    refine ⟨D, (hl.eventually hD).mono fun i hi hB => hi _ (hA.add (ha i)) ?_⟩
    refine (eLpNorm_mono_enorm (g := (fun _ : M => ((c' + c : ℝ≥0) : ℝ≥0∞)) +
      F.forms.orderSize m (a i - a₀)) fun x => ?_).trans ((eLpNorm_add_le aestronglyMeasurable_const
        (MetricBundle.measurable_orderSize m (hua i)).aestronglyMeasurable one_le_two).trans
          ((add_le_add hV.le hB).trans_eq (ENNReal.coe_add V B).symm))
    refine (MetricBundle.orderSize_add_le m hA.1 (ha i).1 x).trans ((add_le_add (hc' x)
      (hc m le_rfl i x)).trans_eq ?_)
    simp only [Pi.add_apply, enorm_eq_self]
    push_cast
    ring
  · -- the equation
    have s0 : F.values.IsSmooth fun x => symbolMap (valueSymbol ℍ[ℝ]) (F.forms.gradient a₀ x) :=
      (isParallelSymbol_iff.1 F.isParallelSymbol_valueSymbol).isSmooth
        (MetricBundle.isSmooth_gradient ha₀.1)
    obtain ⟨d, hd'⟩ := s0.exists_orderSize_le m
    obtain ⟨k, hk⟩ := exists_orderSize_equation_le P.isSmoothFamily_metric hA l₀ m
    obtain ⟨b, hb⟩ := exists_orderSize_deformation_le hβ hZ hZ0 m
    obtain ⟨c, hc⟩ := n2 (m + 1)
    refine ⟨k * (1 + (m + 1) * (1 + c) ^ 2) + b * (1 + c) + c + d, fun ε hε => ?_⟩
    filter_upwards [hl.eventually hk, hl.eventually (hb (min ε 1) (lt_min hε one_pos))]
      with i r1 r2 x
    obtain ⟨s1, r1⟩ := r1 _ (ha i).1
    obtain ⟨s2, r2⟩ := r2 _ (hw i)
    have s3 : F.values.IsSmooth (P.term (l i) (A + a i)) := isSmooth_term (hA.add (ha i))
    have key : (fun x => ∑ k, valueSymbol ℍ[ℝ] k (F.forms.deriv k (a i - a₀) x)) = fun x =>
        (-1 : ℝ) • ((F.theory.equation (P.metric (l i)) A x + (1 / 2 : ℝ) • formBracket
          ((P.metric (l i)).components (a i) x) ((P.metric (l i)).components (a i) x)) +
            (toForm (β (l i) x (w i x) + (metricSymbol ((P.metric (l i)).toFun x) -
              symbolMap imaginarySymbol) (F.imaginaryForms.gradient (w i) x)) +
                (P.term (l i) (A + a i) x +
                  symbolMap (valueSymbol ℍ[ℝ]) (F.forms.gradient a₀ x)))) := by
      funext x
      have e1 := he i x
      have e2 := QuaternionBundle.equation_add_fixing (P.metric (l i)) (hA.1.isSmoothAt x)
        ((ha i).1.isSmoothAt x)
      have e3 (k : Fin 4) : F.forms.deriv k (a i - a₀) x =
          F.forms.deriv k (a i) x - F.forms.deriv k a₀ x :=
        F.forms.deriv_sub ((ha i).1.isDiffAt x) (ha₀.1.isDiffAt x)
      have e4 : F.deformation 0 (a i) x = ∑ k, valueSymbol ℍ[ℝ] k (F.forms.deriv k (a i) x) := by
        rw [QuaternionBundle.deformation_eq, Pi.zero_apply, map_zero, zero_apply, add_zero]
      have e5 : symbolMap (valueSymbol ℍ[ℝ]) (F.forms.gradient a₀ x) =
          ∑ k, valueSymbol ℍ[ℝ] k (F.forms.deriv k a₀ x) := symbolMap_apply _ _
      simp only [e3, map_sub, Finset.sum_sub_distrib, ← e4, ← e5]
      rw [add_right_comm, e2, hd (l i) (w i) x (hw i)] at e1
      rw [neg_one_smul, eq_neg_iff_add_eq_zero, ← e1]
      abel
    set N : ℕ → ℝ≥0∞ := fun j => F.forms.orderSize j (a i - a₀) x
    set S := ∑ j ∈ Finset.range (m + 1), (1 + N j) * N (m - j)
    have hN : N m ≤ S := by
      refine le_trans ?_ (Finset.single_le_sum (f := fun j => (1 + N j) * N (m - j))
        (fun _ _ => zero_le) (Finset.mem_range.2 m.succ_pos))
      rw [add_mul, one_mul, Nat.sub_zero]
      exact le_self_add
    have q1 : 1 + ∑ j ∈ Finset.range (m + 1), F.forms.orderSize j (a i) x *
        F.forms.orderSize (m - j) (a i) x ≤ (1 + (m + 1) * (1 + c) ^ 2 : ℝ≥0) * (1 + S) := by
      rw [ENNReal.coe_add, add_mul, ENNReal.coe_one, one_mul]
      refine add_le_add le_self_add ((Finset.sum_le_sum fun j hj => ?_).trans
        (sum_add_mul_add_le N c m))
      have hj' := Finset.mem_range.1 hj
      exact mul_le_mul' (hc j (by omega) i x) (hc (m - j) (by omega) i x)
    have q2 : b * F.imaginaryForms.orderSize m (w i) x + (min ε 1 : ℝ≥0) *
        F.imaginaryForms.orderSize (m + 1) (w i) x ≤
          (b * (1 + c) + c : ℝ≥0) * (1 + S) + ε * N (m + 1) := by
      have h1 : ((min ε 1 : ℝ≥0) : ℝ≥0∞) ≤ ε := ENNReal.coe_le_coe.2 (min_le_left ε 1)
      have h2 : ((min ε 1 : ℝ≥0) : ℝ≥0∞) ≤ 1 := ENNReal.coe_le_coe.2 (min_le_right ε 1)
      have h3 := (n1 m i x).trans ((hc m m.le_succ i x).trans (add_le_add hN le_rfl))
      have h4 := (n1 (m + 1) i x).trans (hc (m + 1) le_rfl i x)
      calc _ ≤ b * (S + c) + (min ε 1 : ℝ≥0) * (N (m + 1) + c) := by gcongr
        _ = b * (S + c) + ((min ε 1 : ℝ≥0) * N (m + 1) + (min ε 1 : ℝ≥0) * c) := by
          rw [mul_add _ (N (m + 1))]
        _ ≤ b * (S + c) + (ε * N (m + 1) + 1 * c) := by gcongr
        _ ≤ b * (S + c) + (ε * N (m + 1) + 1 * c) + (b * (1 + c * S) + c * S) := le_self_add
        _ = _ := by
          push_cast
          ring
    have u3 := s3.add s0
    have u2 := s2.add u3
    rw [key, MetricBundle.orderSize_const_smul m (s1.add u2), enorm_neg, enorm_one, one_mul]
    calc _ ≤ k * ((1 + (m + 1) * (1 + c) ^ 2 : ℝ≥0) * (1 + S)) +
          ((b * (1 + c) + c : ℝ≥0) * (1 + S) + ε * N (m + 1) +
            (F.values.orderSize m (P.term (l i) (A + a i)) x + d)) :=
          (MetricBundle.orderSize_add_le m s1 u2 x).trans (add_le_add ((r1 x).trans
            (mul_le_mul' le_rfl q1)) ((MetricBundle.orderSize_add_le m s2 u3 x).trans (add_le_add
              ((r2 x).trans q2) ((MetricBundle.orderSize_add_le m s3 s0 x).trans
                (add_le_add le_rfl (hd' x))))))
      _ ≤ _ + d * S := le_self_add
      _ = _ := by
        push_cast
        ring

end FurtherProofs.InstantonKnot
