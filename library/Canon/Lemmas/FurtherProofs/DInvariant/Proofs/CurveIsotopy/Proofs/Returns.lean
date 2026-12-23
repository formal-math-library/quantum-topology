import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.CurveIsotopy.Proofs.Surgery
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.CurveIsotopy.Proofs.Walls
import Canon.Lemmas.Surface.NormalCurve.ReverseHomotopy

/-!
# Returns and minimal position

Two transverse curves are in minimal position when no loop freely homotopic to the second has
fewer parameters in one period on the first.  If they are not so in both orders then an arc of
the second between consecutive crossings lifts to a path with both ends on one lift of the first
curve; when the first is not null-homotopic these ends are less than one period apart along it.

## Main results

* `FurtherProofs.DInvariant.CurveIsotopy.isMinimalWith_or_exists_return`: minimal position or a
  return.
* `FurtherProofs.DInvariant.CurveIsotopy.exists_segment_of_return`: a return spans less than a
  period. -/

noncomputable section

open Set Function Filter Surface Topology Canon

open scoped Manifold ContDiff unitInterval

namespace FurtherProofs.DInvariant.CurveIsotopy

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- No loop freely homotopic to `b` has in one period fewer parameters on `a` than there are
common points of `a` and `b`. -/
def IsMinimalWith (a b : SimpleClosedCurve (𝓡 2) F) : Prop :=
  ∀ ψ : ℝ → F, LoopHomotopic b.toFun ψ →
    ((a.range ∩ b.range).ncard : ℕ∞) ≤ (Ico (0 : ℝ) 1 ∩ ψ ⁻¹' a.range).encard

variable [T2Space F] [IsManifold (𝓡 2) ∞ F] {E : Type} [TopologicalSpace E]
  [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] {p : E → F}

/-- Transverse curves are in minimal position in both orders, or an arc of the second free of the
first inside lifts to a path with both ends on one lift of the first. -/
theorem isMinimalWith_or_exists_return (o : ManifoldOrientation (𝓡 2) F)
    {a b : SimpleClosedCurve (𝓡 2) F} (ht : a.IsTransverse b) (hp : IsCoveringMap p)
    (hs : Surjective p) :
    (IsMinimalWith a b ∧ IsMinimalWith b a) ∨
      ∃ (β A : C(ℝ, E)) (φ₀ φ₁ u v : ℝ), (∀ t, p (β t) = b t) ∧ (∀ t, p (A t) = a t) ∧
        φ₀ < φ₁ ∧ φ₁ < φ₀ + 1 ∧ (∀ t ∈ Ioo φ₀ φ₁, b t ∉ a.range) ∧ A u = β φ₀ ∧ A v = β φ₁ := by
  obtain ⟨e, he⟩ := hs (b 0)
  obtain ⟨β, g, -, hβ, hg⟩ :=
    exists_periodic_lift hp b.contMDiff_toFun.continuous b.periodic he
  by_cases hret : ∃ t₀ t₁, t₀ < t₁ ∧ t₁ < t₀ + 1 ∧ b t₀ ∈ a.range ∧ b t₁ ∈ a.range ∧
      (∀ t ∈ Ioo t₀ t₁, b t ∉ a.range) ∧ β t₁ ∈ connectedComponentIn (p ⁻¹' a.range) (β t₀)
  · obtain ⟨φ₀, φ₁, hφ, hφ', ⟨u, hu⟩, -, hfree, hC⟩ := hret
    obtain ⟨A, ⟨hAu, hA⟩, -⟩ := hp.existsUnique_continuousMap_lifts
      ⟨a.toFun, a.contMDiff_toFun.continuous⟩ u (β φ₀) (by rw [hβ]; exact hu.symm)
    have hAa : ∀ t, p (A t) = a t := congrFun hA
    rw [← hAu, component_eq_range a hp A.continuous hAa] at hC
    obtain ⟨v, hv⟩ := hC
    exact .inr ⟨β, A, φ₀, φ₁, u, v, hβ, hAa, hφ, hφ', hfree, hAu, hv⟩
  left
  have key : ∀ ψ : ℝ → F, LoopHomotopic b.toFun ψ → _ := fun ψ hψ =>
    (ncard_le_encard_preimage_or_exists_return o ht hp hβ hg hψ).resolve_right hret
  refine ⟨fun ψ hψ => (key ψ hψ).2, fun ψ hψ => ?_⟩
  obtain ⟨honce, -⟩ := key b.toFun (.refl b.contMDiff_toFun.continuous b.periodic)
  obtain ⟨e', he'⟩ := hs (a 0)
  obtain ⟨α, g', -, hα, hg'⟩ :=
    exists_periodic_lift hp a.contMDiff_toFun.continuous a.periodic he'
  refine ((ncard_le_encard_preimage_or_exists_return o ht.symm hp hα hg' hψ).resolve_right
    ?_).2.trans' (by rw [inter_comm])
  rintro ⟨t₀, t₁, h₀₁, h₁₀, ⟨s₀, hs₀⟩, -, -, hC⟩
  -- a lift of the second curve through both ends
  obtain ⟨k, hk⟩ := exists_deckTransformation_apply_eq hp
    (show p (α t₀) = p (β s₀) by rw [hα, hβ]; exact hs₀.symm)
  let B : C(ℝ, E) := ⟨fun t => k • β t, k.1.continuous.comp β.continuous⟩
  have hB : ∀ t, p (B t) = b t := fun t => (k.2 _).trans (hβ t)
  rw [← hk, show k • β s₀ = B s₀ from rfl, component_eq_range b hp B.continuous hB] at hC
  obtain ⟨s₁, hs₁⟩ := hC
  -- back on the lift, the arc of the first curve stays in one component
  have hmem : β s₁ ∈ connectedComponentIn (p ⁻¹' a.range) (β s₀) := by
    have hsub : (fun t => k⁻¹ • α t) '' Icc t₀ t₁ ⊆ p ⁻¹' a.range := by
      rintro _ ⟨t, -, rfl⟩
      exact ⟨t, (((k⁻¹).2 _).trans (hα t)).symm⟩
    refine (isPreconnected_Icc.image _ ((k⁻¹).1.continuous.comp α.continuous).continuousOn
      ).subset_connectedComponentIn ⟨t₀, left_mem_Icc.2 h₀₁.le, ?_⟩ hsub
      ⟨t₁, right_mem_Icc.2 h₀₁.le, ?_⟩
    · show k⁻¹ • α t₀ = β s₀
      rw [← hk, inv_smul_smul]
    · show k⁻¹ • α t₁ = β s₁
      rw [← hs₁, show B s₁ = k • β s₁ from rfl, inv_smul_smul]
  obtain rfl := honce s₀ s₁ ⟨t₀, hs₀.symm⟩ hmem
  have hpe : a t₀ = a t₁ := by rw [← hα, ← hα, ← hk, ← hs₁]; rfl
  linarith [a.injOn_Ico t₀ ⟨le_rfl, lt_add_of_pos_right _ zero_lt_one⟩ ⟨h₀₁.le, h₁₀⟩ hpe]

/-- When the first curve is not null-homotopic, the ends of a return are less than a period apart
along it: read in the direction in which the second end lies behind the first, they are `A x₀`
and `A (x₁ - 1)` with `x₁` between `x₀` and `x₀ + 1`. -/
theorem exists_segment_of_return [ConnectedSpace F] (o : ManifoldOrientation (𝓡 2) F)
    {a b : SimpleClosedCurve (𝓡 2) F} (ht : a.IsTransverse b) (hp : IsCoveringMap p)
    (hs : Surjective p) (ha : ∀ z, ¬ LoopHomotopic a.toFun fun _ => z) {β A : C(ℝ, E)}
    (hβ : ∀ t, p (β t) = b t) (hAa : ∀ t, p (A t) = a t) {φ₀ φ₁ u v : ℝ} (hφ : φ₀ < φ₁)
    (hφ' : φ₁ < φ₀ + 1) (hfree : ∀ t ∈ Ioo φ₀ φ₁, b t ∉ a.range) (hu : A u = β φ₀)
    (hv : A v = β φ₁) :
    ∃ (a' : SimpleClosedCurve (𝓡 2) F) (A' : C(ℝ, E)) (x₀ x₁ ε : ℝ), (ε = 1 ∨ ε = -1) ∧
      a'.range = a.range ∧ a'.toFun = (fun t => a (ε * t)) ∧ (∀ t, p (A' t) = a' t) ∧ x₀ < x₁ ∧
      x₁ < x₀ + 1 ∧ β φ₀ = A' x₀ ∧ β φ₁ = A' (x₁ - 1) := by
  -- two choices of the kept arc bound the number of periods
  have hint : ∀ n : ℤ, v - u ≠ n := by
    intro n hn
    have h : b φ₀ = b φ₁ := by
      rw [← hβ, ← hβ, ← hu, ← hv, hAa, hAa, show v = u + n * 1 by linarith,
        show a.toFun (u + n * 1) = a u from a.periodic.int_mul n u]
    linarith [b.injOn_Ico φ₀ ⟨le_rfl, lt_add_of_pos_right _ zero_lt_one⟩ ⟨hφ.le, hφ'⟩ h]
  have key : ∀ {a' : SimpleClosedCurve (𝓡 2) F} {A' : C(ℝ, E)} {u' v' : ℝ}, a'.range = a.range →
      (∀ t, p (A' t) = a' t) → (∀ z, ¬ LoopHomotopic a'.toFun fun _ => z) → A' u' = β φ₀ →
      A' v' = β φ₁ → (∀ n : ℤ, v' - u' ≠ n) → ⌊v' - u'⌋.natAbs ≤ 1 := by
    intro a' A' u' v' hr hA' ha' hu' hv' hne
    set r := Int.fract (v' - u') with hrdef
    have hr0 : 0 < r := (Int.fract_nonneg _).lt_of_ne fun h => hne ⌊v' - u'⌋ (by
      have := Int.fract_add_floor (v' - u')
      rw [← h, zero_add] at this
      exact this.symm)
    obtain ⟨γ, -, -, -, j, hj, -, hle⟩ := exists_surgery_loopHomotopic_pow o isOpen_univ
      (subset_univ _) (subset_univ _) (ht.of_range_eq hr rfl) hp hs hβ hA'
      (x₁ := u' + r) (m := -⌊v' - u'⌋) (lt_add_of_pos_right _ hr0)
          (add_lt_add_of_le_of_lt le_rfl (Int.fract_lt_one (v' - u')))
      hφ hφ' hu'.symm (by
        rw [← hv', hrdef, ← Int.self_sub_floor]
        push_cast
        ring_nf) (hr.symm ▸ hfree) isClosed_empty (notMem_empty _) (notMem_empty _)
    have := hle (.inr ha')
    rwa [hj, Int.natAbs_neg] at this
  have hneg := SimpleClosedCurve.isParameterChange_neg
  have h1 := key rfl hAa ha hu hv hint
  have h2 : ⌊(-v) - -u⌋.natAbs ≤ 1 := key (a' := a.reparam _ hneg)
    (A' := ⟨fun t => A (-t), by fun_prop⟩) (a.range_reparam _) (fun t => hAa (-t))
    (fun z hz => ha z (by
      simpa [SimpleClosedCurve.reparam] using hz.comp_mul (ε := -1) (.inr rfl)))
    (by simpa using hu) (by simpa using hv)
    fun n hn => hint (-n) (by push_cast; linarith)
  obtain ⟨hlo, hhi⟩ : -1 < v - u ∧ v - u < 1 := by
    have l1 := Int.floor_le (v - u)
    have l2 := Int.lt_floor_add_one (v - u)
    have l3 := Int.floor_le (-v - -u)
    have l4 := Int.lt_floor_add_one (-v - -u)
    have b1 : ((-1 : ℤ) : ℝ) ≤ ⌊v - u⌋ := Int.cast_le.2 (by omega)
    have b2 : ((-1 : ℤ) : ℝ) ≤ ⌊-v - -u⌋ := Int.cast_le.2 (by omega)
    have e1 := hint (-1)
    have e2 := hint 1
    push_cast at b1 b2 e1 e2
    exact ⟨lt_of_le_of_ne (b1.trans l1) (Ne.symm e1), lt_of_le_of_ne (by linarith) e2⟩
  rcases lt_or_gt_of_ne (show v - u ≠ 0 by simpa using hint 0) with h | h
  · exact ⟨a, A, u, v + 1, 1, .inl rfl, rfl, funext fun t => by rw [one_mul], hAa, by linarith,
      add_lt_add_of_lt_of_le (sub_neg.1 h) (by norm_num), hu.symm, by rw [add_sub_cancel_right, hv]⟩
  · exact ⟨a.reparam _ hneg, ⟨fun t => A (-t), by fun_prop⟩, -u, -v + 1, -1, .inr rfl,
      a.range_reparam _, funext fun t => congrArg a.toFun (neg_one_mul t).symm, fun t => hAa (-t),
      by linarith, add_lt_add_of_lt_of_le (neg_lt_iff_pos_add'.2 h) (by norm_num), by simp [hu],
          by simp [hv]⟩

end FurtherProofs.DInvariant.CurveIsotopy
