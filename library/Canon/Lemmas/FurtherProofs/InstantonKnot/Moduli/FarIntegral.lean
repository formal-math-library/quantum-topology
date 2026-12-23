/-
The integrals of forms over the solutions with given limits converge absolutely.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.FarFormBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.Tail
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.UniformBalls

/-!
# Absolute convergence

Forms which see a compact set have finite integrals over the solutions with given limits.  The part
of the integral which comes from solutions with much energy far out is small.

## Main results

* `FurtherProofs.InstantonKnot.Perturbation.enorm_value_le`: the absolute value does not depend on
  the signs.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsRegularUpTo.exists_lintegral_far_le`: the
  integral over solutions with energy far from given times.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsRegularUpTo.lintegral_value_ne_top`: finite
  integrals.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsRegularUpTo.exists_lintegral_wedge_le`:
  products with forms on slices far out.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {P : Perturbation F} {A : M → FormSpace} {k : ℕ}

/-- **The value of a form** up to the sign. -/
theorem Perturbation.enorm_value_le (h : P.IsRegularPoint k A) (hA : F.theory.IsField A) {C : ℝ≥0}
    (hC : F.imaginaryForms.IsEmbedded C) {S : Set (M → FormSpace)} (o : (P.family Unit).Signs S)
    (Ω : SectionForm M FormSpace k) : ‖P.problem.value o.sgn (Ω.onPairs Unit) ((), A)‖ₑ ≤
      ‖Ω A fun i x => toForm ((P.problem.frameAt ((), A) k i).2.1 x)‖ₑ := by
  have h1 : o.sgn ((), A) (P.problem.framedLinearization ((), A) k) = 0 ∨
      o.sgn ((), A) (P.problem.framedLinearization ((), A) k) = 1 ∨
        o.sgn ((), A) (P.problem.framedLinearization ((), A) k) = -1 := by
    by_cases hS : A ∈ S
    · obtain ⟨L, hL, -⟩ := id h
      refine .inr ?_
      have h2 : o.sgn ((), A) (P.problem.framedLinearization ((), A) k) =
        o.signOf (⟨((), A), hS⟩ : T.FieldSpace _) (P.problem.framedLinearization ((), A) k) :=
          dif_pos hS
      rw [h2]
      refine o.sign_eq_one_or ((corner_bordered _).trans ?_)
        (isInvertible_bordered (h.isInvertible hA hC))
      refine Eq.trans ?_ (hL.fieldOperator_eq hA).symm
      rw [← hL.linearization_eq]
      rfl
    · exact .inl (dif_neg hS)
  have h2 : ‖((o.sgn ((), A) (P.problem.framedLinearization ((), A) k) : ℤ) : ℝ)‖ₑ ≤ 1 := by
    rcases h1 with h1 | h1 | h1 <;> simp [h1]
  exact (enorm_mul _ _).trans_le (mul_le_of_le_one_left' h2)

namespace QuaternionBundle.Ends

variable [I.Boundaryless] {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε}

/-- **The integral of a form over the solutions with energy far from the times `r`** is small if
the form sees only a compact set and the slices near these times. -/
theorem IsRegularUpTo.exists_lintegral_far_le (hW : W.IsRegularUpTo P k) (hk : k ≤ 7)
    (hE : finrank ℝ E = 4) (hE' : finrank ℝ E' = 3)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    {x : ∀ k, (N k).CriticalClass} (o : (P.family Unit).Signs (W.withLimits x)) :
    ∃ e : ℝ≥0∞, 0 < e ∧ ∀ e' ≤ e, 0 < e' → ∃ c : ℕ → ℝ≥0∞, (∀ D, c D ≠ ⊤) ∧
      Tendsto c atTop (𝓝 0) ∧ ∀ (r : κ → ℝ) (Ω : SectionForm M FormSpace k) (B : ℝ≥0),
        P.IsFormBound {A | ∃ x, ((), A) ∈ P.problem.solutions (W.ofDimension P.problem x k)}
          (fun n => W.nearTimes r n) B Ω → ∀ D : ℕ,
            ∫⁻ q in {q | D = 0 ∨ ∃ i ∈ W.loudWindows e' q.exists_mk_eq.choose.field,
              D ≤ i.2 ∧ (D : ℝ) ≤ |i.2 - r i.1|},
                ‖P.problem.value o.sgn (Ω.onPairs Unit) (q.exists_mk_eq.choose.parameter,
                  q.exists_mk_eq.choose.field)‖ₑ
                    ∂P.problem.volume (W.ofDimension P.problem x k) k ≤ B * c D := by
  have hK := hW.hasRegularLimits hE hE' hM (by exact_mod_cast hk)
  obtain ⟨R, hR⟩ := hW.isCylindrical.isAdapted
  obtain ⟨S, hS⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  obtain ⟨ρ, hρ, V, hV, h⟩ := hW.exists_volume_ball_le le_rfl hk hE hE' hM
  lift V to ℝ≥0 using hV.ne
  have hreg (z : P.problem.SolutionSpace (W.ofDimension P.problem x k)) :
      P.IsRegularPoint k z.field := hW.isRegularPoint le_rfl z
  have hP (k : κ) : (W.toEnd k).IsSliceTermAfter P.toFun (max R 0) :=
    fun A hA t y ht => hR k A hA t y ((le_max_left _ _).trans_lt ht)
  obtain ⟨e, he, h1⟩ := HasRegularLimits.exists_lintegral_far_le (P := P) (le_max_right R 0) hP
    (fun k => (hW.isMorse k).isRegular) (fun k => (hW.isMorse k).connectedSpace) hK
    (S := W.ofDimension P.problem x k) (k := k) (fun z => ⟨⟨x, z.2⟩, hreg z⟩) hρ (h x)
  refine ⟨e, he, fun e' hee he' => ?_⟩
  obtain ⟨δ, hδ, G, m, h2⟩ := h1 e' hee he'
  refine ⟨_, placesTail_ne_top hδ _ _ _, tendsto_placesTail hδ _ _ _, fun r Ω B hΩ D =>
    (lintegral_mono fun q => ?_).trans (h2 r Ω B hΩ D)⟩
  exact Perturbation.enorm_value_le (hreg _) q.exists_mk_eq.choose.isSolution.isField
    (F.imaginaryForms.isEmbedded hS) o Ω

/-- **The integrals of forms over the solutions with given limits** converge absolutely. -/
theorem IsRegularUpTo.lintegral_value_ne_top (hW : W.IsRegularUpTo P k) (hk : k ≤ 7)
    (hE : finrank ℝ E = 4) (hE' : finrank ℝ E' = 3)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    {x : ∀ k, (N k).CriticalClass} (o : (P.family Unit).Signs (W.withLimits x))
    {Ω : SectionForm M FormSpace k} {Ω' : SectionForm M FormSpace (k + 1)}
    (hΩ : F.IsIntegrand (W.solutions P) Ω Ω') :
    ∫⁻ q, ‖P.problem.value o.sgn (Ω.onPairs Unit) (q.exists_mk_eq.choose.parameter,
      q.exists_mk_eq.choose.field)‖ₑ ∂P.problem.volume (W.ofDimension P.problem x k) k ≠ ⊤ := by
  obtain ⟨B, hB⟩ := hW.exists_isFormBound (by exact_mod_cast hk) hE hE' hM hΩ
  obtain ⟨e, he, h⟩ := hW.exists_lintegral_far_le hk hE hE' hM o
  obtain ⟨c, hc, -, h⟩ := h e le_rfl he
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (hc 0))
    (le_of_eq_of_le ?_ (h 0 Ω B (hB.mono subset_rfl (fun n => subset_union_left) le_rfl) 0))
  simp

/-- **Products with forms on slices far out.**  The integral over the solutions which have much
energy far from the compact part and from the time `t` of the end `e` is small, for all large
`t`. -/
theorem IsRegularUpTo.exists_lintegral_wedge_le {l : ℕ} (hW : W.IsRegularUpTo P (k + l : ℕ))
    (hkl : k + l ≤ 7) (hE : finrank ℝ E = 4) (hE' : finrank ℝ E' = 3)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    {x : ∀ k, (N k).CriticalClass} (o : (P.family Unit).Signs (W.withLimits x))
    {Ω : SectionForm M FormSpace k} {Ω' : SectionForm M FormSpace (k + 1)}
    (hΩ : F.IsIntegrand (W.solutions P) Ω Ω') (e : κ)
    {Ψ : SectionForm (N e).Slice (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) l}
    {Ψ' : SectionForm (N e).Slice (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (l + 1)}
    (hΨ : (N e).bundle.forms.IsExtDeriv (N e).bundle.irreducibles Ψ Ψ')
    (hΨb : (N e).bundle.IsBasic (N e).bundle.irreducibles Ψ) :
    ∃ η : ℝ≥0∞, 0 < η ∧ ∀ η' ≤ η, 0 < η' → ∀ δ : ℝ≥0∞, 0 < δ → ∃ (D : ℕ) (t₀ : ℝ), ∀ t ≥ t₀,
      ∫⁻ q in {q | ∃ i ∈ W.loudWindows η' q.exists_mk_eq.choose.field,
        D ≤ i.2 ∧ (i.1 = e → (D : ℝ) ≤ |i.2 - t|)},
          ‖P.problem.value o.sgn
            ((Ω.wedge (Ψ.comap (sliceForm (W.endAt e).map (ε e * t)))).onPairs Unit)
              (q.exists_mk_eq.choose.parameter, q.exists_mk_eq.choose.field)‖ₑ
                ∂P.problem.volume (W.ofDimension P.problem x (k + l : ℕ)) (k + l) ≤ δ := by
  classical
  obtain ⟨B, hB⟩ := hW.exists_isFormBound (by exact_mod_cast hkl) hE hE' hM hΩ
  obtain ⟨B', t₀, hB'⟩ := hW.exists_isFormBound_slice (by exact_mod_cast hkl) hE hE' hM e hΨ hΨb
  obtain ⟨η, hη, h⟩ := hW.exists_lintegral_far_le hkl hE hE' hM o
  refine ⟨η, hη, fun η' hη' h0 δ hδ => ?_⟩
  obtain ⟨c, -, hc, h⟩ := h η' hη' h0
  set C : ℝ≥0 := (k + l).factorial * (B * B')
  have h1 : Tendsto (fun D => (C : ℝ≥0∞) * c D) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hc (.inr ENNReal.coe_ne_top)
  obtain ⟨D, hD⟩ := (h1.eventually_le_const hδ).exists
  refine ⟨D, t₀, fun t ht => le_trans ?_ hD⟩
  set r : κ → ℝ := Function.update 0 e t
  have hr : r e = t := Function.update_self ..
  have h2 (n : ℕ) : W.piece e (Icc (t - n) (t + n)) ⊆ W.nearTimes r n := by
    rw [← hr]
    exact (subset_iUnion (fun k => W.piece k (Icc (r k - n) (r k + n))) e).trans subset_union_right
  refine (lintegral_mono_set fun q hq => ?_).trans (h r _ C
    ((hB.mono subset_rfl (fun n => subset_union_left) le_rfl).wedge
      ((hB' t ht).mono subset_rfl h2 le_rfl)) D)
  obtain ⟨i, hi, hDi, h3⟩ := hq
  refine .inr ⟨i, hi, hDi, ?_⟩
  by_cases hie : i.1 = e
  · rw [hie, hr]
    exact h3 hie
  · rw [show r i.1 = 0 from Function.update_of_ne hie .., sub_zero, Nat.abs_cast]
    exact_mod_cast hDi

end QuaternionBundle.Ends

end FurtherProofs.InstantonKnot
