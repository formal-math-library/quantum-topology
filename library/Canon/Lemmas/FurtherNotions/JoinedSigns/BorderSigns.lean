/-
Signs of borders of an operator over a cobordism that is invertible with the border and no weight.
-/
import Canon.Lemmas.FurtherNotions.JoinedSigns.GivenJoined
import Canon.Lemmas.FurtherProofs.SingularSigns.BordismSolutions

/-!
# Signs of borders without a weight

If an operator over a cobordism with invertible limits is invertible with a border, then it is so
for all small weights.  So the border has a sign.

## Main result

* `FurtherProofs.Orbifold.BordismSpaces.exists_hasSign_of_isExtension`: **the sign**.
-/

open scoped Manifold Quaternion Topology
open Set SingularInstanton MeasureTheory Filter

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (ImaginaryForm IsMultiple corner)

set_option maxSynthPendingDepth 3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] [T2Space X] {T : MetricFrame I X 4} {F : QuaternionBundle T} {V : ℝ → Set ℍ[ℝ]}
  {G R : Gram4} {A₀ : PairPath} {r : X → ℝ × ℍ[ℝ]} {𝒮 : BordismSpaces F V G R r}
  {N₁ N₀ : SliceDatum (𝓡 3)} {W : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀}
  {c : Fin 1 ⊕ Fin 1 → ℝ} {L : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
  {β₁ : N₁.ZeroTerm} {β₀ : N₀.ZeroTerm} {δ : F.WeightSigns}

/-- **A border** with which an operator is invertible has a sign for all small weights. -/
theorem BordismSpaces.exists_hasSign_of_isExtension
    (hr : QuaternionBundle.Ends.IsClock W (fun x => (r x).1) c) (h : IsCobordism V G A₀ R F r)
    (hLW : L ∈ W.operators β₁ β₀) (h₁ : (N₁.line (.const ℝ β₁)).IsInvertible)
    (h₀ : (N₀.line (.const ℝ β₀)).IsInvertible) (hδ : W.AreWeightSigns β₁ β₀ δ)
    {b : Border PairPath PairPath} (hb : (cobordismSpaces V G).IsWeightedBorder b)
    {S : F.imaginaryForms.jets × (Fin (classBorder b).m → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 T.volume × (Fin (classBorder b).n → ℝ)}
    (hS : (𝒮.realisation 0).IsExtension L (classBorder b) S) (i : S.IsInvertible) :
    ∃ s, IsUnit s ∧ 𝒮.HasSign hr.isExponent L δ b s := by
  obtain ⟨ε₁, hε₁, h2⟩ := exists_forall_mem_Ioc hδ.eventually_isInvertible
  obtain ⟨ε₂, hε₂, K, hK⟩ := hδ.exists_orientsMoving
  have hε := lt_min hε₁ hε₂
  have hi (ε : Icc 0 (min ε₁ ε₂)) : (N₁.line (.const ℝ (N₁.weightedTerm β₁ ε))).IsInvertible ∧
      (N₀.line (.const ℝ (N₀.weightedTerm β₀ ε))).IsInvertible := by
    obtain ⟨ε, hε₀, hε₃⟩ := ε
    rcases hε₀.eq_or_lt with rfl | hε₀
    · simpa [SliceDatum.weightedTerm] using ⟨h₁, h₀⟩
    · exact h2 ε ⟨hε₀, hε₃.trans (min_le_left _ _)⟩
  replace hK := hK.comap (continuous_inclusion (Ioc_subset_Ioc_right (min_le_right ε₁ ε₂)))
  obtain ⟨τ, hτ, h3⟩ := QuaternionBundle.Cobordism.exists_weightSigns (W := W) (convex_Icc _ _)
    (right_mem_Icc.2 hε.le) (fun ε => (hi ε).1) (fun ε => (hi ε).2)
      (hK.orients ⟨_, right_mem_Ioc.2 hε⟩)
  have h4 : corner S ∈ W.operators (N₁.weightedTerm β₁ 0) (N₀.weightedTerm β₀ 0) := by
    have e : corner S = L := ContinuousLinearMap.ext fun x => (hS.fst_eq x 0).trans (by simp)
    simpa [e, SliceDatum.weightedTerm] using hLW
  refine ⟨τ 0 S, .of_mul_eq_one _ (((hτ.orients ⟨0, left_mem_Icc.2 hε.le⟩).mul_eq_sign h4 h4 i
    i).trans (InstantonKnot.sign_self S)), ?_⟩
  have h5 := hasSign_of_hasSign_zero hr h hLW hε ⟨_, hτ⟩ hb ⟨S, hS, i, rfl⟩
  have h6 := hτ.comap (continuous_inclusion Ioc_subset_Icc_self)
  have : PreconnectedSpace (Ioc 0 (min ε₁ ε₂)) := Subtype.preconnectedSpace isPreconnected_Ioc
  have h7 := h6.isMultiple (hK.of_isMoving h6.toIsMoving) (c := 1)
    (z₀ := ⟨_, right_mem_Ioc.2 hε⟩) fun _ _ S hS i => by rw [h3 S hS i, one_mul, one_mul]
  filter_upwards [h5, Ioc_mem_nhdsGT hε] with ε ⟨S', hS', i', e⟩ hε'
  refine ⟨S', hS', i', ?_⟩
  rw [h7 ⟨ε, hε'⟩ S' ?_ i', one_mul]
  · exact e
  · have e' : corner S' = F.withWeight (hr.isExponent.const_mul ε) L :=
      ContinuousLinearMap.ext fun x => (hS'.fst_eq x 0).trans (by simp)
    exact e' ▸ QuaternionBundle.Cobordism.withWeight_mem hr hLW ε

end FurtherProofs.Orbifold
