/-
Derivatives of the twisted functions given by the holonomy along a family of paths.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.PathDerivatives
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.PathGain

/-!
# Derivatives of the holonomy terms

The holonomies along the paths of a family, multiplied by three weights with compact support in the
box, give three twisted functions.  Their derivatives along the frame, and those of their first
variation, are bounded by averages over the paths and over the group.

## Main results

* `FurtherProofs.PropertyP.PathFamily.exists_orderSize_holonomy_le`,
  `FurtherProofs.PropertyP.PathFamily.exists_orderSize_holonomyDeriv_le`: derivatives of all
  orders.
* `FurtherProofs.PropertyP.PathFamily.exists_jetSize_holonomyDeriv_le`: the first derivatives of
  the first variation.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- The size of a smooth form with its derivatives is a continuous function. -/
theorem exists_continuous_orderSize {ι κ : Type*} [Fintype ι] [Fintype κ]
    {e : ι → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ) (k : ℕ)
    {a : κ → M → ℍ[ℝ]} (ha : ∀ j, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (a j)) :
    ∃ f : M → ℝ≥0, Continuous f ∧ orderSize e k a = fun x => (f x : ℝ≥0∞) := by
  induction k generalizing a with
  | zero =>
    refine ⟨fun x => ∑ j, ‖a j x‖₊, continuous_finsetSum _ fun j _ => (ha j).continuous.nnnorm,
      funext fun x => ?_⟩
    rw [ENNReal.ofNNReal_finsetSum]
    rfl
  | succ k ih =>
    obtain ⟨f, hf, hfa⟩ := ih ha
    choose g hg hga using fun i => ih fun j =>
      contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn i)) (ha j)
    refine ⟨fun x => f x + ∑ i, g i x, hf.add (continuous_finsetSum _ fun i _ => hg i),
      funext fun x => ?_⟩
    rw [ENNReal.coe_add, ENNReal.ofNNReal_finsetSum]
    simp only [orderSize, hfa, hga]

variable [MeasurableSpace E] [BorelSpace E] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [SigmaCompactSpace M] [BoundarylessManifold I M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] [Fintype G]
  {q : G → ℍ[ℝ]}

namespace PathFamily

variable (γ : PathFamily e G)

omit [Group G] in
theorem sum_mul_le (u v : G → ℝ≥0∞) : ∑ g, u g * v g ≤ (∑ g, u g) * ∑ g, v g := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun g _ => mul_le_mul_right
    (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ g)) _

omit [MeasurableSpace E] [BorelSpace E] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [SigmaCompactSpace M] [Fintype G] in
/-- The integral of the size of a form along the paths. -/
theorem exists_ofReal_pathNorm_le (he : IsLocalFrameOn I E ∞ e univ) :
    ∃ c : ℝ≥0, ∀ a : Fin 4 → M → ℍ[ℝ], (∀ j, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (a j)) → ∀ p ∈ γ.box,
      ENNReal.ofReal (γ.pathNorm a p) ≤ c * γ.sweep (formSize a) (γ.coord p) := by
  obtain ⟨c, hc⟩ := γ.exists_familySize_le he 0
  refine ⟨c, fun a ha p hp => le_trans (le_of_eq ?_) (hc a ha p hp)⟩
  rw [familySize, pathNorm, pathSize]
  simp only [norm_iteratedFDeriv_zero]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M] [MeasurableSpace M]
  [BorelSpace M] [SigmaCompactSpace M] [BoundarylessManifold I M] in
/-- The averages of a smooth form are finite. -/
theorem sum_sweep_ne_top (he : IsLocalFrameOn I E ∞ e univ) (k : ℕ) {a : Fin 4 → M → ℍ[ℝ]}
    (ha : ∀ j, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (a j)) (x : M) :
    ∑ g : G, γ.sweep (orderSize e k a) (g • x) ≠ ⊤ := by
  obtain ⟨f, hf, hfa⟩ := exists_continuous_orderSize he k ha
  refine (ENNReal.sum_lt_top.2 fun g _ => ?_).ne
  by_cases hx : g • x ∈ γ.coord '' γ.box
  · obtain ⟨p, hp, hpx⟩ := hx
    rw [← hpx, γ.sweep_coord _ hp, hfa]
    exact setLIntegral_lt_top_of_isCompact (by simp) isCompact_Icc
      (hf.comp (γ.contMDiff_point.continuous.comp (by fun_prop)))
  · rw [γ.sweep_eq_zero _ hx]
    exact ENNReal.zero_lt_top

variable {γ} {w : Fin 3 → (Fin 4 → ℝ) → ℝ}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] in
/-- **Derivatives of all orders of the holonomy term.** -/
theorem exists_orderSize_holonomy_le (ht : IsTwist e q) (he : IsLocalFrameOn I E ∞ e univ)
    (hw : ∀ i, γ.IsBoxFunction (w i)) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ (A : Fin 4 → M → ℍ[ℝ]) (x : M) (R : ℝ≥0), IsConnection I q A → 1 ≤ R →
      (∀ i, 1 ≤ i → i ≤ m → ∑ g : G, γ.sweep (orderSize e i A) (g • x) ≤ R ^ i) →
        orderSize e m (γ.term q w (γ.holonomy q A)) x ≤ C * R ^ m := by
  obtain ⟨D, hD⟩ := exists_orderSize_term_le ht he hw m
  obtain ⟨C, hC⟩ := γ.exists_boxSize_holonomy_le he (ht.norm_eq_one γ.element) m
  refine ⟨D * (Fintype.card G * C), fun A x R hA hR h => (hD _ (contDiff_holonomy hA) x).trans ?_⟩
  rw [ENNReal.coe_mul, mul_assoc]
  refine mul_le_mul_right ((Finset.sum_le_sum fun g _ => ?_).trans_eq
    (b := ∑ _g : G, (C : ℝ≥0∞) * R ^ m) ?_) _
  · by_cases hx : g • x ∈ γ.coord '' γ.box
    · obtain ⟨p, hp, hpx⟩ := hx
      rw [← hpx, γ.push_coord _ hp]
      refine hC A p R hA hp hR fun i hi1 hi => ?_
      rw [hpx]
      exact (Finset.single_le_sum (f := fun g : G => γ.sweep (orderSize e i A) (g • x))
        (fun _ _ => zero_le) (Finset.mem_univ g)).trans (h i hi1 hi)
    · rw [γ.push_eq_zero _ hx]
      exact zero_le
  · simp [mul_assoc]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] in
/-- **Derivatives of all orders of the first variation of the term.** -/
theorem exists_orderSize_holonomyDeriv_le (ht : IsTwist e q) (he : IsLocalFrameOn I E ∞ e univ)
    (hw : ∀ i, γ.IsBoxFunction (w i)) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ (A a : Fin 4 → M → ℍ[ℝ]) (x : M) (R B : ℝ≥0), IsConnection I q A →
      IsConnection I q a → 1 ≤ R →
      (∀ i, 1 ≤ i → i ≤ m → ∑ g : G, γ.sweep (orderSize e i A) (g • x) ≤ R ^ i) →
      (∀ i ≤ m, ∑ g : G, γ.sweep (orderSize e i a) (g • x) ≤ B * R ^ i) →
        orderSize e m (γ.term q w (γ.holonomyDeriv q A a)) x ≤ C * B * R ^ m := by
  obtain ⟨D, hD⟩ := exists_orderSize_term_le ht he hw m
  obtain ⟨C, hC⟩ := γ.exists_boxSize_holonomyDeriv_le he (ht.norm_eq_one γ.element) m
  refine ⟨D * (Fintype.card G * C), fun A a x R B hA ha hR h h' =>
    (hD _ (contDiff_holonomyDeriv hA ha) x).trans ?_⟩
  rw [ENNReal.coe_mul, mul_assoc, mul_assoc]
  refine mul_le_mul_right ((Finset.sum_le_sum fun g _ => ?_).trans_eq
    (b := ∑ _g : G, (C : ℝ≥0∞) * B * R ^ m) ?_) _
  · by_cases hx : g • x ∈ γ.coord '' γ.box
    · obtain ⟨p, hp, hpx⟩ := hx
      rw [← hpx, γ.push_coord _ hp]
      refine hC A a p R B hA ha hp hR (fun i hi1 hi => ?_) fun i hi => ?_
      · rw [hpx]
        exact (Finset.single_le_sum (f := fun g : G => γ.sweep (orderSize e i A) (g • x))
          (fun _ _ => zero_le) (Finset.mem_univ g)).trans (h i hi1 hi)
      · rw [hpx]
        exact (Finset.single_le_sum (f := fun g : G => γ.sweep (orderSize e i a) (g • x))
          (fun _ _ => zero_le) (Finset.mem_univ g)).trans (h' i hi)
    · rw [γ.push_eq_zero _ hx]
      exact zero_le
  · simp [mul_assoc]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] in
/-- **The first derivatives of the first variation of the term.** -/
theorem exists_jetSize_holonomyDeriv_le (ht : IsTwist e q) (he : IsLocalFrameOn I E ∞ e univ)
    (hw : ∀ i, γ.IsBoxFunction (w i)) :
    ∃ C : ℝ≥0, ∀ (A a : Fin 4 → M → ℍ[ℝ]) (x : M), IsConnection I q A → IsConnection I q a →
      orderSize e 1 (γ.term q w (γ.holonomyDeriv q A a)) x ≤
        C * (2 * (∑ g : G, γ.sweep (jetSize e a) (g • x)) +
          (∑ g : G, γ.sweep (jetSize e A) (g • x)) * ∑ g : G, γ.sweep (formSize a) (g • x)) := by
  obtain ⟨C, hC⟩ := exists_orderSize_holonomyDeriv_le ht he hw 1
  refine ⟨C, fun A a x hA ha => ?_⟩
  have hX := γ.sum_sweep_ne_top (G := G) he 1 (fun j => (hA j).1) x
  have hY := γ.sum_sweep_ne_top (G := G) he 0 (fun j => (ha j).1) x
  have hZ := γ.sum_sweep_ne_top (G := G) he 1 (fun j => (ha j).1) x
  have hYZ : ∑ g : G, γ.sweep (orderSize e 0 a) (g • x) ≤
      ∑ g : G, γ.sweep (orderSize e 1 a) (g • x) :=
    Finset.sum_le_sum fun g _ => γ.sweep_mono (orderSize_le_succ 0 a) _
  change orderSize e 1 (γ.term q w (γ.holonomyDeriv q A a)) x ≤
    C * (2 * (∑ g : G, γ.sweep (orderSize e 1 a) (g • x)) +
      (∑ g : G, γ.sweep (orderSize e 1 A) (g • x)) * ∑ g : G, γ.sweep (orderSize e 0 a) (g • x))
  have key := hC A a x
  lift ∑ g : G, γ.sweep (orderSize e 1 A) (g • x) to ℝ≥0 using hX with X hX'
  lift ∑ g : G, γ.sweep (orderSize e 0 a) (g • x) to ℝ≥0 using hY with Y hY'
  lift ∑ g : G, γ.sweep (orderSize e 1 a) (g • x) to ℝ≥0 using hZ with Z hZ'
  have h1 : ∀ ε : ℝ≥0, 0 < ε → orderSize e 1 (γ.term q w (γ.holonomyDeriv q A a)) x ≤
      ((C * ((Y + ε) * (1 + X) + Z) : ℝ≥0) : ℝ≥0∞) := fun ε hε => by
    have hε' : Y + ε ≠ 0 := (hε.trans_le le_add_self).ne'
    have h2 : (Y + ε) * (1 + X + Z / (Y + ε)) = (Y + ε) * (1 + X) + Z := by
      rw [mul_add, mul_div_cancel₀ _ hε']
    refine (key (1 + X + Z / (Y + ε)) (Y + ε) hA ha (by rw [add_assoc]; exact le_self_add)
      (fun i hi1 hi => ?_) fun i hi => ?_).trans_eq ?_
    · obtain rfl : i = 1 := le_antisymm hi hi1
      rw [← hX', pow_one]
      exact mod_cast (le_add_self (a := X) (b := 1)).trans le_self_add
    · interval_cases i
      · rw [← hY', pow_zero, mul_one]
        exact mod_cast le_self_add
      · rw [← hZ', pow_one, ← ENNReal.coe_mul, h2]
        exact mod_cast le_add_self
    · rw [pow_one, mul_assoc, ← ENNReal.coe_mul, h2, ENNReal.coe_mul]
  have h3 : orderSize e 1 (γ.term q w (γ.holonomyDeriv q A a)) x ≤
      ((C * ((Y + 0) * (1 + X) + Z) : ℝ≥0) : ℝ≥0∞) := by
    have h4 : Continuous fun ε : ℝ≥0 => ((C * ((Y + ε) * (1 + X) + Z) : ℝ≥0) : ℝ≥0∞) :=
      ENNReal.continuous_coe.comp (by fun_prop)
    refine ge_of_tendsto ((h4.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))) ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε using h1 ε hε
  refine h3.trans ?_
  have h5 : C * ((Y + 0) * (1 + X) + Z) ≤ C * (2 * Z + X * Y) := by
    have h6 : Y ≤ Z := mod_cast hYZ
    refine mul_le_mul_right ?_ _
    calc (Y + 0) * (1 + X) + Z = Y + Z + X * Y := by ring
      _ ≤ Z + Z + X * Y := by gcongr
      _ = 2 * Z + X * Y := by ring
  exact mod_cast h5

end PathFamily

end FurtherProofs.PropertyP
