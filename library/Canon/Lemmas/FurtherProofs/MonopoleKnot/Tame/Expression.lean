/-
Expressions in smoothing operators on a closed three-manifold, their derivatives and bounds.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.BoundedFunction

/-!
# Expressions in smoothing operators

We consider maps `F s z` of functions `z 0, z 1, …` on a closed three-manifold, depending on a
parameter `s`, that are built from the `z i` and fixed functions by smooth bundle maps, products
with `A u` and with `φ (A u)`, for smoothing operators `A` and bounded smooth functions `φ`.  Such
an expression may depend on `z 0` in any way, and is linear in each `z i` with `i` in a finite set
`S`.

The derivative of an expression at `z 0` along a further function is an expression.  Expressions are
bounded in the Sobolev spaces of paths, uniformly on compact sets of parameters.

## Main definition

* `FurtherProofs.MonopoleKnot.IsExpression e S F`: the class.

## Main results

* `FurtherProofs.MonopoleKnot.IsExpression.isSmoothFunctionFamily`: smooth families.
* `FurtherProofs.MonopoleKnot.IsExpression.exists_deriv`: the derivative.
* `FurtherProofs.MonopoleKnot.IsExpression.exists_pathSize_le`: the bounds.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open MeasureTheory Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace Space Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Expressions in the functions `z 0, z 1, …` and a parameter, linear in the `z i` with `i` in the
finite set. -/
inductive IsExpression (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x) :
    Finset ℕ → (L → (ℕ → Y → W) → Y → W) → Prop
  | base : IsExpression e ∅ fun _ z => z 0
  | slot {i : ℕ} (hi : i ≠ 0) : IsExpression e {i} fun _ z => z i
  | const {v : L → Y → W} (hv : IsSmoothFunctionFamily v) : IsExpression e ∅ fun s _ => v s
  | zero (S : Finset ℕ) : IsExpression e S fun _ _ _ => 0
  | add {S : Finset ℕ} {F G : L → (ℕ → Y → W) → Y → W} (hF : IsExpression e S F)
      (hG : IsExpression e S G) : IsExpression e S fun s z y => F s z y + G s z y
  | clm {S : Finset ℕ} {F : L → (ℕ → Y → W) → Y → W} {B : L → Y → W →L[ℝ] W}
      (hB : IsSmoothFunctionFamily B) (hF : IsExpression e S F) :
      IsExpression e S fun s z y => B s y (F s z y)
  | smul {S S' : Finset ℕ} {F G : L → (ℕ → Y → W) → Y → W} {A : (Y → W) → Y → ℝ}
      (hA : IsSmoothing e A) (hS : Disjoint S S') (hF : IsExpression e S F)
      (hG : IsExpression e S' G) : IsExpression e (S ∪ S') fun s z y => A (F s z) y • G s z y
  | comp {S : Finset ℕ} {F G : L → (ℕ → Y → W) → Y → W} {A : (Y → W) → Y → ℝ} {φ : ℝ → ℝ}
      (hA : IsSmoothing e A) (hφ : IsBoundedSmooth φ) (hF : IsExpression e ∅ F)
      (hG : IsExpression e S G) : IsExpression e S fun s z y => φ (A (F s z) y) • G s z y

namespace IsExpression

variable {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} {S : Finset ℕ}
  {F : L → (ℕ → Y → W) → Y → W}

/-- An expression depends on `z 0` and the `z i` with `i` in the finite set only. -/
theorem congr (hF : IsExpression e S F) (s : L) {z z' : ℕ → Y → W} (h0 : z 0 = z' 0)
    (h : ∀ i ∈ S, z i = z' i) : F s z = F s z' := by
  induction hF with
  | base => exact h0
  | slot _ => exact h _ (Finset.mem_singleton_self _)
  | const _ | zero _ => rfl
  | add _ _ ihF ihG => simp only [ihF h, ihG h]
  | clm _ _ ih => simp only [ih h]
  | smul _ _ _ _ ihF ihG =>
    simp only [ihF fun i hi => h i (Finset.mem_union_left _ hi),
      ihG fun i hi => h i (Finset.mem_union_right _ hi)]
  | comp _ _ _ _ ihF ihG => simp only [ihF fun i hi => absurd hi (Finset.notMem_empty i), ihG h]

variable [CompactSpace Y] (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ)
include he

/-- **Expressions take smooth families to smooth families.** -/
theorem isSmoothFunctionFamily [FiniteDimensional ℝ P] (hF : IsExpression e S F) {s : P → L}
    (hs : ContDiff ℝ ∞ s) {z : P → ℕ → Y → W} (hz : ∀ i, IsSmoothFunctionFamily fun p => z p i) :
    IsSmoothFunctionFamily fun p => F (s p) (z p) := by
  induction hF with
  | base => exact hz 0
  | slot _ => exact hz _
  | const hv => exact hv.comp_left hs
  | zero S => exact contMDiff_const
  | add _ _ ihF ihG => exact ihF.add ihG
  | clm hB _ ih => exact ContMDiff.clm_apply (hB.comp_left hs) ih
  | smul hA _ _ _ ihF ihG => exact (hA.isSmoothFunctionFamily he ihF).smul ihG
  | comp hA hφ _ _ ihF ihG =>
    exact IsSmoothFunctionFamily.smul
      (hφ.contDiff.contMDiff.comp (hA.isSmoothFunctionFamily he ihF)) ihG

omit [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] he in
/-- The functions `z` with `z 0` moved along `z i` form a smooth family. -/
theorem isSmoothFunctionFamily_update {z : ℕ → Y → W} (hz : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, W) ∞ (z i))
    (i j : ℕ) : IsSmoothFunctionFamily fun r : ℝ =>
      Function.update z 0 (fun y => z 0 y + r • z i y) j := by
  rcases eq_or_ne j 0 with rfl | hj
  · simp only [Function.update_self]
    exact (isSmoothFunctionFamily_const (hz 0)).add
      ((contMDiff_fst (I := 𝓘(ℝ)) (J := 𝓡 3)).smul (isSmoothFunctionFamily_const (hz i)))
  · simp only [Function.update_of_ne hj]
    exact isSmoothFunctionFamily_const (hz j)

/-- **The derivative of an expression** is an expression with one more slot. -/
theorem exists_deriv (hF : IsExpression e S F) {i : ℕ} (hi : i ≠ 0) (hiS : i ∉ S) :
    ∃ F' : L → (ℕ → Y → W) → Y → W, IsExpression e (insert i S) F' ∧
      ∀ (s : L) (z : ℕ → Y → W), (∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, W) ∞ (z i)) → ∀ y,
        deriv (fun r : ℝ => F s (Function.update z 0 fun y => z 0 y + r • z i y) y) 0 =
          F' s z y := by
  have h0 : ∀ z : ℕ → Y → W, Function.update z 0 (fun y => z 0 y + (0 : ℝ) • z i y) = z :=
    fun z => by simp
  have hs : ∀ {S : Finset ℕ} {F : L → (ℕ → Y → W) → Y → W}, IsExpression e S F → ∀ (s : L)
      {z : ℕ → Y → W}, (∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, W) ∞ (z i)) → IsSmoothFunctionFamily fun r : ℝ =>
        F s (Function.update z 0 fun y => z 0 y + r • z i y) := fun hF s z hz =>
    hF.isSmoothFunctionFamily he (contDiff_const (c := s)) (isSmoothFunctionFamily_update hz i)
  induction hF with
  | base =>
    refine ⟨fun _ z => z i, by simpa using slot hi, fun s z _ y => ?_⟩
    simp only [Function.update_self]
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const (z i y)).const_add (z 0 y)).deriv
  | @slot j hj =>
    refine ⟨_, zero _, fun s z _ y => ?_⟩
    simp only [Function.update_of_ne hj, deriv_const]
  | const hv => exact ⟨_, zero _, fun s z _ y => deriv_const _ _⟩
  | zero S => exact ⟨_, zero _, fun s z _ y => deriv_const _ _⟩
  | add hF hG ihF ihG =>
    obtain ⟨F', hF', h⟩ := ihF hiS
    obtain ⟨G', hG', h'⟩ := ihG hiS
    refine ⟨_, hF'.add hG', fun s z hz y => ?_⟩
    rw [← h s z hz, ← h' s z hz]
    exact deriv_fun_add ((hs hF s hz).differentiableAt y 0) ((hs hG s hz).differentiableAt y 0)
  | @clm S F B hB hF ih =>
    obtain ⟨F', hF', h⟩ := ih hiS
    refine ⟨_, hF'.clm hB, fun s z hz y => ?_⟩
    rw [← h s z hz]
    exact ((B s y).hasFDerivAt.comp_hasDerivAt 0
      ((hs hF s hz).differentiableAt y 0).hasDerivAt).deriv
  | @smul S S' F G A hA hS hF hG ihF ihG =>
    rw [Finset.mem_union, not_or] at hiS
    obtain ⟨F', hF', h⟩ := ihF hiS.1
    obtain ⟨G', hG', h'⟩ := ihG hiS.2
    have h1 := hF.smul hA (Finset.disjoint_insert_right.2 ⟨hiS.1, hS⟩) hG'
    have h2 := hF'.smul hA (Finset.disjoint_insert_left.2 ⟨hiS.2, hS⟩) hG
    rw [Finset.union_insert] at h1
    rw [Finset.insert_union] at h2
    refine ⟨_, h1.add h2, fun s z hz y => ?_⟩
    have hA' := hA.isSmoothFunctionFamily he (hs hF s hz)
    rw [deriv_fun_smul (hA'.differentiableAt y 0) ((hs hG s hz).differentiableAt y 0),
      hA.deriv he (hs hF s hz), h0, h' s z hz]
    simp only [h s z hz]
  | @comp S F G A φ hA hφ hF hG ihF ihG =>
    obtain ⟨F', hF', h⟩ := ihF (Finset.notMem_empty i)
    obtain ⟨G', hG', h'⟩ := ihG hiS
    have h1 := hF.comp hA hφ hG'
    have h2 := hF.comp hA hφ.deriv (hF'.smul hA (by simpa using hiS) hG)
    rw [Finset.insert_union, Finset.empty_union] at h2
    refine ⟨_, h1.add h2, fun s z hz y => ?_⟩
    have hA' := hA.isSmoothFunctionFamily he (hs hF s hz)
    have hφ' := (hφ.contDiff.differentiable (by simp) _).hasDerivAt.comp (0 : ℝ)
      (hA'.differentiableAt y 0).hasDerivAt
    refine (hφ'.smul ((hs hG s hz).differentiableAt y 0).hasDerivAt).deriv.trans ?_
    simp only [Function.comp_apply, h0, hA.deriv he (hs hF s hz), h' s z hz, h s z hz, mul_smul]

variable {ρ : Measure (ℝ × Y)} [IsFiniteMeasure ρ] {D : Finset (Option (Fin 3))} {c : ℕ} {K : Set L}

/-- **Expressions are bounded** in the Sobolev spaces of paths.  One slot `i₀` may be measured in a
lower order `j`, and then so is the value. -/
theorem exists_pathSize_le (hρ : IsScale e W ρ D c) (hK : IsCompact K) {j k : ℕ} (hjk : j ≤ k)
    (hck : c ≤ k) (R : ℝ≥0) (i₀ : ℕ) (hF : IsExpression e S F) :
    ∃ C : ℝ≥0, ∀ s ∈ K, ∀ z : ℕ → ℝ → Y → W, (∀ i, IsSmoothFunctionFamily (z i)) →
      pathSize e ρ D k (z 0) ≤ R →
      pathSize e ρ D (if i₀ ∈ S then j else k) (fun t => F s fun i => z i t) ≤
        C * ∏ i ∈ S, pathSize e ρ D (if i = i₀ then j else k) (z i) := by
  have hs : ∀ {S : Finset ℕ} {F : L → (ℕ → Y → W) → Y → W}, IsExpression e S F → ∀ (s : L)
      {z : ℕ → ℝ → Y → W}, (∀ i, IsSmoothFunctionFamily (z i)) →
      IsSmoothFunctionFamily fun t : ℝ => F s fun i => z i t := fun hF s z hz =>
    hF.isSmoothFunctionFamily he (contDiff_const (c := s)) hz
  induction hF with
  | base => exact ⟨R, fun s _ z _ hR => by simpa using hR⟩
  | @slot i hi =>
    refine ⟨1, fun s _ z _ _ => ?_⟩
    simp only [Finset.mem_singleton, Finset.prod_singleton, eq_comm, ENNReal.coe_one, one_mul]
    exact le_rfl
  | const hv =>
    obtain ⟨C, hC⟩ := exists_pathSize_const_le (ρ := ρ) (D := D) he hK k hv
    exact ⟨C, fun s hs z _ _ => by simpa using hC s hs⟩
  | zero S => exact ⟨0, fun s _ z _ _ => by simp [pathSize_zero_fun]⟩
  | add hF hG ihF ihG =>
    obtain ⟨C, hC⟩ := ihF
    obtain ⟨C', hC'⟩ := ihG
    refine ⟨2 * (C + C'), fun s hsK z hz hR => ?_⟩
    refine (pathSize_add_le he _ (hs hF s hz) (hs hG s hz)).trans ?_
    push_cast
    rw [mul_assoc, add_mul]
    gcongr
    exacts [hC s hsK z hz hR, hC' s hsK z hz hR]
  | clm hB hF ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨C', hC'⟩ := exists_pathSize_clm_le (ρ := ρ) (D := D) he hK _ hB
    refine ⟨C' * C, fun s hsK z hz hR => (hC' s hsK _ (hs hF s hz)).trans ?_⟩
    push_cast
    rw [mul_assoc]
    gcongr
    exact hC s hsK z hz hR
  | @smul S S' F G A hA hS hF hG ihF ihG =>
    obtain ⟨C, hC⟩ := ihF
    obtain ⟨C', hC'⟩ := ihG
    have h : ∃ C : ℝ≥0, ∀ u w : ℝ → Y → W, IsSmoothFunctionFamily u → IsSmoothFunctionFamily w →
        pathSize e ρ D (if i₀ ∈ S ∪ S' then j else k) (fun t y => A (u t) y • w t y) ≤
          C * (pathSize e ρ D (if i₀ ∈ S then j else k) u *
            pathSize e ρ D (if i₀ ∈ S' then j else k) w) := by
      have h2 : i₀ ∈ S → i₀ ∉ S' := fun h h' => Finset.disjoint_left.1 hS h h'
      by_cases h : i₀ ∈ S <;> by_cases h' : i₀ ∈ S' <;> simp only [Finset.mem_union, h, h', or_true,
        or_false, if_true, if_false]
      · exact absurd h' (h2 h)
      all_goals exact hρ.exists_pathSize_smul_le he (by lia) (by lia) (by lia) hA
    obtain ⟨C₁, h₁⟩ := h
    refine ⟨C₁ * (C * C'), fun s hsK z hz hR => (h₁ _ _ (hs hF s hz) (hs hG s hz)).trans ?_⟩
    rw [Finset.prod_union hS]
    push_cast
    rw [mul_assoc, mul_mul_mul_comm]
    gcongr
    exacts [hC s hsK z hz hR, hC' s hsK z hz hR]
  | @comp S F G A φ hA hφ hF hG ihF ihG =>
    obtain ⟨C, hC⟩ := ihF
    obtain ⟨C', hC'⟩ := ihG
    simp only [Finset.notMem_empty, if_false, Finset.prod_empty, mul_one] at hC
    obtain ⟨C₁, h₁⟩ := hρ.exists_pathSize_comp_smul_le he (j := if i₀ ∈ S then j else k)
      (by split_ifs <;> lia) hck hA C hφ
    refine ⟨C₁ * C', fun s hsK z hz hR =>
      (h₁ _ _ (hs hF s hz) (hs hG s hz) (hC s hsK z hz hR)).trans ?_⟩
    push_cast
    rw [mul_assoc]
    gcongr
    exact hC' s hsK z hz hR

end IsExpression

end FurtherProofs.MonopoleKnot
