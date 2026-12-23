/-
Forms on manifolds with a common long neck, carried along when the halves are exchanged.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Family
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfTransfer
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.HalfExchange

/-!
# The exchange of halves with gauge transformations

Let connections on manifolds with a common long neck be gauge equivalent to given ones on the left
halves and on the right halves.  The gauge transformations carry forms along when one of the halves
is replaced.  If those which belong to the left half and to the right half agree on the neck up to
sign, the order does not matter, and a rotation of both is an isomorphism.

## Main results

* `FurtherProofs.PropertyP.IsNeckFamily.halfTransfer_comm`: the order does not matter.
* `FurtherProofs.PropertyP.IsNeckFamily.isComplexIso_exchange`: the exchange of halves.
* `FurtherProofs.PropertyP.IsNeckFamily.exists_isHalfTransfer`: the linearised equations are
  carried along, up to a small error.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type*} [Group G]

/-- Conjugations by products which agree up to sign. -/
private theorem conj_conj_eq {a b c d : ℍ[ℝ]} (h : a * b = c * d ∨ a * b = -(c * d)) (v : ℍ[ℝ]) :
    a * (b * v * b⁻¹) * a⁻¹ = c * (d * v * d⁻¹) * c⁻¹ := by
  have h1 : ∀ a b : ℍ[ℝ], a * (b * v * b⁻¹) * a⁻¹ = a * b * v * (a * b)⁻¹ := fun a b => by
    simp only [mul_inv_rev, mul_assoc]
  rcases h with h | h
  · rw [h1, h1, h]
  · rw [h1, h1, h, inv_neg, neg_mul, neg_mul_neg]

/-- Quotients of quotients. -/
private theorem mul_eq_of_div_eq {u u₁ u₂ u₃ v v₁ v₂ v₃ : ℍ[ℝ]} (hu : u ≠ 0) (hu₃ : u₃ ≠ 0)
    (h : u * v⁻¹ * (u₁ * v₁⁻¹)⁻¹ = u₂ * v₂⁻¹ * (u₃ * v₃⁻¹)⁻¹) :
    u⁻¹ * u₂ * (v₂⁻¹ * v₃) = v⁻¹ * v₁ * (u₁⁻¹ * u₃) := by
  have h1 := congrArg (fun x => u⁻¹ * x * u₃) h
  simpa [mul_assoc, hu, hu₃] using h1.symm

section Half

variable {L M M' : Type*} [TopologicalSpace L] [ChartedSpace H L] [MulAction G L]
  [TopologicalSpace M] [ChartedSpace H M] [MulAction G M] [TopologicalSpace M'] [ChartedSpace H M']
  [MulAction G M'] {e' : Fin 4 → (x : L) → TangentSpace I x}
  {e : Fin 4 → (x : M) → TangentSpace I x} {f : Fin 4 → (x : M') → TangentSpace I x}
  {i : OpenPartialHomeomorph L M} {k : OpenPartialHomeomorph L M'} {s : L → ℝ} {σ : M → ℝ}
  {τ : M' → ℝ} {T : ℝ} {p : ℝ → ℝ} {w w' : L → ℍ[ℝ]}

/-- Forms which are carried along a half and back. -/
theorem IsNeckHalf.halfTransfer_halfTransfer (h : IsNeckHalf G e' e i s σ T)
    (h' : IsNeckHalf G e' f k s τ T) (hT : 0 < T) (hp0 : ∀ t, 1 / 6 ≤ t → p t = 0)
    (hw : ∀ x, w' x * w x = 1) (φ : M → FormSpace) (y : M) :
    halfTransfer k i (fun y => p (σ y / T)) w' (halfTransfer i k (fun y => p (τ y / T)) w φ) y =
      (p (σ y / T) * p (σ y / T)) • φ y := by
  by_cases hy : p (σ y / T) = 0
  · simp [halfTransfer, hy]
  have h1 : σ y < T := by
    have h1 : σ y / T < 1 / 6 := lt_of_not_ge fun h => hy (hp0 _ h)
    rw [div_lt_iff₀ hT] at h1
    linarith
  have h2 : y ∈ i.target := by rwa [h.target_eq]
  have h3 : s (i.symm y) < 2 * T := by simpa [h.source_eq] using i.map_target h2
  have h4 : i.symm y ∈ k.source := by rwa [h'.source_eq]
  have h5 : τ (k (i.symm y)) = σ y := by
    rw [h'.apply_eq _ h3, ← h.apply_eq _ h3, i.right_inv h2]
  have h6 : ∀ v, twistForm w' (i.symm y) (twistForm w (i.symm y) v) = v := fun v => by
    ext j : 1
    simpa using conj_conj_eq (c := 1) (d := 1) (.inl ((hw (i.symm y)).trans (one_mul 1).symm)) (v j)
  simp only [halfTransfer, k.left_inv h4, i.right_inv h2, h5, ContinuousLinearMap.map_smul, h6,
    smul_smul]

omit [ChartedSpace H M] [MulAction G M] in
/-- Complex structures which agree on the half. -/
theorem IsNeckHalf.halfTransfer_formLeft (h' : IsNeckHalf G e' f k s τ T) (hT : 0 < T)
    (hp0 : ∀ t, 1 / 6 ≤ t → p t = 0) {z : M → ℍ[ℝ]} {z' : M' → ℍ[ℝ]}
    (hz : ∀ x, s x < 2 * T → z (i x) = z' (k x)) (φ : M → FormSpace) (y : M') :
    halfTransfer i k (fun y => p (τ y / T)) w (fun x => formLeft (z x) (φ x)) y =
      formLeft (z' y) (halfTransfer i k (fun y => p (τ y / T)) w φ y) := by
  by_cases hy : p (τ y / T) = 0
  · simp [halfTransfer, hy]
  have h1 : y ∈ k.target := by
    have h1 : τ y / T < 1 / 6 := lt_of_not_ge fun h => hy (hp0 _ h)
    rw [div_lt_iff₀ hT] at h1
    rw [h'.target_eq]
    show τ y < T
    linarith
  have h2 : s (k.symm y) < 2 * T := by simpa [h'.source_eq] using k.map_target h1
  rw [halfTransfer, halfTransfer, hz _ h2, k.right_inv h1, twistForm, mapForm_formLeft,
    ContinuousLinearMap.map_smul]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ M'] [MeasurableSpace M'] [BorelSpace M']
  [BoundarylessManifold I M'] [SigmaCompactSpace M']

/-- Forms which agree almost everywhere are carried to such forms. -/
theorem IsNeckHalf.halfTransfer_congr (h : IsNeckHalf G e' e i s σ T)
    (h' : IsNeckHalf G e' f k s τ T) (hT : 0 < T) (hp0 : ∀ t, 1 / 6 ≤ t → p t = 0)
    {φ φ' : M → FormSpace} (hφ : φ =ᵐ[frameVolume e] φ') :
    halfTransfer i k (fun y => p (τ y / T)) w φ =ᵐ[frameVolume f]
      halfTransfer i k (fun y => p (τ y / T)) w φ' := by
  filter_upwards [ae_comp_of_isFrameIdentification
    (h'.identification.symm.trans h.identification) hφ] with y hy
  by_cases hy' : p (τ y / T) = 0
  · simp only [halfTransfer, hy', zero_smul]
  have h1 : y ∈ k.target := by
    have h1 : τ y / T < 1 / 6 := lt_of_not_ge fun h => hy' (hp0 _ h)
    rw [div_lt_iff₀ hT] at h1
    rw [h'.target_eq]
    show τ y < T
    linarith
  have h2 : k.symm y ∈ i.source := by
    rw [h.source_eq, ← h'.source_eq]
    exact k.map_target h1
  exact congrArg (fun v => p (τ y / T) • twistForm w (k.symm y) v) (hy ⟨h1, h2⟩)

/-- Complex structures which agree on the half, almost everywhere. -/
private theorem ae_eq_formLeft (h : IsNeckHalf G e' e i s σ T) (h' : IsNeckHalf G e' f k s τ T)
    (hT : 0 < T) (hp0 : ∀ t, 1 / 6 ≤ t → p t = 0) {z : M → ℍ[ℝ]} {z' : M' → ℍ[ℝ]}
    (hz : ∀ x, s x < 2 * T → z (i x) = z' (k x)) {φ φ' : M → FormSpace} {g g' g'' : M' → FormSpace}
    (h1 : φ' =ᵐ[frameVolume e] fun x => formLeft (z x) (φ x))
    (h2 : g =ᵐ[frameVolume f] halfTransfer i k (fun y => p (τ y / T)) w φ)
    (h3 : g' =ᵐ[frameVolume f] halfTransfer i k (fun y => p (τ y / T)) w φ')
    (h4 : g'' =ᵐ[frameVolume f] fun y => formLeft (z' y) (g y)) : g' =ᵐ[frameVolume f] g'' := by
  filter_upwards [h2, h3, h4, h.halfTransfer_congr h' hT hp0 h1] with y g1 g2 g3 g4
  rw [g2, g4, g3, g1, h'.halfTransfer_formLeft hT hp0 hz]

end Half

section Family

variable {κ κ' : Type*}
  {X : κ → κ' → Type*} [∀ a b, TopologicalSpace (X a b)] [∀ a b, ChartedSpace H (X a b)]
  [∀ a b, MulAction G (X a b)]
  {L : κ → Type*} [∀ a, TopologicalSpace (L a)] [∀ a, ChartedSpace H (L a)]
  [∀ a, MulAction G (L a)]
  {R : κ' → Type*} [∀ b, TopologicalSpace (R b)] [∀ b, ChartedSpace H (R b)]
  [∀ b, MulAction G (R b)]
  {e : ∀ a b, Fin 4 → (x : X a b) → TangentSpace I x}
  {e' : ∀ a, Fin 4 → (x : L a) → TangentSpace I x} {e'' : ∀ b, Fin 4 → (x : R b) → TangentSpace I x}
  {i : ∀ a b, OpenPartialHomeomorph (L a) (X a b)} {k : ∀ a b, OpenPartialHomeomorph (R b) (X a b)}
  {s : ∀ a, L a → ℝ} {s' : ∀ b, R b → ℝ} {σ : ∀ a b, X a b → ℝ} {N : Type*} {Θ : ∀ a, ℝ × N → L a}
  {Ξ : ∀ b, ℝ × N → R b} {T : ℝ} {p r : ℝ → ℝ} {U : ∀ a, κ' → L a → ℍ[ℝ]} {V : κ → ∀ b, R b → ℍ[ℝ]}

/-- **Forms carried along both halves**: the order does not matter. -/
theorem IsNeckFamily.halfTransfer_comm (h : IsNeckFamily G e' e'' e i k s s' σ Θ Ξ T) (hT : 0 < T)
    (hp0 : ∀ t, 1 / 6 ≤ t → p t = 0) (hr0 : ∀ t, 1 / 6 ≤ t → r t = 0)
    (hU : ∀ a b x, U a b x ≠ 0)
    (hUV : ∀ a a' b b' t y, T / 2 < t → t < 3 / 2 * T →
      let g a b := U a b (Θ a (t, y)) * (V a b (Ξ b (2 * T - t, y)))⁻¹
      g a b * (g a' b)⁻¹ = g a b' * (g a' b')⁻¹ ∨ g a b * (g a' b)⁻¹ = -(g a b' * (g a' b')⁻¹))
    (a a' : κ) (b b' : κ') (φ : X a' b' → FormSpace) (y : X a b) :
    halfTransfer (i a b') (i a b) (fun y => p (σ a b y / T)) (fun x => (U a b x)⁻¹ * U a b' x)
        (halfTransfer (k a' b') (k a b') (fun y => r (-σ a b' y / T))
          (fun x => (V a b' x)⁻¹ * V a' b' x) φ) y =
      halfTransfer (k a' b) (k a b) (fun y => r (-σ a b y / T)) (fun x => (V a b x)⁻¹ * V a' b x)
        (halfTransfer (i a' b') (i a' b) (fun y => p (σ a' b y / T))
          (fun x => (U a' b x)⁻¹ * U a' b' x) φ) y := by
  have hl := fun a b => (h.isLongNeck a b).left
  have hr := fun a b => (h.isLongNeck a b).right
  by_cases hp : p (σ a b y / T) = 0
  · rw [halfTransfer, hp, zero_smul, halfTransfer]
    by_cases hr' : r (-σ a b y / T) = 0
    · rw [hr', zero_smul]
    have h1 : y ∈ (k a b).target := by
      have h1 : -σ a b y / T < 1 / 6 := lt_of_not_ge fun h => hr' (hr0 _ h)
      rw [div_lt_iff₀ hT] at h1
      rw [(hr a b).target_eq]
      show -σ a b y < T
      linarith
    have h2 : s' b ((k a b).symm y) < 2 * T := by
      simpa [(hr a b).source_eq] using (k a b).map_target h1
    have h3 : σ a' b (k a' b ((k a b).symm y)) = σ a b y := by
      have h3 := ((hr a' b).apply_eq _ h2).trans ((hr a b).apply_eq _ h2).symm
      rw [(k a b).right_inv h1] at h3
      exact neg_injective h3
    rw [halfTransfer, h3, hp, zero_smul, map_zero, smul_zero]
  have h1 : σ a b y < 1 / 6 * T := by
    rw [← div_lt_iff₀ hT]
    exact lt_of_not_ge fun h => hp (hp0 _ h)
  have h2 : y ∈ (i a b).target := by
    rw [(hl a b).target_eq]
    show σ a b y < T
    linarith
  have h3 : s a ((i a b).symm y) < 2 * T := by
    simpa [(hl a b).source_eq] using (i a b).map_target h2
  have h4 : ∀ b', σ a b' (i a b' ((i a b).symm y)) = σ a b y := fun b' => by
    rw [(hl a b').apply_eq _ h3, ← (hl a b).apply_eq _ h3, (i a b).right_inv h2]
  by_cases hr' : r (-σ a b y / T) = 0
  · rw [halfTransfer, halfTransfer, h4, hr', halfTransfer, hr', zero_smul, zero_smul, map_zero,
      smul_zero]
  have h5 : -σ a b y < 1 / 6 * T := by
    rw [← div_lt_iff₀ hT]
    exact lt_of_not_ge fun h => hr' (hr0 _ h)
  have h6 : s a ((i a b).symm y) - T = σ a b y := by
    rw [← h4 b, (hl a b).apply_eq _ h3]
  -- the point in the neck
  obtain ⟨n, hn⟩ := (h.isNeckEnd_left a).exists_eq ((i a b).symm y) (by linarith)
  set t := s a ((i a b).symm y)
  clear_value t
  have ht0 : 0 < t := by linarith
  have hi : ∀ a b, (i a b).symm (i a b (Θ a (t, n))) = Θ a (t, n) := fun a b =>
    (i a b).left_inv (by
      rw [(hl a b).source_eq]
      show s a _ < 2 * T
      rwa [(h.isNeckEnd_left a).time_eq _ _ ht0])
  have hk : ∀ a b, (k a b).symm (i a b (Θ a (t, n))) = Ξ b (2 * T - t, n) := fun a b => by
    rw [h.apply_eq a b t n ht0 h3]
    refine (k a b).left_inv ?_
    rw [(hr a b).source_eq]
    show s' b _ < 2 * T
    rw [(h.isNeckEnd_right b).time_eq _ _ (by linarith)]
    linarith
  have hσ : ∀ a b, σ a b (i a b (Θ a (t, n))) = t - T := fun a b => by
    rw [(hl a b).apply_eq _ (by rwa [(h.isNeckEnd_left a).time_eq _ _ ht0]),
      (h.isNeckEnd_left a).time_eq _ _ ht0]
  obtain rfl : i a b (Θ a (t, n)) = y := by rw [hn, (i a b).right_inv h2]
  have hik := fun a b => h.apply_eq a b t n ht0 h3
  simp only [halfTransfer, hi, hk, hσ, ← hik]
  simp only [ContinuousLinearMap.map_smul]
  rw [smul_comm]
  congr 2
  ext j : 1
  simp only [twistForm_apply]
  refine conj_conj_eq ?_ _
  refine (hUV a a' b b' t n (by linarith) (by linarith)).imp
    (mul_eq_of_div_eq (hU a b _) (hU a' b' _)) fun h7 => ?_
  rw [← neg_mul, ← neg_mul] at h7
  rw [← mul_eq_of_div_eq (hU a b _) (hU a' b' _) h7, mul_neg, neg_mul, neg_neg]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [∀ a b, IsManifold I ∞ (X a b)] [∀ a b, MeasurableSpace (X a b)]
  [∀ a b, BorelSpace (X a b)] [∀ a b, BoundarylessManifold I (X a b)]
  [∀ a b, SigmaCompactSpace (X a b)]

private theorem left_eq_zero (t : ℝ) (ht : 1 / 6 ≤ t) : neckLeft (3 * t) = 0 :=
  neckLeft_eq_zero (by linarith)

private theorem right_eq_zero (t : ℝ) (ht : 1 / 6 ≤ t) : neckRight (-(3 * t)) = 0 :=
  neckRight_eq_zero (by linarith)

/-- Forms are the sum of what is carried along the halves and back. -/
private theorem ae_add_eq (h : IsNeckFamily G e' e'' e i k s s' σ Θ Ξ T) (hT : 0 < T)
    (hU : ∀ a b x, U a b x ≠ 0) (hV : ∀ a b x, V a b x ≠ 0) {a a' : κ} {b b' : κ'}
    {φ f₁ f₂ : X a b → FormSpace} {g₁ : X a b' → FormSpace} {g₂ : X a' b → FormSpace}
    (h1 : g₁ =ᵐ[frameVolume (e a b')] halfTransfer (i a b) (i a b')
      (fun y => neckLeft (3 * (σ a b' y / T))) (fun x => (U a b' x)⁻¹ * U a b x) φ)
    (h2 : f₁ =ᵐ[frameVolume (e a b)] halfTransfer (i a b') (i a b)
      (fun y => neckLeft (3 * (σ a b y / T))) (fun x => (U a b x)⁻¹ * U a b' x) g₁)
    (h3 : g₂ =ᵐ[frameVolume (e a' b)] halfTransfer (k a b) (k a' b)
      (fun y => neckRight (-(3 * (-σ a' b y / T)))) (fun x => (V a' b x)⁻¹ * V a b x) φ)
    (h4 : f₂ =ᵐ[frameVolume (e a b)] halfTransfer (k a' b) (k a b)
      (fun y => neckRight (-(3 * (-σ a b y / T)))) (fun x => (V a b x)⁻¹ * V a' b x) g₂) :
    f₁ + f₂ =ᵐ[frameVolume (e a b)] φ := by
  have hl := fun a b => (h.isLongNeck a b).left
  have hr := fun a b => (h.isLongNeck a b).right
  filter_upwards [h2, (hl a b').halfTransfer_congr (hl a b) hT left_eq_zero h1, h4,
    (hr a' b).halfTransfer_congr (hr a b) hT right_eq_zero h3] with y g1 g2 g3 g4
  rw [Pi.add_apply, g1, g2, g3, g4]
  refine (congrArg₂ (· + ·) ((hl a b).halfTransfer_halfTransfer (hl a b') hT left_eq_zero
    (fun x => ?_) φ y) ((hr a b).halfTransfer_halfTransfer (hr a' b) hT right_eq_zero
      (fun x => ?_) φ y)).trans ?_
  · simp [mul_assoc, hU]
  · simp [mul_assoc, hV]
  · have h5 : -(3 * (-σ a b y / T)) = 3 * (σ a b y / T) := by ring
    rw [h5, ← add_smul, neckLeft_mul_self_add, one_smul]

/-- Forms which are carried along both halves. -/
private theorem ae_comm_eq (h : IsNeckFamily G e' e'' e i k s s' σ Θ Ξ T) (hT : 0 < T)
    (hU : ∀ a b x, U a b x ≠ 0)
    (hUV : ∀ a a' b b' t y, T / 2 < t → t < 3 / 2 * T →
      let g a b := U a b (Θ a (t, y)) * (V a b (Ξ b (2 * T - t, y)))⁻¹
      g a b * (g a' b)⁻¹ = g a b' * (g a' b')⁻¹ ∨ g a b * (g a' b)⁻¹ = -(g a b' * (g a' b')⁻¹))
    {a a' : κ} {b b' : κ'} {φ : X a' b' → FormSpace} {f₁ f₂ : X a b → FormSpace}
    {g₁ : X a b' → FormSpace} {g₂ : X a' b → FormSpace}
    (h1 : g₁ =ᵐ[frameVolume (e a b')] halfTransfer (k a' b') (k a b')
      (fun y => neckRight (-(3 * (-σ a b' y / T)))) (fun x => (V a b' x)⁻¹ * V a' b' x) φ)
    (h2 : f₁ =ᵐ[frameVolume (e a b)] halfTransfer (i a b') (i a b)
      (fun y => neckLeft (3 * (σ a b y / T))) (fun x => (U a b x)⁻¹ * U a b' x) g₁)
    (h3 : g₂ =ᵐ[frameVolume (e a' b)] halfTransfer (i a' b') (i a' b)
      (fun y => neckLeft (3 * (σ a' b y / T))) (fun x => (U a' b x)⁻¹ * U a' b' x) φ)
    (h4 : f₂ =ᵐ[frameVolume (e a b)] halfTransfer (k a' b) (k a b)
      (fun y => neckRight (-(3 * (-σ a b y / T)))) (fun x => (V a b x)⁻¹ * V a' b x) g₂) :
    f₁ =ᵐ[frameVolume (e a b)] f₂ := by
  have hl := fun a b => (h.isLongNeck a b).left
  have hr := fun a b => (h.isLongNeck a b).right
  filter_upwards [h2, (hl a b').halfTransfer_congr (hl a b) hT left_eq_zero h1, h4,
    (hr a' b).halfTransfer_congr (hr a b) hT right_eq_zero h3] with y g1 g2 g3 g4
  rw [g1, g2, g3, g4]
  exact h.halfTransfer_comm hT left_eq_zero right_eq_zero hU hUV a a' b b' φ y

variable [∀ a b, T2Space (X a b)] {q : G → ℍ[ℝ]} {he : ∀ a b, IsLocalFrameOn I E ∞ (e a b) univ}
  {l : ∀ a b b', TwistedJets (twistForm q) imaginaryForms (he a b) →L[ℝ]
    TwistedJets (twistForm q) imaginaryForms (he a b')}
  {lF : ∀ a b b', TwistedLp (twistForm q) imaginaryForms 2 (frameVolume (e a b)) →L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume (e a b'))}
  {r : ∀ a a' b, TwistedJets (twistForm q) imaginaryForms (he a b) →L[ℝ]
    TwistedJets (twistForm q) imaginaryForms (he a' b)}
  {rF : ∀ a a' b, TwistedLp (twistForm q) imaginaryForms 2 (frameVolume (e a b)) →L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume (e a' b))}
  (hl : ∀ a b b', IsHalfTransfer (e' a) (i a b) (i a b') (σ a b') T (fun t => neckLeft (3 * t))
    (fun x => (U a b' x)⁻¹ * U a b x) (l a b b') (lF a b b'))
  (hr : ∀ a a' b, IsHalfTransfer (e'' b) (k a b) (k a' b) (fun y => -σ a' b y) T
    (fun t => neckRight (-(3 * t))) (fun x => (V a' b x)⁻¹ * V a b x) (r a a' b) (rF a a' b))

section Operators

variable (h : IsNeckFamily G e' e'' e i k s s' σ Θ Ξ T) (hT : 0 < T)
  (hU : ∀ a b x, U a b x ≠ 0) (hV : ∀ a b x, V a b x ≠ 0)
  (hUV : ∀ a a' b b' t y, T / 2 < t → t < 3 / 2 * T →
    let g a b := U a b (Θ a (t, y)) * (V a b (Ξ b (2 * T - t, y)))⁻¹
    g a b * (g a' b)⁻¹ = g a b' * (g a' b')⁻¹ ∨ g a b * (g a' b)⁻¹ = -(g a b' * (g a' b')⁻¹))
include hl hr h hT hU

include hV in
private theorem jets_add_eq (a a' : κ) (b b' : κ')
    (J : TwistedJets (twistForm q) imaginaryForms (he a b)) :
    l a b' b (l a b b' J) + r a' a b (r a a' b J) = J := by
  refine TwistedJets.ext_value ?_
  refine Filter.EventuallyEq.trans ?_ (ae_add_eq h hT hU hV ((hl a b b').value_eq J)
    ((hl a b' b).value_eq _) ((hr a a' b).value_eq J) ((hr a' a b).value_eq _))
  filter_upwards [Lp.coeFn_add (l a b' b (l a b b' J)).1.1 (r a' a b (r a a' b J)).1.1] with y hy
  exact congrArg Prod.fst hy

omit [∀ a b, T2Space (X a b)] in
include hV in
private theorem functions_add_eq (a a' : κ) (b b' : κ')
    (F : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume (e a b))) :
    lF a b' b (lF a b b' F) + rF a' a b (rF a a' b F) = F :=
  Subtype.ext (Lp.ext ((Lp.coeFn_add _ _).trans (ae_add_eq h hT hU hV ((hl a b b').function_eq F)
    ((hl a b' b).function_eq _) ((hr a a' b).function_eq F) ((hr a' a b).function_eq _))))

include hUV in
private theorem jets_comm (a a' : κ) (b b' : κ')
    (J : TwistedJets (twistForm q) imaginaryForms (he a' b')) :
    l a b' b (r a' a b' J) = r a' a b (l a' b' b J) :=
  TwistedJets.ext_value (ae_comm_eq h hT hU hUV ((hr a' a b').value_eq J)
    ((hl a b' b).value_eq _) ((hl a' b' b).value_eq J) ((hr a' a b).value_eq _))

omit [∀ a b, T2Space (X a b)] in
include hUV in
private theorem functions_comm (a a' : κ) (b b' : κ')
    (F : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume (e a' b'))) :
    lF a b' b (rF a' a b' F) = rF a' a b (lF a' b' b F) :=
  Subtype.ext (Lp.ext (ae_comm_eq h hT hU hUV ((hr a' a b').function_eq F)
    ((hl a b' b).function_eq _) ((hl a' b' b).function_eq F) ((hr a' a b).function_eq _)))

include hV hUV

/-- **The exchange of halves** is an isomorphism of the complex spaces of forms of class `L²_1` and
of class `L²`. -/
theorem IsNeckFamily.isComplexIso_exchange (ht : ∀ a b, IsTwist (e a b) q) {z : ∀ a b, X a b → ℍ[ℝ]}
    (hz : ∀ a b, IsComplexField (he a b) G (z a b)) {z₁ : ∀ a, L a → ℍ[ℝ]} {z₂ : ∀ b, R b → ℍ[ℝ]}
    (hz₁ : ∀ a b x, s a x < 2 * T → z a b (i a b x) = z₁ a x)
    (hz₂ : ∀ a b x, s' b x < 2 * T → z a b (k a b x) = z₂ b x) (a a' : κ) (b b' : κ') :
    IsComplexIso ((leftJets (ht a b) (hz a b)).prodMap (leftJets (ht a' b') (hz a' b')))
        ((leftJets (ht a b') (hz a b')).prodMap (leftJets (ht a' b) (hz a' b)))
        (exchange l r a a' b b') ∧
      IsComplexIso ((leftLp q (hz a b)).prodMap (leftLp q (hz a' b')))
        ((leftLp q (hz a b')).prodMap (leftLp q (hz a' b))) (exchange lF rF a a' b b') ∧
      (∀ J, exchange l (fun a a' b => -r a a' b) a a' b' b (exchange l r a a' b b' J) = J) ∧
      ∀ F, ‖F‖ ≤ 2 * ‖exchange lF rF a a' b b' F‖ := by
  have hL := fun a b => (h.isLongNeck a b).left
  have hR := fun a b => (h.isLongNeck a b).right
  have hz₁' := fun a b b' x hx => (hz₁ a b x hx).trans (hz₁ a b' x hx).symm
  have hz₂' := fun a a' b x hx => (hz₂ a b x hx).trans (hz₂ a' b x hx).symm
  have hj := fun a b (J : TwistedJets (twistForm q) imaginaryForms (he a b)) =>
    (coeFn_twistedJetMul (he a b) (ht a b) (hz a b).isBoundedField ((hz a b).isTwistedField q)
      J).mono fun _ hx => congrArg Prod.fst hx
  have hF := fun a b (F : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume (e a b))) =>
    coeFn_twistedField (hz a b).isBoundedField.memLp_top ((hz a b).isTwistedField q) F
  refine ⟨FurtherProofs.PropertyP.isComplexIso_exchange
    (jets_add_eq hl hr h hT hU hV) (jets_comm hl hr h hT hU hUV)
    (fun a b b' J => TwistedJets.ext_value (ae_eq_formLeft (hL a b) (hL a b') hT left_eq_zero
      (hz₁' a b b') (hj a b J) ((hl a b b').value_eq J) ((hl a b b').value_eq _) (hj a b' _)))
    (fun a a' b J => TwistedJets.ext_value (ae_eq_formLeft (hR a b) (hR a' b) hT right_eq_zero
      (hz₂' a a' b) (hj a b J) ((hr a a' b).value_eq J) ((hr a a' b).value_eq _) (hj a' b _)))
    a a' b b', FurtherProofs.PropertyP.isComplexIso_exchange
    (functions_add_eq hl hr h hT hU hV) (functions_comm hl hr h hT hU hUV)
    (fun a b b' F => Subtype.ext (Lp.ext (ae_eq_formLeft (hL a b) (hL a b') hT left_eq_zero
      (hz₁' a b b') (hF a b F) ((hl a b b').function_eq F) ((hl a b b').function_eq _)
        (hF a b' _))))
    (fun a a' b F => Subtype.ext (Lp.ext (ae_eq_formLeft (hR a b) (hR a' b) hT right_eq_zero
      (hz₂' a a' b) (hF a b F) ((hr a a' b).function_eq F) ((hr a a' b).function_eq _)
        (hF a' b _))))
    a a' b b', exchange_exchange (jets_add_eq hl hr h hT hU hV) (jets_comm hl hr h hT hU hUV)
    a a' b b', norm_le_exchange (functions_add_eq hl hr h hT hU hV)
    (functions_comm hl hr h hT hU hUV) (fun a b b' => (hl a b b').norm_le)
    (fun a a' b => (hr a a' b).norm_le) a a' b b'⟩

end Operators

section Existence

variable [Fintype G] [∀ a, IsManifold I ∞ (L a)] [∀ a, MeasurableSpace (L a)]
  [∀ a, BorelSpace (L a)] [∀ a, BoundarylessManifold I (L a)] [∀ a, SigmaCompactSpace (L a)]
  [∀ a, T2Space (L a)] [∀ b, IsManifold I ∞ (R b)] [∀ b, MeasurableSpace (R b)]
  [∀ b, BorelSpace (R b)] [∀ b, BoundarylessManifold I (R b)] [∀ b, SigmaCompactSpace (R b)]
  [∀ b, T2Space (R b)] {he' : ∀ a, IsLocalFrameOn I E ∞ (e' a) univ}
  {he'' : ∀ b, IsLocalFrameOn I E ∞ (e'' b) univ} {P : ∀ a b, Perturbation (I := I) (e a b) q}
  {P₁ : ∀ a, Perturbation (I := I) (e' a) q} {P₂ : ∀ b, Perturbation (I := I) (e'' b) q}
  {A : ∀ a b, Fin 4 → X a b → ℍ[ℝ]} {B₁ : ∀ a, Fin 4 → L a → ℍ[ℝ]} {B₂ : ∀ b, Fin 4 → R b → ℍ[ℝ]}
  {K₀ : κ → κ' → ℝ≥0} {K₁ : κ → ℝ≥0} {K₂ : κ' → ℝ≥0} {D m : ℝ}

/-- **Forms on manifolds with a common long neck are carried along both halves.** -/
theorem IsNeckFamily.exists_isHalfTransfer (h : IsNeckFamily G e' e'' e i k s s' σ Θ Ξ T)
    (hT : 0 < T) (hD : ∀ t, |deriv neckLeft t| ≤ D ∧ |deriv neckRight t| ≤ D) (hDT : 3 * D ≤ T)
    (hP : ∀ a b, (P a b).IsLocalOver fun y => max (-T) (min T (σ a b y)))
    (hP₁ : ∀ a, (P₁ a).IsLocalOver fun x => max 0 (s a x))
    (hP₂ : ∀ b, (P₂ b).IsLocalOver fun x => max 0 (s' b x))
    (h₁ : ∀ a b, (P₁ a).IsCarriedBy (P a b) (fun x => max 0 (s a x)) (i a b))
    (h₂ : ∀ a b, (P₂ b).IsCarriedBy (P a b) (fun x => max 0 (s' b x)) (k a b))
    (ht : ∀ a b, IsTwist (e a b) q) (hA : ∀ a b, IsConnection I q (A a b))
    (hm : ∀ a b, MemLp (deformationPotential (he a b) (A a b)) ∞ (frameVolume (e a b)))
    (hK₀ : ∀ a b, IsEmbedded (he a b) q (K₀ a b))
    (hd : ∀ a b, DenseRange (smoothJet (twistForm q) imaginaryForms (he a b)))
    (ht₁ : ∀ a, IsTwist (e' a) q) (hK₁ : ∀ a, IsEmbedded (he' a) q (K₁ a))
    (hd₁ : ∀ a, DenseRange (smoothJet (twistForm q) imaginaryForms (he' a)))
    (ht₂ : ∀ b, IsTwist (e'' b) q) (hK₂ : ∀ b, IsEmbedded (he'' b) q (K₂ b))
    (hd₂ : ∀ b, DenseRange (smoothJet (twistForm q) imaginaryForms (he'' b)))
    (hB₁ : ∀ a, IsConnection I q (B₁ a)) (hB₂ : ∀ b, IsConnection I q (B₂ b))
    (hU : ∀ a b, U a b ∈ gaugeGroup I q) (hV : ∀ a b, V a b ∈ gaugeGroup I q) (hm0 : 0 ≤ m)
    (hUm : ∀ a b j x, ‖frameDeriv (e' a) j (U a b) x‖ ≤ m)
    (hVm : ∀ a b j x, ‖frameDeriv (e'' b) j (V a b) x‖ ≤ m)
    (hm₁ : ∀ a b, MemLp (deformationPotential (he' a) (gaugeTransform (e' a) (U a b) (B₁ a))) ∞
      (frameVolume (e' a)))
    (hm₂ : ∀ a b, MemLp (deformationPotential (he'' b) (gaugeTransform (e'' b) (V a b) (B₂ b))) ∞
      (frameVolume (e'' b)))
    (hAB₁ : ∀ a b x, s a x < 3 / 2 * T → ∀ l,
      A a b l (i a b x) = gaugeTransform (e' a) (U a b) (B₁ a) l x)
    (hAB₂ : ∀ a b x, s' b x < 3 / 2 * T → ∀ l,
      A a b l (k a b x) = gaugeTransform (e'' b) (V a b) (B₂ b) l x) :
    ∃ (l : ∀ a b b', TwistedJets (twistForm q) imaginaryForms (he a b) →L[ℝ]
        TwistedJets (twistForm q) imaginaryForms (he a b'))
      (lF : ∀ a b b', TwistedLp (twistForm q) imaginaryForms 2 (frameVolume (e a b)) →L[ℝ]
        TwistedLp (twistForm q) imaginaryForms 2 (frameVolume (e a b')))
      (r : ∀ a a' b, TwistedJets (twistForm q) imaginaryForms (he a b) →L[ℝ]
        TwistedJets (twistForm q) imaginaryForms (he a' b))
      (rF : ∀ a a' b, TwistedLp (twistForm q) imaginaryForms 2 (frameVolume (e a b)) →L[ℝ]
        TwistedLp (twistForm q) imaginaryForms 2 (frameVolume (e a' b))),
      ((∀ a b b', IsHalfTransfer (e' a) (i a b) (i a b') (σ a b') T (fun t => neckLeft (3 * t))
          (fun x => (U a b' x)⁻¹ * U a b x) (l a b b') (lF a b b')) ∧
        ∀ a b b' J, ‖sliceDeriv (P a b') (ht a b') (hA a b') (hm a b') (hK₀ a b') (hd a b') 0
            (l a b b' J) - lF a b b' (sliceDeriv (P a b) (ht a b) (hA a b) (hm a b) (hK₀ a b)
              (hd a b) 0 J)‖ ≤ ‖symbolSum‖ * (3 * D / T) * (3 + 8 * m) * ‖J‖) ∧
      (∀ a a' b, IsHalfTransfer (e'' b) (k a b) (k a' b) (fun y => -σ a' b y) T
          (fun t => neckRight (-(3 * t))) (fun x => (V a' b x)⁻¹ * V a b x) (r a a' b)
            (rF a a' b)) ∧
        ∀ a a' b J, ‖sliceDeriv (P a' b) (ht a' b) (hA a' b) (hm a' b) (hK₀ a' b) (hd a' b) 0
            (r a a' b J) - rF a a' b (sliceDeriv (P a b) (ht a b) (hA a b) (hm a b) (hK₀ a b)
              (hd a b) 0 J)‖ ≤ ‖symbolSum‖ * (3 * D / T) * (3 + 8 * m) * ‖J‖ := by
  have hd3 : ∀ {p : ℝ → ℝ} (c : ℝ), |c| = 3 → ContDiff ℝ ∞ p → (∀ t, |deriv p t| ≤ D) →
      ∀ t, |deriv (fun t => p (c * t)) t| ≤ 3 * D := fun {p} c hc hp hD t => by
    have h1 : HasDerivAt (fun t => p (c * t)) (deriv p (c * t) * (c * 1)) t :=
      ((hp.differentiable (by simp)) (c * t)).hasDerivAt.comp t ((hasDerivAt_id t).const_mul c)
    rw [h1.deriv, mul_one, abs_mul, hc, mul_comm]
    exact mul_le_mul_of_nonneg_left (hD _) (by norm_num)
  have hP' : ∀ a b, (P a b).IsLocalOver fun y => max (-T) (min T (-σ a b y)) := fun a b f g x hf =>
    hP a b f g x fun y hy => hf y (by simpa only [clamp_neg hT.le, neg_inj] using hy)
  choose l lF hl hlS using fun a b b' => (h.isLongNeck a b).left.exists_transfer
    (h.isLongNeck a b').left (h.isLongNeck a b).time_left (h.isLongNeck a b).time
    (h.isLongNeck a b').time hT (p := fun t => neckLeft (3 * t))
    (contDiff_neckLeft.comp (contDiff_const.mul contDiff_id))
    (fun _ => Real.abs_cos_le_one _) left_eq_zero (fun t ht => neckLeft_eq_one (by linarith))
    (hd3 3 (by norm_num) contDiff_neckLeft fun t => (hD t).1) (fun t => (hD t).1) hDT (hP a b)
    (hP a b') (hP₁ a) (h₁ a b) (h₁ a b') (ht a b) (hA a b) (hm a b) (hK₀ a b) (hd a b) (ht a b')
    (hA a b') (hm a b') (hK₀ a b') (hd a b') (ht₁ a) (hK₁ a) (hd₁ a) (hB₁ a) (hU a b) (hU a b') hm0
    (hUm a b) (hUm a b') (hm₁ a b) (hm₁ a b') (hAB₁ a b) (hAB₁ a b')
  choose r rF hr hrS using fun a a' b => (h.isLongNeck a b).right.exists_transfer
    (h.isLongNeck a' b).right (h.isLongNeck a b).time_right (h.isLongNeck a b).time.neg
    (h.isLongNeck a' b).time.neg hT (p := fun t => neckRight (-(3 * t)))
    (contDiff_neckRight.comp (contDiff_const.mul contDiff_id).neg)
    (fun _ => Real.abs_sin_le_one _) right_eq_zero (fun t ht => neckRight_eq_one (by linarith))
    (by simpa only [neg_mul] using
      hd3 (-3) (by norm_num) contDiff_neckRight fun t => (hD t).2) (fun t => (hD t).1) hDT (hP' a b)
    (hP' a' b) (hP₂ b) (h₂ a b) (h₂ a' b) (ht a b) (hA a b) (hm a b) (hK₀ a b) (hd a b) (ht a' b)
    (hA a' b) (hm a' b) (hK₀ a' b) (hd a' b) (ht₂ b) (hK₂ b) (hd₂ b) (hB₂ b) (hV a b) (hV a' b) hm0
    (hVm a b) (hVm a' b) (hm₂ a b) (hm₂ a' b) (hAB₂ a b) (hAB₂ a' b)
  exact ⟨l, lF, r, rF, ⟨hl, hlS⟩, hr, hrS⟩

end Existence

end Family

end FurtherProofs.PropertyP
