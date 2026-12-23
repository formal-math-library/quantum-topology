/-
Singular connections over a cobordism which tend exponentially to critical connections of the ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.DecayingLimits
import Canon.Lemmas.FurtherProofs.SingularCobordism.Extension
import Canon.Lemmas.FurtherProofs.SingularCobordism.Slices
import Canon.Lemmas.FurtherProofs.SingularCobordism.SquareSpaces

/-!
# Limits of singular connections over a cobordism

A singular connection over a cobordism which tends exponentially to critical connections of the
links on the ends has these limits over the orbifold.

## Main result

* `FurtherProofs.Orbifold.IsCobordism.mem_near`
-/

open scoped Manifold Quaternion
open SingularInstanton Set
open FurtherProofs.InstantonKnot (readForm readPath)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.IsCobordism

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] {T : MetricFrame I X 4} {F : QuaternionBundle T} {V : ℝ → Set ℍ[ℝ]} {G R : Gram4}
  {A₀ A : PairPath} {r : X → ℝ × ℍ[ℝ]} {κ : Type*} [Finite κ] {N : κ → SliceDatum (𝓡 3)}
  {ς : κ → ℝ} {W : F.Ends N ς} {V' : κ → Set ℍ[ℝ]} {R' : κ → Gram} {M β : κ → Form}
  {r' : ∀ k, (N k).Slice → ℍ[ℝ]} {c : κ → ℝ} {a : X → FormSpace}

/-- **Singular connections with limits.** -/
theorem mem_near (h : IsCobordism V G A₀ R F r)
    (hk : ∀ k, W.IsReadAt k V R r (V' k) (R' k) (r' k) (c k))
    (hm : ∀ k t, 0 < ς k * t → ∀ x ∈ V' k,
      (A₀ (t + c k)).1 x = 0 ∧ ∀ i, (A₀ (t + c k)).2 i x = M k i x)
    (ha : F.IsConnection a) (hA : ∀ x, (r x).2 ∈ V (r x).1 → a x = readPath R r (A - A₀) x)
    (hβ : ∀ k, (N k).term.IsCritical (toForm (V' k) (R' k) (r' k) (N k).bundle (β k - M k)))
    {δ C S : ℝ} (hδ : 0 < δ) (hd : ∀ k t, S < ς k * t → ∀ x ∈ V' k,
      formNorm G (A - fun _ => (0, β k)) (t + c k) x ≤ C * Real.exp (-δ * (ς k * t))) :
    F.theory.IsField a ∧ a ∈ W.near fun k => ⟨_, hβ k⟩ := by
  refine W.mem_near_of_exp ha (D := {x | (r x).2 ∈ V (r x).1}) ?_ hδ (C := C) (R := max S 0)
    fun k p hp hx => ?_
  · refine ((isOpenQuotientMap_proj I X).surjective.denseRange.dense_image
      (isOpenQuotientMap_proj I X).continuous h.dense).mono ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hy
  · obtain ⟨hS, hp⟩ := max_lt_iff.1 hp
    have hx' : r' k p.2 ∈ V' k := by
      rw [mem_ofPred_eq, (hk k).map_eq p hp] at hx
      exact (hk k).slice_eq p.1 hp ▸ hx
    obtain ⟨h1, h2⟩ := hm k p.1 hp _ hx'
    have h3 : formNorm G (A - fun _ => (0, β k)) (p.1 + c k) (r' k p.2) =
        ‖readPath R r (A - fun _ => (0, β k)) ((W.endAt k).map p)‖ := by
      rw [h.isNormFrame_formNorm.norm_eq _ (show _ ∈ V _ from ((hk k).slice_eq p.1 hp).symm ▸ hx'),
        ← (hk k).map_eq p hp]
      rfl
    refine Eq.trans_le ?_ (hd k p.1 hS _ hx')
    rw [h3, hA _ hx, (hk k).readPath_map hp hx', (hk k).readPath_map hp hx']
    refine congrArg norm (PiLp.ext (Fin.cases ?_ fun i => ?_))
    · show (A _).1 _ - (A₀ _).1 _ - 0 = (A _).1 _ - 0
      rw [h1, sub_zero]
    · show readForm _ _ _ _ i - toForm _ _ _ _ _ _ i = readForm _ _ _ _ i
      rw [toForm_apply _ hx']
      simp [readForm, Fin.sum_univ_three, h2, smul_sub]

variable {N₁ N₀ : SliceDatum (𝓡 3)} {W : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀}
  {V₁ V₀ : Set ℍ[ℝ]} {R₁ R₀ : Gram} {M₁ M₀ β₁ β₀ : Form} {r₁ : N₁.Slice → ℍ[ℝ]}
  {r₀ : N₀.Slice → ℍ[ℝ]} {c₁ c₀ : ℝ} {B : PairPath}

/-- **Singular connections between critical connections** of the two ends. -/
theorem mem_near_of_isDecaying (h : IsCobordism V G A₀ R F r)
    (hk₁ : QuaternionBundle.Ends.IsReadAt W (.inl 0) V R r V₁ R₁ r₁ c₁)
    (hk₀ : QuaternionBundle.Ends.IsReadAt W (.inr 0) V R r V₀ R₀ r₀ c₀)
    (hm₁ : ∀ t < c₁, ∀ x ∈ V₁, (A₀ t).1 x = 0 ∧ ∀ i, (A₀ t).2 i x = M₁ i x)
    (hm₀ : ∀ t > c₀, ∀ x ∈ V₀, (A₀ t).1 x = 0 ∧ ∀ i, (A₀ t).2 i x = M₀ i x)
    (ha : F.IsConnection a) (hA : ∀ x, (r x).2 ∈ V (r x).1 → a x = readPath R r (A - A₀) x)
    (hβ₁ : N₁.term.IsCritical (toForm V₁ R₁ r₁ N₁.bundle (β₁ - M₁)))
    (hβ₀ : N₀.term.IsCritical (toForm V₀ R₀ r₀ N₀.bundle (β₀ - M₀)))
    (hB₁ : ∀ t < c₁ - 1, ∀ x ∈ V₁, (B t).1 x = 0 ∧ ∀ i, (B t).2 i x = β₁ i x)
    (hB₀ : ∀ t > c₀ + 1, ∀ x ∈ V₀, (B t).1 x = 0 ∧ ∀ i, (B t).2 i x = β₀ i x)
    (hd : IsDecaying V (formNorm G) fun t => restrict (V t) (A t - B t)) :
    F.theory.IsField a ∧ a ∈ QuaternionBundle.Ends.near W
      (fun | .inl _ => ⟨_, hβ₁⟩ | .inr _ => ⟨_, hβ₀⟩) := by
  obtain ⟨δ, hδ, C, hC⟩ := hd
  have key {t c s : ℝ} (hs : |t| = s) {x : ℍ[ℝ]} (hx : x ∈ V (t + c)) {β : Form}
      (hB : (B (t + c)).1 x = 0 ∧ ∀ i, (B (t + c)).2 i x = β i x) (hc : |c| ≤ |c₁| + |c₀|) :
      formNorm G (A - fun _ => (0, β)) (t + c) x ≤
        max C 0 * Real.exp (δ * (|c₁| + |c₀|)) * Real.exp (-δ * s) := by
    have h1 : formNorm G (A - fun _ => (0, β)) (t + c) x =
        formNorm G (fun t => restrict (V t) (A t - B t)) (t + c) x := by
      refine h.isNormFrame_formNorm.congr ?_ fun i => ?_
      · refine Eq.trans ?_ (indicator_of_mem hx _).symm
        simp [hB.1]
      · refine Eq.trans ?_ (indicator_of_mem hx _).symm
        simp [hB.2 i]
    rw [h1, mul_assoc, ← Real.exp_add]
    refine (hC _ x hx).trans (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 ?_)
      (Real.exp_pos _).le (le_max_right _ _))
    have h2 := abs_sub_abs_le_abs_sub t (-c)
    rw [abs_neg, sub_neg_eq_add] at h2
    nlinarith
  have h1 := h.mem_near (W := W) (V' := Sum.elim (fun _ => V₁) fun _ => V₀)
    (R' := Sum.elim (fun _ => R₁) fun _ => R₀) (M := Sum.elim (fun _ => M₁) fun _ => M₀)
    (β := Sum.elim (fun _ => β₁) fun _ => β₀) (r' := Sum.rec (fun _ => r₁) fun _ => r₀)
    (c := Sum.elim (fun _ => c₁) fun _ => c₀) (δ := δ) (S := 1)
    (C := max C 0 * Real.exp (δ * (|c₁| + |c₀|))) ?_ ?_ ha hA
    (Sum.rec (fun _ => hβ₁) fun _ => hβ₀) hδ ?_
  · refine ⟨h1.1, (congrArg (QuaternionBundle.Ends.near W) (funext fun k => ?_)).subset h1.2⟩
    rcases k with k | k <;> rfl
  · rintro (k | k) <;> obtain rfl := Subsingleton.elim k 0
    exacts [hk₁, hk₀]
  · rintro (k | k) t ht
    · have ht : 0 < -1 * t := ht
      exact hm₁ (t + c₁) (by linarith)
    · have ht : 0 < 1 * t := ht
      exact hm₀ (t + c₀) (by linarith)
  · rintro (k | k) t ht x hx
    · have ht : 1 < -1 * t := ht
      exact key (by rw [abs_of_neg (by linarith)]; exact (neg_one_mul t).symm)
        ((hk₁.slice_eq t (one_pos.trans ht)).symm ▸ hx) (hB₁ (t + c₁) (by linarith) x hx)
        (le_add_of_nonneg_right (abs_nonneg _))
    · have ht : 1 < 1 * t := ht
      exact key (by rw [abs_of_pos (by linarith)]; exact (one_mul t).symm)
        ((hk₀.slice_eq t (one_pos.trans ht)).symm ▸ hx) (hB₀ (t + c₀) (by linarith) x hx)
        (le_add_of_nonneg_left (abs_nonneg _))

end FurtherProofs.Orbifold.IsCobordism
