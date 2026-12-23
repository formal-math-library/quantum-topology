/-
Fields joined on a part of a manifold by their turns along loops of the surface.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Fields.RelativeHomotopy
import Canon.Lemmas.FloerAnalysis.SpinClass.LiftTransport

/-!
# Fields joined by the turns along loops

Let two fields lift to spinors on a handlebody and on a closed part of the other side, and let
their factor on the handlebody be, where both lifts are read against one field, a function
without zeros times an exponential.  Along a loop on which the lifts of the other side turn alike
the ratio of the transition factors, corrected by that function, turns zero times.  When this
holds along loops enough to extend functions of the surface over the closed part, the fields are
homotopic there without zeros off finitely many instants.

## Main results

* `FloerTheory.NegativeDefinite.winds_ratio_zero`: the ratio along a loop of equal turns.
* `FloerTheory.NegativeDefinite.exists_homotopy_off_finite_of_loops`: the homotopy.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function PoleDegree EulerVect FloerAnalysis.SpinClass

noncomputable section

namespace FloerTheory.NegativeDefinite

/-- **The ratio along a loop of equal turns.** -/
theorem winds_ratio_zero {X : Type*} [TopologicalSpace X] [TopologicalSpace.PseudoMetrizableSpace X]
    {P : Set X} {a b : X → ℝ × ℂ} (ha : ContinuousOn a P) (hb : ContinuousOn b P)
    (h0 : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ P, segmentAt τ (a q) (b q) ≠ 0)
    {s₁ s₂ t₁ t₂ : X → ℂ × ℂ} (hs₁ : ContinuousOn s₁ P) (hs₂ : ContinuousOn s₂ P)
    (ht₂ : ContinuousOn t₂ P) (hs₁p : ∀ q ∈ P, IsSpinor (b q) (s₁ q) ∧ s₁ q ≠ 0)
    (hs₂p : ∀ q ∈ P, IsSpinor (b q) (s₂ q) ∧ s₂ q ≠ 0)
    (ht₂p : ∀ q ∈ P, IsSpinor (a q) (t₂ q) ∧ t₂ q ≠ 0)
    {S : ℝ × X → ℂ × ℂ} (hS : ContinuousOn S (Icc 0 1 ×ˢ P))
    (hSp : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ P,
      IsSpinor (segmentAt τ (a q) (b q)) (S (τ, q)) ∧ S (τ, q) ≠ 0)
    (hS0 : ∀ q ∈ P, S (0, q) = t₁ q) {A h : X → ℂ} (hA : ContinuousOn A P)
    (hA0 : ∀ q ∈ P, A q ≠ 0) (hh : ContinuousOn h P)
    (he : ∀ q ∈ P, spinorFactor (s₁ q) (S (1, q)) = A q * Complex.exp (h q))
    {η : ℝ → X} (hη : Continuous η) (hηp : Periodic η (2 * π)) (hηP : ∀ θ, η θ ∈ P)
    {Y : ℝ → ℝ × ℂ} (hY : Continuous Y) (hYp : Periodic Y (2 * π))
    (hYn : ∀ θ, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, Y θ ≠ r • segmentAt τ (a (η θ)) (b (η θ)))
    {m : ℤ} (hm : Winds (fun θ => normal (s₂ (η θ)) (Y θ)) m)
    (hm' : Winds (fun θ => normal (t₂ (η θ)) (Y θ)) m) :
    Winds (fun θ => spinorFactor (t₁ (η θ)) (t₂ (η θ)) /
      spinorFactor (s₁ (η θ)) (s₂ (η θ)) * A (η θ)) 0 := by
  set Q := η '' Icc 0 (2 * π) with hQ
  have hηQ : ∀ θ, η θ ∈ Q := fun θ => by
    obtain ⟨θ', hθ', e⟩ := hηp.exists_mem_Ico₀ Real.two_pi_pos θ
    exact ⟨θ', Ico_subset_Icc_self hθ', e.symm⟩
  have hQP : Q ⊆ P := image_subset_iff.2 fun θ _ => hηP θ
  obtain ⟨T, hT, hTp, hT0⟩ := exists_lift_path (isCompact_Icc.image hη) (ha.mono hQP) (hb.mono hQP)
    (fun τ hτ q hq => h0 τ hτ q (hQP hq)) (ht₂.mono hQP) fun q hq => ht₂p q (hQP hq)
  have hμ : Winds (fun θ => spinorFactor (s₂ (η θ)) (T (1, η θ))) 0 :=
    winds_factor_zero (fun τ hτ q hq => h0 τ hτ q (hQP hq)) hη hηp hηQ hY hYp hYn hT hTp
      (hs₂.mono hQP) (fun q hq => hs₂p q (hQP hq))
      (by simpa only [hT0 _ (hηQ _)] using hm') hm
  have hexp : Winds (fun θ => Complex.exp (-h (η θ))) 0 :=
    ⟨fun θ => -h (η θ), (hh.comp_continuous hη hηP).neg, fun θ => rfl, by
      show -h (η (2 * π)) - -h (η 0) = _
      rw [← hηp 0, zero_add]
      simp⟩
  have hb0 : ∀ q ∈ P, b q ≠ 0 := fun q hq => by
    simpa [segmentAt] using h0 1 (right_mem_Icc.2 zero_le_one) q hq
  have hb1 : ∀ q, segmentAt 1 (a q) (b q) = b q := fun q => by simp [segmentAt]
  set φ : X → ℂ := fun q => spinorFactor (s₁ q) (s₂ q)
  have hφ0 : ∀ q ∈ P, φ q ≠ 0 := fun q hq =>
    spinorFactor_ne_zero (hb0 q hq) (hs₁p q hq).1 (hs₁p q hq).2 (hs₂p q hq).1 (hs₂p q hq).2
  have hφc : ContinuousOn φ P := continuousOn_spinorFactor hs₁ hs₂ fun q hq => (hs₁p q hq).2
  set G : ℝ → ℝ → ℂ := fun τ θ =>
    spinorFactor (S (1 - τ, η θ)) (T (1 - τ, η θ)) / φ (η θ) * A (η θ) with hG
  have hmem : ∀ τ ∈ Icc (0 : ℝ) 1, 1 - τ ∈ Icc (0 : ℝ) 1 := fun τ hτ =>
    ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hp : Continuous fun p : ℝ × ℝ => (1 - p.1, η p.2) :=
    (continuous_const.sub continuous_fst).prodMk (hη.comp continuous_snd)
  have hGc : ContinuousOn (uncurry G) (Icc 0 1 ×ˢ univ) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => spinorFactor (S (1 - p.1, η p.2)) (T (1 - p.1, η p.2)))
        (Icc 0 1 ×ˢ univ) := continuousOn_spinorFactor
      (hS.comp hp.continuousOn fun p hp => ⟨hmem p.1 hp.1, hηP p.2⟩)
      (hT.comp hp.continuousOn fun p hp => ⟨hmem p.1 hp.1, hηQ p.2⟩)
      fun p hp => (hSp _ (hmem p.1 hp.1) _ (hηP p.2)).2
    exact (h1.div ((hφc.comp_continuous hη hηP).comp continuous_snd).continuousOn
      fun p _ => hφ0 _ (hηP p.2)).mul ((hA.comp_continuous hη hηP).comp continuous_snd).continuousOn
  have hG0 : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ θ, G τ θ ≠ 0 := fun τ hτ θ =>
    mul_ne_zero (div_ne_zero (spinorFactor_ne_zero (h0 _ (hmem τ hτ) _ (hηP θ))
      (hSp _ (hmem τ hτ) _ (hηP θ)).1 (hSp _ (hmem τ hτ) _ (hηP θ)).2
      (hTp _ (hmem τ hτ) _ (hηQ θ)).1 (hTp _ (hmem τ hτ) _ (hηQ θ)).2) (hφ0 _ (hηP θ)))
      (hA0 _ (hηP θ))
  have hGp : ∀ τ ∈ Icc (0 : ℝ) 1, Periodic (G τ) (2 * π) := fun τ _ θ => by
    simp only [hG, hηp θ]
  have hstart : Winds (G 0) 0 := by
    have e : G 0 = fun θ => spinorFactor (s₂ (η θ)) (T (1, η θ)) * Complex.exp (-h (η θ)) := by
      funext θ
      have hq := hηP θ
      have hS1 := hSp 1 (right_mem_Icc.2 zero_le_one) _ hq
      have hT1 := hTp 1 (right_mem_Icc.2 zero_le_one) _ (hηQ θ)
      rw [hb1] at hS1 hT1
      have e1 := spinorFactor_trans (hb0 _ hq) (hs₁p _ hq).1 (hs₁p _ hq).2 hS1.1 hS1.2 hT1.1
      have e2 := spinorFactor_trans (hb0 _ hq) (hs₁p _ hq).1 (hs₁p _ hq).2 (hs₂p _ hq).1
        (hs₂p _ hq).2 hT1.1
      rw [← e2, he _ hq] at e1
      simp only [hG, sub_zero, Complex.exp_neg]
      have := Complex.exp_ne_zero (h (η θ))
      have := hφ0 _ hq
      field_simp
      linear_combination e1
    rw [e]
    simpa only [add_zero] using hμ.mul hexp
  have e : G 1 = fun θ => spinorFactor (t₁ (η θ)) (t₂ (η θ)) / φ (η θ) * A (η θ) := by
    funext θ
    simp only [hG, sub_self, hS0 _ (hηP θ), hT0 _ (hηQ θ)]
  have := winds_of_homotopy hGc hG0 hGp hstart
  rwa [e] at this

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- **The homotopy.**  Two maps without zeros with lifts on two closed sets are homotopic without
zeros off finitely many instants on the union, which avoid any given set without interior, when
the ratio of their transition factors, times a function without zeros of the first set, turns zero
times along loops which decide the extension to the second; the homotopy lifts on the first set
from the multiple of the one lift by this function to the other lift. -/
theorem exists_homotopy_off_finite_of_loops {S : Set M} (hS : interior S = ∅) {K₁ K₂ : Set M}
    (h₁ : IsClosed K₁)
    (h₂ : IsClosed K₂) {n n' : M → ℝ × ℂ} (hn : ContinuousOn n (K₁ ∪ K₂))
    (hn' : ContinuousOn n' (K₁ ∪ K₂)) (hn0 : ∀ x ∈ K₁ ∪ K₂, n x ≠ 0)
    (hn0' : ∀ x ∈ K₁ ∪ K₂, n' x ≠ 0) {s₁ s₂ t₁ t₂ : M → ℂ × ℂ} (hs₁ : ContinuousOn s₁ K₁)
    (hs₂ : ContinuousOn s₂ K₂) (ht₁ : ContinuousOn t₁ K₁) (ht₂ : ContinuousOn t₂ K₂)
    (l₁ : ∀ x ∈ K₁, IsSpinor (n x) (s₁ x) ∧ s₁ x ≠ 0)
    (l₂ : ∀ x ∈ K₂, IsSpinor (n x) (s₂ x) ∧ s₂ x ≠ 0)
    (l₁' : ∀ x ∈ K₁, IsSpinor (n' x) (t₁ x) ∧ t₁ x ≠ 0)
    (l₂' : ∀ x ∈ K₂, IsSpinor (n' x) (t₂ x) ∧ t₂ x ≠ 0)
    {A : M → ℂ} (hA : ContinuousOn A K₁) (hA0 : ∀ x ∈ K₁, A x ≠ 0) {ι : Type*} {η : ι → ℝ → M}
    (hw : ∀ i, Winds (fun θ => spinorFactor (t₁ (η i θ)) (t₂ (η i θ)) /
      spinorFactor (s₁ (η i θ)) (s₂ (η i θ)) * A (η i θ)) 0)
    (hext : ∀ ρ : M → ℂ, ContinuousOn ρ (K₁ ∩ K₂) → (∀ x ∈ K₁ ∩ K₂, ρ x ≠ 0) →
      (∀ i, Winds (fun θ => ρ (η i θ)) 0) →
      ∃ C : M → ℂ, ContinuousOn C K₂ ∧ (∀ x ∈ K₂, C x ≠ 0) ∧ ∀ x ∈ K₁ ∩ K₂, C x = ρ x) :
    ∃ (P : Set (ℝ × M)) (H : ℝ → M → ℝ × ℂ), P.Finite ∧
      (∀ p ∈ P, p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∉ S) ∧
      ContinuousOn (fun p : ℝ × M => H p.1 p.2) (Icc 0 1 ×ˢ (K₁ ∪ K₂)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K₁ ∪ K₂, (t, x) ∉ P → H t x ≠ 0) ∧
      (∀ x ∈ K₁ ∪ K₂, H 0 x = n x ∧ H 1 x = n' x) ∧
      ∃ U : ℝ × M → ℂ × ℂ, ContinuousOn U (Icc 0 1 ×ˢ K₁) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K₁, (t, x) ∉ P → IsSpinor (H t x) (U (t, x)) ∧ U (t, x) ≠ 0) ∧
        ∀ x ∈ K₁, U (0, x) = (A x * (s₁ x).1, A x * (s₁ x).2) ∧ U (1, x) = t₁ x := by
  have hφ0 : ∀ x ∈ K₁ ∩ K₂, spinorFactor (s₁ x) (s₂ x) ≠ 0 := fun x hx =>
    spinorFactor_ne_zero (hn0 x (Or.inl hx.1)) (l₁ x hx.1).1 (l₁ x hx.1).2 (l₂ x hx.2).1
      (l₂ x hx.2).2
  have hφ0' : ∀ x ∈ K₁ ∩ K₂, spinorFactor (t₁ x) (t₂ x) ≠ 0 := fun x hx =>
    spinorFactor_ne_zero (hn0' x (Or.inl hx.1)) (l₁' x hx.1).1 (l₁' x hx.1).2 (l₂' x hx.2).1
      (l₂' x hx.2).2
  obtain ⟨C, hC, hC0, hCe⟩ := hext
    (fun x => spinorFactor (t₁ x) (t₂ x) / spinorFactor (s₁ x) (s₂ x) * A x)
    (((continuousOn_spinorFactor (ht₁.mono inter_subset_left) (ht₂.mono inter_subset_right)
      fun x hx => (l₁' x hx.1).2).div (continuousOn_spinorFactor (hs₁.mono inter_subset_left)
      (hs₂.mono inter_subset_right) fun x hx => (l₁ x hx.1).2) hφ0).mul
        (hA.mono inter_subset_left))
    (fun x hx => mul_ne_zero (div_ne_zero (hφ0' x hx) (hφ0 x hx)) (hA0 x hx.1)) hw
  have hmul : ∀ {c : ℂ} {s : ℂ × ℂ}, c ≠ 0 → s ≠ 0 → ((c * s.1, c * s.2) : ℂ × ℂ) ≠ 0 :=
    fun hc hs e => hs (Prod.ext ((mul_eq_zero.1 (congrArg Prod.fst e)).resolve_left hc)
      ((mul_eq_zero.1 (congrArg Prod.snd e)).resolve_left hc))
  refine exists_homotopy_off_finite_of_lifts hS h₁ h₂ hn hn' hn0 hn0'
    (s₁ := fun x => (A x * (s₁ x).1, A x * (s₁ x).2))
    (s₂ := fun x => (C x * (s₂ x).1, C x * (s₂ x).2))
    ((hA.mul hs₁.fst).prodMk (hA.mul hs₁.snd)) ((hC.mul hs₂.fst).prodMk (hC.mul hs₂.snd))
    ht₁ ht₂ (fun x hx => ⟨(l₁ x hx).1.mul _, hmul (hA0 x hx) (l₁ x hx).2⟩)
    (fun x hx => ⟨(l₂ x hx).1.mul _, hmul (hC0 x hx) (l₂ x hx).2⟩) l₁' l₂' fun x hx => ?_
  have e := eq_spinorFactor (hn0 x (Or.inl hx.1)) (l₁ x hx.1).1 (l₁ x hx.1).2 (l₂ x hx.2).1
  set φ := spinorFactor (s₁ x) (s₂ x) with hφ
  set φ' := spinorFactor (t₁ x) (t₂ x) with hφ'
  have hne : φ ≠ 0 := hφ0 x hx
  have hval : C x * φ = φ' * A x := by
    rw [hCe x hx, ← hφ, ← hφ']
    field_simp
  show spinorFactor (A x * (s₁ x).1, A x * (s₁ x).2) (C x * (s₂ x).1, C x * (s₂ x).2) = φ'
  rw [e, show ((C x * (φ * (s₁ x).1), C x * (φ * (s₁ x).2)) : ℂ × ℂ) =
      (φ' * (A x * (s₁ x).1), φ' * (A x * (s₁ x).2)) from
    Prod.ext (by linear_combination (s₁ x).1 * hval) (by linear_combination (s₁ x).2 * hval)]
  exact spinorFactor_mul (hmul (hA0 x hx.1) (l₁ x hx.1).2) _

end FloerTheory.NegativeDefinite

end
