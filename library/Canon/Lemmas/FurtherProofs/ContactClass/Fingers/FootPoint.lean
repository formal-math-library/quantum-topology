/-
The feet of the legs of a closed curve on the binding.
-/
import Canon.Lemmas.Knot.TubeUnique
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.LegFlow
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.LegSystem

/-!
# The foot of a leg

The legs that leave a closed curve over a page near a level end on the binding in different points.

## Main definitions

* `FurtherProofs.ContactClass.legFoot`: the foot of a leg.

## Main results

* `FurtherProofs.ContactClass.IsLegSystem.eq_of_legFoot_eq`: legs that start near one level have
  different feet.
-/

open Set Function Filter Topology ContactClass Manifold3 GaugeAnalysis.ContactExistence
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace Space3 M] {n : ℕ} {L : Knot.Link (𝓡 3) M n}
  {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P]
  {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y]
  {π : M → ℂ} {T : Knot.Tube L} {j : P → M} {B : BandedPlane e Y}
  {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ} {φ : P → Y}
  {V : (x : M) → TangentSpace (𝓡 3) x} {Φ : ℝ → M → M} {S : Set M} {q : ℝ → M} {t : ℝ → ℝ}
  {N : ℕ} {l : ℕ → ℝ} {δ r c s₀ : ℝ} {O : Set ℝ}

/-- The foot of the leg of `q u`: the point of the core of the tube in which the leg is after the
time `s₀`. -/
def legFoot (T : Knot.Tube L) (Φ : ℝ → M → M) (q : ℝ → M) (s₀ u : ℝ) : M :=
  T.fibrePush (fun _ _ _ => 0) (Φ s₀ (q u))

/-- The foot of a leg that ends in the tube. -/
theorem legFoot_eq {u : ℝ} {i : Fin n} {x : ℝ} {w : ℂ} (h : Φ s₀ (q u) = T i (x, w)) :
    legFoot T Φ q s₀ u = T i (x, 0) := by
  rw [legFoot, h, T.fibrePush_apply fun _ _ _ => rfl]

namespace IsLegSystem

/-- A leg near a level ends in the tube. -/
theorem exists_eq (hL : IsLegSystem π T V Φ q t N l δ r s₀ O) {i : ℕ} (hi : i ≤ N) {u : ℝ}
    (hu : |t u - l i| ≤ δ) :
    ∃ k x R, 0 < R ∧ R ≤ r ∧ Φ s₀ (q u) = T k (x, -(R : ℂ)) := by
  obtain ⟨k, E, R, h⟩ := hL.foot i hi u u le_rfl fun x hx => by rwa [← le_antisymm hx.1 hx.2]
  exact ⟨k, _, _, (h u ⟨le_rfl, le_rfl⟩).2.2.2.self_of_nhds⟩

/-- The feet of the legs near a level are continuous. -/
theorem continuousAt_legFoot (hL : IsLegSystem π T V Φ q t N l δ r s₀ O)
    (hΦ : IsLegFlow π T j B lam φ V Φ S r c) {i : ℕ} (hi : i ≤ N) {u : ℝ}
    (hu : |t u - l i| ≤ δ) : ContinuousAt (legFoot T Φ q s₀) u := by
  obtain ⟨k, x, R, -, -, h⟩ := hL.exists_eq hi hu
  have h1 : Continuous fun u => Φ s₀ (q u) :=
    hΦ.contMDiff.continuous.comp (continuous_const.prodMk hL.contMDiff.continuous)
  refine ContinuousAt.comp (g := T.fibrePush fun _ _ _ => 0) ?_ h1.continuousAt
  rw [h]
  exact T.continuousAt_fibrePush_apply (fun _ _ _ => rfl) k x _ continuousAt_const

/-- **Legs that start near one level have different feet.** -/
theorem eq_of_legFoot_eq (hL : IsLegSystem π T V Φ q t N l δ r s₀ O)
    (hΦ : IsLegFlow π T j B lam φ V Φ S r c) {i : ℕ} (hi : i ≤ N) {u u' : ℝ}
    (hu : |t u - l i| ≤ δ) (hu' : |t u' - l i| ≤ δ)
    (h : legFoot T Φ q s₀ u = legFoot T Φ q s₀ u') : ∃ k : ℤ, u' = u + k * (2 * Real.pi) := by
  obtain ⟨k, x, R, hR, hRr, h1⟩ := hL.exists_eq hi hu
  obtain ⟨k', x', R', hR', hRr', h1'⟩ := hL.exists_eq hi hu'
  rw [legFoot_eq h1, legFoot_eq h1'] at h
  obtain ⟨rfl, -, m, hm⟩ := T.injective h
  have h2 : ∀ w : ℂ, T k (x', w) = T k (x, w) := fun w =>
    T.apply_eq_iff.2 ⟨rfl, rfl, -m, by push_cast; linarith⟩
  rw [h2] at h1'
  -- a slab that contains both points
  obtain ⟨a, ha, hau⟩ : ∃ a < N, ∀ x, |t x - l i| ≤ δ → t x ∈ Icc (l a - δ) (l (a + 1) + δ) := by
    have h0 : N ≠ 0 := fun h0 => by
      have := hL.height_mem u
      rw [h0] at this
      linarith [this.1, this.2, (abs_nonneg (t u - l i)).trans hu]
    have hδ := (abs_nonneg (t u - l i)).trans hu
    rcases hi.lt_or_eq with hi | rfl
    · exact ⟨i, hi, fun x hx => ⟨by linarith [(abs_le.1 hx).1],
        by linarith [(abs_le.1 hx).2, hL.lt i hi]⟩⟩
    · obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
      have := hL.lt a (Nat.lt_succ_self a)
      exact ⟨a, Nat.lt_succ_self a, fun x hx => ⟨by linarith [(abs_le.1 hx).1],
        sub_le_iff_le_add'.1 (abs_le.1 hx).2⟩⟩
  -- the leg that is nearer to the binding is the older one
  have key : ∀ {u u' R R' : ℝ}, |t u - l i| ≤ δ → |t u' - l i| ≤ δ → 0 < R → R ≤ R' → R' ≤ r →
      Φ s₀ (q u) = T k (x, -(R : ℂ)) → Φ s₀ (q u') = T k (x, -(R' : ℂ)) →
        ∃ k : ℤ, u = u' + k * (2 * Real.pi) := fun {u u' R R'} hu hu' hR hRR hRr h1 h1' => by
    have hR' := hR.trans_le hRR
    have hs : 0 ≤ Real.log (R' / R) := Real.log_nonneg ((one_le_div hR).2 hRR)
    refine (hL.clear a ha u' u (Real.log (R' / R)) (hau _ hu') (hau _ hu) hs
      (fun _ => ⟨i, hi, hu'⟩) ?_).2.resolve_right fun h => (hL.lt_abs i hi _ h.2).not_ge hu
    have h3 : Φ (-s₀) (Φ s₀ (Φ (Real.log (R' / R)) (q u'))) = Φ (-s₀) (Φ s₀ (q u)) := by
      rw [← hΦ.add s₀, add_comm s₀, hΦ.add _ s₀, h1', h1, hΦ.tube _ hs _ _ _ (by
        rwa [norm_neg, Complex.norm_real, Real.norm_of_nonneg hR'.le]), Real.exp_neg,
        Real.exp_log (by positivity)]
      have h4 : (R' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR'.ne'
      congr 3
      push_cast
      field_simp
    simpa only [← hΦ.add, neg_add_cancel, neg_add_cancel_left, hΦ.zero] using h3
  rcases le_total R R' with h3 | h3
  · obtain ⟨m, hm⟩ := key hu hu' hR h3 hRr' h1 h1'
    exact ⟨-m, by rw [hm]; push_cast; ring⟩
  · exact key hu' hu hR' h3 hRr h1' h1

end IsLegSystem

end FurtherProofs.ContactClass
