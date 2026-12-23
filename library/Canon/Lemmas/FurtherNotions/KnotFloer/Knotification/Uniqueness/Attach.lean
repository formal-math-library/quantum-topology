/-
One-handles are attached at feet on a link.
-/
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Handles.Step
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Uniqueness.Foot

/-!
# One-handles at given feet

One-handles are attached at any feet on two components of a link, so every link has a knot `κ(L)`.

## Main results

* `FurtherNotions.KnotFloer.exists_isOrientedNecks_of_isFoot`.
* `FurtherNotions.KnotFloer.exists_knotification`: the knot `κ(L)` exists.
-/

open Set Function Metric Filter
open scoped Manifold ContDiff Topology

namespace FurtherNotions.KnotFloer

universe u

/-- **A one-handle is attached** at feet on two components of a link. -/
theorem exists_isOrientedNecks_of_isFoot {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace V3 M] [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {l : ℕ}
    {L : Knot.Link (𝓡 3) M (l + 2)} {f : Bool → V3 → M} (hf : ∀ k, IsFoot (-o) L (f k))
    (hne : ∀ a, f true 0 ∈ range (L a) → f false 0 ∉ range (L a)) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : T2Space N) (_ : ChartedSpace V3 N)
      (_ : IsManifold (𝓡 3) ∞ N) (o₁ : Manifold.Orientation (𝓡 3) N)
      (L₁ : Knot.Link (𝓡 3) N (l + 1)) (i : N → M) (G : Unit → ℝ × S2 → N)
      (b : Unit → Bool → V3 → M),
      JoinsComponents o L o₁ L₁ ∧ IsOrientedNecks o L o₁ L₁ i G b ∧ ∀ k, b () k 0 = f k 0 := by
  let e (k : Bool) : V3 ≃ₗᵢ[ℝ] V3 := bif k then LinearIsometryEquiv.refl ℝ V3 else flip 0
  let b : Bool → V3 → M := fun k => f k ∘ e k
  have he : ∀ k, Tendsto (e k) (𝓝 0) (𝓝 0) := fun k =>
    (e k).continuous.tendsto' _ _ (map_zero (e k))
  have hed : ∀ k, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (e k) := fun k =>
    (e k).toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph
  have hb : ∀ k, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (b k) 0 := fun k =>
    (hed k 0).comp _ _ (by rw [map_zero]; exact (hf k).isLocalDiffeomorphAt)
  have hb0 : ∀ k, b k 0 = f k 0 := fun k => congrArg (f k) (map_zero (e k))
  have hbo : ∀ k,
      (Manifold.Orientation.euclidean 3).PreservesAt (bif k then -o else o) (b k) 0 := by
    rintro (_ | _)
    · refine Manifold.Orientation.PreservesAt.comp (o' := -Manifold.Orientation.euclidean 3)
        (o'' := o) (g := f false) (f := flip 0) ?_ (preservesAt_neg_flip 0 0) ?_
        ((isLocalDiffeomorph_flip 0 0).mdifferentiableAt (by simp)) <;> rw [map_zero]
      · exact Manifold.Orientation.neg_neg o ▸ (hf false).preservesAt.neg
      · exact (hf false).isLocalDiffeomorphAt.mdifferentiableAt (by simp)
    · exact (hf true).preservesAt
  have hb1 : b true 0 ≠ b false 0 := fun h => by
    obtain ⟨a, ha⟩ := mem_iUnion.1 ((hf true).mem_carrier_iff.self_of_nhds.2 ⟨rfl, rfl⟩)
    exact hne a ha (by rwa [← hb0, ← h, hb0])
  have hbe : ∀ k k', ∀ᶠ p in 𝓝 (0 : V3 × V3), b k p.1 = b k' p.2 → k = k' ∧ p.1 = p.2 := by
    intro k k'
    by_cases hk : k = k'
    · subst hk
      obtain ⟨Φ, h0, hΦ⟩ := hb k
      filter_upwards [prod_mem_nhds (Φ.open_source.mem_nhds h0) (Φ.open_source.mem_nhds h0)]
        with p hp e
      exact ⟨rfl, Φ.injOn hp.1 hp.2 ((hΦ hp.1).symm.trans (e.trans (hΦ hp.2)))⟩
    · have h1 : b k 0 ≠ b k' 0 := by
        cases k <;> cases k'
        exacts [(hk rfl).elim, hb1.symm, hb1, (hk rfl).elim]
      have hc : ∀ k, ContinuousAt (b k) 0 := fun k => (hb k).contMDiffAt.continuousAt
      have h2 : ContinuousAt (fun p : V3 × V3 => b k p.1) 0 :=
        (hc k).comp_of_eq continuousAt_fst rfl
      have h3 : ContinuousAt (fun p : V3 × V3 => b k' p.2) 0 :=
        (hc k').comp_of_eq continuousAt_snd rfl
      exact ((h2.ne_iff_eventually_ne h3).1 h1).mono fun p hp e => (hp e).elim
  have hE : ∀ k, ∀ᶠ y in 𝓝 (0 : V3), IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (b k) y ∧
      (Manifold.Orientation.euclidean 3).PreservesAt (bif k then -o else o) (b k) y ∧
        (b k y ∈ L.carrier ↔ y 1 = 0 ∧ y 2 = 0) := fun k => by
    obtain ⟨Φ, h0, hΦ⟩ := hb k
    filter_upwards [Φ.open_source.mem_nhds h0,
      (hbo k).eventually ((hb k).contMDiffAt.of_le (by simp)),
      (he k).eventually (hf k).mem_carrier_iff] with y h₁ h₂ h₃
    refine ⟨⟨Φ, h₁, hΦ⟩, h₂, h₃.trans ?_⟩
    cases k <;> simp [e]
  obtain ⟨δ, hδ, hball⟩ := eventually_nhds_iff_ball.1
    ((eventually_all.2 fun k => eventually_all.2 fun k' => hbe k k').and
      (continuousAt_fst.eventually (eventually_all.2 hE)))
  have hδ' : ∀ y ∈ ball (0 : V3) 1, ∀ y' ∈ ball (0 : V3) 1, (δ • y, δ • y') ∈ ball 0 δ := by
    intro y hy y' hy'
    rw [mem_ball_zero_iff] at hy hy' ⊢
    rw [Prod.norm_mk, norm_smul, norm_smul, Real.norm_of_nonneg hδ.le]
    exact max_lt (by nlinarith) (by nlinarith)
  let A : V3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ V3 :=
    (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (Units.mk0 δ hδ.ne')).toDiffeomorph
  have hbδ : ∀ k, ∀ y ∈ ball (0 : V3) 1, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (b k) (δ • y) ∧
      (Manifold.Orientation.euclidean 3).PreservesAt (bif k then -o else o) (b k) (δ • y) ∧
        (b k (δ • y) ∈ L.carrier ↔ (δ • y) 1 = 0 ∧ (δ • y) 2 = 0) := fun k y hy =>
    (hball _ (hδ' y hy y hy)).2 k
  have hrun : ∀ k, L.RunsAlong (fun s => b k (δ • axis k s)) 0 := fun k => by
    refine (Knot.Link.RunsAlong.comp_of_deriv_pos (σ := fun s => δ * s) (s := 0)
      (by rw [mul_zero]; exact (hf k).runsAlong) (by simpa)).congr (.of_forall fun s => ?_)
    refine congrArg (f k) (PiLp.ext fun m => ?_)
    cases k <;> by_cases hm : m = 0 <;> simp [e, axis, hm]
  have hne' : ∀ a, b true (δ • 0) ∈ range (L a) → b false (δ • 0) ∉ range (L a) := by
    simpa only [smul_zero, hb0]
  obtain ⟨N, _, _, _, _, o₁, L₁, i, G, h⟩ := exists_isOrientedNecks o (L := L)
    (b := fun k y => b k (δ • y)) (fun k y hy => (A.isLocalDiffeomorph y).comp _ _ (hbδ k y hy).1)
    (fun k k' y hy y' hy' e =>
      ((hball _ (hδ' y hy y' hy')).1 k k' e).imp_right A.injective.eq_iff.1)
    (fun k y hy => (hbδ k y hy).2.1.comp (preserves_smul hδ y)
      ((hbδ k y hy).1.mdifferentiableAt (by simp))
      (differentiableAt_fun_id.fun_const_smul _).mdifferentiableAt)
    (fun k y hy => (hbδ k y hy).2.2.trans (by simp [hδ.ne'])) hrun hne'
  exact ⟨N, _, inferInstance, _, inferInstance, o₁, L₁, i, G, _,
    joinsComponents_iff_exists_isOrientedNecks.2 ⟨i, G, _, h, hne'⟩, h, fun k => by simp [hb0]⟩

/-- **The knot `κ(L)` exists** for every link in an oriented three-manifold. -/
theorem exists_knotification {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace V3 M]
    [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) {l : ℕ}
    (L : Knot.Link (𝓡 3) M (l + 1)) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : T2Space N) (_ : ChartedSpace V3 N)
      (_ : IsManifold (𝓡 3) ∞ N) (o' : Manifold.Orientation (𝓡 3) N) (K : Knot.Link (𝓡 3) N 1),
      IsKnotification o' K o L := by
  induction l generalizing M with
  | zero => exact ⟨M, _, inferInstance, _, inferInstance, o, L, .knot⟩
  | succ l ih =>
    choose f hf hf0 using fun k : Bool => exists_isFoot (-o) L (bif k then 1 else 0) 0
    obtain ⟨N₁, _, _, _, _, o₁, L₁, -, -, -, h, -⟩ := exists_isOrientedNecks_of_isFoot hf (by
      rintro a ⟨s, hs⟩ ⟨t, ht⟩
      exact one_ne_zero ((L.injective (hs.trans (hf0 true))).1.symm.trans
        (L.injective (ht.trans (hf0 false))).1))
    obtain ⟨N, _, _, _, _, o', K, hK⟩ := ih o₁ L₁
    exact ⟨N, _, inferInstance, _, inferInstance, o', K, .join h hK⟩

end FurtherNotions.KnotFloer
