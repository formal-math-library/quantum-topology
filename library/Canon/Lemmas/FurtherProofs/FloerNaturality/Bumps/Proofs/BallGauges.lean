/-
Local cocycles carried along homotopies, and along maps that move points in a ball only.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Bumps.Proofs.BendPairs
import Canon.Lemmas.FurtherProofs.FloerNaturality.Bumps.Proofs.CocyclesOn

/-!
# Local cocycles and maps of a ball

The two ends of a homotopy pull a local cocycle back to cocycles that differ by a potential. In
particular, a map that moves points in a ball of a chart only, and keeps them there, changes a
cocycle by a potential.

## Main results

* `FurtherProofs.FloerNaturality.IsCocycleOn.exists_gauge_of_homotopy`: homotopies.
* `FurtherProofs.FloerNaturality.IsBallMap.exists_gauge`: maps that move points in a ball only.
-/

noncomputable section

open Set Filter Metric FloerAnalysis IsLocalCocycle
open scoped Topology unitInterval

namespace FurtherProofs.FloerNaturality

variable {X Y G : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Group G] {φ : X → X → G}
  {A : Set X}

/-- The cocycle of pairs of points that multiplies a value by that of the first points from the left
and by the inverse of that of the second points from the right. -/
private def pairCocycle (φ : X → X → G) (p q : X × X) : Equiv.Perm G :=
  (Equiv.mulRight (φ p.2 q.2)⁻¹).trans (Equiv.mulLeft (φ p.1 q.1))

omit [TopologicalSpace X] in
private theorem pairCocycle_smul (φ : X → X → G) (p q : X × X) (g : G) :
    pairCocycle φ p q • g = φ p.1 q.1 * (g * (φ p.2 q.2)⁻¹) := rfl

private theorem isLocalCocycle_pairCocycle (hφ : IsLocalCocycle φ) :
    IsLocalCocycle (pairCocycle φ) := by
  refine ⟨fun p => Equiv.ext fun g => ?_, fun p => ?_⟩
  · show φ p.1 p.1 * (g * (φ p.2 p.2)⁻¹) = g
    rw [hφ.self, hφ.self, inv_one, mul_one, one_mul]
  · filter_upwards [(continuous_fst.tendsto p).eventually (hφ.trans p.1),
      (continuous_snd.tendsto p).eventually (hφ.trans p.2)] with q h1 h2
    filter_upwards [(continuous_fst.tendsto q).eventually h1,
      (continuous_snd.tendsto q).eventually h2] with r h1 h2
    refine Equiv.ext fun g => ?_
    show φ p.1 r.1 * (g * (φ p.2 r.2)⁻¹) =
      φ p.1 q.1 * (φ q.1 r.1 * (g * (φ q.2 r.2)⁻¹) * (φ p.2 q.2)⁻¹)
    rw [h1, h2, mul_inv_rev]
    simp only [mul_assoc]

open Classical in
/-- The ends of a homotopy in the set pull a cocycle back to cocycles that differ by a potential,
which is `1` where the homotopy rests. -/
theorem IsCocycleOn.exists_gauge_of_homotopy (hφ : IsCocycleOn φ A) {S : Set Y} {h : ℝ × Y → X}
    (hh : ContinuousOn h (Icc 0 1 ×ˢ S)) (hA : MapsTo h (Icc 0 1 ×ˢ S) A) :
    ∃ u : Y → G, (∀ x ∈ S, (∀ t ∈ Icc (0 : ℝ) 1, h (t, x) = h (0, x)) → u x = 1) ∧
      ∀ x ∈ S, ∀ᶠ y in 𝓝[S] x,
        φ (h (1, x)) (h (1, y)) = u x * φ (h (0, x)) (h (0, y)) * (u y)⁻¹ := by
  have := locallyConnectedSpace_unitInterval
  let H : S × I → A := fun q => ⟨h (q.2, q.1), hA ⟨q.2.2, q.1.2⟩⟩
  have hH : Continuous H := (hh.comp_continuous (f := fun q : S × I => ((q.2 : ℝ), (q.1 : Y)))
    (by fun_prop) fun q => ⟨q.2.2, q.1.2⟩).subtype_mk _
  let F : S × I → A × A := fun q => (H q, H (q.1, 0))
  have hF : Continuous F := by fun_prop
  have hc := isLocalCocycle_pairCocycle hφ
  choose ν hν hν0 using fun y : S =>
    hc.exists_follows (X := G) (γ := fun t => F (y, t)) (by fun_prop) 1
  have hrow : Follows (pairCocycle fun x y : A => φ x y) (fun y : S => F (y, 0))
      fun y => ν y 0 := fun y => .of_forall fun z => by
    simp only [hν0, pairCocycle_smul, F, one_mul, mul_inv_cancel]
  have hall := hc.follows_prod_of_row (ν := fun q : S × I => ν q.1 q.2) hF hν hrow
  let u : Y → G := fun x => if hx : x ∈ S then ν ⟨x, hx⟩ 1 else 1
  have hu (y : S) : u y = ν y 1 := dif_pos y.2
  refine ⟨u, fun x hx hr => ?_, fun x hx => ?_⟩
  · have hF' (t t' : I) : F (⟨x, hx⟩, t) = F (⟨x, hx⟩, t') := by
      have hH' (t : I) : H (⟨x, hx⟩, t) = H (⟨x, hx⟩, 0) := Subtype.ext (hr t t.2)
      simp only [F, hH' t, hH' t']
    have h1 := (hν ⟨x, hx⟩).eq (ν' := fun _ => 1) (s₀ := 0)
      (fun t => .of_forall fun t' => by simp only [hF' t t', hc.self, one_smul]) (hν0 ⟨x, hx⟩)
    rw [hu ⟨x, hx⟩, h1]
  · have h1 : ∀ᶠ y : S in 𝓝 ⟨x, hx⟩, ν ⟨x, hx⟩ 1 =
        pairCocycle (fun x y : A => φ x y) (F (⟨x, hx⟩, 1)) (F (y, 1)) • ν y 1 :=
      (Continuous.tendsto (f := fun y : S => (y, (1 : I))) (by fun_prop) ⟨x, hx⟩).eventually
        (hall (⟨x, hx⟩, 1))
    rw [← eventually_nhds_subtype_iff S ⟨x, hx⟩ fun y =>
      φ (h (1, x)) (h (1, y)) = u x * φ (h (0, x)) (h (0, y)) * (u y)⁻¹]
    filter_upwards [h1] with y hy
    rw [hu ⟨x, hx⟩, hu y, hy, pairCocycle_smul]
    simp only [F, H, Icc.coe_one, Icc.coe_zero, mul_assoc, inv_mul_cancel_left, mul_inv_cancel,
      mul_one]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [T2Space X]
  {ψ : OpenPartialHomeomorph X E} {f : X → X} {S S' : Set X} {r : ℝ}

open Classical in
/-- A map that moves points in a ball of a chart only, and keeps them there, changes a cocycle by a
potential. -/
theorem IsBallMap.exists_gauge (hr : closedBall 0 r ⊆ ψ.target)
    (hf : IsBallMap f S S' (ψ.symm '' ball 0 r)) (hS : S ⊆ A) (hA : ψ.symm '' ball 0 r ⊆ A)
    (hφ : IsCocycleOn φ A) :
    ∃ u : X → G, ∀ x ∈ S, ∀ᶠ y in 𝓝[S] x, φ (f x) (f y) = u x * φ x y * (u y)⁻¹ := by
  set B := ψ.symm '' ball 0 r
  have hb : ball 0 r ⊆ ψ.target := ball_subset_closedBall.trans hr
  have hB (x : X) : x ∈ B ↔ x ∈ ψ.source ∧ ψ x ∈ ball 0 r := by
    constructor
    · rintro ⟨e, he, rfl⟩
      exact ⟨ψ.map_target (hb he), by rwa [ψ.right_inv (hb he)]⟩
    · exact fun h => ⟨ψ x, h.2, ψ.left_inv h.1⟩
  -- the straight line in the ball
  let h : ℝ × X → X := fun q =>
    if q.2 ∈ B then ψ.symm ((1 - q.1) • ψ q.2 + q.1 • ψ (f q.2)) else q.2
  have hseg {x : X} (hx : x ∈ S) (hxB : x ∈ B) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      (1 - t) • ψ x + t • ψ (f x) ∈ ball (0 : E) r :=
    convex_ball 0 r ((hB x).1 hxB).2 ((hB _).1 (hf.mapsTo_ball ⟨hx, hxB⟩)).2
      (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  have hfs {x : X} (hx : x ∈ S) (hxs : x ∈ ψ.source) : f x ∈ ψ.source := by
    by_cases hxB : x ∈ B
    · exact ((hB _).1 (hf.mapsTo_ball ⟨hx, hxB⟩)).1
    · rwa [hf.eq_self x hxB]
  -- in the chart the line is given by one formula
  have hline {x : X} (hxs : x ∈ ψ.source) (t : ℝ) :
      h (t, x) = ψ.symm ((1 - t) • ψ x + t • ψ (f x)) := by
    by_cases hxB : x ∈ B
    · exact if_pos hxB
    · rw [hf.eq_self x hxB, ← add_smul, sub_add_cancel, one_smul, ψ.left_inv hxs]
      exact if_neg hxB
  have hcont : ContinuousOn h (Icc 0 1 ×ˢ S) := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    by_cases hxs : x ∈ ψ.source
    · have hx' : (1 - t) • ψ x + t • ψ (f x) ∈ ψ.target := by
        by_cases hxB : x ∈ B
        · exact hb (hseg hx hxB ht)
        · rw [hf.eq_self x hxB, ← add_smul, sub_add_cancel, one_smul]
          exact ψ.map_source hxs
      have h2 : ContinuousWithinAt (Prod.snd : ℝ × X → X) (Icc 0 1 ×ˢ S) (t, x) :=
        continuous_snd.continuousWithinAt
      have h3 : ContinuousWithinAt (fun q : ℝ × X => f q.2) (Icc 0 1 ×ˢ S) (t, x) :=
        (hf.continuousOn x hx).comp (f := Prod.snd) h2 fun _ hq => hq.2
      let l : ℝ × X → E := fun q => (1 - q.1) • ψ q.2 + q.1 • ψ (f q.2)
      have h4 : ContinuousWithinAt l (Icc 0 1 ×ˢ S) (t, x) :=
        ((continuous_const.sub continuous_fst).continuousWithinAt.smul
          (ContinuousAt.comp_continuousWithinAt (g := ψ) (ψ.continuousAt hxs) h2)).add
            (continuous_fst.continuousWithinAt.smul
              (ContinuousAt.comp_continuousWithinAt (g := ψ) (ψ.continuousAt (hfs hx hxs)) h3))
      have h5 := ContinuousAt.comp_continuousWithinAt (f := l) (ψ.continuousAt_symm hx') h4
      refine h5.congr_of_eventuallyEq ?_ (hline hxs t)
      filter_upwards [h2.eventually (ψ.open_source.mem_nhds hxs)] with q hq using hline hq q.1
    · have hK : IsClosed (ψ.symm '' closedBall 0 r) :=
        ((isCompact_closedBall 0 r).image_of_continuousOn (ψ.continuousOn_symm.mono hr)).isClosed
      have hxK : x ∉ ψ.symm '' closedBall 0 r := by
        rintro ⟨e, he, rfl⟩
        exact hxs (ψ.map_target (hr he))
      refine (continuous_snd.continuousAt.congr ?_).continuousWithinAt
      filter_upwards [(continuous_snd.tendsto (t, x)).eventually (hK.isOpen_compl.mem_nhds hxK)]
        with q hq using (if_neg fun h => hq (image_mono ball_subset_closedBall h)).symm
  have hmaps : MapsTo h (Icc 0 1 ×ˢ S) A := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    by_cases hxB : x ∈ B
    · exact hA ⟨_, hseg hx hxB ht, (if_pos hxB).symm⟩
    · rw [show h (t, x) = x from if_neg hxB]
      exact hS hx
  obtain ⟨u, -, hu⟩ := hφ.exists_gauge_of_homotopy hcont hmaps
  have h0 (x : X) : h (0, x) = x := by
    by_cases hxB : x ∈ B
    · rw [hline ((hB x).1 hxB).1]; simp [ψ.left_inv ((hB x).1 hxB).1]
    · exact if_neg hxB
  have h1 {x : X} (hx : x ∈ S) : h (1, x) = f x := by
    by_cases hxB : x ∈ B
    · rw [hline ((hB x).1 hxB).1]; simp [ψ.left_inv (hfs hx ((hB x).1 hxB).1)]
    · rw [hf.eq_self x hxB]; exact if_neg hxB
  refine ⟨u, fun x hx => ?_⟩
  filter_upwards [hu x hx, self_mem_nhdsWithin] with y hy hyS
  rwa [h0, h0, h1 hx, h1 hyS] at hy

end FurtherProofs.FloerNaturality

end
