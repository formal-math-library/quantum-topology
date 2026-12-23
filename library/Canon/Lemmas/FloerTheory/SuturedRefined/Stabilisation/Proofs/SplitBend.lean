/-
The split stabilisation of a bend keeps the classes of the crossings.
-/
import Canon.Lemmas.FloerApplications.Sutured.Split.Proofs.OuterMoves
import Canon.Lemmas.FloerTheory.SuturedRefined.Stabilisation.Proofs.BentDiagram
import Canon.Lemmas.FloerTheory.SuturedRefined.Stabilisation.Proofs.SplitOverlap
import Canon.Lemmas.FloerTheory.SuturedRefined.Stabilisation.Proofs.SplitStructure
import Canon.Lemmas.FloerTheory.SuturedRefined.Stabilisation.Pushed

/-!
# Bends as split stabilisations that keep the classes

A bend of the lower side is an outer stabilisation whose field is unchanged outside a ball in the
room, which the trajectories through the old crossings miss, and whose new crossing has its
trajectory in that ball.  With the split structure on the same curves, the crossings with the new
one so have the class of the old crossings, provided diagrams with the same curves give crossings
the same class.

## Main results

* `FarFloer.Sutured.disjoint_closure_range_of_isBendReady`: old trajectories miss the ball.
* `FarFloer.Sutured.exists_generator_insert`: the generator with one more crossing.
* `FarFloer.Sutured.exists_split_of_bend`: the split stabilisation of a bend.
-/

open Set Metric Filter Function Canon Canon.BirthModel
open scoped Manifold ContDiff Topology
open Sutured Sutured.Moves Sutured.EndFlow
open Manifold3 (circleSet)

noncomputable section

namespace FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D D' : BalancedDiagram γ}
  {Φ : PartialDiffeomorph (𝓡∂ 3) (𝓡 3) M Space ∞} {a : ℝ}

/-- **Old trajectories miss the ball of a bend.**  The trajectory through a crossing of a diagram
with free room stays away from the ball of radius `50` in the room. -/
theorem disjoint_closure_range_of_isBendReady (h : IsBendReady D Φ a) {u : ℝ → M}
    (hu : IsMIntegralCurve u D.field) {p : D.Surface} {i k : Fin D.size}
    (hi : p ∈ range (D.lower i)) (hk : p ∈ range (D.upper k)) (h0 : u 0 = D.inclusion p) :
    Disjoint (closure (range u)) (Φ.symm '' closedBall (0 : Space) 50) := by
  obtain ⟨c, hc, hc0, hbot, htop, -⟩ := D.exists_trajectory hi hk
  obtain rfl : u = c := D.trajectory_unique hu hc (t₀ := 0) (h0.trans hc0.symm)
  have hnot : ∀ t, u t ∉ Φ.symm '' bendRoom := fun t => by
    have hv : IsMIntegralCurve (fun s => u (s + t)) D.field := hu.comp_add t
    rcases le_total (D.height (u t)) 0 with ht | ht
    · have := h.lower_disc i _ (hv.isMIntegralCurveOn _)
        (hbot.comp (tendsto_atBot_add_const_right _ t tendsto_id)) (by simpa using ht)
      simpa using this
    · have := h.upper_disc k _ (hv.isMIntegralCurveOn _)
        (htop.comp (tendsto_atTop_add_const_right _ t tendsto_id)) (by simpa using ht)
      simpa using this
  have hopen : IsOpen (Φ.symm '' interior bendRoom) :=
    Φ.symm.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_interior
      (interior_subset.trans h.subset_target)
  refine (Disjoint.closure_left ?_ hopen).mono_right
    (image_mono fun z hz => mem_interior_bendRoom (mem_closedBall_zero_iff.1 hz))
  exact disjoint_left.2 fun q ⟨t, ht⟩ hq => hnot t (ht ▸ image_mono interior_subset hq)

/-- **One more crossing.**  If all circles of a diagram but one of each family are those of
another, the crossings of a generator of the latter and a common point of these two circles are
those of a generator of the former. -/
theorem exists_generator_insert {σ τ : Option (Fin D.size) ≃ Fin D'.size}
    (hl : ∀ i, range (D.lowerInM i) ⊆ range (D'.lowerInM (σ (some i))))
    (hu : ∀ i, range (D.upperInM i) ⊆ range (D'.upperInM (τ (some i)))) {z : D'.Surface}
    (hzl : z ∈ range (D'.lower (σ none))) (hzu : z ∈ range (D'.upper (τ none)))
    {x : D.Generator} {p : Fin D.size → D.Surface}
    (hp : SymmetricProductSpace.mk p = (x : D.SymProduct)) :
    ∃ (x' : D'.Generator) (p' : Fin D'.size → D'.Surface),
      SymmetricProductSpace.mk p' = (x' : D'.SymProduct) ∧
        range (D'.inclusion ∘ p') = insert (D'.inclusion z) (range (D.inclusion ∘ p)) := by
  obtain ⟨π, ρ, hπ, hρ, -⟩ := D.exists_perm_mem_circles hp
  have hex : ∀ k, ∃ w, D'.inclusion w = D.inclusion (p k) ∧ w ∈ range (D'.lower (σ (some (π k)))) ∧
      w ∈ range (D'.upper (τ (some (ρ k)))) := fun k => by
    obtain ⟨s, hs⟩ := hπ k
    obtain ⟨t, ht⟩ := hρ k
    obtain ⟨s', hs'⟩ := hl (π k) ⟨s, congrArg D.inclusion hs⟩
    obtain ⟨t', ht'⟩ := hu (ρ k) ⟨t, congrArg D.inclusion ht⟩
    exact ⟨_, hs', mem_range_self s', t', D'.isEmbedding.injective (ht'.trans hs'.symm)⟩
  choose w hwι hwl hwu using hex
  set pick : Option (Fin D.size) → D'.Surface := fun i => i.elim z w
  set e : Option (Fin D.size) ≃ Option (Fin D.size) := Equiv.optionCongr π
  set e' : Option (Fin D.size) ≃ Option (Fin D.size) := Equiv.optionCongr ρ
  have hlow : ∀ i, pick i ∈ range (D'.lower (σ (e i))) := by
    rintro (_ | k)
    exacts [hzl, hwl k]
  have hupp : ∀ i, pick i ∈ range (D'.upper (τ (e' i))) := by
    rintro (_ | k)
    exacts [hzu, hwu k]
  set L : Fin D'.size ≃ Option (Fin D.size) := σ.symm.trans e.symm
  set U : Fin D'.size ≃ Option (Fin D.size) := τ.symm.trans e'.symm
  have hL : ∀ k, pick (L k) ∈ range (D'.lower k) := fun k => by
    simpa [L] using hlow (L k)
  have hU : ∀ k, pick (U k) ∈ range (D'.upper k) := fun k => by
    simpa [U] using hupp (U k)
  refine ⟨⟨SymmetricProductSpace.mk (pick ∘ L), ⟨_, hL, rfl⟩, pick ∘ U, hU, ?_⟩, pick ∘ L, rfl,
    ?_⟩
  · exact (SymmetricProductSpace.mk_eq_mk_iff _ _).2
      ⟨L.trans U.symm, funext fun k => (congrArg pick (U.apply_symm_apply (L k))).symm⟩
  · rw [← comp_assoc, L.surjective.range_comp, range_comp]
    ext q
    constructor
    · rintro ⟨_, ⟨_ | k, rfl⟩, rfl⟩
      exacts [mem_insert _ _, Or.inr ⟨k, (hwι k).symm⟩]
    · rintro (rfl | ⟨k, rfl⟩)
      exacts [⟨z, ⟨none, rfl⟩, rfl⟩, ⟨w k, ⟨some k, rfl⟩, hwι k⟩]

variable {P : Type} [TopologicalSpace P] [T2Space P]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P] {ι : P → M}

omit [T2Space P] in
/-- **The split stabilisation of a bend.**  After an isotopy and a diffeomorphism, a bend of the
lower side of an admissible diagram is, up to a further diffeomorphism, a split stabilisation in
which the crossings of a generator with the new one have the class of the old crossings. -/
theorem exists_split_of_bend (hι : IsInteriorModel (n := 3) ι) (X : BalancedDiagram γ)
    (hX : X.IsAdmissible)
    (hR : ∀ E E' : BalancedDiagram γ, E.SameCurves E' → ∀ (Q : Set M) (s : γ.Spinc),
      E.HasClassAt Q s → E'.HasClassAt Q s)
    {V : Set P} (h : Bridge.Stable.IsBend (lowerSide ι X.height) V) :
    ∃ (E D₁ D₂ D₂' : BalancedDiagram γ) (e : OpenPartialHomeomorph D₁.Surface D₂'.Surface)
      (W : Set D₂'.Surface) (σ τ : Option (Fin D₁.size) ≃ Fin D₂'.size) (c : D₂'.Surface),
      E.IsAdmissible ∧ X.IsIsotopy E ∧ E.AreDiffeomorphic D₁ ∧ D₁.IsAdmissible ∧
      D₂.IsAdmissible ∧ lowerSide ι D₂.height = V ∧ D₂.AreDiffeomorphic D₂' ∧ D₂'.IsAdmissible ∧
      IsSplitStabilisation D₁ D₂' e W σ τ c ∧ IsCompact (closure W) ∧
      ∀ (p : Fin D₁.size → D₁.Surface) (s : γ.Spinc),
        D₁.HasClassAt (range (D₁.inclusion ∘ p)) s →
          D₂'.HasClassAt (insert (D₂'.inclusion c) (range (D₂'.inclusion ∘ e ∘ p))) s := by
  obtain ⟨E, D₁, Φ, a, hE, hiso, hD₁, hdiff, -, hready, hout, hV⟩ :=
    exists_isBendReady_outer hι X hX h
  obtain ⟨D₂, hstab, hroomv, hfar, hfield, ⟨u, hu, hu0, huB⟩, hq, hoff⟩ :=
    exists_bentStabilisation hready
  have houter : IsOuterStabilisation D₁ D₂ := by
    obtain ⟨z, hz, hflat, hne⟩ := exists_flat_eq_zero_height_ne
    obtain ⟨x, hx, hxz⟩ := hout z hz hflat
    refine ⟨hstab, x, hx, fun hmem => mul_ne_zero hready.pos.ne' hne ?_⟩
    rw [← hroomv z hz, ← hxz]
    exact (D₂.range_inclusion.subset hmem).2
  have hside : lowerSide ι D₂.height = V := Set.ext fun y => by
    show D₂.height (ι y) < 0 ↔ y ∈ V
    by_cases hy : ι y ∈ Φ.symm '' bendRoom
    · rw [(hV y).1 hy]
      obtain ⟨z, hz, hzy⟩ := hy
      rw [← hzy, hroomv z hz,
        show Φ (Φ.symm z) = z from Φ.right_inv' (hready.subset_target hz)]
      exact ⟨fun h0 => neg_of_mul_neg_right h0 hready.pos.le, mul_neg_of_pos_of_neg hready.pos⟩
    · rw [(hV y).2 hy, hfar _ fun hy' => hy (image_mono (fun z hz => interior_subset
        (mem_interior_bendRoom ((mem_closedBall_zero_iff.1 hz).trans (by norm_num)))) hy')]
  obtain ⟨h', B, hB, hd, hP, b₁, b₂, hold, hnew⟩ := houter.exists_ball
  obtain ⟨D₂', h₂, hdiff₂, hsame, hd', hold', hnew', j, hjs, hjt, hjι, hj, hj', c, φ, hφ⟩ :=
    exists_splitStructure_sameCurves (h := h') hB hd hold hnew
  obtain ⟨e, W, σ, τ, heι, hsplit, hW⟩ := exists_isSplitStabilisation_inclusion_eq (h := h₂) hB
    hd' hP hold' hnew' hjs hjt hjι hj hj' hφ
  have hD₂ : D₂.IsAdmissible := hstab.isAdmissible hD₁
  have hD₂' : D₂'.IsAdmissible := by
    obtain ⟨-, e', σ', τ', -, hiso'⟩ := hdiff₂.exists_surfaceIso
    exact hiso'.isAdmissible_iff.2 hD₂
  -- the new crossing is the centre
  obtain ⟨z, ⟨hzl, hzu⟩, hzq⟩ := hq
  have hcq : D₂'.inclusion c = Φ.symm 0 := by
    obtain ⟨z₁, hz₁, hz₁q⟩ := hsame.lower.symm.subset ⟨z, hzl, hzq⟩
    obtain ⟨z₂, hz₂, hz₂q⟩ := hsame.upper.symm.subset ⟨z, hzu, hzq⟩
    obtain rfl : z₂ = z₁ := D₂'.isEmbedding.injective (hz₂q.trans hz₁q.symm)
    have hl : z₂ ∈ range (D₂'.lower (σ none)) := by
      obtain ⟨k, hk⟩ := mem_iUnion.1 hz₁
      obtain ⟨_ | i, rfl⟩ := σ.surjective k
      · exact hk
      · obtain ⟨w, hw, rfl⟩ := (hsplit.lower_old i).2.symm.subset hk
        obtain ⟨t, rfl⟩ := hw
        exact absurd ⟨t, (heι _ ((hsplit.lower_old i).1 (mem_range_self t))).symm.trans hz₁q⟩
          (hoff i).1
    have hr : z₂ ∈ range (D₂'.upper (τ none)) := by
      obtain ⟨k, hk⟩ := mem_iUnion.1 hz₂
      obtain ⟨_ | i, rfl⟩ := τ.surjective k
      · exact hk
      · obtain ⟨w, hw, rfl⟩ := (hsplit.upper_old i).2.symm.subset hk
        obtain ⟨t, rfl⟩ := hw
        exact absurd ⟨t, (heι _ ((hsplit.upper_old i).1 (mem_range_self t))).symm.trans hz₁q⟩
          (hoff i).2
    rw [← mem_singleton_iff.1 (hsplit.inter_eq.subset ⟨hl, hr⟩), hz₁q]
  -- the circles of the bent diagram
  set σ₂ : Option (Fin D₁.size) ≃ Fin D₂.size :=
    finSuccEquivLast.symm.trans (b₁.trans (finCongr h'.symm))
  set τ₂ : Option (Fin D₁.size) ≃ Fin D₂.size :=
    finSuccEquivLast.symm.trans (b₂.trans (finCongr h'.symm))
  have hσ₂ : ∀ i, range (D₁.lowerInM i) ⊆ range (D₂.lowerInM (σ₂ (some i))) := fun i => by
    simpa [σ₂] using (hold i).2.2.1.symm.subset
  have hτ₂ : ∀ i, range (D₁.upperInM i) ⊆ range (D₂.upperInM (τ₂ (some i))) := fun i => by
    simpa [τ₂] using (hold i).2.2.2.symm.subset
  have hzl₂ : z ∈ range (D₂.lower (σ₂ none)) := by
    obtain ⟨k, hk⟩ := mem_iUnion.1 hzl
    obtain ⟨_ | i, rfl⟩ := σ₂.surjective k
    · exact hk
    · refine absurd ?_ (hoff i).1
      rw [← (hold i).2.2.1]
      obtain ⟨t, ht⟩ := hk
      exact ⟨t, by rw [← hzq, ← ht]; simp [σ₂, BalancedDiagram.lowerInM]⟩
  have hzu₂ : z ∈ range (D₂.upper (τ₂ none)) := by
    obtain ⟨k, hk⟩ := mem_iUnion.1 hzu
    obtain ⟨_ | i, rfl⟩ := τ₂.surjective k
    · exact hk
    · refine absurd ?_ (hoff i).2
      rw [← (hold i).2.2.2]
      obtain ⟨t, ht⟩ := hk
      exact ⟨t, by rw [← hzq, ← ht]; simp [τ₂, BalancedDiagram.upperInM]⟩
  refine ⟨E, D₁, D₂, D₂', e, W, σ, τ, c, hE, hiso, hdiff, hD₁, hD₂, hside, hdiff₂, hD₂', hsplit, hW,
    fun p s hs => ?_⟩
  obtain ⟨x, p₀, hp₀, hrange, hxs⟩ := hs
  obtain ⟨π, ρ, hπ, hρ, -⟩ := D₁.exists_perm_mem_circles hp₀
  have hpe : ∀ k, p k ∈ e.source := fun k => by
    obtain ⟨l, hl⟩ := hrange.symm.subset (mem_range_self k)
    rw [← D₁.isEmbedding.injective hl]
    exact (hsplit.lower_old (π l)).1 (hπ l)
  rw [hcq, show D₂'.inclusion ∘ e ∘ p = D₁.inclusion ∘ p from funext fun k => heι _ (hpe k),
    ← hrange]
  -- the class on the bent diagram
  have h50 : closedBall (0 : Space) 50 ⊆ Φ.target := fun y hy =>
    hready.subset_target (interior_subset (mem_interior_bendRoom (mem_closedBall_zero_iff.1 hy)))
  have hball : Φ.symm '' closedBall (0 : Space) 1 ⊆
      interior (Φ.symm '' closedBall (0 : Space) 50) :=
    (image_mono (closedBall_subset_ball (by norm_num))).trans
      (interior_maximal (image_mono ball_subset_closedBall)
        (Φ.symm.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_ball
          (ball_subset_closedBall.trans h50)))
  obtain ⟨x', p', hp', hrange'⟩ := exists_generator_insert hσ₂ hτ₂ hzl₂ hzu₂ hp₀
  rw [hzq] at hrange'
  refine hR D₂ D₂' hsame _ s (hasClassAt_insert_of_eq_off_ball h'
    (BalancedDiagram.isInteriorBall_of_flat Φ (by norm_num) h50) hfield ⟨x, p₀, hp₀, rfl, hxs⟩
    ?_ hu hu0 (huB.trans hball) hp' hrange')
  rintro v hv ⟨k, hk⟩
  exact disjoint_closure_range_of_isBendReady hready hv (hπ k) (hρ k) hk.symm

end FarFloer.Sutured

end
