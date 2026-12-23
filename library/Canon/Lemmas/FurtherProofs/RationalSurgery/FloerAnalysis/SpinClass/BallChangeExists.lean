/-
A compatible field can be changed into one without zeros in balls about the trajectories of a
generator, as thin as wanted.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.FieldFlows
import Canon.Lemmas.FloerAnalysis.SpinClass.ThinBall
import Canon.Lemmas.FloerAnalysis.SpinClass.TrajectoryArc
import Canon.Lemmas.FloerAnalysis.SpinClass.ZeroDerivative
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.TrajectoryBalls
import Canon.Lemmas.Topology.TwoZeros

/-!
# Balls about the trajectories of a generator

Let a tuple have one point on each lower and one on each upper circle and let `z` be off all of
them.  The trajectory of `z` runs from the source to the sink, that of a point of the tuple from
a zero of index one to one of index two.  So their closures are disjoint and hold all zeros, each
has a ball about it with just its two zeros inside, and there the two cancel.  The balls may be
kept off any compact set which the closed trajectories miss.

## Main results

* `FloerAnalysis.SpinClass.exists_ne_zero_off_balls`: cancelling the pairs inside given balls.
* `FloerAnalysis.SpinClass.exists_isBallChange_disjoint`: balls off a compact set exist.
* `FloerAnalysis.SpinClass.exists_isBallChange`: the balls and the changed field exist.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Function HeegaardFloer.IsGeneratorSpinClass SmoothEulerStructure.BallChange

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass

open _root_.FloerAnalysis _root_.FloerAnalysis.SpinClass

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] {w : ∀ q : M, TangentSpace (𝓡 3) q}

/-- **Cancelling pairs of zeros.**  A field with just the zeros with coordinates `0` and `2 • n i`
in disjoint balls, of opposite signs, agrees off the balls with a field without zeros. -/
theorem exists_ne_zero_off_balls {ι : Type*} [Finite ι]
    (hw : Continuous fun q => (⟨q, w q⟩ : TangentBundle (𝓡 3) M))
    {ψ : ι → OpenPartialHomeomorph M R3} {n : ι → R3}
    (hψ : ∀ i, ψ i ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hn : ∀ i, n i ≠ 0)
    (ht : ∀ i, closedBall (n i) (3 * ‖n i‖) ⊆ (ψ i).target)
    (hd : Pairwise fun i j => Disjoint ((ψ i).symm '' closedBall (n i) (3 * ‖n i‖))
      ((ψ j).symm '' closedBall (n j) (3 * ‖n j‖)))
    (hout : ∀ q, w q = 0 → ∃ i, q ∈ (ψ i).symm '' ball (n i) (3 * ‖n i‖))
    (hin : ∀ i, ∀ y ∈ closedBall (n i) (3 * ‖n i‖), w ((ψ i).symm y) = 0 →
      y = 0 ∨ y = (2 : ℝ) • n i)
    (h0 : ∀ i, w ((ψ i).symm 0) = 0) (h2 : ∀ i, w ((ψ i).symm ((2 : ℝ) • n i)) = 0)
    {A B : ι → R3 →L[ℝ] R3} (hA : ∀ i, HasFDerivAt (coordinates (ψ i) w) (A i) 0)
    (hB : ∀ i, HasFDerivAt (coordinates (ψ i) w) (B i) ((2 : ℝ) • n i))
    (hdet : ∀ i, (B i).det * (A i).det < 0) :
    ∃ v, SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v ∧
      ∀ q ∉ ⋃ i, (ψ i).symm '' closedBall (n i) (3 * ‖n i‖), v q = w q := by
  classical
  set C : ι → Set M := fun i => (ψ i).symm '' closedBall (n i) (3 * ‖n i‖)
  have hψ1 : ∀ i, ψ i ∈ IsManifold.maximalAtlas (𝓡 3) 1 M := fun i =>
    IsManifold.maximalAtlas_subset_of_le (show (1 : ℕ∞ω) ≤ ∞ by decide) (hψ i)
  have hmd : ∀ i, (ψ i).MDifferentiable (𝓡 3) (𝓡 3) := fun i =>
    ⟨fun x hx => (mdifferentiableAt_of_mem_maximalAtlas (hψ1 i) hx).mdifferentiableWithinAt,
      fun x hx => (mdifferentiableAt_symm_of_mem_maximalAtlas (hψ1 i) hx).mdifferentiableWithinAt⟩
  have hcz : ∀ i, ∀ y ∈ (ψ i).target, coordinates (ψ i) w y = 0 ↔ w ((ψ i).symm y) = 0 :=
    fun i y hy => ⟨fun h => (hmd i).mfderiv_injective ((ψ i).map_target hy)
      (h.trans (map_zero _).symm), fun h => (congrArg _ h).trans (map_zero _)⟩
  have hmem : ∀ i, n i + n i ∈ closedBall (n i) (3 * ‖n i‖) ∧
      n i - n i ∈ closedBall (n i) (3 * ‖n i‖) := fun i => by
    simp only [mem_closedBall, dist_eq_norm, add_sub_cancel_left, sub_self, zero_sub, norm_neg]
    constructor <;> linarith [norm_nonneg (n i)]
  choose h hhc hh0 hhs using fun i => TwoZeros.exists_extension_ne_zero (hn i)
    ((continuousOn_coordinates (hψ1 i) hw).mono (ht i))
    (fun y hy hy0 => by
      rcases hin i y hy ((hcz i y (ht i hy)).1 hy0) with rfl | rfl
      exacts [Or.inr (sub_self _).symm, Or.inl (two_smul ℝ _)])
    ((hcz i _ (ht i (hmem i).1)).2 (by rw [← two_smul ℝ]; exact h2 i))
    ((hcz i _ (ht i (hmem i).2)).2 (by rw [sub_self]; exact h0 i))
    (G₁ := B i) (G₂ := A i) (by rw [← two_smul ℝ]; exact hB i) (by rw [sub_self]; exact hA i)
    (hdet i)
  set v : ∀ q : M, TangentSpace (𝓡 3) q := fun q =>
    if hq : ∃ i, q ∈ C i then vectorAt (ψ hq.choose) q (h hq.choose (ψ hq.choose q)) q else w q
  have hvC : ∀ i, ∀ q ∈ C i, v q = vectorAt (ψ i) q (h i (ψ i q)) q := fun i q hq => by
    have hex : ∃ j, q ∈ C j := ⟨i, hq⟩
    simp only [v, dif_pos hex]
    rw [not_ne_iff.1 fun hne => disjoint_left.1 (hd hne) hex.choose_spec hq]
  have hsrc : ∀ i, ∀ q ∈ C i, q ∈ (ψ i).source ∧ ψ i q ∈ closedBall (n i) (3 * ‖n i‖) := by
    rintro i _ ⟨y, hy, rfl⟩
    exact ⟨(ψ i).map_target (ht i hy), by rwa [(ψ i).right_inv (ht i hy)]⟩
  have hout' : ∀ q, (∀ i, q ∉ (ψ i).symm '' ball (n i) (3 * ‖n i‖)) → v q = w q := fun q hq => by
    by_cases hex : ∃ i, q ∈ C i
    · obtain ⟨i, hi⟩ := hex
      obtain ⟨hs, hb⟩ := hsrc i q hi
      have hsph : ψ i q ∈ sphere (n i) (3 * ‖n i‖) := le_antisymm hb (not_lt.1 fun hlt =>
        hq i ⟨_, hlt, (ψ i).left_inv hs⟩)
      rw [hvC i q hi, hhs i hsph]
      exact vectorAt_coordinates (hmd i) w hs
    · simp only [v, dif_neg hex]
  have hcl : ∀ i, IsClosed (C i) := fun i =>
    ((isCompact_closedBall _ _).image_of_continuousOn
      ((ψ i).continuousOn_symm.mono (ht i))).isClosed
  have hopen : ∀ i, IsOpen ((ψ i).symm '' ball (n i) (3 * ‖n i‖)) := fun i =>
    (ψ i).isOpen_image_symm_of_subset_target isOpen_ball (ball_subset_closedBall.trans (ht i))
  refine ⟨v, ⟨?_, fun q => ?_, fun q hq => ?_⟩,
    fun q hq => hout' q fun i hi => hq (mem_iUnion.2 ⟨i, image_mono ball_subset_closedBall hi⟩)⟩
  · have hcov : (⋃ i, (ψ i).symm '' ball (n i) (3 * ‖n i‖))ᶜ ∪ (⋃ i, C i) = univ :=
      eq_univ_of_forall fun q => (em (q ∈ ⋃ i, (ψ i).symm '' ball (n i) (3 * ‖n i‖))).symm.imp id
        fun h => iUnion_mono (fun i => image_mono ball_subset_closedBall) h
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed (hw.continuousOn.congr fun q hq =>
      congrArg (Bundle.TotalSpace.mk q) (hout' q fun i hi => hq (mem_iUnion.2 ⟨i, hi⟩)))
      ((locallyFinite_of_finite C).continuousOn_iUnion hcl fun i => ?_)
      (isOpen_iUnion hopen).isClosed_compl (isClosed_iUnion_of_finite hcl)
    exact (continuousOn_vectorAt (hψ1 i) continuousOn_id
      ((hhc i).comp ((ψ i).continuousOn.mono fun q hq => (hsrc i q hq).1)
        fun q hq => (hsrc i q hq).2) fun q hq => (hsrc i q hq).1).congr fun q hq =>
      congrArg (Bundle.TotalSpace.mk q) (hvC i q hq)
  · by_cases hex : ∃ i, q ∈ C i
    · obtain ⟨i, hi⟩ := hex
      obtain ⟨hs, hb⟩ := hsrc i q hi
      rw [hvC i q hi]
      exact fun e => hh0 i _ hb
        ((hmd i).symm.mfderiv_injective ((ψ i).map_source hs) (e.trans (map_zero _).symm))
    · simp only [v, dif_neg hex]
      intro e
      obtain ⟨i, hi⟩ := hout q e
      exact hex ⟨i, image_mono ball_subset_closedBall hi⟩
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hq
    exact absurd hq (notMem_empty q)

variable [CompactSpace M] {g : ℕ} {H₁ H₂ : Set M} {α β : Fin g → Circle → M} {z : M}
  {x : Fin g → M}

/-- **Thin balls exist.**  For every compatible field, every point of the surface off the circles,
every tuple with one point on each lower and on each upper circle and every compact set missed by
their closed trajectories there are balls about the trajectories off the compact set and a field
without zeros which is the given one off them. -/
theorem exists_isBallChange_disjoint (hw : IsCompatibleField H₁ H₂ α β w) (hH : H₁ ∪ H₂ = univ)
    (σ τ : Equiv.Perm (Fin g)) (hxα : ∀ k, x k ∈ range (α (σ k)))
    (hxβ : ∀ k, x k ∈ range (β (τ k))) (hz : z ∈ H₁ ∩ H₂) (hzα : ∀ i, z ∉ range (α i))
    (hzβ : ∀ j, z ∉ range (β j)) {D : Set M} (hD : IsCompact D)
    (hDγ : ∀ γ : ℝ → M, IsMIntegralCurve γ w → γ 0 ∈ insert z (range x) →
      Disjoint (closure (range γ)) D) :
    ∃ v, SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v ∧
      ∃ (B₀ : Set M) (B : Fin g → Set M) (γ₀ : ℝ → M) (γ : Fin g → ℝ → M),
        IsChartBall B₀ ∧ (∀ k, IsChartBall (B k)) ∧
        (∀ k, Disjoint B₀ (B k)) ∧ Pairwise (fun k l => Disjoint (B k) (B l)) ∧
        (IsMIntegralCurve γ₀ w ∧ γ₀ 0 = z ∧ closure (range γ₀) ⊆ interior B₀) ∧
        (∀ k, IsMIntegralCurve (γ k) w ∧ γ k 0 = x k ∧ closure (range (γ k)) ⊆ interior (B k)) ∧
        (∀ q ∉ B₀ ∪ ⋃ k, B k, v q = w q) ∧ Disjoint B₀ D ∧ ∀ k, Disjoint (B k) D := by
  classical
  obtain ⟨F, hFb, hFl, hFc⟩ := exists_lowerFlow hw hH
  obtain ⟨G, hGb, hGl, hGc⟩ := exists_lowerFlow (isCompatibleField_neg hw)
    ((union_comm _ _).trans hH)
  set p : Option (Fin g) → M := fun k => k.elim z x
  set c : Option (Fin g) → ℝ → M := fun k t => F.Θ t (p k)
  set P : Option (Fin g) → M := fun k => k.elim F.a₀ (F.a ∘ σ)
  set Q : Option (Fin g) → M := fun k => k.elim G.a₀ (G.a ∘ τ)
  have hpl : ∀ k, p k ∈ F.level := by
    rintro (_ | k)
    exacts [hFl.ge hz, ((hFc (σ k)).ge (hxα k)).1]
  have hlev : G.level = F.level := by rw [hGl, hFl, inter_comm]
  have hc : ∀ k, IsMIntegralCurve (c k) w := fun k => F.integral _
  have hc0 : ∀ k, c k 0 = p k := fun k => F.flow_zero _
  have hwc : ∀ k, w (c k 0) ≠ 0 := fun k => by rw [hc0]; exact F.ne_zero_of_level (hpl k)
  have hne : ∀ k t, w (c k t) ≠ 0 := fun k t h =>
    hwc k (by rw [eq_const_of_zero F.field_smooth (hc k) h 0]; exact h)
  have hinj : ∀ k, Injective (c k) := fun k =>
    (F.strictMono_flow (F.ne_zero_of_level (hpl k))).injective.of_comp (f := F.f)
  have hbot : ∀ k, Tendsto (c k) atBot (𝓝 (P k)) := by
    rintro (_ | k)
    · refine (F.tendsto_atBot_of_level (hpl none)).resolve_right ?_
      rintro ⟨i, hi⟩
      exact hzα i ((hFc i).le hi)
    · exact ((hFc (σ k)).ge (hxα k)).2
  have htop : ∀ k, Tendsto (c k) atTop (𝓝 (Q k)) := by
    intro k
    have he : (fun t => c k (-t)) = fun t => G.Θ t (p k) :=
      SpinBalls.curve_eq G.field_smooth (isMIntegralCurve_comp_neg (hc k)) (G.integral _)
        (by simp only [neg_zero, hc0, G.flow_zero])
    have hlim : Tendsto (fun t => G.Θ t (p k)) atBot (𝓝 (Q k)) := by
      cases k with
      | none =>
        refine (G.tendsto_atBot_of_level (hlev.ge (hpl none))).resolve_right ?_
        rintro ⟨j, hj⟩
        exact hzβ j ((hGc j).le hj)
      | some k => exact ((hGc (τ k)).ge (hxβ k)).2
    rw [← he] at hlim
    simpa [Function.comp_def] using hlim.comp tendsto_neg_atTop_atBot
  have hwP : ∀ k, w (P k) = 0 := by rintro (_ | k); exacts [F.field_a₀, F.field_a _]
  have hwQ : ∀ k, w (Q k) = 0 := by
    rintro (_ | k); exacts [neg_eq_zero.1 G.field_a₀, neg_eq_zero.1 (G.field_a _)]
  have hPQ : ∀ j k, P j ≠ Q k := by
    have hP : ∀ j, P j ∈ H₁ \ H₂ := fun j => by
      have hlt : F.f (P j) < F.c := by cases j; exacts [F.a₀_lt, F.a_lt _]
      exact ⟨hFb.le hlt.le, fun h2 => hlt.ne (hFl.ge ⟨hFb.le hlt.le, h2⟩)⟩
    have hQ : ∀ k, Q k ∈ H₂ := fun k => by
      cases k; exacts [hGb.le G.a₀_lt.le, hGb.le (G.a_lt _).le]
    exact fun j k e => (hP j).2 (e ▸ hQ k)
  have hPi : Injective P := by
    rintro (_ | k) (_ | l) h
    exacts [rfl, absurd h.symm (F.a₀_ne _), absurd h (F.a₀_ne _),
      congrArg some (σ.injective (F.injective h))]
  have hQi : Injective Q := by
    rintro (_ | k) (_ | l) h
    exacts [rfl, absurd h.symm (G.a₀_ne _), absurd h (G.a₀_ne _),
      congrArg some (τ.injective (G.injective h))]
  -- the closed trajectories are disjoint
  set K : Option (Fin g) → Set M := fun k => closure (range (c k))
  have hKd : Pairwise fun j k => Disjoint (K j) (K k) := fun j k hjk => by
    refine Disjoint.mono (closure_range_subset (hc j).continuous (hbot j) (htop j))
      (closure_range_subset (hc k).continuous (hbot k) (htop k)) (disjoint_left.2 ?_)
    rintro q (⟨t, rfl⟩ | rfl | rfl) (⟨s, hs⟩ | hs | hs)
    · refine hjk (hPi (tendsto_nhds_unique ((hbot j).comp (tendsto_atBot_add_const_right _ t
        tendsto_id)) (((hbot k).comp (tendsto_atBot_add_const_right _ s tendsto_id)).congr
          fun r => ?_)))
      show F.Θ (r + s) (p k) = F.Θ (r + t) (p j)
      rw [F.flow_add, F.flow_add]
      exact congrArg _ hs
    · exact hne j t (hs ▸ hwP k)
    · exact hne j t (hs ▸ hwQ k)
    · exact hne k s (hs ▸ hwP j)
    · exact hjk (hPi hs)
    · exact hPQ j k hs
    · exact hne k s (hs ▸ hwQ j)
    · exact hPQ k j hs.symm
    · exact hjk (hQi hs)
  have hPK : ∀ k, P k ∈ K k := fun k =>
    mem_closure_of_tendsto (hbot k) (Eventually.of_forall mem_range_self)
  have hQK : ∀ k, Q k ∈ K k := fun k =>
    mem_closure_of_tendsto (htop k) (Eventually.of_forall mem_range_self)
  obtain ⟨V, hV, hKV, hVD, hVd⟩ := exists_pairwise_separated (C := K)
    (fun k => isClosed_closure.isCompact) hD hKd fun k => hDγ (c k) (hc k) (by
      rw [hc0]
      cases k
      exacts [mem_insert _ _, mem_insert_of_mem _ (mem_range_self _)])
  -- the charts at the zeros
  set ep : Option (Fin g) → OpenPartialHomeomorph M R3 := fun k => k.elim F.e₀ (F.e ∘ σ)
  set eq : Option (Fin g) → OpenPartialHomeomorph M R3 := fun k => k.elim G.e₀ (G.e ∘ τ)
  set εp : Option (Fin g) → Fin 3 → ℝ := fun k => k.elim (fun _ => 1) fun _ => ![-1, 1, 1]
  set εq : Option (Fin g) → Fin 3 → ℝ := fun k i => -εp k i
  have hep : ∀ k, IsLinearIn w (ep k) (εp k) ∧ P k ∈ (ep k).source ∧ ep k (P k) = 0 := by
    rintro (_ | k)
    exacts [⟨F.linear₀, F.mem_e₀, F.e₀_a₀⟩, ⟨F.linear _, F.mem_e _, F.e_a _⟩]
  have heq : ∀ k, IsLinearIn w (eq k) (εq k) ∧ Q k ∈ (eq k).source ∧ eq k (Q k) = 0 := by
    have hnn : (-fun q => -w q) = w := funext fun q => neg_neg _
    rintro (_ | k)
    exacts [⟨hnn ▸ G.linear₀.neg, G.mem_e₀, G.e₀_a₀⟩,
      ⟨hnn ▸ (G.linear _).neg, G.mem_e _, G.e_a _⟩]
  have hεp : ∀ k i, εp k i = 1 ∨ εp k i = -1 := by
    rintro (_ | k) i
    · exact Or.inl rfl
    · fin_cases i <;> simp [εp]
  have hεq : ∀ k i, εq k i = 1 ∨ εq k i = -1 := fun k i =>
    (hεp k i).symm.imp (fun h => by simp [εq, h]) fun h => by simp [εq, h]
  choose γ t₁ hγs hγd hγi hγ0 ht₁ hγ1 hcγ hγV ξ h v₀ hξ hv₀ hmono hh0 hhpos hray using fun k =>
    exists_arc F.field_smooth (hc k) (hne k) (hinj k) (hPQ k k) (hwP k) (hwQ k) (hep k).1 (hεp k)
      (hep k).2.1 (hep k).2.2 (hbot k) (heq k).1 (hεq k) (heq k).2.1 (heq k).2.2 (htop k)
      (hV k) (hKV k (hQK k))
  have hγK : ∀ k, γ k '' Icc (-1) 1 ⊆ V k := fun k => (hγV k).trans (union_subset
    (insert_subset (hKV k (hPK k)) (subset_closure.trans (hKV k))) subset_rfl)
  obtain ⟨ψ, n, hψ, hn, hd⟩ := exists_chartBalls_of_arcs (fun k => (hep k).1.1) hγs hγd
    (fun j k t ht s hs e => by
      obtain rfl : j = k := not_ne_iff.1 fun hne => disjoint_left.1 (hVd hne)
        (hγK j ⟨t, ht, rfl⟩) (e.symm ▸ hγK k ⟨s, hs, rfl⟩)
      exact ⟨rfl, hγi j ht hs e⟩) ht₁ hξ hv₀ hmono hh0 hhpos hray
  set O : Option (Fin g) → Set M := fun k => (ψ k).symm '' ball (n k) (3 * ‖n k‖)
  set C : Option (Fin g) → Set M := fun k => (ψ k).symm '' closedBall (n k) (3 * ‖n k‖)
  have hOo : ∀ k, IsOpen (O k) := fun k => (ψ k).isOpen_image_symm_of_subset_target isOpen_ball
    (ball_subset_closedBall.trans (hn k).2.1)
  set S : Option (Fin g) → Set R3 := fun k => segment ℝ 0 ((2 : ℝ) • n k)
  have hS : ∀ k, S k ⊆ ball (n k) (3 * ‖n k‖) := fun k => by
    have hpos : 0 < ‖n k‖ := norm_pos_iff.2 (hn k).1
    refine (convex_ball _ _).segment_subset ?_ ?_ <;>
      simp only [mem_ball, dist_eq_norm, zero_sub, norm_neg, two_smul, add_sub_cancel_left] <;>
      linarith
  have hγS : ∀ k, γ k '' Icc (-1) (t₁ k) = (ψ k).symm '' S k := fun k => (hn k).2.2.2.2.2.2
  have hKO : ∀ k, K k ⊆ O k := fun k =>
    ((hcγ k).trans (hγS k).subset).trans (image_mono (hS k))
  have hψP : ∀ k, P k ∈ (ψ k).source ∧ ψ k (P k) = 0 := fun k =>
    hγ0 k ▸ ⟨(hn k).2.2.1, (hn k).2.2.2.1⟩
  have hψQ : ∀ k, Q k ∈ (ψ k).source ∧ ψ k (Q k) = (2 : ℝ) • n k := fun k =>
    hγ1 k ▸ ⟨(hn k).2.2.2.2.1, (hn k).2.2.2.2.2.1⟩
  have hzero : ∀ q, w q = 0 → ∃ k, q = P k ∨ q = Q k := by
    intro q hq
    rcases hH.ge (mem_univ q) with h1 | h2
    · rcases (F.zero_iff q (hFb.ge h1)).1 hq with rfl | ⟨i, rfl⟩
      exacts [⟨none, Or.inl rfl⟩, ⟨some (σ.symm i), Or.inl (by simp [P])⟩]
    · rcases (G.zero_iff q (hGb.ge h2)).1 (neg_eq_zero.2 hq) with rfl | ⟨j, rfl⟩
      exacts [⟨none, Or.inr rfl⟩, ⟨some (τ.symm j), Or.inr (by simp [Q])⟩]
  choose A hA hAdet using fun k =>
    (hep k).1.exists_hasFDerivAt_coordinates (hψ k) (hep k).2.1 (hep k).2.2 (hψP k).1
  choose B hB hBdet using fun k =>
    (heq k).1.exists_hasFDerivAt_coordinates (hψ k) (heq k).2.1 (heq k).2.2 (hψQ k).1
  obtain ⟨v₁, hv₁, hvw₁⟩ := exists_ne_zero_off_balls (F.field_smooth.continuous) hψ
    (fun k => (hn k).1)
    (fun k => (hn k).2.1) hd
    (fun q hq => by
      obtain ⟨k, rfl | rfl⟩ := hzero q hq
      exacts [⟨k, hKO k (hPK k)⟩, ⟨k, hKO k (hQK k)⟩])
    (fun k y hy hy0 => by
      obtain ⟨j, hj⟩ := hzero _ hy0
      obtain rfl : j = k := not_ne_iff.1 fun hne => disjoint_left.1 (hd hne)
        (image_mono ball_subset_closedBall
          (hj.elim (fun e => e ▸ hKO j (hPK j)) fun e => e ▸ hKO j (hQK j))) ⟨y, hy, rfl⟩
      have hy' := (ψ j).right_inv ((hn j).2.1 hy)
      refine hj.imp (fun e => ?_) fun e => ?_
      · rw [← hy', e, (hψP j).2]
      · rw [← hy', e, (hψQ j).2])
    (fun k => by rw [← (hψP k).2, (ψ k).left_inv (hψP k).1]; exact hwP k)
    (fun k => by rw [← (hψQ k).2, (ψ k).left_inv (hψQ k).1]; exact hwQ k)
    (A := A) (B := B) (fun k => (hψP k).2 ▸ hA k) (fun k => (hψQ k).2 ▸ hB k)
    (fun k => by
      rw [hAdet, hBdet]
      rcases k with _ | k <;> norm_num [εp, εq, Fin.prod_univ_succ])
  have hball : ∀ k, IsChartBall (C k) := fun k => ⟨ψ k, hψ k, n k, 3 * ‖n k‖,
    mul_pos three_pos (norm_pos_iff.2 (hn k).1), (hn k).2.1, rfl⟩
  -- thin balls inside the round ones, off `D`
  choose C' N hC' hC'O hNo hNc hNC hSN using fun k =>
    exists_thin_chartBall (hψ k) (hn k).1
      ((hS k).trans (ball_subset_closedBall.trans (hn k).2.1))
      ((hOo k).inter hD.isClosed.isOpen_compl)
      (subset_inter (image_mono (hS k)) fun q hq => by
        rw [← hγS k] at hq
        exact fun hqD => disjoint_left.1 (hVD k)
          (hγK k (image_mono (Icc_subset_Icc le_rfl (ht₁ k).2.le) hq)) hqD)
  have hKN : ∀ k, K k ⊆ N k := fun k => ((hcγ k).trans (hγS k).subset).trans (hSN k)
  have hC'C : ∀ k, C' k ⊆ C k := fun k =>
    (hC'O k).trans (inter_subset_left.trans (image_mono ball_subset_closedBall))
  have hfin : {q | w q = 0}.Finite :=
    ((finite_range P).union (finite_range Q)).subset fun q hq => by
      obtain ⟨k, rfl | rfl⟩ := hzero q hq
      exacts [Or.inl (mem_range_self k), Or.inr (mem_range_self k)]
  obtain ⟨v, hv, hvw⟩ := BallExtension.exists_isRelativeVectorField_eq_off
    F.field_smooth.continuous hv₁ (B := C) (N := N) hball hd hvw₁ hNo hNc
    (fun k => (hNC k).trans (hC'C k)) (fun k => ⟨_, hKN k (hPK k)⟩) hfin
    fun k q hq => by
      obtain ⟨j, hj⟩ := hzero q hq.2
      obtain rfl : j = k := not_ne_iff.1 fun hne => disjoint_left.1 (hd hne)
        (image_mono ball_subset_closedBall
          (hj.elim (fun e => e ▸ hKO j (hPK j)) fun e => e ▸ hKO j (hQK j))) hq.1
      exact hj.elim (fun e => e ▸ hKN j (hPK j)) fun e => e ▸ hKN j (hQK j)
  have hint : ∀ k, K k ⊆ interior (C' k) := fun k =>
    (hKN k).trans (interior_maximal (hNC k) (hNo k))
  have hC'd : Pairwise fun j k => Disjoint (C' j) (C' k) := fun j k hjk =>
    (hd hjk).mono (hC'C j) (hC'C k)
  have hC'D : ∀ k, Disjoint (C' k) D := fun k =>
    disjoint_left.2 fun q hq => (hC'O k hq).2
  refine ⟨v, hv, C' none, C' ∘ some, c none, c ∘ some, hC' none, fun k => hC' _,
    fun k => hC'd (Option.some_ne_none k).symm,
    fun k l hkl => hC'd fun e => hkl (Option.some_inj.1 e),
    ⟨hc none, hc0 none, hint none⟩, fun k => ⟨hc _, hc0 _, hint _⟩, fun q hq => hvw q ?_,
    hC'D none, fun k => hC'D _⟩
  rw [iUnion_option]
  rintro (h | h)
  · exact hq (Or.inl (hNC none h))
  · obtain ⟨k, hk⟩ := mem_iUnion.1 h
    exact hq (Or.inr (mem_iUnion.2 ⟨k, hNC _ hk⟩))

/-- **The balls exist.**  For every compatible field, every point of the surface off the circles
and every tuple with one point on each lower and on each upper circle there are balls about the
trajectories and a field without zeros which is the given one off them. -/
theorem exists_isBallChange (hw : IsCompatibleField H₁ H₂ α β w) (hH : H₁ ∪ H₂ = univ)
    (σ τ : Equiv.Perm (Fin g)) (hxα : ∀ k, x k ∈ range (α (σ k)))
    (hxβ : ∀ k, x k ∈ range (β (τ k))) (hz : z ∈ H₁ ∩ H₂) (hzα : ∀ i, z ∉ range (α i))
    (hzβ : ∀ j, z ∉ range (β j)) :
    ∃ v, SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v ∧
      SpinBalls.IsBallChange w z x v := by
  obtain ⟨v, hv, B₀, B, γ₀, γ, h1, h2, h3, h4, h5, h6, h7, -⟩ :=
    exists_isBallChange_disjoint hw hH σ τ hxα hxβ hz hzα hzβ isCompact_empty
      fun γ _ _ => disjoint_empty _
  exact ⟨v, hv, B₀, B, γ₀, γ, h1, h2, h3, h4, h5, h6, h7⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass
