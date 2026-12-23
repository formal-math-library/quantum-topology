import Canon.Lemmas.Bordism.StableInvariance.Profile
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.DiscTheorem
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.PointStraightening
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.RelativeDiffeomorph
import Canon.Other.Proofs.Manifold.Oriented

/-!
# Smoothing homeomorphisms and discs of three-manifolds

The manifolds need not be connected.  A homeomorphism becomes a diffeomorphism after composition
with homeomorphisms that are the identity outside discs, and these preserve orientation.  In the
same way disjoint topological discs become smooth balls.

## Main results

* `Published2.Links.OrientedSmoothing.exists_diffeomorph`: closed three-manifolds with a
  homeomorphism that preserves orientation have such a diffeomorphism.
* `Published2.Links.OrientedSmoothing.exists_smooth_balls`: disjoint discs are carried to smooth
  balls with disjoint collars.
-/

noncomputable section

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

namespace Published2.Links.OrientedSmoothing

open Canon Canon.Smoothing

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {M N : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold (𝓡 3) ∞ N]

/-- A homeomorphism fixed outside a closed disc preserves every orientation. -/
theorem preserves_of_fixed_off_disc {i : E → M} (hi : IsOpenEmbedding i) {q : M ≃ₜ M} {b : ℝ}
    (hq : ∀ y ∉ i '' closedBall 0 b, q y = y) (o : ManifoldOrientation (𝓡 3) M) :
    IsTopologicallyOrientationPreserving o o q := by
  have hfix : ∀ x ∉ i '' closedBall 0 b, IsTopologicallyOrientationPreservingAt o o q x :=
    fun x hx => ((isTopologicallyOrientationPreserving_of_mdifferentiable mdifferentiable_id
      (isOrientationPreserving_id o)).at x).congr <| eventually_of_mem
      (((isCompact_closedBall (0 : E) b).image hi.continuous).isClosed.isOpen_compl.mem_nhds hx)
      fun y hy => (hq y hy).symm
  have hlc : IsLocallyConstant fun y => IsTopologicallyOrientationPreservingAt o o q y :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun y =>
      (IsTopologicallyOrientationPreservingAt.eventually_iff (o := o) (o' := o) isOpen_univ
        q.continuous.continuousOn q.injective.injOn (mem_univ y)).mono fun z hz => propext hz
  refine isTopologicallyOrientationPreserving_iff_forall_at.2 ⟨q.continuous, fun x => ?_⟩
  by_cases hx : x ∈ i '' closedBall 0 b
  · obtain ⟨v, hv⟩ : ∃ v : E, v ∉ closedBall 0 b := by
      by_contra! h
      exact NormedSpace.unbounded_univ ℝ E (isBounded_closedBall.subset fun v _ => h v)
    refine (hlc.apply_eq_of_isPreconnected (isPreconnected_range hi.continuous)
      (mem_range_self v) (image_subset_range _ _ hx)).mp (hfix _ ?_)
    rintro ⟨w, hw, h⟩
    exact hv (hi.injective h ▸ hw)
  · exact hfix x hx

/-- **Smoothing**: for a homeomorphism of smooth three-manifolds, the first compact, there is a
diffeomorphism that preserves orientations if the homeomorphism does. -/
theorem exists_diffeomorph [CompactSpace M] (F : M ≃ₜ N) :
    ∃ Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, ∀ (o : ManifoldOrientation (𝓡 3) M) (o' : ManifoldOrientation (𝓡 3) N),
      IsTopologicallyOrientationPreserving o o' F → IsOrientationPreserving o o' Φ := by
  classical
  choose ι hι hιd hι0 using fun x : M => exists_isOpenEmbedding_apply_zero x
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => ι x '' ball 0 (1 / 2))
    (fun x => (hι x).isOpenMap _ isOpen_ball)
    fun x _ => mem_iUnion.2 ⟨x, 0, mem_ball_self (by norm_num), hι0 x⟩
  have key : ∀ t : Finset M, ∃ G : M ≃ₜ N,
      (∀ (o : ManifoldOrientation (𝓡 3) M) (o' : ManifoldOrientation (𝓡 3) N),
        IsTopologicallyOrientationPreserving o o' F →
          IsTopologicallyOrientationPreserving o o' G) ∧
      ⋃ x ∈ t, ι x '' closedBall 0 (1 / 2) ⊆ regularSet G := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨F, fun _ _ => id, by simp⟩
    | @insert a t _ ih =>
      obtain ⟨G, hGF, hG⟩ := ih
      obtain ⟨T, -, -, -, hT, -, hG'⟩ := exists_regular_union (hι a) (hιd a) G
        (t.finite_toSet.isClosed_biUnion fun x _ =>
          ((isCompact_closedBall _ _).image (hι x).continuous).isClosed) hG
        (show (1 / 2 : ℝ) < 1 by norm_num)
      refine ⟨T.trans G, fun o o' h =>
        (hGF o o' h).homeomorph_trans (preserves_of_fixed_off_disc (hι a) hT o), ?_⟩
      rw [Finset.set_biUnion_insert, union_comm]
      exact hG'
  obtain ⟨G, hGF, hG⟩ := key t
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ G := fun p => by
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_iUnion₂.1 (ht (mem_univ p))
    exact hG (mem_iUnion₂.2 ⟨x, hx, y, ball_subset_closedBall hy, rfl⟩)
  exact ⟨hloc.diffeomorphOfBijective G.bijective, fun o o' h x =>
    (hGF o o' h).preservesOrientation ((hloc x).mdifferentiableAt (by simp))
      (bijective_differential (hloc x) (by simp))⟩

/-- A topological disc becomes a smooth ball by a homeomorphism that fixes a closed set away from
it. -/
theorem exists_smooth_ball {i : E → M} (hi : IsOpenEmbedding i) {A : Set M} (hA : IsClosed A)
    (hd : Disjoint (i '' closedBall 0 1) A) :
    ∃ (h : M ≃ₜ M) (β : E → M),
      (∀ o : ManifoldOrientation (𝓡 3) M, IsTopologicallyOrientationPreserving o o h) ∧
      EqOn h id A ∧ IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ β ∧ Injective β ∧
      range β ⊆ i '' closedBall 0 1 ∧ ∀ v, ‖v‖ ≤ 1 → h (i v) = β v := by
  obtain ⟨g, hg, hgd⟩ := exists_homeomorph_regular_centre handleStraightens_zero hi
  obtain ⟨σ, -, hσ, hσi, -, hσr, -, -, -, -, -, -, -, -, hσe⟩ :=
    Manifold.exists_neckShrink (n := 2) (by norm_num)
  obtain ⟨r, hr, hreg⟩ := Metric.isOpen_iff.1 (isOpen_regularSet (g ∘ i)) 0 hgd
  set δ : ℝ := min (r / 2) (1 / 2)
  have hδ : 0 < δ := lt_min (half_pos hr) (by norm_num)
  have hδr : 2 * δ ≤ r := by linarith [min_le_left (r / 2) (1 / 2 : ℝ)]
  have hδ1 : 2 * δ ≤ 1 := by linarith [min_le_right (r / 2) (1 / 2 : ℝ)]
  have hσn : ∀ v, ‖δ • σ ((1 / 4 : ℝ) • v)‖ < 2 * δ := fun v => by
    rw [norm_smul, Real.norm_of_nonneg hδ.le, mul_comm]
    exact mul_lt_mul_of_pos_right (mem_ball_zero_iff.1 (hσr.subset (mem_range_self _))) hδ
  -- the squeezed disc
  obtain ⟨c, hc, hcA⟩ := (isCompact_closedBall (0 : E) 1).exists_cthickening_subset_open
    (hA.isOpen_compl.preimage hi.continuous)
    fun v hv => disjoint_left.1 hd (mem_image_of_mem i hv)
  rw [cthickening_closedBall hc.le zero_le_one] at hcA
  obtain ⟨ρ, hρin, hρout⟩ := exists_radialContraction (n := 3) (a := 1) (b := c + 1) zero_le_one
    (by linarith) (show 0 < δ / 4 by linarith) (by linarith)
  obtain ⟨q, hq, hqfix⟩ := exists_homeomorph_extend hi ρ.toHomeomorph
    (isCompact_closedBall 0 (c + 1)) hρout
  have hfix : ∀ y ∉ i '' closedBall 0 (c + 1), g (q y) = y := fun y hy => by
    rw [hqfix y hy]
    exact hg y fun h => hy (image_mono (closedBall_subset_closedBall (by linarith)) h)
  refine ⟨q.trans g, fun v => g (i (δ • σ ((1 / 4 : ℝ) • v))), preserves_of_fixed_off_disc hi hfix,
    fun y hy => hfix y fun ⟨v, hv, h⟩ => hcA hv (show i v ∈ A from h ▸ hy), fun v => ?_,
    fun v w e => ?_, ?_, fun v hv => ?_⟩
  · have hL : ∀ a : ℝ, a ≠ 0 → IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ fun v : E => a • v := fun a ha =>
      (ContinuousLinearEquiv.smulLeft (M₁ := E) (R₁ := ℝ)
        (Units.mk0 a ha)).toDiffeomorph.isLocalDiffeomorph
    exact ((hL (1 / 4) (by norm_num) v).comp (K := 𝓡 3) (P := E) (hσ _)).comp (K := 𝓡 3) (P := M)
      (g := fun w => g (i (δ • w))) ((hL δ hδ.ne' _).comp (K := 𝓡 3) (P := M) (g := g ∘ i)
        (hreg (mem_ball_zero_iff.2 ((hσn v).trans_le hδr))))
  · exact smul_right_injective E (by norm_num : (1 / 4 : ℝ) ≠ 0)
      (hσi (smul_right_injective E hδ.ne' (hi.injective (g.injective e))))
  · rintro _ ⟨v, rfl⟩
    by_contra h
    have h' : g (i (δ • σ ((1 / 4 : ℝ) • v))) = i (δ • σ ((1 / 4 : ℝ) • v)) :=
      g.injective (hg _ h)
    refine h ?_
    beta_reduce
    rw [h']
    exact ⟨_, mem_closedBall_zero_iff.2 ((hσn v).le.trans hδ1), rfl⟩
  · have hσv : σ ((1 / 4 : ℝ) • v) = (1 / 4 : ℝ) • v := hσe _ (by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith)
    show g (q (i v)) = g (i (δ • σ ((1 / 4 : ℝ) • v)))
    rw [hq, hσv, smul_smul, mul_one_div]
    exact congrArg (fun w => g (i w)) (hρin v (mem_closedBall_zero_iff.2 hv))

/-- Finitely many disjoint topological discs become smooth balls together, and these can be taken
disjoint with their collars. -/
theorem exists_smooth_balls {k : Type*} [Finite k] {i : k → E → M} (hi : ∀ s, IsOpenEmbedding (i s))
    (hd : Pairwise fun s t => Disjoint (i s '' closedBall 0 1) (i t '' closedBall 0 1)) :
    ∃ (h : M ≃ₜ M) (β : k → E → M),
      (∀ o : ManifoldOrientation (𝓡 3) M, IsTopologicallyOrientationPreserving o o h) ∧
      (∀ s, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (β s)) ∧ (Injective fun p : k × E => β p.1 p.2) ∧
      ∀ s v, ‖v‖ ≤ 1 → h (i s v) = β s v := by
  choose f β ho hfix hβ hβi hβr hf using fun s => exists_smooth_ball (hi s)
    (A := ⋃ (t) (_ : t ≠ s), i t '' closedBall 0 1)
    (isClosed_iUnion_of_finite fun t => isClosed_iUnion_of_finite fun _ =>
      ((isCompact_closedBall (0 : E) 1).image (hi t).continuous).isClosed)
    (disjoint_iUnion₂_right.2 fun t ht => hd ht.symm)
  obtain ⟨h, hh, hhf⟩ := exists_homeomorph_eqOn_each (fun s => i s '' closedBall 0 1) f ho
    (fun s => by
      rintro _ ⟨v, hv, rfl⟩
      rw [hf s v (mem_closedBall_zero_iff.1 hv)]
      exact hβr s (mem_range_self v))
    fun s t ht x hx => hfix s (mem_iUnion₂.2 ⟨t, ht, hx⟩)
  refine ⟨h, β, hh, hβ, ?_, fun s v hv =>
    (hhf s (mem_image_of_mem _ (mem_closedBall_zero_iff.2 hv))).trans (hf s v hv)⟩
  rintro ⟨s, v⟩ ⟨t, w⟩ (e : β s v = β t w)
  obtain rfl : s = t := by
    by_contra hst
    exact disjoint_left.1 (hd hst) (hβr s (mem_range_self v)) (e ▸ hβr t (mem_range_self w))
  exact congrArg _ (hβi s e)

omit [T2Space M] in
/-- A smooth ball preserves orientation if it comes in this way from a disc that does. -/
theorem preserves_smooth_ball {o : ManifoldOrientation (𝓡 3) M} {i β : E → M} {h : M ≃ₜ M}
    (hh : IsTopologicallyOrientationPreserving o o h)
    (hi : IsTopologicallyOrientationPreserving (standardOrientation 3) o i)
    (hβ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ β) (hβi : Injective β)
    (hiβ : ∀ v, ‖v‖ ≤ 1 → h (i v) = β v) :
    IsOrientationPreserving (standardOrientation 3) o β := fun v =>
  (isTopologicallyOrientationPreserving_of_at hβ.contMDiff.continuous hβi <|
    ((hh.homeomorph_comp hi).at 0).congr <| eventually_of_mem
      (closedBall_mem_nhds (0 : E) one_pos) fun v hv => hiβ v (mem_closedBall_zero_iff.1 hv)
    ).preservesOrientation ((hβ v).mdifferentiableAt (by simp))
      (bijective_differential (hβ v) (by simp))

end Published2.Links.OrientedSmoothing

end
