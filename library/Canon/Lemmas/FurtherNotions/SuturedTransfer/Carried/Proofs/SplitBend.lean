/-
The split stabilisation of a bend keeps the domains of maps to the circle.
-/
import Canon.Lemmas.FloerTheory.SuturedRefined.Stabilisation.Proofs.SplitBend
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Duality.MapDomain
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Duality.Stabilisation

/-!
# Bends as split stabilisations that keep the domains

A bend of the lower side of a balanced diagram is, up to isotopies and diffeomorphisms, a split
stabilisation that leaves the surface in place outside a ball.  So the crossings of a generator with
the new one have the class of the old crossings, and a map to the circle has the same domain on the
common part of the surfaces.

## Main results

* `FurtherNotions.SuturedTransfer.exists_splitBend`: the split stabilisation of a bend.
-/

open Set Metric Filter Function Canon Canon.BirthModel
open scoped Manifold ContDiff Topology
open Sutured Sutured.Moves Sutured.EndFlow FarFloer.Sutured
open Manifold3 (circleSet)

noncomputable section

namespace FurtherNotions.SuturedTransfer

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- A map to the circle has the same domain on the common part of the surfaces. -/
def KeepsDomains {D D' : BalancedDiagram γ} (e : OpenPartialHomeomorph D.Surface D'.Surface) :
    Prop :=
  ∀ (η : C(OnePoint ((𝓡∂ 3).interior M), Circle)) (F : D.Surface → ℤ) (F' : D'.Surface → ℤ),
    IsMapDomain D η F → IsMapDomain D' η F' → ∀ x ∈ e.source,
      e x ∉ circleSet D'.lower ∪ circleSet D'.upper → F' (e x) = F x

/-- **Domains outside a replaced disc.**  If a disc of the surface is replaced inside a ball that
misses the old circles, a map to the circle has the same domain at the common points. -/
theorem IsMapDomain.eq_of_isDiscReplacement {D D' : BalancedDiagram γ}
    {η : C(OnePoint ((𝓡∂ 3).interior M), Circle)} {F : D.Surface → ℤ} {F' : D'.Surface → ℤ}
    (hF : IsMapDomain D η F) (hF' : IsMapDomain D' η F') {B : Set M}
    (hB : BalancedDiagram.IsInteriorBall B)
    (hd : BalancedDiagram.IsDiscReplacement (range D.inclusion) (range D'.inclusion) B)
    (hl : ∀ i, Disjoint (range (D.lowerInM i)) B ∧
      ∃ k, range (D'.lowerInM k) = range (D.lowerInM i))
    (hu : ∀ i, Disjoint (range (D.upperInM i)) B ∧
      ∃ k, range (D'.upperInM k) = range (D.upperInM i))
    {x : D.Surface} {y : D'.Surface} (hy : y ∉ circleSet D'.lower ∪ circleSet D'.upper)
    (hxy : D'.inclusion y = D.inclusion x) : F' y = F x := by
  obtain ⟨θ, h1, hθ, hF⟩ := hF
  obtain ⟨θ', h1', hθ', hF'⟩ := hF'
  obtain rfl : θ = θ' := by
    ext1 q
    by_cases hq : q ∈ (𝓡∂ 3).interior M
    · exact (hθ ⟨q, hq⟩).trans (hθ' ⟨q, hq⟩).symm
    · rw [← mem_compl_iff, ModelWithCorners.compl_interior] at hq
      rw [h1 q hq, h1' q hq]
  have himg : ∀ {A : BalancedDiagram γ} {n : ℕ} (a : Fin n → Circle → A.Surface),
      A.inclusion '' circleSet a = ⋃ i, range (A.inclusion ∘ a i) := fun {A n} a => by
    simp only [circleSet, image_iUnion, range_comp]
  refine hF.eq_of_isDiscReplacement hF' hB hd ?_ ?_ ?_ ?_ hy (Or.inl hxy)
  · rw [himg]
    exact disjoint_iUnion_left.2 fun i => (hl i).1
  · rw [himg]
    exact disjoint_iUnion_left.2 fun i => (hu i).1
  · rw [himg, himg]
    exact iUnion_subset fun i =>
      let ⟨k, hk⟩ := (hl i).2
      hk.symm.subset.trans (subset_iUnion (fun k => range (D'.lowerInM k)) k)
  · rw [himg, himg]
    exact iUnion_subset fun i =>
      let ⟨k, hk⟩ := (hu i).2
      hk.symm.subset.trans (subset_iUnion (fun k => range (D'.upperInM k)) k)

variable {P : Type} [TopologicalSpace P]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P] {ι : P → M}

/-- **The split stabilisation of a bend.**  After an isotopy and a diffeomorphism, a bend of the
lower side of an admissible diagram is, up to a further diffeomorphism, a split stabilisation in
which the crossings of a generator with the new one have the class of the old crossings. -/
theorem exists_splitBend (hι : IsInteriorModel (n := 3) ι) (X : BalancedDiagram γ)
    (hX : X.IsAdmissible)
    (hR : ∀ E E' : BalancedDiagram γ, E.SameCurves E' → ∀ (Q : Set M) (s : γ.Spinc),
      E.HasClassAt Q s → E'.HasClassAt Q s)
    {V : Set P} (h : Bridge.Stable.IsBend (lowerSide ι X.height) V) :
    ∃ (E D₁ D₂ D₂' : BalancedDiagram γ) (e : OpenPartialHomeomorph D₁.Surface D₂'.Surface)
      (W : Set D₂'.Surface) (σ τ : Option (Fin D₁.size) ≃ Fin D₂'.size) (c : D₂'.Surface),
      E.IsAdmissible ∧ X.IsIsotopy E ∧ E.AreDiffeomorphic D₁ ∧ D₁.IsAdmissible ∧
      D₂.IsAdmissible ∧ lowerSide ι D₂.height = V ∧ D₂.AreDiffeomorphic D₂' ∧ D₂'.IsAdmissible ∧
      IsSplitStabilisation D₁ D₂' e W σ τ c ∧ IsCompact (closure W) ∧ KeepsDomains e ∧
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
    fun η F F' hF hF' x hx hxc => ?_, fun p s hs => ?_⟩
  · exact hF.eq_of_isDiscReplacement hF' hB hd' (fun i => ⟨(hold' i).1, _, (hold' i).2.2.1⟩)
      (fun i => ⟨(hold' i).2.1, _, (hold' i).2.2.2⟩) hxc (heι x hx)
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

end FurtherNotions.SuturedTransfer

end
