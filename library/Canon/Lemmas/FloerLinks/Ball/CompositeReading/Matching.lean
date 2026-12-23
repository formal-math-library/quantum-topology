/-
Product coordinates of two morphisms that agree at the middle sphere.
-/
import Canon.Lemmas.FloerLinks.Ball.CompositeSurface
import Canon.Lemmas.FloerLinks.BallCoordinates.AnnulusChart
import Canon.Lemmas.FloerLinks.BallCoordinates.BottomBoundary
import Canon.Lemmas.Manifold.ImmersionFactor
import Canon.Lemmas.Manifold.OrientedBoundaryPreserves
import Canon.Lemmas.Manifold.OutwardMap
import Canon.Lemmas.Manifold.Orientation.PreservesId

/-!
# Matched coordinates

Two oriented boundary parametrisations of a linked ball differ by a positive diffeomorphism of
the sphere.  So for morphisms in succession, product coordinates of the second can be turned to
start at the points where given ones of the first end.

## Main results

* `FloerLinks.Ball.exists_preserves_comp_eq`: two parametrisations of one boundary.
* `FloerLinks.Ball.exists_matched_chart`: the matched coordinates.
-/

open FoamCat Knot Set Filter Metric Module Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerLinks.Ball

open LinkedBall

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {W : BallLink}

/-- **Two parametrisations of one boundary** differ by a positive diffeomorphism of the sphere. -/
theorem exists_preserves_comp_eq {j j' : sphere (0 : E4) 1 → W.space}
    (hjs : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ j)
    (hj : (Manifold.sphereOrientation 3).IsBoundary j W.orientation)
    (hjs' : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ j')
    (hj' : (Manifold.sphereOrientation 3).IsBoundary j' W.orientation) :
    ∃ k : sphere (0 : E4) 1 → sphere (0 : E4) 1, ContMDiff (𝓡 3) (𝓡 3) ∞ k ∧ Bijective k ∧
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) k ∧ j ∘ k = j' := by
  obtain ⟨κ⟩ := nonempty_unitCoordinates W
  have hmem : ∀ p, j' p ∈ range j := fun p => by
    rw [hj.2.2.1, ← hj'.2.2.1]
    exact mem_range_self p
  choose k hk using hmem
  have hcomm : j ∘ k = j' := funext hk
  have : CompactSpace (sphere (0 : E4) 1) := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have hks : ContMDiff (𝓡 3) (𝓡 3) ∞ k :=
    Manifold.contMDiff_of_comp_eq_of_injective_mfderiv (κ.contMDiff.comp hjs)
      (κ.injective.comp hj.2.1.injective)
      (fun p v w h => hj.2.2.2.1 p ((κ.bijective_mfderiv _).1 (by
        have hd := mfderiv_comp p ((κ.contMDiff _).mdifferentiableAt (by simp))
          ((hjs p).mdifferentiableAt (by simp))
        rw [hd] at h
        exact h)))
      (g := κ.toFun ∘ j') (κ.contMDiff.comp hjs') fun p => congrArg κ.toFun (hk p)
  refine ⟨k, hks, ⟨fun p q h => hj'.2.1.injective (by rw [← hk, h, hk]), fun p => ?_⟩, ?_, hcomm⟩
  · obtain ⟨q, hq⟩ : j p ∈ range j' := by
      rw [hj'.2.2.1, ← hj.2.2.1]
      exact mem_range_self p
    exact ⟨q, hj.2.1.injective ((hk q).trans hq)⟩
  · exact Manifold.Orientation.IsBoundary.preserves_of_comp (f := id) hj' hj
      (fun x => mdifferentiableAt_id) (fun x => W.orientation.preservesAt_id x)
      (hks.mdifferentiable (by simp)) hcomm.symm

/-- Product coordinates may be turned by a positive diffeomorphism of the sphere. -/
theorem isAnnulusChart_comp_prodMap {X Y : BallLink} {f : BallCobordism X Y}
    {Θ : sphere (0 : E4) 1 × ℝ → Y.space} (hΘ : f.IsAnnulusChart Θ)
    {k : sphere (0 : E4) 1 → sphere (0 : E4) 1} (hks : ContMDiff (𝓡 3) (𝓡 3) ∞ k)
    (hkb : Bijective k)
    (hkp : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) k) :
    f.IsAnnulusChart (Θ ∘ Prod.map k id) := by
  obtain ⟨hsmooth, hinj, hd, himg, htopb, hbot, ε, hε, hprod⟩ := hΘ
  set m : sphere (0 : E4) 1 × ℝ → sphere (0 : E4) 1 × ℝ := Prod.map k id with hm
  have hmD : ∀ A : Set ℝ, m '' (univ ×ˢ A) = univ ×ˢ A := fun A => by
    rw [hm, prodMap_image_prod, image_univ, hkb.2.range_eq, image_id]
  have hmaps : ∀ q ∈ (univ : Set (sphere (0 : E4) 1)) ×ˢ Icc (0 : ℝ) 1,
      m q ∈ (univ : Set (sphere (0 : E4) 1)) ×ˢ Icc (0 : ℝ) 1 := fun q hq => ⟨mem_univ _, hq.2⟩
  refine ⟨hsmooth.comp (hks.prodMap contMDiff_id).contMDiffOn hmaps,
    hinj.comp (hkb.1.prodMap injective_id).injOn hmaps, fun q hq => ?_, ?_, ?_, ?_, ε, hε,
    fun p t ht => hprod (k p) t ht⟩
  · have hu : UniqueMDiffWithinAt ((𝓡 3).prod 𝓘(ℝ, ℝ))
        ((univ : Set (sphere (0 : E4) 1)) ×ˢ Icc (0 : ℝ) 1) q :=
      (uniqueMDiffOn_univ.prod (uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn) q hq
    have hk' : HasMFDerivAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) ((𝓡 3).prod 𝓘(ℝ, ℝ)) m q
        ((mfderiv (𝓡 3) (𝓡 3) k q.1).prodMap (ContinuousLinearMap.id ℝ ℝ)) :=
      mfderiv_id (I := 𝓘(ℝ, ℝ)) (x := q.2) ▸
        (hks.mdifferentiableAt (x := q.1) (by simp)).hasMFDerivAt.prodMap (hasMFDerivAt_id q.2)
    have h := (((hsmooth (m q) (hmaps q hq)).mdifferentiableWithinAt
      (by simp)).hasMFDerivWithinAt.comp q hk'.hasMFDerivWithinAt hmaps)
    rw [h.mfderivWithin hu]
    refine (hd _ (hmaps q hq)).comp ?_
    obtain ⟨A, hA, -⟩ := hkp q.1
    refine Bijective.prodMap ?_ bijective_id
    have e : ⇑(mfderiv (𝓡 3) (𝓡 3) k q.1) = ⇑A := funext fun v => (hA v).symm
    show Bijective ⇑(mfderiv (𝓡 3) (𝓡 3) k q.1)
    rw [e]
    exact A.bijective
  · rw [image_comp, hmD, himg]
  · have : CompactSpace (sphere (0 : E4) 1) := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
    exact Manifold.Orientation.IsBoundary.comp_of_preserves (φ := k) htopb (hks.of_le (by simp))
      (hks.continuous.isClosedEmbedding hkb.1).isEmbedding hkb.2 hkp
  · rw [image_comp, hmD, hbot]

/-- The outer ends of product coordinates are smooth. -/
theorem contMDiff_top {X Y : BallLink} {f : BallCobordism X Y}
    {Θ : sphere (0 : E4) 1 × ℝ → Y.space} (hΘ : f.IsAnnulusChart Θ) :
    ContMDiff (𝓡 3) (𝓡∂ 4) ∞ fun p => Θ (p, (1 : ℝ)) :=
  hΘ.1.comp_contMDiff (contMDiff_id.prodMk contMDiff_const) fun _ =>
    ⟨mem_univ _, zero_le_one, le_rfl⟩

/-- **Matched coordinates.**  For two morphisms in succession, some product coordinates of the
second begin at the points where given ones of the first end. -/
theorem exists_matched_chart {X Y Z : BallLink} {f : BallCobordism X Y} (g : BallCobordism Y Z)
    {Θ : sphere (0 : E4) 1 × ℝ → Y.space} (hΘ : f.IsAnnulusChart Θ) :
    ∃ Θ' : sphere (0 : E4) 1 × ℝ → Z.space, g.IsAnnulusChart Θ' ∧
      ∀ p, g.embedding (Θ (p, 1)) = Θ' (p, 0) := by
  obtain ⟨Θg, hΘg⟩ := exists_isAnnulusChart g
  obtain ⟨j, hjs, hj, hjb⟩ := exists_isBoundary_bottom hΘg
  obtain ⟨k, hks, hkb, hkp, hcomm⟩ :=
    exists_preserves_comp_eq hjs hjb (contMDiff_top hΘ) hΘ.2.2.2.2.1
  exact ⟨_, isAnnulusChart_comp_prodMap hΘg hks hkb hkp, fun p => congrFun hcomm p ▸ hj (k p)⟩

end FloerLinks.Ball

end
