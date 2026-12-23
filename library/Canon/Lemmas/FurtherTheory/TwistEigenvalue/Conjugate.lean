/-
Restricting a diffeomorphism to a bordism which is part of a manifold.
-/
import Canon.Lemmas.Bordism.LevelCut
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft

/-!
# Restricting a diffeomorphism to a part of a manifold

Let a bordism `W` be part of a manifold `X`, by an injective map `j` which is a local
diffeomorphism off the outgoing boundary of `W`.  A self-map `Φ` of `X` which carries this part to
itself and is the product of a diffeomorphism `f` of the boundary with the identity on its collar
gives a diffeomorphism of `W`.

## Main results

* `FurtherTheory.TwistEigenvalue.exists_diffeomorph_comp_eq`.
-/

open scoped Manifold ContDiff Topology
open BordismB Set Function

noncomputable section

namespace FurtherTheory.TwistEigenvalue

/-- A self-map `Φ` of a manifold which carries the bordism `W` in it to itself is a diffeomorphism
of `W`, when `Φ` is `f` times the identity on the collar of the outgoing boundary. -/
theorem exists_diffeomorph_comp_eq {m : ℕ} {A S : ClosedOrientedManifold m}
    {W : BordismB A S} {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [T2Space X]
    [ChartedSpace H X] [IsManifold I ∞ X] [IsManifold I 1 X] {oX : Manifold.Orientation I X}
    {j : W.carrier → X} (hjc : Continuous j) (hji : Injective j)
    (hj : ∀ w, w ∉ W.outCollar '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt (𝓡∂ (m + 1)) I ∞ j w ∧ W.orientation.PreservesAt oX j w)
    {Φ : X → X} (hΦ : ∀ w, w ∉ W.outCollar '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt I I ∞ Φ (j w) ∧ oX.PreservesAt oX Φ (j w))
    (hbij : BijOn Φ (range j) (range j)) {f : S.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ S.carrier}
    (hf : ∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × S.carrier, q.1.1 0 < ε →
      Φ (j (W.outCollar q)) = j (W.outCollar (q.1, f q.2))) :
    ∃ φ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W.carrier,
      W.orientation.Preserves W.orientation φ ∧ (∀ w, j (φ w) = Φ (j w)) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × S.carrier, q.1.1 0 < ε →
        φ (W.outCollar q) = W.outCollar (q.1, f q.2) := by
  choose φ hφ using fun w => hbij.mapsTo (mem_range_self w)
  obtain ⟨ε, hε, hf⟩ := hf
  have hcol : ∀ q : EuclideanHalfSpace 1 × S.carrier, q.1.1 0 < ε →
      φ (W.outCollar q) = W.outCollar (q.1, f q.2) := fun q hq =>
    hji ((hφ _).trans (hf q hq))
  have hinj : Injective φ := fun w w' h => hji (hbij.injOn (mem_range_self _) (mem_range_self _)
    ((hφ w).symm.trans ((congrArg j h).trans (hφ w'))))
  have hsurj : Surjective φ := fun w => by
    obtain ⟨_, ⟨w', rfl⟩, h⟩ := hbij.surjOn (mem_range_self w)
    exact ⟨w', hji ((hφ w').trans h)⟩
  have hemb : Topology.IsInducing j := (hjc.isClosedEmbedding hji).isInducing
  -- off the boundary
  have hoff : ∀ w, w ∉ W.outCollar '' {p | p.1.1 0 = 0} →
      φ w ∉ W.outCollar '' {p | p.1.1 0 = 0} := by
    rintro w hw ⟨⟨t, y⟩, ht, h⟩
    refine hw ⟨(t, f.symm y), ht, hinj ?_⟩
    rw [hcol _ ((show t.1 0 = 0 from ht).trans_lt hε), ← h]
    simp
  have hcomp : j ∘ φ = Φ ∘ j := funext hφ
  have hloc₁ : ∀ w, w ∉ W.outCollar '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ φ w := fun w hw => by
    have h := (hj w hw).1.comp _ _ (hΦ w hw).1
    refine IsLocalDiffeomorphAt.of_comp_left ?_ (hj _ (hoff w hw)).1 (hcomp ▸ h)
    rw [hemb.continuousAt_iff, hcomp]
    exact h.contMDiffAt.continuousAt
  have hloc : IsLocalDiffeomorph (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ φ := fun w => by
    by_cases hw : w ∈ W.outCollar '' {p | p.1.1 0 = 0}
    · obtain ⟨q, hq, rfl⟩ := hw
      have hs : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m)) ∞
          (Prod.map id f : EuclideanHalfSpace 1 × S.carrier → _) :=
        ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).prodCongr f).isLocalDiffeomorph
      refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (W.isLocalDiffeomorph_outCollar q)
        ((hs q).comp _ _ (W.isLocalDiffeomorph_outCollar _)) ?_
      have hc : Continuous fun q : EuclideanHalfSpace 1 × S.carrier => q.1.1 0 := by fun_prop
      filter_upwards [hc.continuousAt.eventually_lt (continuousAt_const (y := ε))
        (by rw [show q.1.1 0 = 0 from hq]; exact hε)] with u hu
      exact hcol u hu
    · exact hloc₁ w hw
  have ho : W.orientation.Preserves W.orientation φ := by
    refine preserves_of_interior hloc.contMDiff
      (fun w => ((hloc w).mfderivToContinuousLinearEquiv (by simp)).injective) fun w hw => ?_
    have hw' : w ∉ W.outCollar '' {p | p.1.1 0 = 0} := fun h =>
      (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint w).1 hw
        (W.boundary_eq ▸ Or.inr h : w ∈ (𝓡∂ (m + 1)).boundary W.carrier)
    refine Manifold.Orientation.PreservesAt.of_comp_left (hj _ (hoff w hw')).2 ?_
      ((hj _ (hoff w hw')).1.mdifferentiableAt (by simp)) ((hloc w).mdifferentiableAt (by simp))
    rw [hcomp]
    exact (hΦ w hw').2.comp (hj w hw').2 ((hΦ w hw').1.mdifferentiableAt (by simp))
      ((hj w hw').1.mdifferentiableAt (by simp))
  exact ⟨hloc.diffeomorphOfBijective ⟨hinj, hsurj⟩, ho, hφ, ε, hε, hcol⟩

end FurtherTheory.TwistEigenvalue
