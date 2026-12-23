/-
A solution of a perturbation has at most one contribution to the skein-valued count.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Count
import Canon.Lemmas.BareCurves.BorderedCurve
import Canon.Lemmas.BareCurves.Linear.CurveSign
import Canon.Lemmas.BareCurves.Linear.SpinTest
import Canon.Lemmas.BareCurves.Value.SignLocal
import Canon.Lemmas.BareCurves.Value.SplitValue
import Canon.Lemmas.FurtherProofs.OoguriVafa.Reparametrise
import Canon.Lemmas.FurtherProofs.SkeinCount.BoundaryLink
import Canon.Lemmas.SkeinCount.ImmersedCurve

/-!
# Contributions are unique

## Main results

* `SkeinCount.HasWeight.unique`: a curve has at most one weight.
* `SkeinCount.HasTerm.unique`: it has at most one contribution to the count.
* `SkeinCount.sum_eq_of_isListOf`: the sum of the contributions does not depend on the list.
-/

open AlgebraicTopology BareCurves Filter Manifold Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace SkeinCount

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {σ : SymplecticForm 𝓘(ℝ, E) X}
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {F : Set ℂ} [ConnectedSpace (thickening F)] {i : thickening F → X}
  {p₀ : Manifold.OrientedFrameBundle (thickeningOrientation F)} {𝔰 : Manifold.SpinStructureB _ p₀}
  {B : Brane J i 𝔰} {hJ : IsAlmostComplexStructure J}

/-- **The weight is unique.** -/
theorem HasWeight.unique {Λ : Perturbation σ J (range i)} {u : BareMap (range i)} {w w' : ℚ}
    (h : HasWeight 𝔰 Λ u w) (h' : HasWeight 𝔰 Λ u w') : w = w' := by
  obtain ⟨⟨_, hn⟩, J₁, ε₁, h1, -, rfl⟩ := h
  obtain ⟨-, J₂, ε₂, h2, -, rfl⟩ := h'
  have hsign (k) (hk : u.IsHolomorphic (Λ.branch u k)) : ε₁ k = ε₂ k := by
    have hJ : ∀ᶠ x in 𝓝ˢ (range u.toFun), J₁ k x = J₂ k x := by
      have := ChartedSpace.locallyConnectedSpace E X
      refine eventually_nhdsSet_iff_forall.2 ?_
      rintro _ ⟨p, rfl⟩
      filter_upwards [isOpen_connectedComponent.mem_nhds mem_connectedComponent] with x hx
      rw [← (h1 k hk).1 p x hx, ← (h2 k hk).1 p x hx]
    obtain ⟨-, hJ₁, ⟨η, hη, hi⟩, -, hs, I, -, -, -, hI, -⟩ := (h1 k hk).2
    have hol : u.IsHolomorphic fun _ => J₁ k := ⟨hn.1, fun p => by
      have h := hs p (EuclideanSpace.single 1 1)
      rwa [show turn (EuclideanSpace.single 1 1) = EuclideanSpace.single 0 1 by simp [turn]] at h⟩
    obtain ⟨-, -, -, hs₁⟩ := (hasSign_iff_hasSignFor _ _ _ _ _).1 (h1 k hk).2
    obtain ⟨-, -, -, hs₂⟩ := (hasSign_iff_hasSignFor _ _ _ _ _).1 (h2 k hk).2
    exact eq_of_hasSignFor (isBorderedCurve_of_isHolomorphic hi hJ₁ hη hol
      (Supplements.injective_curveDeriv hn.1 hs hI)) (isSpinTest_spinStructure 𝔰) hs₁
        (hs₂.congr hJ)
  congr 2
  exact finsum_congr fun k => finsum_congr fun hk => by rw [hsign k hk]

/-- **The contribution is unique.** -/
theorem HasTerm.unique {Λ : Perturbation σ J (range i)} {u : BareMap (range i)}
    {y y' : CountSkein F} (h : HasTerm B Λ u hJ y) (h' : HasTerm B Λ u hJ y') : y = y' := by
  obtain ⟨-, -, -, w, D, hw, hD, rfl⟩ := h
  obtain ⟨-, -, -, w', D', hw', hD', rfl⟩ := h'
  obtain ⟨η, hη, hi⟩ := B.chain.isFourChain.exists_isLagrangianEmbedding
  have h1 : linkClass D = linkClass D' := hD.mk_eq
    (hi.1.contMDiff.mdifferentiable (by simp)) hi.1.isEmbedding.injective hi.1.injective_mfderiv
      (hw.1.choose_spec.1.mdifferentiable (by simp)) hD' _ _ _
  rw [hw.unique hw', h1]

variable {Λ : Perturbation σ J (range i)} {S : Set (BareMap (range i))} {m : ℕ}
  {u : Fin m → BareMap (range i)} {y : Fin m → CountSkein F}

/-- **The sum of the contributions** does not depend on the list of the curves. -/
theorem sum_eq_of_isListOf (hu : IsListOf S u) (hy : ∀ k, HasTerm B Λ (u k) hJ (y k)) {m' : ℕ}
    {u' : Fin m' → BareMap (range i)} (hu' : IsListOf S u') {y' : Fin m' → CountSkein F}
    (hy' : ∀ k, HasTerm B Λ (u' k) hJ (y' k)) : ∑ k, y k = ∑ k, y' k := by
  choose e he using fun k => (hu'.2 (u k) (hu.1 k)).exists
  choose e' he' using fun k => (hu.2 (u' k) (hu'.1 k)).exists
  exact Fintype.sum_equiv ⟨e, e', fun k => (hu.2 (u k) (hu.1 k)).unique ((he k).trans (he' _))
    ((he k).trans (he k).symm), fun k => (hu'.2 (u' k) (hu'.1 k)).unique ((he' k).trans (he _))
      ((he' k).trans (he' k).symm)⟩ _ _ fun k => (hy k).unique ((hy' (e k)).of_isIsomorphic (he k))

/-- **A list of copies of one curve** contributes what this curve contributes. -/
theorem HasTerm.sum_eq {v : BareMap (range i)} {x : CountSkein F} (hx : HasTerm B Λ v hJ x)
    (hu : IsListOf S u) (hy : ∀ k, HasTerm B Λ (u k) hJ (y k)) (hv : v ∈ S)
    (hS : ∀ u ∈ S, u.IsIsomorphic v) : ∑ k, y k = x :=
  (sum_eq_of_isListOf hu hy (u' := fun _ : Fin 1 => v) ⟨fun _ => hv, fun w hw =>
    ⟨0, hS w hw, fun k _ => Subsingleton.elim k 0⟩⟩ fun _ => hx).trans (by simp)

end SkeinCount
