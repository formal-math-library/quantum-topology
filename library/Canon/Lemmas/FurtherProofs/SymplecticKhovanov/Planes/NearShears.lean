/-
Structures on a product with planes that are sheared near the origins of the planes.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.ShearValues
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Stock
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.FibredSpan

/-!
# Shears near the origins of planes

A structure on the product with planes may be sheared in the direction of a plane only near the
origin of this plane.  These structures are a stock of paths and a Baire space, and the shears in
the direction of one plane complete the range of the linearised equation at a disc that moves in
this plane near its origin.

## Main definitions

* `SymplecticKhovanov.IsNearSheared J O A`: the structures.
* `SymplecticKhovanov.IsNearShear J O Z`: their shears.

## Main results

* `SymplecticKhovanov.isPathStock_nearSheared`: the structures are a stock of paths.
* `SymplecticKhovanov.hasSpanningDirections_of_nearShears`: the shears complete the range.
-/

open Set Metric HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis SeidelSmith
open FloerAnalysis.Orientation (IsTamedPath)
open FloerAnalysis.GLUB (flatPath flatDeriv)
open FloerAnalysis.PathSpace (smoothPaths)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace SymplecticKhovanov

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M]

/-- The sheared structures that act as multiplication by `i` on the vectors with no component in
the planes near their origins. -/
structure IsNearSheared (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M) (O : Set (M × (Fin N → ℂ)))
    (A : EndomorphismPath 𝓘(ℝ, Fin (d + N) → ℂ) (M × (Fin N → ℂ))) : Prop
    extends IsSheared (fun _ => J) O A where
  apply_far : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p v, (∀ k, ‖p.2 k‖ < 1 / 2 → v k = 0) →
    flatPath A s p (joinEquiv d N (0, v)) = joinEquiv d N (0, Complex.I • v)

/-- The shears that vanish on the vectors with no component in the planes near their origins. -/
structure IsNearShear (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M) (O : Set (M × (Fin N → ℂ)))
    (Z : EndomorphismPath 𝓘(ℝ, Fin (d + N) → ℂ) (M × (Fin N → ℂ))) : Prop
    extends IsShear (fun _ => J) O Z where
  apply_far : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p v, (∀ k, ‖p.2 k‖ < 1 / 2 → v k = 0) →
    flatPath Z s p (joinEquiv d N (0, v)) = 0

variable {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {O : Set (M × (Fin N → ℂ))}

/-- These structures are the smooth paths with values in closed sets. -/
theorem setOf_isNearSheared : {A | IsNearSheared (N := N) J O A} =
    smoothPaths (Fin (d + N) → ℂ) fun s p => shearedValues (fun _ => J) O s p ∩
      {L | ∀ v, (∀ k, ‖p.2 k‖ < 1 / 2 → v k = 0) →
        L (joinEquiv d N (0, v)) = joinEquiv d N (0, Complex.I • v)} := by
  refine Set.ext fun A => ⟨fun hA => ?_, fun hA => ?_⟩
  · obtain ⟨h₁, h₂⟩ := isSheared_iff.1 hA.toIsSheared
    exact ⟨h₁, fun s hs p => ⟨h₂ s hs p, hA.apply_far s hs p⟩⟩
  · exact ⟨isSheared_iff.2 ⟨hA.1, fun s hs p => (hA.2 s hs p).1⟩, fun s hs p => (hA.2 s hs p).2⟩

/-- These structures are a Baire space. -/
theorem baireSpace_nearSheared [LindelofSpace (M × (Fin N → ℂ))] :
    BaireSpace {A | IsNearSheared (N := N) J O A} := by
  rw [setOf_isNearSheared]
  refine PathSpace.baireSpace_smoothPaths_of_lindelof fun s _ p =>
    (isClosed_shearedValues s p).inter ?_
  simp only [ofPred_forall]
  exact isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const

/-- These structures are first countable. -/
theorem firstCountableTopology_nearSheared [LindelofSpace (M × (Fin N → ℂ))] :
    FirstCountableTopology {A | IsNearSheared (N := N) J O A} := by
  rw [setOf_isNearSheared]
  exact firstCountableTopology_smoothPaths

/-- The product with the planes is one of these structures. -/
theorem isNearSheared_shearedPath (h : IsAlmostComplexPath 𝓘(ℝ, Fin (d + N) → ℂ)
    (shearedPath (n := N) fun _ : Fin N → ℂ => J)) :
    IsNearSheared J O (shearedPath (n := N) fun _ : Fin N → ℂ => J) where
  toIsSheared := isSheared_shearedPath h
  apply_far s _ p v _ := (shearedMap_joinEquiv (J s p.1) 0 0 v).trans <| by
    rw [zero_apply, add_zero]
    exact congrArg (fun a => joinEquiv d N (a, Complex.I • v)) (map_zero (flatPath J s p.1))

/-- **These structures are a stock of paths.** -/
theorem isPathStock_nearSheared {L₀ L₁ : Set (M × (Fin N → ℂ))}
    (hA : ∀ A, IsNearSheared J O A → IsTamedPath L₀ L₁ A) :
    IsPathStock L₀ L₁ {A | IsNearSheared J O A} fun Z : {Z // IsNearShear J O Z} => fun _ => Z.1 :=
  isPathStock_of_shearSum_mem hA (fun Z => Z.2.contDiffOn) fun A hA m Z a =>
    ⟨hA.add_shears (fun i => (Z i).2.toIsShear) a, fun s hs p v hv => by
      have h : ∀ (X : (Fin (d + N) → ℂ) →L[ℝ] (Fin (d + N) → ℂ))
          (Y : Fin m → (Fin (d + N) → ℂ) →L[ℝ] (Fin (d + N) → ℂ)) (w : Fin (d + N) → ℂ),
          (∀ i, Y i w = 0) → (X + ∑ i, a i • Y i) w = X w := fun X Y w h => by simp [h]
      exact (h _ _ _ fun i => (Z i).2.apply_far s hs p v hv).trans (hA.apply_far s hs p v hv)⟩

variable [T2Space M] {L₀ L₁ : Set (M × (Fin N → ℂ))}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + N) → ℂ) (M × (Fin N → ℂ))} {x y : M × (Fin N → ℂ)}
  {u : C(closedBall (0 : ℂ) 1, M × (Fin N → ℂ))} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Shears in the direction of one plane complete the range** of the linearised equation at a disc
that moves in this plane near its origin, if its equation in the planes has dense range. -/
theorem hasSpanningDirections_of_nearShears
    (hT : IsStraightPair (d := d + N) L₀ L₁) (hA : IsTamedPath L₀ L₁ A)
    (hfred : HasFredholmDiscs p L₀ L₁ A) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hu : IsDiscBetween L₀ L₁ A x y u)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin (d + N) → ℂ) (shearedPath fun _ : Fin N → ℂ => J))
    (hO : IsOpen O) {m : ℕ}
    (hfib : ∀ r : StripRep (d + N) (M × (Fin N → ℂ)),
      r.IsOver (Quot.mk _ ⟨u, hu.isWhitneyDisk⟩ : WhitneyClass L₀ L₁ x y) →
      (∀ q ∈ strip, r.map q = diskExtension u (HeegaardFloer.stripPoint q)) →
      r.IsLinearization A → ∃ (Q : ℝ × ℝ → (Fin (d + N) → ℂ) →L[ℝ] (Fin m → ℂ))
        (E : ℝ × ℝ → (Fin m → ℂ) →L[ℝ] (Fin (d + N) → ℂ)), IsFibred p (r.operator A) Q E ∧
          ∀ q ∈ strip, ∀ v, Q q v = 0 ↔ ((joinEquiv d N).symm (r.frame q v)).2 = 0)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hUne : U.Nonempty) (hUs : U ⊆ openStrip)
    (hinj : ∀ z ∈ U, stripForm u z ≠ x ∧ stripForm u z ≠ y ∧
      ∀ t, stripForm u (z.1, t) = stripForm u z → t = z.2) {k : Fin N}
    (hUO : ∀ z ∈ U, (stripForm u z ∈ O ∧ ‖(stripForm u z).2 k‖ < 1 / 2) ∧
      ((joinEquiv d N).symm (flatDeriv (stripForm u) z (0, 1))).2 k ≠ 0) :
    HasSpanningDirections p L₀ L₁ (fun Z : {Z // IsNearShear J O Z} => fun _ => Z.1) A x y u := by
  have hO' : IsOpen (O ∩ {p | ‖p.2 k‖ < 1 / 2}) := hO.inter (isOpen_lt (by fun_prop) (by fun_prop))
  refine hT.hasSpanningDirections_of_isFibred hA hfred hp hp' hu
    (V := fun _ => {v | ((joinEquiv d N).symm v).2 = 0}) hfib hU hUne hUs hinj fun z hz w hw => ?_
  obtain ⟨Z₀, hc, hver, hZ, r, hr, hcut⟩ := exists_shear_eq_of_apply_ne_zero hJ hO' (hUs hz).1
    (hUO z hz).1 (hUO z hz).2 ((joinEquiv d N).symm w).1
  have hw' : w = joinEquiv d N (((joinEquiv d N).symm w).1, 0) :=
    (joinEquiv d N).symm_apply_eq.1 (Prod.ext rfl hw)
  refine ⟨Z₀, hc, hver, hZ.trans hw'.symm, r, hr, fun f hf => ?_⟩
  obtain ⟨Z, h₁, h₂, h₃⟩ := hcut f hf
  refine ⟨⟨Z, ⟨h₁.1, h₁.2, fun s hs q hq => h₁.3 s hs q fun h => hq h.1⟩,
    fun s hs q v hv => ?_⟩, h₂⟩
  by_cases hq : ‖q.2 k‖ < 1 / 2
  · exact h₃ s q v (hv k hq)
  · rw [h₁.3 s hs q fun h => hq h.2, zero_apply]

end SymplecticKhovanov
