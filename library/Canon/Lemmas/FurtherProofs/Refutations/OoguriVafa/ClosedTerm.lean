/-
What an embedded closed curve contributes to a skein-valued count.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Count
import Canon.Lemmas.FurtherProofs.SkeinCount.CurveClass

/-!
# The contribution of a closed curve

## Main result

* `FurtherProofs.OoguriVafa.hasTerm_of_boundary_eq_empty`: an embedded closed curve that is cut
  out transversally with the sign `1`, for a perturbation that is one almost complex structure,
  contributes `z ^ (-χ) a ^ n` times the empty link.
-/

open AlgebraicTopology Set SkeinCount
open Homfly (ClosedLink)
open scoped ContDiff LaurentPolynomial LaurentSeries Manifold

namespace FurtherProofs.OoguriVafa

/-- A closed curve bounds the empty link. -/
theorem isBoundaryLink_of_boundary_eq_empty {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S]
    (hS : (𝓡∂ 2).boundary S = ∅) {Y : Type} {u : S → Y}
    {F : Set ℂ} {i : thickening F → Y} {v : ∀ m : thickening F, TangentSpace (𝓡 3) m} :
    IsBoundaryLink i v u (ClosedLink.empty F) :=
  ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
    fun p hp => absurd (hS ▸ hp) (notMem_empty p), fun j => j.elim0⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {F : Set ℂ} [ConnectedSpace (thickening F)] {i : thickening F → X}
  {p₀ : Manifold.OrientedFrameBundle (thickeningOrientation F)} {𝔰 : Manifold.SpinStructureB _ p₀}

omit [FiniteDimensional ℝ E] in
/-- The differential of a holomorphic curve is complex linear. -/
theorem curveDeriv_turn_of_isHolomorphic (hJ : IsAlmostComplexStructure J) {L : Set X}
    {u : BareMap L} (hu : u.IsHolomorphic fun _ => J) (p : u.carrier)
    (v : EuclideanSpace ℝ (Fin 2)) : curveDeriv (E := E) u.toFun p (turn v) =
      structureAt J (u.toFun p) (curveDeriv u.toFun p v) := by
  have h0 : curveDeriv (E := E) u.toFun p (EuclideanSpace.single 0 1) =
      structureAt J (u.toFun p) (curveDeriv u.toFun p (EuclideanSpace.single 1 1)) := hu.2 p
  have h1 : structureAt J (u.toFun p) (curveDeriv u.toFun p (EuclideanSpace.single 0 1)) =
      -curveDeriv u.toFun p (EuclideanSpace.single 1 1) := by
    rw [h0]
    exact DFunLike.congr_fun (hJ.comp_self (u.toFun p)) _
  have hv : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
    ext k
    fin_cases k <;> simp
  have ht : turn v = v 1 • EuclideanSpace.single 0 1 - v 0 • EuclideanSpace.single 1 1 := by
    simp [turn]
  rw [ht, map_sub, map_smul, map_smul, h0]
  conv_rhs => rw [hv, map_add, map_smul, map_smul, map_add, map_smul, map_smul, h1]
  module

/-- **The contribution of a closed curve** that is embedded and cut out transversally with the sign
`1`: a monomial times the empty link. -/
theorem hasTerm_of_boundary_eq_empty (B : Brane J i 𝔰) (hJ : IsAlmostComplexStructure J)
    {σ : SymplecticForm 𝓘(ℝ, E) X} {Λ : Perturbation σ J (range i)}
    {J' : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hΛ : ∀ u k p, Λ.branch u k p = J') {u : BareMap (range i)}
    (hS : (𝓡∂ 2).boundary u.carrier = ∅) (hu : u.IsHolomorphic fun _ => J')
    (hinj : Function.Injective u.toFun) (ht : B.chain.IsTransverse u.toFun)
    (hs : HasSign J' u.toFun i 𝔰 1) :
    HasTerm B Λ u hJ (HahnSeries.single (-eulerCharacteristic u.carrier)
      (LaurentPolynomial.T (B.chain.linkingNumber hJ u.toFun) : ℚ[T;T⁻¹]) •
        linkClass (ClosedLink.empty F)) := by
  have hk : ∀ k, u.IsHolomorphic (Λ.branch u k) := fun k => by
    rw [show Λ.branch u k = fun _ => J' from funext (hΛ u k)]
    exact hu
  have hN : (Λ.number : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Λ.number_pos.ne'
  obtain ⟨A, hA, -⟩ := existsUnique_hasClass u.continuous_toFun u.mapsTo_boundary
  refine ⟨⟨A, ⟨⟨0, Λ.number_pos⟩, hk _⟩, hA⟩, hinj, ht, 1, _, ⟨⟨⟨0, Λ.number_pos⟩, hk _⟩,
    fun _ => J', 1, fun k _ => ⟨fun p x _ => by rw [hΛ], hs⟩,
    ⟨univ, fun _ _ _ => .of_forall fun _ _ => trivial, trivial, fun v _ =>
      ⟨1, fun k _ p x _ => by rw [hΛ]⟩⟩, ?_⟩,
    isBoundaryLink_of_boundary_eq_empty hS, ?_⟩
  · simp [hk, finsum_eq_sum_of_fintype, hN]
  · rw [map_one, one_mul]

end FurtherProofs.OoguriVafa

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
