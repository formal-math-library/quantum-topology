/-
The properties of Hitchin's operators at one marking.
-/
import Canon.Lemmas.FurtherTheory.Faithful.MappingClass.Naturality
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Reduction

/-!
# Hitchin's operators at one marking

The properties of the operators of Hitchin's connection concern one marking and one derivative of
its complex structure at a time.  Where the moduli space is rigid they determine the operator on the
holomorphic sections up to a scalar.

## Main definitions and results

* `LaszloHitchin.IsOperatorAt`: the properties.
* `LaszloHitchin.IsOperatorAt.exists_eq_add_smul`: uniqueness.
* `LaszloHitchin.isOperatorAt_of_hasHeatLaws`: the operators of the heat equation have them.
-/

noncomputable section

open FurtherTheory.Faithful FlatConnection FurtherNotions.ExplicitFormula QuantumRep.SUn
open scoped Manifold ContDiff MatrixGroups

namespace LaszloHitchin

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d}

/-- The operator `U` on the smooth sections of the `k`-th power of the line bundle has the
properties of Hitchin's operator for the complex structure of the marking `h` and the derivative
`J'` of the complex structure. -/
structure IsOperatorAt (Q : QuantumModuli g n d) (k : ℕ+)
    (h : SurfaceGroupExtension g →* SL(2, ℝ)) (hh : IsTeichmullerPoint h)
    (J' : irreducibleModuli g n d →
      EuclideanSpace ℝ (Fin (moduliDim g n)) → EuclideanSpace ℝ (Fin (moduliDim g n)))
    (U : (IrrTotal Q → ℂ) → IrrTotal Q → ℂ) : Prop where
  mem_smoothSections : ∀ s ∈ Q.smoothSections k, U s ∈ Q.smoothSections k
  map_add : ∀ s ∈ Q.smoothSections k, ∀ s' ∈ Q.smoothSections k, U (s + s') = U s + U s'
  map_smul : ∀ a : ℂ, ∀ s ∈ Q.smoothSections k, U (a • s) = a • U s
  solves_locally : HoldsWhereLocally (Q.smoothSections k) (Q.IsHolomorphicAt h hh k) fun s p =>
    SatisfiesDeformationEquation (Q.dproj p) (Q.complexStructure h hh (Q.projIrr p))
      (J' (Q.projIrr p)) (Q.cov k s p) (Q.cov k (U s) p)
  continuous_extension : ∀ s ∈ Q.verlindeFibre k h hh,
    HasContinuousExtension (fun p : IrrTotal Q => p.1) (U s)
  symbol : HasSecondOrderSymbol Q.projIrr Q.IsSmoothFunction (Q.smoothSections k)
    (fun p f X => ∀ Y, Q.curvatureForm (Q.projIrr p) X Y = Q.dFunction f (Q.projIrr p) Y)
    (fun p X => hitchinSymbolValue (Q.curvatureForm (Q.projIrr p))
      (Q.complexStructure h hh (Q.projIrr p)) (J' (Q.projIrr p)) k (Nat.gcd n d.val) X) U
  commutesWithTwists : ∀ (χ : Fin g × Fin 2 → ZMod n) (Ψ : Q.BundleLift (QuantumModuli.IsTwist χ)),
    CommutesWithPullback (Q.smoothSections k) U Ψ.restrict

variable {k : ℕ+} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {hh : IsTeichmullerPoint h}
  {J' : irreducibleModuli g n d →
    EuclideanSpace ℝ (Fin (moduliDim g n)) → EuclideanSpace ℝ (Fin (moduliDim g n))}
  {U U' : (IrrTotal Q → ℂ) → IrrTotal Q → ℂ}

/-- The operators extend to linear operators on all functions. -/
theorem IsOperatorAt.exists_linearMap (hU : IsOperatorAt Q k h hh J' U) :
    ∃ L : (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ), ∀ s ∈ Q.smoothSections k, L s = U s := by
  let f : Q.smoothSections k →ₗ[ℂ] (IrrTotal Q → ℂ) :=
    { toFun := fun s => U s.1
      map_add' := fun s s' => hU.map_add _ s.2 _ s'.2
      map_smul' := fun a s => hU.map_smul a _ s.2 }
  obtain ⟨L, hL⟩ := f.exists_extend
  exact ⟨L, fun s hs => LinearMap.congr_fun hL ⟨s, hs⟩⟩

/-- **Uniqueness**: where the moduli space is rigid two operators with the properties of Hitchin's
operator differ by a scalar on the holomorphic sections. -/
theorem IsOperatorAt.exists_eq_add_smul (hQ : IsRigid Q k) (hU : IsOperatorAt Q k h hh J' U)
    (hU' : IsOperatorAt Q k h hh J' U') :
    ∃ a : ℂ, ∀ s ∈ Q.verlindeFibre k h hh, U' s = U s + a • s := by
  obtain ⟨L, hL⟩ := hU.exists_linearMap
  obtain ⟨L', hL'⟩ := hU'.exists_linearMap
  have hD : ∀ s ∈ Q.smoothSections k, (L' - L) s = U' s - U s := fun s hs => by
    rw [LinearMap.sub_apply, hL s hs, hL' s hs]
  have hhol : ∀ O, IsOpen O → ∀ s ∈ holomorphicOn Q k h hh O,
      (L' - L) s ∈ holomorphicOn Q k h hh O := fun O hO s hs => by
    have h := hU.mem_smoothSections s hs.1
    have h' := hU'.mem_smoothSections s hs.1
    rw [hD s hs.1]
    exact ⟨sub_mem h' h, fun p hp => isHolomorphicAt_sub_of_deformation h' h
      (hU'.solves_locally s hs.1 O hO hs.2 p hp) (hU.solves_locally s hs.1 O hO hs.2 p hp)⟩
  refine (hQ h hh (L' - L) (fun s hs => ?_) hhol (fun χ Ψ s hs => ?_)
    fun s hs f hf p X h0 hX => ?_).imp fun a ha s hs => ?_
  · obtain ⟨F, hF, hFu⟩ := hU'.continuous_extension s hs
    obtain ⟨F', hF', hFu'⟩ := hU.continuous_extension s hs
    have h := hhol Set.univ isOpen_univ s ⟨hs.1, fun p _ => hs.2.1 p⟩
    refine ⟨h.1, fun p => h.2 p trivial, F - F', hF.sub hF', fun p => ?_⟩
    rw [hD s hs.1]
    exact congrArg₂ (· - ·) (hFu p) (hFu' p)
  · rw [hD _ (comp_restrict_mem_smoothSections Ψ hs), hD s hs, hU.commutesWithTwists χ Ψ s hs,
      hU'.commutesWithTwists χ Ψ s hs]
    rfl
  · have h1 : (fun q => ((f (Q.projIrr q) ^ 2 : ℝ) : ℂ) * s q) ∈ Q.smoothSections k := by
      simpa only [pow_two] using ofReal_mul_mem_smoothSections (isSmoothFunction_mul hf hf) hs
    rw [hD _ h1]
    exact (congrArg₂ (· - ·) (hU'.symbol.2 s hs f hf p X h0 hX)
      (hU.symbol.2 s hs f hf p X h0 hX)).trans (sub_self _)
  · rw [← ha s hs, hD s hs.1, add_sub_cancel]

/-- Operators with the laws of the heat equation have the properties. -/
theorem isOperatorAt_of_hasHeatLaws
    {u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
      (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)} (hu : HasHeatLaws Q k u)
    {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} (hc : IsSmoothMarkingCurve c) (t : ℝ) :
    IsOperatorAt Q k (c t) (hc.1 t) (Q.complexStructureVariation c hc t)
      (u (c t) (markingVelocity c t)) where
  mem_smoothSections := hu.mem_smoothSections c hc t
  map_add s _ s' _ := map_add _ s s'
  map_smul a s _ := map_smul _ a s
  solves_locally := hu.solves_locally c hc t
  continuous_extension := hu.continuous_extension c hc t
  symbol := hu.symbol c hc t
  commutesWithTwists := hu.commutesWithTwists c hc t

end LaszloHitchin
