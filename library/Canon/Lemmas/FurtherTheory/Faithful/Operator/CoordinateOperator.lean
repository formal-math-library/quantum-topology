/-
Hitchin's operators for one complex structure and one direction.
-/
import Canon.Lemmas.FurtherTheory.Faithful.MappingClass.Naturality
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Reduction

/-!
# Hitchin's operators for one complex structure and one direction

The operators with the properties of Hitchin's operator at one point of the coordinate space of
Teichmüller space, in one direction, form an affine space.  Where the moduli space is rigid any two
of them differ by a scalar on the holomorphic sections.

## Main definitions and results

* `FurtherTheory.Faithful.IsCoordinateOperator`
* `FurtherTheory.Faithful.IsCoordinateOperator.sum`: affine combinations.
* `FurtherTheory.Faithful.IsCoordinateOperator.exists_eq_add_smul`: uniqueness.
-/

open FlatConnection QuantumRep.SUn
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {g n N : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {C : TeichmullerCoordinates g N}
  {k : ℕ+} {y : EuclideanSpace ℝ (Fin N)} {i : Fin N} {U U' : (IrrTotal Q → ℂ) → IrrTotal Q → ℂ}

/-- The operator `U` on the smooth sections of the `k`-th power of the line bundle has the
properties of Hitchin's operator for the complex structure of the point `y` of the coordinate space
of Teichmüller space and its derivative in the `i`-th direction. -/
structure IsCoordinateOperator (Q : QuantumModuli g n d) (C : TeichmullerCoordinates g N) (k : ℕ+)
    (y : EuclideanSpace ℝ (Fin N)) (i : Fin N) (U : (IrrTotal Q → ℂ) → IrrTotal Q → ℂ) : Prop where
  mem_smoothSections : ∀ s ∈ Q.smoothSections k, U s ∈ Q.smoothSections k
  map_add : ∀ s ∈ Q.smoothSections k, ∀ s' ∈ Q.smoothSections k, U (s + s') = U s + U s'
  map_smul : ∀ a : ℂ, ∀ s ∈ Q.smoothSections k, U (a • s) = a • U s
  solves_locally : HoldsWhereLocally (Q.smoothSections k)
    (Q.IsHolomorphicAt (C.lift y) (C.isTeichmullerPoint_lift y) k) fun s p =>
      SatisfiesDeformationEquation (Q.dproj p)
        (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) (Q.projIrr p))
        (coordVariation Q C y i (Q.projIrr p)) (Q.cov k s p) (Q.cov k (U s) p)
  continuous_extension : ∀ s ∈ Q.verlindeFibre k (C.lift y) (C.isTeichmullerPoint_lift y),
    HasContinuousExtension (fun p : IrrTotal Q => p.1) (U s)
  symbol : HasSecondOrderSymbol Q.projIrr Q.IsSmoothFunction (Q.smoothSections k)
    (fun p f X => ∀ Y, Q.curvatureForm (Q.projIrr p) X Y = Q.dFunction f (Q.projIrr p) Y)
    (fun p X => hitchinSymbolValue (Q.curvatureForm (Q.projIrr p))
      (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) (Q.projIrr p))
      (coordVariation Q C y i (Q.projIrr p)) k (Nat.gcd n d.val) X) U
  commutesWithTwists : ∀ (χ : Fin g × Fin 2 → ZMod n) (Ψ : Q.BundleLift (QuantumModuli.IsTwist χ)),
    CommutesWithPullback (Q.smoothSections k) U Ψ.restrict

/-- The members of a family of operators have the properties of Hitchin's operators. -/
theorem IsCoordinateFamily.isCoordinateOperator
    {U : EuclideanSpace ℝ (Fin N) → Fin N → (IrrTotal Q → ℂ) → IrrTotal Q → ℂ}
    (hU : IsCoordinateFamily Q C k U) (y : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    IsCoordinateOperator Q C k y i (U y i) :=
  ⟨hU.mem_smoothSections y i, hU.map_add y i, hU.map_smul y i, hU.solves_locally y i,
    hU.continuous_extension y i, hU.symbol y i, hU.commutesWithTwists y i⟩

namespace IsCoordinateOperator

/-- Affine combinations of operators with the properties of Hitchin's operator. -/
theorem sum {ι : Type*} [Fintype ι] {a : ι → ℝ} (ha : ∑ j, a j = 1)
    {U : ι → (IrrTotal Q → ℂ) → IrrTotal Q → ℂ} (hU : ∀ j, IsCoordinateOperator Q C k y i (U j)) :
    IsCoordinateOperator Q C k y i fun s => ∑ j, (a j : ℂ) • U j s := by
  have ha' : ∑ j, (a j : ℂ) = 1 := by rw [← Complex.ofReal_sum, ha, Complex.ofReal_one]
  have happ : ∀ s p, (∑ j, (a j : ℂ) • U j s) p = ∑ j, (a j : ℂ) * U j s p := fun s p => by
    rw [Finset.sum_apply]
    rfl
  refine ⟨fun s hs => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ ((hU j).mem_smoothSections s hs), fun s hs s' hs' => ?_,
    fun b s hs => ?_, fun s hs O hO hol p hp w w' w'' hw' hw'' => ?_,
    fun s hs => ?_, ⟨fun s hs f f' f'' hf hf' hf'' p h h' h'' => ?_,
      fun s hs f hf p X h0 hX => ?_⟩,
    fun χ Ψ s hs => ?_⟩
  · simp only [(hU _).map_add s hs s' hs', smul_add, Finset.sum_add_distrib]
  · simp only [(hU _).map_smul b s hs, Finset.smul_sum, smul_comm b]
  · have hm := fun j => (hU j).mem_smoothSections s hs
    have h := fun j => (hU j).solves_locally s hs O hO hol p hp w w' w'' hw' hw''
    rw [cov_sum k _ _ hm, cov_sum k _ _ hm]
    calc Q.cov k s p w'' + ∑ j, (a j : ℂ) * Q.cov k (U j s) p w' -
          Complex.I * ∑ j, (a j : ℂ) * Q.cov k (U j s) p w =
        ∑ j, (a j : ℂ) * (Q.cov k s p w'' + Q.cov k (U j s) p w' -
          Complex.I * Q.cov k (U j s) p w) := by
          simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
            ← Finset.sum_mul, ha', one_mul, Finset.mul_sum, mul_left_comm Complex.I]
      _ = 0 := Finset.sum_eq_zero fun j _ => by rw [h, mul_zero]
  · choose F hF hFp using fun j => (hU j).continuous_extension s hs
    exact ⟨fun x => ∑ j, (a j : ℂ) * F j x,
      continuous_finsetSum _ fun j _ => continuous_const.mul (hF j), fun p => by
        rw [happ]
        exact Finset.sum_congr rfl fun j _ => by rw [hFp]⟩
  · exact (happ _ p).trans (Finset.sum_eq_zero fun j _ => by
      rw [(hU j).symbol.1 s hs f f' f'' hf hf' hf'' p h h' h'', mul_zero])
  · have h := fun j => (hU j).symbol.2 s hs f hf p X h0 hX
    refine (happ _ p).trans ?_
    simp only [h, ← Finset.sum_mul, ha', one_mul]
  · simp only [(hU _).commutesWithTwists χ Ψ s hs]
    funext p
    simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply]

/-- The operators extend to linear operators on all functions. -/
theorem exists_linearMap (hU : IsCoordinateOperator Q C k y i U) :
    ∃ L : (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ), ∀ s ∈ Q.smoothSections k, L s = U s := by
  let f : Q.smoothSections k →ₗ[ℂ] (IrrTotal Q → ℂ) :=
    { toFun := fun s => U s.1
      map_add' := fun s s' => hU.map_add _ s.2 _ s'.2
      map_smul' := fun a s => hU.map_smul a _ s.2 }
  obtain ⟨L, hL⟩ := f.exists_extend
  exact ⟨L, fun s hs => LinearMap.congr_fun hL ⟨s, hs⟩⟩

/-- **Uniqueness**: where the moduli space is rigid two operators with the properties of Hitchin's
operator differ by a scalar on the holomorphic sections. -/
theorem exists_eq_add_smul (hQ : IsRigid Q k) (hU : IsCoordinateOperator Q C k y i U)
    (hU' : IsCoordinateOperator Q C k y i U') : ∃ a : ℂ,
      ∀ s ∈ Q.verlindeFibre k (C.lift y) (C.isTeichmullerPoint_lift y), U' s = U s + a • s := by
  obtain ⟨L, hL⟩ := hU.exists_linearMap
  obtain ⟨L', hL'⟩ := hU'.exists_linearMap
  have hD : ∀ s ∈ Q.smoothSections k, (L' - L) s = U' s - U s := fun s hs => by
    rw [LinearMap.sub_apply, hL s hs, hL' s hs]
  have hhol : ∀ O, IsOpen O →
      ∀ s ∈ holomorphicOn Q k (C.lift y) (C.isTeichmullerPoint_lift y) O,
        (L' - L) s ∈ holomorphicOn Q k (C.lift y) (C.isTeichmullerPoint_lift y) O :=
    fun O hO s hs => by
      have h := hU.mem_smoothSections s hs.1
      have h' := hU'.mem_smoothSections s hs.1
      rw [hD s hs.1]
      exact ⟨sub_mem h' h, fun p hp => isHolomorphicAt_sub_of_deformation h' h
        (hU'.solves_locally s hs.1 O hO hs.2 p hp) (hU.solves_locally s hs.1 O hO hs.2 p hp)⟩
  refine (hQ (C.lift y) (C.isTeichmullerPoint_lift y) (L' - L) (fun s hs => ?_) hhol
    (fun χ Ψ s hs => ?_) fun s hs f hf p X h0 hX => ?_).imp fun a ha s hs => ?_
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

end IsCoordinateOperator

end FurtherTheory.Faithful

end
