/-
Hitchin's operators when the twists preserve them.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.HolomorphicFamilies
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Solves
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Twists
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.HolomorphicCoordinates
import Canon.Lemmas.FurtherTheory.Faithful.Tensor.HitchinTensor

/-!
# Hitchin's operators when the twists preserve them

Over a closed moduli space Hitchin's operators have the properties of the operators of Hitchin's
connection, when the twists preserve what they are made of.  On the irreducible locus of a singular
one they have them when they also keep holomorphic sections continuous.

## Main results

* `FurtherTheory.Faithful.isCoordinateFamily_of_hasContinuousExtension`
* `FurtherTheory.Faithful.isCoordinateFamily_of_invariant`
-/

open FlatConnection QuantumRep.SUn Disproofs

open scoped Manifold ContDiff MatrixGroups Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {g n N r : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {C : TeichmullerCoordinates g N}

/-- The complex structures of the coordinate space turn a Hamiltonian frame into smooth families of
vector fields. -/
theorem contMDiff_complexStructure_dual {ι : Type*} [Fintype ι]
    {H : ι → irreducibleModuli g n d → ℝ}
    {X Y : ι → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n))}
    {W : ι → Π p : IrrTotal Q, TangentSpace (𝓡 (moduliDim g n + 1)) p}
    (hF : letI := Q.charted; letI := Q.isManifold;
      IsHamiltonianFrame Q.projIrr Q.θ (curvatureMap Q) H X Y W) (i j : ι) :
    letI := Q.charted
    ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod (𝓡 (moduliDim g n))) 𝓘(ℝ) ∞
      fun q : EuclideanSpace ℝ (Fin N) × irreducibleModuli g n d => Q.dFunction (H j) q.2
        (Q.complexStructure (C.lift q.1) (C.isTeichmullerPoint_lift q.1) q.2 (Y i q.2)) :=
  letI := Q.charted
  letI := Q.isManifold
  contMDiff_dFunction_complexStructure (hasHolomorphicFamilies_charted Q.toPrequantumModuli)
    C.isTeichmullerPoint_lift C.contDiff_lift (hF.contMDiff_function j) (hF.contMDiff_dual i)

variable {ι : Type*} [Fintype ι] {H : ι → irreducibleModuli g n d → ℝ}
  {X Y : ι → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n))}
  {W : ι → Π p : IrrTotal Q, TangentSpace (𝓡 (moduliDim g n + 1)) p}
  (hF : letI := Q.charted; letI := Q.isManifold;
    IsHamiltonianFrame Q.projIrr Q.θ (curvatureMap Q) H X Y W)
  {φ : EuclideanSpace ℝ (Fin N) → irreducibleModuli g n d → ℝ} (hφ : IsDensityFamily Q C r φ)
  {ψ : EuclideanSpace ℝ (Fin N) → Fin N → irreducibleModuli g n d → ℂ}
  (hψ : IsPotentialFamily Q C r φ ψ)

include hF hφ

include hψ in
/-- **Hitchin's operators** solve the equation of Hitchin's connection at the sections that are
holomorphic on open sets. -/
theorem holdsWhereLocally_of_isPotentialFamily (hr : moduliDim g n = 2 * r) (k : ℕ+)
    (y : EuclideanSpace ℝ (Fin N)) (a : Fin N) : HoldsWhereLocally (Q.smoothSections k)
      (Q.IsHolomorphicAt (C.lift y) (C.isTeichmullerPoint_lift y) k) fun s p =>
        SatisfiesDeformationEquation (Q.dproj p)
          (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) (Q.projIrr p))
          (coordVariation Q C y a (Q.projIrr p)) (Q.cov k s p)
          (Q.cov k (moduliOperator Q C X Y W φ ψ k y a s) p) := by
  let := Q.charted
  let := Q.isManifold
  refine holdsWhereLocally_moduliOperator (κ := Fin r) hF (contMDiff_complexStructure_dual hF)
    hφ.contMDiff hψ.contMDiff y a fun m => ?_
  have hh := C.isTeichmullerPoint_lift y
  obtain ⟨c, hmc, hc⟩ := exists_isHolomorphicChart
    (HasHolomorphicCoordinates.hasHolomorphicFunctionsAt
      (hasHolomorphicFamilies_charted Q.toPrequantumModuli).hasHolomorphicCoordinates hh m)
    (finrank_euclideanSpace_fin.trans hr)
  obtain ⟨G, hG⟩ := hasVariationTensors r Q C y a c hc
  exact ⟨c, G, hmc, hc.isHitchinChart (isKahlerForm_form Q hh) (fun _ _ _ => rfl)
    (hφ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))
    ((hψ.contMDiff a).comp (contMDiff_const.prodMk contMDiff_id))
    (fun x hx => hφ.levi_logDensity y _ _ (hc.isHolomorphicParam hx)) hG
    (hψ.solves y a c G hc hG)⟩

variable (hH : ∀ χ : Fin g × Fin 2 → ZMod n,
    ∃ σ : Equiv.Perm ι, ∀ i m, H (σ i) (twistModuli χ m) = H i m)
  (hφχ : ∀ y χ m, φ y (twistModuli χ m) = φ y m)
  (hψχ : ∀ y a χ m, ψ y a (twistModuli χ m) = ψ y a m)

include hH hφχ hψχ

/-- **Hitchin's operators** commute with the twists that preserve what they are made of. -/
theorem commutesWithPullback_of_invariant (k : ℕ+) (y : EuclideanSpace ℝ (Fin N)) (a : Fin N)
    (χ : Fin g × Fin 2 → ZMod n) (Ψ : Q.BundleLift (QuantumModuli.IsTwist χ)) :
    CommutesWithPullback (Q.smoothSections k) (moduliOperator Q C X Y W φ ψ k y a) Ψ.restrict := by
  let := Q.charted
  obtain ⟨σ, hσ⟩ := hH χ
  exact commutesWithPullback_moduliOperator hF (contMDiff_complexStructure_dual hF)
    (fun y => hφ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)) hσ (fun y => hφχ y χ)
    (fun y a => hψχ y a χ) k y a Ψ

include hψ

/-- **Hitchin's operators** have the properties of the operators of Hitchin's connection, when the
twists preserve what they are made of and they keep holomorphic sections continuous. -/
theorem isCoordinateFamily_of_hasContinuousExtension (hr : moduliDim g n = 2 * r) (k : ℕ+)
    (hext : ∀ y a, ∀ s ∈ Q.verlindeFibre k (C.lift y) (C.isTeichmullerPoint_lift y),
      HasContinuousExtension (fun p : IrrTotal Q => p.1) (moduliOperator Q C X Y W φ ψ k y a s)) :
    IsCoordinateFamily Q C k (moduliOperator Q C X Y W φ ψ k) :=
  isCoordinateFamily_moduliOperator hF (contMDiff_complexStructure_dual hF) hφ.contMDiff
    hψ.contMDiff (holdsWhereLocally_of_isPotentialFamily hF hφ hψ hr k) hext
    (commutesWithPullback_of_invariant hF hφ hH hφχ hψχ k)

/-- **Hitchin's operators** over a closed moduli space have the properties of the operators of
Hitchin's connection, when the twists preserve what they are made of. -/
theorem isCoordinateFamily_of_invariant (hirr : irreducibleModuli g n d = Set.univ)
    (hr : moduliDim g n = 2 * r) (k : ℕ+) :
    IsCoordinateFamily Q C k (moduliOperator Q C X Y W φ ψ k) := by
  let := Q.charted
  refine isCoordinateFamily_of_hasContinuousExtension hF hφ hψ hH hφχ hψχ hr k fun y a s hs => ?_
  have h1 : Continuous (moduliOperator Q C X Y W φ ψ k y a s) :=
    ((contMDiff_moduliOperator hF (contMDiff_complexStructure_dual hF) hφ.contMDiff hψ.contMDiff k a
      (s := fun _ => s) (hs.1.1.comp contMDiff_snd)).comp
        ((contMDiff_const (c := (y, (0 : ℝ)))).prodMk contMDiff_id)).continuous
  exact ⟨fun p => moduliOperator Q C X Y W φ ψ k y a s ⟨p, hirr ▸ Set.mem_univ _⟩,
    h1.comp (continuous_id.subtype_mk _), fun _ => rfl⟩

end FurtherTheory.Faithful
