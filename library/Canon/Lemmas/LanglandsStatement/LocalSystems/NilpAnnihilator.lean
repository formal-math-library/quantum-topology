/-
Coadjoint vectors that annihilate the Lie algebra of a parabolic subgroup.
-/
import Canon.ClassicalLanglands.CoadjointComodule
import Canon.LanglandsStatement.LocalSystem.NilpotentSupport
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.TorusRestriction
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.RootSpanned
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Orthogonal
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.RootDatum.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Canon.Lemmas.ClassicalLanglands.CoadjointPolynomials
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.TraceForm

/-!
# Coadjoint vectors annihilating a parabolic are nilpotent

At a reduction to a parabolic subgroup `P` a point of the global nilpotent cone is a section of
the annihilator of `Lie P`.  Over `k` the trace form carries a linear form that kills the Lie
algebra of a Borel subgroup of `P` to a nilpotent vector, at which the invariants of positive
degree vanish; with coefficients in an algebra the value of an invariant is a polynomial in the
coefficients that vanishes at all `k`-points, so it is zero.

## Main results

* `HopfAlgebra.lift_eq_zero_of_forall_borel`: linear forms over `k`.
* `HopfAlgebra.isNilpotentCoadjoint_of_forall_borel`: vectors killing a Borel subalgebra.
* `HopfAlgebra.IsParabolic.isNilpotentCoadjoint`: vectors killing a parabolic subalgebra.
-/

noncomputable section

open Module WithConv
open scoped TensorProduct

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing

namespace SymmetricAlgebra

/-- A homogeneous element is homogeneous as a function of the linear form. -/
theorem lift_smul_of_mem_range_ι_pow {R M A : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [CommRing A] [Algebra R A] (c : R) (l : M →ₗ[R] A) {n : ℕ} {f : SymmetricAlgebra R M}
    (hf : f ∈ LinearMap.range (ι R M) ^ n) : lift (c • l) f = c ^ n • lift l f := by
  induction n generalizing f with
  | zero =>
    rw [pow_zero, Submodule.mem_one] at hf
    obtain ⟨r, rfl⟩ := hf
    simp
  | succ n ih =>
    rw [pow_succ] at hf
    induction hf using Submodule.mul_induction_on' with
    | mem_mul_mem a ha b hb =>
      obtain ⟨m, rfl⟩ := hb
      simp only [map_mul, ih ha, lift_ι_apply, LinearMap.smul_apply, pow_succ, smul_mul_smul_comm]
    | add a _ b _ ha hb => rw [map_add, map_add, ha, hb, smul_add]

/-- An element is a polynomial function of a linear form that depends linearly on a vector. -/
theorem lift_mem_polynomialFunctions {K M V : Type*} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup V] [Module K V] (B : V →ₗ[K] M →ₗ[K] K) (f : SymmetricAlgebra K M) :
    (fun v => lift (B v) f) ∈ polynomialFunctions K V := by
  induction f using SymmetricAlgebra.induction with
  | algebraMap r =>
    convert (polynomialFunctions K V).algebraMap_mem r using 1
    funext v
    simp
  | ι x =>
    simp only [lift_ι_apply]
    exact Algebra.subset_adjoin ⟨B.flip x, rfl⟩
  | mul a b ha hb => simp only [map_mul]; exact mul_mem ha hb
  | add a b ha hb => simp only [map_add]; exact add_mem ha hb

end SymmetricAlgebra

namespace HopfAlgebra

attribute [local instance] FDComod.lieActionLieRingModule FDComod.lieActionLieModule

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

variable [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) {J : Ideal H}
  (hJ : Minimal (fun I : Ideal H =>
    IsOppositeBorelPair.IsSmoothConnected k I ∧ Group.IsSolvable (pointsOn k I)) J)

include hH hJ in
/-- An invariant of positive degree vanishes at a linear form that kills the Lie algebra of a
Borel subgroup. -/
theorem lift_eq_zero_of_forall_borel {l : Dual k (PointDerivation k H)}
    (hl : ∀ ξ : PointDerivation k H, (∀ a ∈ J, PointDerivation.toForm k H ξ a = 0) → l ξ = 0)
    {n : ℕ} (hn : 0 < n) {f : SymmetricAlgebra k (PointDerivation k H)}
    (hf : f ∈ LinearMap.range (SymmetricAlgebra.ι k (PointDerivation k H)) ^ n)
    (hinv : ∀ g : WithConv (H →ₐ[k] k), adjointOnPolynomials g f = f) :
    SymmetricAlgebra.lift l f = 0 := by
  obtain ⟨M, hM⟩ := exists_comodule_adjoin_coeffSpan_eq_top (k := k) (H := H)
  have : FiniteDimensional k (PointDerivation k H) :=
    FiniteDimensional.of_injective M.lieAction.toLinearMap (FDComod.lieAction_injective hM)
  obtain ⟨X, _, _, _, φ, hφ, hmax⟩ := exists_minimal_isTorus_ker (k := k) (H := H)
  have hcent : ∀ ξ : PointDerivation k H, (∀ m : X →+ k, ⁅torusLie φ m, ξ⁆ = 0) →
      ξ ∈ LinearMap.range (torusLieHom φ) := fun ξ h =>
    hH.mem_range_torusLieHom_of_forall_lie_eq_zero hφ hmax h
  obtain ⟨ι, _, R, -, -, ⟨F⟩⟩ := hH.exists_rootDecomposition hφ hcent
  set B := LieModule.traceForm k (PointDerivation k H) M with hB
  obtain ⟨x, hx⟩ : ∃ x, B x = l := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).1 ((injective_iff_map_eq_zero B).2 fun ξ hξ =>
      hH.eq_zero_of_forall_traceForm hφ hM hcent (LinearMap.congr_fun hξ)) l
  have hnil : x ∈ nilpotentCone k H :=
    mem_nilpotentCone_of_forall_traceForm hJ hM fun y hy =>
      (LinearMap.congr_fun hx y).trans (hl y hy)
  let G : PointDerivation k H → k := fun y => SymmetricAlgebra.lift (B y) f
  have hG : G ∈ homogeneousPolynomialFunctions k (PointDerivation k H) n :=
    ⟨SymmetricAlgebra.lift_mem_polynomialFunctions B f, fun c y => by
      simp only [G, map_smul, SymmetricAlgebra.lift_smul_of_mem_range_ι_pow c _ hf, smul_eq_mul]⟩
  have hGinv : G ∈ (lieAdjointRepresentation k H).polynomialInvariantFunctions :=
    ⟨hG.1, fun g y => by
      have hcomp : SymmetricAlgebra.lift (B (lieAdjointRepresentation k H g y)) =
          (SymmetricAlgebra.lift (B y)).comp (adjointOnPolynomials g⁻¹) :=
        SymmetricAlgebra.algHom_ext (LinearMap.ext fun v => by
          change SymmetricAlgebra.lift _ (SymmetricAlgebra.ι k _ v) =
            SymmetricAlgebra.lift _ (SymmetricAlgebra.lift _ (SymmetricAlgebra.ι k _ v))
          simp only [SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply, hB]
          rw [← traceForm_lieAdjointRepresentation M g y (lieAdjointRepresentation k H g⁻¹ v),
            ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply])
      simp only [G, hcomp, AlgHom.comp_apply, hinv]⟩
  rw [← hx]
  exact (forall_invariant_eq_zero_iff_mem_nilpotentCone F.surjective F.isRootSpanned x).2 hnil
    n hn G hG hGinv

include hH hJ in
/-- A coadjoint vector that kills the Lie algebra of a Borel subgroup is nilpotent. -/
theorem isNilpotentCoadjoint_of_forall_borel {A : Type v} [CommRing A] [Algebra k A]
    {s : A ⊗[k] Dual k (PointDerivation k H)}
    (hs : ∀ ξ : PointDerivation k H,
      (∀ a ∈ J, PointDerivation.toForm k H ξ a = 0) → coadjointValue s ξ = 0) :
    IsNilpotentCoadjoint s := by
  intro n hn f hf hinv
  have := hJ.prop.1.1
  obtain ⟨M, hM⟩ := exists_comodule_adjoin_coeffSpan_eq_top (k := k) (H := H)
  have : FiniteDimensional k (PointDerivation k H) :=
    FiniteDimensional.of_injective M.lieAction.toLinearMap (FDComod.lieAction_injective hM)
  let W : Submodule k (PointDerivation k H) := (idealLie k J).toSubmodule
  let e := Module.finBasis k (PointDerivation k H ⧸ W)
  let c := fun i => (e.coord i).comp W.mkQ
  choose q hq using fun i => W.mkQ_surjective (e i)
  set L := coadjointValue s
  have hL : L = ∑ i, (c i).smulRight (L (q i)) := LinearMap.ext fun ξ => by
    have hξ : ξ - ∑ i, c i ξ • q i ∈ W := by
      refine (Submodule.Quotient.mk_eq_zero W).1 ?_
      rw [← Submodule.mkQ_apply, map_sub, map_sum, sub_eq_zero]
      simp only [map_smul, hq]
      exact (e.sum_repr (W.mkQ ξ)).symm
    have h0 := hs _ hξ
    rw [map_sub, sub_eq_zero, map_sum] at h0
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, h0, map_smul]
  -- the generic linear form killing the subalgebra
  let P : MvPolynomial (Fin (finrank k (PointDerivation k H ⧸ W))) k :=
    SymmetricAlgebra.lift (∑ i, (c i).smulRight (MvPolynomial.X i)) f
  have hP : P = 0 := MvPolynomial.funext fun t => by
    have hev : (MvPolynomial.aeval t).comp
        (SymmetricAlgebra.lift (∑ i, (c i).smulRight (MvPolynomial.X i))) =
          SymmetricAlgebra.lift (∑ i, t i • c i) :=
      SymmetricAlgebra.algHom_ext (LinearMap.ext fun v => by simp [mul_comm])
    rw [map_zero, ← MvPolynomial.aeval_eq_eval, ← AlgHom.comp_apply, hev]
    refine lift_eq_zero_of_forall_borel hH hJ (fun ξ hξ => ?_) hn hf
      (adjointOnPolynomials_eq_self hinv)
    have h0 : W.mkQ ξ = 0 := (Submodule.Quotient.mk_eq_zero W).2 hξ
    simp [c, h0]
  have hLf : SymmetricAlgebra.lift L = (MvPolynomial.aeval fun i => L (q i)).comp
      (SymmetricAlgebra.lift (∑ i, (c i).smulRight (MvPolynomial.X i))) :=
    SymmetricAlgebra.algHom_ext (LinearMap.ext fun v => by
      conv_lhs => rw [hL]
      simp [Algebra.smul_def])
  rw [hLf, AlgHom.comp_apply]
  exact (congrArg _ hP).trans (map_zero _)

include hH in
/-- **A coadjoint vector that annihilates the Lie algebra of a parabolic subgroup is
nilpotent.** -/
theorem IsParabolic.isNilpotentCoadjoint {H' : Type u} [CommRing H'] [HopfAlgebra k H']
    {π : H →ₐc[k] H'} (hπ : IsParabolic π) {A : Type v} [CommRing A] [Algebra k A]
    {s : A ⊗[k] Dual k (PointDerivation k H)}
    (hs : ∀ η : PointDerivation k H', coadjointValue s (PointDerivation.map π η) = 0) :
    IsNilpotentCoadjoint s := by
  obtain ⟨hsurj, J, hJ, hle⟩ := hπ
  refine isNilpotentCoadjoint_of_forall_borel hH hJ fun ξ hξ => ?_
  -- a vector of the Borel subgroup comes from the parabolic
  choose σ hσ using hsurj
  have hker : ∀ a b, π a = π b →
      PointDerivation.toForm k H ξ a = PointDerivation.toForm k H ξ b := fun a b h => by
    rw [← sub_eq_zero, ← map_sub]
    exact hξ _ (hle (RingHom.mem_ker.2 ((map_sub π a b).trans (sub_eq_zero.2 h))))
  let η : PointDerivation k H' := PointDerivation.mk
    { toFun := fun b => PointDerivation.toForm k H ξ (σ b)
      map_add' := fun b b' => by
        rw [← map_add]
        exact hker _ _ (by rw [map_add, hσ, hσ, hσ])
      map_smul' := fun c b => by
        rw [RingHom.id_apply, ← map_smul]
        exact hker _ _ (by rw [map_smul, hσ, hσ]) }
    fun b b' => by
      have hc : ∀ y, Coalgebra.counit (R := k) (σ y) = Coalgebra.counit (R := k) y := fun y => by
        rw [← CoalgHomClass.counit_comp_apply π (σ y), hσ]
      change PointDerivation.toForm k H ξ (σ (b * b')) = _
      rw [hker (σ (b * b')) (σ b * σ b') (by rw [map_mul, hσ, hσ, hσ]),
        PointDerivation.toForm_mul, hc, hc]
      rfl
  have hη : PointDerivation.map π η = ξ := PointDerivation.ext fun a => hker _ _ (hσ (π a))
  exact hη ▸ hs η

end HopfAlgebra

end
