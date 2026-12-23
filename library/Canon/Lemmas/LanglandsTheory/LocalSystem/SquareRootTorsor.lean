import Canon.Lemmas.AffineGroup.Torsor.LiftTrivialisation
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.Smooth
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Subgroup.Quotient
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Torsors
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

/-!
# The torsor of square roots

The multiplicative group is a torsor under its subgroup of order two over the squares.  It is
trivial over itself and has no point over the squares: the subgroup moves every point.

## Main results

* `LanglandsTheory.exists_squareRootTorsor`.
-/

universe u

open CategoryTheory WithConv AddMonoidAlgebra DerivedGeometry HopfAlgebra

noncomputable section

namespace LanglandsTheory

/-- A section of a torsor over a base gives its pullback a trivialisation. -/
theorem exists_trivialisation_of_point {k H B C : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]
    (U : AffineTorsor k H B) (ι : B →ₐ[k] C) (x : U.A →ₐ[k] C)
    (hx : ∀ b, x (algebraMap B U.A b) = ι b) :
    Nonempty (AffineTorsor.Hom (Algebra.ofId k C) (AffineTorsor.unit k H) (U.baseChange ι)) := by
  obtain ⟨s, ⟨hs, hsb⟩, -⟩ := (U.baseChangeHom ι).existsUnique_algHom x (AlgHom.id k C) hx
  obtain ⟨φ, -⟩ := AffineTorsor.exists_hom_unit_of_section (U.baseChange ι)
    { s.toRingHom with commutes' := fun c => DFunLike.congr_fun hsb c }
  exact ⟨φ⟩

variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]

/-- **A torsor under the group of order two with no point over its base.** -/
theorem exists_squareRootTorsor :
    ∃ (A : CommAlgCat.{u} k) (U : LocallyTrivialTorsor k (AddMonoidAlgebra k (ZMod 2)))
      (ι : U.base ⟶ A) (σ : A ⟶ A),
      IsDomain A ∧ ι ≫ σ = ι ∧
      Nonempty (AffineTorsor.Hom ι.hom U.torsor
        (AffineTorsor.trivial k (AddMonoidAlgebra k (ZMod 2)) A)) ∧
      ∀ z : U.torsor.A →ₐ[k] A,
        (∀ b, z (algebraMap U.base U.torsor.A b) = ι.hom b) → σ.hom.comp z ≠ z := by
  let H := AddMonoidAlgebra k (ZMod 2)
  let A := AddMonoidAlgebra k ℤ
  let π : A →ₐc[k] H := mapDomainBialgHom k (Int.castAddHom (ZMod 2))
  have hπ : Function.Surjective π := fun y => by
    induction y using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨0, map_zero _⟩
    | add a b ha hb =>
      obtain ⟨a, rfl⟩ := ha; obtain ⟨b, rfl⟩ := hb
      exact ⟨a + b, map_add _ _ _⟩
    | single n r =>
      obtain ⟨m, rfl⟩ := ZMod.intCast_surjective n
      exact ⟨single m r, mapDomainBialgHom_single ..⟩
  have hP := isAlgebraCoaction_subgroupCoaction π
  have hco : ∀ m : ℤ, (subgroupCoaction π).coact (single m 1) =
      single m 1 ⊗ₜ[k] single (m : ZMod 2) 1 := fun m => by
    change Algebra.TensorProduct.map _ _ (Coalgebra.comul (single m (1 : k))) = _
    rw [comul_single, CommSemiring.comul_apply, TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul]
    exact congrArg (single m (1 : k) ⊗ₜ[k] ·) (mapDomainBialgHom_single ..)
  obtain ⟨μ, hμ⟩ : ∃ μ : H →ₗ[k] k, RightComodule.IsNormalizedIntegral μ := by
    classical
    let μ : H →ₗ[k] k :=
      { toFun := fun x => x.coeff 0
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hμs : ∀ (n : ZMod 2) (r : k), μ (single n r) = if n = 0 then r else 0 := fun n r => by
      change (single n r : AddMonoidAlgebra k (ZMod 2)).coeff 0 = _
      rw [coeff_single, Finsupp.single_apply]
    refine ⟨μ, ⟨(hμs 0 1).trans (if_pos rfl), fun x => ?_⟩⟩
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb, add_smul]
    | single n r =>
      rw [hμs, comul_single, CommSemiring.comul_apply, TensorProduct.map_tmul]
      change TensorProduct.rid k H ((single n 1 : H) ⊗ₜ[k] μ (single n r)) = _
      rw [hμs, TensorProduct.rid_tmul]
      by_cases h : n = 0
      · subst h; rfl
      · simp [h]
  have hU := hP.isTorsor_invariantSubalgebra hμ (surjective_shear_subgroupCoaction π hπ)
  let B := hP.invariantSubalgebra
  let T : AffineTorsor k H B :=
    { A := A, coaction := subgroupCoaction π, isAlgebraCoaction := hP, isTorsor := hU }
  have : Algebra.Smooth k H := HopfAlgebra.smooth_of_charZero
  obtain ⟨S, f, x, hf, hf', hx⟩ :=
    hU.exists_etale_point (T := CommAlgCat.of k B) (AlgHom.id k B)
  let U : LocallyTrivialTorsor k H := ⟨CommAlgCat.of k B, T,
    ⟨S, inferInstance, inferInstance, f.hom, hf, hf', T.baseChange f.hom,
      ⟨T.baseChangeHom f.hom⟩,
      exists_trivialisation_of_point T f.hom x hx⟩⟩
  obtain ⟨φ⟩ := exists_trivialisation_of_point T B.val (AlgHom.id k A) fun _ => rfl
  obtain ⟨e, -⟩ := AffineTorsor.exists_hom_trivial (AlgHom.id k A) φ
  -- the sign of order two
  let g : H →ₐ[k] A := AddMonoidAlgebra.lift k A (ZMod 2)
    { toFun := fun n => (-1 : A) ^ n.toAdd.val
      map_one' := by simp
      map_mul' := fun m n => by
        rw [toAdd_mul]
        generalize m.toAdd = i
        generalize n.toAdd = j
        obtain rfl | rfl : i = 0 ∨ i = 1 := by revert i; decide
        all_goals obtain rfl | rfl : j = 0 ∨ j = 1 := by revert j; decide
        all_goals simp [show (1 : ZMod 2) + 1 = 0 by decide, show (1 : ZMod 2).val = 1 from rfl]
        all_goals exact ((neg_mul_neg (1 : A) 1).trans (one_mul 1)).symm }
  let σ : A →ₐ[k] A := hP.act (AlgHom.id k A) (toConv g)
  have hσB : ∀ b : B, σ b = b := fun b => hP.act_algebraMap hU.isInvariantOver _ _ b
  have hσ1 : σ (single 1 1) = -single 1 1 := by
    rw [show σ (single 1 1) = _ from hP.act_apply _ _ _, hco]
    rw [Algebra.TensorProduct.lift_tmul]
    change (single 1 1 : A) * g (single ((1 : ℤ) : ZMod 2) 1) = _
    rw [Int.cast_one, AddMonoidAlgebra.lift_single, one_smul]
    change (single 1 1 : A) * (-1) ^ (1 : ZMod 2).val = _
    rw [show (1 : ZMod 2).val = 1 from rfl, pow_one, mul_neg, mul_one]
  refine ⟨CommAlgCat.of k A, U, CommAlgCat.ofHom B.val, CommAlgCat.ofHom σ,
    NoZeroDivisors.to_isDomain A,
    CommAlgCat.hom_ext (AlgHom.ext hσB), ⟨(e.inv fun _ => rfl).comp (T.baseChangeHom B.val)
      fun _ => rfl⟩, fun z hz h => ?_⟩
  let X : A := single 1 1
  have h2 : single (2 : ℤ) (1 : k) ∈ B := by
    change single (2 : ℤ) (1 : k) ∈ (subgroupCoaction π).invariants
    refine RightComodule.mem_invariants.2 ?_
    rw [hco, show ((2 : ℤ) : ZMod 2) = 0 by decide, ← one_def]
  have hzX : z X * z X = X * X := by
    rw [← map_mul]
    change z (single 1 1 * single 1 1) = (single 1 1 : A) * single 1 1
    rw [single_mul_single, one_mul]
    exact hz ⟨_, h2⟩
  have hX : X ≠ 0 := single_ne_zero.2 one_ne_zero
  have hneg : (-X : A) ≠ X := fun e => by
    have : (2 : A) * X = 0 := by rw [two_mul]; nth_rw 1 [← e]; exact neg_add_cancel X
    have h2A : (2 : A) ≠ 0 := by
      rw [← map_ofNat (algebraMap k A) 2]
      exact (map_ne_zero_iff _ (algebraMap k A).injective).2 two_ne_zero
    exact (mul_ne_zero h2A hX) this
  have hσX : σ X = -X := hσ1
  rcases mul_self_eq_mul_self_iff.1 hzX with e' | e' <;>
    have hh := DFunLike.congr_fun h X <;>
    change σ (z X) = z X at hh <;> rw [e'] at hh
  · exact hneg (hσX.symm.trans hh)
  · rw [map_neg, hσX, neg_neg] at hh
    exact hneg hh.symm

end LanglandsTheory

end
