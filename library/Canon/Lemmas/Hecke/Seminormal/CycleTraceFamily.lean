/-
The trace family of the symmetric groups given by the cycle weights.
-/
import Canon.Braid.Perm
import Canon.Lemmas.Hecke.GenericSemisimple
import Canon.Lemmas.Hecke.Seminormal.SchurTrace
import Canon.Lemmas.Hecke.SkeinDescent
import Canon.Lemmas.Perm.CycleWeight

/-!
# The cycle weights as a trace family

At `t = 1` the Hecke algebra is the group algebra of the symmetric group.  For a sequence `p` the
linear extension of the cycle weight of permutations is a family of traces that takes
juxtaposition to products: for power sums `p`, the characteristic map of the symmetric groups.

* `HeckeAlgebraB.ContentRep.cycleTraceFamily`: the family.
* `HeckeAlgebraB.ContentRep.isTraceFamily_cycleTraceFamily`: it is a trace family.
-/

namespace HeckeAlgebraB

namespace ContentRep

open Equiv

variable (K : Type*) [Field K]

/-- The map to the group algebra of the permutations at the parameter `1`. -/
noncomputable def permAlgHom (n : ℕ) :
    HeckeAlgebraB K (((1 : Kˣ) : K) - 1) ((1 : Kˣ) : K) n →ₐ[K] MonoidAlgebra K (Perm (Fin n)) :=
  toPermAlgebra _ _ (sub_self _) rfl

/-- The map to the group algebra sends a generator to its transposition. -/
theorem permAlgHom_T {n : ℕ} (i : Fin (n - 1)) :
    permAlgHom K n (T _ _ i) = MonoidAlgebra.of K (Perm (Fin n)) (finSwap n i) :=
  toPermAlgebra_T _ _ _ _ i

/-- The map to the group algebra sends a braid to its permutation. -/
theorem permAlgHom_braidHom {n : ℕ} (β : Braid.BraidGroup n) :
    permAlgHom K n (braidHom (((1 : Kˣ) : K) - 1) ((1 : Kˣ) : K) n β) =
      MonoidAlgebra.of K (Perm (Fin n)) (Braid.BraidGroup.toPerm n β) := by
  have h : (Units.map (permAlgHom K n).toMonoidHom).comp
        (braidUnitHom (((1 : Kˣ) : K) - 1) ((1 : Kˣ) : K) n) =
      ((MonoidAlgebra.of K (Perm (Fin n))).comp (Braid.BraidGroup.toPerm n)).toHomUnits :=
    Braid.BraidGroup.hom_ext fun i => Units.ext (by
      rw [MonoidHom.comp_apply, Units.coe_map, MonoidHom.coe_toHomUnits, MonoidHom.comp_apply]
      show permAlgHom K n (braidHom _ _ n (Braid.BraidGroup.σ i)) = _
      rw [braidHom_σ, permAlgHom_T]
      simp only [Braid.BraidGroup.toPerm, Braid.BraidGroup.lift_σ]
      rfl)
  exact congrArg (fun f : Braid.BraidGroup n →* (MonoidAlgebra K (Perm (Fin n)))ˣ =>
    ((f β : (MonoidAlgebra K (Perm (Fin n)))ˣ) : MonoidAlgebra K (Perm (Fin n)))) h

/-- Two permutations side by side, as a permutation of `Fin (k + l)`. -/
def juxtPerm (k l : ℕ) : Perm (Fin k) × Perm (Fin l) →* Perm (Fin (k + l)) :=
  (finSumFinEquiv.permCongrHom.toMonoidHom).comp (Equiv.Perm.sumCongrHom (Fin k) (Fin l))

/-- Juxtaposed permutations act separately on the two blocks. -/
theorem juxtPerm_apply {k l : ℕ} (σ : Perm (Fin k)) (τ : Perm (Fin l)) :
    juxtPerm k l (σ, τ) = finSumFinEquiv.permCongr (Equiv.Perm.sumCongr σ τ) :=
  rfl

/-- The map to the group algebra takes the inclusion of the first strands to the first block. -/
theorem permAlgHom_incl {k l : ℕ}
    (x : HeckeAlgebraB K (((1 : Kˣ) : K) - 1) ((1 : Kˣ) : K) k) :
    permAlgHom K (k + l) (incl _ _ (Nat.le_add_right k l) x) =
      MonoidAlgebra.mapDomainAlgHom K K ((juxtPerm k l).comp (MonoidHom.inl _ _))
        (permAlgHom K k x) := by
  refine DFunLike.congr_fun (HeckeAlgebraB.algHom_ext _ _ (f := (permAlgHom K (k + l)).comp (incl _ _ _))
    (g := (MonoidAlgebra.mapDomainAlgHom K K _).comp (permAlgHom K k)) fun i => ?_) x
  rw [AlgHom.comp_apply, AlgHom.comp_apply, incl_T, permAlgHom_T, permAlgHom_T,
    MonoidAlgebra.of_apply, MonoidAlgebra.of_apply, MonoidAlgebra.mapDomainAlgHom_apply,
    MonoidAlgebra.mapDomain_single, MonoidHom.comp_apply, MonoidHom.inl_apply, juxtPerm_apply]
  congr 1
  simp only [finSwap, Equiv.Perm.sumCongr_swap_one]
  rw [Equiv.permCongr_def, Equiv.symm_trans_swap_trans]
  rfl

/-- The map to the group algebra takes the shift to the second block. -/
theorem permAlgHom_shift {k l : ℕ}
    (y : HeckeAlgebraB K (((1 : Kˣ) : K) - 1) ((1 : Kˣ) : K) l) :
    permAlgHom K (k + l) (shift _ _ k y) =
      MonoidAlgebra.mapDomainAlgHom K K ((juxtPerm k l).comp (MonoidHom.inr _ _))
        (permAlgHom K l y) := by
  refine DFunLike.congr_fun (HeckeAlgebraB.algHom_ext _ _ (f := (permAlgHom K (k + l)).comp (shift _ _ k))
    (g := (MonoidAlgebra.mapDomainAlgHom K K _).comp (permAlgHom K l)) fun i => ?_) y
  rw [AlgHom.comp_apply, AlgHom.comp_apply, shift_T, permAlgHom_T, permAlgHom_T,
    MonoidAlgebra.of_apply, MonoidAlgebra.of_apply, MonoidAlgebra.mapDomainAlgHom_apply,
    MonoidAlgebra.mapDomain_single, MonoidHom.comp_apply, MonoidHom.inr_apply, juxtPerm_apply]
  congr 1
  simp only [finSwap, Equiv.Perm.sumCongr_one_swap]
  rw [Equiv.permCongr_def, Equiv.symm_trans_swap_trans]
  rfl

variable {K} {S : Type*} [CommRing S] [Algebra K S]

/-- The linear extension of the cycle weight to the Hecke algebras at `t = 1`. -/
noncomputable def cycleTraceFamily (p : ℕ → S) (n : ℕ) :
    HeckeAlgebraB K (((1 : Kˣ) : K) - 1) ((1 : Kˣ) : K) n →ₗ[K] S :=
  (Finsupp.linearCombination K (fun σ : Perm (Fin n) => σ.cycleWeight p) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv K).toLinearMap) ∘ₗ
    (permAlgHom K n).toLinearMap

/-- The cycle trace is the linear extension of the cycle weight through the group algebra. -/
theorem cycleTraceFamily_apply (p : ℕ → S) {n : ℕ}
    (x : HeckeAlgebraB K (((1 : Kˣ) : K) - 1) ((1 : Kˣ) : K) n) :
    cycleTraceFamily p n x =
      (permAlgHom K n x).coeff.sum fun σ a => a • σ.cycleWeight p :=
  rfl

/-- **The cycle weights form a trace family.** -/
theorem isTraceFamily_cycleTraceFamily (p : ℕ → S) :
    IsTraceFamily (1 : Kˣ) (cycleTraceFamily (K := K) p) where
  map_one := by
    rw [cycleTraceFamily_apply, map_one, MonoidAlgebra.one_def]
    simp [MonoidAlgebra.coeff_single, Equiv.Perm.cycleWeight_of_isEmpty]
  map_mul_comm n x y := by
    set L := Finsupp.linearCombination K (fun σ : Perm (Fin n) => σ.cycleWeight p) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv K).toLinearMap with hL
    have key : ∀ a b : MonoidAlgebra K (Perm (Fin n)), L (a * b) = L (b * a) := fun a b => by
      induction a using MonoidAlgebra.induction_linear with
      | zero => simp
      | add f g hf hg => rw [add_mul, mul_add, map_add, map_add, hf, hg]
      | single σ a =>
        induction b using MonoidAlgebra.induction_linear with
        | zero => simp
        | add f g hf hg => rw [add_mul, mul_add, map_add, map_add, hf, hg]
        | single τ b =>
          simp [hL, MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_single,
            Equiv.Perm.cycleWeight_mul_comm p σ τ, mul_comm]
    show L (permAlgHom K n (x * y)) = L (permAlgHom K n (y * x))
    rw [map_mul (permAlgHom K n), map_mul (permAlgHom K n), key]
  map_juxt k l x y := by
    set L := fun n => Finsupp.linearCombination K (fun σ : Perm (Fin n) => σ.cycleWeight p) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv K).toLinearMap with hL
    set φ := MonoidAlgebra.mapDomainAlgHom K K ((juxtPerm k l).comp (MonoidHom.inl _ _)) with hφ
    set ψ := MonoidAlgebra.mapDomainAlgHom K K ((juxtPerm k l).comp (MonoidHom.inr _ _)) with hψ
    have key : ∀ a b, L (k + l) (φ a * ψ b) = L k a * L l b := fun a b => by
      induction a using MonoidAlgebra.induction_linear with
      | zero => simp
      | add f g hf hg => simp only [map_add, add_mul, hf, hg]
      | single σ a =>
        induction b using MonoidAlgebra.induction_linear with
        | zero => simp
        | add f g hf hg => simp only [map_add, mul_add, hf, hg]
        | single τ b =>
          simp only [hL, hφ, hψ, LinearMap.comp_apply, LinearEquiv.coe_coe,
            MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single,
            MonoidAlgebra.single_mul_single, MonoidAlgebra.coeffLinearEquiv_apply,
            MonoidAlgebra.coeff_single, Finsupp.linearCombination_single,
            MonoidHom.comp_apply, MonoidHom.inl_apply, MonoidHom.inr_apply, ← map_mul,
            Prod.mk_mul_mk, mul_one, one_mul]
          rw [juxtPerm_apply, Equiv.Perm.cycleWeight_permCongr, Equiv.Perm.cycleWeight_sumCongr,
            smul_mul_smul_comm]
    show L (k + l) (permAlgHom K (k + l) _) = L k (permAlgHom K k x) * L l (permAlgHom K l y)
    rw [map_mul (permAlgHom K (k + l)), permAlgHom_incl, permAlgHom_shift, key]

end ContentRep

end HeckeAlgebraB
