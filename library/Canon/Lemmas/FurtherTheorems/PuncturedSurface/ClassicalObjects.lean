/-
Representations of a reductive group from its quantum group at `q = 1`.
-/
import Canon.Lemmas.Lie.AutomaticSerre
import Canon.Lemmas.FurtherTheorems.PuncturedSurface.ExtremalObjects
import Canon.Lemmas.FurtherTheorems.PuncturedSurface.LowestCoefficient
import Canon.Lemmas.QuantumGroup.FrobeniusInvariants
import Canon.Lemmas.QuantumGroup.IdempotentedCommutation

/-!
# Coefficients of given lowest weight

A finite-dimensional representation of the quantum group at `q = 1` is one of the group.  So an
antidominant weight is the lowest weight of a representation.

## Main results

* `FurtherTheorems.PuncturedSurface.exists_isLowestCoefficient`.
-/

open QuantumGroup QuantumGroup.ReductiveDatum ChainFactorization

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FurtherTheorems.PuncturedSurface

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ}

section Action

variable (V : LusztigRep G ℂ 1)

/-- The operator of `h_μ`. -/
def classicalH (μ : Λ →+ ℤ) : Module.End ℂ V.V :=
  V.degreeScale fun x => (μ x : ℂ)

/-- The operator of `e_i`. -/
def classicalE (i : I) : Module.End ℂ V.V :=
  V.ρ (RestrictedUq.E G.latticeDatum ℂ 1 i 1)

/-- The operator of `f_i`. -/
def classicalF (i : I) : Module.End ℂ V.V :=
  V.ρ (RestrictedUq.F G.latticeDatum ℂ 1 i 1)

/-- `H_μ` acts on the weight `x` by `⟨x, μ⟩`. -/
theorem classicalH_apply (μ : Λ →+ ℤ) {x : Λ} {v : V.V} (hv : v ∈ V.weight x) :
    classicalH V μ v = (μ x : ℂ) • v :=
  V.degreeScale_of_mem _ hv

/-- The operators `H_μ` commute. -/
theorem lie_classicalH (μ ν : Λ →+ ℤ) : ⁅classicalH V μ, classicalH V ν⁆ = 0 :=
  V.linearMap_ext fun x v hv => by
    rw [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, Module.End.mul_apply,
      Module.End.mul_apply, classicalH_apply V ν hv, classicalH_apply V μ hv, map_smul, map_smul,
      classicalH_apply V ν hv, classicalH_apply V μ hv, smul_comm, sub_self, LinearMap.zero_apply]

/-- The bracket of `H_μ` and `E_i`. -/
theorem lie_classicalH_E (μ : Λ →+ ℤ) (i : I) :
    ⁅classicalH V μ, classicalE V i⁆ = (μ (G.root i) : ℂ) • classicalE V i :=
  V.linearMap_ext fun x v hv => by
    have h := V.E_mem i 1 x v hv
    rw [one_smul] at h
    rw [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, Module.End.mul_apply,
      Module.End.mul_apply, classicalH_apply V μ hv, map_smul, LinearMap.smul_apply]
    change classicalH V μ (V.ρ _ v) - _ = _
    rw [classicalH_apply V μ h]
    change _ • classicalE V i v - _ = _
    rw [← sub_smul, map_add, Int.cast_add, add_sub_cancel_left]

/-- The bracket of `H_μ` and `F_i`. -/
theorem lie_classicalH_F (μ : Λ →+ ℤ) (i : I) :
    ⁅classicalH V μ, classicalF V i⁆ = -((μ (G.root i) : ℂ) • classicalF V i) :=
  V.linearMap_ext fun x v hv => by
    have h := V.F_mem i 1 x v hv
    rw [one_smul] at h
    rw [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, Module.End.mul_apply,
      Module.End.mul_apply, classicalH_apply V μ hv, map_smul, LinearMap.neg_apply,
      LinearMap.smul_apply]
    change classicalH V μ (V.ρ _ v) - _ = _
    rw [classicalH_apply V μ h]
    change _ • classicalF V i v - _ = _
    rw [← sub_smul, ← neg_smul, map_sub, Int.cast_sub, sub_sub_cancel_left]

/-- The bracket of `E_i` and `F_i`. -/
theorem lie_classicalE_F (i : I) : ⁅classicalE V i, classicalF V i⁆ = classicalH V (G.coroot i) :=
  V.linearMap_ext fun x v hv => by
    rw [LieRing.of_associative_ring_bracket, classicalE, classicalF, ← map_mul, ← map_mul,
      ← map_sub, RestrictedUq.E_mul_F_sub, V.kBinomial_apply i 0 1 x v hv, classicalH_apply V _ hv,
      one_pow, add_zero, (qBinomialInt_zero_and_one _ _).2]
    congr 1
    simp [QuantumGroup.qInt, ← Int.cast_mul, Int.sign_mul_abs]

/-- `E_i` and `F_j` commute for `i ≠ j`. -/
theorem lie_classicalE_F_of_ne {i j : I} (hij : i ≠ j) : ⁅classicalE V i, classicalF V j⁆ = 0 := by
  rw [LieRing.of_associative_ring_bracket, classicalE, classicalF, ← map_mul, ← map_mul,
    (RestrictedUq.commute_E_F G.latticeDatum ℂ 1 hij _ _).eq, sub_self]

variable [FiniteDimensional ℂ V.V]

/-- The Serre relation of `E_i` and `E_j`. -/
theorem serre_classicalE {i j : I} (hij : i ≠ j) :
    (LieAlgebra.ad ℂ (Module.End ℂ V.V) (classicalE V i) ^ G.cartan.serreExp i j)
      (classicalE V j) = 0 := by
  have ha := G.cartan.cartan_nonpos i j hij
  rw [show G.cartan.serreExp i j = (-G.cartan.cartan i j).toNat + 1 by
    rw [CartanDatum.serreExp]; omega]
  have hn : (G.cartan.cartan i j : ℂ) = -((-G.cartan.cartan i j).toNat : ℂ) := by
    rw [← Int.cast_natCast, ← Int.cast_neg, Int.toNat_of_nonneg (by omega), neg_neg]
  refine LieAlgebra.ad_pow_succ_eq_zero_of_sl2 (lie_classicalE_F V i) ?_ ?_ ?_ ?_
  · rw [lie_classicalH_E, G.coroot_root, G.cartan.cartan_diag, Int.cast_ofNat]
  · rw [lie_classicalH_F, G.coroot_root, G.cartan.cartan_diag, Int.cast_ofNat]
  · rw [← lie_skew, lie_classicalE_F_of_ne V hij.symm, neg_zero]
  · rw [lie_classicalH_E, G.coroot_root, hn, neg_smul]

/-- The Serre relation of `F_i` and `F_j`. -/
theorem serre_classicalF {i j : I} (hij : i ≠ j) :
    (LieAlgebra.ad ℂ (Module.End ℂ V.V) (classicalF V i) ^ G.cartan.serreExp i j)
      (classicalF V j) = 0 := by
  have ha := G.cartan.cartan_nonpos i j hij
  rw [show G.cartan.serreExp i j = (-G.cartan.cartan i j).toNat + 1 by
    rw [CartanDatum.serreExp]; omega]
  have hn : (G.cartan.cartan i j : ℂ) = -((-G.cartan.cartan i j).toNat : ℂ) := by
    rw [← Int.cast_natCast, ← Int.cast_neg, Int.toNat_of_nonneg (by omega), neg_neg]
  refine LieAlgebra.ad_pow_succ_eq_zero_of_sl2 (E := classicalF V i) (F := classicalE V i)
    (H := -classicalH V (G.coroot i)) ?_ ?_ ?_ ?_ ?_
  · rw [← lie_skew, lie_classicalE_F]
  · rw [neg_lie, lie_classicalH_F, G.coroot_root, G.cartan.cartan_diag, Int.cast_ofNat, neg_neg]
  · rw [neg_lie, lie_classicalH_E, G.coroot_root, G.cartan.cartan_diag, Int.cast_ofNat]
  · exact lie_classicalE_F_of_ne V hij
  · rw [neg_lie, lie_classicalH_F, G.coroot_root, neg_neg, hn, neg_smul]

/-- The action of `U(𝔤)` on a finite-dimensional representation of the quantum group at `q = 1`. -/
def classicalAction : G.envelopingAlgebra ℂ →ₐ[ℂ] Module.End ℂ V.V :=
  envelopingAlgebra.lift G ℂ (lieAlgebra.lift G
    { toFun := classicalH V
      map_zero' := V.linearMap_ext fun x v hv => by
        rw [classicalH_apply V 0 hv, AddMonoidHom.zero_apply, Int.cast_zero, zero_smul,
          LinearMap.zero_apply]
      map_add' := fun μ ν => V.linearMap_ext fun x v hv => by
        rw [LinearMap.add_apply, classicalH_apply V _ hv, classicalH_apply V μ hv,
          classicalH_apply V ν hv, AddMonoidHom.add_apply, Int.cast_add, add_smul] }
    (classicalE V) (classicalF V) (lie_classicalH V) (lie_classicalH_E V) (lie_classicalH_F V)
    (lie_classicalE_F V) (fun _ _ => lie_classicalE_F_of_ne V) (fun _ _ => serre_classicalE V)
    fun _ _ => serre_classicalF V)

/-- The weight spaces of the object lie in those of its Lie algebra action. -/
theorem weight_le_weightSpace (x : Λ) :
    V.weight x ≤ envelopingAlgebra.weightSpace G ℂ (classicalAction V) x := fun v hv =>
  envelopingAlgebra.mem_weightSpace.2 fun μ => by
    rw [classicalAction, envelopingAlgebra.lift_ι, lieAlgebra.lift_h]
    exact classicalH_apply V μ hv

/-- The weight spaces of the object are those of its Lie algebra action. -/
theorem weightSpace_classicalAction (x : Λ) :
    envelopingAlgebra.weightSpace G ℂ (classicalAction V) x = V.weight x :=
  le_antisymm (Submodule.le_of_le_of_iSupIndep (weight_le_weightSpace V) V.iSup_weight
    (envelopingAlgebra.iSupIndep_weightSpace _) x) (weight_le_weightSpace V x)

end Action

/-- **An antidominant weight is the lowest weight of a coefficient.** -/
theorem exists_isLowestCoefficient {x : Λ} (hx : ∀ i, G.coroot i x ≤ 0) :
    ∃ c : ClassicalFunctions G, IsLowestCoefficient x c := by
  obtain ⟨V, v, hV, hv, h0⟩ := exists_isBottom G 1 hx
  obtain ⟨φ, hφ, h1⟩ := exists_form_eq_one hv h0
  have hfin : FiniteDimensional ℂ V.obj.V := V.property.1
  let W : ClassicalRep G ℂ :=
    { V := V.obj.V
      ρ := classicalAction V.obj
      locallyFinite := fun _ =>
        ⟨⊤, Submodule.mem_top, inferInstance, fun _ _ _ => Submodule.mem_top⟩
      iSup_weightSpace := by simp_rw [weightSpace_classicalAction, V.obj.iSup_weight] }
  have hW : ∀ y, envelopingAlgebra.weightSpace G ℂ W.ρ y = V.obj.weight y :=
    weightSpace_classicalAction V.obj
  have : Module.Finite ℂ W.V := hfin
  exact ⟨ClassicalFunctions.coeff W v φ, W, hfin, v, φ, by rw [hW]; exact hv, h1,
    fun y hy u hu => hφ y hy u (by rwa [← hW]), fun ν hν hν0 => by rw [hW]; exact hV ν hν hν0, rfl⟩

end FurtherTheorems.PuncturedSurface

end
