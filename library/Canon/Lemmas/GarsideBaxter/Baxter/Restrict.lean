import Canon.Lemmas.GarsideBaxter.Baxter.PlusSeries
import Canon.Lemmas.GarsideBaxter.Borel.WeightSpaces
import Canon.QuantumGroup.QuantumAffineBorelClasses

/-!
# Restrictions of type 1 modules to the Borel algebra

The restriction of a finite-dimensional type 1 module to the Borel algebra is an object of
category `O`: its weights are the finitely many `ȳ = (q_i ^ y_i)_i` and it is the sum of these
weight spaces. An element of the Borel algebra acts on it as on the module.

## Main statements

* `GarsideBaxter.Baxter.smul_toRestrict`
* `GarsideBaxter.Baxter.isCategoryO_restrict`
-/

open Module QuantumGroup QuantumGroup.QuantumAffine
open scoped ModuleCat

namespace GarsideBaxter.Baxter

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  (V : TypeOneModule C q)

omit [Fintype I] [DecidableEq I] in
/-- The quantum loop algebra acts on a type 1 module as the quantum affine algebra. -/
theorem loopEnd_toLoop_apply (u : QuantumAffine C q) (v : V) :
    V.loopEnd (toLoop C q u) v = u • v :=
  LinearMap.congr_fun (RingQuot.liftAlgHom_mkAlgHom_apply ℂ _ _ u) v

/-- The vectors of a type 1 module as vectors of its restriction. -/
noncomputable def toRestrict : V ≃ₗ[ℂ] Borel.restrict C q V where
  toFun v := v
  invFun v := v
  map_add' _ _ := rfl
  map_smul' c v := by
    change c • v = V.loopEnd (algebraMap ℂ (QuantumLoop C q) c) v
    rw [AlgHom.commutes]
    rfl

/-- An element of the Borel algebra acts on the restriction as on the module. -/
theorem smul_toRestrict (u : QuantumAffine C q) (h : toLoop C q u ∈ borel C q) (v : V) :
    (⟨_, h⟩ : borel C q) • toRestrict V v = toRestrict V (u • v) :=
  loopEnd_toLoop_apply V u v

/-- The weight space of a weight of the restriction consists of the vectors on which the `k_i`
of the module act by it. -/
theorem mem_weightSpace_restrict (ω : I → ℂˣ) (v : V) :
    toRestrict V v ∈ Borel.weightSpace C q (Borel.restrict C q V) ω ↔
      ∀ i, QuantumAffine.k C q 1 i • v = (ω i : ℂ) • v := by
  rw [Borel.weightSpace, Submodule.mem_iInf]
  refine forall_congr' fun i => ?_
  rw [End.mem_eigenspace_iff]
  change Borel.k C q 1 i • toRestrict V v = _ ↔ _
  rw [show Borel.k C q 1 i • toRestrict V v = toRestrict V (QuantumAffine.k C q 1 i • v) from
    smul_toRestrict V _ _ v, ← map_smul]
  exact (toRestrict V).injective.eq_iff

/-- The weight space of weight `ȳ` of the restriction is the weight space of weight `y`. -/
theorem weightSpace_restrict (y : I → ℤ) :
    Borel.weightSpace C q (Borel.restrict C q V) (Borel.weightCharacter C q y) =
      (QuantumAffine.weightSpace C q V y).map
        (toRestrict V : V →ₗ[ℂ] Borel.restrict C q V) := by
  ext w
  obtain ⟨v, rfl⟩ := (toRestrict V).surjective w
  rw [mem_weightSpace_restrict, Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
  rfl

/-- The weight spaces of the restriction span it. -/
theorem iSup_weightSpace_restrict :
    ⨆ ω, Borel.weightSpace C q (Borel.restrict C q V) ω = ⊤ := by
  refine eq_top_iff.2 fun w _ => ?_
  obtain ⟨v, rfl⟩ := (toRestrict V).surjective w
  have hv : v ∈ ⨆ y, QuantumAffine.weightSpace C q V y := V.typeOne.2.symm ▸ Submodule.mem_top
  refine (iSup_le fun y u hu => ?_ : _ ≤ (⨆ ω, Borel.weightSpace C q (Borel.restrict C q V) ω).comap
    (toRestrict V : V →ₗ[ℂ] Borel.restrict C q V)) hv
  rw [Submodule.mem_comap, LinearEquiv.coe_coe]
  exact Submodule.mem_iSup_of_mem (p := Borel.weightSpace C q (Borel.restrict C q V))
    (Borel.weightCharacter C q y) ((mem_weightSpace_restrict V _ u).2 hu)

/-- The weights of the restriction lie in the weight lattice. -/
theorem exists_eq_weightCharacter_of_weightSpace_restrict_ne_bot {ω : I → ℂˣ}
    (h : Borel.weightSpace C q (Borel.restrict C q V) ω ≠ ⊥) :
    ∃ y : I → ℤ, ω = Borel.weightCharacter C q y := by
  by_contra hω
  push Not at hω
  have hle : ⊤ ≤ ⨆ ν, ⨆ (_ : ν ≠ ω), Borel.weightSpace C q (Borel.restrict C q V) ν :=
    fun w _ => by
    obtain ⟨v, rfl⟩ := (toRestrict V).surjective w
    have hv : v ∈ ⨆ y, QuantumAffine.weightSpace C q V y := V.typeOne.2.symm ▸ Submodule.mem_top
    refine (iSup_le fun y u hu => ?_ : _ ≤ (⨆ ν, ⨆ (_ : ν ≠ ω),
      Borel.weightSpace C q (Borel.restrict C q V) ν).comap
        (toRestrict V : V →ₗ[ℂ] Borel.restrict C q V)) hv
    rw [Submodule.mem_comap, LinearEquiv.coe_coe]
    exact Submodule.mem_iSup_of_mem
      (p := fun ν => ⨆ (_ : ν ≠ ω), Borel.weightSpace C q (Borel.restrict C q V) ν)
      (Borel.weightCharacter C q y)
      (Submodule.mem_iSup_of_mem (hω y).symm ((mem_weightSpace_restrict V _ u).2 hu))
  exact h (eq_bot_iff.2 fun w hw =>
    (GarsideBaxter.Borel.iSupIndep_weightSpace C q (Borel.restrict C q V) ω).le_bot
      ⟨hw, hle Submodule.mem_top⟩)

/-- **The restriction of a type 1 module is an object of category `O`.** -/
theorem isCategoryO_restrict : Borel.IsCategoryO C q (Borel.restrict C q V) := by
  have : Module.Finite ℂ (Borel.restrict C q V) :=
    Module.Finite.equiv (M := V.carrier) (toRestrict V)
  refine ⟨iSup_weightSpace_restrict V, fun ω => inferInstance,
    (WellFoundedGT.finite_ne_bot_of_iSupIndep
      (GarsideBaxter.Borel.iSupIndep_weightSpace C q (Borel.restrict C q V))).toFinset,
    fun ω hω => ⟨ω, (Set.Finite.mem_toFinset _).2 hω, 0, by simp⟩⟩

end GarsideBaxter.Baxter
