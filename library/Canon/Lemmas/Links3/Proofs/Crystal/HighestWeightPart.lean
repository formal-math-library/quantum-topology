import Canon.Bridge.Proofs.QuantumGroup.HighestWeight
import Canon.Lemmas.Links3.Proofs.Crystal.HighestWeightLattice
import Canon.Lemmas.Links3.Proofs.QuantumGroup.CanonicalBasis
import Canon.Lemmas.QuantumGroup.IntegrableWeightLattice
import Canon.Other.Proofs.QuantumGroup.Crystal.Basic

/-!
# The weight spaces of a highest weight module

For a root datum on `X`, `Canon.RootDatum.highestWeightPart` gives the part of weight `μ` of the
integrable highest weight module `V(λ)` as the sum of the spaces `f_ν v_λ` with
`λ - ∑ ν_j α_j = μ`.  If `X` is a free abelian group, this is the weight space
`QuantumGroup.weightSpace` of the quantum group whose torus consists of the elements `q ^ h` with
`h` in `Hom (X, ℤ)`: the space of the vectors that each `q ^ h` multiplies by `q ^ ⟨h, μ⟩`.

## Main results

* `Published3.Links.HighestWeightPart.map_highestWeightPart`: the two weight spaces agree.
* `Published3.Links.HighestWeightPart.map_highestWeightPart_weightLattice`: the case of the module
  `QuantumGroup.IntegrableModule` of a weight lattice.
-/

noncomputable section

open QuantumGroup QuantumGroup.IntegrableModule

namespace Published3.Links.HighestWeightPart

/-- The parameter `q` of `ℚ(q)`, as a unit. -/
abbrev q : (RatFunc ℚ)ˣ := Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero

variable {I : Type*} {C : CartanDatum I}

/-- The isomorphism of the two forms of `V(λ)` takes the space `f_ν v_λ` onto the space
`f_ν v_λ`. -/
theorem map_map_weightSpace (n : I → ℕ) (ν : I →₀ ℕ) :
    ((Canon.NegativeHalf.weightSpace ν).map
        (Canon.QuantumGroup.projHighestWeight C.toOther n)).map
        (RootForm.ofOther C n).toLinearMap = Carrier.weightSpace C n ν := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨_, (CanonicalBasis.ofOther_mem_weightSpace_iff C ν x).2 hx,
      RootForm.ofOther_proj C n x⟩
  · rintro _ ⟨P, hP, rfl⟩
    obtain ⟨x, rfl⟩ := (LusztigAlgebraB.ofOther C).surjective P
    exact ⟨_, ⟨x, (CanonicalBasis.ofOther_mem_weightSpace_iff C ν x).1 hP, rfl⟩,
      RootForm.ofOther_proj C n x⟩

variable {X : Type*} [AddCommGroup X] (R : Canon.RootDatum C.toOther X)

/-- The lattice data of the quantum group of a root datum on `X` whose torus consists of the
elements `q ^ h` with `h` in `Hom (X, ℤ)`. -/
def torusDatum : LatticeDatum C (X →+ ℤ) :=
  LatticeDatum.mk (fun i => C.d i • (R.coroot i).toAddMonoidHom)
    (fun i => AddMonoidHom.eval (R.root i)) fun i j => by
      rw [AddMonoidHom.eval_apply_apply, AddMonoidHom.smul_apply, nsmul_eq_mul]
      exact congrArg _ (R.coroot_root i j)

variable (lam : {x : X // R.IsDominant x})

/-- The element `d_i h_i` of the torus takes the value `d_i ⟨h_i, λ⟩` on `λ`. -/
theorem eval_root (i : I) : AddMonoidHom.eval (lam : X) ((torusDatum R).root i) =
    (C.d i : ℤ) * (R.dominantValues lam i : ℕ) := by
  rw [R.coe_dominantValues]
  exact nsmul_eq_mul _ _

/-- The weight `h ↦ ⟨h, λ⟩ - ∑ ν_j ⟨h, α_j⟩` is the pairing with `λ - ∑ ν_j α_j`. -/
theorem eval_sub_natRootHom (ν : I →₀ ℕ) :
    AddMonoidHom.eval ((lam : X) - R.natRootHom ν) =
      AddMonoidHom.eval (lam : X) - ν.sum fun j k => (k : ℤ) • (torusDatum R).pairing j := by
  rw [map_sub, Canon.RootDatum.natRootHom, Canon.RootDatum.rootHom,
    Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (fun j => zero_smul ℤ (R.root j)),
    map_finsuppSum]
  simp only [map_zsmul]
  rfl

/-- **Weight spaces of a highest weight module.**  For a root datum on a free abelian group `X`, the
isomorphism of the two forms of `V(λ)` takes the part of weight `μ` onto the space of the vectors
that each `q ^ h`, `h` in `Hom (X, ℤ)`, multiplies by `q ^ ⟨h, μ⟩`. -/
theorem map_highestWeightPart [Module.Free ℤ X] (μ : X) :
    letI := uqModule C (R.dominantValues lam) (torusDatum R) (eval_root R lam)
    haveI := uqModule_isScalarTower C (R.dominantValues lam) (torusDatum R) (eval_root R lam)
    (R.highestWeightPart lam μ).map (RootForm.ofOther C (R.dominantValues lam)).toLinearMap =
      weightSpace q (torusDatum R) (Carrier C (R.dominantValues lam)) (AddMonoidHom.eval μ) := by
  classical
  let _ := uqModule C (R.dominantValues lam) (torusDatum R) (eval_root R lam)
  have _ := uqModule_isScalarTower C (R.dominantValues lam) (torusDatum R) (eval_root R lam)
  let f (μ : X) := ⨆ (ν : I →₀ ℕ) (_ : (lam : X) - R.natRootHom ν = μ),
    Carrier.weightSpace C (R.dominantValues lam) ν
  let g (μ : X) := weightSpace q (torusDatum R) (Carrier C (R.dominantValues lam))
    (AddMonoidHom.eval μ)
  have hg : iSupIndep g := (iSupIndep_weightSpace mk0_X_pow_ne_one).comp fun x y hxy => by
    by_contra hne
    obtain ⟨h, hh⟩ := WeightLattice.exists_apply_ne_zero (sub_ne_zero.2 hne)
    exact hh (by rw [map_sub, sub_eq_zero]; exact DFunLike.congr_fun hxy h)
  have hf : iSup f = ⊤ := eq_top_iff.2 <| le_of_eq_of_le
    (isInternal_weightSpace C (R.dominantValues lam)).submodule_iSup_eq_top.symm <|
    iSup_le fun ν => le_iSup_of_le _ (le_iSup₂_of_le ν rfl le_rfl)
  have hfg : f ≤ g := fun μ => iSup₂_le fun ν hν => by
    simp only [g, ← hν, eval_sub_natRootHom]
    exact weightSpace_le_uq_weightSpace C _ (torusDatum R) (eval_root R lam) ν
  refine Eq.trans ?_ (congrFun ((hg.le_iff_eq_of_iSup_eq_top hf).1 hfg) μ)
  simp only [f, Canon.RootDatum.highestWeightPart, Submodule.map_iSup, map_map_weightSpace]

/-- **Weight spaces of the module `V(λ)` of a weight lattice.**  The isomorphism of the two forms of
`V(λ)` takes the part of weight `μ` onto the weight space of weight `μ`. -/
theorem map_highestWeightPart_weightLattice {P : Type*} [AddCommGroup P] (W : WeightLattice C P)
    (lam : P) (hlam : W.IsDominant lam) (μ : P) :
    ((C.rootDatum W.root W.coroot W.coroot_root).highestWeightPart ⟨lam, hlam⟩ μ).map
        (HighestWeightLattice.ofOther W lam hlam).toLinearMap =
      weightSpace q W.torusDatum (IntegrableModule W lam hlam) (AddMonoidHom.eval μ) :=
  haveI := W.free
  map_highestWeightPart (C.rootDatum W.root W.coroot W.coroot_root) ⟨lam, hlam⟩ μ

end Published3.Links.HighestWeightPart
