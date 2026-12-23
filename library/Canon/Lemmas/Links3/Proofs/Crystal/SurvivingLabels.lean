/-
The labels of the basis of a Weyl module and the part of `B(∞)` that survives in `V(λ)`.
-/
import Canon.Lemmas.Links3.Crystal.GlobalElement
import Canon.Lemmas.Links3.Proofs.QuantumGroup.LowBasis
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylModuleGlobal
import Canon.Published3.Crystal.Surviving

/-!
# The labels of the basis of a Weyl module

The proofs use a basis of the Weyl module of highest weight `λ` that consists of the vectors
`G(b)* v_λ`, where `*` is the anti-involution of Lusztig's algebra `f` that fixes the generators and
`b` runs over the labels `Canon.LusztigSpecialisation.weylLabels`.  Because `*` permutes the global
crystal basis of `f`, each `G(b)*` is `G(b')` for one `b'` in `B(∞)`.  The `b'` of these labels are
the members of `B(∞)` that survive in the integrable module `V(λ)`.

## Main definitions and results

* `Published3.Links.SurvivingLabels.labelEquiv`: the bijection `b ↦ b'`.
* `Published3.Links.SurvivingLabels.image_weylLabels`: it takes the labels of the basis onto the
  part of `B(∞)` that survives in `V(λ)`.
-/

noncomputable section

open QuantumGroup QuantumGroup.IntegrableModule
open Canon.NegativeHalf (GlobalLabel revGlobal)

namespace Published3.Links.SurvivingLabels

variable {I : Type*} (C : CartanDatum I)

/-- Different members of `B(∞)` have different elements `G(b)`. -/
theorem injective_globalElement :
    Function.Injective (BasisCrystal.globalElement (C := C)) := by
  intro b b' h
  obtain ⟨-, -, x, hx, hb⟩ := (BasisCrystal.eq_globalElement_iff b _).1 rfl
  obtain ⟨-, -, y, hy, hb'⟩ := (BasisCrystal.eq_globalElement_iff b' _).1 rfl
  rw [h, ← hy] at hx
  exact Subtype.ext (by rw [← hb, ← hb', Subtype.ext hx])

/-- The elements `G(b)` are the members of Lusztig's canonical basis. -/
theorem range_globalElement :
    Set.range (BasisCrystal.globalElement (C := C)) = LusztigAlgebraB.canonicalBasis C := by
  rw [LusztigAlgebraB.canonicalBasis_eq_globalBasis (RootForm.loopOutput C)
    (LusztigAlgebraB.globalInv C), ← LusztigAlgebraB.integralGlobalBasis_eq_globalBasis]
  ext G
  constructor
  · rintro ⟨b, rfl⟩
    obtain ⟨h1, h2, x, hx, hb⟩ := (BasisCrystal.eq_globalElement_iff b _).1 rfl
    exact ⟨h1, hx ▸ x.2, h2, x, hx, hb ▸ b.2⟩
  · rintro ⟨h1, -, h2, x, rfl, hb⟩
    exact ⟨⟨_, hb⟩, ((BasisCrystal.eq_globalElement_iff ⟨_, hb⟩ _).2 ⟨h1, h2, x, rfl, rfl⟩).symm⟩

/-- Different labels have different reversed global elements. -/
theorem injective_revGlobal :
    Function.Injective fun b : GlobalLabel C.toOther =>
      LusztigAlgebraB.ofOther C (revGlobal b) := by
  have h := ((Canon.QuantumGroup.crystalLabelling C.toOther).isNearlyOrthonormal_globalVec
    (Canon.QuantumGroup.crystalLabelling_isCompatible C.toOther)).linearIndependent.injective
  exact (LusztigAlgebraB.ofOther C).injective.comp
    (Function.Injective.comp (Function.LeftInverse.injective Canon.NegativeHalf.rev_rev) h)

/-- The reversed global elements are the members of Lusztig's canonical basis. -/
theorem range_revGlobal :
    Set.range (fun b : GlobalLabel C.toOther => LusztigAlgebraB.ofOther C (revGlobal b)) =
      LusztigAlgebraB.canonicalBasis C := by
  ext x
  rw [← star_mem_canonicalBasis_iff, ← CanonicalBasis.image_canonicalBasis,
    CanonicalBasis.canonicalBasis_eq_range, ← Set.range_comp]
  refine exists_congr fun b => ?_
  have h : LusztigAlgebraB.ofOther C (revGlobal b) = _ := CanonicalBasis.ofOther_rev C _
  beta_reduce
  rw [h]
  exact ⟨fun h => by rw [← h, LusztigAlgebraB.star_star]; rfl, fun h => by
    rw [← LusztigAlgebraB.star_star C x, ← h]; rfl⟩

/-- The bijection of the labels of the proofs with the members of `B(∞)` that takes a label to the
class of its reversed global element. -/
def labelEquiv : GlobalLabel C.toOther ≃ LusztigAlgebraB.crystal C :=
  (Equiv.ofInjective _ (injective_revGlobal C)).trans <|
    (Equiv.setCongr ((range_revGlobal C).trans (range_globalElement C).symm)).trans
      (Equiv.ofInjective _ (injective_globalElement C)).symm

/-- The reversed global element of a label is the official element `G(b)` of its class `b`. -/
theorem globalElement_labelEquiv (b : GlobalLabel C.toOther) :
    BasisCrystal.globalElement (labelEquiv C b) = LusztigAlgebraB.ofOther C (revGlobal b) := by
  simp [labelEquiv, Equiv.apply_ofInjective_symm]

variable {C}

/-- The vector `G(b)* v_λ` vanishes exactly when `b` is not a label of the basis. -/
theorem proj_revGlobal_eq_zero_iff {D : Canon.CartanDatum I} (n : I → ℕ) (b : GlobalLabel D) :
    Canon.QuantumGroup.projHighestWeight D n (revGlobal b) = 0 ↔
      b ∉ Canon.LusztigSpecialisation.weylLabels D n := by
  refine ⟨fun h hb => ?_, fun hb => ?_⟩
  · have h0 := ((Canon.QuantumGroup.crystalLabelling D).linearIndependent_proj_rev_globalVec
      (Canon.QuantumGroup.crystalLabelling_isCompatible D) n).ne_zero ⟨b, hb⟩
    exact h0 h
  · exact (Canon.QuantumGroup.crystalLabelling D).projHighestWeight_rev_globalVec
      (Canon.QuantumGroup.crystalLabelling_isCompatible D) hb

variable {P : Type*} [AddCommGroup P] (W : WeightLattice C P) (lam : P)
  (hlam : W.IsDominant lam)

/-- **The labels agree**: the bijection takes the labels of the basis `G(b)* v_λ` of the Weyl module
onto the part of `B(∞)` that survives in `V(λ)`. -/
theorem image_weylLabels :
    labelEquiv C '' Canon.LusztigSpecialisation.weylLabels C.toOther (labels W lam) =
      BasisCrystal.surviving W lam hlam := by
  rw [Equiv.image_eq_preimage_symm]
  ext b
  obtain ⟨c, rfl⟩ := (labelEquiv C).surjective b
  have h : BasisCrystal.globalElement (labelEquiv C c) • vector W lam hlam = 0 ↔
      Canon.QuantumGroup.projHighestWeight C.toOther (labels W lam) (revGlobal c) = 0 := by
    rw [globalElement_labelEquiv, ← LinearEquiv.map_eq_zero_iff (RootForm.ofOther C _),
      RootForm.ofOther_proj]
    rfl
  rw [Set.mem_preimage, Equiv.symm_apply_apply, BasisCrystal.surviving, Set.mem_ofPred_eq, ne_eq, h]
  rw [proj_revGlobal_eq_zero_iff, not_not]

end Published3.Links.SurvivingLabels
