import Canon.Lemmas.QuantumAffine.Expansion
import Canon.Lemmas.QuantumAffine.QCharacterGlue
import Canon.Lemmas.QuantumAffine.RankOne.Character

/-!
# The multiplicities of a rank-one module and the q-character

The proofs work with a module of the quantum loop algebra of `sl₂` as a family of operators on
`V`, and count the dimensions of its joint generalised eigenspaces. The same operators make `V` a
module over the quantum affine algebra of `sl₂`, and these dimensions are the coefficients of its
q-character. The eigenvalues that belong to no monomial do not occur.

The proofs allow any field of characteristic zero. The official quantum affine algebra is over the
complex numbers and its q-characters are those of finite-dimensional modules, so the comparison is
about such modules, with a parameter that is no root of unity.
-/

noncomputable section

open Module QuantumGroup QuantumGroup.QuantumAffine QuantumAffine QuantumAffine.RankOne

namespace Published2.Links.SlTwoQCharacter

variable {r : ℂˣ} {hr : (r : ℂ) - (r : ℂ)⁻¹ ≠ 0} {V : Type*} [AddCommGroup V] [Module ℂ V]
  (S : SlTwoModule r hr V)

/-- The representation of the quantum affine algebra of `sl₂` by the operators of the proofs. -/
def action : QuantumAffine CartanDatum.slTwo r →ₐ[ℂ] End ℂ V :=
  QuantumGroup.QuantumAffine.lift (slTwoGen S.raise S.lower S.imag S.plus S.minus)
    (slTwoGen_rel S.relations S.plus_zero_mul_minus_zero hr)

/-- The Cartan–Drinfeld elements act as the modes of the two series. -/
theorem action_phi (s : ℤˣ) (i : Fin 1) (n : ℕ) :
    action S (phi CartanDatum.slTwo r s i ((s : ℤ) * n)) =
      if s = 1 then S.plus n else S.minus n := by
  rw [action, phi, lift_mk, lift_slTwoGen_freePhi S.relations]

/-- The central element acts as the identity. -/
theorem action_cHalf : action S (cHalf CartanDatum.slTwo r 1) = 1 := by
  simp [action, cHalf, freeC, slTwoGen]

/-- The space `V` as a module over the quantum affine algebra of `sl₂`. -/
abbrev Mod : Type _ := RepModule (action S)

/-- The central element fixes every vector. -/
theorem cHalf_smul (v : Mod S) : cHalf CartanDatum.slTwo r 1 • v = v := by
  rw [RepModule.smul_def, action_cHalf]
  rfl

instance [FiniteDimensional ℂ V] : FiniteDimensional ℂ (Mod S) :=
  inferInstanceAs (FiniteDimensional ℂ V)

/-- The eigenvalues of a monomial, over the two index sets with one node. -/
theorem monomialEigen_eq (m : Fin 1 × ℂˣ →₀ ℤ) :
    monomialEigen slTwoSymmetriser r (nodeExponent 0 m) =
      monomialEigen CartanDatum.slTwo.d r m ∘ nodeIndex 0 := by
  have h := monomialEigen_nodeExponent CartanDatum.slTwo.d r 0 m
  have h1 : r ^ CartanDatum.slTwo.d 0 = r := pow_one r
  rw [h1] at h
  exact h

/-- Every index is one of the node. -/
theorem nodeIndex_surjective : Function.Surjective (nodeIndex (0 : Fin 1)) := fun x => by
  rcases x with ⟨i, n⟩ | ⟨i, n⟩ <;> obtain rfl := Subsingleton.elim i 0
  exacts [⟨.inl ((), n), rfl⟩, ⟨.inr ((), n), rfl⟩]

variable [FiniteDimensional ℂ V]

/-- The ℓ-weight space of a monomial is the joint generalised eigenspace of its eigenvalues. -/
theorem comap_lWeightSpace (m : Fin 1 × ℂˣ →₀ ℤ) :
    (lWeightSpace CartanDatum.slTwo r (Mod S) m).comap (RepModule.of (action S)).toLinearMap =
      S.action.lSpace (monomialEigen slTwoSymmetriser r (nodeExponent 0 m)) := by
  have hq : ∀ i, (qPow CartanDatum.slTwo r i : ℂ) - (qPow CartanDatum.slTwo r i : ℂ)⁻¹ ≠ 0 :=
    fun i => by rwa [qPow_slTwo]
  rw [lWeightSpace_eq_lSpace (cHalf_smul S) hq, monomialEigen_eq]
  refine (nodeIndex_surjective.iInf_comp _).symm.trans (iInf_congr fun x => ?_)
  have hc : (loopAction CartanDatum.slTwo r (Mod S) (cHalf_smul S) hq).cartan (nodeIndex 0 x) =
      S.action.cartan x := by
    rcases x with ⟨_, n⟩ | ⟨_, n⟩
    · exact action_phi S 1 0 n
    · exact action_phi S (-1) 0 n
  rw [hc]
  rfl

/-- The multiplicity of a monomial is the dimension of its ℓ-weight space. -/
theorem mult_eq_finrank (m : Fin 1 × ℂˣ →₀ ℤ) :
    S.mult (monomialEigen slTwoSymmetriser r (nodeExponent 0 m)) =
      finrank ℂ (lWeightSpace CartanDatum.slTwo r (Mod S) m) := by
  rw [SlTwoModule.mult, ← comap_lWeightSpace]
  rfl

/-- For a finite-dimensional complex module and a parameter that is no root of unity, the
coefficients of the q-character are the multiplicities of the proofs. -/
theorem coeff_qCharacter (hq : ¬ IsOfFinOrder r) (m : Fin 1 × ℂˣ →₀ ℤ) :
    (qCharacter CartanDatum.slTwo r (Mod S)).coeff m =
      S.mult (monomialEigen slTwoSymmetriser r (nodeExponent 0 m)) := by
  classical
  have hinj : Function.Injective fun m : Fin 1 × ℂˣ →₀ ℤ =>
      monomialEigen slTwoSymmetriser r (nodeExponent 0 m) :=
    (monomialEigen_injective (fun _ => Nat.one_pos) hq).comp nodeExponent_zero_injective
  have hfin : {m : Fin 1 × ℂˣ →₀ ℤ |
      S.action.lSpace (monomialEigen slTwoSymmetriser r (nodeExponent 0 m)) ≠ ⊥}.Finite :=
    Set.Finite.preimage hinj.injOn (WellFoundedGT.finite_ne_bot_of_iSupIndep
      S.action.iSupIndep_lSpace)
  rw [qCharacter, finsum_congr fun m => by rw [← mult_eq_finrank],
    finsum_eq_sum_of_support_subset _ (s := insert m hfin.toFinset) fun n hn => ?_,
    AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single m]
  · simp
  · intro n _ hn
    simp [hn.symm]
  · simp
  · refine Finset.mem_insert_of_mem (hfin.mem_toFinset.2 fun h => hn ?_)
    change AddMonoidAlgebra.single n (S.mult _) = 0
    rw [(S.mult_eq_zero_iff _).2 h, AddMonoidAlgebra.single_zero]

/-- Eigenvalues that belong to no monomial have multiplicity zero. -/
theorem mult_eq_zero {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (S : SlTwoModule r hr V) (hq : ¬ IsOfFinOrder r) {p : CartanIndex Unit → ℂ}
    (hp : ∀ m : Fin 1 × ℂˣ →₀ ℤ, p ≠ monomialEigen slTwoSymmetriser r (nodeExponent 0 m)) :
    S.mult p = 0 := by
  rw [SlTwoModule.mult_eq_zero_iff]
  by_contra h
  obtain ⟨m, rfl⟩ := S.exists_eq_monomialEigen hq h
  let f : Unit × ℂˣ → Fin 1 × ℂˣ := fun x => (0, x.2)
  have hf : Function.Injective f := fun _ _ h => Prod.ext rfl (Prod.ext_iff.1 h).2
  exact hp (m.mapDomain f) (congrArg _ (Finsupp.ext fun ⟨(), a⟩ =>
    (Finsupp.mapDomain_apply hf m ((), a)).symm))

end Published2.Links.SlTwoQCharacter
