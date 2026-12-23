import Canon.Lemmas.LieSuper.Duflo.Coderivation
import Canon.Lemmas.LieSuper.Duflo.Degree
import Canon.Lemmas.LieSuper.SymmetricAlgebra

/-!
# The adjoint action on the symmetric algebra and the coproduct

For a linear map `v : U(h) → h` of parity `p` (it sends the elements of degree `i` to elements
of degree `i + p`), the map `D c = ∑ ι (v c') * c''` of `coderOf` is a coderivation of parity
`p`: `Δ (D c) = ∑ D c' ⊗ c'' + (-1)^(p |c'|) c' ⊗ D c''`, and it commutes with the parity
automorphism up to the sign `(-1)^p`.  The adjoint action of a homogeneous element `z` of a Lie
superalgebra `h` on the symmetric algebra `S(h)` is of this kind, with `v c = [z, c₁]` for the
component `c₁` of degree one of `c`; it preserves the degree.

* `LieSuper.UniversalEnveloping.comul_coderOf_of_parity`,
  `LieSuper.UniversalEnveloping.coderOf_parityHom_of_parity`: the general statements.
* `LieSuper.UniversalEnveloping.degreeComp_coderOf_comp_linearPart`: for a zero bracket, the map
  `coderOf` of a map that factors through the component of degree one preserves the degree.
* `LieSuper.adjointActionₗ`: the adjoint action as a linear map in the element of `h`.
* `LieSuper.comul_adjointAction`, `LieSuper.adjointAction_parityHom`,
  `LieSuper.degreeComp_adjointAction`, `LieSuper.linearPart_adjointAction'`: the adjoint
  action.
-/

namespace LieSuper

open scoped TensorProduct

namespace UniversalEnveloping

section Parity

variable {k : Type*} [Field k] {M : Type*} [AddCommGroup M] [Module k M]
  {h : LieSuperalgebraB k M}

/-- The coproduct of `ι (v a) * b` for a map `v` of parity `p`, as a linear function of
`a ⊗ b`. -/
private theorem comul_mul'_map_of_parity (v : UniversalEnveloping h →ₗ[k] M) (p : ZMod 2)
    (hv : ∀ (i : ZMod 2) (a : UniversalEnveloping h), a ∈ part h i → v a ∈ h.part (i + p))
    (t : UniversalEnveloping h ⊗[k] UniversalEnveloping h) :
    comul h (LinearMap.mul' k (UniversalEnveloping h)
        (TensorProduct.map (ι h ∘ₗ v) LinearMap.id t)) =
      TensorProduct.map (LinearMap.mul' k (UniversalEnveloping h) ∘ₗ
          TensorProduct.map (ι h ∘ₗ v) LinearMap.id) LinearMap.id
        ((TensorProduct.assoc k _ _ _).symm (TensorProduct.map LinearMap.id (comul h) t)) +
      TensorProduct.map ((parityHom h).toLinearMap ^ p.val)
          (LinearMap.mul' k (UniversalEnveloping h) ∘ₗ
            TensorProduct.map (ι h ∘ₗ v) LinearMap.id)
        (TensorProduct.assoc k _ _ _ (TensorProduct.map (signedSwap h) LinearMap.id
          ((TensorProduct.assoc k _ _ _).symm (TensorProduct.map LinearMap.id (comul h) t)))) := by
  have key : (comul h ∘ₗ LinearMap.mul' k (UniversalEnveloping h) ∘ₗ
        TensorProduct.map (ι h ∘ₗ v) LinearMap.id) =
      TensorProduct.map (LinearMap.mul' k (UniversalEnveloping h) ∘ₗ
          TensorProduct.map (ι h ∘ₗ v) LinearMap.id) LinearMap.id ∘ₗ
        (TensorProduct.assoc k _ _ _).symm.toLinearMap ∘ₗ
          TensorProduct.map LinearMap.id (comul h) +
      TensorProduct.map ((parityHom h).toLinearMap ^ p.val)
          (LinearMap.mul' k (UniversalEnveloping h) ∘ₗ
            TensorProduct.map (ι h ∘ₗ v) LinearMap.id) ∘ₗ
        (TensorProduct.assoc k _ _ _).toLinearMap ∘ₗ
          TensorProduct.map (signedSwap h) LinearMap.id ∘ₗ
            (TensorProduct.assoc k _ _ _).symm.toLinearMap ∘ₗ
              TensorProduct.map LinearMap.id (comul h) := by
    refine tensor_ext_of_mem_part (g := h) fun i j a b ha _ => ?_
    simp only [LinearMap.comp_apply, LinearMap.add_apply, TensorProduct.map_tmul,
      LinearMap.id_apply, LinearMap.mul'_apply, LinearEquiv.coe_coe]
    rw [comul_ι_mul (hv i a ha)]
    congr 1
    · generalize comul h b = s
      induction s using TensorProduct.induction_on with
      | zero => simp
      | tmul b' b'' => simp
      | add s s' hs hs' => simp only [map_add, TensorProduct.tmul_add, hs, hs']
    · have h2 : TensorProduct.map ((parityHom h).toLinearMap ^ (i + p).val)
            (LinearMap.mulLeft k (ι h (v a))) =
          TensorProduct.map ((parityHom h).toLinearMap ^ p.val)
              (LinearMap.mul' k (UniversalEnveloping h) ∘ₗ
                TensorProduct.map (ι h ∘ₗ v) LinearMap.id) ∘ₗ
            (TensorProduct.assoc k _ _ _).toLinearMap ∘ₗ
              TensorProduct.map (signedSwap h) LinearMap.id ∘ₗ
                (TensorProduct.assoc k _ _ _).symm.toLinearMap ∘ₗ
                  (TensorProduct.mk k _ _ a) := by
        refine tensor_ext_of_mem_part (g := h) fun j' _ b' b'' hb' _ => ?_
        simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
          LinearEquiv.coe_coe, TensorProduct.mk_apply, TensorProduct.assoc_symm_tmul,
          signedSwap_tmul h ha hb', TensorProduct.smul_tmul', map_smul,
          TensorProduct.assoc_tmul, LinearMap.mul'_apply, LinearMap.mulLeft_apply,
          parityHom_pow_of_mem hb']
        rw [smul_smul, ← TensorProduct.smul_tmul', pow_mul, neg_one_pow_val_add, mul_pow,
          ← pow_mul, ← pow_mul, TensorProduct.smul_tmul']
      exact LinearMap.congr_fun h2 (comul h b)
  exact LinearMap.congr_fun key t

/-- For a map `v` of parity `p`, the map `coderOf h v` is a coderivation of `U(h)` of parity
`p`: `Δ (D c) = ∑ D c' ⊗ c'' + (-1)^(p |c'|) c' ⊗ D c''`. -/
theorem comul_coderOf_of_parity {v : UniversalEnveloping h →ₗ[k] M} {p : ZMod 2}
    (hv : ∀ (i : ZMod 2) (a : UniversalEnveloping h), a ∈ part h i → v a ∈ h.part (i + p))
    (c : UniversalEnveloping h) :
    comul h (coderOf h v c) =
      TensorProduct.map (coderOf h v) LinearMap.id (comul h c) +
        TensorProduct.map ((parityHom h).toLinearMap ^ p.val) (coderOf h v) (comul h c) := by
  rw [coderOf_apply, comul_mul'_map_of_parity v p hv, ← comul_coassoc]
  simp only [LinearEquiv.symm_apply_apply]
  congr 1
  · generalize comul h c = s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, coderOf_apply]
      generalize comul h a = s'
      induction s' using TensorProduct.induction_on with
      | zero => simp
      | tmul a' a'' => simp
      | add s s' hs hs' => simp only [map_add, TensorProduct.add_tmul, hs, hs']
    | add s s' hs hs' => simp only [map_add, hs, hs']
  · have h3 : ∀ s : UniversalEnveloping h ⊗[k] UniversalEnveloping h,
        TensorProduct.map (signedSwap h) LinearMap.id
          (TensorProduct.map (comul h) LinearMap.id s) =
        TensorProduct.map (comul h) LinearMap.id s := by
      intro s
      induction s using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [signedSwap_comul]
      | add s s' hs hs' => simp only [map_add, hs, hs']
    rw [h3, comul_coassoc]
    generalize comul h c = s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, coderOf_apply]
      generalize comul h b = s'
      induction s' using TensorProduct.induction_on with
      | zero => simp
      | tmul b' b'' => simp
      | add s s' hs hs' => simp only [map_add, TensorProduct.tmul_add, hs, hs']
    | add s s' hs hs' => simp only [map_add, hs, hs']

/-- For a map `v` of parity `p`, the map `coderOf h v` has parity `p`: it commutes with the
parity automorphism up to the sign `(-1)^p`. -/
theorem coderOf_parityHom_of_parity {v : UniversalEnveloping h →ₗ[k] M} {p : ZMod 2}
    (hv : ∀ (i : ZMod 2) (a : UniversalEnveloping h), a ∈ part h i → v a ∈ h.part (i + p))
    (c : UniversalEnveloping h) :
    coderOf h v (parityHom h c) = (-1 : k) ^ p.val • parityHom h (coderOf h v c) := by
  rw [coderOf_apply, coderOf_apply, ← map_parityHom_comul]
  have key : LinearMap.mul' k (UniversalEnveloping h) ∘ₗ
        TensorProduct.map (ι h ∘ₗ v) LinearMap.id ∘ₗ
          TensorProduct.map (parityHom h).toLinearMap (parityHom h).toLinearMap =
      (-1 : k) ^ p.val • ((parityHom h).toLinearMap ∘ₗ
        LinearMap.mul' k (UniversalEnveloping h) ∘ₗ
          TensorProduct.map (ι h ∘ₗ v) LinearMap.id) := by
    refine tensor_ext_of_mem_part (g := h) fun i j a b ha hb => ?_
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, TensorProduct.map_tmul,
      LinearMap.id_apply, LinearMap.mul'_apply, AlgHom.toLinearMap_apply, map_mul]
    have hsq : (-1 : k) ^ p.val * (-1 : k) ^ p.val = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [parityHom_of_mem ha, map_smul, map_smul, parityHom_ι (hv i a ha), neg_one_pow_val_add,
      smul_mul_assoc, smul_mul_assoc, smul_smul, mul_left_comm, hsq, mul_one]
  exact LinearMap.congr_fun key (comul h c)

end Parity

section Degree

variable {k : Type*} [Field k] {W : Type*} [AddCommGroup W] [Module k W]
  {s : LieSuperalgebraB k W} (hs : s.bracket = 0)

/-- For a zero bracket, the map `coderOf s v` of a map `v` that factors through the component
of degree one preserves the degree. -/
theorem degreeComp_coderOf_comp_linearPart (φ : W →ₗ[k] W) (n : ℕ)
    (c : UniversalEnveloping s) :
    degreeComp s hs n (coderOf s (φ ∘ₗ linearPart s hs) c) =
      coderOf s (φ ∘ₗ linearPart s hs) (degreeComp s hs n c) := by
  rw [coderOf_apply, coderOf_apply, comul_degreeComp, map_sum, map_sum]
  have key : ∀ t : UniversalEnveloping s ⊗[k] UniversalEnveloping s,
      degreeComp s hs n (LinearMap.mul' k (UniversalEnveloping s)
        (TensorProduct.map (ι s ∘ₗ φ ∘ₗ linearPart s hs) LinearMap.id t)) =
      ∑ p ∈ Finset.antidiagonal n, LinearMap.mul' k (UniversalEnveloping s)
        (TensorProduct.map (ι s ∘ₗ φ ∘ₗ linearPart s hs) LinearMap.id
          (TensorProduct.map (degreeComp s hs p.1) (degreeComp s hs p.2) t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.mul'_apply,
        LinearMap.comp_apply, linearPart_degreeComp]
      cases n with
      | zero => simp [degreeComp_zero_ι_mul]
      | succ m =>
        rw [degreeComp_succ_ι_mul, Finset.sum_eq_single (1, m)]
        · simp
        · intro p hp hne
          have h1 : p.1 ≠ 1 := by
            intro h1
            apply hne
            rw [Finset.mem_antidiagonal] at hp
            ext
            · exact h1
            · simp only
              omega
          simp [h1]
        · intro hnot
          exact absurd (by simp [Finset.mem_antidiagonal, add_comm]) hnot
    | add t t' ht ht' => simp only [map_add, ht, ht', Finset.sum_add_distrib]
  exact key _

end Degree

end UniversalEnveloping

open UniversalEnveloping

section AdjointCoproduct

variable {k : Type*} [Field k] [CharZero k] {M : Type*} [AddCommGroup M] [Module k M]
  (h : LieSuperalgebraB k M)

/-- The adjoint action of `h` on `S(h)`, as a linear map in the element of `h`. -/
noncomputable def adjointActionₗ : M →ₗ[k] Module.End k (SuperSymmetricAlgebra h) where
  toFun z := adjointAction h z
  map_add' z z' := adjointAction_add z z'
  map_smul' c z := by
    rw [adjointAction, adjointAction, map_smul, LinearMap.smul_comp, LinearMap.comp_smul,
      convolve_smul_left]
    rfl

omit [CharZero k] in
/-- The map `c ↦ [z, c₁]` on `S(h)` has the parity of `z`. -/
theorem bracket_linearPart_mem_part {p : ZMod 2} {z : M} (hz : z ∈ h.part p) (i : ZMod 2)
    (a : UniversalEnveloping (LieSuperalgebraB.abelian h.part h.isCompl))
    (ha : a ∈ part (LieSuperalgebraB.abelian h.part h.isCompl) i) :
    (h.bracket z ∘ₗ linearPart (LieSuperalgebraB.abelian h.part h.isCompl)
        (SuperSymmetricAlgebra.bracket_eq_zero h)) a ∈
      (LieSuperalgebraB.abelian h.part h.isCompl).part (i + p) := by
  rw [add_comm]
  exact h.bracket_mem p i z _ hz
    (linearPart_mem_part (SuperSymmetricAlgebra.bracket_eq_zero h) ha)

omit [CharZero k] in
/-- The linear map of a power of the parity automorphism is the power of its linear map. -/
theorem parityHom_pow_toLinearMap (s : LieSuperalgebraB k M) (n : ℕ) :
    (parityHom s ^ n).toLinearMap = (parityHom s).toLinearMap ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, pow_succ, ← ih]; rfl

/-- The coproduct of `S(h)` and the adjoint action of a homogeneous `z` of degree `p`:
`Δ (z · c) = ∑ (z · c') ⊗ c'' + Π^p c' ⊗ (z · c'')`, with the parity automorphism `Π`. -/
theorem comul_adjointAction {p : ZMod 2} {z : M} (hz : z ∈ h.part p)
    (c : SuperSymmetricAlgebra h) :
    comul (LieSuperalgebraB.abelian h.part h.isCompl) (adjointAction h z c) =
      TensorProduct.map (adjointAction h z) LinearMap.id
          (comul (LieSuperalgebraB.abelian h.part h.isCompl) c) +
        TensorProduct.map
          ((parityHom (LieSuperalgebraB.abelian h.part h.isCompl)) ^ p.val).toLinearMap
          (adjointAction h z) (comul (LieSuperalgebraB.abelian h.part h.isCompl) c) := by
  rw [parityHom_pow_toLinearMap]
  exact comul_coderOf_of_parity (bracket_linearPart_mem_part h hz) c

/-- The adjoint action of a homogeneous `z` of degree `p` commutes with the parity automorphism
up to the sign `(-1)^p`. -/
theorem adjointAction_parityHom {p : ZMod 2} {z : M} (hz : z ∈ h.part p)
    (c : SuperSymmetricAlgebra h) :
    adjointAction h z (parityHom (LieSuperalgebraB.abelian h.part h.isCompl) c) =
      (-1 : k) ^ p.val •
        parityHom (LieSuperalgebraB.abelian h.part h.isCompl) (adjointAction h z c) :=
  coderOf_parityHom_of_parity (bracket_linearPart_mem_part h hz) c

/-- The adjoint action preserves the degree. -/
theorem degreeComp_adjointAction (z : M) (n : ℕ) (c : SuperSymmetricAlgebra h) :
    degreeComp (LieSuperalgebraB.abelian h.part h.isCompl)
        (SuperSymmetricAlgebra.bracket_eq_zero h) n (adjointAction h z c) =
      adjointAction h z (degreeComp (LieSuperalgebraB.abelian h.part h.isCompl)
        (SuperSymmetricAlgebra.bracket_eq_zero h) n c) :=
  degreeComp_coderOf_comp_linearPart (SuperSymmetricAlgebra.bracket_eq_zero h) (h.bracket z) n c

/-- The component of degree one of `z · c` is `[z, c₁]`. -/
theorem linearPart_adjointAction' (z : M) (c : SuperSymmetricAlgebra h) :
    SuperSymmetricAlgebra.linearPart h (adjointAction h z c) =
      h.bracket z (SuperSymmetricAlgebra.linearPart h c) := by
  have key : ∀ t : UniversalEnveloping (LieSuperalgebraB.abelian h.part h.isCompl) ⊗[k]
        UniversalEnveloping (LieSuperalgebraB.abelian h.part h.isCompl),
      SuperSymmetricAlgebra.linearPart h (LinearMap.mul' k
        (UniversalEnveloping (LieSuperalgebraB.abelian h.part h.isCompl))
        (TensorProduct.map (SuperSymmetricAlgebra.ι h ∘ₗ h.bracket z ∘ₗ
          SuperSymmetricAlgebra.linearPart h) LinearMap.id t)) =
      h.bracket z (SuperSymmetricAlgebra.linearPart h (LinearMap.mul' k
        (UniversalEnveloping (LieSuperalgebraB.abelian h.part h.isCompl))
        (TensorProduct.map LinearMap.id (Algebra.linearMap k
            (UniversalEnveloping (LieSuperalgebraB.abelian h.part h.isCompl)) ∘ₗ
          (counit (LieSuperalgebraB.abelian h.part h.isCompl)).toLinearMap) t))) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.mul'_apply,
        LinearMap.comp_apply, AlgHom.toLinearMap_apply, Algebra.linearMap_apply]
      rw [linearPart_ι_mul_eq_counit_smul, ← Algebra.commutes, ← Algebra.smul_def, map_smul,
        map_smul]
    | add t t' ht ht' => simp only [map_add, ht, ht']
  have h1 := key (comul (LieSuperalgebraB.abelian h.part h.isCompl) c)
  rw [← convolve_apply, ← convolve_apply, id_convolve_counit] at h1
  exact h1

end AdjointCoproduct

end LieSuper
