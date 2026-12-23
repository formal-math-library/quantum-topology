import Canon.Lemmas.LieSuper.Duflo.ConvBracket

/-!
# Coderivations of an enveloping superalgebra given by even maps

For an even linear map `v` from the coalgebra `U(h)` to `h`, the map
`D c = ∑ ι (v c') * c''`, where `Δ c = ∑ c' ⊗ c''`, is a coderivation of `U(h)`:
`Δ ∘ D = (D ⊗ id + id ⊗ D) ∘ Δ` and `ε ∘ D = 0`.  Hence precomposition with `D` is a derivation
of every convolution algebra of maps out of `U(h)`.
-/

namespace LieSuper

namespace UniversalEnveloping

open scoped TensorProduct

variable {k : Type*} [Field k] {M : Type*} [AddCommGroup M] [Module k M]
  (h : LieSuperalgebraB k M)

/-- The map `D c = ∑ ι (v c') * c''` of `U(h)` attached to a linear map `v : U(h) → h`. -/
noncomputable def coderOf (v : UniversalEnveloping h →ₗ[k] M) :
    UniversalEnveloping h →ₗ[k] UniversalEnveloping h :=
  convolve h (ι h ∘ₗ v) LinearMap.id

variable {h}

/-- The coderivation of `v` at `c`: `∑ ι (v c') * c''` along the coproduct of `c`. -/
theorem coderOf_apply (v : UniversalEnveloping h →ₗ[k] M) (c : UniversalEnveloping h) :
    coderOf h v c = LinearMap.mul' k (UniversalEnveloping h)
      (TensorProduct.map (ι h ∘ₗ v) LinearMap.id (comul h c)) :=
  rfl

/-- The counit vanishes on the image of `coderOf h v`. -/
theorem counit_coderOf (v : UniversalEnveloping h →ₗ[k] M) (c : UniversalEnveloping h) :
    counit h (coderOf h v c) = 0 := by
  have key : ∀ t : UniversalEnveloping h ⊗[k] UniversalEnveloping h,
      counit h (LinearMap.mul' k (UniversalEnveloping h)
        (TensorProduct.map (ι h ∘ₗ v) LinearMap.id t)) = 0 := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [counit_ι]
    | add a b ha hb => simp only [map_add, ha, hb, add_zero]
  exact key _

/-- The coproduct of `ι (v a) * b` for an even map `v`, as a linear function of `a ⊗ b`. -/
theorem comul_mul'_map (v : UniversalEnveloping h →ₗ[k] M) (hv : v ∈ evenMaps h h)
    (t : UniversalEnveloping h ⊗[k] UniversalEnveloping h) :
    comul h (LinearMap.mul' k (UniversalEnveloping h)
        (TensorProduct.map (ι h ∘ₗ v) LinearMap.id t)) =
      TensorProduct.map (LinearMap.mul' k (UniversalEnveloping h) ∘ₗ
          TensorProduct.map (ι h ∘ₗ v) LinearMap.id) LinearMap.id
        ((TensorProduct.assoc k _ _ _).symm (TensorProduct.map LinearMap.id (comul h) t)) +
      TensorProduct.map LinearMap.id (LinearMap.mul' k (UniversalEnveloping h) ∘ₗ
          TensorProduct.map (ι h ∘ₗ v) LinearMap.id)
        (TensorProduct.assoc k _ _ _ (TensorProduct.map (signedSwap h) LinearMap.id
          ((TensorProduct.assoc k _ _ _).symm (TensorProduct.map LinearMap.id (comul h) t)))) := by
  have key : (comul h ∘ₗ LinearMap.mul' k (UniversalEnveloping h) ∘ₗ
        TensorProduct.map (ι h ∘ₗ v) LinearMap.id) =
      TensorProduct.map (LinearMap.mul' k (UniversalEnveloping h) ∘ₗ
          TensorProduct.map (ι h ∘ₗ v) LinearMap.id) LinearMap.id ∘ₗ
        (TensorProduct.assoc k _ _ _).symm.toLinearMap ∘ₗ
          TensorProduct.map LinearMap.id (comul h) +
      TensorProduct.map LinearMap.id (LinearMap.mul' k (UniversalEnveloping h) ∘ₗ
          TensorProduct.map (ι h ∘ₗ v) LinearMap.id) ∘ₗ
        (TensorProduct.assoc k _ _ _).toLinearMap ∘ₗ
          TensorProduct.map (signedSwap h) LinearMap.id ∘ₗ
            (TensorProduct.assoc k _ _ _).symm.toLinearMap ∘ₗ
              TensorProduct.map LinearMap.id (comul h) := by
    refine tensor_ext_of_mem_part fun i j a b ha _ => ?_
    simp only [LinearMap.comp_apply, LinearMap.add_apply, TensorProduct.map_tmul,
      LinearMap.id_apply, LinearMap.mul'_apply, LinearEquiv.coe_coe]
    rw [comul_ι_mul (hv i a ha)]
    congr 1
    · generalize comul h b = s
      induction s using TensorProduct.induction_on with
      | zero => simp
      | tmul b' b'' => simp
      | add s s' hs hs' => simp only [map_add, TensorProduct.tmul_add, hs, hs']
    · have h2 : TensorProduct.map ((parityHom h).toLinearMap ^ i.val)
            (LinearMap.mulLeft k (ι h (v a))) =
          TensorProduct.map LinearMap.id (LinearMap.mul' k (UniversalEnveloping h) ∘ₗ
              TensorProduct.map (ι h ∘ₗ v) LinearMap.id) ∘ₗ
            (TensorProduct.assoc k _ _ _).toLinearMap ∘ₗ
              TensorProduct.map (signedSwap h) LinearMap.id ∘ₗ
                (TensorProduct.assoc k _ _ _).symm.toLinearMap ∘ₗ
                  (TensorProduct.mk k _ _ a) := by
        refine tensor_ext_of_mem_part fun j' _ b' b'' hb' _ => ?_
        simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
          LinearEquiv.coe_coe, TensorProduct.mk_apply, TensorProduct.assoc_symm_tmul,
          signedSwap_tmul h ha hb', TensorProduct.smul_tmul', map_smul,
          TensorProduct.assoc_tmul, LinearMap.mul'_apply, LinearMap.mulLeft_apply,
          parityHom_pow_of_mem hb']
      exact LinearMap.congr_fun h2 (comul h b)
  exact LinearMap.congr_fun key t

/-- For an even map `v`, the map `coderOf h v` is a coderivation of `U(h)`. -/
theorem comul_coderOf {v : UniversalEnveloping h →ₗ[k] M} (hv : v ∈ evenMaps h h)
    (c : UniversalEnveloping h) :
    comul h (coderOf h v c) =
      TensorProduct.map (coderOf h v) LinearMap.id (comul h c) +
        TensorProduct.map LinearMap.id (coderOf h v) (comul h c) := by
  rw [coderOf_apply, comul_mul'_map v hv, ← comul_coassoc]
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

/-- Precomposition with the coderivation `coderOf h v` of an even map `v` is a derivation for
the convolution product. -/
theorem convolve_comp_coderOf {A : Type*} [Ring A] [Algebra k A]
    {v : UniversalEnveloping h →ₗ[k] M} (hv : v ∈ evenMaps h h)
    (f f' : UniversalEnveloping h →ₗ[k] A) :
    convolve h f f' ∘ₗ coderOf h v =
      convolve h (f ∘ₗ coderOf h v) f' + convolve h f (f' ∘ₗ coderOf h v) := by
  ext c
  simp only [LinearMap.comp_apply, LinearMap.add_apply, convolve_apply, comul_coderOf hv, map_add]
  congr 1
  · generalize comul h c = s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add s s' hs hs' => simp only [map_add, hs, hs']
  · generalize comul h c = s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add s s' hs hs' => simp only [map_add, hs, hs']

/-- For an even map `v`, the coderivation `coderOf h v` commutes with the parity automorphism:
it is an even map of `U(h)`. -/
theorem coderOf_parityHom {v : UniversalEnveloping h →ₗ[k] M} (hv : v ∈ evenMaps h h)
    (c : UniversalEnveloping h) :
    coderOf h v (parityHom h c) = parityHom h (coderOf h v c) := by
  have key : ∀ t : UniversalEnveloping h ⊗[k] UniversalEnveloping h,
      LinearMap.mul' k (UniversalEnveloping h) (TensorProduct.map (ι h ∘ₗ v) LinearMap.id
        (TensorProduct.map (parityHom h).toLinearMap (parityHom h).toLinearMap t)) =
      parityHom h (LinearMap.mul' k (UniversalEnveloping h)
        (TensorProduct.map (ι h ∘ₗ v) LinearMap.id t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      have hva : v (parityHom h a) = h.parityOperator (v a) :=
        LinearMap.congr_fun (comp_parityHom_of_mem_evenMaps hv) a
      have hι : parityHom h (ι h (v a)) = ι h (h.parityOperator (v a)) := by
        rw [parityHom, lift_ι, LinearMap.comp_apply]
      simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.comp_apply,
        LinearMap.id_apply, AlgHom.toLinearMap_apply, map_mul, hva, hι]
    | add t t' ht ht' => simp only [map_add, ht, ht']
  rw [coderOf_apply, coderOf_apply, ← map_parityHom_comul, key]

end UniversalEnveloping

end LieSuper
