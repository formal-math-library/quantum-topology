import Canon.Lemmas.LieSuper.Duflo.LieMap
import Canon.Lemmas.LieSuper.Duflo.ExpCoder
import Canon.Lemmas.LieSuper.Duflo.Kirillov

/-!
# Tangential derivations as coderivations of `S(g × g)`

Let `g` be a Lie superalgebra on `L`, and let `x₀, x₁ : S(g × g) → L` be the two coordinates of
the component of degree one.  A pair `u = (u₀, u₁)` of Lie series in two letters has the values
`A_i = tanLie g u i : S(g × g) → L` at `(x₀, x₁)`, and the map
`tanVec g u = ([x₀, A₀], [x₁, A₁]) : S(g × g) → L × L` (convolution brackets) gives the
coderivation `tanCoder g u` of `S(g × g)`, `c ↦ ∑ (tanVec g u c') * c''`.

Precomposition with `tanCoder g u` is, on the values of noncommutative series at the maps
`X_i = ι ∘ x_i : S(g × g) → U(g)`, the tangential derivation `KV.tupleDer u`.
-/

namespace LieSuper

namespace UniversalEnveloping

open scoped TensorProduct

variable {k : Type*} [Field k] {W : Type*} [AddCommGroup W] [Module k W]
  {s : LieSuperalgebraB k W} {hs : s.bracket = 0}

/-- For a zero bracket, the component of degree one of `∑ ι (v c') * c''` is `v c`. -/
theorem linearPart_coderOf (v : UniversalEnveloping s →ₗ[k] W) (c : UniversalEnveloping s) :
    linearPart s hs (coderOf s v c) = v c := by
  have key : ∀ t : UniversalEnveloping s ⊗[k] UniversalEnveloping s,
      linearPart s hs (LinearMap.mul' k (UniversalEnveloping s)
        (TensorProduct.map (ι s ∘ₗ v) LinearMap.id t)) =
      v (LinearMap.mul' k (UniversalEnveloping s) (TensorProduct.map LinearMap.id
        (Algebra.linearMap k (UniversalEnveloping s) ∘ₗ (counit s).toLinearMap) t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.id_apply,
        LinearMap.mul'_apply, AlgHom.toLinearMap_apply, Algebra.linearMap_apply]
      rw [linearPart_ι_mul_eq_counit_smul, ← Algebra.commutes, ← Algebra.smul_def, map_smul]
    | add a b ha hb => simp only [map_add, ha, hb]
  rw [coderOf_apply, key, ← convolve_apply, id_convolve_counit]

/-- If `v` vanishes on the components of degrees zero and one, then `c ↦ ∑ ι (v c') * c''`
lowers the degree. -/
theorem lowersDegree_coderOf {v : UniversalEnveloping s →ₗ[k] W}
    (hv0 : ∀ c, v (degreeComp s hs 0 c) = 0) (hv1 : ∀ c, v (degreeComp s hs 1 c) = 0) :
    LowersDegree s hs (coderOf s v) := by
  intro n m hnm c
  rw [coderOf_apply, comul_degreeComp, map_sum, map_sum, map_sum]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hp' : p.1 + p.2 = n := Finset.mem_antidiagonal.1 hp
  generalize comul s c = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.id_apply,
      LinearMap.mul'_apply]
    cases m with
    | zero => exact degreeComp_zero_ι_mul s hs _ _
    | succ m' =>
      rw [degreeComp_succ_ι_mul, degreeComp_degreeComp]
      by_cases h : m' = p.2
      · have h1 : p.1 = 0 ∨ p.1 = 1 := by omega
        rcases h1 with h1 | h1
        · rw [h1, hv0, map_zero, zero_mul]
        · rw [h1, hv1, map_zero, zero_mul]
      · rw [if_neg h, mul_zero]
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]

/-- The convolution bracket of two maps that vanish on the component of degree zero vanishes
on the components of degrees zero and one. -/
theorem convBracket_apply_degreeComp_zero {L : Type*} [AddCommGroup L] [Module k L]
    (g : LieSuperalgebraB k L) {f f' : UniversalEnveloping s →ₗ[k] L}
    (hf : ∀ c, f (degreeComp s hs 0 c) = 0) (c : UniversalEnveloping s) :
    convBracket g s f f' (degreeComp s hs 0 c) = 0 := by
  rw [convBracket_apply, comul_degreeComp, map_sum, map_sum]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hp' : p.1 + p.2 = 0 := Finset.mem_antidiagonal.1 hp
  generalize comul s c = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [TensorProduct.map_tmul, TensorProduct.lift.tmul]
    have h1 : p.1 = 0 := by omega
    rw [h1, hf, map_zero, LinearMap.zero_apply]
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]

/-- The convolution bracket of two maps that vanish on the component of degree zero vanishes
on the component of degree one. -/
theorem convBracket_apply_degreeComp_one {L : Type*} [AddCommGroup L] [Module k L]
    (g : LieSuperalgebraB k L) {f f' : UniversalEnveloping s →ₗ[k] L}
    (hf : ∀ c, f (degreeComp s hs 0 c) = 0) (hf' : ∀ c, f' (degreeComp s hs 0 c) = 0)
    (c : UniversalEnveloping s) :
    convBracket g s f f' (degreeComp s hs 1 c) = 0 := by
  rw [convBracket_apply, comul_degreeComp, map_sum, map_sum]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hp' : p.1 + p.2 = 1 := Finset.mem_antidiagonal.1 hp
  generalize comul s c = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [TensorProduct.map_tmul, TensorProduct.lift.tmul]
    have h1 : p.1 = 0 ∨ p.2 = 0 := by omega
    rcases h1 with h1 | h1
    · rw [h1, hf, map_zero, LinearMap.zero_apply]
    · rw [h1, hf', map_zero]
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]

end UniversalEnveloping

namespace Duflo

open UniversalEnveloping

variable {k : Type*} [Field k] [CharZero k] {L : Type*} [AddCommGroup L] [Module k L]
  (g : LieSuperalgebraB k L)

omit [CharZero k] in
/-- The coordinates of `g × g` are even. -/
theorem coord_mem_part (i : Fin 2) (j : ZMod 2) (x : Fin 2 → L)
    (hx : x ∈ (ab (double g)).part j) : coord (k := k) i x ∈ g.part j :=
  hx i (Set.mem_univ i)

/-- The value `A_i : S(g × g) → L` of the `i`-th member of a pair `u` of Lie series at the two
coordinates `x₀`, `x₁` of the component of degree one. -/
noncomputable def tanLie (u : Fin 2 → KV.Ass k (Fin 2)) (i : Fin 2) : Sym₂ g →ₗ[k] L :=
  lieMap g (ab (double g)) (ab_bracket (double g)) coord (u i)

/-- The map `([x₀, A₀], [x₁, A₁]) : S(g × g) → L × L` attached to a pair `u` of Lie series,
with the convolution brackets of the coordinates `x_i` and the values `A_i = tanLie g u i`. -/
noncomputable def tanVec (u : Fin 2 → KV.Ass k (Fin 2)) : Sym₂ g →ₗ[k] (Fin 2 → L) :=
  LinearMap.pi fun i => convBracket g (ab (double g))
    (lieGen (ab (double g)) (ab_bracket (double g)) coord i) (tanLie g u i)

/-- The coderivation `D_u` of `S(g × g)` attached to a pair `u` of Lie series:
`c ↦ ∑ (tanVec g u c') * c''` for `Δ c = ∑ c' ⊗ c''`.  Precomposition with it acts on the values
of noncommutative series at `X₀`, `X₁` as the tangential derivation of `u`. -/
noncomputable def tanCoder (u : Fin 2 → KV.Ass k (Fin 2)) : Sym₂ g →ₗ[k] Sym₂ g :=
  coderOf (ab (double g)) (tanVec g u)

variable {g}

/-- The values `A_i` are even maps. -/
theorem tanLie_mem_evenMaps (u : Fin 2 → KV.Ass k (Fin 2)) (i : Fin 2) :
    tanLie g u i ∈ evenMaps g (ab (double g)) :=
  lieMap_mem_evenMaps (coord_mem_part g) (u i)

/-- The map `tanVec g u` is even. -/
theorem tanVec_mem_evenMaps (u : Fin 2 → KV.Ass k (Fin 2)) :
    tanVec g u ∈ evenMaps (ab (double g)) (ab (double g)) := fun j c hc i _ =>
  convBracket_mem_evenMaps (lieGen_mem_evenMaps (coord_mem_part g) i) (tanLie_mem_evenMaps u i)
    j c hc

/-- `D_u` is a coderivation. -/
theorem comul_tanCoder (u : Fin 2 → KV.Ass k (Fin 2)) (c : Sym₂ g) :
    comul (ab (double g)) (tanCoder g u c) =
      TensorProduct.map (tanCoder g u) LinearMap.id (comul (ab (double g)) c) +
        TensorProduct.map LinearMap.id (tanCoder g u) (comul (ab (double g)) c) :=
  comul_coderOf (tanVec_mem_evenMaps u) c

omit [CharZero k] in
/-- The counit vanishes on the image of `D_u`. -/
theorem counit_tanCoder (u : Fin 2 → KV.Ass k (Fin 2)) (c : Sym₂ g) :
    counit (ab (double g)) (tanCoder g u c) = 0 :=
  counit_coderOf _ c

/-- `D_u` commutes with the parity automorphism. -/
theorem tanCoder_parityHom (u : Fin 2 → KV.Ass k (Fin 2)) (c : Sym₂ g) :
    tanCoder g u (parityHom (ab (double g)) c) = parityHom (ab (double g)) (tanCoder g u c) :=
  coderOf_parityHom (tanVec_mem_evenMaps u) c

/-- Precomposition with `D_u` is a derivation for the convolution product. -/
theorem convolve_comp_tanCoder {A : Type*} [Ring A] [Algebra k A]
    (u : Fin 2 → KV.Ass k (Fin 2)) (f f' : Sym₂ g →ₗ[k] A) :
    convolve (ab (double g)) f f' ∘ₗ tanCoder g u =
      convolve (ab (double g)) (f ∘ₗ tanCoder g u) f' +
        convolve (ab (double g)) f (f' ∘ₗ tanCoder g u) :=
  convolve_comp_coderOf (tanVec_mem_evenMaps u) f f'

omit [CharZero k] in
/-- `D_u` lowers the degree. -/
theorem lowersDegree_tanCoder (u : Fin 2 → KV.Ass k (Fin 2)) :
    LowersDegree (ab (double g)) (ab_bracket (double g)) (tanCoder g u) := by
  have hx : ∀ (i : Fin 2) (c : Sym₂ g),
      lieGen (ab (double g)) (ab_bracket (double g)) coord i
        (degreeComp (ab (double g)) (ab_bracket (double g)) 0 c) = 0 := by
    intro i c
    rw [lieGen, LinearMap.comp_apply, linearPart_degreeComp, if_neg (by norm_num), map_zero]
  have hA : ∀ (i : Fin 2) (c : Sym₂ g),
      tanLie g u i (degreeComp (ab (double g)) (ab_bracket (double g)) 0 c) = 0 := by
    intro i c
    rw [tanLie, lieMap_degreeComp, lieTerm, Nat.cast_zero, inv_zero, zero_smul,
      LinearMap.zero_apply]
  refine lowersDegree_coderOf (fun c => ?_) (fun c => ?_)
  · funext i
    exact convBracket_apply_degreeComp_zero g (hx i) c
  · funext i
    exact convBracket_apply_degreeComp_one g (hx i) (hA i) c

omit [CharZero k] in
/-- The coordinate `x_i` of the component of degree one of `D_u c` is the convolution bracket
`[x_i, A_i]` at `c`. -/
theorem lieGen_tanCoder (u : Fin 2 → KV.Ass k (Fin 2)) (i : Fin 2) (c : Sym₂ g) :
    lieGen (ab (double g)) (ab_bracket (double g)) coord i (tanCoder g u c) =
      convBracket g (ab (double g)) (lieGen (ab (double g)) (ab_bracket (double g)) coord i)
        (tanLie g u i) c := by
  rw [lieGen, LinearMap.comp_apply, tanCoder, linearPart_coderOf]
  rfl

/-- The maps `X_i ∘ D_u`: the value at `X₀`, `X₁` of the commutator `[x_i, u_i]`. -/
theorem evGen_genU_comp_tanCoder {u : Fin 2 → KV.Ass k (Fin 2)}
    (hu : ∀ i, u i ∈ KV.lie k (Fin 2)) (i : Fin 2) :
    (evGen (ab (double g)) (ab_bracket (double g)) (genU g) i).ofConv ∘ₗ tanCoder g u =
      (ev (ab (double g)) (ab_bracket (double g)) (genU g)
        (KV.tupleDer u (KV.Ass.gen i))).ofConv := by
  have h1 : (evGen (ab (double g)) (ab_bracket (double g)) (genU g) i).ofConv =
      ι g ∘ₗ lieGen (ab (double g)) (ab_bracket (double g)) coord i := rfl
  have h2 : lieGen (ab (double g)) (ab_bracket (double g)) coord i ∘ₗ tanCoder g u =
      convBracket g (ab (double g)) (lieGen (ab (double g)) (ab_bracket (double g)) coord i)
        (tanLie g u i) := LinearMap.ext fun c => lieGen_tanCoder u i c
  have h3 : ι g ∘ₗ tanLie g u i =
      (ev (ab (double g)) (ab_bracket (double g)) (genU g) (u i)).ofConv :=
    ι_comp_lieMap (coord_mem_part g) (hu i)
  rw [h1, LinearMap.comp_assoc, h2,
    ι_comp_convBracket (lieGen_mem_evenMaps (coord_mem_part g) i) (tanLie_mem_evenMaps u i), h3,
    KV.tupleDer_gen, map_sub, map_mul, map_mul, ev_gen]
  rfl

/-- For a noncommutative polynomial `a`, the value at `X₀`, `X₁` of the tangential derivation of
`a` is the value of `a` precomposed with the coderivation `D_u`. -/
theorem ev_tupleDer_lift_gen {u : Fin 2 → KV.Ass k (Fin 2)} (hu : ∀ i, u i ∈ KV.lie k (Fin 2))
    (a : FreeAlgebra k (Fin 2)) :
    (ev (ab (double g)) (ab_bracket (double g)) (genU g)
        (KV.tupleDer u (FreeAlgebra.lift k KV.Ass.gen a))).ofConv =
      (ev (ab (double g)) (ab_bracket (double g)) (genU g)
        (FreeAlgebra.lift k KV.Ass.gen a)).ofConv ∘ₗ tanCoder g u := by
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, KV.tupleDer_one, smul_zero,
      map_zero, map_smul, map_one]
    ext c
    have h : (1 : WithConv (Sym₂ g →ₗ[k] UniversalEnveloping g)).ofConv (tanCoder g u c) =
        algebraMap k (UniversalEnveloping g) (counit (ab (double g)) (tanCoder g u c)) := rfl
    rw [WithConv.ofConv_zero, LinearMap.zero_apply, LinearMap.comp_apply, WithConv.ofConv_smul,
      LinearMap.smul_apply, h, counit_tanCoder, map_zero, smul_zero]
  | grade1 i =>
    rw [FreeAlgebra.lift_ι_apply, ev_gen]
    exact (evGen_genU_comp_tanCoder hu i).symm
  | mul a b ha hb =>
    rw [map_mul, KV.tupleDer_mul, map_add, map_mul, map_mul, map_mul]
    have h := convolve_comp_tanCoder u
      (ev (ab (double g)) (ab_bracket (double g)) (genU g)
        (FreeAlgebra.lift k KV.Ass.gen a)).ofConv
      (ev (ab (double g)) (ab_bracket (double g)) (genU g)
        (FreeAlgebra.lift k KV.Ass.gen b)).ofConv
    rw [← ha, ← hb] at h
    exact (h.trans (add_comm _ _)).symm
  | add a b ha hb =>
    rw [map_add, map_add, map_add, WithConv.ofConv_add, ha, hb, map_add, WithConv.ofConv_add,
      LinearMap.add_comp]

/-- **Tangential derivations are coderivations.**  For a pair `u` of Lie series and every
noncommutative series `Φ`, the value of `KV.tupleDer u Φ` at `X₀`, `X₁` is the value of `Φ`
precomposed with the coderivation `D_u`. -/
theorem ev_tupleDer {u : Fin 2 → KV.Ass k (Fin 2)} (hu : ∀ i, u i ∈ KV.lie k (Fin 2))
    (Φ : KV.Ass k (Fin 2)) :
    (ev (ab (double g)) (ab_bracket (double g)) (genU g) (KV.tupleDer u Φ)).ofConv =
      (ev (ab (double g)) (ab_bracket (double g)) (genU g) Φ).ofConv ∘ₗ tanCoder g u := by
  have key : ∀ (n : ℕ) (c₀ : Sym₂ g),
      (ev (ab (double g)) (ab_bracket (double g)) (genU g) (KV.tupleDer u Φ)).ofConv
          (degreeComp (ab (double g)) (ab_bracket (double g)) n c₀) =
        (ev (ab (double g)) (ab_bracket (double g)) (genU g) Φ).ofConv
          (tanCoder g u (degreeComp (ab (double g)) (ab_bracket (double g)) n c₀)) := by
    intro n c₀
    obtain ⟨a, ha⟩ : ∃ a : FreeAlgebra k (Fin 2), a = ∑ d ∈ Finset.range (n + 1),
        GradedCompletion.component (FreeAlgebra.gradedPart k (Fin 2)) d Φ := ⟨_, rfl⟩
    obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : KV.Ass k (Fin 2), Ψ = Φ - FreeAlgebra.lift k KV.Ass.gen a :=
      ⟨_, rfl⟩
    have hΨmem : Ψ ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart k (Fin 2)) (n + 1) := by
      rw [hΨ, ha]
      exact KV.Ass.sub_lift_gen_mem_degreeGE Φ (n + 1)
    have hΦ : Φ = FreeAlgebra.lift k KV.Ass.gen a + Ψ := by
      rw [hΨ]
      abel
    have h1 : (ev (ab (double g)) (ab_bracket (double g)) (genU g) (KV.tupleDer u Ψ)).ofConv
        (degreeComp (ab (double g)) (ab_bracket (double g)) n c₀) = 0 := by
      rw [← piece_apply, piece_ev_eq_zero (KV.tupleDer_mem_degreeGE u hΨmem) (Nat.lt_succ_self n)]
      rfl
    have h2 : (ev (ab (double g)) (ab_bracket (double g)) (genU g) Ψ).ofConv
        (tanCoder g u (degreeComp (ab (double g)) (ab_bracket (double g)) n c₀)) = 0 := by
      have hlow : ∀ m, n < m → degreeComp (ab (double g)) (ab_bracket (double g)) m
          (tanCoder g u (degreeComp (ab (double g)) (ab_bracket (double g)) n c₀)) = 0 :=
        fun m hm => lowersDegree_tanCoder u n m hm.le c₀
      rw [← sum_degreeComp _ _ _ hlow, map_sum]
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [← piece_apply, piece_ev_eq_zero hΨmem (Finset.mem_range.1 hm)]
      rfl
    rw [hΦ, map_add, map_add, map_add, WithConv.ofConv_add, WithConv.ofConv_add,
      LinearMap.add_apply, LinearMap.add_apply, h1, h2, ev_tupleDer_lift_gen hu a]
    rfl
  ext c
  obtain ⟨N, hN⟩ := exists_degreeComp_eq_zero (ab (double g)) (ab_bracket (double g)) c
  rw [← sum_degreeComp _ _ c hN, LinearMap.comp_apply, map_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun n _ => key n c

/-- The same for the powers of the tangential derivation. -/
theorem ev_tupleDer_pow {u : Fin 2 → KV.Ass k (Fin 2)} (hu : ∀ i, u i ∈ KV.lie k (Fin 2))
    (j : ℕ) (Φ : KV.Ass k (Fin 2)) :
    (ev (ab (double g)) (ab_bracket (double g)) (genU g) ((KV.tupleDer u ^ j) Φ)).ofConv =
      (ev (ab (double g)) (ab_bracket (double g)) (genU g) Φ).ofConv ∘ₗ tanCoder g u ^ j := by
  induction j generalizing Φ with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ, Module.End.mul_apply, ih, ev_tupleDer hu, pow_succ', LinearMap.comp_assoc]
    rfl

end Duflo

end LieSuper
