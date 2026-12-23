/-
Weight representations of the h-adic quantum group along a homomorphism of reductive groups.
-/
import Canon.FurtherTheory.HadicRepAlgebra

/-!
# Weight representations along a homomorphism of groups

Let `G → G'` be a homomorphism of reductive groups that maps a maximal torus to a maximal torus, and
the subgroup of each simple root to that of a simple root or to the unit. Every weight
representation of the quantum group of `G'` is then one of the quantum group of `G`.

## Main definitions

* `FurtherTheory.DatumHom`: such a homomorphism, on the data of the quantum groups.
* `FurtherTheory.DatumHom.pullback`: the representation of the quantum group of `G`.
-/

open PowerSeries TensorProduct QuantumGroup QuantumGroup.HadicWeightRep

noncomputable section

namespace FurtherTheory

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*}
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} {𝔥' : Type*} [AddCommGroup 𝔥'] [Module ℂ 𝔥'] {ι' : Type*}
  {Λ' : AddSubgroup (Module.Dual ℂ 𝔥')} {B' : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥')}
  {α' : ι' → Module.Dual ℂ 𝔥'}

variable (Λ B α Λ' B' α') in
/-- A homomorphism from the group with the data `Λ`, `B`, `α` to the one with the data `Λ'`, `B'`,
`α'`: a linear map of the Cartan subalgebras with its adjoint for the two forms, and for each simple
root of the domain a simple root of the codomain or none. -/
structure DatumHom where
  /-- The map of the Cartan subalgebras. -/
  cartan : 𝔥 →ₗ[ℂ] 𝔥'
  /-- Its adjoint for the two forms. -/
  adjoint : Module.Dual ℂ 𝔥 →ₗ[ℂ] Module.Dual ℂ 𝔥'
  /-- The simple root to which a simple root is mapped, if any. -/
  root : ι → Option ι'
  form_comp : ∀ l m, B (l ∘ₗ cartan) m = B' l (adjoint m)
  comp_mem : ∀ l ∈ Λ', l ∘ₗ cartan ∈ Λ
  comp_eq : ∀ i j, root i = some j → α' j ∘ₗ cartan = α i
  adjoint_eq : ∀ i j, root i = some j → adjoint (α i) = α' j
  adjoint_eq_zero : ∀ i, root i = none → adjoint (α i) = 0
  root_inj : ∀ i k j, root i = some j → root k = some j → i = k

theorem pairing_eq_form [IsCartanForm B α] (l m : Module.Dual ℂ 𝔥) : pairing B l m = B l m := by
  rw [pairing, (IsCartanForm.isSymm (B := B) (α := α)).eq m l, add_self_div_two]

/-- The weight spaces for operators that act through a linear map `p` are sums of weight spaces. -/
theorem weightSpace_comp {A : Type*} [AddCommGroup A] [Module ℂ⟦X⟧ A]
    {H : 𝔥' → Module.End ℂ⟦X⟧ A} (hH : ⨆ l, weightSpace H l = ⊤) (p : 𝔥 →ₗ[ℂ] 𝔥')
    (l : Module.Dual ℂ 𝔥) : weightSpace (fun x => H (p x)) l =
      ⨆ (l' : Module.Dual ℂ 𝔥') (_ : l' ∘ₗ p = l), weightSpace H l' := by
  let S (l : Module.Dual ℂ 𝔥) := ⨆ (l' : Module.Dual ℂ 𝔥') (_ : l' ∘ₗ p = l), weightSpace H l'
  have hS : ⨆ l, S l = ⊤ := eq_top_iff.2 (hH.ge.trans (iSup_le fun l' =>
    le_iSup_of_le (l' ∘ₗ p) (le_iSup₂_of_le l' rfl le_rfl)))
  refine (congrFun (((iSupIndep_weightSpace fun x => H (p x)).le_iff_eq_of_iSup_eq_top hS).1
    fun l => iSup₂_le fun l' hl v hv => mem_weightSpace.2 fun x => ?_) l).symm
  rw [mem_weightSpace.1 hv, ← hl, LinearMap.comp_apply]

namespace DatumHom

variable (φ : DatumHom Λ B α Λ' B' α')

theorem form_root {i k : ι} {j j' : ι'} (h : φ.root i = some j) (h' : φ.root k = some j') :
    B (α i) (α k) = B' (α' j) (α' j') := by
  rw [← φ.comp_eq i j h, φ.form_comp, φ.adjoint_eq k j' h']

variable [IsCartanForm B α] [IsCartanForm B' α']

/-- The Serre relations for operators that act through the simple roots of the codomain. -/
theorem qSerre_elim {M : Type*} [AddCommGroup M] [Module ℂ⟦X⟧ M] {G : ι' → Module.End ℂ⟦X⟧ M}
    (hG : ∀ i j, i ≠ j → ∀ n : ℕ, (n : ℂ) = 1 - 2 * pairing B' (α' i) (α' j) / B' (α' i) (α' i) →
      qSerre ℂ⟦X⟧ (hadicPow (B' (α' i) (α' i) / 2)) n (G i) (G j) = 0)
    (i k : ι) (hik : i ≠ k) (n : ℕ)
    (hn : (n : ℂ) = 1 - 2 * pairing B (α i) (α k) / B (α i) (α i)) :
    qSerre ℂ⟦X⟧ (hadicPow (B (α i) (α i) / 2)) n ((φ.root i).elim 0 G) ((φ.root k).elim 0 G) =
      0 := by
  cases hk : φ.root k with
  | none => exact qSerre_zero_right _ _ _
  | some j' =>
    cases hi : φ.root i with
    | none =>
      obtain ⟨m, hm⟩ := IsCartanForm.cartan_nonpos (B := B) (α := α) i k hik
      rw [pairing_eq_form (α := α), hm, sub_neg_eq_add, ← Nat.cast_one, ← Nat.cast_add,
        Nat.cast_inj] at hn
      refine Finset.sum_eq_zero fun l hl => ?_
      obtain hl | rfl := (Finset.mem_range_succ_iff.1 hl).lt_or_eq
      · simp [zero_pow (Nat.sub_pos_of_lt hl).ne']
      · simp [hn]
    | some j =>
      rw [pairing_eq_form (α := α), φ.form_root hi hk, φ.form_root hi hi,
        ← pairing_eq_form (α := α')] at hn
      rw [φ.form_root hi hi]
      exact hG j j' (fun e => hik (φ.root_inj i k j hi (e ▸ hk))) n hn

variable [DecidableEq ι'] [Fact (∀ i, α' i ∈ Λ')] (W : HadicWeightRep Λ' B' α')

omit [IsCartanForm B α] in
theorem iSup_weightSpace_comp : ⨆ l, weightSpace (fun x => W.H (φ.cartan x)) l = ⊤ := by
  refine eq_top_iff.2 (W.iSup_weightSpace.ge.trans (iSup_le fun l' => ?_))
  refine le_iSup_of_le (l' ∘ₗ φ.cartan) ?_
  rw [weightSpace_comp W.iSup_weightSpace]
  exact le_iSup₂_of_le l' rfl le_rfl

omit [IsCartanForm B α] in
theorem mem_of_weightSpace_comp_ne_bot (l : Module.Dual ℂ 𝔥)
    (h : weightSpace (fun x => W.H (φ.cartan x)) l ≠ ⊥) : l ∈ Λ := by
  by_contra hl
  refine h ((weightSpace_comp W.iSup_weightSpace φ.cartan l).trans
    (iSup₂_eq_bot.2 fun l' hl' => ?_))
  by_contra h0
  exact hl (hl' ▸ φ.comp_mem l' (W.mem_of_weightSpace_ne_bot l' h0))

theorem K_adjoint_apply (μ l : Module.Dual ℂ 𝔥) (v : W.M)
    (hv : v ∈ weightSpace (fun x => W.H (φ.cartan x)) l) :
    W.K (φ.adjoint μ) v = (hadicPow (pairing B l μ) : ℂ⟦X⟧) • v := by
  suffices h : ⨆ (l' : Module.Dual ℂ 𝔥') (_ : l' ∘ₗ φ.cartan = l), weightSpace W.H l' ≤
      LinearMap.eqLocus (W.K (φ.adjoint μ)) ((hadicPow (pairing B l μ) : ℂ⟦X⟧) • LinearMap.id) from
    h ((weightSpace_comp W.iSup_weightSpace φ.cartan l).le hv)
  refine iSup₂_le fun l' hl v hv => ?_
  rw [LinearMap.mem_eqLocus, W.K_apply _ l' v hv, pairing_eq_form (α := α),
    pairing_eq_form (α := α'), ← hl, φ.form_comp]
  rfl

variable [DecidableEq ι] [Fact (∀ i, α i ∈ Λ)]

/-- The weight representation of the domain of a homomorphism on a weight representation of the
codomain. -/
def pullback : HadicWeightRep Λ B α where
  M := W.M
  H := W.H.comp φ.cartan
  E i := (φ.root i).elim 0 W.E
  F i := (φ.root i).elim 0 W.F
  K μ := W.K (φ.adjoint μ)
  iSup_weightSpace := φ.iSup_weightSpace_comp W
  mem_of_weightSpace_ne_bot := φ.mem_of_weightSpace_comp_ne_bot W
  K_apply := φ.K_adjoint_apply W
  lie_H_E x i := by
    cases h : φ.root i with
    | none => simp
    | some j => exact φ.comp_eq i j h ▸ W.lie_H_E (φ.cartan x) j
  lie_H_F x i := by
    cases h : φ.root i with
    | none => simp
    | some j => exact φ.comp_eq i j h ▸ W.lie_H_F (φ.cartan x) j
  lie_E_F i k := by
    cases hi : φ.root i with
    | none =>
      rw [map_neg, φ.adjoint_eq_zero i hi, neg_zero, sub_self, ite_self]
      simp
    | some j =>
      cases hk : φ.root k with
      | none =>
        rw [if_neg fun e => by rw [e, hk] at hi; cases hi]
        simp
      | some j' =>
        rw [φ.form_root hi hi, map_neg, φ.adjoint_eq i j hi]
        refine (W.lie_E_F j j').trans ?_
        by_cases e : i = k
        · subst e
          rw [if_pos rfl, if_pos (Option.some_injective _ (hi.symm.trans hk))]
        · rw [if_neg e, if_neg fun (e' : j = j') => e (φ.root_inj i k j hi (e' ▸ hk))]
  serre_E := φ.qSerre_elim W.serre_E
  serre_F := φ.qSerre_elim W.serre_F

/-- On a tensor product the generators of the domain act as on the tensor product of the
representations of the domain. -/
theorem generatorOp_pullback_tensorObj (W W' : HadicWeightRep Λ' B' α') (g : 𝔥 ⊕ ι ⊕ ι) :
    generatorOp (φ.pullback (W.tensorObj W')) g =
      generatorOp ((φ.pullback W).tensorObj (φ.pullback W')) g := by
  obtain x | i | i := g
  · rfl
  · change (φ.root i).elim 0 (W.tensorObj W').E =
      TensorProduct.map ((φ.root i).elim 0 W.E) (W'.K (φ.adjoint (α i))) +
        TensorProduct.map (1 : Module.End ℂ⟦X⟧ W.M) ((φ.root i).elim 0 W'.E)
    cases h : φ.root i with
    | none =>
      simp only [Option.elim_none, TensorProduct.map_zero_left, TensorProduct.map_zero_right]
      exact (add_zero _).symm
    | some j =>
      rw [φ.adjoint_eq i j h]
      rfl
  · change (φ.root i).elim 0 (W.tensorObj W').F =
      TensorProduct.map ((φ.root i).elim 0 W.F) (1 : Module.End ℂ⟦X⟧ W'.M) +
        TensorProduct.map (W.K (φ.adjoint (-α i))) ((φ.root i).elim 0 W'.F)
    cases h : φ.root i with
    | none =>
      simp only [Option.elim_none, TensorProduct.map_zero_left, TensorProduct.map_zero_right]
      exact (add_zero _).symm
    | some j =>
      rw [map_neg, φ.adjoint_eq i j h]
      rfl

end DatumHom

end FurtherTheory
