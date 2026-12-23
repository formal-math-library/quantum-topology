import Canon.Lemmas.LieSuper.Ladder.BrauerTensor
import Canon.Lemmas.Links2.Proofs.LieSuper.SuperForm
import Canon.LinearAlgebra.SuperVectorSpace.Homogeneous
import Canon.Topology.Knot.FiniteType.LieWeightSystem.Super
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# Tensors with four indices over a super vector space

`LieSuper.FormData` records the degrees of the vectors of a homogeneous basis and a form on them,
and the proofs compute with the coordinates of tensors with four indices.  On a super vector space
with such a basis the value `LieSuper.FormData.δ` of a closed loop is the superdimension, and
`LieSuper.FormData.s₂` is the official action of the exchange of the two places in the middle.

## Main results

* `Published2.Links.SuperForm.delta_eq_superdim`
* `Published2.Links.SuperForm.coordinates`, `Published2.Links.SuperForm.bijective_coordinates`: the
  coordinates of a tensor.
* `Published2.Links.SuperForm.coordinates_superPermAction_swap`
-/

noncomputable section

open scoped TensorProduct

namespace Published2.Links.SuperForm

variable {K : Type*} [Field K] {I : Type*} (F : LieSuper.FormData K I) {V : Type*} [AddCommGroup V]
  [Module K V]

/-- The dimension of a part of a super vector space is the number of vectors of its degree in a
homogeneous basis. -/
theorem toNat_rank_part [Fintype I] {part : ZMod 2 → Submodule K V} (h : IsCompl (part 0) (part 1))
    (b : Module.Basis I K V) {ε : I → ZMod 2} (hb : ∀ a, b a ∈ part (ε a)) (i : ZMod 2) :
    (Module.rank K (part i)).toNat = (Finset.univ.filter fun a => ε a = i).card := by
  have hp : part i = Submodule.span K (Set.range (b ∘ Subtype.val : {a // ε a = i} → V)) := by
    refine le_antisymm (fun x hx => ?_) (Submodule.span_le.2 ?_)
    · have := mem_span_of_mem_part h hb hx
      rwa [Set.image_eq_range] at this
    · rintro _ ⟨a, rfl⟩
      have := hb a.1
      rwa [a.2] at this
  change Module.finrank K (part i) = _
  rw [hp, finrank_span_eq_card (b.linearIndependent.comp _ Subtype.val_injective),
    Fintype.card_subtype]

/-- **The value of a closed loop is the superdimension**: if a super vector space with a homogeneous
basis of the degrees of `F` has the official superdimension `(p | q)`, then `F.δ` is `p - q`. -/
theorem delta_eq_superdim [DecidableEq I] [Fintype I] (S : SuperVectorSpace K V)
    (b : Module.Basis I K V) (hb : ∀ a, b a ∈ S.part (F.ε a)) :
    F.δ = (S.superdim.1.toNat : K) - (S.superdim.2.toNat : K) := by
  have hsg : ∀ q, F.γ q * F.Gi q (F.bar q) =
      (if F.ε q = 0 then 1 else 0) - if F.ε q = 1 then 1 else 0 := fun q => by
    rw [F.Gi_bar, F.γ_bar', mul_left_comm, F.γ_mul_self, mul_one, LieSuper.FormData.sg]
    rcases F.ε_cases q with h | h <;> simp [h]
  rw [SuperVectorSpace.superdim, toNat_rank_part S.isCompl b hb, toNat_rank_part S.isCompl b hb,
    LieSuper.FormData.δ, Finset.sum_congr rfl fun q _ => hsg q, Finset.sum_sub_distrib,
    Finset.sum_boole, Finset.sum_boole]

/-- The coordinates of a tensor with four factors in a basis. -/
def coordinates (b : Module.Basis I K V) : ⨂[K]^4 V →ₗ[K] LieSuper.Tensor₄ K I where
  toFun t a c d e := (Basis.piTensorProduct fun _ : Fin 4 => b).repr t ![a, c, d, e]
  map_add' s t := by
    funext a c d e
    simp
  map_smul' r t := by
    funext a c d e
    simp

/-- The coordinates of a product of four vectors are the products of their coordinates. -/
theorem coordinates_tprod (b : Module.Basis I K V) (v : Fin 4 → V) (a c d e : I) :
    coordinates b (PiTensorProduct.tprod K v) a c d e =
      b.repr (v 0) a * b.repr (v 1) c * b.repr (v 2) d * b.repr (v 3) e := by
  rw [coordinates, LinearMap.coe_mk, AddHom.coe_mk, Basis.piTensorProduct_repr_tprod_apply,
    Fin.prod_univ_four]
  rfl

/-- Over a finite basis the tensors with four factors are the functions of four indices. -/
theorem bijective_coordinates [Finite I] (b : Module.Basis I K V) :
    Function.Bijective (coordinates b) := by
  have hp : ∀ p : Fin 4 → I, ![p 0, p 1, p 2, p 3] = p := fun p => by
    funext i
    fin_cases i <;> rfl
  refine ⟨fun s t h => ?_, fun T => ?_⟩
  · refine (Basis.piTensorProduct fun _ : Fin 4 => b).repr.injective (Finsupp.ext fun p => ?_)
    have := congrFun (congrFun (congrFun (congrFun h (p 0)) (p 1)) (p 2)) (p 3)
    simpa only [coordinates, LinearMap.coe_mk, AddHom.coe_mk, hp] using this
  · refine ⟨(Basis.piTensorProduct fun _ : Fin 4 => b).repr.symm
      (Finsupp.equivFunOnFinite.symm fun p => T (p 0) (p 1) (p 2) (p 3)), ?_⟩
    funext a c d e
    simp [coordinates]

/-- A permutation of the places of a tensor product of homogeneous vectors permutes the vectors and
gives the sign of the exchanged odd vectors. -/
theorem superPermAction_tprod (𝓛 : ZMod 2 → Submodule K V) [DirectSum.Decomposition 𝓛] {m : ℕ}
    (σ : Equiv.Perm (Fin m)) (ε : Fin m → ZMod 2) (v : Fin m → V) (hv : ∀ i, v i ∈ 𝓛 (ε i)) :
    TensorPower.superPermAction 𝓛 σ (PiTensorProduct.tprod K v) =
      (((σ.superKoszulSign ε : ℤˣ) : ℤ) : K) • PiTensorProduct.tprod K (v ∘ σ.symm) := by
  have key : ∀ p : Fin m → ZMod 2, (PiTensorProduct.reindex K (fun _ => V) σ)
      (PiTensorProduct.map (fun a => (𝓛 (p a)).subtype ∘ₗ
        DirectSum.component K (ZMod 2) (fun i => 𝓛 i) (p a) ∘ₗ
          (DirectSum.decomposeLinearEquiv 𝓛).toLinearMap) (PiTensorProduct.tprod K v)) =
      if p = ε then PiTensorProduct.tprod K (v ∘ σ.symm) else 0 := fun p => by
    rw [PiTensorProduct.map_tprod, PiTensorProduct.reindex_tprod]
    split_ifs with h
    · subst h
      exact congrArg _ (funext fun i => DirectSum.decompose_of_mem_same 𝓛 (hv _))
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      refine (PiTensorProduct.tprod K).map_coord_zero (σ i) ?_
      rw [σ.symm_apply_apply]
      exact DirectSum.decompose_of_mem_ne 𝓛 (hv i) (Ne.symm hi)
  rw [TensorPower.superPermAction, LinearMap.sum_apply]
  refine (Finset.sum_congr rfl fun p _ =>
    congrArg (fun x : ⨂[K]^m V => (((σ.superKoszulSign p : ℤˣ) : ℤ) : K) • x) (key p)).trans ?_
  simp

/-- **Exchanges of the places in the middle agree**: on a super vector space with a homogeneous
basis of the degrees of `F` the operator `F.s₂` is, in coordinates, the official action of the
transposition of the second and the third place. -/
theorem coordinates_superPermAction_swap (𝓛 : ZMod 2 → Submodule K V) [DirectSum.Decomposition 𝓛]
    (b : Module.Basis I K V) (hb : ∀ a, b a ∈ 𝓛 (F.ε a)) (t : ⨂[K]^4 V) :
    coordinates b (TensorPower.superPermAction 𝓛 (Equiv.swap 1 2) t) = F.s₂ (coordinates b t) := by
  refine LinearMap.congr_fun (f := coordinates b ∘ₗ TensorPower.superPermAction 𝓛 (Equiv.swap 1 2))
    (g := F.s₂ ∘ₗ coordinates b) ((Basis.piTensorProduct fun _ : Fin 4 => b).ext fun p => ?_) t
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Basis.piTensorProduct_apply,
    superPermAction_tprod 𝓛 _ (fun i => F.ε (p i)) _ fun i => hb (p i)]
  funext a c d e
  have hs : ∀ q : Fin 4 → ZMod 2, (Equiv.swap (1 : Fin 4) 2).superKoszulSign q =
      if q 2 = 1 ∧ q 1 = 1 then -1 else 1 := by decide
  rw [map_smul, F.s₂_apply, coordinates_tprod, hs]
  change _ * coordinates b _ a c d e = _
  rw [coordinates_tprod]
  have h0 : (Equiv.swap (1 : Fin 4) 2).symm 0 = 0 := rfl
  have h1 : (Equiv.swap (1 : Fin 4) 2).symm 1 = 2 := rfl
  have h2 : (Equiv.swap (1 : Fin 4) 2).symm 2 = 1 := rfl
  have h3 : (Equiv.swap (1 : Fin 4) 2).symm 3 = 3 := rfl
  simp only [Function.comp_apply, h0, h1, h2, h3, b.repr_self]
  by_cases hc : p 2 = c
  · by_cases hd : p 1 = d
    · subst hc hd
      rw [LieSuper.FormData.κ]
      split_ifs <;> simp
    · simp [hd]
  · simp [hc]

end Published2.Links.SuperForm

end
