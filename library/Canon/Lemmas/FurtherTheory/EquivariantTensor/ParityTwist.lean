/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.MatrixFactorization.Equivariant.TensorForms

/-!
# The twist of an equivariant factorization by the parity of forms

Multiplying the field of a map at a set `T` of roots by `(-1) ^ |T|`, and that of a differential by
`(-1) ^ (|T| + 1)`, is a functor on equivariant factorizations that respects homotopies. It
changes between the two signs with which odd operators may pass a factor of a tensor product.

## Main results

* `FurtherTheory.EquivariantTensor.parityTwist`: the functor.
* `FurtherTheory.EquivariantTensor.homotopic_parityTwist`: it respects homotopies.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.EquivariantFactorization

namespace FurtherTheory.EquivariantTensor

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}

/-- The action of a twisted field on twisted cochains is the twist of the action. -/
theorem act_parityTwist {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W']
    [Module ℂ W'] (σ : W →ₗ[ℂ] W) (σ' : W' →ₗ[ℂ] W') (f : S.Field W W')
    (m : Finset (Root n ℓ) → S.Point → W) :
    S.act σ σ' (fun T z => (-1 : ℂ) ^ T.card • f T z) (Forms.totalSign LinearMap.id m) =
      Forms.totalSign LinearMap.id (S.act σ σ' f m) := by
  funext T z
  simp only [BorelSpace.act, Forms.mul, Forms.totalSign, LinearMap.id_coe, id_eq, map_smul,
    LinearMap.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun A hA => ?_
  have hc : A.card + (T \ A).card = T.card := by
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.mem_powerset.1 hA)]
  rw [← hc, pow_add]
  simp only [smul_smul]
  congr 1
  ring

/-- With the opposite sign the action is negated. -/
theorem act_parityTwist_neg {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W']
    [Module ℂ W'] (σ : W →ₗ[ℂ] W) (σ' : W' →ₗ[ℂ] W') (f : S.Field W W')
    (m : Finset (Root n ℓ) → S.Point → W) :
    S.act σ σ' (fun T z => (-1 : ℂ) ^ (T.card + 1) • f T z) (Forms.totalSign LinearMap.id m) =
      -Forms.totalSign LinearMap.id (S.act σ σ' f m) := by
  rw [← act_parityTwist, ← BorelSpace.neg_act]
  congr 1
  funext T z
  simp [pow_succ]

/-- Twisting twice does nothing. -/
theorem parityTwist_parityTwist {W : Type*} [AddCommGroup W] [Module ℂ W]
    (m : Finset (Root n ℓ) → S.Point → W) :
    Forms.totalSign LinearMap.id (Forms.totalSign LinearMap.id m) = m := by
  funext T z
  simp [Forms.totalSign, smul_smul, ← mul_pow]

/-- A twisted field is homogeneous of the same degree. -/
theorem isHomogeneous_parityTwist {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W']
    [Module ℂ W'] {ρ : Representation ℂ (EquivGroup G n ℓ) W}
    {ρ' : Representation ℂ (EquivGroup G n ℓ) W'} {σ : W →ₗ[ℂ] W} {σ' : W' →ₗ[ℂ] W'} {p : ℤ}
    {f : S.Field W W'} (hf : S.IsHomogeneous ρ σ ρ' σ' p f) (k : ℕ) :
    S.IsHomogeneous ρ σ ρ' σ' p fun T z => (-1 : ℂ) ^ (T.card + k) • f T z where
  regular T w := Submodule.smul_mem _ _ (hf.regular T w)
  parity T z w := by simp [hf.parity T z w, smul_comm ((-1 : ℂ) ^ (T.card + k))]
  equivariant s T z w := by
    show (-1 : ℂ) ^ (T.card + k) • f T _ _ = _ • ρ' _ ((-1 : ℂ) ^ (T.card + k) • f T z w)
    rw [hf.equivariant, LinearMap.map_smul, smul_comm]

/-- The twisted differential anticommutes with twisting. -/
theorem total_parityTwist {E : S.Point → ℂ} (X : MixedFactorization S E)
    {m : Finset (Root n ℓ) → S.Point → X.carrier} (hm : m ∈ S.cochains X.carrier) :
    S.totalOp X.rep X.sign (fun T z => (-1 : ℂ) ^ (T.card + 1) • X.diff T z)
        (Forms.totalSign LinearMap.id m) =
      -Forms.totalSign LinearMap.id (X.total m) := by
  show S.ce X.rep _ + _ = -Forms.totalSign _ (S.ce X.rep m + _)
  rw [Forms.totalSign_add, neg_add, BorelSpace.ce, BorelSpace.ce,
    BorelSpace.totalSign_ceOn (σ := LinearMap.id) X.rational (fun _ _ => rfl) hm, neg_neg,
    act_parityTwist_neg]

/-- Twisting commutes with negation. -/
theorem parityTwist_neg {W : Type*} [AddCommGroup W] [Module ℂ W]
    (m : Finset (Root n ℓ) → S.Point → W) :
    Forms.totalSign LinearMap.id (-m) = -Forms.totalSign LinearMap.id m := by
  funext T z
  simp [Forms.totalSign]

/-- A twisted map commutes with the twisted differentials. -/
theorem parityTwist_comm {E : S.Point → ℂ} {X Y : MixedFactorization S E} (f : X ⟶ Y)
    {m : Finset (Root n ℓ) → S.Point → X.carrier} (hm : m ∈ S.cochains X.carrier) :
    S.act X.sign Y.sign (fun T z => (-1 : ℂ) ^ T.card • f.field T z)
        (S.totalOp X.rep X.sign (fun T z => (-1 : ℂ) ^ (T.card + 1) • X.diff T z) m) =
      S.totalOp Y.rep Y.sign (fun T z => (-1 : ℂ) ^ (T.card + 1) • Y.diff T z)
        (S.act X.sign Y.sign (fun T z => (-1 : ℂ) ^ T.card • f.field T z) m) := by
  have hm' : Forms.totalSign (LinearMap.id : X.carrier →ₗ[ℂ] X.carrier) m ∈
      S.cochains X.carrier := BorelSpace.totalSign_mem_cochains (S := S) LinearMap.id hm
  rw [← parityTwist_parityTwist m, total_parityTwist X hm', BorelSpace.act_neg, act_parityTwist,
    act_parityTwist, total_parityTwist Y (BorelSpace.act_mem_cochains f.homogeneous.regular hm'),
    f.comm _ hm']

/-- The functor that reverses the sign of the forms of odd degree of maps and of even degree of
differentials. -/
def parityTwist {E : S.Point → ℂ} :
    MixedFactorization S E ⥤ MixedFactorization S E where
  obj X := { X with
    diff := fun T z => (-1 : ℂ) ^ (T.card + 1) • X.diff T z
    diff_of_copy_ne := nofun
    homogeneous := isHomogeneous_parityTwist X.homogeneous 1
    filtered := let ⟨N, Φ, h0, hN, ha, hr, hs, hd⟩ := X.filtered
      ⟨N, Φ, h0, hN, ha, hr, hs, fun T hT z k w hw => Submodule.smul_mem _ _ (hd T hT z k w hw)⟩
    total_total := fun m hm => by
      have hm' := BorelSpace.totalSign_mem_cochains (S := S) LinearMap.id hm
      rw [← parityTwist_parityTwist m, total_parityTwist X hm', ← parityTwist_neg,
        total_parityTwist X (neg_mem (X.total_mem_cochains hm')),
        ← zero_sub (X.total (Forms.totalSign LinearMap.id m)),
        X.total_sub (Submodule.zero_mem _) (X.total_mem_cochains hm'), total_zero, zero_sub,
        parityTwist_neg, neg_neg,
        show X.total (X.total (Forms.totalSign LinearMap.id m)) = S.potentialMul E _ from
          X.total_total _ hm']
      funext T z
      simp only [BorelSpace.potentialMul, Forms.totalSign, LinearMap.id_coe, id_eq, smul_smul]
      ring_nf }
  map {X Y} f :=
    { field := fun T z => (-1 : ℂ) ^ T.card • f.field T z
      homogeneous := isHomogeneous_parityTwist f.homogeneous 0
      comm := fun m hm => parityTwist_comm f hm }
  map_id X := Hom.ext <| funext fun T => funext fun z => by
    show (-1 : ℂ) ^ T.card • S.idField X.carrier T z = S.idField X.carrier T z
    by_cases h : T = ∅
    · simp [h]
    · simp [BorelSpace.idField, Forms.single_apply_ne h]
  map_comp {X Y Z} f g := Hom.ext <| funext fun T => funext fun z => LinearMap.ext fun w => by
    show (-1 : ℂ) ^ T.card • S.compField Y.sign Z.sign g.field f.field T z w =
      S.compField Y.sign Z.sign (fun T z => (-1 : ℂ) ^ T.card • g.field T z)
        (fun T z => (-1 : ℂ) ^ T.card • f.field T z) T z w
    simp only [BorelSpace.compField_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun A hA => ?_
    have hc : A.card + (T \ A).card = T.card := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.mem_powerset.1 hA)]
    simp only [LinearMap.smul_apply, map_smul, smul_smul, ← hc, pow_add]
    congr 1
    ring

/-- Twisting keeps homotopies. -/
theorem homotopic_parityTwist {E : S.Point → ℂ} {A B : MixedFactorization S E}
    {a b : A ⟶ B} (h : homotopic a b) : homotopic (parityTwist.map a) (parityTwist.map b) := by
  obtain ⟨k, hk, e⟩ := h
  refine ⟨fun T z => (-1 : ℂ) ^ (T.card + 1) • k T z, isHomogeneous_parityTwist hk 1,
    fun (m : Finset (Root n ℓ) → S.Point → A.carrier) (hm : m ∈ S.cochains A.carrier) => ?_⟩
  have hm' : Forms.totalSign (LinearMap.id : A.carrier →ₗ[ℂ] A.carrier) m ∈
      S.cochains A.carrier := BorelSpace.totalSign_mem_cochains (S := S) LinearMap.id hm
  have hk' := BorelSpace.act_mem_cochains (σ := A.sign) (σ' := B.sign) hk.regular hm'
  show S.act A.sign B.sign
      (((fun T z => (-1 : ℂ) ^ T.card • a.field T z) : S.Field A.carrier B.carrier) -
        ((fun T z => (-1 : ℂ) ^ T.card • b.field T z) : S.Field A.carrier B.carrier)) m =
    S.totalOp B.rep B.sign (fun T z => (-1 : ℂ) ^ (T.card + 1) • B.diff T z)
        (S.act A.sign B.sign (fun T z => (-1 : ℂ) ^ (T.card + 1) • k T z) m) +
      S.act A.sign B.sign (fun T z => (-1 : ℂ) ^ (T.card + 1) • k T z)
        (S.totalOp A.rep A.sign (fun T z => (-1 : ℂ) ^ (T.card + 1) • A.diff T z) m)
  rw [← parityTwist_parityTwist m, BorelSpace.sub_act, act_parityTwist, act_parityTwist,
    act_parityTwist_neg, total_parityTwist A hm', BorelSpace.act_neg, act_parityTwist_neg, neg_neg, ← parityTwist_neg,
    total_parityTwist B (neg_mem hk'), ← zero_sub (S.act A.sign B.sign k _),
    B.total_sub (Submodule.zero_mem _) hk', total_zero, zero_sub, parityTwist_neg, neg_neg]
  have hs := e _ hm'
  rw [BorelSpace.sub_act] at hs
  have := congrArg (Forms.totalSign (LinearMap.id : B.carrier →ₗ[ℂ] B.carrier)) hs
  rw [Forms.totalSign_add, sub_eq_add_neg, Forms.totalSign_add, parityTwist_neg,
    ← sub_eq_add_neg] at this
  exact this

end FurtherTheory.EquivariantTensor

end
