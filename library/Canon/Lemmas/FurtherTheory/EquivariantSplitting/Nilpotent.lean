import Canon.Lemmas.FurtherTheory.EquivariantSplitting.FormMap
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Fields that are invertible up to a filtration

A homogeneous field of degree zero acts invertibly on the cochains once its part without generators
is the sum of an invertible operator and one that raises a finite filtration.

## Main results

* `FurtherTheory.EquivariantSplitting.bijective_actC`: the action of such a field is bijective.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace

namespace FurtherTheory.EquivariantSplitting

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {W : Type*} [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ (EquivGroup G n ℓ) W}
  {σ : W →ₗ[ℂ] W}

theorem bijective_actC {Γ : Subgroup (StrongGroup G n ℓ)} (hσ : ∀ w, σ (σ w) = w) {f : S.Field W W}
    (hf : IsHomogeneousFor S Γ ρ σ ρ σ 0 f) {K : ℕ → Submodule ℂ W} {N : ℕ} (hK₀ : K 0 = ⊤)
    (hKN : K N = ⊥) (hK : Antitone K) {L : Module.End ℂ W} (hL : Function.Bijective L)
    (hLK : ∀ k, ∀ w ∈ K k, ∃ w' ∈ K k, L w' = w)
    (h₀ : ∀ z k, ∀ w ∈ K k, f ∅ z w - L w ∈ K (k + 1))
    (h₁ : ∀ T : Finset (Root n ℓ), T ≠ ∅ → ∀ z k, ∀ w ∈ K k, f T z w ∈ K k) :
    Function.Bijective (actC σ σ f hf.regular) := by
  let e := LinearEquiv.ofBijective L hL
  have he : ∀ k, ∀ w ∈ K k, e.symm w ∈ K k := by
    intro k w hw
    obtain ⟨w', hw', rfl⟩ := hLK k w hw
    rwa [show e.symm (L w') = w' from e.symm_apply_apply w']
  let M : S.cochains W ≃ₗ[ℂ] S.cochains W :=
    { toFun := fun m => ⟨fun T z => e.symm (m.1 T z), fun T =>
        linearMap_comp_mem_regularMaps e.symm.toLinearMap (m.2 T)⟩
      invFun := fun m => ⟨fun T z => L (m.1 T z), fun T =>
        linearMap_comp_mem_regularMaps L (m.2 T)⟩
      map_add' := fun m m' => Subtype.ext (funext fun T => funext fun z => map_add e.symm _ _)
      map_smul' := fun c m => Subtype.ext (funext fun T => funext fun z => map_smul e.symm _ _)
      left_inv := fun m => Subtype.ext (funext fun T => funext fun z => e.apply_symm_apply _)
      right_inv := fun m => Subtype.ext (funext fun T => funext fun z => e.symm_apply_apply _) }
  let E : Module.End ℂ (S.cochains W) := M.toLinearMap ∘ₗ actC σ σ f hf.regular - 1
  have hE : ∀ (j : ℕ) (m : S.cochains W), (∀ T z, m.1 T z ∈ K (j - T.card)) →
      ∀ T z, (E m).1 T z ∈ K (j + 1 - T.card) := by
    intro j m hm T z
    have h₂ : (E m).1 T z = e.symm (S.act σ σ f m.1 T z - L (m.1 T z)) := by
      rw [map_sub, show e.symm (L (m.1 T z)) = m.1 T z from e.symm_apply_apply _]
      rfl
    rw [h₂]
    refine he _ _ ?_
    rw [act, Forms.mul, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset T),
      Finset.sdiff_empty, Forms.shuffle_empty_left, one_smul, conjParity_pow_field hf.parity hσ,
      add_sub_right_comm]
    refine add_mem ?_ (Submodule.sum_mem _ fun U hU => Submodule.smul_mem _ _ ?_)
    · have h₃ : ((-1 : ℂ) ^ ((0 : ℤ) + (∅ : Finset (Root n ℓ)).card)) ^ T.card = 1 := by simp
      rw [h₃, one_smul]
      exact hK (by omega) (h₀ z _ _ (hm T z))
    · rw [Finset.mem_erase, Finset.mem_powerset] at hU
      rw [conjParity_pow_field hf.parity hσ]
      refine Submodule.smul_mem _ _ (hK ?_ (h₁ U hU.1 z _ _ (hm (T \ U) z)))
      have h₃ := Finset.card_sdiff_add_card_eq_card hU.2
      have h₄ := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hU.1)
      omega
  have hpow : ∀ (j : ℕ) (m : S.cochains W) T z, ((E ^ j) m).1 T z ∈ K (j - T.card) := by
    intro j
    induction j with
    | zero =>
      intro m T z
      rw [Nat.zero_sub, hK₀]
      trivial
    | succ j ih =>
      intro m
      rw [pow_succ', Module.End.mul_apply]
      exact hE j _ (ih m)
  have hnil : IsNilpotent E := by
    refine ⟨N + Fintype.card (Root n ℓ), LinearMap.ext fun m => Subtype.ext (funext fun T =>
      funext fun z => (Submodule.mem_bot ℂ).1 (hKN ▸ hK ?_ (hpow _ m T z)))⟩
    have := Finset.card_le_univ T
    omega
  have hu : IsUnit (1 + E) := IsNilpotent.isUnit_one_add (R := Module.End ℂ (S.cochains W)) hnil
  rw [Module.End.isUnit_iff] at hu
  have hM : M ∘ actC σ σ f hf.regular = (1 + E : Module.End ℂ (S.cochains W)) :=
    congrArg DFunLike.coe (add_sub_cancel (1 : Module.End ℂ (S.cochains W))
      (M.toLinearMap ∘ₗ actC σ σ f hf.regular)).symm
  rw [← hM] at hu
  exact (Function.Bijective.of_comp_iff' M.bijective _).1 hu

end FurtherTheory.EquivariantSplitting
