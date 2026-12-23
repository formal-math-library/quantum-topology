import Canon.Lemmas.FurtherTheory.OblomkovRozansky.CochainMaps
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.FiniteConvolution.Scaling

/-!
# Operators on cochains that raise weights and levels

An operator on the cochains of a configuration space that is linear over the forms is locally
nilpotent if, where the matrices vanish, its part without forms raises a finite filtration, and the
weights of the scaling of the matrices are bounded.

## Main results

* `FurtherNotions.OblomkovRozansky.exists_pow_eq_zero`: this criterion.
-/

noncomputable section

open Matrix MatrixFactorization OblomkovRozansky MatrixFactorization.BorelSpace
open FurtherTheory FurtherTheory.EquivariantSplitting
open LinearAlgebraicGroup (regularFunctions)

namespace FurtherNotions.OblomkovRozansky

variable {n ℓ : ℕ} {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']

section Act

variable {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {σ : W →ₗ[ℂ] W} {σ' : W' →ₗ[ℂ] W'} {p : ℤ}

/-- The values of the action of a field lie in a subspace that contains its products with the values
of the form. -/
theorem act_apply_mem {f : S.Field W W'}
    (hf : ∀ T z w, σ' (f T z w) = (-1 : ℂ) ^ (p + T.card) • f T z (σ w)) (hσ : ∀ w, σ (σ w) = w)
    {m : Finset (Root n ℓ) → S.Point → W} {T : Finset (Root n ℓ)} {z : S.Point}
    {Q : Submodule ℂ W'} (h : ∀ U ⊆ T, f U z (m (T \ U) z) ∈ Q) : S.act σ σ' f m T z ∈ Q := by
  rw [act, Forms.mul]
  refine Q.sum_mem fun U hU => Q.smul_mem _ ?_
  rw [conjParity_pow_field hf hσ]
  exact Q.smul_mem _ (h U (Finset.mem_powerset.1 hU))

end Act

/-! ### Weights -/

variable {ρ : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n ℓ) W} {σ : W →ₗ[ℂ] W}

/-- Every vector of a rational representation has bounded weights. -/
theorem exists_mem_lowest (hρ : IsRationalRep (regularFunctions (Fin n) ℂ) ρ) (w : W) :
    ∃ e, w ∈ lowest ρ e := by
  have key : ∀ f ∈ equivGroupRing (regularFunctions (Fin n) ℂ) n ℓ, ∃ (k : ℕ), ∃ p ∈ polyRing,
      ∀ s : ℂˣ, f (strongIncl _ n ℓ (scaling n ℓ s)) = (s : ℂ) ^ (-k : ℤ) * p s := by
    have hc : ∀ c : ℂ, ∃ (k : ℕ), ∃ p ∈ polyRing, ∀ s : ℂˣ, c = (s : ℂ) ^ (-k : ℤ) * p s :=
      fun c => ⟨0, _, polyRing.algebraMap_mem c, fun s => by simp⟩
    intro f hf
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ((⟨b, -, rfl⟩ | ⟨q, rfl⟩) | ⟨q, rfl⟩) | hx
      · exact hc (b 1)
      · obtain ⟨k, p, hp, e⟩ := hc ((1 : Matrix (Fin n) (Fin n) ℂ) q.2.1 q.2.2)
        exact ⟨k, p, hp, fun s => by rw [← e s]; simp [strongIncl, scaling]⟩
      · obtain ⟨k, p, hp, e⟩ := hc 1
        exact ⟨k, p, hp, fun s => by rw [← e s]; simp [strongIncl, scaling]⟩
      · rcases hx with rfl | rfl | rfl | rfl
        · exact ⟨1, 1, polyRing.one_mem, fun s => by simp [strongIncl, scaling]⟩
        · exact ⟨0, _, id_mem_polyRing, fun s => by simp [strongIncl, scaling]⟩
        · exact ⟨0, _, polyRing.pow_mem id_mem_polyRing 2, fun s => by simp [strongIncl, scaling]⟩
        · exact ⟨2, 1, polyRing.one_mem, fun s => by simp [strongIncl, scaling]⟩
    | algebraMap c => exact hc c
    | add x y _ _ hx hy =>
      obtain ⟨k, p, hp, ep⟩ := hx
      obtain ⟨l, q, hq, eq⟩ := hy
      refine ⟨k + l, _, polyRing.add_mem (polyRing.mul_mem (polyRing.pow_mem id_mem_polyRing l) hp)
        (polyRing.mul_mem (polyRing.pow_mem id_mem_polyRing k) hq), fun s => ?_⟩
      simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, ep, eq, zpow_neg, zpow_natCast,
        Nat.cast_add, neg_add, zpow_add₀ s.ne_zero]
      field_simp
    | mul x y _ _ hx hy =>
      obtain ⟨k, p, hp, ep⟩ := hx
      obtain ⟨l, q, hq, eq⟩ := hy
      refine ⟨k + l, _, polyRing.mul_mem hp hq, fun s => ?_⟩
      simp only [Pi.mul_apply, ep, eq, Nat.cast_add, neg_add, zpow_add₀ s.ne_zero]
      ring
  refine (regularMaps_induction (P := fun f : EquivGroup (GL (Fin n) ℂ) n ℓ → W =>
    ∃ (k : ℕ), ∃ p ∈ regularMaps polyRing W, ∀ s : ℂˣ, f (strongIncl _ n ℓ (scaling n ℓ s)) =
      (s : ℂ) ^ (-k : ℤ) • p s) (hρ w) (fun a ha v => ?_) fun f g hf hg => ?_).elim
      fun k hk => ⟨-k, hk⟩
  · obtain ⟨k, p, hp, e⟩ := key a ha
    exact ⟨k, _, smul_vec_mem_regularMaps hp v, fun s => by
      show a _ • v = _
      rw [e, smul_smul]⟩
  · obtain ⟨k, p, hp, ep⟩ := hf
    obtain ⟨l, q, hq, eq⟩ := hg
    refine ⟨k + l, _, add_mem (smul_mem_regularMaps (polyRing.pow_mem id_mem_polyRing l) hp)
      (smul_mem_regularMaps (polyRing.pow_mem id_mem_polyRing k) hq), fun s => ?_⟩
    simp only [Pi.add_apply, Pi.pow_apply, ep, eq, smul_add, smul_smul, Nat.cast_add, neg_add,
      zpow_add₀ s.ne_zero, zpow_neg, zpow_natCast]
    congr 2
    · field_simp
    · field_simp

/-- The values of a cochain have bounded weights. -/
theorem exists_forall_mem_lowest (hρ : IsRationalRep (regularFunctions (Fin n) ℂ) ρ)
    (m : (configurationSpace n ℓ).cochains W) : ∃ e, ∀ T z, m.1 T z ∈ lowest ρ e := by
  have h : ∀ T, ∃ e, ∀ z, m.1 T z ∈ lowest ρ e := fun T =>
    regularMaps_induction (P := fun f => ∃ e, ∀ z, f z ∈ lowest ρ e) (m.2 T)
      (fun a _ v => (exists_mem_lowest hρ v).imp fun e he z => Submodule.smul_mem _ _ he)
      fun f g ⟨e, he⟩ ⟨e', he'⟩ => ⟨min e e', fun z => add_mem
        (lowest_antitone (min_le_left _ _) (he z)) (lowest_antitone (min_le_right _ _) (he' z))⟩
  choose e he using h
  obtain ⟨e₀, he₀⟩ := (Set.finite_range e).bddBelow
  exact ⟨e₀, fun T z => lowest_antitone (he₀ ⟨T, rfl⟩) (he T z)⟩

/-- **Local nilpotency.** -/
theorem exists_pow_eq_zero (hW : IsParityRep (regularFunctions (Fin n) ℂ) ρ σ)
    {N : Module.End ℂ ((configurationSpace n ℓ).cochains W)} (hN : IsFormMap ⊤ 0 ρ σ ρ σ N)
    {Ψ : ℕ → Submodule ℂ W} {K : ℕ} (h₀ : Ψ 0 = ⊤) (hK : Ψ K = ⊥) {E : ℤ} (hE : lowest ρ E = ⊥)
    (h : ∀ z k, ∀ w ∈ Ψ k, (N (constC w)).1 ∅ (scale 0 z) ∈ Ψ (k + 1))
    (m : (configurationSpace n ℓ).cochains W) : ∃ j : ℕ, (N ^ j) m = 0 := by
  obtain ⟨hf, hact⟩ := isHomogeneousFor_operatorField hW hW hN
  have hf' := isHomogeneous_of_for hf
  let Q : ℤ → ℕ → Submodule ℂ W := fun e k => lowest ρ e ⊓ Ψ k ⊔ lowest ρ (e + 1)
  have hQ : ∀ e k U z, ∀ w ∈ Q e k, operatorField N U z w ∈ Q e (k + 1) := by
    intro e k U z w hw
    obtain ⟨v, hv, u, hu, rfl⟩ := Submodule.mem_sup.1 hw
    rw [map_add]
    refine add_mem ?_ (Submodule.mem_sup_right (lowest_antitone (by omega)
      (field_mem_lowest hf' U z hu)))
    by_cases hU : U = ∅
    · subst hU
      rw [← sub_add_cancel (operatorField N ∅ z v) (operatorField N ∅ (scale 0 z) v)]
      refine add_mem (Submodule.mem_sup_right (lowest_antitone (by simp)
        (field_sub_mem_lowest hf' ∅ z hv.1))) (Submodule.mem_sup_left ⟨lowest_antitone (by simp)
          (field_mem_lowest hf' ∅ (scale 0 z) hv.1), h z k v hv.2⟩)
    · have := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hU)
      exact Submodule.mem_sup_right (lowest_antitone (by omega) (field_mem_lowest hf' U z hv.1))
  have hstep : ∀ e k (m : (configurationSpace n ℓ).cochains W), (∀ T z, m.1 T z ∈ Q e k) →
      ∀ T z, (N m).1 T z ∈ Q e (k + 1) := fun e k m hm T z => by
    rw [← hact m]
    exact act_apply_mem hf.parity hW.sign_sign fun U _ => hQ e k U z _ (hm _ z)
  have hpow : ∀ e j (m : (configurationSpace n ℓ).cochains W), (∀ T z, m.1 T z ∈ lowest ρ e) →
      ∀ T z, ((N ^ j) m).1 T z ∈ Q e j := fun e j m hm => by
    induction j with
    | zero => exact fun T z => Submodule.mem_sup_left ⟨hm T z, h₀ ▸ Submodule.mem_top⟩
    | succ j ih => rw [pow_succ', Module.End.mul_apply]; exact hstep e j _ ih
  obtain ⟨e, he⟩ := exists_forall_mem_lowest hW.rational m
  have key : ∀ (d : ℕ) (e : ℤ) (m : (configurationSpace n ℓ).cochains W), E ≤ e + d →
      (∀ T z, m.1 T z ∈ lowest ρ e) → ∃ j : ℕ, (N ^ j) m = 0 := by
    intro d
    induction d with
    | zero =>
      refine fun e m hd hm => ⟨0, Subtype.ext (funext fun T => funext fun z => ?_)⟩
      exact (Submodule.mem_bot ℂ).1 (hE ▸ lowest_antitone (by simpa using hd) (hm T z))
    | succ d ih =>
      intro e m hd hm
      obtain ⟨j, hj⟩ := ih (e + 1) ((N ^ K) m) (by push_cast at hd ⊢; omega) fun T z => by
        have := hpow e K m hm T z
        rwa [show Q e K = lowest ρ (e + 1) by simp [Q, hK]] at this
      exact ⟨j + K, by rw [pow_add, Module.End.mul_apply, hj]⟩
  exact key (E - e).toNat e m (by omega) he

end FurtherNotions.OblomkovRozansky
