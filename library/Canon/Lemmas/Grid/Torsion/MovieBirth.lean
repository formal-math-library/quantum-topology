/-
The state of a movie at a birth and at a death of a small unknot.
-/
import Canon.Lemmas.Grid.Torsion.LevelMovieState

/-!
# The state of a movie at births and deaths

Let a level with one label `j₀` more be two copies of a level: its variable acts on both, the
operator of `j₀` takes the second copy to `v` times the first, the operators of the other labels
keep the first, every weight of the smaller level extends to one with parity `0` at `j₀` acting on
both copies alike, and a weight with parity `1` at `j₀` and at one label `t₀` takes the first copy
to the second.  Then the state of a movie passes upwards with `j₀` in a cluster of its own, and
downwards with one death more.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `Grid.Diagram.IsBirthSplitting`: the situation.

## Main results

* `Grid.Diagram.IsBirthSplitting.levelMovieState_birth`: the birth.
* `Grid.Diagram.IsBirthSplitting.levelMovieState_death`: the death.
-/

open Finset Polynomial

namespace Grid

namespace Diagram

variable {M₀ : Type*} [AddCommGroup M₀] [Module (ZMod 2) M₀] {v₀ fK : Module.End (ZMod 2) M₀}
  {n n' l q d k : ℕ} {G : Diagram n} {G' : Diagram n'} {lab : Fin n → Fin (l + 1)}
  {lab' : Fin n' → Fin (l + 2)} {m : Fin (l + 1) → Fin n} {m' : Fin (l + 2) → Fin n'}
  {j₀ : Fin (l + 2)} {t₀ : Fin (l + 1)}

/-- The level of `G'` is two copies of that of `G`, split as at a birth of the label `j₀` next
to the label `t₀`. -/
structure IsBirthSplitting (G : Diagram n) (lab : Fin n → Fin (l + 1))
    (m : Fin (l + 1) → Fin n) (G' : Diagram n') (lab' : Fin n' → Fin (l + 2))
    (m' : Fin (l + 2) → Fin n') (j₀ : Fin (l + 2)) (t₀ : Fin (l + 1))
    (e : (G.collapsedHomology m × G.collapsedHomology m) ≃ₗ[ZMod 2]
      G'.collapsedHomology m') : Prop where
  var : ∀ x y, G'.collapsedVar m' (e (x, y)) = e (G.collapsedVar m x, G.collapsedVar m y)
  born : ∀ F, IsInduced G' m' G' m' (G'.oneXOp (univ.filter fun c => lab' c = j₀)) F →
    ∀ x y, F (e (x, y)) = e (G.collapsedVar m y, 0)
  old : ∀ t F F', IsInduced G m G m (G.oneXOp (univ.filter fun c => lab c = t)) F →
    IsInduced G' m' G' m' (G'.oneXOp (univ.filter fun c => lab' c = j₀.succAbove t)) F' →
      ∀ x, F' (e (x, 0)) = e (F x, 0)
  diag : ∀ c, ∃ c', G'.labelParity lab' c' j₀ = 0 ∧
    (∀ t, G'.labelParity lab' c' (j₀.succAbove t) = G.labelParity lab c t) ∧
      ∀ x y, G'.cellMap m' c' (e (x, y)) = e (G.cellMap m c x, G.cellMap m c y)
  next : ∃ c', G'.labelParity lab' c' j₀ = 1 ∧
    (∀ t, G'.labelParity lab' c' (j₀.succAbove t) = if t = t₀ then 1 else 0) ∧
      ∀ x y, G'.cellMap m' c' (e (x, y)) = e (0, x)

/-- Maps from a module split in two agree if they agree on all pairs. -/
theorem linearMap_ext_pair {A B N : Type*} [AddCommGroup A] [Module (ZMod 2) A] [AddCommGroup B]
    [Module (ZMod 2) B] [AddCommGroup N] [Module (ZMod 2) N] (e : (A × A) ≃ₗ[ZMod 2] B)
    (u w : B →ₗ[ZMod 2] N) (h : ∀ x y, u (e (x, y)) = w (e (x, y))) : u = w :=
  LinearMap.ext fun z => by
    obtain ⟨⟨x, y⟩, rfl⟩ := e.surjective z
    exact h x y

/-- Parities are linear in the weights. -/
theorem labelParity_smul (G : Diagram n) (lab : Fin n → Fin (l + 1)) (a : ZMod 2)
    (c : Fin n × Fin n → ZMod 2) (t : Fin (l + 1)) :
    G.labelParity lab (a • c) t = a * G.labelParity lab c t := by
  simp [labelParity, mul_sum, mul_assoc]

namespace IsBirthSplitting

variable {e : (G.collapsedHomology m × G.collapsedHomology m) ≃ₗ[ZMod 2]
  G'.collapsedHomology m'}

/-- The operator of any weight in the two copies: that of a weight of the smaller level with
the parities moved from `j₀` to `t₀`, and the parity at `j₀` from the first copy to the second. -/
theorem exists_cellMap_apply (h : IsBirthSplitting G lab m G' lab' m' j₀ t₀ e)
    (ε' : G'.Component ≃ Fin (l + 2)) (hε' : ∀ c, ε' (G'.comp c) = lab' c)
    (hm' : ∀ t, lab' (m' t) = t) (r : (Fin n' × Fin n' → ZMod 2) → Fin n × Fin n → ZMod 2)
    (hr : ∀ c t, G.labelParity lab (r c) t = G'.labelParity lab' c (j₀.succAbove t) +
      if t = t₀ then G'.labelParity lab' c j₀ else 0)
    (c : Fin n' × Fin n' → ZMod 2) (x y : G.collapsedHomology m) :
    G'.cellMap m' c (e (x, y)) = e (G.cellMap m (r c) x,
      G.cellMap m (r c) y + G'.labelParity lab' c j₀ • x) := by
  obtain ⟨w₀, hw₀, hw₀', hw₀M⟩ := h.next
  obtain ⟨c', hext₀, hext, hextM⟩ := h.diag (r c)
  have hpar : ∀ t, G'.labelParity lab' c t =
      G'.labelParity lab' (c' + G'.labelParity lab' c j₀ • w₀) t := fun t => by
    rw [labelParity_add, labelParity_smul]
    induction t using Fin.succAboveCases j₀ with
    | x => rw [hext₀, hw₀, zero_add, mul_one]
    | p t =>
      rw [hext, hr, hw₀', mul_ite, mul_one, mul_zero, add_assoc, ZModModule.add_self, add_zero]
  have hc : G'.cellMap m' c = G'.cellMap m' (c' + G'.labelParity lab' c j₀ • w₀) :=
    cellMap_eq_of_labelParity_eq ε' hε' hm' hpar
  generalize G'.labelParity lab' c j₀ = a at hc
  rw [hc]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hextM, hw₀M]
  exact ((e.map_add _ _).trans (congrArg _ (e.map_smul a (0, x)))).symm.trans
    (congrArg e (Prod.ext (by simp) (by simp)))

/-- **A birth**: the new label is a cluster of its own; `t₀` lies in the cluster of the bottom. -/
theorem levelMovieState_birth (h : IsBirthSplitting G lab m G' lab' m' j₀ t₀ e)
    (ε : G.Component ≃ Fin (l + 1)) (hε : ∀ c, ε (G.comp c) = lab c)
    (ε' : G'.Component ≃ Fin (l + 2)) (hε' : ∀ c, ε' (G'.comp c) = lab' c)
    (hm' : ∀ t, lab' (m' t) = t) {cl : Fin (l + 1) → Option (Fin q)} (ht₀ : cl t₀ = none)
    (hs : LevelMovieState v₀ fK G lab m cl d k) :
    LevelMovieState v₀ fK G' lab' m'
      (Fin.insertNth (α := fun _ => Option (Fin (q + 1))) j₀ (some (Fin.last q))
        fun t => (cl t).map Fin.castSucc) d k := by
  intro f' hf'
  obtain ⟨f, hf⟩ := G.exists_labelOps ε hε m
  have hlab : Function.Surjective lab := fun t => by
    obtain ⟨c, hc⟩ := G.comp_surjective (ε.symm t)
    exact ⟨c, by rw [← hε, hc, ε.apply_symm_apply]⟩
  have hsum : ∀ c, ∑ t, (G'.labelParity lab' c (j₀.succAbove t) +
      if t = t₀ then G'.labelParity lab' c j₀ else 0) = 0 := fun c => by
    rw [sum_add_distrib, sum_ite_eq' univ t₀, if_pos (mem_univ _), add_comm,
      ← Fin.sum_univ_succAbove _ j₀, G'.sum_labelParity]
  choose r _ hr using fun c => G.exists_labelParity_eq hlab (m 0) (hsum c)
  have hA := h.exists_cellMap_apply ε' hε' hm' r fun c t => hr c t
  set b : G.collapsedHomology m →ₗ[ZMod 2] G'.collapsedHomology m' :=
    e.toLinearMap ∘ₗ LinearMap.inl _ _ _
  set δ : G'.collapsedHomology m' →ₗ[ZMod 2] G.collapsedHomology m :=
    LinearMap.snd _ _ _ ∘ₗ e.symm.toLinearMap
  set δ₀ : G'.collapsedHomology m' →ₗ[ZMod 2] G.collapsedHomology m :=
    LinearMap.fst _ _ _ ∘ₗ e.symm.toLinearMap
  set τ := finSuccEquiv' j₀
  have key := MovieState.birth (hs f hf) (f' := f' ∘ τ.symm)
    (fun s t => commute_of_isInduced_oneXOp (hf' (τ.symm s)) (hf' (τ.symm t)))
    (proj' := G'.clusterParity lab' (Fin.insertNth (α := fun _ => Option (Fin (q + 1))) j₀
      (some (Fin.last q)) fun t => (cl t).map Fin.castSucc))
    (A' := fun c => G'.cellMap m' c) r (fun c i => ?_)
    (fun c => C (G'.labelParity lab' c j₀)) (fun c => ?_) b δ δ₀
    (v' := G'.collapsedVar m') (LinearMap.ext fun x => ?_) (linearMap_ext_pair e _ _ fun x y => ?_)
    (LinearMap.ext fun x => ?_) (LinearMap.ext fun x => ?_) (fun c => linearMap_ext_pair e _ _ fun x y => ?_)
    (fun c => linearMap_ext_pair e _ _ fun x y => ?_) (fun c => (cellMap_comp_collapsedVar c).symm)
    (fun t => LinearMap.ext fun x => ?_) (LinearMap.ext fun x => ?_)
  · have h1 := key.transport τ.symm (proj' := G'.clusterParity lab' (Fin.insertNth
      (α := fun _ => Option (Fin (q + 1))) j₀ (some (Fin.last q))
      fun t => (cl t).map Fin.castSucc)) (f' := f') (A' := fun c => G'.cellMap m' c) id
      (fun _ => rfl) LinearMap.id LinearMap.id rfl rfl rfl (fun _ => rfl) fun _ => rfl
    have hcl : (fun t => (τ.symm.symm t).elim (some (Fin.last q))
        fun t => (cl t).map Fin.castSucc) = Fin.insertNth (α := fun _ => Option (Fin (q + 1))) j₀
          (some (Fin.last q)) fun t => (cl t).map Fin.castSucc := funext fun t => by
      induction t using Fin.succAboveCases j₀ with
      | x => simp [τ]
      | p t => simp [τ]
    rwa [hcl] at h1
  · simp only [clusterParity_apply, sum_filter, Fin.sum_univ_succAbove _ j₀,
      Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Option.some.injEq]
    rw [if_neg (Fin.castSucc_ne_last i).symm, zero_add]
    refine sum_congr rfl fun t _ => ?_
    rw [hr]
    by_cases ht : cl t = some i
    · rw [if_pos ht, ht, Option.map_some, if_pos rfl, if_neg fun e => by simp [e, ht₀] at ht,
        add_zero]
    · rw [if_neg ht, if_neg fun e => ht (Option.map_injective (Fin.castSucc_injective q)
        (e.trans rfl))]
  · simp only [Polynomial.coeff_C_zero, clusterParity_apply, sum_filter,
      Fin.sum_univ_succAbove _ j₀, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
      if_true]
    refine (add_eq_left.2 (sum_eq_zero fun t _ => if_neg fun e => ?_)).symm
    obtain ⟨i, -, hi⟩ := Option.map_eq_some_iff.1 e
    exact Fin.castSucc_ne_last i hi
  · simp [b, h.var]
  · simp [δ, h.var]
  · simp [b, δ]
  · simp [b, δ₀]
  · simp [δ, δ₀, hA, Algebra.algebraMap_eq_smul_one]
  · simp [δ₀, hA]
  · simp [b, τ, h.old t (f t) (f' (j₀.succAbove t)) (hf t) (hf' _)]
  · simp [b, τ, h.born (f' j₀) (hf' j₀)]

/-- **A death**, with one death more. -/
theorem levelMovieState_death (h : IsBirthSplitting G lab m G' lab' m' j₀ t₀ e)
    (ε' : G'.Component ≃ Fin (l + 2)) (hε' : ∀ c, ε' (G'.comp c) = lab' c)
    {cl : Fin (l + 2) → Option (Fin q)} (hs : LevelMovieState v₀ fK G' lab' m' cl d k) :
    LevelMovieState v₀ fK G lab m (cl ∘ j₀.succAbove) (d + 1) k := by
  intro f hf
  obtain ⟨f', hf'⟩ := G'.exists_labelOps ε' hε' m'
  choose ext hext₀ hext hextM using h.diag
  set τ := finSuccEquiv' j₀
  set b : G.collapsedHomology m →ₗ[ZMod 2] G'.collapsedHomology m' :=
    e.toLinearMap ∘ₗ LinearMap.inl _ _ _
  set δ : G'.collapsedHomology m' →ₗ[ZMod 2] G.collapsedHomology m :=
    LinearMap.snd _ _ _ ∘ₗ e.symm.toLinearMap
  have hre := (hs f' hf').transport τ (proj' := G'.clusterParity lab' cl)
    (f' := f' ∘ τ.symm) (A' := fun c => G'.cellMap m' c) id (fun _ => rfl)
    LinearMap.id LinearMap.id rfl rfl rfl (fun t => by simp) fun _ => rfl
  have key := hre.death (proj' := G.clusterParity lab (cl ∘ j₀.succAbove)) ext
    (fun c => funext fun i => ?_) (f' := f) (A' := fun c => G.cellMap m c) δ b
    (v' := G.collapsedVar m) (linearMap_ext_pair e _ _ fun x y => ?_) (LinearMap.ext fun x => ?_)
    (fun c => LinearMap.ext fun x => ?_) (fun t => LinearMap.ext fun x => ?_)
    (linearMap_ext_pair e _ _ fun x y => ?_) (fun c => (cellMap_comp_collapsedVar c).symm)
    (fun t => (comp_collapsedVar_of_isInduced_oneXOp (hf' (τ.symm t))).symm)
  · simpa [τ, Function.comp_def] using key
  · simp only [clusterParity_apply, sum_filter, Fin.sum_univ_succAbove _ j₀, hext₀, hext,
      ite_self, zero_add, Function.comp_apply]
  · simp [δ, h.var]
  · simp [b, h.var]
  · simp [b, hextM]
  · simp [b, τ, h.old t (f t) (f' (j₀.succAbove t)) (hf t) (hf' _)]
  · simp [b, δ, τ, h.var, h.born (f' j₀) (hf' j₀)]

end IsBirthSplitting

end Diagram

end Grid
