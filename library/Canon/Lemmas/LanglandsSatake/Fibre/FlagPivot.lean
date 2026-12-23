import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Pivots adapted to a coordinate subspace

For a subspace of `k^σ` a set of pivot coordinates contains at least as many coordinates of a
given set as the intersection with the span of that set has dimension, and some set of pivots
exactly as many.

## Main results

* `LanglandsSatake.finrank_inf_supportedOn_le`: the bound.
* `LanglandsSatake.exists_pivot_supportedOn`: the adapted pivots.
-/

noncomputable section

open Module

namespace LanglandsSatake

variable {k σ : Type*} [Field k] [Fintype σ]

/-- The vectors that vanish outside the coordinates satisfying `R`. -/
def supportedOn (R : σ → Prop) : Submodule k (σ → k) where
  carrier := {v | ∀ p, ¬ R p → v p = 0}
  add_mem' hv hw p hp := by simp [hv p hp, hw p hp]
  zero_mem' _ _ := rfl
  smul_mem' c v hv p hp := by simp [hv p hp]

omit [Fintype σ] in
/-- Membership in a coordinate subspace. -/
theorem mem_supportedOn {R : σ → Prop} {v : σ → k} :
    v ∈ (supportedOn R : Submodule k (σ → k)) ↔ ∀ p, ¬ R p → v p = 0 :=
  Iff.rfl

omit [Fintype σ] in
/-- Pivot coordinates contain at least as many coordinates of a set as the dimension of the
intersection with the span of that set. -/
theorem finrank_inf_supportedOn_le {β : Type*} [Fintype β] (V : Submodule k (σ → k)) (J : β → σ)
    (hJ : ∀ v ∈ V, (∀ b, v (J b) = 0) → v = 0) (R : σ → Prop) [DecidablePred R] :
    finrank k ↥(V ⊓ supportedOn R) ≤ (Finset.univ.filter fun b => R (J b)).card := by
  let f : ↥(V ⊓ supportedOn R) →ₗ[k] ({b // R (J b)} → k) :=
    { toFun v b := v.1 (J b)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun v hv => Subtype.ext (hJ v.1 v.2.1 fun b => ?_)
    by_cases hb : R (J b)
    · exact congrFun hv ⟨b, hb⟩
    · exact v.2.2 _ hb
  refine (LinearMap.finrank_le_finrank_of_injective hf).trans ?_
  rw [finrank_fintype_fun_eq_card, Fintype.card_subtype]

/-- **Adapted pivots.** Some pivot coordinates contain exactly as many coordinates of a set as
that dimension. -/
theorem exists_pivot_supportedOn (V : Submodule k (σ → k)) (R : σ → Prop) [DecidablePred R] :
    ∃ (J : Fin (finrank k V) → σ) (M : Matrix (Fin (finrank k V)) σ k),
      Function.Injective J ∧ M.submatrix id J = 1 ∧ Submodule.span k (Set.range M.row) = V ∧
      (Finset.univ.filter fun b => R (J b)).card = finrank k ↥(V ⊓ supportedOn R) := by
  classical
  let f : σ → Dual k V := fun p => (LinearMap.proj p).comp V.subtype
  have hspan : ⊤ ≤ Submodule.span k (f '' Set.univ) := by
    rw [Set.image_univ]
    refine ge_of_eq ((Subspace.dualCoannihilator_dualAnnihilator_eq).symm.trans ?_)
    refine (congrArg Submodule.dualAnnihilator (eq_bot_iff.2 fun v hv => ?_)).trans
      Submodule.dualAnnihilator_bot
    exact Subtype.ext (funext fun p =>
      (Submodule.mem_dualCoannihilator _).1 hv _ (Submodule.subset_span ⟨p, rfl⟩))
  obtain ⟨s, hs, -, hsspan, hsli⟩ :=
    exists_linearIndepOn_extension (K := k) (v := f) (t := {p | ¬ R p})
      (linearIndepOn_empty k f) (Set.empty_subset _)
  obtain ⟨T, -, hsT, hTspan, hTli⟩ :=
    exists_linearIndepOn_extension (K := k) (v := f) (t := Set.univ) hsli (Set.subset_univ _)
  replace hTspan : ⊤ ≤ Submodule.span k (f '' T) :=
    hspan.trans (Submodule.span_le.2 hTspan)
  let B := Basis.mk (v := fun p : T => f p.1) hTli.linearIndependent (by
    rw [Set.range_comp' f Subtype.val, Subtype.range_coe]
    exact hTspan)
  have hcard : Fintype.card T = finrank k V := by
    rw [← Module.finrank_eq_card_basis B, Subspace.dual_finrank_eq]
  let e : Fin (finrank k V) ≃ T := (Fintype.equivFinOfCardEq hcard).symm
  let J : Fin (finrank k V) → σ := fun b => (e b).1
  have hJinj : Function.Injective J := Subtype.val_injective.comp e.injective
  let π : V →ₗ[k] (Fin (finrank k V) → k) := LinearMap.pi fun b => f (J b)
  have heval : ∀ (v : V) (u : Set σ), (∀ q ∈ u, v.1 q = 0) →
      ∀ p, f p ∈ Submodule.span k (f '' u) → v.1 p = 0 := fun v u hv p hp => by
    have : Submodule.span k (f '' u) ≤ LinearMap.ker (Dual.eval k V v) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨q, hq, rfl⟩
      exact hv q hq
    exact this hp
  have hzero : ∀ v : V, π v = 0 → v = 0 := fun v hv => Subtype.ext (funext fun p =>
    heval v T (fun q hq => by
      have := congrFun hv (e.symm ⟨q, hq⟩)
      simpa [π, J, f] using this) p (hTspan Submodule.mem_top))
  have hπ : Function.Injective π := (injective_iff_map_eq_zero π).2 hzero
  have hπ' : Function.Bijective π := ⟨hπ, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [finrank_fintype_fun_eq_card, Fintype.card_fin])).1 hπ⟩
  let E := LinearEquiv.ofBijective π hπ'
  let M : Matrix (Fin (finrank k V)) σ k := Matrix.of fun b => (E.symm (Pi.single b 1)).1
  have hM : ∀ b c, M b (J c) = if b = c then 1 else 0 := fun b c => by
    have h := congrFun (E.apply_symm_apply (Pi.single b 1)) c
    refine h.trans ?_
    rw [Pi.single_apply]
    simp [eq_comm]
  refine ⟨J, M, hJinj, Matrix.ext fun b c => (hM b c).trans (by simp [Matrix.one_apply]),
    ?_, le_antisymm ?_ ?_⟩
  · refine le_antisymm (Submodule.span_le.2 ?_) fun v hv => ?_
    · rintro _ ⟨b, rfl⟩
      exact (E.symm (Pi.single b 1)).2
    · have h := congrArg (fun x => (E.symm x).1) (pi_eq_sum_univ' (π ⟨v, hv⟩))
      simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul] at h
      rw [show E.symm (π ⟨v, hv⟩) = ⟨v, hv⟩ from E.symm_apply_apply _] at h
      rw [show v = _ from h]
      exact sum_mem fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
  · rw [← Fintype.card_subtype]
    let g : {b // R (J b)} → ↥(V ⊓ supportedOn R) := fun b =>
      ⟨M b.1, (E.symm (Pi.single b.1 1)).2, fun p hp => heval (E.symm (Pi.single b.1 1)) s
        (fun q hq => by
          have hq' := hM b.1 (e.symm ⟨q, hsT hq⟩)
          simp only [J, Equiv.apply_symm_apply] at hq'
          rw [if_neg fun h => hs hq (by simpa [J, h] using b.2)] at hq'
          exact hq') p (hsspan ⟨p, hp, rfl⟩)⟩
    refine (LinearIndependent.fintype_card_le_finrank (b := g) ?_)
    refine Fintype.linearIndependent_iff.2 fun c hc b => ?_
    have h := congrArg (fun v : ↥(V ⊓ supportedOn R) => v.1 (J b.1)) hc
    simpa [g, hM, Subtype.val_injective.eq_iff] using h
  · exact finrank_inf_supportedOn_le V J (fun v hv hv0 =>
      congrArg Subtype.val (hzero ⟨v, hv⟩ (funext hv0))) R

end LanglandsSatake

end
