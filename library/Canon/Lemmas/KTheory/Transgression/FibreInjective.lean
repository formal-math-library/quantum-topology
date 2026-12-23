/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Transgression.SimplexSection

/-!
# Classes of an associated bundle that vanish on a fibre

Let `Y` be the orbit space of the product of a space `X` with a contractible space `E` on which a
group acts, with orbit space `B`.  When the simplices of `B` have compatible lifts to `E` up to some
dimension, a class of `Y` up to that degree that vanishes on the fibre `X` of `Y → B` is zero.

## Main results

* `Supplements.mem_singularCoboundaries_of_fibre`: a cocycle that bounds on a fibre bounds.
-/

open AlgebraicTopology Topology

noncomputable section

namespace Supplements

variable {G E X B Y : Type} [Group G] [TopologicalSpace G] [TopologicalSpace E]
  [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace Y] [MulAction G E] [MulAction G X]
  [ContinuousSMul G X]

/-- **A cocycle that bounds on a fibre bounds** when the simplices of the base have compatible lifts
to a contractible space up to its degree. -/
theorem mem_singularCoboundaries_of_fibre [ContractibleSpace E] {p : C(E, B)}
    (hp : IsSimplexTorsor G p) {Q : C(E × X, Y)} (hQ : IsSimplexTorsor G Q) {q : C(Y, B)}
    (hq : ∀ e x, q (Q (e, x)) = p e) {n : ℕ} (S : SimplexSection p (n + 1))
    (ω : singularCocyclesB ℤ Y ℤ (n + 1)) (e₀ : E)
    (h : singularCochainMap ℤ ℤ (n + 1) (Q.comp ⟨fun x => (e₀, x), by fun_prop⟩) ω.1 ∈
      singularCoboundariesB ℤ X ℤ (n + 1)) :
    ω.1 ∈ singularCoboundariesB ℤ Y ℤ (n + 1) := by
  -- the pull-back to the product bounds
  obtain ⟨η', hη'⟩ : ∃ η' : singularCochain (E × X) ℤ n,
      singularCoboundary ℤ (E × X) ℤ n η' = singularCochainMap ℤ ℤ (n + 1) Q ω.1 := by
    obtain ⟨η, hη⟩ := h
    obtain ⟨y, ⟨K⟩⟩ := id_nullhomotopic E
    let γ := PathConnectedSpace.somePath y e₀
    let r : C(E × X, E × X) := ⟨fun z => (e₀, z.2), by fun_prop⟩
    have H₁ : ContinuousMap.Homotopic (ContinuousMap.id (E × X)) ⟨fun z => (y, z.2), by fun_prop⟩ :=
      ⟨{  toFun z := (K (z.1, z.2.1), z.2.2)
          continuous_toFun := by fun_prop
          map_zero_left z := Prod.ext (K.map_zero_left z.1) rfl
          map_one_left z := Prod.ext (K.map_one_left z.1) rfl }⟩
    have H₂ : ContinuousMap.Homotopic (⟨fun z => (y, z.2), by fun_prop⟩ : C(E × X, E × X)) r :=
      ⟨{  toFun z := (γ z.1, z.2.2)
          continuous_toFun := by fun_prop
          map_zero_left z := Prod.ext γ.source rfl
          map_one_left z := Prod.ext γ.target rfl }⟩
    obtain ⟨H⟩ := H₁.trans H₂
    obtain ⟨ψ, hψ⟩ := singularCochainMap_sub_mem_singularCoboundaries ℤ ℤ (n + 1) H
      (singularCocycleMap ℤ ℤ (n + 1) Q ω)
    rw [coe_singularCocycleMap, singularCochainMap_id, LinearMap.id_apply] at hψ
    refine ⟨ψ + singularCochainMap ℤ ℤ n ⟨Prod.snd, continuous_snd⟩ η, ?_⟩
    rw [map_add, hψ, ← singularCochainMap_singularCoboundary, hη, sub_add_eq_add_sub,
      sub_eq_iff_eq_add]
    rfl
  -- the lift of a simplex to the product
  have hlift : ∀ k ≤ n + 1, ∀ σ : C(stdSimplex ℝ (Fin (k + 1)), Y),
      ∃ x : C(stdSimplex ℝ (Fin (k + 1)), X), ∀ y, Q (S.lift k (q.comp σ) y, x y) = σ y := by
    intro k hk σ
    obtain ⟨t, ht⟩ := hQ.exists_lift k σ
    obtain ⟨g, hg⟩ := hp.exists_smul_eq (⟨fun y => (t y).1, by fun_prop⟩) (S.lift k (q.comp σ))
      (ContinuousMap.ext fun y => by
        have h₁ := congrArg (fun f => f y) (S.comp_lift k hk (q.comp σ))
        refine Eq.trans ?_ h₁.symm
        exact (hq _ _).symm.trans (congrArg (fun f => q (f y)) ht))
    refine ⟨⟨fun y => g y • (t y).2, by fun_prop⟩, fun y => ?_⟩
    refine Eq.trans ?_ (congrArg (fun f => f y) ht)
    refine Eq.trans ?_ (hQ.proj_smul (g y) (t y))
    exact congrArg (fun e => Q (e, g y • (t y).2)) (hg y).symm
  have huniq : ∀ {e : E} {x x' : X}, Q (e, x) = Q (e, x') → x = x' := fun {e x x'} hx => by
    obtain ⟨g, hg⟩ := hQ.exists_smul_eq (ContinuousMap.const Unit (e, x))
      (ContinuousMap.const Unit (e, x')) (ContinuousMap.ext fun _ => hx)
    have h₁ := hg ()
    have h₂ : g () = 1 := hp.free _ e (congrArg Prod.fst h₁)
    rw [h₂] at h₁
    exact (one_smul G x).symm.trans (congrArg Prod.snd h₁)
  choose x hx using hlift n n.le_succ
  choose x' hx' using hlift (n + 1) le_rfl
  let L : C(stdSimplex ℝ (Fin (n + 1)), Y) → C(stdSimplex ℝ (Fin (n + 1)), E × X) :=
    fun σ => (S.lift n (q.comp σ)).prodMk (x σ)
  let L' : C(stdSimplex ℝ (Fin (n + 2)), Y) → C(stdSimplex ℝ (Fin (n + 2)), E × X) :=
    fun σ => (S.lift (n + 1) (q.comp σ)).prodMk (x' σ)
  have hL : ∀ σ, Q.comp (L' σ) = σ := fun σ => ContinuousMap.ext (hx' σ)
  have hface : ∀ (σ : C(stdSimplex ℝ (Fin (n + 2)), Y)) (i : Fin (n + 2)),
      (L' σ).comp (simplexFace i) = L (σ.comp (simplexFace i)) := fun σ i => by
    have h₁ := S.lift_face n n.lt_succ_self (q.comp σ) i
    refine ContinuousMap.ext fun y => ?_
    have h₂ : S.lift (n + 1) (q.comp σ) (simplexFace i y) =
      S.lift n (q.comp (σ.comp (simplexFace i))) y := congrArg (fun f => f y) h₁
    refine Prod.ext h₂ (huniq (e := S.lift n (q.comp (σ.comp (simplexFace i))) y) ?_)
    refine Eq.trans ?_ (hx (σ.comp (simplexFace i)) y).symm
    refine Eq.trans ?_ (hx' σ (simplexFace i y))
    exact congrArg (fun e => Q (e, x' σ (simplexFace i y))) h₂.symm
  refine ⟨fun σ => η' (SingularSimplex.ofMap (L (SingularSimplex.toMap σ))), funext fun σ => ?_⟩
  obtain ⟨σ, rfl⟩ : ∃ σ', SingularSimplex.ofMap σ' = σ := ⟨_, SingularSimplex.ofMap_toMap σ⟩
  have h₁ := congrFun hη' (SingularSimplex.ofMap (L' σ))
  have h₂ : singularCochainMap ℤ ℤ (n + 1) Q ω.1 (SingularSimplex.ofMap (L' σ)) =
      ω.1 (SingularSimplex.ofMap σ) := congrArg (fun k => ω.1 (SingularSimplex.ofMap k)) (hL σ)
  refine Eq.trans ?_ (h₁.trans h₂)
  rw [singularCoboundary_apply_eq_sum, singularCoboundary_apply_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (fun k => (-1 : ℤ) ^ (i : ℕ) • η' (SingularSimplex.ofMap k)) (hface σ i).symm

end Supplements
