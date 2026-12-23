/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PushForward.LocalTriviality
import Canon.Lemmas.Topology.VectorBundleSum
import Mathlib.Topology.PartitionOfUnity

/-!
# Vector bundles with an action of a finite group are summands of trivial ones

A vector bundle over a compact space is a summand of a trivial one: local trivialisations, weighted
by square roots of a partition of unity, embed it and have a left inverse.  For a bundle with an
action of a finite group these maps at all translates of a point embed it in a representation, and
the mean of the left inverses is equivariant.

## Main results

* `KTheory.TrivialSummand.exists_summand`: the case of no action.
* `KTheory.TrivialSummand.exists_homeomorph`: every vector bundle with an action of a finite group
  over a compact space is given by a family of projections.
-/

noncomputable section

open Bundle Topology

namespace KTheory.TrivialSummand

variable {X : Type*} [TopologicalSpace X] {n : ℕ} {E : X → Type*}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace (Fin n → ℝ) E)] [FiberBundle (Fin n → ℝ) E]
  [VectorBundle ℝ (Fin n → ℝ) E]

variable (E) in
/-- A vector bundle over a compact space is a summand of a trivial one. -/
theorem exists_summand [CompactSpace X] [T2Space X] :
    ∃ (m : ℕ) (j : ∀ x, E x →ₗ[ℝ] Fin m → Fin n → ℝ) (r : ∀ x, (Fin m → Fin n → ℝ) →ₗ[ℝ] E x),
      (∀ x v, r x (j x v) = v) ∧
      (Continuous fun t : TotalSpace (Fin n → ℝ) E => j t.1 t.2) ∧
      Continuous fun q : X × (Fin m → Fin n → ℝ) =>
        (⟨q.1, r q.1 q.2⟩ : TotalSpace (Fin n → ℝ) E) := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X => (trivializationAt (Fin n → ℝ) E x).baseSet)
    (fun x => (trivializationAt (Fin n → ℝ) E x).open_baseSet)
    fun x _ => Set.mem_iUnion.2 ⟨x, FiberBundle.mem_baseSet_trivializationAt' x⟩
  let e (i : Fin t.card) := trivializationAt (Fin n → ℝ) E (t.equivFin.symm i).1
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate (s := Set.univ) isClosed_univ
    (fun i => (e i).baseSet) (fun i => (e i).open_baseSet) fun x hx => by
      obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (ht hx)
      exact Set.mem_iUnion.2 ⟨t.equivFin ⟨y, hy⟩, by simpa [e] using hxy⟩
  have hc (i) : Continuous fun x => √(ρ i x) := (ρ i).continuous.sqrt
  have h0 (i x) (hx : x ∉ (e i).baseSet) : ∀ᶠ y in 𝓝 x, √(ρ i y) = 0 := by
    have := notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hρ i h)
    filter_upwards [this] with y hy
    simp [hy]
  refine ⟨t.card, fun x => LinearMap.pi fun i => √(ρ i x) • (e i).linearMapAt ℝ x,
    fun x => ∑ i, √(ρ i x) • (e i).symmₗ ℝ x ∘ₗ LinearMap.proj i, fun x v => ?_, ?_, ?_⟩
  · have h1 : ∑ i, ρ i x = 1 := by
      rw [← finsum_eq_sum_of_fintype]
      exact ρ.sum_eq_one (Set.mem_univ x)
    have h2 (i) : √(ρ i x) • (e i).symmₗ ℝ x (√(ρ i x) • (e i).linearMapAt ℝ x v) = ρ i x • v := by
      by_cases hx : x ∈ (e i).baseSet
      · rw [map_smul, (e i).symmₗ_linearMapAt hx, smul_smul, Real.mul_self_sqrt (ρ.nonneg i x)]
      · have h := (h0 i x hx).self_of_nhds
        rw [h, zero_smul, (Real.sqrt_eq_zero (ρ.nonneg i x)).1 h, zero_smul]
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, LinearMap.pi_apply]
    rw [Finset.sum_congr rfl fun i _ => h2 i, ← Finset.sum_smul, h1, one_smul]
  · refine continuous_pi fun i => continuous_iff_continuousAt.2 fun q => ?_
    by_cases hq : q.1 ∈ (e i).baseSet
    · refine ContinuousAt.smul ((hc i).comp (FiberBundle.continuous_proj _ E)).continuousAt ?_
      refine ((continuous_snd.continuousAt.comp ((e i).continuousAt
        ((e i).mem_source.2 hq)))).congr ?_
      filter_upwards [(FiberBundle.continuous_proj (Fin n → ℝ) E).continuousAt
        ((e i).open_baseSet.mem_nhds hq)] with p hp
      exact (congrFun ((e i).coe_linearMapAt_of_mem hp) p.2).symm
    · refine (continuousAt_const (y := 0)).congr ?_
      filter_upwards [(FiberBundle.continuous_proj (Fin n → ℝ) E).continuousAt (h0 i q.1 hq)] with
        p hp
      exact ((congrArg (· • _) (hp : √(ρ i p.1) = 0)).trans (zero_smul _ _)).symm
  · have key (i) : Continuous fun q : X × (Fin t.card → Fin n → ℝ) =>
        (⟨q.1, √(ρ i q.1) • (e i).symmₗ ℝ q.1 (q.2 i)⟩ : TotalSpace (Fin n → ℝ) E) := by
      refine continuous_iff_continuousAt.2 fun q => ?_
      by_cases hq : q.1 ∈ (e i).baseSet
      · have h : ContinuousAt (fun q : X × (Fin t.card → Fin n → ℝ) =>
            (e i).toOpenPartialHomeomorph.symm (q.1, √(ρ i q.1) • q.2 i)) q :=
          ContinuousAt.comp (g := (e i).toOpenPartialHomeomorph.symm)
            ((e i).toOpenPartialHomeomorph.continuousAt_symm ((e i).mem_target.2 hq))
            (continuous_fst.prodMk (((hc i).comp continuous_fst).smul
              ((continuous_apply i).comp continuous_snd))).continuousAt
        refine h.congr ?_
        filter_upwards [continuous_fst.continuousAt ((e i).open_baseSet.mem_nhds hq)] with p hp
        rw [← map_smul]
        rw [(e i).symmₗ_apply hp]
        exact ((e i).mk_symm hp _).symm
      · refine ((Trivialization.continuousAt_zeroSection ℝ q.1).comp (x := q)
          continuousAt_fst).congr ?_
        filter_upwards [continuous_fst.continuousAt (h0 i q.1 hq)] with p hp
        exact congrArg (TotalSpace.mk p.1)
          ((congrArg (· • _) (hp : √(ρ i p.1) = 0)).trans (zero_smul _ _)).symm
    refine (continuous_totalSpace_sum_smul (c := fun _ _ => 1) Finset.univ continuous_fst
      (fun _ _ => continuous_const) fun i _ => key i).congr fun q => ?_
    simp

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G] [MulAction G X]
  [ContinuousConstSMul G X] [MulAction G (TotalSpace (Fin n → ℝ) E)]
  [ContinuousConstSMul G (TotalSpace (Fin n → ℝ) E)]

/-- **Every vector bundle with an action of a finite group over a compact space** is given by an
equivariant family of projections of a representation. -/
theorem exists_homeomorph [CompactSpace X] [T2Space X] (a : ∀ (g : G) x, E x →ₗ[ℝ] E (g • x))
    (ha : ∀ g x v, g • (⟨x, v⟩ : TotalSpace (Fin n → ℝ) E) = ⟨g • x, a g x v⟩) :
    ∃ (E' : TrivialSummand G X) (h : TotalSpace (Fin n → ℝ) E ≃ₜ E'.Total),
      (∀ t, (h t).1 = t.1) ∧ (∀ (g : G) t, h (g • t) = g • h t) ∧
        ∀ x, IsLinearMap ℝ fun v : E x => ((h ⟨x, v⟩).2 : E'.Ambient) := by
  obtain ⟨m, j, r, hrj, hj, hr⟩ := exists_summand (n := n) E
  have := Fintype.ofFinite G
  have inj (x) (v w : E x) (h : (⟨x, v⟩ : TotalSpace (Fin n → ℝ) E) = ⟨x, w⟩) : v = w :=
    eq_of_heq (TotalSpace.mk.inj h).2
  have hb (g : G) (x) : Function.Bijective (a g x) := by
    refine ⟨fun v w h => inj x v w (smul_left_cancel g ?_), fun w => ?_⟩
    · rw [ha, ha, h]
    rcases ht : g⁻¹ • (⟨g • x, w⟩ : TotalSpace (Fin n → ℝ) E) with ⟨y, v⟩
    obtain rfl : y = x := by
      rw [ha] at ht
      exact (TotalSpace.mk.inj ht).1.symm.trans (inv_smul_smul g x)
    exact ⟨v, inj _ _ _ (by rw [← ha, ← ht, smul_inv_smul])⟩
  let A (g : G) (x) := LinearEquiv.ofBijective (a g x) (hb g x)
  have hA (g : G) (x) (u) :
      (⟨x, (A g x).symm u⟩ : TotalSpace (Fin n → ℝ) E) = g⁻¹ • ⟨g • x, u⟩ := by
    rw [eq_inv_smul_iff, ha]
    exact congrArg _ ((A g x).apply_symm_apply u)
  let J (x) : E x →ₗ[ℝ] G → Fin m → Fin n → ℝ := LinearMap.pi fun g => j (g • x) ∘ₗ a g x
  let R (x) : (G → Fin m → Fin n → ℝ) →ₗ[ℝ] E x := (Fintype.card G : ℝ)⁻¹ •
    ∑ g, (A g x).symm.toLinearMap ∘ₗ r (g • x) ∘ₗ LinearMap.proj g
  have hJR (x) (v : E x) : R x (J x v) = v := by
    have h (g : G) : (A g x).symm (r (g • x) (J x v g)) = v := by
      rw [LinearEquiv.symm_apply_eq]
      exact hrj _ _
    have hc : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    simp [R, h, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hc]
  have hJc : Continuous fun t : TotalSpace (Fin n → ℝ) E => J t.1 t.2 :=
    continuous_pi fun g => (hj.comp (continuous_const_smul g)).congr fun t =>
      congrArg (fun t : TotalSpace (Fin n → ℝ) E => j t.1 t.2) (ha g t.1 t.2)
  have hRc : Continuous fun q : X × (G → Fin m → Fin n → ℝ) =>
      (⟨q.1, R q.1 q.2⟩ : TotalSpace (Fin n → ℝ) E) := by
    refine (continuous_totalSpace_sum_smul (F := Fin n → ℝ) (E := E)
      (c := fun _ _ => (Fintype.card G : ℝ)⁻¹) Finset.univ continuous_fst
      (fun _ _ => continuous_const) (v := fun g (q : X × (G → Fin m → Fin n → ℝ)) =>
        (A g q.1).symm (r (g • q.1) (q.2 g)))
      fun g _ => ?_).congr fun q => ?_
    · simp only [hA]
      exact (continuous_const_smul g⁻¹).comp (hr.comp
        (((continuous_const_smul g).comp continuous_fst).prodMk
          ((continuous_apply g).comp continuous_snd)))
    · simp [R, Finset.smul_sum]
  have hJ (h : G) (t : TotalSpace (Fin n → ℝ) E) (g : G) :
      J (h • t).1 (h • t).2 g = J t.1 t.2 (g * h) := by
    have key (g : G) (t : TotalSpace (Fin n → ℝ) E) : J t.1 t.2 g = j (g • t).1 (g • t).2 :=
      (congrArg (fun t : TotalSpace (Fin n → ℝ) E => j t.1 t.2) (ha g t.1 t.2)).symm
    rw [key, key, mul_smul]
  have hR (h : G) (x) (w : G → Fin m → Fin n → ℝ) :
      (⟨h • x, R (h • x) fun g => w (g * h)⟩ : TotalSpace (Fin n → ℝ) E) = h • ⟨x, R x w⟩ := by
    rw [ha]
    refine congrArg _ ?_
    simp only [R, LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply, map_smul, map_sum]
    refine congrArg _ (Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => inj _ _ _ ?_)
    have key : (⟨g • h • x, r (g • h • x) (w (g * h))⟩ : TotalSpace (Fin n → ℝ) E) =
        ⟨(g * h) • x, r ((g * h) • x) (w (g * h))⟩ := by rw [mul_smul]
    refine (hA g (h • x) _).trans ((congrArg (g⁻¹ • ·) key).trans ?_)
    refine Eq.trans ?_ ((congrArg (h • ·) (hA (g * h) x (r _ (w (g * h))))).symm.trans (ha h x _))
    show _ = h • (g * h)⁻¹ • _
    rw [smul_smul, _root_.mul_inv_rev, mul_inv_cancel_left]
  let E' : TrivialSummand G X :=
    { Ambient := G → Fin m → Fin n → ℝ
      rep :=
        { toFun := fun h => (LinearMap.funLeft ℝ (Fin m → Fin n → ℝ) (· * h)).toContinuousLinearMap
          map_one' := ContinuousLinearMap.ext fun w => funext fun g => congrArg w (mul_one g)
          map_mul' := fun h k => ContinuousLinearMap.ext fun w => funext fun g =>
            congrArg w (mul_assoc g h k).symm }
      continuous_rep := continuous_of_discreteTopology
      proj := fun x => (J x ∘ₗ R x).toContinuousLinearMap
      continuous_proj := continuous_clm_apply.2 fun w => hJc.comp (hRc.comp (.prodMk_left w))
      proj_mul_self := fun x => ContinuousLinearMap.ext fun w => congrArg (J x) (hJR x _)
      proj_mul_rep := fun h x => ContinuousLinearMap.ext fun w => funext fun g =>
        (congrArg (fun t : TotalSpace (Fin n → ℝ) E => J t.1 t.2 g) (hR h x w)).trans (hJ h _ g) }
  refine ⟨E',
    { toFun := fun t => ⟨t.1, J t.1 t.2, congrArg (J t.1) (hJR t.1 t.2)⟩
      invFun := fun q => ⟨q.1, R q.1 q.2.1⟩
      left_inv := fun t => congrArg (TotalSpace.mk t.1) (hJR t.1 t.2)
      right_inv := fun q => E'.coe_injective (Prod.ext rfl q.2.2)
      continuous_toFun := continuous_induced_rng.2 ((FiberBundle.continuous_proj _ E).prodMk hJc)
      continuous_invFun := hRc.comp E'.continuous_coe }, fun _ => rfl, fun g t =>
    E'.coe_injective (Prod.ext (congrArg TotalSpace.proj (ha g t.1 t.2)) (funext (hJ g t))),
    fun x => ⟨(J x).map_add, (J x).map_smul⟩⟩

end KTheory.TrivialSummand

end
