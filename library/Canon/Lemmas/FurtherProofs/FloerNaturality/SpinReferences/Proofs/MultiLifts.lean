/-
Lifts of combinations of several families of circles are multi-periodic domains.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.SpinReferences.Proofs.GuardedSides

/-!
# Multi-periodic domains of lifts

For families of circles in general position the values of a lift of a combination of all cut
functions are a multi-periodic domain, and the coefficients are determined by the values.

## Main results

* `FurtherProofs.FloerNaturality.AreFamilies.exists_isMultiPeriodicDomain`: the domain of a lift.
* `FurtherProofs.FloerNaturality.AreFamilies.eq_zero_of_cutValue`: the coefficients.
-/

open Set Function Filter Topology HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open Manifold3 FloerAnalysis.Isotopy FloerAnalysis.MOV

noncomputable section

namespace FurtherProofs.FloerNaturality

section Split

variable {X : Type} [TopologicalSpace X] {κ ι : Type*} [Fintype κ] [Fintype ι]
  {F : κ → CutFamily X ι} {w : X} {q : (κ → ι → ℤ) × C(X, ℝ)}

/-- **The values of a lift split** along one of the families and the others. -/
theorem exists_isSplit_of_mem_cutLifts [DecidableEq κ] (hq : q ∈ cutLifts F w) :
    ∃ φ : X → ℤ, (∀ x, cutValue F x q = φ x) ∧
      ∀ a, IsSplit (F a).union (⋃ b ∈ {b | b ≠ a}, (F b).union) φ := by
  choose φ hφ using exists_int_cutValue hq
  refine ⟨φ, fun x => (hφ x).symm, fun a p => ?_⟩
  choose W R f hW hpW hR hf h using fun b => (F b).exists_combo_eq_sub (q.1 b) p
  have hU : IsOpen (⋂ b, W b) := isOpen_iInter_of_finite hW
  have hsub : ∀ b, ⋂ b, W b ⊆ W b := fun b => iInter_subset W b
  have hE : ContinuousOn (fun x => q.2 x - ∑ b, R b x) (⋂ b, W b) :=
    q.2.continuous.continuousOn.sub (continuousOn_finsetSum _ fun b _ => (hR b).mono (hsub b))
  have hEk : ∀ x ∈ ⋂ b, W b, ((φ x - ∑ b, f b x : ℤ) : ℝ) = q.2 x - ∑ b, R b x := fun x hx => by
    have e : cutValue F x q = q.2 x - ∑ b, (R b x - f b x) :=
      congrArg (q.2 x - ·) (Finset.sum_congr rfl fun b _ => h b x (hsub b hx))
    push_cast
    rw [hφ, e, Finset.sum_sub_distrib]
    ring
  refine ⟨⋂ b, W b, hU, mem_iInter.2 hpW, fun x => (φ x - ∑ b, f b x) + f a x,
    fun x => ∑ b ∈ Finset.univ.erase a, f b x, ContinuousOn.add ?_ ((hf a).mono
      (sdiff_subset_sdiff_left (hsub a))), continuousOn_finsetSum _ fun b hb => (hf b).mono ?_,
    fun x _ => ?_⟩
  · exact (Int.isClosedEmbedding_coe_real.isInducing.continuousOn_iff.2 (hE.congr hEk)).mono
      sdiff_subset
  · exact fun x hx => ⟨hsub b hx.1, fun h' =>
      hx.2 (mem_iUnion₂.2 ⟨b, Finset.ne_of_mem_erase hb, h'⟩)⟩
  · have := Finset.add_sum_erase Finset.univ (fun b => f b x) (Finset.mem_univ a)
    simp only at this ⊢
    omega

end Split

variable {E : PointedDiagram} {N : ℕ} {c : Fin N → CircleFamily E} {m : Fin E.k}
  {F : Fin N → CutFamily E.Surface (Fin E.d)} {q : (Fin N → Fin E.d → ℤ) × C(E.Surface, ℝ)}

/-- **The values of a lift are a multi-periodic domain.** -/
theorem AreFamilies.exists_isMultiPeriodicDomain (hk : E.k = 1) (h : AreFamilies E c)
    (hF : ∀ a, (F a).union = circleSet (c a)) (hq : q ∈ cutLifts F (E.w m)) :
    ∃ φ : E.Surface → ℤ, h.multi.IsMultiPeriodicDomain φ ∧ ∀ x, cutValue F x q = φ x := by
  obtain ⟨φ, hφ, hs⟩ := exists_isSplit_of_mem_cutLifts hq
  refine ⟨φ, fun a => ?_, hφ⟩
  have := hs a
  simp only [hF] at this
  refine isPeriodicDomain_of_isSplit this fun y hy => ?_
  have hw : y = E.w m := by
    rw [← mem_singleton_iff, ← range_w_eq_singleton hk E.w m]
    exact hy
  have h0 := hφ (E.w m)
  rw [(mem_cutLifts.1 hq).2] at h0
  rw [hw]
  exact_mod_cast h0.symm

/-- **A lift without values off the circles** has no coefficients. -/
theorem AreFamilies.eq_zero_of_cutValue (h : AreFamilies E c)
    (hF : ∀ a i, (F a).curve i = range (c a i))
    (h0 : ∀ x ∉ ⋃ a, circleSet (c a), cutValue F x q = 0) : q.1 = 0 := by
  have hFu : ∀ a, (F a).union = circleSet (c a) := fun a => iUnion_congr (hF a)
  funext a i
  set K : Set E.Surface := ⋃ b ∈ {b | b ≠ a}, circleSet (c b)
  have hK : IsClosed K := (toFinite _).isClosed_biUnion fun b _ => hFu b ▸ (F b).isClosed_union
  have hfin : (circleSet (c a) ∩ K).Finite := by
    rw [inter_iUnion₂]
    exact (toFinite _).biUnion fun b hb => finite_curves_inter (h.multi.isCurveFamily_curve a)
      (h.multi.isCurveFamily_curve b) (h.crosses a b (Ne.symm hb))
  have : Nontrivial Circle := ⟨⟨1, Circle.exp Real.pi, fun h => by
    have := congrArg (fun u : Circle => (u : ℂ).re) h
    norm_num [Circle.coe_exp] at this⟩⟩
  have : Infinite Circle := PreconnectedSpace.infinite
  have hinf : (range (c a i)).Infinite :=
    infinite_range_of_injective ((h.isDiagramFamily a).isSmoothEmbedding i).isEmbedding.injective
  obtain ⟨r, hr, hrK⟩ := (hinf.sdiff hfin).nonempty
  have hrK : r ∉ K := fun hK => hrK ⟨mem_iUnion.2 ⟨i, hr⟩, hK⟩
  refine (F a).eq_zero_of_tendsto_combo (q.1 a) ((hF a i).symm ▸ hr) hK hrK
    (L := q.2 r - ∑ b ∈ Finset.univ.erase a, (F b).combo (q.1 b) r) ?_
  have hc : ContinuousAt (fun x => q.2 x - ∑ b ∈ Finset.univ.erase a, (F b).combo (q.1 b) x) r :=
    q.2.continuous.continuousAt.sub (tendsto_finsetSum _ fun b hb =>
      (F b).continuousAt_combo_of_notMem _ fun h' => hrK
        (mem_iUnion₂.2 ⟨b, Finset.ne_of_mem_erase hb, hFu b ▸ h'⟩))
  refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 := h0 x fun hm => hx (by
    obtain ⟨b, hb⟩ := mem_iUnion.1 hm
    by_cases hba : b = a
    · exact .inl (hFu a ▸ hba ▸ hb)
    · exact .inr (mem_iUnion₂.2 ⟨b, hba, hb⟩))
  have hs := Finset.add_sum_erase Finset.univ (fun b => (F b).combo (q.1 b) x) (Finset.mem_univ a)
  have hv : cutValue F x q = q.2 x - ∑ b, (F b).combo (q.1 b) x := rfl
  rw [hx0] at hv
  linarith

end FurtherProofs.FloerNaturality
