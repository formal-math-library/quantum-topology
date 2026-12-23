/-
Heights over the crossings of link diagrams in the plane, outside a closed set.
-/
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.Homfly.DiagramSkein.Basic
import Canon.Lemmas.Reidemeister.EdgeData
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Heights over the crossings of diagrams

To lift several diagrams to links in space that agree over a part of the plane where the diagrams
agree, the heights are read off from the strands: the height of a point of a diagram is a function
of the point of the plane and of the direction of the strand. The function is a sum of bumps about
the crossings, each taken on the upper strand only.

## Main definitions

* `Homfly.bumpHeight H O b`, `Homfly.bumpSlope H O b`: a function `H` on the plane as a height of
  strands, with the factor `b` on the strands outside `O`, and its derivative along the strands.

## Main results

* `Homfly.contDiff_bumpHeight`: the heights along a curve are smooth.
* `Homfly.exists_outerHeight`: heights outside a closed set for all diagrams that agree there.
-/

open Diagram Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace Homfly

/-- The plane. -/
private abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

open Classical in
/-- The height `H p` over the point `p`, with the factor `b` for the strands `(p, v)` outside
`O`. -/
def bumpHeight (H : R2 → ℝ) (O : Set (R2 × R2)) (b : ℝ) (q : R2 × R2) : ℝ :=
  (if q ∈ O then 1 else b) * H q.1

open Classical in
/-- The derivative of the height `Homfly.bumpHeight` along a strand. -/
def bumpSlope (H : R2 → ℝ) (O : Set (R2 × R2)) (b : ℝ) (q : R2 × R2) : ℝ :=
  (if q ∈ O then 1 else b) * fderiv ℝ H q.1 q.2

/-- If the strands of a curve over the support of `H` lie in one of two disjoint open sets, then
the height along the curve is smooth, and its derivative is the slope. -/
theorem contDiff_bumpHeight {H : R2 → ℝ} (hH : ContDiff ℝ ∞ H) {O O' : Set (R2 × R2)}
    (hO : IsOpen O) (hO' : IsOpen O') (hd : Disjoint O O') (b : ℝ) {γ : ℝ → R2}
    (hγ : ContDiff ℝ ∞ γ) (h : ∀ t, γ t ∈ tsupport H → (γ t, deriv γ t) ∈ O ∪ O') :
    ContDiff ℝ ∞ (fun t => bumpHeight H O b (γ t, deriv γ t)) ∧
      ∀ t, deriv (fun t => bumpHeight H O b (γ t, deriv γ t)) t =
        bumpSlope H O b (γ t, deriv γ t) := by
  classical
  have hc : Continuous fun t => (γ t, deriv γ t) :=
    hγ.continuous.prodMk (hγ.continuous_deriv (by simp))
  have key : ∀ t₀, (fun t => bumpHeight H O b (γ t, deriv γ t)) =ᶠ[𝓝 t₀]
      fun t => (if (γ t₀, deriv γ t₀) ∈ O then 1 else b) * H (γ t) := by
    intro t₀
    by_cases ht : γ t₀ ∈ tsupport H
    · rcases h t₀ ht with h1 | h1
      · filter_upwards [hc.continuousAt.preimage_mem_nhds (hO.mem_nhds h1)] with t h2
        have h3 : (γ t, deriv γ t) ∈ O := h2
        simp only [bumpHeight, if_pos h1, if_pos h3]
      · filter_upwards [hc.continuousAt.preimage_mem_nhds (hO'.mem_nhds h1)] with t h2
        have h3 : (γ t, deriv γ t) ∈ O' := h2
        simp only [bumpHeight, if_neg (hd.notMem_of_mem_right h1),
          if_neg (hd.notMem_of_mem_right h3)]
    · filter_upwards [hγ.continuous.continuousAt.preimage_mem_nhds
        ((isClosed_tsupport H).isOpen_compl.mem_nhds ht)] with t h2
      simp only [bumpHeight]
      rw [image_eq_zero_of_notMem_tsupport h2, mul_zero, mul_zero]
  refine ⟨contDiff_iff_contDiffAt.2 fun t₀ => ContDiffAt.congr_of_eventuallyEq
    ((contDiff_const.mul (hH.comp hγ)).contDiffAt) (key t₀), fun t₀ => ?_⟩
  rw [(key t₀).deriv_eq, bumpSlope]
  exact ((((hH.differentiable (by simp)) (γ t₀)).hasFDerivAt.comp_hasDerivAt t₀
    (hγ.differentiable (by simp) t₀).hasDerivAt).const_mul _).deriv

/-- About a crossing outside a closed set there is a disc that misses the set and the other
crossings, and in which each strand leans to one of the two strands through the crossing. -/
theorem exists_crossing_disc {n : ℕ} (D : PlaneDiagram n) {K : Set R2} (hK : IsClosed K) {p : R2}
    (hp : p ∈ D.crossings) (hpK : p ∉ K) :
    ∃ (r : ℝ) (u v : R2), 0 < r ∧ (∀ q ∈ closedBall p r, q ∉ K ∧ (q ∈ D.crossings → q = p)) ∧
      (∀ i t, D i t ∈ closedBall p r →
        |planeDet (deriv (D i) t) u| ≠ |planeDet (deriv (D i) t) v|) ∧
      (∀ i t, D i t = p →
        D.IsOver i t ∧ deriv (D i) t = u ∨ ¬ D.IsOver i t ∧ deriv (D i) t = v) ∧
      planeDet u v ≠ 0 := by
  obtain ⟨i₀, j₀, s₀, t₀, h1, h2, hne, ho, hu⟩ := D.exists_over_of_mem_crossings hp
  have h12 : D i₀ s₀ = D j₀ t₀ := h1.trans h2.symm
  have hdet := D.planeDet_deriv_ne_zero h12 hne
  set u := deriv (D i₀) s₀
  set v := deriv (D j₀) t₀
  have hat : ∀ i t, D i t = p →
      D.IsOver i t ∧ deriv (D i) t = u ∨ ¬ D.IsOver i t ∧ deriv (D i) t = v := fun i t hit => by
    rcases D.sameParam_or_sameParam h12 (hit.trans h1.symm) hne with h | h
    · exact Or.inl ⟨(D.over_iff_of_sameParam h).2 ho, D.deriv_eq_of_sameParam h⟩
    · exact Or.inr ⟨fun h' => hu ((D.over_iff_of_sameParam h).1 h'), D.deriv_eq_of_sameParam h⟩
  let B : Fin n → Set ℝ := fun i =>
    {t | |planeDet (deriv (D i) t) u| = |planeDet (deriv (D i) t) v|}
  have hB : ∀ i, IsClosed (B i) := fun i => by
    have hd := (D.contDiff i).continuous_deriv (by simp)
    exact isClosed_eq (Reidemeister.continuous_planeDet.comp (hd.prodMk continuous_const)).abs
      (Reidemeister.continuous_planeDet.comp (hd.prodMk continuous_const)).abs
  have hcl : IsClosed (K ∪ (D.crossings \ {p}) ∪ ⋃ i, D i '' (Icc 0 (2 * Real.pi) ∩ B i)) :=
    (hK.union (D.finite_crossings.subset sdiff_subset).isClosed).union (isClosed_iUnion_of_finite
      fun i => ((isCompact_Icc.inter_right (hB i)).image (D.contDiff i).continuous).isClosed)
  have hmem : p ∉ K ∪ (D.crossings \ {p}) ∪ ⋃ i, D i '' (Icc 0 (2 * Real.pi) ∩ B i) := by
    rintro ((h | h) | h)
    · exact hpK h
    · exact h.2 rfl
    · obtain ⟨i, t, ⟨-, ht⟩, hit⟩ := mem_iUnion.1 h
      have ht' : |planeDet (deriv (D i) t) u| = |planeDet (deriv (D i) t) v| := ht
      rcases hat i t hit with ⟨-, h3⟩ | ⟨-, h3⟩
      · rw [h3, Reidemeister.planeDet_self, abs_zero] at ht'
        exact hdet (abs_eq_zero.1 ht'.symm)
      · rw [h3, Reidemeister.planeDet_self, abs_zero, planeDet_swap, abs_neg] at ht'
        exact hdet (abs_eq_zero.1 ht')
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (hcl.isOpen_compl.mem_nhds hmem)
  refine ⟨r, u, v, hr, fun q hq => ⟨fun h => hsub hq (Or.inl (Or.inl h)), fun h => ?_⟩,
    fun i t hit h => ?_, hat, hdet⟩
  · by_contra h3
    exact hsub hq (Or.inl (Or.inr ⟨h, h3⟩))
  · have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
    have hs : SameParam i i (toIcoMod hπ 0 t) t :=
      ⟨rfl, -toIcoDiv hπ 0 t, by
        have := self_sub_toIcoMod hπ 0 t
        rw [zsmul_eq_mul] at this
        push_cast
        linarith⟩
    refine hsub hit (Or.inr (mem_iUnion.2 ⟨i, toIcoMod hπ 0 t, ⟨?_, ?_⟩,
      D.apply_eq_of_sameParam hs⟩))
    · have := toIcoMod_mem_Ico hπ 0 t
      rw [zero_add] at this
      exact ⟨this.1, this.2.le⟩
    · show |planeDet (deriv (D i) (toIcoMod hπ 0 t)) u| =
        |planeDet (deriv (D i) (toIcoMod hπ 0 t)) v|
      rw [D.deriv_eq_of_sameParam hs]
      exact h

/-- The strands of a diagram outside a set are strands of each diagram that is the same there. -/
theorem exists_strand {n m : ℕ} {D : PlaneDiagram n} {E : PlaneDiagram m} {K : Set R2}
    (h : strands E \ Prod.fst ⁻¹' K ⊆ strands D) {i : Fin m} {t : ℝ} (ht : E i t ∉ K) :
    ∃ j s, ∃ a > (0 : ℝ), E i t = D j s ∧ deriv (E i) t = a • deriv (D j) s ∧
      (E.IsOver i t ↔ D.IsOver j s) := by
  obtain ⟨j, s, a, ha, he⟩ := h (show (E i t, deriv (E i) t, E.IsOver i t) ∈ _ from
    ⟨⟨i, t, 1, one_pos, by rw [one_smul]⟩, ht⟩)
  obtain ⟨h1, h2⟩ := Prod.mk.inj he
  obtain ⟨h2, h3⟩ := Prod.mk.inj h2
  exact ⟨j, s, a, ha, h1, h2, iff_of_eq h3⟩

/-- Heights outside a closed set `K` for all diagrams that agree there with a given one. -/
theorem exists_outerHeight {K : Set R2} (hK : IsClosed K) {n : ℕ} (D : PlaneDiagram n) :
    ∃ Z Z' : R2 × R2 → ℝ,
      (∀ p v (a : ℝ), 0 < a → Z (p, a • v) = Z (p, v) ∧ Z' (p, a • v) = a * Z' (p, v)) ∧
      (∀ q, q.1 ∈ K → Z q = 0 ∧ Z' q = 0) ∧
      ∀ {m : ℕ} (E : PlaneDiagram m), strands E \ Prod.fst ⁻¹' K ⊆ strands D →
        (∀ i, ContDiff ℝ ∞ fun t => Z (E i t, deriv (E i) t)) ∧
        (∀ i t, deriv (fun t => Z (E i t, deriv (E i) t)) t = Z' (E i t, deriv (E i) t)) ∧
        ∀ i j s t, E i s = E j t → E i s ∉ K → ¬ SameParam i j s t →
          (E.IsOver i s ↔ Z (E j t, deriv (E j) t) < Z (E i s, deriv (E i) s)) := by
  classical
  let C := {p // p ∈ D.crossings ∧ p ∉ K}
  have : Finite C := (D.finite_crossings.subset fun p hp => hp.1 :
    {p | p ∈ D.crossings ∧ p ∉ K}.Finite)
  have := Fintype.ofFinite C
  choose r u v hr hball hlean hat hdet using fun c : C => exists_crossing_disc D hK c.2.1 c.2.2
  let f : ∀ c : C, ContDiffBump c.1 := fun c => ⟨r c / 2, r c, half_pos (hr c), half_lt_self (hr c)⟩
  let O : C → Set (R2 × R2) := fun c => {q | |planeDet q.2 (u c)| < |planeDet q.2 (v c)|}
  let O' : C → Set (R2 × R2) := fun c => {q | |planeDet q.2 (v c)| < |planeDet q.2 (u c)|}
  have hpd : ∀ w : R2, Continuous fun q : R2 × R2 => |planeDet q.2 w| := fun w =>
    (Reidemeister.continuous_planeDet.comp (continuous_snd.prodMk continuous_const)).abs
  have hO : ∀ c, IsOpen (O c) := fun c => isOpen_lt (hpd _) (hpd _)
  have hO' : ∀ c, IsOpen (O' c) := fun c => isOpen_lt (hpd _) (hpd _)
  have hmO : ∀ c q, q ∈ O c ↔ |planeDet q.2 (u c)| < |planeDet q.2 (v c)| := fun _ _ => Iff.rfl
  have hmO' : ∀ c q, q ∈ O' c ↔ |planeDet q.2 (v c)| < |planeDet q.2 (u c)| := fun _ _ => Iff.rfl
  have hd : ∀ c, Disjoint (O c) (O' c) := fun c =>
    Set.disjoint_left.2 fun q h h' => lt_asymm ((hmO c q).1 h) ((hmO' c q).1 h')
  have hts : ∀ c, tsupport (f c) = closedBall c.1 (r c) := fun c => (f c).tsupport_eq
  refine ⟨fun q => ∑ c, bumpHeight (f c) (O c) 0 q, fun q => ∑ c, bumpSlope (f c) (O c) 0 q,
    fun p w a ha => ?_, fun q hq => ?_, fun {m} E hE => ?_⟩
  · have hm : ∀ c, (p, a • w) ∈ O c ↔ (p, w) ∈ O c := fun c => by
      rw [hmO, hmO, Reidemeister.planeDet_smul_left, Reidemeister.planeDet_smul_left, abs_mul,
        abs_mul, mul_lt_mul_iff_right₀ (abs_pos.2 ha.ne')]
    rw [Finset.mul_sum]
    refine ⟨Finset.sum_congr rfl fun c _ => ?_, Finset.sum_congr rfl fun c _ => ?_⟩
    · simp only [bumpHeight, hm]
    · simp only [bumpSlope, hm, map_smul, smul_eq_mul]
      ring
  · have hn : ∀ c, q.1 ∉ tsupport (f c) := fun c h => by
      rw [hts] at h
      exact (hball c _ h).1 hq
    refine ⟨Finset.sum_eq_zero fun c _ => ?_, Finset.sum_eq_zero fun c _ => ?_⟩
    · rw [bumpHeight, image_eq_zero_of_notMem_tsupport (hn c), mul_zero]
    · rw [bumpSlope, fderiv_of_notMem_tsupport _ (hn c)]
      simp
  · have hlean' : ∀ c i t, E i t ∈ tsupport (f c) → (E i t, deriv (E i) t) ∈ O c ∪ O' c := by
      intro c i t h
      rw [hts] at h
      obtain ⟨j, s, a, ha, h1, h2, -⟩ := exists_strand hE (hball c _ h).1
      rcases lt_or_gt_of_ne (hlean c j s (h1 ▸ h)) with h3 | h3
      · refine Or.inl ((hmO c _).2 ?_)
        simp only [h2, Reidemeister.planeDet_smul_left, abs_mul]
        exact mul_lt_mul_of_pos_left h3 (abs_pos.2 ha.ne')
      · refine Or.inr ((hmO' c _).2 ?_)
        simp only [h2, Reidemeister.planeDet_smul_left, abs_mul]
        exact mul_lt_mul_of_pos_left h3 (abs_pos.2 ha.ne')
    have hh := fun c i => contDiff_bumpHeight (f c).contDiff (hO c) (hO' c) (hd c) 0 (E.contDiff i)
      (hlean' c i)
    refine ⟨fun i => ContDiff.sum fun c _ => (hh c i).1, fun i t => ?_, ?_⟩
    · rw [deriv_fun_sum fun c _ => (hh c i).1.differentiable (by simp) t]
      exact Finset.sum_congr rfl fun c _ => (hh c i).2 t
    · -- the value at a crossing
      have hval : ∀ i s, E i s ∈ E.crossings → E i s ∉ K →
          ∑ c, bumpHeight (f c) (O c) 0 (E i s, deriv (E i) s) = if E.IsOver i s then 1 else 0 := by
        rintro i s ⟨i₁, j₁, s₁, t₁, h1, h2, hne⟩ hK'
        obtain ⟨i₂, s₂, -, -, e1, -, o1⟩ := exists_strand hE (h1 ▸ hK' : E i₁ s₁ ∉ K)
        obtain ⟨j₂, t₂, -, -, e2, -, o2⟩ := exists_strand hE (h2 ▸ hK' : E j₁ t₁ ∉ K)
        have hc : E i s ∈ D.crossings := ⟨i₂, j₂, s₂, t₂, e1.symm.trans h1, e2.symm.trans h2,
          fun h => by
            have h3 := E.isOver_xor (h1.trans h2.symm) hne
            rw [o1, o2, D.over_iff_of_sameParam h] at h3
            exact iff_not_self h3⟩
        let c : C := ⟨E i s, hc, hK'⟩
        obtain ⟨j, t, a, ha, e3, e4, o3⟩ := exists_strand hE hK'
        rw [Finset.sum_eq_single c (fun c' _ hc' => ?_) fun h => absurd (Finset.mem_univ c) h]
        · have h5 : f c (E i s) = 1 :=
            (f c).one_of_mem_closedBall (mem_closedBall_self (half_pos (hr c)).le)
          have h6 : (E i s, deriv (E i) s) ∈ O c ↔ E.IsOver i s := by
            rw [hmO, e4, Reidemeister.planeDet_smul_left, Reidemeister.planeDet_smul_left, o3]
            rcases hat c j t e3.symm with ⟨h7, h8⟩ | ⟨h7, h8⟩
            · simp [h7, h8, Reidemeister.planeDet_self, ha.ne', hdet c]
            · simp [h7, h8, Reidemeister.planeDet_self, mul_nonneg]
          simp [bumpHeight, h5, h6]
        · have h7 : E i s ∉ tsupport (f c') := fun h => by
            rw [hts] at h
            exact hc' (Subtype.ext ((hball c' _ h).2 hc).symm)
          rw [bumpHeight, image_eq_zero_of_notMem_tsupport h7, mul_zero]
      intro i j s t h hs hne
      beta_reduce
      rw [hval i s ⟨i, j, s, t, rfl, h.symm, hne⟩ hs,
        hval j t ⟨i, j, s, t, h, rfl, hne⟩ (h ▸ hs)]
      by_cases ho : E.IsOver i s
      · simp [ho, (E.isOver_xor h hne).1 ho]
      · have h1 : E.IsOver j t := not_not.1 fun h1 => ho ((E.isOver_xor h hne).2 h1)
        simp [ho, h1, zero_le_one.not_gt]

end Homfly
