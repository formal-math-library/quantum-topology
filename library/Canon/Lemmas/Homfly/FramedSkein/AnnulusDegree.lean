/-
A functional of framed skeins which sees the degrees of the components over a circle.
-/
import Canon.Homfly.FramedSkein
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Degrees of the components over a circle

For a map `p` of a manifold to the circle each component of a link has a degree, which is kept
by isotopies, changes of crossings and changes of framing; a trivial circle has degree zero.

## Main definitions and results

* `Homfly.HasDegree γ k`: the periodic path `γ` in the circle has degree `k`.
* `Homfly.FramedSkein.exists_degree_functional`: at `a = 1`, `z = 0` the product of any function
  of the degrees of the components extends to the skein.
-/

noncomputable section

namespace Homfly

open scoped Manifold ContDiff
open Set Function Skein Real

/-- The path `γ` of period `1` in the circle has degree `k`: it lifts to a continuous path in
the line which grows by `2πk` in each period. -/
def HasDegree (γ : ℝ → Circle) (k : ℤ) : Prop :=
  ∃ L : ℝ → ℝ, Continuous L ∧ (∀ s, Circle.exp (L s) = γ s) ∧
    ∀ s, L (s + 1) = L s + k * (2 * π)

/-- A continuous map of a simply connected space to the circle lifts to the line. -/
theorem exists_lift_circle {A : Type*} [TopologicalSpace A] [SimplyConnectedSpace A]
    [LocallyPathConnectedSpace A] {f : A → Circle} (hf : Continuous f) :
    ∃ L : A → ℝ, Continuous L ∧ ∀ x, Circle.exp (L x) = f x := by
  obtain ⟨x₀⟩ := PathConnectedSpace.nonempty (X := A)
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts ⟨f, hf⟩ x₀
    (Complex.arg (f x₀ : ℂ)) (Circle.exp_arg _)
  exact ⟨F, F.continuous, congrFun hF⟩

/-- Two lifts of one map of a connected space differ by a multiple of `2π`. -/
theorem exists_int_lift_eq {A : Type*} [TopologicalSpace A] [PreconnectedSpace A] {L L' : A → ℝ}
    (hL : Continuous L) (hL' : Continuous L') (h : ∀ x, Circle.exp (L x) = Circle.exp (L' x))
    (x₀ : A) : ∃ m : ℤ, ∀ x, L x = L' x + m * (2 * π) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (h x₀)
  refine ⟨m, congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq hL (by fun_prop) ?_ x₀ hm)⟩
  funext x
  rw [Function.comp_apply, Function.comp_apply, h x]
  exact Circle.exp_eq_exp.2 ⟨-m, by push_cast; ring⟩

/-- A path has one degree. -/
theorem HasDegree.unique {γ : ℝ → Circle} {k l : ℤ} (h : HasDegree γ k) (h' : HasDegree γ l) :
    k = l := by
  obtain ⟨L, hL, hLγ, hLk⟩ := h
  obtain ⟨L', hL', hLγ', hLl⟩ := h'
  obtain ⟨m, hm⟩ := exists_int_lift_eq hL hL' (fun x => (hLγ x).trans (hLγ' x).symm) 0
  have h1 : (k : ℝ) * (2 * π) = l * (2 * π) := by
    linarith [hm 0, hm (0 + 1), hLk 0, hLl 0]
  exact_mod_cast mul_right_cancel₀ (by positivity) h1

/-- A continuous path of period `1` has a degree. -/
theorem exists_hasDegree {γ : ℝ → Circle} (hγ : Continuous γ) (hp : ∀ s, γ (s + 1) = γ s) :
    ∃ k, HasDegree γ k := by
  obtain ⟨L, hL, hLγ⟩ := exists_lift_circle hγ
  obtain ⟨m, hm⟩ := exists_int_lift_eq (L := fun s => L (s + 1)) (by fun_prop) hL
    (fun s => by rw [hLγ, hLγ, hp]) 0
  exact ⟨m, L, hL, hLγ, hm⟩

/-- The two ends of a continuous family of paths of period `1` have one degree. -/
theorem HasDegree.of_family {G : ℝ × ℝ → Circle} (hG : Continuous G)
    (hp : ∀ u s, G (u, s + 1) = G (u, s)) {k l : ℤ} (h0 : HasDegree (fun s => G (0, s)) k)
    (h1 : HasDegree (fun s => G (1, s)) l) : k = l := by
  obtain ⟨L, hL, hLG⟩ := exists_lift_circle hG
  obtain ⟨m, hm⟩ := exists_int_lift_eq (L := fun q : ℝ × ℝ => L (q.1, q.2 + 1)) (by fun_prop) hL
    (fun q => by rw [hLG, hLG, hp]) (0, 0)
  exact (h0.unique ⟨fun s => L (0, s), by fun_prop, fun s => hLG _, fun s => hm (0, s)⟩).trans
    (h1.unique ⟨fun s => L (1, s), by fun_prop, fun s => hLG _, fun s => hm (1, s)⟩).symm

/-- A path run backwards has the opposite degree. -/
theorem HasDegree.neg {γ : ℝ → Circle} {k : ℤ} (h : HasDegree γ k) :
    HasDegree (fun s => γ (-s)) (-k) := by
  obtain ⟨L, hL, hLγ, hLk⟩ := h
  refine ⟨fun s => L (-s), by fun_prop, fun s => hLγ _, fun s => ?_⟩
  have h1 := hLk (-(s + 1))
  rw [show -(s + 1) + 1 = -s by ring] at h1
  push_cast
  linarith

/-- A continuous injective map of an interval of the line which is locally increasing or
decreasing as a whole, against a monotone map, is increasing. -/
theorem strictMono_of_monotone_add_int {φ ρ : ℝ → ℝ} (hφ : Continuous φ) (hρ : StrictMono ρ)
    (hint : ∀ s, ∃ m : ℤ, ρ s = φ s + m)
    (hinj : ∀ s t, |s - t| < 1 → φ s = φ t → s = t) : StrictMono φ := by
  choose N hN using hint
  have hloc : ∀ a, StrictMonoOn φ (Icc a (a + 1 / 2)) := by
    intro a
    have hio : InjOn φ (Icc a (a + 1 / 2)) := fun s hs t ht h =>
      hinj s t (by rw [abs_lt]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]) h
    rcases hφ.continuousOn.strictMonoOn_of_injOn_Icc' (by linarith) hio with h | h
    · exact h
    · exfalso
      have hmono : StrictMonoOn N (Icc a (a + 1 / 2)) := fun s hs t ht hst => by
        have h1 := hρ hst
        rw [hN s, hN t] at h1
        exact_mod_cast show (N s : ℝ) < N t by linarith [h hs ht hst]
      have hc : (Icc a (a + 1 / 2)).Countable :=
        Set.MapsTo.countable_of_injOn (Set.mapsTo_univ N _) hmono.injOn countable_univ
      linarith [Cardinal.Real.Icc_countable_iff.1 hc]
  intro s t hst
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * (t - s))
  have hn0 : (0 : ℝ) < n + 1 := by positivity
  set d := (t - s) / (n + 1) with hd
  have hd0 : 0 < d := div_pos (sub_pos.2 hst) hn0
  have hd2 : d ≤ 1 / 2 := by rw [hd, div_le_iff₀ hn0]; linarith
  have hsum : ∀ k : ℕ, φ s < φ (s + (k + 1) * d) := by
    intro k
    induction k with
    | zero => exact hloc s ⟨le_rfl, by linarith⟩ ⟨by simp [hd0.le], by simp; linarith⟩ (by simp [hd0])
    | succ k ih =>
      refine ih.trans (hloc (s + (k + 1) * d) ⟨le_rfl, by linarith⟩ ⟨?_, ?_⟩ ?_) <;>
        push_cast <;> nlinarith
  have := hsum n
  rwa [hd, mul_div_cancel₀ _ hn0.ne', add_sub_cancel] at this

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {p : M → Circle}

omit [IsManifold I ∞ M] in
/-- A component of a link has a degree. -/
theorem exists_hasDegree_band (hp : Continuous p) {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b) (i : Fin n) : ∃ k, HasDegree (fun s => p (b i (s, 0))) k :=
  exists_hasDegree (hp.comp ((hb.1 i).continuous.comp (Continuous.prodMk_left 0)))
    fun s => by rw [hb.2.1]

omit [IsManifold I ∞ M] in
/-- A centre line run along increasingly by another one has its degree. -/
theorem HasDegree.of_strictMono [T2Space M] {γ δ : ℝ → M} {k l : ℤ}
    (hγ : Continuous γ) (hδ : Continuous δ) (hγp : ∀ s, γ (s + 1) = γ s)
    (hδp : ∀ s, δ (s + 1) = δ s) (hγi : ∀ s t, γ s = γ t → ∃ m : ℤ, t = s + m)
    (hδi : ∀ s t, δ s = δ t → ∃ m : ℤ, t = s + m)
    {ρ : ℝ → ℝ} (hρ : StrictMono ρ) (he : ∀ s, δ s = γ (ρ s))
    (hk : HasDegree (fun s => p (γ s)) k) (hl : HasDegree (fun s => p (δ s)) l) : l = k := by
  have hper : Function.Periodic γ 1 := hγp
  set P : AddCircle (1 : ℝ) → M := hper.lift with hP
  have hPc : Continuous P := (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2 hγ
  have hPi : Injective P := by
    intro x y h
    induction x using QuotientAddGroup.induction_on with | _ x => ?_
    induction y using QuotientAddGroup.induction_on with | _ y => ?_
    obtain ⟨m, hm⟩ := hγi x y h
    exact QuotientAddGroup.eq.2 ⟨m, by simp [hm]⟩
  have hPe := (hPc.isClosedEmbedding hPi).isEmbedding
  set e := hPe.toHomeomorph with he'
  set θ : ℝ → AddCircle (1 : ℝ) := fun s => e.symm ⟨δ s, (ρ s : AddCircle (1 : ℝ)), (he s).symm⟩
    with hθdef
  have hθ : ∀ s, θ s = (ρ s : AddCircle (1 : ℝ)) := fun s =>
    hPe.toHomeomorph.symm_apply_eq.2 (Subtype.ext (he s))
  have hθc : Continuous θ := e.symm.continuous.comp (hδ.subtype_mk _)
  obtain ⟨φ, ⟨-, hφ⟩, -⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
    ⟨θ, hθc⟩ 0 (ρ 0) (hθ 0).symm
  have hint : ∀ s, ∃ m : ℤ, ρ s = φ s + m := fun s => by
    have h1 : ((φ s : ℝ) : AddCircle (1 : ℝ)) = (ρ s : AddCircle (1 : ℝ)) :=
      (congrFun hφ s).trans (hθ s)
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 h1)
    exact ⟨m, by simp at hm; linarith⟩
  have hδφ : ∀ s, δ s = γ (φ s) := fun s => by
    obtain ⟨m, hm⟩ := hint s
    rw [he s, hm]
    simpa using hper.int_mul m (φ s)
  have hinj : ∀ s t, |s - t| < 1 → φ s = φ t → s = t := fun s t hst h => by
    obtain ⟨m, hm⟩ := hδi s t (by rw [hδφ, hδφ, h])
    have : |(m : ℝ)| < 1 := by rw [abs_sub_comm, hm] at hst; simpa using hst
    rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at this
    simp [hm, this]
  have hmono := strictMono_of_monotone_add_int φ.continuous hρ hint hinj
  obtain ⟨j, hj⟩ := hγi (φ 0) (φ 1) (by
    rw [← hδφ, ← hδφ]
    simpa using (hδp 0).symm)
  have hj0 : 1 ≤ j := by
    have := hmono one_pos
    exact_mod_cast show (0 : ℝ) < j by linarith
  have hj1 : j = 1 := by
    by_contra hne
    have h2 : (2 : ℝ) ≤ j := by exact_mod_cast (show (2 : ℤ) ≤ j by omega)
    obtain ⟨t, ht, hφt⟩ := intermediate_value_Icc zero_le_one φ.continuous.continuousOn
      (show φ 0 + 1 ∈ Icc (φ 0) (φ 1) from ⟨by linarith, by linarith⟩)
    obtain ⟨m, hm⟩ := hδi 0 t (by rw [hδφ, hδφ, hφt, hγp])
    rw [zero_add] at hm
    have hm0 : 0 < m := by
      have : φ 0 < φ t := by rw [hφt]; linarith
      have := hmono.lt_iff_lt.1 this
      rw [hm] at this
      exact_mod_cast this
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm0
    have h3 : φ 1 ≤ φ t := hmono.monotone (hm ▸ this)
    linarith
  obtain ⟨B, hB, hBγ, hBk⟩ := hk
  obtain ⟨A, hA, hAδ, hAl⟩ := hl
  obtain ⟨m, hm⟩ := exists_int_lift_eq hA (hB.comp φ.continuous)
    (fun s => ((hAδ s).trans (congrArg p (hδφ s))).trans (hBγ (φ s)).symm) 0
  have h1 : (l : ℝ) * (2 * π) = k * (2 * π) := by
    have h2 := hm (0 + 1)
    rw [Function.comp_apply, zero_add, hj, hj1] at h2
    have h3 := hAl 0
    rw [zero_add] at h3
    have h4 := hm 0
    rw [Function.comp_apply] at h4
    have h5 := hBk (φ 0)
    push_cast at h2
    linarith
  exact_mod_cast mul_right_cancel₀ (by positivity) h1

omit [IsManifold I ∞ M] in
/-- The centre line of a band passes once through each of its points. -/
theorem exists_int_of_centre_eq {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    {i : Fin n} {s t : ℝ} (h : b i (s, 0) = b i (t, 0)) : ∃ m : ℤ, t = s + m :=
  (hb.2.2.2.1 i i s 0 t 0 (by simp) (by simp) h).2.2

/-- Changing a crossing keeps the degree of every component. -/
theorem HasDegree.eq_of_triple [T2Space M] (hp : Continuous p) {n m : ℕ} {bp bm : Fin n → ℝ × ℝ → M}
    {bz : Fin m → ℝ × ℝ → M} (h : IsFramedSkeinTriple o bp bm bz) (i : Fin n) {k l : ℤ}
    (hk : HasDegree (fun s => p (bp i (s, 0))) k) (hl : HasDegree (fun s => p (bm i (s, 0))) l) :
    l = k := by
  classical
  obtain ⟨φ, hφ, hbp, hbm, -, ⟨i₁, t₁, c₁, e₁, hc₁, he₁, h₁⟩, ⟨i₂, t₂, c₂, e₂, hc₂, he₂, h₂⟩,
    hP, hout, -⟩ := h
  obtain ⟨θ, hθ, hθp⟩ := exists_lift_circle (hp.comp hφ.1.continuous)
  have hhill : ∀ x, hill x ∈ Icc (-3 : ℝ) 3 := fun x =>
    ⟨(neg_nonpos.2 zero_le_three).trans (Real.smoothTransition.nonneg _),
      (Real.smoothTransition.le_one _).trans (by norm_num)⟩
  have hmem : ∀ q : ℝ × ℝ, |q.1| ≤ 3 → |q.2| ≤ 1 →
      oppositeUnderStrip q ∈ standardBall ∧ oppositeOverStrip q ∈ standardBall := fun q h1 h2 => by
    have h4 : |q.2 / 4| ≤ 3 := by rw [abs_div]; norm_num; linarith
    constructor <;> intro j <;> fin_cases j <;>
      simp [oppositeUnderStrip, oppositeOverStrip, h1, h4, abs_le.2 (hhill q.1)]
  have hperm : ∀ i' (x : ℝ) (j : ℤ), bm i' (x + j, 0) = bm i' (x, 0) := fun i' x j => by
    simpa using (show Function.Periodic (fun x => bm i' (x, (0 : ℝ))) 1
      from fun x => hbm.2.1 _ x 0).int_mul j x
  have himg : ∀ s, bp i (s, 0) ∈ φ '' standardBall → bm i (s, 0) ∈ φ '' standardBall := by
    intro s hs
    have hs' : bp i (s, 0) ∈ bandSet bp ∩ φ '' standardBall :=
      ⟨⟨i, s, 0, by simp, rfl⟩, hs⟩
    rw [hP] at hs'
    obtain ⟨q, ⟨hq, hqb⟩, hqe⟩ := hs'
    rcases hq with ⟨hy, hz⟩ | ⟨hx, hz⟩
    · have hq0 : q = overStrip (q 0, 4 * q 1) := by
        ext j; fin_cases j <;> simp [overStrip, hz]
      have hr : 4 * q 1 ∈ Icc (-1 : ℝ) 1 := by
        rw [abs_le] at hy; constructor <;> linarith [hy.1, hy.2]
      have hr' : |4 * q 1| ≤ 1 := abs_le.2 hr
      obtain ⟨hp1, hm1⟩ := h₁ (q 0) (abs_le.1 (hqb 0)) _ hr
      rw [← hq0, hqe] at hp1
      obtain ⟨rfl, ht, j, hj⟩ := hbp.2.2.2.1 i₁ i _ _ _ _
        (by rw [abs_mul, he₁, one_mul]; exact hr') (by simp) hp1
      refine ⟨_, (hmem (q 0, 4 * q 1) (hqb 0) hr').1, ?_⟩
      rw [← hm1, hj, ht]
      exact (hperm _ _ _).symm
    · have hq0 : q = underStrip (q 1, 4 * q 0) := by
        ext j; fin_cases j <;> simp [underStrip, hz]
      have hr : 4 * q 0 ∈ Icc (-1 : ℝ) 1 := by
        rw [abs_le] at hx; constructor <;> linarith [hx.1, hx.2]
      have hr' : |4 * q 0| ≤ 1 := abs_le.2 hr
      obtain ⟨hp2, hm2⟩ := h₂ (q 1) (abs_le.1 (hqb 1)) _ hr
      rw [← hq0, hqe] at hp2
      obtain ⟨rfl, ht, j, hj⟩ := hbp.2.2.2.1 i₂ i _ _ _ _
        (by rw [abs_mul, he₂, one_mul]; exact hr') (by simp) hp2
      refine ⟨_, (hmem (q 1, 4 * q 0) (hqb 1) hr').2, ?_⟩
      rw [← hm2, hj, ht]
      exact (hperm _ _ _).symm
  have hK : IsCompact standardBall :=
    (isCompact_Icc.image (PiLp.continuous_toLp 2 fun _ : Fin 3 => ℝ)
      (s := Icc (fun _ => (-3 : ℝ)) fun _ => 3)).of_isClosed_subset
      (by
        simp only [standardBall, ofPred_forall]
        exact isClosed_iInter fun j => isClosed_le (by fun_prop) continuous_const)
      fun q hq => ⟨WithLp.ofLp q, ⟨fun j => (abs_le.1 (hq j)).1, fun j => (abs_le.1 (hq j)).2⟩,
        by simp⟩
  set ψ := Function.invFunOn φ standardBall with hψdef
  have hψl : ∀ q ∈ standardBall, ψ (φ q) = q := hφ.2.2.leftInvOn_invFunOn
  have hψc : ∀ (γ : ℝ → M), Continuous γ →
      ContinuousOn (fun s => θ (ψ (γ s))) (γ ⁻¹' (φ '' standardBall)) := fun γ hγ => by
    refine hθ.comp_continuousOn (ContinuousOn.comp (g := ψ) (t := φ '' standardBall) ?_
      hγ.continuousOn fun s hs => hs)
    refine continuousOn_iff_isClosed.2 fun t ht =>
      ⟨φ '' (standardBall ∩ t), ((hK.inter_right ht).image hφ.1.continuous).isClosed, ?_⟩
    ext x
    constructor
    · rintro ⟨hx, q, hq, rfl⟩
      exact ⟨⟨q, ⟨hq, by rwa [mem_preimage, hψl q hq] at hx⟩, rfl⟩, q, hq, rfl⟩
    · rintro ⟨⟨q, ⟨hq, hqt⟩, rfl⟩, hx⟩
      exact ⟨by rwa [mem_preimage, hψl q hq], hx⟩
  have hcp : Continuous fun s => bp i (s, 0) :=
    (hbp.1 i).continuous.comp (Continuous.prodMk_left 0)
  have hcm : Continuous fun s => bm i (s, 0) :=
    (hbm.1 i).continuous.comp (Continuous.prodMk_left 0)
  have hS : IsClosed ((fun s => bp i (s, 0)) ⁻¹' (φ '' standardBall)) :=
    IsClosed.preimage hcp (hK.image hφ.1.continuous).isClosed
  set D : ℝ → ℝ := fun s =>
    if bp i (s, 0) ∈ φ '' standardBall then θ (ψ (bm i (s, 0))) - θ (ψ (bp i (s, 0))) else 0
    with hD
  have hDc : Continuous D := by
    refine continuous_if (fun s hs => ?_) ?_ continuousOn_const
    · have hm' : bm i (s, 0) = bp i (s, 0) := by
        have hcl : IsClosed {x | bm i (x, 0) = bp i (x, 0)} := isClosed_eq hcm hcp
        refine hcl.closure_subset_iff.2 (fun x hx => hout i x 0 (by simp) hx) ?_
        rw [frontier_eq_closure_inter_closure] at hs
        exact hs.2
      rw [hm', sub_self]
    · rw [show closure {s | bp i (s, 0) ∈ φ '' standardBall} =
        (fun s => bp i (s, 0)) ⁻¹' (φ '' standardBall) from hS.closure_eq]
      exact (ContinuousOn.mono (hψc _ hcm) fun s hs => himg s hs).sub (hψc _ hcp)
  obtain ⟨L, hL, hLp, hLk⟩ := hk
  have hθψ : ∀ x ∈ φ '' standardBall, Circle.exp (θ (ψ x)) = p x := by
    rintro x ⟨q, hq, rfl⟩
    rw [hψl q hq, hθp]
    rfl
  refine hl.unique ⟨fun s => L s + D s, hL.add hDc, fun s => ?_, fun s => ?_⟩
  · rw [Circle.exp_add, hLp, hD]
    by_cases hs : bp i (s, 0) ∈ φ '' standardBall
    · simp only [if_pos hs, Circle.exp_sub, hθψ _ hs, hθψ _ (himg s hs)]
      exact mul_div_cancel _ _
    · simp only [if_neg hs, Circle.exp_zero, mul_one, hout i s 0 (by simp) hs]
  · simp only [hD, hLk s, hbp.2.1, hbm.2.1]
    ring

/-- A trivial circle has degree zero. -/
theorem hasDegree_circleBand (hp : Continuous p) {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : Continuous φ) : HasDegree (fun s => p (circleBand φ 0 (s, 0))) 0 := by
  obtain ⟨θ, hθ, hθp⟩ := exists_lift_circle (hp.comp hφ)
  refine ⟨fun s => θ (flatRing (2 * π * s, 0)), hθ.comp ?_, fun s => hθp _, fun s => ?_⟩
  · unfold flatRing
    exact (PiLp.continuous_toLp 2 _).comp (by fun_prop)
  · have : flatRing (2 * π * (s + 1), 0) = flatRing (2 * π * s, 0) := by
      ext j; fin_cases j <;> simp [flatRing, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]
    simp [this]

/-- At `a = 1`, `z = 0` and `δ = g 0` the product of a function `g` of the degrees of the
components over the circle extends to a linear map on the skein. -/
theorem FramedSkein.exists_degree_functional [T2Space M] {R : Type*} [CommRing R]
    (hp : Continuous p) (g : ℤ → R) :
    ∃ Ψ : FramedSkein o 1 0 (g 0) →ₗ[R] R, ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M)
      (hb : IsBandFamily I b) (d : Fin n → ℤ),
      (∀ i, HasDegree (fun s => p (b i (s, 0))) (d i)) →
        Ψ (FramedSkein.mk o 1 0 (g 0) b hb) = ∏ i, g (d i) := by
  choose deg hdeg using fun (L : OrientedFramedLink I M) => exists_hasDegree_band hp L.2.2
  let f : OrientedLinkClass I M → R := Quotient.lift (fun L => ∏ i, g (deg L i)) fun L L' h => by
    induction h with
    | rel L L' h =>
      obtain ⟨F, σ, e, hF, hfam, -, h0, h1⟩ := h
      refine Fintype.prod_equiv σ _ _ fun i => congrArg g ?_
      refine HasDegree.of_family
        (G := fun q => p (F (Set.projIcc 0 1 zero_le_one q.1) i (q.2, 0)))
        (hp.comp ((hF i).continuous.comp
          ((continuous_subtype_val.comp ((continuous_projIcc (h := zero_le_one' ℝ)).comp continuous_fst)).prodMk
            (continuous_snd.prodMk continuous_const))))
        (fun u s => congrArg p ((hfam _ (Set.projIcc 0 1 zero_le_one u).2).2.1 i s 0)) ?_ ?_
      · simpa [Set.projIcc_of_le_left, h0] using hdeg L i
      · simpa [Set.projIcc_of_right_le, h1] using hdeg L' (σ i)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  refine ⟨FramedSkein.lift f ?_ ?_ ?_, fun n b hb d hd => ?_⟩
  · intro n m bp bm bz hp' hm' hz' h
    show ∏ i, g (deg ⟨n, bp, hp'⟩ i) - ∏ i, g (deg ⟨n, bm, hm'⟩ i) = (0 : R) • _
    rw [zero_smul, sub_eq_zero]
    exact Finset.prod_congr rfl fun i _ =>
      congrArg g ((hdeg ⟨n, bp, hp'⟩ i).eq_of_triple hp h i (hdeg ⟨n, bm, hm'⟩ i)).symm
  · intro n b k c hb hc h
    obtain ⟨-, -, ⟨ρ, hρ, hρe⟩, -⟩ := h
    show ∏ i, g (deg ⟨n, Function.update b k c, hc⟩ i) = (1 : R) • ∏ i, g (deg ⟨n, b, hb⟩ i)
    rw [one_smul]
    refine Finset.prod_congr rfl fun i _ => congrArg g ?_
    by_cases hne : i = k
    · refine HasDegree.of_strictMono (γ := fun s : ℝ => b i (s, (0 : ℝ)))
        ((hb.1 i).continuous.comp (Continuous.prodMk_left 0))
        ((hc.1 i).continuous.comp (Continuous.prodMk_left 0)) (fun s => hb.2.1 i s 0)
        (fun s => hc.2.1 i s 0) (fun s t h => exists_int_of_centre_eq hb h)
        (fun s t h => exists_int_of_centre_eq hc h) hρ (fun s => ?_) (hdeg ⟨n, b, hb⟩ i)
        (hdeg ⟨n, Function.update b k c, hc⟩ i)
      rw [hne, Function.update_self]
      exact hρe s
    · have h1 := hdeg ⟨n, Function.update b k c, hc⟩ i
      simp only [Function.update_of_ne hne] at h1
      exact h1.unique (hdeg ⟨n, b, hb⟩ i)
  · intro n b φ hb hb' hφ _
    show ∏ i, g (deg ⟨n + 1, _, hb'⟩ i) = g 0 • ∏ i, g (deg ⟨n, b, hb⟩ i)
    rw [Fin.prod_univ_castSucc, smul_eq_mul, mul_comm]
    refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun i _ => congrArg g ?_)
    · have h1 := hdeg ⟨n + 1, _, hb'⟩ (Fin.natAdd n (0 : Fin 1))
      simp only [Fin.append_right] at h1
      exact congrArg g (h1.unique (hasDegree_circleBand hp hφ.1.continuous))
    · have h1 := hdeg ⟨n + 1, _, hb'⟩ (Fin.castAdd 1 i)
      simp only [Fin.append_left] at h1
      exact h1.unique (hdeg ⟨n, b, hb⟩ i)
  · rw [FramedSkein.lift_mk]
    exact Finset.prod_congr rfl fun i _ => congrArg g ((hdeg ⟨n, b, hb⟩ i).unique (hd i))

end Homfly
