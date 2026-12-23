/-
A region of two crossing families of closed curves has an even number of corners.
-/
import Canon.Lemmas.BorderedFloer.IndexAdditivity.Branches
import Canon.Lemmas.FloerAnalysis.CLS.DomainBoundary
import Canon.Lemmas.FloerAnalysis.CLS.StepSums
import Canon.Lemmas.FloerAnalysis.HAT.Generators
import Canon.Lemmas.FurtherNotions.BoundaryCrossing

/-!
# Regions have an even number of corners

The jump of a function on the regions across a closed curve changes at a crossing by the
alternating sum of the four values there, and returns after one turn.  So the alternating sums add
up to zero over all crossings.  For the indicator of a region this sum has the parity of the
number of its corners: going round the boundary of a region, the two families take turns.

## Main results

* `FurtherTheory.DomainMeasures.sum_angles_eq_zero`: the changes along one curve.
* `FurtherTheory.DomainMeasures.even_cornerCount`: the number of corners of a region is even.
-/

open Set Filter Topology Manifold3 HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open BorderedFloer.IndexAdditivity
open scoped Real

noncomputable section

namespace FurtherTheory.DomainMeasures

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b : Fin d → Circle → S} {f : S → ℤ}

/-- Along one curve the alternating sums of a function on the regions add up to zero. -/
theorem sum_angles_eq_zero (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    (hf : ∀ z ∉ (⋃ k, range (a k)) ∪ ⋃ k, range (b k),
      ∀ w ∈ connectedComponentIn ((⋃ k, range (a k)) ∪ ⋃ k, range (b k))ᶜ z, f w = f z)
    (i : Fin d) {T : Finset ℝ}
    (hT : ∀ v, v ∈ T ↔ v ∈ Ico 0 (2 * π) ∧ a i (Circle.exp v) ∈ ⋃ k, range (b k)) {D : ℝ → ℤ}
    (hD : ∀ v ∈ T, ∀ Ψ : OpenPartialHomeomorph S ℂ, IsStraightening 1 (a i (Circle.exp v)) Ψ →
      (∀ z ∈ Ψ.source, (z ∈ ⋃ k, range (a k) ↔ (Ψ z).im = 0) ∧
        (z ∈ ⋃ k, range (b k) ↔ (Ψ z).re = 0)) →
      CornerChart.alternatingSum f (CornerChart.onUniv Ψ) = D v) :
    ∑ v ∈ T, D v = 0 := by
  classical
  set J : ℝ → ℤ := fun θ => Classical.epsilon (HasJump f (a i) θ)
  have hJ : ∀ {θ : ℝ} {n : ℤ}, HasJump f (a i) θ n → J θ = n := fun h =>
    (Classical.epsilon_spec ⟨_, h⟩).unique h
  have hper : ∀ θ, J (θ + 2 * π) = J θ := fun θ => congrArg Classical.epsilon <| funext fun n => by
    simp [HasJump, sidePoint, Circle.exp_add]
  have hloc : ∀ θ, a i (Circle.exp θ) ∉ ⋃ k, range (b k) → ∀ᶠ t in 𝓝 θ, J t = J θ := by
    intro θ hθ
    obtain ⟨n, -, hn⟩ := exists_eventually_hasJump (ha.injective i) (ha.contMDiff i)
      (ha.velocity_ne_zero i) (mem_chart_source ℂ (a i (Circle.exp θ)))
      (DomainBoundary.eventually_locallyConstant ha hb hf hθ)
    filter_upwards [hn] with t ht
    rw [hJ ht.1, hJ hn.self_of_nhds.1]
  have hp : ∀ v : ℝ, Tendsto (fun e : ℝ => v + e) (𝓝[>] 0) (𝓝[>] v) := fun v =>
    tendsto_nhdsWithin_iff.2 ⟨((show Continuous fun e : ℝ => v + e by fun_prop).tendsto' 0 v
      (by simp)).mono_left nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun e he =>
        lt_add_of_pos_right v he⟩
  have hm : ∀ v : ℝ, Tendsto (fun e : ℝ => v - e) (𝓝[>] 0) (𝓝[<] v) := fun v =>
    tendsto_nhdsWithin_iff.2 ⟨((show Continuous fun e : ℝ => v - e by fun_prop).tendsto' 0 v
      (by simp)).mono_left nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun e he =>
        sub_lt_self v he⟩
  have hstep : ∀ v ∈ insert 0 T, ∀ᶠ e in 𝓝[>] (0 : ℝ),
      J (v + e) - J (v - e) = if v ∈ T then D v else 0 := by
    intro v hv
    by_cases hvT : v ∈ T
    · obtain ⟨j, t, hjt⟩ := mem_iUnion.1 ((hT v).1 hvT).2
      obtain ⟨φ, rfl⟩ := Circle.exp_surjective t
      obtain ⟨r, -, Ψ, hr, -, -, -, hΨ, -, hpar, -, hax⟩ := exists_straightening_crossing
        (n := 1) one_ne_zero ha hb hab ha.contMDiff hb.contMDiff hjt.symm (U := univ) univ_mem
      obtain ⟨h1, h2⟩ := DomainBoundary.eventually_hasJump_crossing ha hb hf hΨ hr hpar hax
      filter_upwards [(hp v).eventually h1, (hm v).eventually h2] with e he he'
      rw [hJ he, hJ he', if_pos hvT, ← hD v hvT Ψ hΨ hax, CornerChart.alternatingSum]
      ring
    · have hv0 : v = 0 := (Finset.mem_insert.1 hv).resolve_right hvT
      have h := hloc v fun h => hvT ((hT v).2 ⟨by simp [hv0, Real.pi_pos], h⟩)
      filter_upwards [(hp v).eventually (h.filter_mono nhdsWithin_le_nhds),
        (hm v).eventually (h.filter_mono nhdsWithin_le_nhds)] with e he he'
      rw [he, he', if_neg hvT, sub_self]
  have hT' : ∀ v ∈ insert 0 T, v ∈ Ico 0 (2 * π) := fun v hv =>
    (Finset.mem_insert.1 hv).elim (fun e => by simp [e, Real.pi_pos]) fun h => ((hT v).1 h).1
  obtain ⟨δ, hδ, hsum⟩ :=
    ((eventually_isSeparated hT').and (((insert 0 T).eventually_all).2 hstep)).exists
  have htot := sum_stepJumps hδ (Finset.mem_insert_self 0 T) (F := J) fun x y hxy hfr =>
    eq_of_isFree (fun θ hθ => hloc θ fun hmem => by
      obtain ⟨v, hv, m, hm, he⟩ := exists_Ico_turn θ
      exact hθ v (Finset.mem_insert_of_mem ((hT v).2 ⟨hv, he ▸ hmem⟩)) m ⟨hm.le, hm.ge⟩) hxy hfr
  rw [Finset.sum_congr rfl hsum, show (2 * π - δ) = -δ + 2 * π by ring, hper, sub_self,
    Finset.sum_ite_mem] at htot
  rwa [Finset.inter_eq_right.2 (Finset.subset_insert 0 T)] at htot

/-- A crossing of two families of closed curves is a common point, and conversely. -/
theorem isCrossing_iff (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b) {p : S} :
    IsCrossing (range ∘ a) (range ∘ b) p ↔ p ∈ (⋃ k, range (a k)) ∩ ⋃ k, range (b k) := by
  constructor
  · rintro ⟨c, hc⟩
    have h0 := hc.2.2 0 (by simp)
    rw [hc.2.1] at h0
    exact ⟨h0.1.2 rfl, h0.2.2 rfl⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 h1
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
    obtain ⟨j, t, hjt⟩ := mem_iUnion.1 h2
    obtain ⟨φ, rfl⟩ := Circle.exp_surjective t
    obtain ⟨r, -, Ψ, -, -, -, -, hΨ, -, -, -, hax⟩ := exists_straightening_crossing
      (n := 1) one_ne_zero ha hb hab ha.contMDiff hb.contMDiff hjt.symm (U := univ) univ_mem
    exact ⟨CornerChart.onUniv Ψ,
      CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax⟩

/-- The sum of the values in the four quarters at all the crossings is even, for a function that is
constant on the regions. -/
theorem even_sum_quadrantPoint (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    (hf : ∀ z ∉ (⋃ k, range (a k)) ∪ ⋃ k, range (b k),
      ∀ w ∈ connectedComponentIn ((⋃ k, range (a k)) ∪ ⋃ k, range (b k))ᶜ z, f w = f z)
    [Fintype {p : S // IsCrossing (range ∘ a) (range ∘ b) p}] :
    Even (∑ p : {p : S // IsCrossing (range ∘ a) (range ∘ b) p},
      ∑ j, f (quadrantPoint (crossingChart p.2) j)) := by
  classical
  set P := (finite_curves_inter ha hb hab).toFinset
  have hP : ∀ p, p ∈ P ↔ p ∈ (⋃ k, range (a k)) ∩ ⋃ k, range (b k) := fun p =>
    Set.Finite.mem_toFinset _
  -- a positive chart at every crossing
  have hex : ∀ p ∈ P, ∃ Ψ : OpenPartialHomeomorph S ℂ, IsStraightening 1 p Ψ ∧
      ∀ z ∈ Ψ.source, (z ∈ ⋃ k, range (a k) ↔ (Ψ z).im = 0) ∧
        (z ∈ ⋃ k, range (b k) ↔ (Ψ z).re = 0) := by
    intro p hp
    obtain ⟨h1, h2⟩ := (hP p).1 hp
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 h1
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
    obtain ⟨j, t, hjt⟩ := mem_iUnion.1 h2
    obtain ⟨φ, rfl⟩ := Circle.exp_surjective t
    obtain ⟨r, -, Ψ, -, -, -, -, hΨ, -, -, -, hax⟩ := exists_straightening_crossing
      (n := 1) one_ne_zero ha hb hab ha.contMDiff hb.contMDiff hjt.symm (U := univ) univ_mem
    exact ⟨Ψ, hΨ, hax⟩
  choose Ψ hΨ hax using hex
  set D : S → ℤ := fun p =>
    if hp : p ∈ P then CornerChart.alternatingSum f (CornerChart.onUniv (Ψ p hp)) else 0
  have hD : ∀ p (hp : p ∈ P), D p = CornerChart.alternatingSum f (CornerChart.onUniv (Ψ p hp)) :=
    fun p hp => dif_pos hp
  choose T hT using fun i => exists_angles (ha.injective i) P
  have hT' : ∀ i v, v ∈ T i ↔
      v ∈ Ico 0 (2 * π) ∧ a i (Circle.exp v) ∈ ⋃ k, range (b k) := fun i v => by
    rw [hT i v, hP]
    exact and_congr_right fun _ => ⟨And.right, fun h => ⟨mem_iUnion.2 ⟨i, mem_range_self _⟩, h⟩⟩
  obtain ⟨K, hK, hsum⟩ := exists_sum_crossings (P := P) ha.injective
    (fun p hp => by obtain ⟨i, s, hs⟩ := mem_iUnion.1 ((hP p).1 hp).1; exact ⟨i, s, hs⟩)
    (fun p _ i i' h h' => by
      by_contra hne
      exact disjoint_left.1 (ha.disjoint hne) h h') hT
    fun i v => D (a i (Circle.exp v))
  have hKD : ∑ p ∈ P, K p = ∑ p ∈ P, D p := Finset.sum_congr rfl fun p hp => by
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 ((hP p).1 hp).1
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
    obtain ⟨v, hv, -, -, he⟩ := exists_Ico_turn θ
    rw [← he] at hp ⊢
    exact hK i v ((hT i v).2 ⟨hv, hp⟩)
  have hzero : ∑ p ∈ P, D p = 0 := by
    rw [← hKD, hsum]
    refine Finset.sum_eq_zero fun i _ => sum_angles_eq_zero ha hb hab hf i (hT' i)
      fun v hv Ψ' hΨ' hax' => ?_
    have hp := ((hT i v).1 hv).2
    exact (CornerChart.alternatingSum_eq_of_isStraightening hf one_ne_zero one_ne_zero hΨ' (hΨ _ hp)
      hax' (hax _ hp)).trans (hD _ hp).symm
  -- modulo two the alternating sum in any chart is the sum
  have hpar : ∀ p : {p : S // IsCrossing (range ∘ a) (range ∘ b) p},
      Even ((∑ j, f (quadrantPoint (crossingChart p.2) j)) - D p) := by
    intro p
    have hp := (hP p).2 ((isCrossing_iff ha hb hab).1 p.2)
    have hc := CornerChart.isCrossingChart_onUniv (hΨ _ hp).target_eq (hΨ _ hp).mem_source
      (hΨ _ hp).map_self (hax _ hp)
    have h : CornerChart.alternatingSum f (crossingChart p.2) = _ ∨ _ :=
      CornerChart.alternatingSum_eq_or_neg hf (Classical.choose_spec p.2) hc
    rw [← hD] at h
    have e : ∀ g : ZMod 4 → ℤ, ∑ j, g j = g 0 + g 1 + g 2 + g 3 := fun g => Fin.sum_univ_four g
    rw [e, Int.even_iff]
    simp only [CornerChart.alternatingSum] at h
    omega
  have hfib : ∑ p : {p : S // IsCrossing (range ∘ a) (range ∘ b) p}, D p = 0 := by
    rw [← hzero, ← Finset.sum_subtype P (fun p => by rw [hP, isCrossing_iff ha hb hab]) D]
  have := Finset.even_sum (s := Finset.univ) _ fun p _ => hpar p
  rwa [Finset.sum_sub_distrib, hfib, sub_zero] at this

/-- **A region has an even number of corners.** -/
theorem even_cornerCount (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    {R : Set S} (hR : R ∈ regions (range ∘ a) (range ∘ b)) :
    Even (FloerAnalysis.cornerCount (range ∘ a) (range ∘ b) R) := by
  classical
  have hfin : {p : S | IsCrossing (range ∘ a) (range ∘ b) p}.Finite :=
    (finite_curves_inter ha hb hab).subset fun p hp => (isCrossing_iff ha hb hab).1 hp
  have : Fintype {p : S // IsCrossing (range ∘ a) (range ∘ b) p} := hfin.fintype
  have hcount : (FloerAnalysis.cornerCount (range ∘ a) (range ∘ b) R : ℤ) =
      ∑ p : {p : S // IsCrossing (range ∘ a) (range ∘ b) p},
        ∑ j, R.indicator 1 (quadrantPoint (crossingChart p.2) j) := by
    rw [FurtherNotions.cornerCount_eq_ncard_crossings, Set.ncard_eq_toFinset_card',
      Set.toFinset_ofPred, Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => ?_
    rw [indicator_apply]
    rfl
  rw [← Int.even_coe_nat, hcount]
  refine even_sum_quadrantPoint ha hb hab fun z hz w hw => ?_
  obtain ⟨y, -, rfl⟩ := hR
  have hiff : w ∈ connectedComponentIn (offCurves (range ∘ a) (range ∘ b)) y ↔
      z ∈ connectedComponentIn (offCurves (range ∘ a) (range ∘ b)) y := by
    constructor <;> intro h
    · rw [connectedComponentIn_eq h]
      exact connectedComponentIn_eq hw ▸ mem_connectedComponentIn hz
    · rw [connectedComponentIn_eq h]
      exact hw
  simp only [indicator_apply, hiff]
  rfl

end FurtherTheory.DomainMeasures
