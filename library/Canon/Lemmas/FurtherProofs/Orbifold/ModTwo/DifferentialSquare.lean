/-
The square of the differential modulo two over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.CylinderFamily
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.RegularDegrees
import Canon.Lemmas.FurtherProofs.Orbifold.Moduli.LineTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Moduli.RegularLevels
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.EndNumber
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Slice

/-!
# The square of the differential modulo two

The trajectories of dimension two between two different generators form curves after a translation
in time, which end at pairs of trajectories of dimension one.  So the number of these pairs is even,
and the square of the differential is diagonal.  Trajectories of dimension zero are constant, so
between different generators no trajectory of dimension two loses a bubble of index two.  From a
generator to itself such bubbles can occur.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.IsCountModTwo.finsum_mul_eq_zero`: pairs of trajectories.
* `FurtherProofs.Orbifold.ModTwoSlice.differential_mul_self_apply`: **the square of the
  differential** modulo two.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Manifold MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open QuaternionBundle.Ends (lossParity)
open SliceDatum (limits)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [J.Boundaryless] {N : SliceDatum J}

/-- **Trajectories of dimension zero** are constant, so their limits agree. -/
private theorem eq_of_hasDimension (hN : N.IsMorse) {s u : N.CriticalClass}
    {z : Unit × (ℝ × N.Slice → FormSpace)} (hz : N.perturbation.problem.IsSolution z)
    (hx : z.2 ∈ N.cylinder.withLimits (limits s u))
    (hd : N.perturbation.problem.HasDimension z 0) : s = u := by
  obtain ⟨b, hb, -⟩ := SliceDatum.exists_constant hz hx
    ((hN.isRegularTo s u).isRegular ⟨hz, (SliceDatum.between_eq s u).symm ▸ hx⟩ hd le_rfl)
  exact (congrFun hb (.inl 0)).trans (congrFun hb (.inr 0)).symm

/-- **Trajectories of dimension two** between different generators, with one condition, lose at most
one trajectory and no bubbles. -/
private theorem breaksAtMostOnce (hN : N.cylinder.IsRegularUpTo N.perturbation 2)
    {C : Unit → (ℝ × N.Slice → FormSpace) → ℝ}
    (h : (N.family Unit).IsRegularOn N.cylinder C univ 0) {s u : N.CriticalClass} (hsu : s ≠ u) :
    N.cylinder.BreaksAtMostOnce ((N.family Unit).problem C) univ (limits s u) := by
  have (k : Fin 1 ⊕ Fin 1) := (hN.isMorse k).connectedSpace
  have hN' (k : Fin 1 ⊕ Fin 1) := (hN.isMorse k).isRegular
  obtain ⟨c₀, c, h₀, hg⟩ := h.exists_hasIndices (by norm_num) hN.isMorse
  obtain ⟨c₁, c', -, hg₁, -, -⟩ := hN.exists_isDegree (ν := 2) (by norm_num)
    (Sum.rec (fun _ => N.hasIndexStep) fun _ => N.hasIndexStep) (by norm_num)
  refine hg.breaksAtMostOnce (ν := 3) h.isCondition isClosed_univ (by simp) fun z hz => ?_
  have h1 (n : ℕ) : z n ∈ N.perturbation.problem.solutions
      (N.cylinder.ofDimension N.perturbation.problem (limits s u) 2) := by
    obtain ⟨⟨hz, hx, hd⟩, -⟩ := hz n
    obtain ⟨d, hd', h1⟩ := h₀.exists_hasDimension hN' h.isCylindrical.isAdapted h.isCondition
      (h.isCylindrical.isStraight _) hz.isField hz.equation_eq_zero hx
    obtain ⟨e, he, h2⟩ := h₀.exists_hasDimension hN' h.isCylindrical.isAdapted
      (N.bundle.cylinder.theory.isCondition_of_subsingleton fun (_ : Unit) _ => ())
      (h.isCylindrical.isStraight _) hz.isField hz.equation_eq_zero hx
    obtain rfl := QuaternionBundle.Ends.hasDimension_eq hd hd'
    simp only [finrank_self, finrank_zero_of_subsingleton (M := Unit), Int.cast_one, Nat.cast_zero,
      Nat.cast_one, sub_zero] at h1 h2
    have h3 : e = 2 := by exact_mod_cast (by linarith : (e : ℝ) = 2)
    exact ⟨⟨hz.isField, hz.equation_eq_zero, rfl⟩, hx, h3 ▸ he⟩
  obtain ⟨z', v, m, q, hm, hl⟩ := hN.exists_isBrokenLimit N.hasIndexStep.prod N.exists_time_pos
    hg₁ h1
  obtain ⟨d, e, hd, -, hd₀, he, hde⟩ := hg₁.exists_eq_add isClosed_univ hl fun n =>
    ⟨h1 n, mem_univ _⟩
  obtain ⟨t, ht, h2, h3⟩ := hl.exists_isLimitBefore
  obtain rfl : m = 0 := by
    by_contra hm₀
    rw [finsum_eq_sum_of_fintype] at hde
    have h4 := hd₀ rfl
    have h5 := Nat.le_of_dvd (Nat.pos_of_ne_zero hm₀) hm
    have h6 := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => Int.natCast_nonneg (e k)
    have h7 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => Int.natCast_nonneg (e k)).1
      (le_antisymm (by omega) h6)
    obtain rfl : v = limits s u := funext fun k =>
      ((h3 k).eventually_isNearAfter ht (hg₁.isGrading k)
        ((he k).trans (by exact_mod_cast h7 k (Finset.mem_univ k)))).1
    have h8 : d = 0 := by omega
    exact hsu (eq_of_hasDimension (hN.isMorse (.inl 0)) ⟨h2.isField, h2.equation_eq_zero, rfl⟩
      h2.mem_withLimits (h8 ▸ hd))
  exact ⟨z', v, 0, q, dvd_zero 3, ⟨t, ht, { h2 with }, h3⟩, hl.tendsto_charge, hl.exists_isClose⟩

/-- Another limit at one of the ends of a cylinder. -/
private theorem update_limits {_ : DecidableEq (Fin 1 ⊕ Fin 1)} (s t u : N.CriticalClass) :
    update (limits s u) (.inl 0) t = limits t u ∧
      update (limits s u) (.inr 0) t = limits s t := by
  constructor <;> funext k <;> rcases k with k | k <;> obtain rfl := Subsingleton.elim k 0
  · exact update_self ..
  · exact update_of_ne (by simp) _ _
  · exact update_of_ne (by simp) _ _
  · exact update_self ..

/-- The numbers of trajectories at both ends of a cylinder. -/
private def atEnds (n : N.CriticalClass → N.CriticalClass → ZMod 2) :
    ∀ k : Fin 1 ⊕ Fin 1, (Sum.elim (fun _ => N) (fun _ => N) k).CriticalClass →
      (Sum.elim (fun _ => N) (fun _ => N) k).CriticalClass → ZMod 2
  | .inl _ => n
  | .inr _ => n

/-- The pairs of trajectories of which one is lost at the beginning or at the end. -/
private theorem lossParity_cylinder {n : N.CriticalClass → N.CriticalClass → ZMod 2}
    {m : (∀ k : Fin 1 ⊕ Fin 1, (Sum.elim (fun _ => N) (fun _ => N) k).CriticalClass) → ZMod 2}
    (s u : N.CriticalClass) :
    lossParity (Sum.elim (fun _ : Fin 1 => -1) fun _ : Fin 1 => 1) (atEnds n) m (limits s u)
      (.inl 0) = ∑ᶠ t, n s t * m (limits t u) ∧
    lossParity (Sum.elim (fun _ : Fin 1 => -1) fun _ : Fin 1 => 1) (atEnds n) m (limits s u)
      (.inr 0) = ∑ᶠ t, n t u * m (limits s t) := by
  constructor <;> refine finsum_congr fun t => congrArg₂ (· * ·) ?_ ?_
  · exact if_neg (by simp)
  · exact congrArg m (update_limits s t u).1
  · exact if_pos (by simp)
  · exact congrArg m (update_limits s t u).2

/-- **Broken trajectories** between different generators are even in number. -/
theorem SliceDatum.IsCountModTwo.finsum_mul_eq_zero
    {n : N.CriticalClass → N.CriticalClass → ZMod 2} (hn : IsCountModTwo n) (hn₀ : ∀ s, n s s = 0)
    (hN : N.cylinder.IsRegularUpTo N.perturbation 2) (hS : N.term.IsSmoothTerm)
    (hE : finrank ℝ E = 3) (hc : ∀ s, ∃ S, N.IsClock S s) {s u : N.CriticalClass} (hsu : s ≠ u) :
    ∑ᶠ t, n s t * n t u = 0 := by
  classical
  have hN' : N.IsMorse := hN.isMorse (.inl 0)
  have hM₂ := N.exists_time_pos
  have hM (U : Set (ℝ × N.Slice)) (hU : IsClopen U) := hM₂ U (isClopenOnStrata hU)
  have hE₂ : finrank ℝ (ℝ × E) = 4 := by rw [finrank_prod, finrank_self, hE]
  have (k : Fin 1 ⊕ Fin 1) : Finite (Sum.elim (fun _ => N) (fun _ => N) k).CriticalClass :=
    (hN.isMorse k).finite
  obtain ⟨S, hSs⟩ := hc s
  obtain ⟨ρ, hρ⟩ := (hn.outgoing hSs.isIndicator).exists
  -- a regular value of the clock
  have hf := N.cylinder.isCondition_clock (k := .inr 0) S (lt_add_one ρ) Unit
  obtain ⟨c, h1, hcρ⟩ := (Measure.dense_of_ae (ae_all_iff.2 fun x => hN.ae_isRegularTo hf
    (hS.perturbation _ _) hE₂ hM volume (by simp) x)).exists_mem_open
      (isOpen_Ioo (a := ρ - 1) (b := ρ + 1)) (nonempty_Ioo.2 (by linarith))
  simp only [finrank_self, Nat.cast_one, Int.reduceSub] at h1
  let C (_ : Unit) A := N.cylinder.clock (k := .inr 0) S ρ (ρ + 1) A - c
  have hC : N.bundle.cylinder.theory.IsCondition C :=
    hf.comp (f := fun p => p.2 - c) (by fun_prop)
  have hU : {_l : Unit | (-1 : ℝ) < 0} = univ := eq_univ_of_forall fun _ => by norm_num
  have h2 : (N.family Unit).IsRegularOver N.cylinder C {_l | (-1 : ℝ) < 0} 0 := by
    rw [hU]
    exact hN'.isRegularOver (N.isCylindrical_family Unit) (fun x => ⟨x (.inl 0), x (.inr 0),
      congrArg _ (funext fun k => by
        rcases k with k | k <;> obtain rfl := Subsingleton.elim k 0 <;> rfl)⟩) hC
      fun s t z hz L hL hF hi => h1 _ z hz L hL hF (hi.trans zero_le_one)
  have h3 := breaksAtMostOnce hN (by simpa [hU] using h2.isRegularOn) hsu
  let Z : Set N.CriticalClass := {s}ᶜ
  have h4 (t v : N.CriticalClass) : ((N.family Unit).problem C).parity
      {z | z.2 ∈ N.cylinder.withLimits (limits t v) ∧ z.1 ∈ {_l | (-1 : ℝ) < 0}} =
        (Z.indicator 1 t - Z.indicator 1 v) * n t v := by
    simpa using (hρ c (Ioo_subset_Icc_self hcρ) (ρ + 1) (lt_add_one ρ) t v).2
  have h5 (k : Fin 1 ⊕ Fin 1) := QuaternionBundle.Ends.hasLoss_lossParity h2 hN.isMorse
    N.hasIndexStep.prod hM₂ (by simp) (limits s u) (k := k) (n := atEnds n)
    (by rcases k with k | k <;> exact hn) (by rcases k with k | k <;> exact hn₀)
  have h6 (k : Fin 1 ⊕ Fin 1) (B)
      (_ : (⟦B⟧ : (Sum.elim (fun _ => N) (fun _ => N) k).CriticalClass) = limits s u k) :
      (Sum.elim (fun _ => N) (fun _ => N) k).bundle.IsIrreducible B.1 :=
    fun _ hφ h0 => (hN.isMorse k).isRegular.eq_zero_of_covForm B.2 ⟨hφ, .of_compactSpace _, h0⟩
  have (U : Set Unit) := N.cylinder.isInvariant_ofDimension (P := N.family Unit)
    (limits s u) hC 1 U
  have h7 : {_l : Unit | (-1 : ℝ) ≤ 1} = univ := eq_univ_of_forall fun _ => by norm_num
  have h9 := QuaternionBundle.Ends.parity_level_add_sum_eq_zero (P := N.family Unit) hC
    (φ := fun _ => (-1 : ℝ)) contDiff_const one_pos (x := limits s u) (by rwa [h7])
    (fun U hU => Family.hasSlices hC hM h6 hU 1) ((h1 _).mono fun z hz => hz.1)
    (fun k t z hz => by norm_num)
    (fun z hz => absurd (Problem.mem_solutions_level.1 hz).2 (by norm_num))
    (fun k => by rcases k with k | k <;> exact hc _) h5
  have h10 : (((N.family Unit).problem C).level (fun _ _ => (-1 : ℝ)) 0).parity
      {z | z.2 ∈ N.cylinder.withLimits (limits s u)} = 0 :=
    (congrArg Int.cast (finsum_eq_zero_of_forall_eq_zero fun z =>
      absurd (Problem.mem_solutions_level.1 z.out.2).2 (by norm_num))).trans Int.cast_zero
  have h11 := lossParity_cylinder (n := n) (m := fun y => ((N.family Unit).problem C).parity
      {z | z.2 ∈ N.cylinder.withLimits y ∧ z.1 ∈ {_l | (-1 : ℝ) < 0}}) s u
  simp only [h4] at h11
  have := hN'.finite
  have := Fintype.ofFinite N.CriticalClass
  have hZs : Z.indicator (1 : N.CriticalClass → ZMod 2) s = 0 :=
    indicator_of_notMem (not_not.2 rfl) _
  have hZu : Z.indicator (1 : N.CriticalClass → ZMod 2) u = 1 :=
    indicator_of_mem (s := Z) hsu.symm _
  rw [h10, zero_add, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique] at h9
  have h12 := (congrArg₂ (· + ·) h11.1 h11.2).symm.trans h9
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, ← Finset.sum_add_distrib, hZs, hZu] at h12
  rw [finsum_eq_sum_of_fintype, ← neg_eq_zero, ← h12, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun t _ => by ring

namespace ModTwoSlice

/-- **The square of the differential is diagonal** if the trajectories of dimension two are
regular. -/
theorem differential_mul_self_apply (N : ModTwoSlice)
    (h : N.datum.cylinder.IsRegularUpTo N.datum.perturbation 2) {s t : N.Generator} (hst : s ≠ t) :
    (N.differential * N.differential) s t = 0 := by
  rw [Matrix.mul_apply, ← finsum_eq_sum_of_fintype]
  exact N.isCount.finsum_mul_eq_zero N.differential_self h N.isSmoothTerm_term (by simp)
    (fun s => (N.exists_isSmoothTerm_isClock s).imp fun _ h => h.2) hst

end ModTwoSlice

end FurtherProofs.Orbifold
