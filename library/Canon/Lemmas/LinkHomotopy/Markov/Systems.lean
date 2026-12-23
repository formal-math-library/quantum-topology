/-
Systems over link-homotopic curves have classes related by moves.
-/
import Canon.Lemmas.LinkHomotopy.Markov.Change
import Canon.Lemmas.LinkHomotopy.Markov.Edges
import Canon.Lemmas.LinkHomotopy.Markov.Sphere

/-!
# Link-homotopic closures give moves

Another edge to one curve of a system conjugates the loop of that curve, so the classes of two
systems with segmental edges over the same polygons are related by moves: exchange the edges one
by one for generic ones.  Nearby polygons have systems of equal classes, so along a link homotopy
in the small cylinder all classes are related; every class is that of a segmental system, and a
link homotopy of closures descends to the small cylinder.

## Main results

* `LinkHomotopy.Star.moves_systemClass`: two systems over the same curves.
* `LinkHomotopy.Star.moves_of_linkHomotopic`: link-homotopic closures give moves.
-/

open Set Function Real Filter
open scoped unitInterval Topology
open DiscStringLink (openDisc centres toSphere IsEscapeArc)

noncomputable section

namespace LinkHomotopy

namespace Star

variable {n : ℕ} {p : Fin (n + 1) ↪ openDisc} {S : Star p} {α : Fin (n + 1) → C(I, ℂ)}
  {L : Fin (n + 1) → ℝ → ℂ × ℝ}

/-- Two systems over the same curves that differ in one edge have classes related by moves. -/
theorem moves_systemClass_of_eq_off (hα : ∀ j, IsEscapeArc p j (α j))
    {e e' : ∀ j, Path (base p j) (L j 0)} (h : S.IsSystem L e) (h' : S.IsSystem L e')
    {i : Fin (n + 1)} (hne : ∀ j, j ≠ i → e' j = e j) :
    Moves α (systemClass h) (systemClass h') := by
  classical
  let A : Fin (n + 1) → Set (ℂ × ℝ) := fun j => range (e j) ∪ range (e' j) ∪ range (L j)
  have hA : S.IsBased A := by
    have key : ∀ j, A j = (range (e j) ∪ range (L j)) ∪ (range (e' j) ∪ range (L j)) := fun j => by
      ext x; simp only [A, mem_union]; tauto
    refine ⟨fun j => key j ▸ union_subset (h.isBased.subset j) (h'.isBased.subset j),
      fun j k hjk x hx => ?_, fun j k hjk => ?_⟩
    · rw [key] at hx
      exact hx.elim (h.isBased.notMem_ray j k hjk x) (h'.isBased.notMem_ray j k hjk x)
    · rw [key, key]
      have hsame : ∀ l, l ≠ i → range (e' l) ∪ range (L l) = range (e l) ∪ range (L l) :=
        fun l hl => by rw [hne l hl]
      rcases eq_or_ne j i with rfl | hj
      · rw [hsame k hjk.symm, union_self]
        exact disjoint_union_left.2 ⟨h.isBased.disjoint j k hjk,
          hsame k hjk.symm ▸ h'.isBased.disjoint j k hjk⟩
      · rw [hsame j hj, union_self]
        exact disjoint_union_right.2 ⟨h.isBased.disjoint j k hjk,
          hsame j hj ▸ h'.isBased.disjoint j k hjk⟩
  have m : ∀ j t, e j t ∈ A j ∧ e' j t ∈ A j := fun j t =>
    ⟨Or.inl (Or.inl (mem_range_self t)), Or.inl (Or.inr (mem_range_self t))⟩
  have ml : ∀ j t, curveLoop (L j) (h.continuous j) (h.periodic j) t ∈ A j :=
    fun j t => Or.inr (mem_range_self _)
  refine moves_update hα hA (a := fun j => systemLoop (e j) (h.continuous j) (h.periodic j))
    (a' := fun j => systemLoop (e' j) (h.continuous j) (h.periodic j))
    (fun j => Path.trans_mem (Path.trans_mem (fun t => (m j t).1) (ml j))
      (Path.symm_mem fun t => (m j t).1))
    (fun j => Path.trans_mem (Path.trans_mem (fun t => (m j t).2) (ml j))
      (Path.symm_mem fun t => (m j t).2))
    (η := (e' i).trans (e i).symm)
    (Path.trans_mem (fun t => (m i t).2) (Path.symm_mem fun t => (m i t).1))
    (fun j hj => by rw [hne j hj]) ?_ h.isBased_loops h'.isBased_loops
  exact Path.HomotopicIn.conj_change (fun t => (m i t).2) (fun t => (m i t).1) (ml i)

/-- A system is one with some of its edges exchanged for others that avoid it. -/
theorem isSystem_piecewise [DecidableEq (Fin (n + 1))] {e f : ∀ j, Path (base p j) (L j 0)}
    (h : S.IsSystem L e) (hf : S.IsSystem L f)
    (hfe : ∀ j k, j ≠ k → Disjoint (range (f j)) (range (e k))) (s : Finset (Fin (n + 1))) :
    S.IsSystem L (s.piecewise f e) := by
  refine ⟨h.continuous, h.periodic, h.mem_small, fun j => ?_, fun j k hjk x hx => ?_,
    fun j k hjk => ?_⟩
  · by_cases hj : j ∈ s
    · rw [Finset.piecewise_eq_of_mem _ _ _ hj]; exact hf.isBased.subset j
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hj]; exact h.isBased.subset j
  · by_cases hj : j ∈ s
    · rw [Finset.piecewise_eq_of_mem _ _ _ hj] at hx; exact hf.isBased.notMem_ray j k hjk x hx
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hj] at hx; exact h.isBased.notMem_ray j k hjk x hx
  · have he := h.isBased.disjoint j k hjk
    have hf' := hf.isBased.disjoint j k hjk
    simp only [disjoint_union_left, disjoint_union_right] at he hf' ⊢
    by_cases hj : j ∈ s <;> by_cases hk : k ∈ s <;>
      simp only [Finset.piecewise_eq_of_mem, Finset.piecewise_eq_of_notMem, hj, hk,
        not_false_eq_true]
    · exact hf'
    · exact ⟨⟨hfe j k hjk, he.1.2⟩, hf'.2.1, he.2.2⟩
    · exact ⟨⟨(hfe k j hjk.symm).symm, hf'.1.2⟩, he.2.1, he.2.2⟩
    · exact he

/-- **Two systems with segmental edges over the same polygons have classes related by moves.** -/
theorem moves_systemClass (hα : ∀ j, IsEscapeArc p j (α j))
    (hL : ∀ j, IsSegmental (range (L j))) {e e' : ∀ j, Path (base p j) (L j 0)}
    (h : S.IsSystem L e) (h' : S.IsSystem L e') (hs : ∀ j, IsSegmental (range (e j)))
    (hs' : ∀ j, IsSegmental (range (e' j))) :
    Moves α (systemClass h) (systemClass h') := by
  classical
  let Z : Fin (n + 1) → Set (ℂ × ℝ) := fun j =>
    (range (e j) ∪ range (L j)) ∪ (range (e' j) ∪ range (L j))
  have hbase : ∀ j k, j ≠ k → base p j ∉ Z k := fun j k hjk hx => hx.elim
    (disjoint_left.1 (h.isBased.disjoint j k hjk) (Or.inl ⟨0, (e j).source⟩))
    (disjoint_left.1 (h'.isBased.disjoint j k hjk) (Or.inl ⟨0, (e' j).source⟩))
  have hend : ∀ j k, j ≠ k → L j 0 ∉ Z k := fun j k hjk hx => hx.elim
    (disjoint_left.1 (h.isBased.disjoint j k hjk) (Or.inr (mem_range_self 0)))
    (disjoint_left.1 (h'.isBased.disjoint j k hjk) (Or.inr (mem_range_self 0)))
  obtain ⟨f, hf, -, hfZ⟩ := exists_edges_avoid h.continuous h.periodic h.mem_small
    (fun j => ((hs j).union (hL j)).union ((hs' j).union (hL j)))
    (fun j => subset_union_right.trans subset_union_left) hbase hend
    fun j k hjk => (h.isBased.disjoint j k hjk).mono subset_union_right subset_union_right
  have key : ∀ (d : ∀ j, Path (base p j) (L j 0)) (hd : S.IsSystem L d),
      (∀ j k, j ≠ k → Disjoint (range (f j)) (range (d k))) →
      Moves α (systemClass hd) (systemClass hf) := fun d hd hfd => by
    suffices hh : ∀ s : Finset (Fin (n + 1)),
        Moves α (systemClass hd) (systemClass (isSystem_piecewise hd hf hfd s)) by
      have h1 := hh Finset.univ
      simp only [Finset.piecewise_univ] at h1
      exact h1
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.piecewise_empty]
      exact Moves.refl _
    | insert i s his ih =>
      refine ih.trans (moves_systemClass_of_eq_off hα _ _ (i := i) fun j hj => ?_)
      simp [Finset.piecewise_insert, Function.update_of_ne hj]
  exact (key e h fun j k hjk => (hfZ j k hjk).mono_right
      (subset_union_left.trans subset_union_left)).trans
    (key e' h' fun j k hjk => (hfZ j k hjk).mono_right
      (subset_union_left.trans subset_union_right)).symm

/-- Closed polygons whose vertices move continuously move continuously. -/
theorem continuous_closedPoly_family {m : ℕ} (hm : m ≠ 0) {v : ℝ → ℕ → ℂ × ℝ}
    (hv : ∀ k, Continuous fun u => v u k) :
    Continuous fun w : ℝ × ℝ => closedPoly m (v w.1) w.2 := by
  have e : (fun w : ℝ × ℝ => closedPoly m (v w.1) w.2) = fun w : ℝ × ℝ =>
      polyLine m (fun k => v w.1 (k % m)) (Int.fract (w.2 / (2 * π)) * m) := funext fun w => by
    rw [closedPoly_eq_fract, closedPoly_mul_two_pi _ hm (Int.fract_nonneg _)
      (Int.fract_lt_one _).le]
  rw [e]
  have hc : Continuous fun w : ℝ × ℝ => polyLine m (fun k => v w.1 (k % m)) (w.2 * m) := by
    have := fun k => (hv k).comp (continuous_fst (Y := ℝ))
    unfold polyLine
    fun_prop
  have h : Continuous fun w : ℝ × ℝ => polyLine m (fun k => v w.1 (k % m)) (Int.fract w.2 * m) :=
    ContinuousOn.comp_fract' (f := fun u y => polyLine m (fun k => v u (k % m)) (y * m))
      hc.continuousOn fun u => by
      rw [← closedPoly_mul_two_pi (v u) hm le_rfl zero_le_one,
        ← closedPoly_mul_two_pi (v u) hm zero_le_one le_rfl]
      simpa using (closedPoly_add_two_pi (v u) (m := m) 0).symm
  exact h.comp (f := fun w : ℝ × ℝ => (w.1, w.2 / (2 * π))) (by fun_prop)

/-- Along a continuous family of disjoint segmental closed curves the classes of the systems with
segmental edges are all related by moves. -/
theorem moves_of_family (hα : ∀ j, IsEscapeArc p j (α j))
    (Q : ℝ → Fin (n + 1) → ℝ → ℂ × ℝ) (hc : ∀ j, Continuous fun w : ℝ × ℝ => Q w.1 j w.2)
    (hp : ∀ u j, Periodic (Q u j) (2 * π)) (hm : ∀ u j θ, Q u j θ ∈ S.small)
    (hs : ∀ u j, IsSegmental (range (Q u j)))
    (hd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j k, j ≠ k → Disjoint (range (Q u j)) (range (Q u k)))
    {e₀ : ∀ j, Path (base p j) (Q 0 j 0)} {e₁ : ∀ j, Path (base p j) (Q 1 j 0)}
    (h₀ : S.IsSystem (Q 0) e₀) (h₁ : S.IsSystem (Q 1) e₁)
    (hs₀ : ∀ j, IsSegmental (range (e₀ j))) (hs₁ : ∀ j, IsSegmental (range (e₁ j))) :
    Moves α (systemClass h₀) (systemClass h₁) := by
  have hcu : ∀ u j, Continuous (Q u j) := fun u j => (hc j).comp (Continuous.prodMk_right u)
  let R : ℝ → ℝ → Prop := fun u v => ∀ (e : ∀ j, Path (base p j) (Q u j 0))
    (e' : ∀ j, Path (base p j) (Q v j 0)) (h : S.IsSystem (Q u) e) (h' : S.IsSystem (Q v) e'),
    (∀ j, IsSegmental (range (e j))) → (∀ j, IsSegmental (range (e' j))) →
      Moves α (systemClass h) (systemClass h')
  have hex : ∀ u ∈ Icc (0 : ℝ) 1, ∃ (e : ∀ j, Path (base p j) (Q u j 0))
      (h : S.IsSystem (Q u) e), ∀ j, IsSegmental (range (e j)) := fun u hu => by
    obtain ⟨e, h, he⟩ := exists_edges (S := S) (hcu u) (hp u) (hm u) (hd u hu) (hs u)
    exact ⟨e, h, he⟩
  suffices key : R 0 1 from key e₀ e₁ h₀ h₁ hs₀ hs₁
  have hsymm : ∀ {u v}, R u v → R v u := fun h e e' he he' hse hse' =>
    (h e' e he' he hse' hse).symm
  refine isPreconnected_Icc.induction₂' R (fun u hu => ?_) (fun u v w _ hv _ huv hvw => ?_)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  · obtain ⟨e, he, hse⟩ := hex u hu
    obtain ⟨η, hη, hnear⟩ := exists_margin he
    have hev : ∀ᶠ v in 𝓝 u, ∀ j, ∀ θ ∈ Icc (0 : ℝ) (2 * π), dist (Q v j θ) (Q u j θ) < η :=
      eventually_all.2 fun j => isCompact_Icc.eventually_forall_of_forall_eventually fun θ _ => by
        have hf : Continuous fun w : ℝ × ℝ => dist (Q w.1 j w.2) (Q u j w.2) :=
          (hc j).dist ((hcu u j).comp continuous_snd)
        exact hf.continuousAt.eventually_lt continuousAt_const (by simpa using hη)
    refine nhdsWithin_le_nhds (hev.mono fun v hv => ?_)
    obtain ⟨e', he', hr, hcl⟩ := hnear (Q v) (hcu v) (hp v) (hm v) fun j θ => by
      obtain ⟨θ', hθ', e1⟩ :=
        (show Periodic (fun t => dist (Q v j t) (Q u j t)) (2 * π) from fun t => by
          simp only [hp v j t, hp u j t]).exists_mem_Ico₀ (by positivity) θ
      exact e1.trans_lt (hv j θ' (Ico_subset_Icc_self hθ'))
    have hse' : ∀ j, IsSegmental (range (e' j)) := fun j => by
      rw [hr j]; exact (hse j).union (isSegmental_segment _ _)
    have huv : R u v := fun a b ha hb hsa hsb =>
      (moves_systemClass hα (hs u) ha he hsa hse).trans
        (hcl ▸ moves_systemClass hα (hs v) he' hb hse' hsb)
    exact ⟨huv, hsymm huv⟩
  · intro a b ha hb hsa hsb
    obtain ⟨e, he, hse⟩ := hex v hv
    exact (huv a e ha he hsa hse).trans (hvw e b he hb hse hsb)

variable (S) in
/-- Every class is the class of a segmental system over segmental curves. -/
theorem exists_segmental_system (x : ConfigClass p) :
    ∃ (L : Fin (n + 1) → ℝ → ℂ × ℝ) (e : ∀ j, Path (base p j) (L j 0)) (h : S.IsSystem L e),
      (∀ j, IsSegmental (range (L j))) ∧ (∀ j, IsSegmental (range (e j))) ∧
        systemClass h = x := by
  obtain ⟨c, rfl⟩ := x.exists_mk_eq
  obtain ⟨a, ha, hca⟩ := exists_baseConfig S c
  have hκ : S.least ∈ Ioc (0 : ℝ) 1 := ⟨S.least_mem.1, S.least_mem.2.le⟩
  have hA := ha.shrinkSet hκ
  obtain ⟨L₀, hL₀⟩ : ∃ L₀ : Fin (n + 1) → ℝ → ℂ × ℝ,
      ∀ j, L₀ j = loopCurve ((a j).map (S.shrink S.least).continuous) := ⟨_, fun _ => rfl⟩
  have h0 : ∀ j, S.shrink S.least (base p j) = L₀ j 0 := fun j => by simp [hL₀, loopCurve]
  let e₀ : ∀ j, Path (base p j) (L₀ j 0) := fun j => (S.edge S.least j).cast rfl (h0 j).symm
  have hmem : ∀ j θ, L₀ j θ ∈ S.shrink S.least '' range (a j) := fun j θ => by
    rw [hL₀]
    exact loopCurve_mem (S := S.shrink S.least '' range (a j))
      (γ := (a j).map (S.shrink S.least).continuous) (fun t => ⟨a j t, mem_range_self t, rfl⟩) θ
  have hsys : S.IsSystem L₀ e₀ := by
    refine ⟨fun j => hL₀ j ▸ continuous_loopCurve _, fun j => hL₀ j ▸ periodic_loopCurve _,
      fun j θ => ?_, hA.mono fun j => union_subset (fun x hx => Or.inl hx)
        (range_subset_iff.2 fun θ => Or.inr (hmem j θ))⟩
    obtain ⟨y, hy, e⟩ := hmem j θ
    rw [← e]
    exact ⟨mem_ball_iff_norm.2 (S.norm_shrink_least (mem_ball_zero_iff.1 (ha.subset j hy).1)),
      (ha.subset j hy).2⟩
  have hb := hA.mono fun j => range_subset_iff.2 fun t =>
    shrinkLoop_mem (A := fun j => range (a j)) (fun s => mem_range_self s) t
  have hx : systemClass hsys = ConfigClass.mk c := by
    rw [systemClass, ConfigClass.mk_eq_mk_iff]
    refine Config.Homotopic.symm ((hca.trans (homotopic_shrinkLoop ha hb)).trans ?_)
    refine baseConfig_congr hA (fun j => ?_) _ _
    have hcurve : ∀ t : I, curveLoop (L₀ j) (hsys.continuous j) (hsys.periodic j) t =
        (a j).map (S.shrink S.least).continuous t := fun t => by
      show L₀ j ((t : ℝ) * (2 * π)) = _
      simp only [hL₀, loopCurve]
      rw [mul_div_cancel_right₀ _ (by positivity)]
      rcases eq_or_ne t 1 with e | e
      · rw [e]; simp
      · have hlt : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h => e (Subtype.ext h)
        rw [Int.fract_eq_self.2 ⟨t.2.1, hlt⟩, Path.extend_apply _ t.2]
    have e : systemLoop (e₀ j) (hsys.continuous j) (hsys.periodic j) =
        S.shrinkLoop S.least j (a j) := by
      ext1; funext t
      simp only [systemLoop, shrinkLoop, Path.trans_apply, Path.symm_apply]
      split_ifs
      · rfl
      · exact hcurve _
      · rfl
    rw [e]
    exact Path.HomotopicIn.refl fun t => shrinkLoop_mem (fun s => mem_range_self s) t
  obtain ⟨η, hη, hnear⟩ := exists_margin hsys
  obtain ⟨M, hM, hM'⟩ := exists_closedPoly_near (F := fun j (w : ℝ × ℝ) => L₀ j w.2)
    (fun j => (hsys.continuous j).comp continuous_snd) (fun j _ => hsys.periodic j) (half_pos hη)
  obtain ⟨L, hL⟩ : ∃ L : Fin (n + 1) → ℝ → ℂ × ℝ,
      ∀ j, L j = closedPoly M fun k => L₀ j (k / M * (2 * π)) := ⟨_, fun _ => rfl⟩
  obtain ⟨e, h, hr, hcl⟩ := hnear L (fun j => hL j ▸ continuous_closedPoly _)
    (fun j => hL j ▸ closedPoly_add_two_pi _)
    (fun j => hL j ▸ closedPoly_mem _ S.convex_small hM fun k _ => hsys.mem_small j _)
    fun j θ => hL j ▸ (hM' j 0 (left_mem_Icc.2 zero_le_one) θ).trans_lt (half_lt_self hη)
  refine ⟨L, e, h, fun j => hL j ▸ isSegmental_closedPoly hM _, fun j => ?_, hcl.trans hx⟩
  rw [hr j, show range (e₀ j) = range (S.edge S.least j) from rfl, edge, Path.range_segment]
  exact (isSegmental_segment _ _).union (isSegmental_segment _ _)

/-- Disjoint periodic curves keep a distance, uniformly over a compact interval of times. -/
theorem exists_gap {ι : Type*} [Finite ι] {X : Type*} [MetricSpace X] {G : ι → ℝ × ℝ → X}
    {P : ℝ} (hP : 0 < P) (hc : ∀ j, Continuous (G j))
    (hp : ∀ j u, Periodic (fun t => G j (u, t)) P)
    (hd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j k, j ≠ k → ∀ s t, G j (u, s) ≠ G k (u, t)) :
    ∃ δ > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ j k, j ≠ k → ∀ s t, δ ≤ dist (G j (u, s)) (G k (u, t)) := by
  have h : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ j k, j ≠ k →
      ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) P ×ˢ Icc (0 : ℝ) P,
        δ ≤ dist (G j (w.1, w.2.1)) (G k (w.1, w.2.2)) := by
    simp only [eventually_all]
    intro j k hjk
    have := hc j
    have := hc k
    obtain ⟨δ, hδ, hle⟩ := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
      ).exists_forall_le' (f := fun w : ℝ × ℝ × ℝ => dist (G j (w.1, w.2.1)) (G k (w.1, w.2.2)))
      (a := 0) (Continuous.continuousOn (by fun_prop))
      fun w hw => dist_pos.2 (hd w.1 hw.1 j k hjk _ _)
    filter_upwards [nhdsWithin_le_nhds (eventually_le_nhds hδ)] with η hη w hw
    exact hη.trans (hle w hw)
  obtain ⟨δ, hdδ, hδ : 0 < δ⟩ := (h.and self_mem_nhdsWithin).exists
  refine ⟨δ, hδ, fun u hu j k hjk s t => ?_⟩
  obtain ⟨s', hs', es⟩ := (hp j u).exists_mem_Ico₀ hP s
  obtain ⟨t', ht', et⟩ := (hp k u).exists_mem_Ico₀ hP t
  rw [es, et]
  exact hdδ j k hjk (u, s', t') ⟨hu, Ico_subset_Icc_self hs', Ico_subset_Icc_self ht'⟩

/-- **Configurations with link-homotopic closures have classes related by moves.** -/
theorem moves_of_linkHomotopic (hα : ∀ j, IsEscapeArc p j (α j)) {c c' : Config (centres p)}
    (hcc : Knot.LinkHomotopic c.closure c'.closure) :
    Moves α (ConfigClass.mk c) (ConfigClass.mk c') := by
  obtain ⟨S⟩ := exists_star p
  obtain ⟨L, e, h, hLs, hes, hx⟩ := exists_segmental_system S (ConfigClass.mk c)
  obtain ⟨L', e', h', hLs', hes', hx'⟩ := exists_segmental_system S (ConfigClass.mk c')
  rw [← hx, ← hx']
  have hclose : Knot.LinkHomotopic (fun j θ => toSphere (L j θ).1 (L j θ).2)
      fun j θ => toSphere (L' j θ).1 (L' j θ).2 :=
    (((linkHomotopic_closure_system h).symm.trans (Config.linkHomotopic_closure
      (ConfigClass.mk_eq_mk_iff.1 hx))).trans hcc).trans ((Config.linkHomotopic_closure
        (ConfigClass.mk_eq_mk_iff.1 hx')).symm.trans (linkHomotopic_closure_system h'))
  let T : Fin (n + 1) → ℝ → S.small := fun j θ => ⟨L j θ, h.mem_small j θ⟩
  let T' : Fin (n + 1) → ℝ → S.small := fun j θ => ⟨L' j θ, h'.mem_small j θ⟩
  have hT : ∀ (N : Fin (n + 1) → ℝ → ℂ × ℝ) (f : ∀ j, Path (base p j) (N j 0))
      (hN : S.IsSystem N f), Knot.LinkHomotopic (fun j θ => (⟨N j θ, hN.mem_small j θ⟩ : S.small))
        fun j θ => ⟨N j θ, hN.mem_small j θ⟩ := fun N f hN =>
    ⟨fun j w => ⟨N j w.2, hN.mem_small j w.2⟩,
      fun j => ((hN.continuous j).comp continuous_snd).subtype_mk _,
      fun j u t => Subtype.ext (hN.periodic j t), fun _ _ => rfl, fun _ _ => rfl,
      fun u _ j k hjk s t e => (hN.isBased.disjoint j k hjk).ne_of_mem
        (Or.inr (mem_range_self s)) (Or.inr (mem_range_self t)) (congrArg Subtype.val e)⟩
  obtain ⟨F, hFc, hFp, hF0, hF1, hFd⟩ :=
    S.linkHomotopic_small_of_toSphere (L := T) (L' := T') (hT L e h) (hT L' e' h') hclose
  obtain ⟨G, hG⟩ : ∃ G : Fin (n + 1) → ℝ × ℝ → ℂ × ℝ, ∀ j w, G j w = F j w :=
    ⟨_, fun _ _ => rfl⟩
  have hGc : ∀ j, Continuous (G j) := fun j => by
    simp only [funext (hG j)]
    exact continuous_subtype_val.comp (hFc j)
  have hGp : ∀ j u, Periodic (fun t => G j (u, t)) (2 * π) := fun j u t => by simp [hG, hFp]
  obtain ⟨δ, hδ, hgap⟩ := exists_gap Real.two_pi_pos hGc hGp fun u hu j k hjk a b e =>
    hFd u hu j k hjk a b (Subtype.ext (by rwa [hG, hG] at e))
  obtain ⟨η, hη, hm₀⟩ := exists_margin h
  obtain ⟨η', hη', hm₁⟩ := exists_margin h'
  obtain ⟨ε, hε, hε0, hε1, hε2⟩ : ∃ ε > 0, ε < δ / 2 ∧ ε < η ∧ ε < η' :=
    ((((eventually_lt_nhds (half_pos hδ)).and ((eventually_lt_nhds hη).and
      (eventually_lt_nhds hη'))).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists.imp fun ε h => ⟨h.2, h.1⟩
  obtain ⟨M, hM, hM'⟩ := exists_closedPoly_near hGc hGp hε
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ → Fin (n + 1) → ℝ → ℂ × ℝ,
      ∀ u j, Q u j = closedPoly M fun k => G j (u, k / M * (2 * π)) := ⟨_, fun _ _ => rfl⟩
  have hQc : ∀ j, Continuous fun w : ℝ × ℝ => Q w.1 j w.2 := fun j => by
    simp only [hQ]
    exact continuous_closedPoly_family (v := fun u k => G j (u, k / M * (2 * π))) hM fun k =>
      (hGc j).comp (g := G j) (f := fun u => (u, (k : ℝ) / M * (2 * π)))
        (continuous_id.prodMk continuous_const)
  have hQp : ∀ u j, Periodic (Q u j) (2 * π) := fun u j => hQ u j ▸ closedPoly_add_two_pi _
  have hQm : ∀ u j θ, Q u j θ ∈ S.small := fun u j => by
    rw [hQ u j]
    exact closedPoly_mem _ S.convex_small hM fun k _ => by rw [hG]; exact (F j _).2
  have hQd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j θ, dist (Q u j θ) (G j (u, θ)) ≤ ε := fun u hu j θ =>
    hQ u j ▸ hM' j u hu θ
  have hQs : ∀ u j, IsSegmental (range (Q u j)) := fun u j => hQ u j ▸ isSegmental_closedPoly hM _
  obtain ⟨e₀, h₀, hr₀, hc₀⟩ := hm₀ (Q 0) (fun j => (hQc j).comp (Continuous.prodMk_right 0))
    (hQp 0) (hQm 0) fun j θ => by
      rw [show L j θ = G j (0, θ) by rw [hG, hF0]]
      exact (hQd 0 (left_mem_Icc.2 zero_le_one) j θ).trans_lt hε1
  obtain ⟨e₁, h₁, hr₁, hc₁⟩ := hm₁ (Q 1) (fun j => (hQc j).comp (Continuous.prodMk_right 1))
    (hQp 1) (hQm 1) fun j θ => by
      rw [show L' j θ = G j (1, θ) by rw [hG, hF1]]
      exact (hQd 1 (right_mem_Icc.2 zero_le_one) j θ).trans_lt hε2
  rw [← hc₀, ← hc₁]
  refine moves_of_family hα Q hQc hQp hQm hQs (fun u hu j k hjk => disjoint_left.2 ?_) h₀ h₁
    (fun j => hr₀ j ▸ (hes j).union (isSegmental_segment _ _))
    fun j => hr₁ j ▸ (hes' j).union (isSegmental_segment _ _)
  rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
  have h1 := dist_triangle4 (G j (u, s)) (Q u j s) (Q u k t) (G k (u, t))
  rw [ht, dist_self, dist_comm (G j (u, s))] at h1
  have h2 := hQd u hu k t
  rw [ht] at h2
  linarith [hgap u hu j k hjk s t, hQd u hu j s, dist_comm (G j (u, s)) (Q u j s),
    dist_comm (G j (u, s)) (G k (u, t))]

end Star

end LinkHomotopy

end
