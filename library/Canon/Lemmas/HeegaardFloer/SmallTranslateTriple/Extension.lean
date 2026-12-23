/-
Functions of the regions of three families with no jump across the third.
-/
import Canon.Lemmas.FloerAnalysis.BP.Erase
import Canon.Lemmas.FloerAnalysis.HS.TriangleJumps
import Canon.Lemmas.NegativeDefiniteFilling.Lattice.FreeSides

/-!
# Erasing a family without jumps

A function that is locally constant off three families of circles and jumps nowhere across the
third extends over it, and the extension has the jumps of the function across the other two.

## Main results

* `FloerAnalysis.SmallTranslate.exists_extension`: the extension.
* `FloerAnalysis.SmallTranslate.hasJump_extension`: its jumps.
-/

open scoped Manifold Topology Real
open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily Manifold3

noncomputable section

namespace FloerAnalysis.SmallTranslate

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b c : Fin d → Circle → S}

omit [RiemannSurface S] in
/-- The circles of a curve family fill a closed set. -/
theorem isClosed_circleSet [T2Space S] (ha : IsCurveFamily a) : IsClosed (circleSet a) :=
  isClosed_iUnion_of_finite fun k => (isCompact_range (ha.continuous k)).isClosed

/-- **The extension.**  A function locally constant off the three families with no jump across
the third has an extension that is locally constant off the first two. -/
theorem exists_extension (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c)
    {P : S → ℤ} (hP : ∀ y ∈ offTriple a b c, ∀ᶠ w in 𝓝 y, P w = P y)
    (hjump : ∀ k t, c k (Circle.exp t) ∉ circleSet a ∪ circleSet b → HasJump P (c k) t 0) :
    ∃ g : S → ℤ, EqOn g P (offTriple a b c) ∧
      ∀ y ∉ circleSet a ∪ circleSet b, ∀ᶠ w in 𝓝 y, g w = g y := by
  set C' := circleSet a ∪ circleSet b with hC'
  set C := C' ∪ circleSet c with hC
  have hC'c : IsClosed C' := (isClosed_circleSet ha).union (isClosed_circleSet hb)
  have hCc : IsClosed C := hC'c.union (isClosed_circleSet hc)
  have hcomp : ∀ u ∈ Cᶜ, ∀ v ∈ connectedComponentIn Cᶜ u, P v = P u := fun u _ v hv =>
    BP.eq_of_mem_connectedComponentIn hP hv
  have key : ∀ p ∈ C'ᶜ, p ∈ closure Cᶜ ∧ ∃ l, ∀ᶠ q in 𝓝 p, q ∈ Cᶜ → P q = l := by
    intro p hp
    by_cases hpc : p ∈ circleSet c
    · obtain ⟨k, u, rfl⟩ := mem_iUnion.1 hpc
      obtain ⟨t, rfl⟩ := Circle.exp_surjective u
      exact HS.exists_eventually_eq_of_hasJump_zero hCc hcomp hc hC'c subset_union_right
        (union_comm C' (circleSet c)).subset hp (hjump k t hp)
    · have hpC : p ∈ Cᶜ := fun h => h.elim hp hpc
      exact ⟨subset_closure hpC, P p, (hP p hpC).mono fun q hq _ => hq⟩
  obtain ⟨g, hg, hg'⟩ := BP.exists_extend_of_eventually_const hC'c.isOpen_compl
    (compl_subset_compl.2 subset_union_left) (fun p hp => (key p hp).1) P fun p hp => (key p hp).2
  exact ⟨g, hg, hg'⟩

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] in
/-- Next to every angle the others give the points of a circle off a finite set. -/
theorem eventually_notMem_of_finite {γ : Circle → S} (hγ : Function.Injective γ) {F : Set S}
    (hF : F.Finite) (θ : ℝ) : ∀ᶠ t in 𝓝[≠] θ, γ (Circle.exp t) ∉ F := by
  have h : ∀ s : Circle, ∀ᶠ t in 𝓝[≠] θ, Circle.exp t ≠ s := by
    intro s
    rcases eq_or_ne (Circle.exp θ) s with rfl | hne
    · obtain ⟨U, hUo, hθU, hUi⟩ := Circle.isCoveringMap_exp.isLocalHomeomorph.isLocallyInjective θ
      filter_upwards [nhdsWithin_le_nhds (hUo.mem_nhds hθU), self_mem_nhdsWithin] with t ht hne he
      exact hne (hUi ht hθU he)
    · exact nhdsWithin_le_nhds (Circle.exp.continuous.continuousAt.eventually_ne hne)
  filter_upwards [((hF.preimage hγ.injOn).eventually_all (p := fun s t => Circle.exp t ≠ s)).2
    fun s _ => h s] with t ht hm
  exact ht _ hm rfl

/-- **The jumps of the extension** across a family are those of the function. -/
theorem hasJump_extension (ha : IsCurveFamily a) {B C : Set S} (hB : IsClosed B)
    (hC : IsClosed C) (hfin : (circleSet a ∩ C).Finite) {P g : S → ℤ}
    (hg : ∀ y, y ∉ circleSet a → y ∉ B → ∀ᶠ w in 𝓝 y, g w = g y)
    (heq : ∀ y, y ∉ circleSet a → y ∉ B → y ∉ C → g y = P y) {k : Fin d} {n : ℤ}
    (hP : ∀ t, a k (Circle.exp t) ∉ B → a k (Circle.exp t) ∉ C → HasJump P (a k) t n) {θ : ℝ}
    (hθ : a k (Circle.exp θ) ∉ B) : HasJump g (a k) θ n := by
  have hcont : Continuous fun t : ℝ => a k (Circle.exp t) :=
    (ha.continuous k).comp Circle.exp.continuous
  set O : Set S := B ∪ ⋃ j ∈ {j | j ≠ k}, range (a j) with hO
  have hOc : IsClosed O := hB.union ((Set.toFinite _).isClosed_biUnion fun j _ =>
    (isCompact_range (ha.continuous j)).isClosed)
  have hother : ∀ s, a k s ∉ ⋃ j ∈ {j | j ≠ k}, range (a j) := fun s hm => by
    obtain ⟨j, hj, hm⟩ := mem_iUnion₂.1 hm
    exact disjoint_left.1 (ha.disjoint (Ne.symm hj)) (mem_range_self s) hm
  have hnot : ∀ y ∉ O, y ∉ range (a k) → y ∉ circleSet a := fun y hy hyk hm => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hm
    rcases eq_or_ne j k with rfl | hne
    · exact hyk hj
    · exact hy (Or.inr (mem_biUnion hne hj))
  obtain ⟨m, -, hm⟩ := exists_eventually_hasJump (ha.injective k) (ha.contMDiff k)
    (ha.velocity_ne_zero k) (mem_chart_source ℂ (a k (Circle.exp θ))) (f := g) (by
      filter_upwards [hOc.isOpen_compl.mem_nhds fun h => h.elim hθ (hother _)] with y hy hyk
      exact hg y (hnot y hy hyk) fun h => hy (Or.inl h))
  obtain ⟨t, ⟨htj, htB⟩, htC⟩ := (((hm.and (hcont.continuousAt.eventually
    (hB.isOpen_compl.mem_nhds hθ))).filter_mono (nhdsWithin_le_nhds (s := {θ}ᶜ))).and
      (eventually_notMem_of_finite (ha.injective k) hfin θ)).exists
  have htC' : a k (Circle.exp t) ∉ C := fun h => htC ⟨mem_iUnion.2 ⟨k, _, rfl⟩, h⟩
  -- next to that angle the function and its extension agree
  have hUo : IsOpen (O ∪ C)ᶜ := (hOc.union hC).isOpen_compl
  have hU : a k (Circle.exp t) ∈ (O ∪ C)ᶜ :=
    fun h => h.elim (fun h => h.elim htB (hother _)) htC'
  have hside := fun e : ℝ => (tendsto_sidePoint (a k) t).eventually (hUo.mem_nhds hU)
  have hs : ∀ e : ℝ, e ≠ 0 → ∀ᶠ r in 𝓝[>] (0 : ℝ),
      g (sidePoint (a k) t (e * r)) = P (sidePoint (a k) t (e * r)) := by
    intro e he
    have ht0 : Tendsto (fun r : ℝ => e * r) (𝓝[>] 0) (𝓝 0) :=
      (Continuous.tendsto' (by fun_prop) _ _ (mul_zero e)).mono_left nhdsWithin_le_nhds
    filter_upwards [ht0.eventually (hside e),
      eventually_sides_not_mem_range (ha.continuous k) (ha.injective k)
        (ha.velocity_ne_zero k (Circle.exp t)) e he] with r hr hr'
    exact heq _ (hnot _ (fun h => hr (Or.inl h)) hr') (fun h => hr (Or.inl (Or.inl h)))
      fun h => hr (Or.inr h)
  have hjump : HasJump g (a k) t n := by
    filter_upwards [hs 1 one_ne_zero, hs (-1) (by norm_num), hP t htB htC'] with r h₁ h₂ h₃
    rw [one_mul] at h₁
    rw [neg_one_mul] at h₂
    rw [h₁, h₂, h₃]
  rw [htj.1.unique hjump] at hm
  exact hm.self_of_nhds.1

end FloerAnalysis.SmallTranslate

end
