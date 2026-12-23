/-
Lifts of split functions off the second of their sets, and the degrees they give.
-/
import Canon.Lemmas.FloerAnalysis.ISO.LocalLift
import Canon.Lemmas.FloerAnalysis.SURG.CircleLabel
import Canon.Lemmas.Topology.CircleDegree
import Mathlib.Topology.ExtendFrom

/-!
# Lifts of split functions off one set

Let a function split along the cuts of a family and a closed set `K`.  It has one coefficient on
every cut, and with that combination of the cut functions it is continuous off `K`.  So the map of
the combination to the circle has a real lift off `K`: its degree along a loop that meets `K` in one
point at most is the jump of the function there, and along the cuts themselves it is zero.

## Main results

* `FurtherProofs.OpenBook.exists_lift_off`: the lift.
* `FurtherProofs.OpenBook.exists_circleMap`: the map to the circle.
* `FurtherProofs.OpenBook.degree_eq_sub`: its degree along a loop off `K`.
* `FurtherProofs.OpenBook.degree_eq_zero_of_range_subset`: its degree along the cuts.
-/

open Set Filter Topology FloerAnalysis FloerAnalysis.Isotopy FloerAnalysis.Surgery
open scoped Real

noncomputable section

namespace FurtherProofs.OpenBook

variable {X : Type*} [TopologicalSpace X] {ι : Type*} [Fintype ι] {F : CutFamily X ι} {K : Set X}
  {φ : X → ℤ} {N : ι → ℤ} {E : X → ℝ} {u : C(X, Circle)} {c : C(Circle, X)}

omit [Fintype ι] in
/-- The complement of the cuts and of a closed set is dense off this set. -/
theorem compl_subset_closure [Finite ι] (hK : IsClosed K) : Kᶜ ⊆ closure (F.union ∪ K)ᶜ := by
  have := Fintype.ofFinite ι
  rw [compl_union, inter_comm]
  exact F.dense_compl_union.open_subset_closure_inter hK.isOpen_compl

/-- **The lift off the second set.**  A function that splits along the cuts and a closed set plus a
combination of the cut functions is continuous off the set. -/
theorem exists_lift_off (hK : IsClosed K) (hφ : IsSplit F.union K φ)
    (hF : ∀ i, F.curve i ⊆ closure (F.curve i \ K)) :
    ∃ (N : ι → ℤ) (E : X → ℝ), ContinuousOn E Kᶜ ∧
      ∀ x ∉ F.union ∪ K, (φ x : ℝ) + F.combo N x = E x := by
  choose U hU hpU f g hf hg hfg using hφ
  choose W n e hW hpW hWU he h using fun p => F.exists_localLift (hU p) (hf p) (hpU p)
  have hsum : ∀ p, ∀ x ∈ W p, x ∉ F.union ∪ K →
      (φ x : ℝ) + F.combo (n p) x = e p x + g p x := fun p x hx hxo => by
    rw [← h p x hx fun hm => hxo (Or.inl hm), hfg p x ⟨hWU p hx, hxo⟩]
    push_cast
    ring
  have hcont : ∀ p, ∀ q ∈ W p, q ∉ K → ContinuousAt (fun x => e p x + g p x) q :=
    fun p q hq hqK => ((he p).continuousAt ((hW p).mem_nhds hq)).add
      (continuous_of_discreteTopology.continuousAt.comp
        ((hg p).continuousAt (((hU p).sdiff hK).mem_nhds ⟨hWU p hq, hqK⟩)))
  have hcoeff : ∀ i p p', ∀ q ∈ F.curve i, q ∉ K → q ∈ W p → q ∈ W p' → n p i = n p' i := by
    intro i p p' q hq hqK hp hp'
    refine sub_eq_zero.1 (F.eq_zero_of_tendsto_combo (n p - n p') hq hK hqK
      ((((hcont p q hp hqK).sub (hcont p' q hp' hqK)).tendsto.mono_left
        nhdsWithin_le_nhds).congr' ?_))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((hW p).mem_nhds hp),
      nhdsWithin_le_nhds ((hW p').mem_nhds hp')] with x hx hxp hxp'
    rw [F.combo_sub, Pi.sub_apply]
    linear_combination hsum p' x hxp' hx - hsum p x hxp hx
  have hone : ∀ i, ∃ N : ℤ, ∀ p ∈ F.curve i, n p i = N := by
    intro i
    obtain ⟨p₀, hp₀⟩ := (F.isConnected i).nonempty
    refine ⟨n p₀ i, fun p hp => (F.isConnected i).isPreconnected.constant (f := fun q => n q i)
      (fun q hq => ?_) hp hp₀⟩
    refine (continuousWithinAt_const (b := n q i)).congr_of_eventuallyEq ?_ rfl
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((hW q).mem_nhds (hpW q))] with y hy hyW
    obtain ⟨z, ⟨hzy, hzq⟩, hzi, hzK⟩ :=
      mem_closure_iff.1 (hF i hy) _ ((hW y).inter (hW q)) ⟨hpW y, hyW⟩
    exact hcoeff i y q z hzi hzK hzy hzq
  choose N hN using hone
  have hlim : ∀ p ∉ K, Tendsto (fun x => (φ x : ℝ) + F.combo N x) (𝓝[(F.union ∪ K)ᶜ] p)
      (𝓝 (e p p + g p p + F.combo (N - n p) p)) := by
    intro p hp
    have hc : ContinuousAt (fun x => e p x + g p x + F.combo (N - n p) x) p :=
      (hcont p p (hpW p) hp).add (F.continuousAt_combo _ fun i hi => by simp [hN i p hi])
    refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((hW p).mem_nhds (hpW p))] with x hx hxW
    rw [← hsum p x hxW hx, F.combo_sub]
    ring
  refine ⟨N, extendFrom (F.union ∪ K)ᶜ fun x => (φ x : ℝ) + F.combo N x,
    continuousOn_extendFrom (compl_subset_closure hK) fun p hp => ⟨_, hlim p hp⟩, fun x hx => ?_⟩
  have hxK : x ∉ K := fun hm => hx (Or.inr hm)
  rw [extendFrom_eq (compl_subset_closure hK hxK) (hlim x hxK), ← hsum x x (hpW x) hx, F.combo_sub]
  ring

variable (F N) in
/-- The combination of the cut functions in turns, as a map to the circle. -/
theorem exists_circleMap : ∃ u : C(X, Circle), ∀ x, u x = Circle.exp (2 * π * F.combo N x) :=
  ⟨⟨_, AddCircle.continuous_toCircle.comp (F.continuous_coe_combo N)⟩, fun x => by
    simp [AddCircle.toCircle_apply_mk]⟩

/-- Off the second set the lift gives the map to the circle. -/
theorem exp_eq_of_notMem (hK : IsClosed K) (hE : ContinuousOn E Kᶜ)
    (h : ∀ x ∉ F.union ∪ K, (φ x : ℝ) + F.combo N x = E x)
    (hu : ∀ x, u x = Circle.exp (2 * π * F.combo N x)) {x : X} (hx : x ∉ K) :
    Circle.exp (2 * π * E x) = u x := by
  have : (𝓝[(F.union ∪ K)ᶜ] x).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (compl_subset_closure hK hx)
  have hc : ContinuousAt (fun y => Circle.exp (2 * π * E y)) x :=
    Circle.exp.continuous.continuousAt.comp
      (continuousAt_const.mul (hE.continuousAt (hK.isOpen_compl.mem_nhds hx)))
  refine tendsto_nhds_unique (l := 𝓝[(F.union ∪ K)ᶜ] x)
    (hc.tendsto.mono_left nhdsWithin_le_nhds)
    ((u.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [hu, ← h y hy, mul_add, Circle.exp_add, mul_comm (2 * π) (φ y : ℝ),
    Circle.exp_int_mul_two_pi, one_mul]

/-- **The degree along a loop** that meets the second set in its first point at most is the
difference of the values of the function next to this point. -/
theorem degree_eq_sub (hK : IsClosed K) (hE : ContinuousOn E Kᶜ)
    (h : ∀ x ∉ F.union ∪ K, (φ x : ℝ) + F.combo N x = E x)
    (hu : ∀ x, u x = Circle.exp (2 * π * F.combo N x))
    (hc : ∀ θ ∈ Ioo 0 (2 * π), c (Circle.exp θ) ∉ K) (h1 : c 1 ∉ F.union) {p m : ℤ}
    (hp : ∀ᶠ θ in 𝓝[>] (0 : ℝ), φ (c (Circle.exp θ)) = p)
    (hm : ∀ᶠ θ in 𝓝[<] (0 : ℝ), φ (c (Circle.exp θ)) = m) :
    Circle.degree (u.comp c) = m - p := by
  obtain ⟨H, hH, hHu⟩ := exists_isCircleLift u c.continuous
  have hcc : Continuous fun θ => c (Circle.exp θ) := c.continuous.comp Circle.exp.continuous
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hcc.continuousAt.eventually_mem
      (F.isClosed_union.isOpen_compl.mem_nhds (x := c (Circle.exp 0)) (by simpa using h1)))
  have hδ' : 0 < min δ π := lt_min hδ Real.pi_pos
  have hmem : ∀ θ ∈ Ioo (-min δ π) (min δ π), c (Circle.exp θ) ∉ F.union := fun θ hθ =>
    hball θ (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
      exact (abs_lt.2 hθ).trans_le (min_le_left _ _))
  obtain ⟨θ₁, hθ₁p, h₁, h₁'⟩ := (hp.and (Ioo_mem_nhdsGT hδ')).exists
  obtain ⟨θ₂, hθ₂m, h₂, h₂'⟩ := (hm.and (Ioo_mem_nhdsLT (neg_lt_zero.2 hδ'))).exists
  have hπ : min δ π ≤ π := min_le_right _ _
  have hpi := Real.pi_pos
  -- near the first point the combination is the lift
  have near := sub_eq_sub_of_exp_eq (s := Ioo (-min δ π) (min δ π))
    (P := fun θ => 2 * π * F.combo N (c (Circle.exp θ))) (Q := H) isPreconnected_Ioo
    (fun θ hθ => (continuousAt_const.mul ((F.continuousAt_combo_of_notMem N (hmem θ hθ)).comp
      (f := fun θ => c (Circle.exp θ)) hcc.continuousAt)).continuousWithinAt)
    hH.continuousOn (fun θ _ => by rw [hHu, hu]) (a := θ₂) (b := θ₁)
    ⟨h₂, by linarith⟩ ⟨by linarith, h₁'⟩
  -- on the rest of the loop it is the lift off the second set
  have far := sub_eq_sub_of_exp_eq (s := Ioo 0 (2 * π))
    (P := fun θ => 2 * π * E (c (Circle.exp θ))) (Q := H) isPreconnected_Ioo
    (fun θ hθ => (continuousAt_const.mul ((hE.continuousAt
      (hK.isOpen_compl.mem_nhds (hc θ hθ))).comp
      (f := fun θ => c (Circle.exp θ)) hcc.continuousAt)).continuousWithinAt)
    hH.continuousOn (fun θ hθ => by rw [hHu, exp_eq_of_notMem hK hE h hu (hc θ hθ)])
    (a := θ₁) (b := θ₂ + 2 * π) ⟨h₁, by linarith⟩ ⟨by linarith, by linarith⟩
  rw [Circle.exp_add_two_pi] at far
  have e₁ := h (c (Circle.exp θ₁)) fun hx => hx.elim (hmem θ₁ ⟨by linarith, h₁'⟩)
    (hc θ₁ ⟨h₁, by linarith⟩)
  have e₂ := h (c (Circle.exp θ₂)) fun hx => hx.elim (hmem θ₂ ⟨h₂, by linarith⟩) (by
    rw [← Circle.exp_add_two_pi]
    exact hc _ ⟨by linarith, by linarith⟩)
  rw [hθ₁p] at e₁
  rw [hθ₂m] at e₂
  rw [← e₁, ← e₂] at far
  refine Circle.degree_eq_of_lift hH hHu (t := θ₂) ?_
  push_cast
  linarith

/-- A cut function is continuous along its cut. -/
theorem continuousOn_cut {C : Set X} {f : X → ℝ} (h : IsCutFunction C f) : ContinuousOn f C := by
  intro p hp
  obtain ⟨U, Up, Um, g, hU, hpU, -, -, -, -, -, -, hun, -, -, hg, -, hgm⟩ :=
    h.sides p hp univ univ_mem
  have hoff : ∀ x ∈ U ∩ C, g x = f x := fun x hx =>
    hgm x ⟨hx.1, fun hm => (hun.subset (Or.inl hm)).2 hx.2⟩
  refine ((hg.continuousAt (hU.mem_nhds hpU)).continuousWithinAt (s := C)).congr_of_eventuallyEq ?_
    (hoff p ⟨hpU, hp⟩).symm
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hU.mem_nhds hpU)] with x hx hxU
  exact (hoff x ⟨hxU, hx⟩).symm

/-- **Along the cuts the degree is zero.** -/
theorem degree_eq_zero_of_range_subset (hu : ∀ x, u x = Circle.exp (2 * π * F.combo N x)) {i : ι}
    (hc : range c ⊆ F.curve i) : Circle.degree (u.comp c) = 0 := by
  have hcont : ContinuousOn (F.combo N) (F.curve i) := continuousOn_finsetSum _ fun j _ => by
    refine continuousOn_const.mul ?_
    rcases eq_or_ne j i with rfl | hj
    · exact continuousOn_cut (F.isCut j)
    · exact (F.isCut j).continuousOn.mono fun x hx hxj => hj (F.eq_of_mem hxj hx)
  refine Circle.degree_eq_of_lift (F := fun θ => 2 * π * F.combo N (c (Circle.exp θ))) (t := 0)
    (continuous_const.mul (hcont.comp_continuous (c.continuous.comp Circle.exp.continuous)
      fun θ => hc (mem_range_self _))) (fun θ => (hu _).symm) ?_
  rw [Circle.exp_add_two_pi]
  simp

end FurtherProofs.OpenBook

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
