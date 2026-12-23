/-
The edges of the lower circles after a finger.
-/
import Canon.Bridge.Proofs.Sutured.Nice.Finger
import Canon.Bridge.Proofs.Sutured.Nice.StageSystem
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.RisenRegions

/-!
# The edges of the lower circles after a finger

The frame of a fingered system knows the old crossings by their times only.  The tip of the finger
shows that the crossed circle is passed in the old direction, and so are the circles with three
crossings.  So the edge of an old dart is a piece of the old edge, and that of the crossed edge ends
before the middle of the finger.

## Main definitions

* `FurtherProofs.BorderedSlides.KeepsCircle`: the darts of a lower circle keep their places.
* `FurtherProofs.BorderedSlides.EdgeIn`: the open lower edge of a dart lies in a set.

## Main results

* `FurtherProofs.BorderedSlides.exists_keptFrame`,
  `FurtherProofs.BorderedSlides.CrossedThrice.keepsCircle`: such circles.
* `FurtherProofs.BorderedSlides.exists_core_eq_of_onEdge_old`,
  `FurtherProofs.BorderedSlides.exists_core_eq_of_crossed`: the edges of old darts.
* `FurtherProofs.BorderedSlides.EdgeIn.old`, `FurtherProofs.BorderedSlides.EdgeIn.image`: edges
  stay in a set, and in a moved set.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff
open Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem Canon.Floer.Heegaard.Nice
open Canon.Floer.Heegaard.CurveSystem.CurveFrame
open Sutured.Nice (cut_union_tip_subset)

noncomputable section

namespace FurtherProofs.BorderedSlides

/-- A connected set off the frontier of a set that meets the set lies inside it. -/
theorem subset_interior_of_disjoint_frontier {S : Type*} [TopologicalSpace S] {T X : Set S}
    (hT : IsPreconnected T) (h : Disjoint T (frontier X)) (hne : (T ∩ X).Nonempty) :
    T ⊆ interior X := by
  obtain ⟨x, hxT, hxX⟩ := hne
  refine hT.subset_of_closure_inter_subset isOpen_interior
    ⟨x, hxT, self_sdiff_frontier X ▸ ⟨hxX, disjoint_left.1 h hxT⟩⟩
      fun y hy => by_contra fun hyi => ?_
  exact disjoint_left.1 h hy.2 ⟨closure_mono interior_subset hy.1, hyi⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {m k : ℕ} {H H' : CurveSystem S m k}
  {o : Canon.ManifoldOrientation (𝓡 2) S} {c : H.FingerChart o} {G : H.CurveFrame o} {i j : Fin m}
  {u₁ u₂ : ℝ} {v v' : Bool} (FF : c.FingerFrame G H' i j u₁ u₂ v v')

/-- The darts of a lower circle keep their places, in a frame with the old bands. -/
def KeepsCircle (F : H'.CurveFrame o) (l : Fin m) : Prop :=
  ∀ ⦃t σ w d⦄, G.DartAt true l t σ w d → F.DartAt true l t σ w (FF.old d)

omit [T2Space S] in
variable {FF} in
/-- A change of time in the old direction keeps the places. -/
theorem keepsCircle_of_isTimeChange {F : H'.CurveFrame o} (hF : F.band true = G.band true)
    {l : Fin m} {ψ : ℝ → ℝ} (hψ : FF.frame.IsTimeChange F true l ψ true) :
    KeepsCircle FF F l := fun t σ w d hd => by
  have h := hψ.dartAt (FF.insertion_alpha.dartAt hd)
  have hcore : F.core true l t = G.core true l t := congrFun (congrFun hF l) (t, 0)
  obtain ⟨-, n, hn⟩ := F.eq_of_core_eq (h.1.symm.trans ((FF.coe_old d).trans
    (hd.1.trans hcore.symm)))
  have := h.add_int n
  rw [← hn] at this
  simpa using this

/-- **A frame with the old bands** along the lower circles.  The darts of the crossed circle keep
their places. -/
theorem exists_keptFrame (hf : c.IsFingered H') (h1 : c.chart.symm !₂[0, 1] = G.core true j u₂)
    (hv' : ∀ᶠ w in 𝓝[>] 0, G.band true j (u₂, sgn v' * w) ∈ c.chart.source ∧
      c.chart (G.band true j (u₂, sgn v' * w)) 1 < 1) :
    ∃ F : H'.CurveFrame o, F.band true = G.band true ∧ KeepsCircle FF F j := by
  let F : H'.CurveFrame o :=
    { FF.frame with
      band := fun a => bif a then G.band true else FF.frame.band false
      isOrientedBand := fun a l => by
        cases a
        exacts [FF.frame.isOrientedBand false l, G.isOrientedBand true l]
      range_core := fun a l => by
        cases a
        · exact FF.frame.range_core false l
        · exact (G.range_core true l).trans (congrFun hf.alpha_eq l).symm }
  obtain ⟨ψ, ε, hψ⟩ := FF.frame.exists_timeChange F true j
  obtain rfl | rfl : ε = true ∨ ε = false := by cases ε <;> simp
  · exact ⟨F, rfl, keepsCircle_of_isTimeChange (FF := FF) (F := F) (l := j) rfl hψ⟩
  exfalso
  have hu₂ : G.core true j u₂ ∈ c.chart.source := h1 ▸ c.symm_mem_source _
  have hline : ∀ z ∈ c.chart.source, z ∈ H.circleUnion true ↔ c.chart z 1 = (fun _ => 1)
    (c.chart z 0) := c.alpha_iff
  obtain ⟨σ, T, hT, hT0⟩ := G.exists_graphTime c.target_eq continuous_const hline hu₂
  have hside := fun x => hT.eventually_side c.isPositive c.target_eq contDiff_const hline x
  have htend : ∀ t : ℝ, Tendsto (fun w : ℝ => (t, sgn v' * w)) (𝓝[>] 0) (𝓝 (t, (0 : ℝ))) := fun t =>
    tendsto_nhdsWithin_of_tendsto_nhds ((continuous_const.prodMk
      (continuous_const.mul continuous_id)).tendsto' 0 _ (by simp))
  obtain ⟨z, hzt, hz⟩ := FF.exists_mem_tip true
  have hsub := hf.regionSet_subset_tip G.isOpen_complement FF.frame.isOpen_complement hz hzt
  have hD := hψ.dartAt (FF.dartAt_alpha true true true)
  rw [show (false == (true == !v')) = v' by cases v' <;> rfl] at hD
  set s := ψ (FF.timeA true)
  have hnear : ∀ {P : ℝ × ℝ → Prop}, (∀ᶠ q in 𝓝 (0, 0), P q) → ∃ u w : ℝ, 0 < w ∧
      G.band true j (s + u, sgn v' * w) ∈ c.tip ∧ P (u, sgn v' * w) := fun {P} hP => by
    obtain ⟨u, ⟨hu, huP⟩, hpos⟩ := (((tendsto_sgn_mul _).eventually
      (hD.eventually_sideMem.and (hP.curry_nhds.filter_mono nhdsWithin_le_nhds))).and
        (eventually_sgn_mul_pos _)).exists
    obtain ⟨w, ⟨hw, hwP⟩, hw0⟩ := (((hu hpos).and ((tendsto_sgn_mul v').eventually
      (huP.filter_mono nhdsWithin_le_nhds))).and self_mem_nhdsWithin).exists
    exact ⟨_, w, hw0, hsub hw, hwP⟩
  have hband : ∀ t : ℝ, Tendsto (fun q : ℝ × ℝ => (t + q.1, q.2)) (𝓝 (0, 0)) (𝓝 (t, (0 : ℝ))) :=
    fun t => ((continuous_const.add continuous_fst).prodMk continuous_snd).tendsto' _ _ (by simp)
  have hs : G.core true j s ∈ c.chart.source := by
    have hC : IsClosed (c.chart.symm '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4) :=
      ((isCompact_closedBall _ _).image c.continuous_symm).isClosed
    by_contra h
    obtain ⟨u, w, -, h₁, h₂⟩ := hnear ((hband s).eventually
      ((G.continuous_band true j).continuousAt.eventually (hC.isOpen_compl.mem_nhds
        fun ⟨y, _, hy⟩ => h (mem_of_eq_of_mem hy.symm (c.symm_mem_source y)))))
    exact h₂ (cut_union_tip_subset c (.inr h₁))
  obtain ⟨-, x, n, hx⟩ := hT.exists_eq j s hs
  obtain ⟨u, w, hw, ⟨y, ⟨hy, -⟩, hyz⟩, h₃⟩ := hnear ((hband (T x)).eventually (hside x))
  obtain ⟨w', ⟨h₁, -, h₂⟩, hw'⟩ := ((((htend u₂).eventually (hT0 ▸ hside _)).and hv').and
    self_mem_nhdsWithin).exists
  have hw' : (0 : ℝ) < w' := hw'
  have h₁ := h₁.2 (mul_ne_zero (by cases v' <;> simp) hw'.ne')
  have h₃ := h₃.2 (mul_ne_zero (by cases v' <;> simp) hw.ne')
  rw [← G.band_add_int true j _ _ n, show T x + u + n = s + u by rw [hx]; ring, ← hyz,
    c.apply_symm] at h₃
  cases σ <;> cases v' <;> simp at h₁ h₂ h₃ hy <;> nlinarith

/-- A lower circle has three crossings. -/
def CrossedThrice (F : H.CurveFrame o) (l : Fin m) : Prop :=
  ∃ t₁ ∈ F.times true l, ∃ t₂ ∈ F.times true l, ∃ t₃ ∈ F.times true l,
    t₁ < t₂ ∧ t₂ < t₃ ∧ t₃ < t₁ + 1

omit [T2Space S] in
/-- After the finger the crossed circle has three crossings. -/
theorem crossedThrice_of_mem_times {t : ℝ} (ht : t ∈ G.times true j) :
    CrossedThrice FF.frame j := by
  have h := FF.insertion_alpha
  have hnew : ∀ r, FF.timeA r ∈ FF.frame.times true j := fun r =>
    (h.mem_times_iff j _).2 (.inr ⟨rfl, r, 0, by simp⟩)
  set s := t + ⌊u₂ - t⌋
  have hs : ∀ n : ℤ, s + n ∈ G.times true j := fun n =>
    (G.times_add_int n).2 ((G.times_add_int _).2 ht)
  have hs' : s ≤ u₂ ∧ u₂ < s + 1 :=
    ⟨by linarith [Int.floor_le (u₂ - t)], by linarith [Int.lt_floor_add_one (u₂ - t)]⟩
  have hmem : ∀ r, s < FF.timeA r ∧ FF.timeA r < s + 1 := fun r => by
    constructor
    · by_contra! hle
      exact h.free r s (mem_uIcc.2 (.inr ⟨hle, hs'.1⟩)) (by simpa using hs 0)
    · by_contra! hle
      exact h.free r (s + 1) (mem_uIcc.2 (.inl ⟨hs'.2.le, hle⟩)) (by simpa using hs 1)
  have hne : FF.timeA false ≠ FF.timeA true := fun e => by simpa [e] using FF.ordered_alpha
  have hs₀ : s ∈ FF.frame.times true j := (h.mem_times_iff j s).2 (.inl (by simpa using hs 0))
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact ⟨s, hs₀, _, hnew false, _, hnew true, (hmem _).1, hlt, (hmem _).2⟩
  · exact ⟨s, hs₀, _, hnew true, _, hnew false, (hmem _).1, hlt, (hmem _).2⟩

variable {FF} {F : H'.CurveFrame o} (hF : F.band true = G.band true) {l : Fin m}
  (h : KeepsCircle FF F l)

include hF in
/-- **A circle with three crossings** keeps its darts. -/
theorem CrossedThrice.keepsCircle (h3 : CrossedThrice G l) : KeepsCircle FF F l := by
  obtain ⟨t₁, ht₁, t₂, ht₂, t₃, ht₃, h₁₂, h₂₃, h₃₁⟩ := h3
  obtain ⟨ψ, ε, hψ⟩ := FF.frame.exists_timeChange F true l
  obtain rfl | rfl : ε = true ∨ ε = false := by cases ε <;> simp
  · exact keepsCircle_of_isTimeChange hF hψ
  have hint : ∀ t ∈ G.times true l, ∃ n : ℤ, ψ t = t + n := fun t ht => by
    obtain ⟨s, hs⟩ := G.exists_sign true l ht
    have hd := FF.insertion_alpha.dartAt (hs true true)
    exact (F.eq_of_core_eq ((congrFun (congrFun hF l) (t, 0)).trans
      ((FF.coe_old _).symm.trans (hd.1.trans (hψ.core_eq t).symm)))).2
  have hanti : ∀ {x y}, x < y → ψ y < ψ x := fun h => by simpa using hψ.strictMono h
  have hlt : ψ t₁ - ψ t₃ < 1 := by
    by_contra! hle
    obtain ⟨x, ⟨hx₁, hx₂⟩, hx⟩ := intermediate_value_Icc' (h₁₂.trans h₂₃).le
      hψ.continuous.continuousOn (show ψ t₁ - 1 ∈ Icc (ψ t₃) (ψ t₁) from
        ⟨by linarith, by linarith⟩)
    obtain ⟨-, n, rfl⟩ := FF.frame.eq_of_core_eq (show FF.frame.core true l t₁ =
        FF.frame.core true l x by
      have h := F.band_add_int true l (ψ t₁ - 1) 0 1
      rw [Int.cast_one, sub_add_cancel] at h
      rw [← hψ.core_eq, ← hψ.core_eq, hx]
      exact h)
    have h₄ : ((-1 : ℤ) : ℝ) < n := by push_cast; linarith
    have h₅ : (n : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
    rw [Int.cast_lt] at h₄ h₅
    obtain rfl : n = 0 := by omega
    rw [Int.cast_zero, add_zero] at hx
    linarith
  obtain ⟨n₁, h₁⟩ := hint t₁ ht₁
  obtain ⟨n₂, h₂⟩ := hint t₂ ht₂
  obtain ⟨n₃, h₃⟩ := hint t₃ ht₃
  have h₄ := hanti h₁₂
  have h₅ := hanti h₂₃
  have h₆ : n₂ < n₁ := by
    have : (n₂ : ℝ) < n₁ := by linarith
    exact_mod_cast this
  have h₇ : n₃ < n₂ := by
    have : (n₃ : ℝ) < n₂ := by linarith
    exact_mod_cast this
  have h₈ : (n₃ : ℝ) + 2 ≤ n₁ := by exact_mod_cast (by omega : n₃ + 2 ≤ n₁)
  linarith

include hF h in
/-- **The edge of an old dart** is a piece of its old edge, from the crossing of the dart to the
next crossing. -/
theorem exists_core_eq_of_onEdge_old {a : H.Dart} {t : ℝ} {σ w : Bool}
    (ha : G.DartAt true l t σ w a) {l' : Fin m} {s : ℝ} {w' : Bool}
    (hs : FF.frame.OnEdge true l' s w' (FF.old a)) :
    ∃ x, 0 < sgn σ * (x - t) ∧ FF.frame.core true l' s = G.core true l x ∧
      ∀ y, 0 < sgn σ * (y - t) → 0 ≤ sgn σ * (x - y) → G.core true l y ∉ H'.crossings := by
  obtain ⟨ψ, ε, hψ⟩ := FF.frame.exists_timeChange F true l'
  obtain ⟨hx, t', σ', hlt, hfree, hd⟩ := hψ.onEdge hs
  obtain ⟨rfl, rfl, -, n, rfl⟩ := (h ha).rep_eq hd
  have hcore : ∀ y : ℝ, F.core true l' (y + n) = G.core true l' y := fun y =>
    (F.band_add_int true l' y 0 n).trans (congrFun (congrFun hF l') (y, 0))
  refine ⟨ψ s - n, by linarith, ?_, fun y h1 h2 hy => ?_⟩
  · rw [← hcore, sub_add_cancel, hψ.core_eq]
  · rw [← hcore] at hy
    by_cases h3 : 0 < sgn σ' * (ψ s - (y + n))
    · exact hfree _ (by linarith) h3 hy
    · refine hx ?_
      rwa [show ψ s = y + n from mul_left_cancel₀ (a := sgn σ') (by cases σ' <;> simp)
        (by linarith)]

omit l in
/-- **The edge before the finger** ends before the middle of the finger. -/
theorem exists_core_eq_of_crossed (hf : c.IsFingered H')
    (h1 : c.chart.symm !₂[0, 1] = G.core true j u₂)
    (hv' : ∀ᶠ w in 𝓝[>] 0, G.band true j (u₂, sgn v' * w) ∈ c.chart.source ∧
      c.chart (G.band true j (u₂, sgn v' * w)) 1 < 1)
    {a : H.Dart} {t : ℝ} {σ w : Bool} (ha : G.DartAt true j t σ w a)
    (hlt : 0 < sgn σ * (u₂ - t)) {l : Fin m} {s : ℝ} {w' : Bool}
    (hs : FF.frame.OnEdge true l s w' (FF.old a)) :
    ∃ x, 0 < sgn σ * (x - t) ∧ 0 < sgn σ * (u₂ - x) ∧
      FF.frame.core true l s = G.core true j x := by
  obtain ⟨F, hF, h⟩ := exists_keptFrame FF hf h1 hv'
  obtain ⟨x, hx, hxs, hfree⟩ := exists_core_eq_of_onEdge_old hF h ha hs
  refine ⟨x, hx, ?_, hxs⟩
  by_contra! hle
  obtain ⟨σ', T, hT, hT0⟩ := G.exists_graphTime c.target_eq continuous_const
    (show ∀ z ∈ c.chart.source, z ∈ H.circleUnion true ↔ c.chart z 1 = (fun _ => 1) (c.chart z 0)
      from c.alpha_iff) (h1 ▸ c.symm_mem_source _)
  rw [← h1, c.apply_symm, show (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) 0 = 0 from rfl] at hT0
  obtain ⟨r, hr, hru⟩ : ∃ r : ℝ, (r = 1 ∨ r = -1) ∧ 0 < sgn σ * (u₂ - T r) := by
    have h₁ := hT.sgn_mul_sub_pos (show (-1 : ℝ) < 0 by norm_num)
    have h₂ := hT.sgn_mul_sub_pos (show (0 : ℝ) < 1 by norm_num)
    rw [hT0] at h₁ h₂
    by_cases e : σ' = σ
    · exact ⟨-1, .inr rfl, e ▸ h₁⟩
    · refine ⟨1, .inl rfl, ?_⟩
      rw [show σ' = !σ by cases σ <;> cases σ' <;> simp_all, sgn_not] at h₂
      linarith
  refine hfree (T r) ?_ (by linarith) ?_
  · by_contra! ht
    obtain ⟨y, -, rfl⟩ := intermediate_value_uIcc hT.continuous.continuousOn
      (show t ∈ uIcc (T r) (T 0) by
        rw [hT0]
        cases σ <;> simp at hlt ht
        exacts [mem_uIcc.2 (.inr ⟨by linarith, by linarith⟩),
          mem_uIcc.2 (.inl ⟨by linarith, by linarith⟩)])
    have hc := ha.mem_times
    have hs := c.symm_mem_source !₂[y, 1]
    rw [← hT.core_eq] at hs
    linarith [(c.alpha_iff _ hs).1 hc.1, (c.beta_iff _ hs).1 hc.2]
  · rw [hT.core_eq, hf.crossings_eq]
    rcases hr with rfl | rfl
    exacts [.inr (.inl rfl), .inr (.inr rfl)]

section EdgeIn

variable {F : H.CurveFrame o} {K E : Set S} {d : H.Dart}

/-- The open alpha edge of a dart lies in a set. -/
def EdgeIn (F : H.CurveFrame o) (X : Set S) (d : H.Dart) : Prop :=
  ∀ i u v, F.OnEdge true i u v d → F.core true i u ∈ X

/-- **An edge stays in a moved set** if the set moves only away from the start of the edge. -/
theorem EdgeIn.image (hd : EdgeIn F (K \ E) d) {φ : S ≃ₜ S} (hφ : ∀ᶠ z in 𝓝 (d.1 : S), φ z = z)
    (hfr : frontier (φ '' K) ⊆ H.betaUnion ∪ E) : EdgeIn F (φ '' K \ E) d := fun i u v hu => by
  refine ⟨?_, (hd i u v hu).2⟩
  obtain ⟨hut, t, σ, hlt, hfree, hdt⟩ := id hu
  have hcore : Tendsto (fun x => F.core true i (t + x)) (𝓝 0) (𝓝 (d.1 : S)) :=
    ((F.continuous_band true i).comp ((continuous_const.add continuous_id).prodMk
      continuous_const)).tendsto' 0 _ (by simp [hdt.1])
  obtain ⟨x, ⟨⟨-, hxφ⟩, hxu⟩, hpos⟩ := (((tendsto_sgn_mul σ).eventually
    (hdt.eventually_onEdge.and ((hcore.eventually hφ).filter_mono nhdsWithin_le_nhds))).and
      ((tendsto_sgn_mul σ).eventually (p := fun x => sgn σ * x < sgn σ * (u - t))
        (nhdsWithin_le_nhds ((continuous_const.mul continuous_id).continuousAt.eventually_lt
          continuousAt_const (by simpa using hlt))))).and (eventually_sgn_mul_pos σ) |>.exists
  have key : ∀ y ∈ uIcc (t + sgn σ * x) u, F.OnEdge true i y v d := fun y hy => by
    have h : 0 < sgn σ * (y - t) ∧ 0 ≤ sgn σ * (u - y) := by
      rcases mem_uIcc.1 hy with hy | hy <;> cases σ <;> simp at hpos hxu hlt hy ⊢ <;>
        exact ⟨by linarith, by linarith⟩
    refine ⟨?_, t, σ, h.1, fun z h1 h2 => hfree z h1 (by linarith), hdt⟩
    rcases h.2.eq_or_lt with h2 | h2
    · rwa [show y = u from mul_left_cancel₀ (a := sgn σ) (by cases σ <;> simp) (by linarith)]
    · exact hfree y h.1 h2
  have hsub : (fun y => F.core true i y) '' uIcc (t + sgn σ * x) u ⊆ interior (φ '' K) := by
    refine subset_interior_of_disjoint_frontier (isPreconnected_uIcc.image _
      ((F.continuous_band true i).comp (continuous_id.prodMk continuous_const)).continuousOn)
        (disjoint_left.2 ?_)
          ⟨_, ⟨_, left_mem_uIcc, rfl⟩, _, (hd i _ v (key _ left_mem_uIcc)).1, hxφ⟩
    rintro _ ⟨y, hy, rfl⟩ hyf
    rcases hfr hyf with h | h
    · exact (key y hy).1 ((mem_crossings_iff true).2 ⟨F.core_mem_circleUnion true i y, h⟩)
    · exact (hd i y v (key y hy)).2 h
  exact interior_subset (hsub ⟨u, right_mem_uIcc, rfl⟩)

/-- **The edge of an old dart stays in a set** after a finger, if its circle has three crossings. -/
theorem EdgeIn.old (hf : c.IsFingered H') (h1 : c.chart.symm !₂[0, 1] = G.core true j u₂)
    (hv' : ∀ᶠ w in 𝓝[>] 0, G.band true j (u₂, sgn v' * w) ∈ c.chart.source ∧
      c.chart (G.band true j (u₂, sgn v' * w)) 1 < 1)
    (h3 : CrossedThrice G (G.sideOf true d).1) (hd : EdgeIn G K d) :
    EdgeIn FF.frame K (FF.old d) := fun l s w' hs => by
  obtain ⟨F, hF, -⟩ := exists_keptFrame FF hf h1 hv'
  obtain ⟨l₀, t, σ, w, hdt⟩ := G.exists_dartAt true d
  rw [hdt.sideOf_eq] at h3
  obtain ⟨x, hx, hxs, hfree⟩ := exists_core_eq_of_onEdge_old hF (h3.keepsCircle hF) hdt hs
  have hmem : ∀ y, 0 < sgn σ * (y - t) → 0 ≤ sgn σ * (x - y) → y ∉ G.times true l₀ :=
    fun y h1 h2 hy => hfree y h1 h2 (hf.crossings_eq ▸ .inl hy)
  exact hxs ▸ hd l₀ x w ⟨hmem x hx (by simp), t, σ, hx, fun y h1 h2 => hmem y h1 h2.le, hdt⟩

end EdgeIn

end FurtherProofs.BorderedSlides
