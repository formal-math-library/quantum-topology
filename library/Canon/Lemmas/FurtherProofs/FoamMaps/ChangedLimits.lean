/-
Marked connections on cobordisms with isomorphic limits.
-/
import Canon.Lemmas.GaugeAnalysis.WebNondegenerateClasses
import Canon.Lemmas.GaugeAnalysis.TwistedOrientedPoint.Sections
import Canon.Lemmas.GaugeAnalysis.WebProductCylinder.Paths
import Canon.Lemmas.FurtherProofs.FoamMaps.MorePieces
import Canon.Lemmas.FurtherProofs.FoamMaps.TurnedFrames
import Canon.Lemmas.FurtherProofs.Orbifold.Official.LiftPullBack

/-!
# Changes of limits

A marked connection on a cobordism with cylindrical ends tends to critical connections.  Each of
these may be replaced by an isomorphic one, if the connection is replaced by an isomorphic one.

## Main results

* `FurtherProofs.FoamMaps.isExpSmall_conj`: small paths in other frames.
* `InstantonWeb.CylinderCobordism.exists_isIso_right`,
  `InstantonWeb.CylinderCobordism.exists_isIso_left`: the limits at the two ends.
-/

open scoped Manifold ContDiff Topology
open Set InstantonWeb GaugeAnalysis GaugeAnalysis.BifoldConnection FurtherProofs.Orbifold.Official
open GaugeAnalysis.TwistedOrientation (HasBounds bounds_conj)
open GaugeAnalysis.WebProductCylinder (IsSmoothPath)
open FarTopology.Excision.FrameHolonomy (mul_star_of_isRotation)

noncomputable section

namespace FurtherProofs.FoamMaps

section Part

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {P Q V : BifoldBundle A}
  {R R' R'' : Set M} {K : Set (A.Index × Set (Coord n))}

/-- The lift given by some pieces of the lift `L`, for a bundle with the same frames there. -/
private def part (L : SpinLift P R) (hK : K ⊆ L.pieces)
    (hR : ∀ m, m ∈ R' ↔ ∃ p ∈ K, ∃ x ∈ p.2, A.chart p.1 x = m)
    (hQ : ∀ p ∈ K, ∀ q ∈ K, ∀ x ∈ p.2, ∀ y ∈ q.2, A.chart p.1 x = A.chart q.1 y →
      Q.transition p.1 q.1 x y = P.transition p.1 q.1 x y) : SpinLift Q R' where
  pieces := K
  isOpen_piece p hp := ⟨(L.isOpen_piece p (hK hp)).1, fun x hx =>
    ⟨((L.isOpen_piece p (hK hp)).2 x hx).1, (hR _).2 ⟨p, hp, x, hx, rfl⟩⟩⟩
  exists_piece m hm := (hR m).1 hm
  lift := L.lift
  liftsRotation p hp q hq x hx y hy e :=
    hQ p hp q hq x hx y hy e ▸ L.liftsRotation p (hK hp) q (hK hq) x hx y hy e
  lift_comp p hp q hq o ho := L.lift_comp p (hK hp) q (hK hq) o (hK ho)
  continuousOn_lift p hp q hq := L.continuousOn_lift p (hK hp) q (hK hq)

/-- Isomorphisms which extend to a lift extend to its parts. -/
private theorem isCompatible_part {L : SpinLift P R} (hK : K ⊆ L.pieces)
    (hR : ∀ m, m ∈ R' ↔ ∃ p ∈ K, ∃ x ∈ p.2, A.chart p.1 x = m)
    (hQ : ∀ p ∈ K, ∀ q ∈ K, ∀ x ∈ p.2, ∀ y ∈ q.2, A.chart p.1 x = A.chart q.1 y →
      Q.transition p.1 q.1 x y = P.transition p.1 q.1 x y) {L' : SpinLift V R''}
    {τ τ' : FrameZeroForm A} (h : L.IsCompatible L' R τ)
    (hτ : ∀ p ∈ K, ∀ x ∈ p.2, τ' p.1 x = τ p.1 x) :
    (part L hK hR hQ).IsCompatible L' R' τ' := by
  obtain ⟨u, hu1, hu2, hu3⟩ := h
  have hm {p} (hp : p ∈ K) {x} (hx : x ∈ p.2) : A.chart p.1 x ∈ R :=
    ((L.isOpen_piece p (hK hp)).2 x hx).2
  exact ⟨u, fun p hp q hq x hx y hy e _ => hτ p hp x hx ▸ hu1 p (hK hp) q hq x hx y hy e (hm hp hx),
    fun p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy' e e' e'' _ => hu2 p (hK hp) p' (hK hp') q hq
      q' hq' x hx x' hx' y hy y' hy' e e' e'' (hm hp hx), fun p hp q hq N ψ hψ =>
        (hu3 p (hK hp) q hq N ψ hψ).mono fun r hr => ⟨hr.1, hr.2.1, hm hp hr.1.2⟩⟩

end Part

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w S' U' w' : Set M} {A₃ : BifoldAtlas 3 I M S} {A₃' : BifoldAtlas 3 I M S'}

/-- A path which tends exponentially to zero does so after rotations which are constant in time. -/
theorem isExpSmall_conj {T T₁ : Set ℝ} (hT : IsOpen T) (hT₁ : IsClosed T₁) (h : T₁ ⊆ T)
    {u v : ℝ → FramePair A₃} {σ : FrameZeroForm A₃} (hσ : ∀ i, ContDiffOn ℝ ∞ (σ i) (A₃.domain i))
    (hu : IsSmoothPath T u) (hs : IsExpSmall T₁ u) (hv : ∀ t ∈ T, ∀ i, ∀ x ∈ A₃.domain i,
      (v t).1 i x = σ i x * (u t).1 i x * star (σ i x) ∧
        ∀ μ, (v t).2 i x μ = σ i x * (u t).2 i x μ * star (σ i x)) : IsExpSmall T₁ v := by
  obtain ⟨f, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, ℝ) (n := (⊤ : ℕ∞))
    hT.isClosed_compl hT₁ (disjoint_compl_left_iff_subset.2 h)
  have hf : ContDiff ℝ ∞ f := f.contMDiff.contDiff
  obtain ⟨δ, hδ, hs⟩ := hs
  have key {i : A₃.Index} {F G : ℝ × Coord 3 → End3} (hF : ContDiffOn ℝ ∞ F (T ×ˢ A₃.domain i))
      (hG : ∀ t ∈ T, ∀ x ∈ A₃.domain i, G (t, x) = σ i x * F (t, x) * star (σ i x))
      (hb : ∀ C : Set (Coord 3), IsCompact C → C ⊆ A₃.domain i → ∀ k : ℕ, ∃ c : ℝ, ∀ t ∈ T₁,
        ∀ x ∈ C, ‖iteratedFDeriv ℝ k F (t, x)‖ ≤ c * Real.exp (-δ * |t|)) :
      HasBounds (A₃.domain i) T₁ (fun t => Real.exp (-δ * |t|)) G := by
    have hD := A₃.isOpen_domain i
    have h2 : ContDiffOn ℝ ∞ (fun p => f p.1 • F p) (univ ×ˢ A₃.domain i) := by
      rintro ⟨t, x⟩ ⟨-, hx⟩
      by_cases ht : t ∈ T
      · exact ((hf.comp contDiff_fst).contDiffAt.smul
          (hF.contDiffAt ((hT.prod hD).mem_nhds ⟨ht, hx⟩))).contDiffWithinAt
      · refine ContDiffAt.contDiffWithinAt
          ((contDiffAt_const (c := (0 : End3))).congr_of_eventuallyEq ?_)
        filter_upwards [continuousAt_fst.eventually (mem_nhdsSet_iff_forall.1 h0 t ht)] with p hp
        rw [hp]
        exact zero_smul ℝ (F p)
    have h3 (t) (ht : t ∈ T₁) (x) (hx : x ∈ A₃.domain i) : ∀ᶠ p in 𝓝 (t, x), f p.1 • F p = F p ∧
        G p = σ i p.2 * (f p.1 • F p) * star (σ i p.2) := by
      filter_upwards [continuousAt_fst.eventually (mem_nhdsSet_iff_forall.1 h1 t ht),
        (hT.prod hD).mem_nhds ⟨h ht, hx⟩] with p hp hp'
      rw [hp, one_smul]
      exact ⟨rfl, hG _ hp'.1 _ hp'.2⟩
    have h4 : HasBounds (A₃.domain i) T₁ (fun t => Real.exp (-δ * |t|)) fun p => f p.1 • F p :=
      fun C hC hCD k => by
        obtain ⟨c, hc⟩ := hb C hC hCD k
        refine ⟨max c 0, le_max_right _ _, fun t ht x hx => ?_⟩
        have e : (fun p => f p.1 • F p) =ᶠ[𝓝 (t, x)] F := (h3 t ht x (hCD hx)).mono fun p hp => hp.1
        rw [(e.iteratedFDeriv ℝ k).eq_of_nhds]
        exact (hc t ht x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.exp_pos _).le)
    intro C hC hCD k
    obtain ⟨c, hc, h5⟩ := (bounds_conj hD (hσ i) h2).2 T₁ (-δ) h4 C hC hCD k
    refine ⟨c, hc, fun t ht x hx => ?_⟩
    have e : G =ᶠ[𝓝 (t, x)] fun p => σ i p.2 * (f p.1 • F p) * star (σ i p.2) :=
      (h3 t ht x (hCD hx)).mono fun p hp => hp.2
    rw [(e.iteratedFDeriv ℝ k).eq_of_nhds]
    exact h5 t ht x hx
  refine ⟨δ, hδ, fun i C hC hCD k => ?_⟩
  obtain ⟨c, hc, h5⟩ := key (G := fun p => (v p.1).1 i p.2) (hu i).1
    (fun t ht x hx => (hv t ht i x hx).1)
    (fun C hC hCD k => (hs i C hC hCD k).imp fun c hc t ht x hx => (hc t ht x hx).1) C hC hCD k
  choose c' hc' h6 using fun μ => key (G := fun p => (v p.1).2 i p.2 μ) ((hu i).2 μ)
    (fun t ht x hx => (hv t ht i x hx).2 μ)
    (fun C hC hCD k => (hs i C hC hCD k).imp fun c hc t ht x hx => (hc t ht x hx).2 μ) C hC hCD k
  refine ⟨c + ∑ μ, c' μ, fun t ht x hx => ⟨(h5 t ht x hx).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (Finset.sum_nonneg fun μ _ => hc' μ)) (Real.exp_pos _).le), fun μ =>
      (h6 μ t ht x hx).trans (mul_le_mul_of_nonneg_right ((Finset.single_le_sum
        (fun μ _ => hc' μ) (Finset.mem_univ μ)).trans (le_add_of_nonneg_left hc))
          (Real.exp_pos _).le)⟩⟩

variable {S₄ U₄ w₄ : Set (ℝ × M)} {A : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod I) (ℝ × M) S₄}
  {g : BifoldMetric A} {g₃ : BifoldMetric A₃} {g₃' : BifoldMetric A₃'} {T T' T₁ T₁' : Set ℝ}

/-- **The limit at one end** of a cobordism may be replaced by an isomorphic one. -/
private theorem exists_isIso_end (e : ProductEnd g g₃ T) (e' : ProductEnd g g₃' T') (hT : IsOpen T)
    (hT₀ : T.Nonempty) (hd : Disjoint T T') (hT₁ : IsClosed T₁) (hT₁' : T₁ ⊆ T)
    {c : MarkedConnection A U₄ w₄} {α β : MarkedConnection A₃ U w} {α' : MarkedConnection A₃' U' w'}
    (h : e.IsAsymptotic c α T₁) (h' : e'.IsAsymptotic c α' T₁') {σ : FrameZeroForm A₃}
    (hσ : α.IsIso β σ) (hβ : β.IsReduced) :
    ∃ c' τ, c.IsIso c' τ ∧ e.IsAsymptotic c' β T₁ ∧ e'.IsAsymptotic c' α' T₁' := by
  classical
  have hP := e.isPiece hT
  obtain ⟨t, ht⟩ := hT₀
  have hσ' {i j} (hij : e.index i = e.index j) : EqOn (σ i) (σ j) (A₃.domain i) := by
    have h1 := hP.isCopy ht hij
    refine eqOn_of_isFree (T := A₃.axes i) (A₃.isOpen_domain i) (hσ.1.1 i).continuousOn
      (h1.domain_eq ▸ (hσ.1.1 j).continuousOn) fun x hx hf => ?_
    have hx' : A₃.IsRegularPoint i x := ⟨hx, hf⟩
    have h2 := hσ.1.2.2 i j x x hx' (h1.isRegularPoint hx') (h1.eqOn_chart hx)
    rwa [hβ.transition_eq_one h1 hx', ← h.1 i j x x hx' (h1.isRegularPoint hx') (h1.eqOn_chart hx) t
      ht, ← hij, c.bundle.transition_self _ _ (hP.isRegularPoint_iff.2 ⟨ht, hx'⟩), one_mul,
      mul_one] at h2
  -- the rotations of the frames
  let far (j : A.Index) : Prop := ∃ i, e.index i = j ∧ (A₃.domain i).Nonempty
  let τ : FrameZeroForm A := fun j z => if hj : far j then σ hj.choose (spacePart z) else 1
  have hτ (i) (z) (hz : z ∈ A.domain (e.index i)) : τ (e.index i) z = σ i (spacePart z) := by
    have hz' : spacePart z ∈ A₃.domain i := ((e.domain_index i).le hz).2
    have hj : far (e.index i) := ⟨i, rfl, _, hz'⟩
    simp only [τ, dif_pos hj]
    exact (hσ' hj.choose_spec.1.symm hz').symm
  have hτ₀ {j} (hj : ¬ far j) : τ j = fun _ => 1 := funext fun z => dif_neg hj
  have hs (j) : ContDiffOn ℝ ∞ (τ j) (A.domain j) := by
    by_cases hj : far j
    · obtain ⟨i, rfl, -⟩ := hj
      exact ((hσ.1.1 i).comp (contDiff_snd.comp timeEquiv.symm.contDiff).contDiffOn fun z hz =>
        ((e.domain_index i).le hz).2).congr (hτ i)
    · rw [hτ₀ hj]
      exact contDiffOn_const
  have hr (j) (z) (hz : z ∈ A.domain j) : IsRotation (τ j z) := by
    by_cases hj : far j
    · obtain ⟨i, rfl, -⟩ := hj
      rw [hτ i z hz]
      exact hσ.1.2.1 i _ ((e.domain_index i).le hz).2
    · rw [hτ₀ hj]
      exact FlatModel.isRotation_one
  obtain ⟨⟨Q, B, hB, L, hL⟩, hQ, hc⟩ := exists_isIso_carried c (c.bundle.isBundleIso_turn hs hr)
  replace hQ (i j x y) : Q.transition i j x y =
      τ j y * c.bundle.transition i j x y * star (τ i x) := by
    rw [show Q = _ from hQ, BifoldBundle.turn]
  have hQβ : IsPullBack Q β.bundle T e.index := fun i j x y hx hy e₀ t ht => by
    rw [hQ, hτ i _ (hP.timeCons_mem ht hx.1), hτ j _ (hP.timeCons_mem ht hy.1),
      h.1 i j x y hx hy e₀ t ht]
    show σ j y * α.bundle.transition i j x y * star (σ i x) = _
    rw [← hσ.1.2.2 i j x y hx hy e₀, mul_assoc, mul_star_of_isRotation (hσ.1.2.1 i x hx.1), mul_one]
  -- the lift on the end
  obtain ⟨Le, hLe₀, hLe⟩ := hP.exists_isLiftPullBack hQβ ⟨t, ht⟩ (l := β.spin)
    fun p hp q hq e₁ e₂ x hx => hβ.lift_eq_one hp hq (hP.isCopy ht e₁) e₂ hx
  have hK : pullPiece T e.index '' α.spin.pieces ⊆ c.spin.pieces := by
    rintro _ ⟨p, hp, rfl⟩
    exact h.2.1 p hp
  have hR (m) : m ∈ id '' (T ×ˢ (U \ (S ∪ w))) ↔
      ∃ p ∈ pullPiece T e.index '' α.spin.pieces, ∃ z ∈ p.2, A.chart p.1 z = m := by
    rw [image_id]
    refine ⟨fun hm => ?_, ?_⟩
    · obtain ⟨p, hp, x, hx, hxm⟩ := α.spin.exists_piece m.2 hm.2
      exact ⟨_, ⟨p, hp, rfl⟩, timeCons m.1 x, ⟨hm.1, hx⟩, (e.chart_index p.1 m.1 hm.1 x
        ((α.spin.isOpen_piece p hp).2 x hx).1.1).trans (Prod.ext rfl hxm)⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, z, hz, rfl⟩
      have h1 := (α.spin.isOpen_piece p hp).2 _ hz.2
      have h2 : A.chart (e.index p.1) z = (z 0, A₃.chart p.1 (spacePart z)) := by
        rw [← e.chart_index p.1 (z 0) hz.1 _ h1.1.1]
        exact congrArg _ (timeEquiv.apply_symm_apply z).symm
      exact h2 ▸ ⟨hz.1, h1.2⟩
  have hR' : id '' (T ×ˢ (U \ (S ∪ w))) ⊆ U₄ \ (S₄ ∪ w₄) := fun m hm => by
    obtain ⟨p, hp, z, hz, rfl⟩ := (hR m).1 hm
    exact ((c.spin.isOpen_piece p (hK hp)).2 z hz).2
  have h1 : Le.IsCompatible L (id '' (T ×ˢ (U \ (S ∪ w)))) fun _ _ => 1 :=
    isCompatible_unique hc.1 (hP.isCompatible_pullBack ⟨t, ht⟩ hQβ
      (L := part c.spin (Q := c.bundle) hK hR fun _ _ _ _ _ _ _ _ _ => rfl) (l := α.spin)
        ⟨fun p hp => ⟨p, hp, rfl⟩, h.2.2.1⟩ rfl hLe hLe₀ hτ hσ.2.2)
          (isCompatible_part hK hR _ hc.2.2 fun _ _ _ _ => rfl)
  obtain ⟨L₁, hL₁, hL₁e, -⟩ := SpinLift.exists_union hR' h1
  -- the lift elsewhere
  let K₀ : Set (A.Index × Set (Coord 4)) := {p ∈ c.spin.pieces | ¬ far p.1}
  have hQ₀ {i j} (hi : ¬ far i) (hj : ¬ far j) (x y) :
      Q.transition i j x y = c.bundle.transition i j x y := by
    rw [hQ, hτ₀ hi, hτ₀ hj, one_mul, star_one, mul_one]
  let L₀ : SpinLift Q {m | ∃ p ∈ K₀, ∃ x ∈ p.2, A.chart p.1 x = m} :=
    part c.spin (sep_subset _ _) (fun _ => Iff.rfl) fun p hp q hq x _ y _ _ => hQ₀ hp.2 hq.2 x y
  have h2 : L₀.IsCompatible L {m | ∃ p ∈ K₀, ∃ x ∈ p.2, A.chart p.1 x = m} fun _ _ => 1 :=
    isCompatible_part _ _ _ hc.2.2 fun p hp x _ => (congrFun (hτ₀ hp.2) x).symm
  have hR₀ : {m | ∃ p ∈ K₀, ∃ x ∈ p.2, A.chart p.1 x = m} ⊆ U₄ \ (S₄ ∪ w₄) := by
    rintro _ ⟨p, hp, x, hx, rfl⟩
    exact ((c.spin.isOpen_piece p hp.1).2 x hx).2
  have hL₁' := isCompatible_symm (isBundleIso_refl Q) hL₁
  simp only [star_one] at hL₁'
  have h3 := isCompatible_trans (isBundleIso_refl Q) hR₀ h2 (isCompatible_mono hR₀ hL₁')
  simp only [mul_one] at h3
  obtain ⟨L₂, hL₂, hL₂₀, hL₂₁⟩ := SpinLift.exists_union hR₀ h3
  have hL₂' := isCompatible_symm (isBundleIso_refl Q)
    (isCompatible_trans (isBundleIso_refl Q) Subset.rfl hL₂ hL₁)
  simp only [star_one] at hL₂'
  -- the connection on the end
  have hb (t) (ht : t ∈ T) (i) (x) (hx : x ∈ A₃.domain i) :
      B (e.index i) (timeCons t x) 0 - 0 =
          σ i x * (c.form (e.index i) (timeCons t x) 0 - 0) * star (σ i x) ∧
        ∀ μ : Fin 3, B (e.index i) (timeCons t x) μ.succ - β.form i x μ = σ i x *
          (c.form (e.index i) (timeCons t x) μ.succ - α.form i x μ) * star (σ i x) := by
    have hz := hP.timeCons_mem ht hx
    have h4 : τ (e.index i) =ᶠ[𝓝 (timeCons t x)] fun z => σ i (spacePart z) :=
      Filter.eventuallyEq_of_mem ((A.isOpen_domain _).mem_nhds hz) (hτ i)
    have h5 := pderiv_comp_spacePart (((hσ.1.1 i).contDiffAt
      ((A₃.isOpen_domain i).mem_nhds hx)).differentiableAt (by simp)) t
    have h6 (μ) : B (e.index i) (timeCons t x) μ * σ i x = σ i x * c.form (e.index i)
        (timeCons t x) μ - pderiv μ (fun z => σ i (spacePart z)) (timeCons t x) := by
      have := hc.2.1 (e.index i) _ hz μ
      rwa [hτ i _ hz, pderiv, h4.fderiv_eq] at this
    have h7 {a b : End3} (h : b * σ i x = σ i x * a) : b = σ i x * a * star (σ i x) := by
      rw [← h, mul_assoc, mul_star_of_isRotation (hσ.1.2.1 i x hx), mul_one]
    refine ⟨h7 ?_, fun μ => h7 ?_⟩
    · rw [sub_zero, sub_zero, h6, h5.1, sub_zero]
    · rw [sub_mul, h6, h5.2, hσ.2.1 i x hx, mul_sub, sub_sub_sub_cancel_right]
  have hd' (i) : ¬ far (e'.index i) := fun ⟨j, hj, x, hx⟩ => by
    have h4 := hP.timeCons_mem ht hx
    rw [hj, e'.domain_index] at h4
    exact hd.notMem_of_mem_left ht h4.1
  refine ⟨⟨Q, B, hB, L₂, isMarking_of_carried (isBundleIso_refl Q) hL₂' hL⟩, _, isIso_trans hc
    ⟨isBundleIso_refl Q, carries_refl B, hL₂'⟩, ⟨hQβ, fun p hp => ?_,
      fun p hp q hq x hx y hy e₁ t ht => ?_, isExpSmall_conj hT hT₁ hT₁' hσ.1.1 (fun i => ?_)
        h.2.2.2 hb⟩, fun i j x y hx hy e₁ t ht => (hQ₀ (hd' i) (hd' j) _ _).trans
          (h'.1 i j x y hx hy e₁ t ht), fun p hp => (hL₂₀ _ ⟨h'.2.1 p hp, hd' p.1⟩).1,
            fun p hp q hq x hx y hy e₁ t ht => ?_, ?_⟩
  · have h4 := hLe.1 p hp
    by_cases h5 : pullPiece T e.index p ∈ K₀
    exacts [(hL₂₀ _ h5).1, (hL₂₁ _ ⟨(hL₁e _ h4).1, h5⟩).1]
  · have h5 {p} (hp : p ∈ β.spin.pieces) {x} (hx : x ∈ p.2) : pullPiece T e.index p ∉ K₀ :=
      fun h => h.2 ⟨p.1, rfl, x, ((β.spin.isOpen_piece p hp).2 x hx).1.1⟩
    have h4 := hLe.1 p hp
    have h4' := hLe.1 q hq
    exact (congrFun₂ ((hL₂₁ _ ⟨(hL₁e _ h4).1, h5 hp hx⟩).2 _ ⟨(hL₁e _ h4').1, h5 hq hy⟩) _ _).trans
      ((congrFun₂ ((hL₁e _ h4).2 _ h4') _ _).trans (hLe.2 p hp q hq x hx y hy e₁ t ht))
  · have h4 (μ) : ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => c.form (e.index i) (timeCons p.1 p.2) μ)
        (T ×ˢ A₃.domain i) :=
      (c.isConnection.1 (e.index i) μ).comp timeEquiv.contDiff.contDiffOn
        fun p hp => hP.timeCons_mem hp.1 hp.2
    exact ⟨(h4 0).sub contDiffOn_const, fun μ =>
      (h4 μ.succ).sub ((α.isConnection.1 i μ).comp contDiffOn_snd fun p hp => hp.2)⟩
  · exact (congrFun₂ ((hL₂₀ _ ⟨h'.2.1 p hp, hd' p.1⟩).2 _ ⟨h'.2.1 q hq, hd' q.1⟩) _ _).trans
      (h'.2.2.1 p hp q hq x hx y hy e₁ t ht)
  · have h4 (i z) : B (e'.index i) z = c.form (e'.index i) z := by
      by_cases hz : z ∈ A.domain (e'.index i)
      · funext μ
        have h5 := hc.2.1 _ z hz μ
        rw [hτ₀ (hd' i)] at h5
        simpa [pderiv] using h5
      · rw [hB.2.1 _ z hz, c.isConnection.2.1 _ z hz]
    have h5 : e'.oneFormPath B = e'.oneFormPath c.form := funext fun t =>
      Prod.ext (funext₂ fun i x => congrFun (h4 i _) 0) (funext₃ fun i x μ => congrFun (h4 i _) _)
    exact h5 ▸ h'.2.2.2

end FurtherProofs.FoamMaps

namespace InstantonWeb.CylinderCobordism

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {S U w S' U' w' : Set M} {A : BifoldAtlas 3 I M S}
  {A' : BifoldAtlas 3 I M S'} {g : BifoldMetric A} {π : Perturbation A U w} {g' : BifoldMetric A'}
  {π' : Perturbation A' U' w'} {S₄ U₄ w₄ : Set (ℝ × M)}
  (X : CylinderCobordism g π g' π' S₄ U₄ w₄) {T : X.Triple}

/-- **The limit at the later end** may be replaced by an isomorphic one. -/
theorem exists_isIso_right (h : X.HasLimits T) {β : MarkedConnection A' U' w'}
    {σ : FrameZeroForm A'} (hσ : T.2.2.IsIso β σ) (hβ : β.IsReduced) :
    ∃ c τ, T.1.IsIso c τ ∧ X.HasLimits (c, T.2.1, β) := by
  obtain ⟨c, τ, hc, h1, h2⟩ := FurtherProofs.FoamMaps.exists_isIso_end X.right X.left isOpen_Ioi
    nonempty_Ioi (Ioi_disjoint_Iio_of_le zero_le_one) isClosed_Ici (Ici_subset_Ioi.2 one_lt_two)
      h.2.2.2 h.2.2.1 hσ hβ
  exact ⟨c, τ, hc, h.1, mem_criticalSet_of_isIso g' π' hσ h.2.1, h2, h1⟩

/-- **The limit at the earlier end** may be replaced by an isomorphic one. -/
theorem exists_isIso_left (h : X.HasLimits T) {α : MarkedConnection A U w} {σ : FrameZeroForm A}
    (hσ : T.2.1.IsIso α σ) (hα : α.IsReduced) :
    ∃ c τ, T.1.IsIso c τ ∧ X.HasLimits (c, α, T.2.2) := by
  obtain ⟨c, τ, hc, h1, h2⟩ := FurtherProofs.FoamMaps.exists_isIso_end X.left X.right isOpen_Iio
    nonempty_Iio (Ioi_disjoint_Iio_of_le zero_le_one).symm isClosed_Iic
      (Iic_subset_Iio.2 (by norm_num)) h.2.2.1 h.2.2.2 hσ hα
  exact ⟨c, τ, hc, mem_criticalSet_of_isIso g π hσ h.1, h.2.1, h1, h2⟩

end InstantonWeb.CylinderCobordism
