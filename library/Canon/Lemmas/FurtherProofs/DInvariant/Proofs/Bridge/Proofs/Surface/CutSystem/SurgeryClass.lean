import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bridge.Proofs.Surface.CutSystem.Components
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bridge.Proofs.Surface.CutSystem.Curves

/-!
# Surgery along two crossings on one lifted curve

When an arc of `b` between consecutive crossings with `a` lifts to a path with both ends on one
lift of `a`, the curve made of it and an arc of `a` is homotopic to a power of `a`: its lift
follows that lift of `a`, the lifted arc moved by a deck transformation, and small sheets over
the two corners.  The exponent has absolute value at most one when `a` or the new curve is not
null-homotopic.

## Main results

* `FurtherProofs.DInvariant.Canon.exists_surgery_loopHomotopic_pow`: the surgered curve and its
  class.
* `FurtherProofs.DInvariant.Canon.exists_surgery_loopHomotopic`: the case that the new curve does
  not separate. -/

noncomputable section

open Set Function Filter Surface Topology

open scoped Manifold ContDiff Topology

namespace FurtherProofs.DInvariant.Canon

open _root_.Canon

open FurtherProofs.DInvariant

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {E : Type} [TopologicalSpace E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
  {p : E → F}

omit [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [LocallyPathConnectedSpace E] in
/-- Deck transformations that agree at a point are equal. -/
theorem eq_of_smul_eq_smul (hp : IsCoveringMap p) {h k : deckTransformations p} {e : E}
    (he : h • e = k • e) : h = k :=
  Subtype.ext (Homeomorph.ext (congrFun (hp.eq_of_comp_eq h.1.continuous k.1.continuous
    (funext fun y => (h.2 y).trans (k.2 y).symm) e he)))

omit [LocallyPathConnectedSpace E] in
/-- A small neighbourhood of an end of an arc: it meets the preimage of the curve only in the lift
through the end, near it, and no other lift of the arc. -/
theorem exists_nhds_arc_end (a b : SimpleClosedCurve (𝓡 2) F) (hp : IsCoveringMap p) {β : ℝ → E}
    (hβc : Continuous β) (hβ : ∀ s, p (β s) = b s) {φ₀ φ₁ t : ℝ} (hφ' : φ₁ < φ₀ + 1)
    (ht : t ∈ Icc φ₀ φ₁) (A : C(ℝ, E)) (hAa : ∀ u, p (A u) = a u) {x : ℝ} (hAx : A x = β t)
    {η₀ : ℝ} (hη₀ : 0 < η₀) {O : Set F} (hO : IsOpen O) (htO : b t ∈ O) :
    ∃ N : Set E, IsOpen N ∧ β t ∈ N ∧ InjOn p N ∧ p '' N ⊆ O ∧
      (∀ y ∈ N, p y ∈ a.range → ∃ v, |v - x| < η₀ ∧ A v = y) ∧
      ∀ (h : deckTransformations p), ∀ s ∈ Icc φ₀ φ₁, h • β s ∈ N → h = 1 := by
  obtain ⟨φ, hφ, hpφ⟩ := hp.isLocalHomeomorph (β t)
  obtain ⟨η, hη, hsub⟩ := Metric.mem_nhds_iff.1
    (hβc.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds hφ) : β ⁻¹' φ.source ∈ 𝓝 t)
  obtain ⟨ρ, hρ, hAsub⟩ := Metric.mem_nhds_iff.1 (A.continuous.continuousAt.preimage_mem_nhds
    (φ.open_source.mem_nhds (hAx ▸ hφ)) : A ⁻¹' φ.source ∈ 𝓝 x)
  set r := min (min ρ η₀) (1 / 2)
  have hr : 0 < r := lt_min (lt_min hρ hη₀) (by norm_num)
  set K := b.toFun '' (Icc φ₀ φ₁ \ Metric.ball t η)
  set Ka := a.toFun '' Icc (x + r) (x + 1 - r)
  have hK : IsClosed K := ((isCompact_Icc.diff Metric.isOpen_ball).image
    b.contMDiff_toFun.continuous).isClosed
  have hKa : IsClosed Ka := (isCompact_Icc.image a.contMDiff_toFun.continuous).isClosed
  have htK : b t ∉ K := by
    rintro ⟨s, ⟨hs, hsb⟩, hst⟩
    obtain ⟨m, hm⟩ := b.injective_mod s t hst
    have : m = 0 := int_eq_zero_of_abs_lt
      (abs_lt.2 ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩)
    rw [this, Int.cast_zero, add_zero] at hm
    exact hsb (hm ▸ Metric.mem_ball_self hη)
  have htKa : b t ∉ Ka := by
    rw [← hβ, ← hAx, hAa]
    rintro ⟨s, hs, hsx⟩
    have := a.injOn_Ico x
        ⟨(le_add_of_nonneg_right hr.le).trans hs.1, hs.2.trans_lt (sub_lt_self _ hr)⟩
        ⟨le_rfl, lt_add_of_pos_right _
        zero_lt_one⟩ hsx
    exact hs.1.not_gt (lt_add_of_le_of_pos this.le hr)
  refine ⟨φ.source ∩ p ⁻¹' (O ∩ Kᶜ ∩ Kaᶜ),
    φ.open_source.inter (((hO.inter hK.isOpen_compl).inter hKa.isOpen_compl).preimage
      hp.continuous),
    ⟨hφ, by rw [mem_preimage, hβ]; exact ⟨⟨htO, htK⟩, htKa⟩⟩,
    hpφ ▸ φ.injOn.mono (fun y hy => hy.1), image_subset_iff.2 fun y hy => hy.2.1.1,
    fun y hy ⟨u, hu⟩ => ?_, fun h s hs hh => ?_⟩
  · obtain ⟨v, hv, huv⟩ := a.periodic.exists_mem_Ico one_pos u (x - r)
    have hya : p y = a v := hu.symm.trans huv
    have hvx : |v - x| ≤ r := abs_le.2 ⟨le_sub_iff_add_le'.2 hv.1, not_lt.1 fun h =>
      hy.2.2 ⟨v, ⟨le_sub_iff_add_le'.1 h.le, by linarith [hv.2]⟩, hya.symm⟩⟩
    have hne : |v - x| ≠ r := by
      intro he
      rcases eq_or_eq_neg_of_abs_eq he with h | h
      · exact hy.2.2 ⟨v,
          ⟨le_sub_iff_add_le'.1 h.ge, by linarith [min_le_right (min ρ η₀) (1 / 2 : ℝ)]⟩,
          hya.symm⟩
      · exact hy.2.2 ⟨v + 1, ⟨by linarith [min_le_right (min ρ η₀) (1 / 2 : ℝ)], by linarith⟩,
          (a.periodic v).trans hya.symm⟩
    have hlt : |v - x| < r := lt_of_le_of_ne hvx hne
    refine ⟨v, hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _)), ?_⟩
    refine φ.injOn (hAsub ?_) hy.1 (by rw [← hpφ, hAa]; exact hya.symm)
    rw [Metric.mem_ball, Real.dist_eq]
    exact hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hsK : b s ∉ K := by
    have := hh.2.1.2
    rwa [show p (h • β s) = p (β s) from h.2 _, hβ] at this
  have hsη : s ∈ Metric.ball t η := by_contra fun hn => hsK ⟨s, ⟨hs, hn⟩, rfl⟩
  refine eq_of_smul_eq_smul hp (e := β s) ?_
  rw [one_smul]
  exact φ.injOn hh.1 (hsub hsη) (by rw [← hpφ]; exact h.2 _)

variable [IsManifold (𝓡 2) ∞ F]

/-- The surgered curve along two crossings whose arc of the second curve lifts with ends `A x₀`
and `A (x₁ - m)` on a lift `A` of the first curve is homotopic to a power `± m` of the first
curve; the exponent is at most one in absolute value unless both curves are null-homotopic. -/
theorem exists_surgery_loopHomotopic_pow [ConnectedSpace F] (o : ManifoldOrientation (𝓡 2) F)
    {U : Set F} (hU : IsOpen U) {a b : SimpleClosedCurve (𝓡 2) F} (ha : a.range ⊆ U)
    (hb : b.range ⊆ U) (ht : a.IsTransverse b) (hp : IsCoveringMap p) (hs : Surjective p)
    {β A : C(ℝ, E)} (hβ : ∀ s, p (β s) = b s) (hAa : ∀ u, p (A u) = a u) {x₀ x₁ φ₀ φ₁ : ℝ}
    {m : ℤ} (hx : x₀ < x₁) (hx' : x₁ < x₀ + 1) (hφ : φ₀ < φ₁) (hφ' : φ₁ < φ₀ + 1)
    (he₀ : β φ₀ = A x₀) (he₁ : β φ₁ = A (x₁ - m)) (hfree : ∀ t ∈ Ioo φ₀ φ₁, b t ∉ a.range)
    {K : Set F} (hK : IsClosed K) (hK₀ : a x₀ ∉ K) (hK₁ : a x₁ ∉ K) :
    ∃ γ : SimpleClosedCurve (𝓡 2) F, γ.range ⊆ U ∧
      γ.range ∩ K = (a.toFun '' Ioo x₀ x₁ ∪ b.toFun '' Ioo φ₀ φ₁) ∩ K ∧
      (∀ g : SimpleClosedCurve (𝓡 2) F, g.range ⊆ K → a.IsTransverse g → b.IsTransverse g →
        γ.IsTransverse g) ∧
      ∃ j : ℤ, j.natAbs = m.natAbs ∧ LoopHomotopic γ.toFun (fun s => a ((j : ℝ) * s)) ∧
        ((∀ z, ¬ LoopHomotopic γ.toFun fun _ => z) ∨ (∀ z, ¬ LoopHomotopic a.toFun fun _ => z) →
          j.natAbs ≤ 1) := by
  have hper : ∀ (u : ℝ) (n : ℤ), a (u + n) = a u := fun u n => by
    rw [show u + (n : ℝ) = u + n * 1 by ring]; exact a.periodic.int_mul n u
  have h₀ : a x₀ = b φ₀ := by rw [← hAa, ← he₀, hβ]
  have h₁ : a x₁ = b φ₁ := by
    rw [← hβ, he₁, hAa, ← hper (x₁ - m) m, sub_add_cancel]
  obtain ⟨xm, hxm⟩ : ∃ xm, xm = (x₀ + x₁) / 2 := ⟨_, rfl⟩
  have hxmI : xm ∈ Ioo x₀ x₁ := ⟨by rw [hxm]; linarith, by rw [hxm]; linarith⟩
  -- two parameters of a point of the first curve less than a period apart are one
  have hinj : ∀ {u v : ℝ}, a u = a v → |u - v| < 1 → u = v := fun {u v} e h => by
    obtain ⟨n, hn⟩ := a.injective_mod u v e
    rw [int_eq_zero_of_abs_lt (m := n) (by rwa [show (n : ℝ) = -(u - v) by linarith, abs_neg]),
      Int.cast_zero, add_zero] at hn
    exact hn.symm
  have hane : ∀ {u v}, u < v → v < u + 1 → a u ≠ a v := fun {u v} h h' e => by
    linarith [hinj e (abs_lt.2 ⟨by linarith, by linarith⟩)]
  obtain ⟨Vp, Vq, hVp, hVq, hpVp, hqVq, hV⟩ := t2_separation (hane hx hx')
  set O := U ∩ Kᶜ ∩ {a xm}ᶜ with hOdef
  have hO : IsOpen O := (hU.inter hK.isOpen_compl).inter isOpen_compl_singleton
  have hO₀ : b φ₀ ∈ O := h₀ ▸ ⟨⟨ha ⟨x₀, rfl⟩, hK₀⟩, hane hxmI.1 (by linarith [hxmI.2])⟩
  have hO₁ : b φ₁ ∈ O :=
    h₁ ▸ ⟨⟨ha ⟨x₁, rfl⟩, hK₁⟩, (hane hxmI.2 (by linarith [hxmI.1])).symm⟩
  obtain ⟨η, hη, hη₁, hη₂⟩ : ∃ η > 0, η < (x₁ - x₀) / 2 ∧ η < 1 - (x₁ - x₀) :=
    ⟨min ((x₁ - x₀) / 2) (1 - (x₁ - x₀)) / 2, by
      have : 0 < min ((x₁ - x₀) / 2) (1 - (x₁ - x₀)) := lt_min (by linarith) (by linarith)
      positivity, by linarith [min_le_left ((x₁ - x₀) / 2) (1 - (x₁ - x₀))], by
      linarith [min_le_right ((x₁ - x₀) / 2) (1 - (x₁ - x₀))]⟩
  obtain ⟨N₀, hN₀o, hN₀, hN₀i, hN₀O, hN₀a, hN₀b⟩ := exists_nhds_arc_end a b hp β.continuous hβ hφ'
    (t := φ₀) (left_mem_Icc.2 hφ.le) A hAa he₀.symm hη (hO.inter hVp) ⟨hO₀, h₀ ▸ hpVp⟩
  obtain ⟨N₁, hN₁o, hN₁, hN₁i, hN₁O, hN₁a, hN₁b⟩ := exists_nhds_arc_end a b hp β.continuous hβ hφ'
    (t := φ₁) (right_mem_Icc.2 hφ.le) A hAa he₁.symm hη (hO.inter hVq) ⟨hO₁, h₁ ▸ hqVq⟩
  set N := p '' N₀ ∪ p '' N₁ with hN
  have hNo : IsOpen N := (hp.isOpenMap _ hN₀o).union (hp.isOpenMap _ hN₁o)
  have hNO : N ⊆ O := union_subset (hN₀O.trans inter_subset_left) (hN₁O.trans inter_subset_left)
  have hbN : b φ₀ ∈ N ∧ b φ₁ ∈ N :=
    ⟨.inl ⟨β φ₀, hN₀, hβ _⟩, .inr ⟨β φ₁, hN₁, hβ _⟩⟩
  obtain ⟨γ, hγ, hcover⟩ := exists_roundedLoop o ht hx hx' hφ hφ' h₀ h₁ hfree hNo
    (h₀ ▸ hbN.1) (h₁ ▸ hbN.2)
  obtain ⟨s₀, hs₀⟩ := hcover ⟨.inl ⟨xm, hxmI, rfl⟩, fun h => (hNO h).2 rfl⟩
  obtain ⟨γ', hγ', hr', hv'⟩ := γ.exists_shift s₀
  refine ⟨γ', ?_, ?_, fun g hgK hag hbg => ?_, ?_⟩
  · rw [hr']
    refine range_subset_iff.2 fun t => ?_
    rcases hγ t with h | ⟨s, k, d, -, hts, -, ⟨he, -⟩ | ⟨he, -⟩⟩
    · exact (hNO h).1.1
    all_goals rw [show γ.toFun t = γ s from hts, he.self_of_nhds]
    exacts [ha ⟨_, rfl⟩, hb ⟨_, rfl⟩]
  · rw [hr']
    refine subset_antisymm ?_ fun z hz => ⟨hcover ⟨hz.1, fun h => (hNO h).1.2 hz.2⟩, hz.2⟩
    rintro _ ⟨⟨t, rfl⟩, htK⟩
    refine ⟨?_, htK⟩
    rcases hγ t with h | ⟨s, k, d, -, hts, -, ⟨he, hd⟩ | ⟨he, hd⟩⟩
    · exact absurd htK (hNO h).1.2
    all_goals rw [show γ.toFun t = γ s from hts, he.self_of_nhds]
    exacts [.inl ⟨_, hd, rfl⟩, .inr ⟨_, hd, rfl⟩]
  · intro t u htu
    rw [hγ'] at htu
    rw [hv']
    rcases hγ (t + s₀) with h | ⟨s, k, d, hk, hts, hvs, ⟨he, -⟩ | ⟨he, -⟩⟩
    · exact absurd (htu ▸ hgK ⟨u, rfl⟩) (hNO h).1.2
    · have hv : γ.velocity s = k • a.velocity (k * s + d) := by
        rw [← a.mfderiv_affine_comp, SimpleClosedCurve.velocity, EventuallyEq.mfderiv_eq he]
        rfl
      rw [hvs, hv, SimpleClosedCurve.span_smul_pair hk]
      exact hag _ u (by rw [← htu, hts, he.self_of_nhds])
    · have hv : γ.velocity s = k • b.velocity (k * s + d) := by
        rw [← b.mfderiv_affine_comp, SimpleClosedCurve.velocity, EventuallyEq.mfderiv_eq he]
        rfl
      rw [hvs, hv, SimpleClosedCurve.span_smul_pair hk]
      exact hbg _ u (by rw [← htu, hts, he.self_of_nhds])
  -- the deck transformation along the first curve by `m` periods
  have hAp : ∀ (g : deckTransformations p) u, p (g • A u) = a u := fun g u =>
    (g.2 _).trans (hAa u)
  obtain ⟨h, hh⟩ := exists_deckTransformation_apply_eq hp
    (show p (A x₁) = p (β φ₁) by rw [hAa, hβ, h₁])
  have hshA : ∀ u, h • A u = A (u + m) := congrFun (hp.eq_of_comp_eq
    (g₁ := fun u => h • A u) (g₂ := fun u : ℝ => A (u + m)) (h.1.continuous.comp A.continuous)
    (by fun_prop) (funext fun u => show p (h • A u) = p (A (u + m)) by rw [hAp, hAa, hper])
    (x₁ - m) (by show h • A (x₁ - m) = A (x₁ - m + m); rw [← he₁, hh, sub_add_cancel]))
  set G : Set E := A '' Icc xm x₁ ∪ A '' Icc (x₀ + m) (xm + m) ∪
    (fun e => h • e) '' (β '' Icc φ₀ φ₁ ∪ N₀ ∪ N₁) with hG
  have hmemG : ∀ {n : E}, n ∈ β '' Icc φ₀ φ₁ ∪ N₀ ∪ N₁ → h • n ∈ G := fun hn => .inr ⟨_, hn, rfl⟩
  have hcancel : ∀ {g : deckTransformations p} {n k : E}, h • k = g • n → (g⁻¹ * h) • k = n :=
    fun {g n k} e => by rw [mul_smul, e, inv_smul_smul]
  have heqh : ∀ {g : deckTransformations p}, g⁻¹ * h = 1 → g = h := fun e => inv_mul_eq_one.1 e
  -- a sheet over a corner meets this set only if it is the one of that transformation
  have hsheet : ∀ (g : deckTransformations p), (∀ n ∈ N₀, g • n ∈ G → g = h) ∧
      ∀ n ∈ N₁, g • n ∈ G → g = h := by
    refine fun g => ⟨fun n hn hgn => ?_, fun n hn hgn => ?_⟩
    · rcases hgn with (⟨v, hv, hve⟩ | ⟨v, hv, hve⟩) | ⟨k, (⟨s, hs, rfl⟩ | hk) | hk, hke⟩
      · have hav : a v = p n := by rw [← hAa, hve]; exact g.2 n
        obtain ⟨w, hw, rfl⟩ := hN₀a n hn ⟨v, hav⟩
        rw [hAa] at hav
        obtain ⟨hw₁, hw₂⟩ := abs_lt.1 hw
        have := hinj hav (abs_lt.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩)
        linarith [hv.1, hxm]
      · have hav : a v = p n := by rw [← hAa, hve]; exact g.2 n
        obtain ⟨w, hw, rfl⟩ := hN₀a n hn ⟨v, hav⟩
        rw [hAa] at hav
        obtain ⟨hw₁, hw₂⟩ := abs_lt.1 hw
        have hvw : v = w + m := hinj (by rw [hper, hav]) (abs_lt.2
          ⟨by linarith [hv.1, hxm], by linarith [hv.2, hxm]⟩)
        exact eq_of_smul_eq_smul hp (e := A w) (by rw [hshA, ← hvw, hve])
      · exact heqh (hN₀b _ s hs (by rw [hcancel hke]; exact hn))
      · obtain rfl : n = k :=
          hN₀i hn hk ((g.2 n).symm.trans ((congrArg p hke.symm).trans (h.2 k)))
        exact eq_of_smul_eq_smul hp hke.symm
      · exfalso
        refine disjoint_left.1 hV (hN₀O ⟨n, hn, rfl⟩).2 ?_
        rw [show p n = p k from (g.2 n).symm.trans ((congrArg p hke.symm).trans (h.2 k))]
        exact (hN₁O ⟨k, hk, rfl⟩).2
    · rcases hgn with (⟨v, hv, hve⟩ | ⟨v, hv, hve⟩) | ⟨k, (⟨s, hs, rfl⟩ | hk) | hk, hke⟩
      · have hav : a v = p n := by rw [← hAa, hve]; exact g.2 n
        obtain ⟨w, hw, rfl⟩ := hN₁a n hn ⟨v, hav⟩
        rw [hAa] at hav
        obtain ⟨hw₁, hw₂⟩ := abs_lt.1 hw
        have hvw : v = w + m := hinj (by rw [hper, hav]) (abs_lt.2
          ⟨by linarith [hv.1, hxm], by linarith [hv.2, hxm]⟩)
        exact eq_of_smul_eq_smul hp (e := A w) (by rw [hshA, ← hvw, hve])
      · have hav : a v = p n := by rw [← hAa, hve]; exact g.2 n
        obtain ⟨w, hw, rfl⟩ := hN₁a n hn ⟨v, hav⟩
        rw [hAa] at hav
        obtain ⟨hw₁, hw₂⟩ := abs_lt.1 hw
        have hvw : v - m = w + m := hinj (by
          rw [hper, ← hav, ← hper (v - m) m, sub_add_cancel]) (abs_lt.2
          ⟨by linarith [hv.1, hxm], by linarith [hv.2, hxm]⟩)
        linarith [hv.2, hxm]
      · exact heqh (hN₁b _ s hs (by rw [hcancel hke]; exact hn))
      · exfalso
        refine disjoint_left.1 hV ((hN₀O ⟨k, hk, rfl⟩).2) ?_
        rw [show p k = p n from (h.2 k).symm.trans ((congrArg p hke).trans (g.2 n))]
        exact (hN₁O ⟨n, hn, rfl⟩).2
      · obtain rfl : n = k :=
          hN₁i hn hk ((g.2 n).symm.trans ((congrArg p hke.symm).trans (h.2 k)))
        exact eq_of_smul_eq_smul hp hke.symm
  -- where this set meets the lifts of the two arcs
  have honA : ∀ (g : deckTransformations p), ∀ u ∈ Ioo x₀ x₁,
      g • A u ∈ G ↔ g = 1 ∧ xm ≤ u ∨ g = h ∧ u ≤ xm := by
    refine fun g u hu => ⟨?_, ?_⟩
    · rintro ((⟨v, hv, hve⟩ | ⟨v, hv, hve⟩) | ⟨k, (⟨s, hs, rfl⟩ | hk) | hk, hke⟩)
      · have hvu : v = u := hinj (by rw [← hAa, hve, hAp]) (abs_lt.2
          ⟨by linarith [hv.1, hxm, hu.2], by linarith [hv.2, hu.1]⟩)
        subst hvu
        exact .inl ⟨eq_of_smul_eq_smul hp (e := A v) (by rw [one_smul, ← hve]), hv.1⟩
      · have hvu : v = u + m := hinj (by rw [hper, ← hAa, hve, hAp]) (abs_lt.2
          ⟨by linarith [hv.1, hu.2], by linarith [hv.2, hxm, hu.1]⟩)
        exact .inr ⟨eq_of_smul_eq_smul hp (e := A u) (by rw [hshA, ← hvu, hve]),
          by linarith [hv.2]⟩
      · have hbs : b s = a u := by rw [← hβ, ← hAp g u, ← hke]; exact (h.2 _).symm
        exfalso
        rcases hs.1.eq_or_lt with rfl | h1
        · exact hane hu.1 (by linarith [hu.2]) (h₀.trans hbs)
        rcases hs.2.eq_or_lt with rfl | h2
        · exact hane hu.2 (by linarith [hu.1]) (hbs.symm.trans h₁.symm)
        · exact hfree s ⟨h1, h2⟩ ⟨u, hbs.symm⟩
      all_goals
        have hpk : p k = a u := by rw [← hAp g u, ← hke]; exact (h.2 _).symm
      · obtain ⟨w, hw, rfl⟩ := hN₀a k hk ⟨u, hpk.symm⟩
        rw [hAa] at hpk
        obtain ⟨hw₁, hw₂⟩ := abs_lt.1 hw
        have hwu : w = u := hinj hpk (abs_lt.2 ⟨by linarith [hu.2], by linarith [hu.1]⟩)
        subst hwu
        exact .inr ⟨eq_of_smul_eq_smul hp hke.symm, by linarith⟩
      · obtain ⟨w, hw, rfl⟩ := hN₁a k hk ⟨u, hpk.symm⟩
        rw [hAa] at hpk
        obtain ⟨hw₁, hw₂⟩ := abs_lt.1 hw
        have hwu : w + m = u := hinj (by rw [hper, hpk]) (abs_lt.2
          ⟨by linarith [hu.2], by linarith [hu.1]⟩)
        refine .inl ⟨eq_of_smul_eq_smul hp (e := A u) ?_, by linarith⟩
        rw [one_smul, ← hke]; exact (hshA w).trans (congrArg A hwu)
    · rintro (⟨rfl, hle⟩ | ⟨rfl, hle⟩)
      · exact .inl (.inl ⟨u, ⟨hle, hu.2.le⟩, (one_smul _ _).symm⟩)
      · exact .inl (.inr ⟨u + m, ⟨by linarith [hu.1], by linarith⟩, (hshA u).symm⟩)
  have honB : ∀ (g : deckTransformations p), ∀ u ∈ Ioo φ₀ φ₁, g • β u ∈ G ↔ g = h := by
    refine fun g u hu => ⟨?_, fun e => e ▸ hmemG (.inl (.inl ⟨u, Ioo_subset_Icc_self hu, rfl⟩))⟩
    rintro ((⟨v, -, hve⟩ | ⟨v, -, hve⟩) | ⟨k, (⟨s, hs, rfl⟩ | hk) | hk, hke⟩)
    iterate 2
      exact absurd ⟨v, ((hAa v).symm.trans ((congrArg p hve).trans (g.2 _))).trans (hβ u)⟩
        (hfree u hu)
    · obtain ⟨n, hn⟩ := b.injective_mod s u (by
        rw [← hβ, ← hβ]
        exact (h.2 _).symm.trans ((congrArg p hke).trans (g.2 _)))
      rw [int_eq_zero_of_abs_lt (m := n) (abs_lt.2
        ⟨by linarith [hs.2, hu.1], by linarith [hs.1, hu.2]⟩), Int.cast_zero, add_zero] at hn
      subst hn
      exact (eq_of_smul_eq_smul hp hke).symm
    · exact (inv_mul_eq_one.1 (hN₀b (h⁻¹ * g) u (Ioo_subset_Icc_self hu) (by
        rwa [mul_smul, ← hke, inv_smul_smul]))).symm
    · exact (inv_mul_eq_one.1 (hN₁b (h⁻¹ * g) u (Ioo_subset_Icc_self hu) (by
        rwa [mul_smul, ← hke, inv_smul_smul]))).symm
  have hlift : ∀ {L : C(ℝ, E)}, (∀ t, p (L t) = γ t) → ∀ (f : ℝ → F) (Φ : C(ℝ, E)),
      (∀ u, p (Φ u) = f u) → ∀ {t k d r : ℝ}, 0 < r →
      (∀ v ∈ Metric.ball t r, γ v = f (k * v + d)) →
      ∃ g : deckTransformations p, ∀ v ∈ Metric.ball t r, L v = g • Φ (k * v + d) := by
    intro L hL f Φ hΦ t k d r hr hball
    obtain ⟨g, hg⟩ := exists_deckTransformation_apply_eq hp (show p (L t) = p (Φ (k * t + d)) by
      rw [hL, hΦ]; exact hball t (Metric.mem_ball_self hr))
    exact ⟨g, hp.eqOn_of_comp_eqOn (convex_ball t r).isPreconnected L.continuous.continuousOn
      (g.1.continuous.comp (Φ.continuous.comp (by fun_prop))).continuousOn
      (fun v hv => show p (L v) = p (g • Φ (k * v + d)) by
        rw [show p (g • Φ (k * v + d)) = p (Φ (k * v + d)) from g.2 _, hL, hΦ]; exact hball v hv)
      (Metric.mem_ball_self hr) hg.symm⟩
  -- near its start the loop runs along the first curve
  obtain ⟨k, d, hk, r₀, hr₀, hball, hd⟩ : ∃ k d : ℝ, k ≠ 0 ∧ ∃ r > 0,
      (∀ v ∈ Metric.ball s₀ r, γ v = a (k * v + d) ∧ k * v + d ∈ Ioo x₀ x₁) ∧ k * s₀ + d = xm := by
    rcases hγ s₀ with h' | ⟨s, k, d, hk, hts, -, ⟨he, hd⟩ | ⟨he, hd⟩⟩
    · exact absurd (hs₀ ▸ h') fun h => (hNO h).2 rfl
    · obtain ⟨n, hn⟩ := γ.injective_mod s s₀ hts.symm
      have hev : ∀ᶠ v in 𝓝 s₀, γ v = a (k * v + (d - k * n)) ∧
          k * v + (d - k * n) ∈ Ioo x₀ x₁ := by
        filter_upwards [(show Tendsto (fun v => v - (n : ℝ)) (𝓝 s₀) (𝓝 s) by
            simpa [hn] using (continuous_sub_right (n : ℝ)).tendsto s₀).eventually
          (he.and ((show Continuous fun v => k * v + d by fun_prop).tendsto s |>.eventually
            (Ioo_mem_nhds hd.1 hd.2)))] with v hv
        rw [show k * v + (d - k * n) = k * (v - n) + d by ring, ← hv.1,
          show v - (n : ℝ) = v - n * 1 by ring]
        exact ⟨(γ.periodic.sub_int_mul_eq n).symm, by simpa using hv.2⟩
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hev
      obtain ⟨e, he'⟩ := hball (Metric.mem_ball_self hr)
      exact ⟨k, d - k * n, hk, r, hr, hball,
        hinj (e.symm.trans hs₀) (abs_lt.2
          ⟨by linarith [he'.1, hxmI.2], by linarith [he'.2, hxmI.1]⟩)⟩
    · refine absurd ⟨xm, ?_⟩ (hfree _ hd)
      rw [← he.self_of_nhds, ← hts, hs₀]
  -- the lift starts on the half of the arc into which it runs
  obtain ⟨c, hc⟩ : ∃ c : ℤ, c = if 0 < k then 0 else m := ⟨_, rfl⟩
  obtain ⟨L, ⟨hLs, hLγ'⟩, -⟩ := hp.existsUnique_continuousMap_lifts
    ⟨γ.toFun, γ.contMDiff_toFun.continuous⟩ s₀ (A (xm + c)) (by rw [hAa, hper]; exact hs₀.symm)
  have hLγ : ∀ t, p (L t) = γ t := congrFun hLγ'
  have hstay : ∀ t ∈ Ioo s₀ (s₀ + 1), ∀ᶠ v in 𝓝 t, (L v ∈ G ↔ L t ∈ G) := by
    intro t htI
    by_cases htN : γ t ∈ N
    · obtain ⟨Nj, hNj, hNjG, n, hn, hnt⟩ : ∃ Nj : Set E, IsOpen Nj ∧
          (∀ g : deckTransformations p, ∀ n ∈ Nj, (g • n ∈ G ↔ g = h)) ∧ ∃ n ∈ Nj, p n = γ t := by
        rcases htN with ⟨n, hn, e⟩ | ⟨n, hn, e⟩
        · exact ⟨N₀, hN₀o, fun g n hn =>
            ⟨(hsheet g).1 n hn, fun hg => hg ▸ hmemG (.inl (.inr hn))⟩, n, hn, e⟩
        · exact ⟨N₁, hN₁o, fun g n hn =>
            ⟨(hsheet g).2 n hn, fun hg => hg ▸ hmemG (.inr hn)⟩, n, hn, e⟩
      obtain ⟨g, hg⟩ := exists_deckTransformation_apply_eq hp
        (show p (L t) = p n by rw [hnt, hLγ])
      filter_upwards [L.continuous.continuousAt.preimage_mem_nhds
        ((g.1.isOpenMap _ hNj).mem_nhds ⟨n, hn, hg⟩ : (fun e => g • e) '' Nj ∈ 𝓝 (L t))]
        with v hv
      obtain ⟨n', hn', hnv⟩ := hv
      rw [← hg, ← hnv]
      exact (hNjG g n' hn').trans (hNjG g n hn).symm
    rcases hγ t with h' | ⟨s, k', d', hk', hts, -, hcase⟩
    · exact absurd h' htN
    obtain ⟨n, hn⟩ := γ.injective_mod s t hts.symm
    set d'' := d' - k' * n
    -- near `t` the loop follows one of the arcs
    have hnear : ∀ (f : ℝ → F) {y₀ y₁ : ℝ}, (∀ᶠ v in 𝓝 s, γ v = f (k' * v + d')) →
        k' * s + d' ∈ Ioo y₀ y₁ →
        ∀ᶠ v in 𝓝 t, γ v = f (k' * v + d'') ∧ k' * v + d'' ∈ Ioo y₀ y₁ := by
      intro f y₀ y₁ he hd'
      filter_upwards [(show Tendsto (fun v => v - (n : ℝ)) (𝓝 t) (𝓝 s) by
          simpa [hn] using (continuous_sub_right (n : ℝ)).tendsto t).eventually
        (he.and ((show Continuous fun v => k' * v + d' by fun_prop).tendsto s |>.eventually
          (Ioo_mem_nhds hd'.1 hd'.2)))] with v hv
      rw [show k' * v + d'' = k' * (v - n) + d' by ring, ← hv.1,
        show v - (n : ℝ) = v - n * 1 by ring]
      exact ⟨(γ.periodic.sub_int_mul_eq n).symm, by simpa using hv.2⟩
    rcases hcase with ⟨he, hd'⟩ | ⟨he, hd'⟩
    · have hne : k' * t + d'' ≠ xm := by
        intro e
        obtain ⟨i, hi⟩ := γ.injective_mod s₀ t (by
          rw [hs₀, (hnear a.toFun he hd').self_of_nhds.1, e])
        have h1 : ((0 : ℤ) : ℝ) < i := by push_cast; linarith [htI.1]
        have h2 : (i : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [htI.2]
        rw [Int.cast_lt] at h1 h2
        omega
      obtain ⟨r, hr, hb'⟩ := Metric.mem_nhds_iff.1 ((hnear a.toFun he hd').and
        (((show Continuous fun v => k' * v + d'' by fun_prop).tendsto t).eventually
          (show ∀ᶠ w in 𝓝 (k' * t + d''), (xm ≤ w ↔ xm ≤ k' * t + d'') ∧
              (w ≤ xm ↔ k' * t + d'' ≤ xm) by
            rcases hne.lt_or_gt with h' | h'
            · filter_upwards [gt_mem_nhds h'] with w hw
              exact ⟨iff_of_false (by linarith) (by linarith), iff_of_true hw.le h'.le⟩
            · filter_upwards [lt_mem_nhds h'] with w hw
              exact ⟨iff_of_true hw.le h'.le, iff_of_false (by linarith) (by linarith)⟩)))
      obtain ⟨g, hg⟩ := hlift hLγ a.toFun A hAa hr fun v hv => (hb' hv).1.1
      filter_upwards [Metric.ball_mem_nhds t hr] with v hv
      rw [hg v hv, hg t (Metric.mem_ball_self hr), honA g _ (hb' hv).1.2,
        honA g _ (hb' (Metric.mem_ball_self hr)).1.2, (hb' hv).2.1, (hb' hv).2.2]
    · obtain ⟨r, hr, hb'⟩ := Metric.mem_nhds_iff.1 (hnear b.toFun he hd')
      obtain ⟨g, hg⟩ := hlift hLγ b.toFun β hβ hr fun v hv => (hb' hv).1
      filter_upwards [Metric.ball_mem_nhds t hr] with v hv
      rw [hg v hv, hg t (Metric.mem_ball_self hr), honB g _ (hb' hv).2,
        honB g _ (hb' (Metric.mem_ball_self hr)).2]
  -- the lift near its start
  obtain ⟨gs, hgs⟩ := hlift hLγ a.toFun A hAa hr₀ fun v hv => (hball v hv).1
  have hgsc : gs • A xm = A (xm + c) := by rw [← hLs, hgs s₀ (Metric.mem_ball_self hr₀), hd]
  obtain ⟨δ, hδ, hδr, hδ1⟩ : ∃ δ > 0, δ < r₀ ∧ δ < 1 :=
    ⟨min r₀ 1 / 2, by positivity, by linarith [min_le_left r₀ 1], by linarith [min_le_right r₀ 1]⟩
  have hδb : s₀ + δ ∈ Metric.ball s₀ r₀ ∧ s₀ - δ ∈ Metric.ball s₀ r₀ := by
    simp [Metric.mem_ball, abs_of_pos hδ, hδr]
  have hstart : L (s₀ + δ) ∈ G := by
    rw [hgs _ hδb.1, honA _ _ (hball _ hδb.1).2]
    rcases hk.lt_or_gt with hneg | hpos
    · refine .inr ⟨eq_of_smul_eq_smul hp (hgsc.trans ?_), by nlinarith⟩
      rw [hshA, hc, if_neg (by linarith)]
    · refine .inl ⟨eq_of_smul_eq_smul hp (hgsc.trans ?_), by nlinarith⟩
      rw [one_smul, hc, if_pos hpos, Int.cast_zero, add_zero]
  have hall : ∀ t ∈ Ioo s₀ (s₀ + 1), L t ∈ G := by
    intro t htI
    by_contra htG
    obtain ⟨v, -, hv, hv'⟩ := isPreconnected_Ioo (a := s₀) (b := s₀ + 1)
      (interior {v | L v ∈ G}) (interior {v | L v ∉ G}) isOpen_interior isOpen_interior
      (fun v hv => by
        by_cases hvG : L v ∈ G
        · exact .inl (mem_interior_iff_mem_nhds.2 <| by
            filter_upwards [hstay v hv] with w hw using hw.2 hvG)
        · exact .inr (mem_interior_iff_mem_nhds.2 <| by
            filter_upwards [hstay v hv] with w hw using fun hwG => hvG (hw.1 hwG)))
      ⟨s₀ + δ, ⟨by linarith, by linarith⟩, mem_interior_iff_mem_nhds.2 <| by
        filter_upwards [hstay _ ⟨by linarith, by linarith⟩] with w hw using hw.2 hstart⟩
      ⟨t, htI, mem_interior_iff_mem_nhds.2 <| by
        filter_upwards [hstay t htI] with w hw using fun hwG => htG (hw.1 hwG)⟩
    exact interior_subset (s := {v | L v ∉ G}) hv' (interior_subset (s := {v | L v ∈ G}) hv)
  -- the lift near its end
  obtain ⟨ge, hge⟩ := hlift (L := ⟨fun v => L (v + 1), by fun_prop⟩)
    (fun v => (hLγ _).trans (γ.periodic v)) a.toFun A hAa hr₀ fun v hv => (hball v hv).1
  have hgee : L (s₀ + 1) = ge • A xm := by
    rw [← hd]; exact hge s₀ (Metric.mem_ball_self hr₀)
  have hend : ge • A (k * (s₀ - δ) + d) ∈ G := by
    rw [← hge _ hδb.2]; exact hall _ ⟨by linarith, by linarith⟩
  rw [honA _ _ (hball _ hδb.2).2] at hend
  obtain ⟨j, hjm, hje⟩ : ∃ j : ℤ, j.natAbs = m.natAbs ∧ L (s₀ + 1) = A (xm + c + j) := by
    rcases hk.lt_or_gt with hneg | hpos
    · rcases hend with ⟨rfl, -⟩ | ⟨-, hle⟩
      · refine ⟨-m, m.natAbs_neg, ?_⟩
        rw [hgee, one_smul, hc, if_neg (by linarith)]
        push_cast
        ring_nf
      · nlinarith
    · rcases hend with ⟨-, hle⟩ | ⟨rfl, -⟩
      · nlinarith
      · refine ⟨m, rfl, ?_⟩
        rw [hgee, hshA, hc, if_pos hpos, Int.cast_zero, add_zero]
  let L' : C(ℝ, E) := ⟨fun t => L (t + s₀), by fun_prop⟩
  have hL'γ : ∀ t, p (L' t) = γ' t := fun t => (hLγ _).trans (hγ' t).symm
  have hL'0 : A (xm + c) = L' 0 := by simp [L', hLs]
  have hL'1 : A (xm + c + j) = L' 1 := by simp [L', add_comm 1 s₀, hje]
  refine ⟨j, hjm, SimpleClosedCurve.loopHomotopic_of_lift_end hp L' A hL'γ hAa hL'0 hL'1,
    fun hnull => ?_⟩
  by_cases hγnull : ∃ z, LoopHomotopic γ'.toFun fun _ => z
  · obtain ⟨z, hz⟩ := hγnull
    have := lift_one_eq_of_loopHomotopic_const hp hL'γ hz
    rw [← hL'0, ← hL'1] at this
    rw [SimpleClosedCurve.eq_zero_of_lift_periodic o hp hs
      (hnull.resolve_left fun h => h z hz) A hAa this]
    simp
  · push Not at hγnull
    exact (SimpleClosedCurve.natAbs_eq_one_of_lift_end o hp hs hγnull L' A hL'γ hAa hL'0 hL'1).le

/-- The surgered curve along two crossings whose arc of the second curve has both lifted ends on
one component is homotopic to the first curve up to direction, unless it separates. -/
theorem exists_surgery_loopHomotopic [ConnectedSpace F] (o : ManifoldOrientation (𝓡 2) F)
    {U : Set F} (hU : IsOpen U) {a b : SimpleClosedCurve (𝓡 2) F} (ha : a.range ⊆ U)
    (hb : b.range ⊆ U) (ht : a.IsTransverse b) (hp : IsCoveringMap p) (hs : Surjective p)
    {β : C(ℝ, E)} (hβ : ∀ s, p (β s) = b s) {x₀ x₁ φ₀ φ₁ : ℝ} (hx : x₀ < x₁) (hx' : x₁ < x₀ + 1)
    (hφ : φ₀ < φ₁) (hφ' : φ₁ < φ₀ + 1) (h₀ : a x₀ = b φ₀) (h₁ : a x₁ = b φ₁)
    (hfree : ∀ t ∈ Ioo φ₀ φ₁, b t ∉ a.range)
    (hret : β φ₁ ∈ connectedComponentIn (p ⁻¹' a.range) (β φ₀)) {K : Set F} (hK : IsClosed K)
    (hK₀ : a x₀ ∉ K) (hK₁ : a x₁ ∉ K) :
    ∃ γ : SimpleClosedCurve (𝓡 2) F, γ.range ⊆ U ∧
      γ.range ∩ K = (a.toFun '' Ioo x₀ x₁ ∪ b.toFun '' Ioo φ₀ φ₁) ∩ K ∧
      (∀ g : SimpleClosedCurve (𝓡 2) F, g.range ⊆ K → a.IsTransverse g → b.IsTransverse g →
        γ.IsTransverse g) ∧
      (IsPreconnected γ.rangeᶜ →
        ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ LoopHomotopic γ.toFun fun s => a (ε * s)) := by
  obtain ⟨A, ⟨hA0, hA⟩, -⟩ := hp.existsUnique_continuousMap_lifts
    ⟨a.toFun, a.contMDiff_toFun.continuous⟩ x₀ (β φ₀) (by rw [hβ]; exact h₀.symm)
  have hAa : ∀ u, p (A u) = a u := congrFun hA
  rw [← hA0, a.component_eq_range hp A.continuous hAa] at hret
  obtain ⟨v, hv⟩ := hret
  obtain ⟨m, hm⟩ := a.injective_mod v x₁ (by rw [← hAa, hv, hβ, h₁])
  obtain ⟨γ, hγU, hγK, hγt, j, -, hhom, hj⟩ := exists_surgery_loopHomotopic_pow o hU ha hb ht hp
    hs hβ hAa (m := m) hx hx' hφ hφ' hA0.symm (by rw [← hv, hm, add_sub_cancel_right]) hfree hK
    hK₀ hK₁
  refine ⟨γ, hγU, hγK, hγt, fun hsep => ?_⟩
  have hnull : ∀ z, ¬ LoopHomotopic γ.toFun fun _ => z := γ.not_loopHomotopic_const o hsep
  have hj0 : j ≠ 0 := fun h => hnull (a 0) (by simpa [h] using hhom)
  have := hj (.inl hnull)
  rcases (show j = 1 ∨ j = -1 by omega) with rfl | rfl
  · exact ⟨1, .inl rfl, by simpa using hhom⟩
  · exact ⟨-1, .inr rfl, by simpa using hhom⟩

end FurtherProofs.DInvariant.Canon
