/-
Regular isotopies of curves of a surface.
-/
import Canon.Lemmas.FurtherTheory.RogerYang.CurveLift
import Canon.Lemmas.FurtherTheory.RogerYang.Flip

/-!
# Links over isotopic curves

A regular isotopy of curves moves the links over them: heights that keep the strands apart at one
time do so at the times nearby.

## Main definitions and results

* `FurtherTheory.RogerYang.IsCurveFamily V K`: regular isotopies of curves.
* `FurtherTheory.RogerYang.IsCurveFamily.eventually_isLift`: heights serve at the times nearby.
* `FurtherTheory.RogerYang.IsCurveFamily.eventually_mk_eq`: the links are isotopic.
-/

open scoped Manifold ContDiff Topology
open Set Filter Skein Skein.KRel Skein.RogerYang

noncomputable section

namespace FurtherTheory.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {V : Set Sbar} {n m : ℕ} {K : Fin n ⊕ Fin m → ℝ → Sbar}

/-- A regular isotopy of curves: a smooth family of immersed curves, the arcs from puncture to
puncture, with finitely many multiple points at every time of `[0, 1]`. -/
structure IsCurveFamily (V : Set Sbar) (K : ℝ → Fin n ⊕ Fin m → ℝ → Sbar) : Prop where
  contMDiffOn : ∀ κ, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (fun q : ℝ × ℝ => K q.1 κ q.2)
    (univ ×ˢ coreDom (n := n) (m := m) κ)
  isShadow : ∀ u ∈ Icc (0 : ℝ) 1, IsShadow V (K u)
  finite : ∀ u ∈ Icc (0 : ℝ) 1, (multiplePoints (K u)).Finite

omit [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] in
/-- The heights are continuous. -/
theorem IsLift.continuousOn {H : Fin n ⊕ Fin m → ℝ → ℝ} {r : ℝ} (h : IsLift K H r)
    (κ : Fin n ⊕ Fin m) : ContinuousOn (H κ) (coreDom (n := n) (m := m) κ) := by
  cases κ
  · exact (h.contDiff _).continuous.continuousOn
  · exact (h.contDiffOn _).continuousOn

/-- Heights of the curves at one time serve at the times nearby. -/
theorem IsCurveFamily.eventually_isLift [T2Space Sbar] {K : ℝ → Fin n ⊕ Fin m → ℝ → Sbar}
    (hK : IsCurveFamily V K) {H : Fin n ⊕ Fin m → ℝ → ℝ} {r u₀ : ℝ} (hu₀ : u₀ ∈ Icc (0 : ℝ) 1)
    (h : IsLift (K u₀) H r) : ∀ᶠ u in 𝓝 u₀, u ∈ Icc (0 : ℝ) 1 → IsLift (K u) H r := by
  have key : ∀ κ κ', ∀ᶠ u in 𝓝 u₀, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      u ∈ Icc (0 : ℝ) 1 → K u κ q.1 = K u κ' q.2 →
        SameParam κ κ' q.1 q.2 ∨ 2 * r < |H κ q.1 - H κ' q.2| := by
    intro κ κ'
    let S := coreDom (n := n) (m := m) κ
    let S' := coreDom (n := n) (m := m) κ'
    have key : ∀ᶠ u in 𝓝 u₀, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, q ∈ S ×ˢ S' →
        u ∈ Icc (0 : ℝ) 1 → K u κ q.1 = K u κ' q.2 →
          SameParam κ κ' q.1 q.2 ∨ 2 * r < |H κ q.1 - H κ' q.2| := by
      refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
        (P := fun u q => q ∈ S ×ˢ S' → u ∈ Icc (0 : ℝ) 1 → K u κ q.1 = K u κ' q.2 →
          SameParam κ κ' q.1 q.2 ∨ 2 * r < |H κ q.1 - H κ' q.2|) ?_
      rintro ⟨t₀, t₀'⟩ ⟨ht₀, ht₀'⟩
      have hS : t₀ ∈ S := Icc_subset_coreDom κ ht₀
      have hS' : t₀' ∈ S' := Icc_subset_coreDom κ' ht₀'
      -- the curves and the heights are continuous
      let D : Set (ℝ × ℝ × ℝ) := univ ×ˢ S ×ˢ S'
      have hf : Tendsto (fun z : ℝ × ℝ × ℝ => K z.1 κ z.2.1) (𝓝[D] (u₀, t₀, t₀'))
          (𝓝 (K u₀ κ t₀)) :=
        ((hK.contMDiffOn κ).continuousOn (u₀, t₀) ⟨trivial, hS⟩).comp
          (f := fun z : ℝ × ℝ × ℝ => (z.1, z.2.1)) (s := D) (x := (u₀, t₀, t₀'))
          (by fun_prop) fun z hz => ⟨trivial, hz.2.1⟩
      have hg : Tendsto (fun z : ℝ × ℝ × ℝ => K z.1 κ' z.2.2) (𝓝[D] (u₀, t₀, t₀'))
          (𝓝 (K u₀ κ' t₀')) :=
        ((hK.contMDiffOn κ').continuousOn (u₀, t₀') ⟨trivial, hS'⟩).comp
          (f := fun z : ℝ × ℝ × ℝ => (z.1, z.2.2)) (s := D) (x := (u₀, t₀, t₀'))
          (by fun_prop) fun z hz => ⟨trivial, hz.2.2⟩
      have hh : Tendsto (fun z : ℝ × ℝ × ℝ => |H κ z.2.1 - H κ' z.2.2|) (𝓝[D] (u₀, t₀, t₀'))
          (𝓝 |H κ t₀ - H κ' t₀'|) :=
        (((h.continuousOn κ t₀ hS).comp (f := fun z : ℝ × ℝ × ℝ => z.2.1) (s := D)
          (x := (u₀, t₀, t₀')) (by fun_prop) fun z hz => hz.2.1).sub
          ((h.continuousOn κ' t₀' hS').comp (f := fun z : ℝ × ℝ × ℝ => z.2.2) (s := D)
            (x := (u₀, t₀, t₀')) (by fun_prop) fun z hz => hz.2.2)).abs
      by_cases he : K u₀ κ t₀ = K u₀ κ' t₀'
      · by_cases hs : SameParam κ κ' t₀ t₀'
        · obtain ⟨rfl, hs⟩ := hs
          obtain ⟨a, ha, hκ⟩ : ∃ a : ℤ, t₀' = t₀ + a ∧ (a = 0 ∨ κ.isLeft) := by
            rcases hs with rfl | ⟨hκ, a, rfl⟩
            · exact ⟨0, by simp, .inl rfl⟩
            · exact ⟨a, rfl, .inr hκ⟩
          obtain ⟨W, hW, hinj⟩ := exists_nhds_curve_inj (F := fun q : ℝ × ℝ => K q.1 κ q.2)
            (convex_coreDom κ) (p := (u₀, t₀)) hS
            ((hK.contMDiffOn κ (u₀, t₀) ⟨trivial, hS⟩).of_le (by simp))
            ((hK.isShadow u₀ hu₀).mfderivWithin_ne hS) (uniqueDiffOn_coreDom κ _ hS)
          have h1 : ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (u₀, t₀, t₀'), (z.1, z.2.1) ∈ W :=
            (by fun_prop : Continuous fun z : ℝ × ℝ × ℝ => (z.1, z.2.1)).continuousAt hW
          have h2 : ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (u₀, t₀, t₀'), (z.1, z.2.2 - a) ∈ W := by
            refine (by fun_prop : Continuous fun z : ℝ × ℝ × ℝ => (z.1, z.2.2 - a)).continuousAt ?_
            rwa [ha, add_sub_cancel_right]
          filter_upwards [h1, h2] with z hz1 hz2 hzD hzu hz
          have hsame : SameParam (n := n) (m := m) κ κ (z.2.2 - a) z.2.2 :=
            ⟨rfl, hκ.imp (fun h0 => by simp [h0]) fun h0 => ⟨h0, a, by ring⟩⟩
          have hmem : z.2.2 - a ∈ S := by
            rcases hκ with rfl | hκ
            · simpa using hzD.2
            · obtain ⟨i, rfl⟩ := Sum.isLeft_iff.1 hκ
              exact mem_univ _
          have h3 := hinj z.1 z.2.1 (z.2.2 - a) hz1 hz2 hzD.1 hmem
            (hz.trans ((hK.isShadow z.1 hzu).eq_of_sameParam hsame).symm)
          exact .inl (h3 ▸ hsame)
        · have h1 := hh.eventually (lt_mem_nhds (h.separated κ κ' t₀ hS t₀' hS' he hs))
          filter_upwards [eventually_nhdsWithin_iff.1 h1] with z hz hzD _ _
          exact .inr (hz ⟨trivial, hzD⟩)
      · have h1 := (hf.prodMk_nhds hg).eventually (isClosed_diagonal.isOpen_compl.mem_nhds he)
        filter_upwards [eventually_nhdsWithin_iff.1 h1] with z hz hzD _ hz'
        exact absurd hz' (hz ⟨trivial, hzD⟩)
    filter_upwards [key] with u hu q hq
    exact hu q hq ⟨Icc_subset_coreDom κ hq.1, Icc_subset_coreDom κ' hq.2⟩
  have key' := eventually_all.2 fun κ => eventually_all.2 (key κ)
  filter_upwards [key'] with u hu hu1
  refine ⟨h.pos, h.contDiff, h.periodic, h.contDiffOn, fun κ κ' t ht t' ht' e hs => ?_⟩
  obtain ⟨s, hs1, hts⟩ := exists_mem_Icc_sameParam κ ht
  obtain ⟨s', hs1', hts'⟩ := exists_mem_Icc_sameParam κ' ht'
  have hsh := hK.isShadow u hu1
  rcases hu κ κ' (s, s') ⟨hs1, hs1'⟩ hu1 (by
    rw [← hsh.eq_of_sameParam hts, ← hsh.eq_of_sameParam hts', e]) with h1 | h1
  · exact absurd ((hts.trans h1).trans hts'.symm) hs
  · rwa [← h.eq_of_sameParam hts, ← h.eq_of_sameParam hts'] at h1

/-- **Links over isotopic curves are isotopic**, at the times near a given one and at the same
heights. -/
theorem IsCurveFamily.eventually_mk_eq [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]
    {K : ℝ → Fin n ⊕ Fin m → ℝ → Sbar} (hK : IsCurveFamily V K) {H : Fin n ⊕ Fin m → ℝ → ℝ}
    {r u₀ : ℝ} (hu₀ : u₀ ∈ Icc (0 : ℝ) 1) (h : IsLift (K u₀) H r) :
    ∀ᶠ u in 𝓝[Icc 0 1] u₀, ∃ (hu : IsShadow V (K u)) (h' : IsLift (K u) H r),
      LinkClass.mk (h.link (hK.isShadow u₀ hu₀)) = LinkClass.mk (h'.link hu) := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hK.eventually_isLift hu₀ h)
  refine eventually_nhdsWithin_iff.2 ?_
  filter_upwards [Metric.ball_mem_nhds u₀ hε] with u hu hu1
  let k : ℝ → ℝ := fun s => (1 - s) * u₀ + s * u
  have hk : ContDiff ℝ ∞ k := by fun_prop
  have hk1 : ∀ s ∈ Icc (0 : ℝ) 1, k s ∈ Icc (0 : ℝ) 1 ∧ k s ∈ Metric.ball u₀ ε := fun s hs =>
    ⟨convex_Icc 0 1 hu₀ hu1 (sub_nonneg.2 hs.2) hs.1 (by ring),
      convex_ball u₀ ε (Metric.mem_ball_self hε) hu (sub_nonneg.2 hs.2) hs.1 (by ring)⟩
  have hl : ∀ s ∈ Icc (0 : ℝ) 1, IsLift (K (k s)) H r := fun s hs =>
    hball _ (hk1 s hs).2 (hk1 s hs).1
  refine ⟨hK.isShadow u hu1, hball u hu hu1, Quot.sound ⟨n, m, fun s => loopBands (K (k s)) H r,
    fun s => arcBands (K (k s)) H r, ⟨fun i => ?_, fun j => ?_⟩, fun s hs =>
      (hl s hs).isLinkParam (hK.isShadow _ (hk1 s hs).1), by simp [k, IsLift.link],
    by simp [k, IsLift.link]⟩⟩
  · have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ fun q : ℝ × ℝ => K q.1 (.inl i) q.2 := by
      have := hK.contMDiffOn (.inl i)
      rwa [coreDom_inl, univ_prod_univ, contMDiffOn_univ] at this
    exact contMDiff_verticalBand_family (γ := fun q : ℝ × ℝ => K (k q.1) (.inl i) q.2)
      (h1.comp (contMDiff_iff_contDiff.2 ((hk.comp contDiff_fst).prodMk contDiff_snd)))
      (h := fun q : ℝ × ℝ => H (.inl i) q.2) ((h.contDiff i).comp contDiff_snd)
      (r := fun _ => r) contDiff_const
  · have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ∞ (fun p : ℝ × ℝ × ℝ => K (k p.1) (.inr j) p.2.1)
        (univ ×ˢ bandRect) :=
      (hK.contMDiffOn (.inr j)).comp (contMDiff_iff_contDiff.2 ((hk.comp contDiff_fst).prodMk
        (contDiff_fst.comp contDiff_snd))).contMDiffOn fun p hp => ⟨trivial, hp.2.1⟩
    refine h1.prodMk (ContDiffOn.contMDiffOn ?_)
    exact ((h.contDiffOn j).comp (contDiff_fst.comp contDiff_snd).contDiffOn fun p hp => hp.2.1).add
      (ContDiff.contDiffOn (by fun_prop))

end FurtherTheory.RogerYang
