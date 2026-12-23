/-
Surfaces between links which change at different places.
-/
import Canon.Lemmas.Manifold.TimeChange
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Join
import Canon.Lemmas.RibbonGraph.SmoothStep
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Changes at different places

Two changes of a link at different places can be made in either order: the times of the changes are
moved independently.

## Main result

* `FurtherProofs.SingularCube.LinkGroups.exists_comm`
-/

open Set Filter Function Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.SingularCube

section Real

variable {a b ε : ℝ}

/-- **A delay**: an increasing function which moves the first half of an interval to the second. -/
theorem exists_delay (hε : 0 < ε) (hab : 2 * ε < b - a) : ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧
    (∀ t, 0 < deriv σ t) ∧ (∀ t ∉ Ioo a (2 * b - a), σ t = t) ∧
      ∀ t ∈ Icc (a + ε) (b - ε), σ t = t + (b - a) := by
  have hid : ∀ t : ℝ, 0 < deriv id t := fun t => by simp
  obtain ⟨τ, hτ, hτ', hτl, hτr⟩ := RibbonGraphB.exists_smooth_increasing_glue
    (contDiff_id (𝕜 := ℝ) (E := ℝ) (n := ∞)) (g := fun t => t + (b - a)) (by fun_prop) hid
    (fun t => by simp) (show a < a + ε by linarith) (by simp; linarith)
  obtain ⟨σ, hσ, hσ', hσl, hσr⟩ := RibbonGraphB.exists_smooth_increasing_glue hτ
    (contDiff_id (𝕜 := ℝ) (E := ℝ) (n := ∞)) hτ' hid (show b - ε < 2 * b - a by linarith)
    (by rw [hτr _ (by linarith)]; simp; linarith)
  refine ⟨σ, hσ, hσ', fun t ht => ?_, fun t ht => (hσl t ht.2).trans (hτr t ht.1)⟩
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at ht
  exact ht.elim (fun h => (hσl t (by linarith)).trans (hτl t h)) (hσr t)

/-- A change in the first half of an interval goes to the same change in the second half. -/
theorem iff_of_delay {σ : ℝ → ℝ} (hε : 0 < ε) (hab : 2 * ε < b - a) (hσ : StrictMono σ)
    (hσ₀ : ∀ t ∉ Ioo a (2 * b - a), σ t = t) (hσ₁ : ∀ t ∈ Icc (a + ε) (b - ε), σ t = t + (b - a))
    {P : ℝ → Prop} {p q : Prop} (hp : ∀ t ∈ Icc a (a + ε), P t ↔ p)
    (hq : ∀ t ∈ Icc (b - ε) b, P t ↔ q) {t : ℝ} (ht : t ∈ Icc a (2 * b - a)) :
    (if t ≤ b then P t else q) ↔ if σ t ≤ b then p else P (σ t + (a - b)) := by
  have ha : σ a = a := hσ₀ a (by simp)
  have hc : σ (2 * b - a) = 2 * b - a := hσ₀ _ (by simp)
  have h₁ : σ (a + ε) = a + ε + (b - a) := hσ₁ _ ⟨le_rfl, by linarith⟩
  have h₂ : σ (b - ε) = b - ε + (b - a) := hσ₁ _ ⟨by linarith, le_rfl⟩
  rcases le_total t (a + ε) with h | h
  · have := hσ.monotone h
    rw [if_pos (by linarith), hp t ⟨ht.1, h⟩]
    split_ifs with h'
    · rfl
    · exact (hp _ ⟨by linarith, by linarith⟩).symm
  rcases le_total t (b - ε) with h' | h'
  · rw [if_pos (by linarith), hσ₁ t ⟨h, h'⟩, if_neg (by linarith)]
    exact iff_of_eq (congrArg P (by ring))
  · have h₃ := hσ.monotone h'
    have h₄ := hσ.monotone ht.2
    rw [if_neg (show ¬σ t ≤ b by linarith), hq (σ t + (a - b)) ⟨by linarith, by linarith⟩]
    split_ifs with h''
    · exact hq t ⟨h', h''⟩
    · rfl

/-- Two changes in either order, at a place where only the first one happens. -/
theorem mem_joinSurface_iff_of_delay {Y : Type*} {L L₁ : Set Y} {σ : ℝ → ℝ} (hε : 0 < ε)
    (hab : 2 * ε < b - a) (hσ : StrictMono σ) (hσ₀ : ∀ t ∉ Ioo a (2 * b - a), σ t = t)
    (hσ₁ : ∀ t ∈ Icc (a + ε) (b - ε), σ t = t + (b - a)) {D₁ D₂ D₁' D₂' : Set (ℝ × Y)} {y : Y}
    (h₀ : ∀ t ∈ Icc a (a + ε), (t, y) ∈ D₁ ↔ y ∈ L)
    (h₁ : ∀ t ∈ Icc (b - ε) b, (t, y) ∈ D₁ ↔ y ∈ L₁)
    (h : ∀ t ∈ Icc a b, ((t, y) ∈ D₂ ↔ y ∈ L) ∧ ((t, y) ∈ D₂' ↔ y ∈ L₁) ∧
      ((t, y) ∈ D₁ ↔ (t, y) ∈ D₁')) {t : ℝ} (ht : t ∈ Icc a (2 * b - a)) :
    (t, y) ∈ joinSurface D₁ D₂' b (a - b) ↔ (σ t, y) ∈ joinSurface D₂ D₁' b (a - b) := by
  have hl := hσ.monotone ht.1
  have hr := hσ.monotone ht.2
  rw [hσ₀ a (by simp)] at hl
  rw [hσ₀ (2 * b - a) (by simp)] at hr
  refine Iff.trans ?_ ((iff_of_delay hε hab hσ hσ₀ hσ₁ h₀ h₁ ht).trans ?_)
  · split_ifs with htb
    · exact mem_joinSurface_of_le (p := (t, y)) htb
    · exact (mem_joinSurface_of_lt (p := (t, y)) (not_le.1 htb)).trans
        (h _ ⟨by linarith, by linarith [ht.2]⟩).2.1
  · split_ifs with htb
    · exact (h _ ⟨hl, htb⟩).1.symm.trans (mem_joinSurface_of_le (p := (σ t, y)) htb).symm
    · exact (h _ ⟨by linarith, by linarith⟩).2.2.trans
        (mem_joinSurface_of_lt (p := (σ t, y)) (not_le.1 htb)).symm

end Real

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {U L₀ L L' L₁ L₂ : Set Y} {a b : ℝ}

/-- Two changes at different places, one after the other, have no closed components. -/
theorem IsSurface.join_of_disjoint {A A' : Set Y} (hAA' : Disjoint A A') {D D' : Set (ℝ × Y)}
    {a' b' s : ℝ} (h : IsSurface U L₀ D a b L L₁) (h' : IsSurface U L₀ D' a' b' L₁ L')
    (hs : b + s = a') (hD : ∀ t ∈ Icc a b, ∀ y ∉ A, (t, y) ∈ D ↔ y ∈ L)
    (hD' : ∀ t ∈ Icc a' b', ∀ y ∉ A', (t, y) ∈ D' ↔ y ∈ L₁) :
    IsSurface U L₀ (joinSurface D D' b s) a (b' - s) L L' := by
  have h₁ := h.join_left h' hs
  have h₂ := h.join_right h' hs
  refine h.join h' hs fun B hB hB' hBD => ?_
  set K := joinSurface D D' b s ∩ Icc a (b' - s) ×ˢ univ with hK
  -- a segment in the surface stays in a component
  have hseg : ∀ {y : Y} {p q t : ℝ}, (∀ u ∈ Icc p q, (u, y) ∈ K) → t ∈ Icc p q → (t, y) ∈ B →
      ∀ u ∈ Icc p q, (u, y) ∈ B := fun {y p q t} hpq ht htB u hu => by
    by_contra huB
    have hS : IsPreconnected ((fun u : ℝ => (u, y)) '' Icc p q) :=
      isPreconnected_Icc.image _ (by fun_prop)
    obtain ⟨z, -, hz, hz'⟩ := isPreconnected_closed_iff.1 hS B (K \ B) hB hB'
      (by
        rintro _ ⟨v, hv, rfl⟩
        by_cases hvB : (v, y) ∈ B
        exacts [Or.inl hvB, Or.inr ⟨hpq v hv, hvB⟩])
      ⟨_, mem_image_of_mem _ ht, htB⟩ ⟨_, mem_image_of_mem _ hu, hpq u hu, huB⟩
    exact hz'.2 hz
  have hK₁ : ∀ {u y}, u ∈ Icc a b → ((u, y) ∈ K ↔ (u, y) ∈ D) := fun {u y} hu =>
    (and_iff_left ⟨⟨hu.1, hu.2.trans h₂.lt.le⟩, trivial⟩).trans (mem_joinSurface_of_le (p := (u, y))
      hu.2)
  have hK₂ : ∀ {u y}, u ∈ Icc b (b' - s) → ((u, y) ∈ K ↔ (u + s, y) ∈ D') := fun {u y} hu =>
    (and_iff_left ⟨⟨h₁.lt.le.trans hu.1, hu.2⟩, trivial⟩).trans
      (interior_subset (h.mem_interior_joinSurface_of_ge h' hs hu.1) y)
  have hmem : ∀ {p}, p ∈ B → p ∈ K := fun {p} hp =>
    ⟨(hBD hp).1, Ioo_subset_Icc_self (hBD hp).2.1, trivial⟩
  -- in the first half a component lies over `A`, in the second over `A'`
  have hA : ∀ {t y}, (t, y) ∈ B → t ≤ b → y ∈ A := fun {t y} ht htb => by
    by_contra hy
    have hta := (hBD ht).2.1.1
    have hI : ∀ {u}, u ∈ Icc a t → u ∈ Icc a b := fun hu => ⟨hu.1, hu.2.trans htb⟩
    have hL : y ∈ L := (hD t ⟨hta.le, htb⟩ y hy).1 ((hK₁ ⟨hta.le, htb⟩).1 (hmem ht))
    exact (hBD (hseg (fun u hu => (hK₁ (hI hu)).2 ((hD u (hI hu) y hy).2 hL))
      (right_mem_Icc.2 hta.le) ht a (left_mem_Icc.2 hta.le))).2.1.1.false
  have hA' : ∀ {t y}, (t, y) ∈ B → b ≤ t → y ∈ A' := fun {t y} ht htb => by
    by_contra hy
    have hta := (hBD ht).2.1.2
    have hI : ∀ {u}, u ∈ Icc t (b' - s) → u ∈ Icc b (b' - s) := fun hu => ⟨htb.trans hu.1, hu.2⟩
    have hI' : ∀ {u}, u ∈ Icc b (b' - s) → u + s ∈ Icc a' b' := fun hu =>
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hL : y ∈ L₁ := (hD' _ (hI' ⟨htb, hta.le⟩) y hy).1 ((hK₂ ⟨htb, hta.le⟩).1 (hmem ht))
    exact (hBD (hseg (fun u hu => (hK₂ (hI hu)).2 ((hD' _ (hI' (hI hu)) y hy).2 hL))
      (left_mem_Icc.2 hta.le) ht _ (right_mem_Icc.2 hta.le))).2.1.2.false
  have hb : ∀ {t y}, (t, y) ∈ B → t ≠ b := fun {t y} ht htb =>
    hAA'.le_bot ⟨hA ht htb.le, hA' ht htb.ge⟩
  have hB₁ : B ∩ Iic b ×ˢ univ = ∅ := by
    refine h₁.eq_empty (hB.inter (isClosed_Iic.prod isClosed_univ)) ?_ fun p hp =>
      ⟨(hBD hp.1).1, ⟨(hBD hp.1).2.1.1, lt_of_le_of_ne hp.2.1 (hb hp.1)⟩, trivial⟩
    convert hB'.inter (isClosed_Iic (a := b).prod isClosed_univ) using 1
    exact Set.ext fun p => ⟨fun ⟨⟨hp, hpb, _⟩, hpB⟩ => ⟨⟨⟨hp, ⟨hpb.1, hpb.2.trans h₂.lt.le⟩,
      trivial⟩, fun h => hpB ⟨h, hpb.2, trivial⟩⟩, hpb.2, trivial⟩,
        fun ⟨⟨⟨hp, hpa, _⟩, hpB⟩, hpb⟩ => ⟨⟨hp, ⟨hpa.1, hpb.1⟩, trivial⟩, fun h => hpB h.1⟩⟩
  have hB₂ : B ∩ Ici b ×ˢ univ = ∅ := by
    refine h₂.eq_empty (hB.inter (isClosed_Ici.prod isClosed_univ)) ?_ fun p hp =>
      ⟨(hBD hp.1).1, ⟨lt_of_le_of_ne hp.2.1 (hb hp.1).symm, (hBD hp.1).2.1.2⟩, trivial⟩
    convert hB'.inter (isClosed_Ici (a := b).prod isClosed_univ) using 1
    exact Set.ext fun p => ⟨fun ⟨⟨hp, hpb, _⟩, hpB⟩ => ⟨⟨⟨hp, ⟨h₁.lt.le.trans hpb.1, hpb.2⟩,
      trivial⟩, fun h => hpB ⟨h, hpb.1, trivial⟩⟩, hpb.1, trivial⟩,
        fun ⟨⟨⟨hp, hpa, _⟩, hpB⟩, hpb⟩ => ⟨⟨hp, ⟨hpb.1, hpa.2⟩, trivial⟩, fun h => hpB h.1⟩⟩
  refine eq_empty_of_forall_notMem fun p hp => ?_
  rcases le_total p.1 b with hpb | hpb
  exacts [hB₁.subset ⟨hp, hpb, trivial⟩, hB₂.subset ⟨hp, hpb, trivial⟩]

section Exchange

variable [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [SigmaCompactSpace Y]

/-- A change of the time over a closed set, which is nothing on another one. -/
theorem exists_diffeomorph_delay {c : ℝ} {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hσ' : ∀ t, 0 < deriv σ t) (hσ₀ : ∀ t ∉ Ioo a c, σ t = t) {A B : Set Y} (hA : IsClosed A)
    (hB : IsClosed B) (hAB : Disjoint A B) :
    ∃ j : (ℝ × Y) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × Y),
      (∀ p, (j p).2 = p.2 ∧ ((j p).1 ∈ Icc a c ↔ p.1 ∈ Icc a c)) ∧
        (∀ p, p.1 ∉ Ioo a c ∨ p.2 ∈ B → j p = p) ∧ ∀ p, p.2 ∈ A → j p = (σ p.1, p.2) := by
  obtain ⟨f, hf₀, hf₁, hf⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) (𝓡 3) hB hA hAB.symm
  let τ : Y × ℝ → ℝ := fun q => q.2 + f q.1 * (σ q.2 - q.2)
  have hτ : ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ τ :=
    contMDiff_snd.add ((f.contMDiff.comp contMDiff_fst).mul
      ((hσ.contMDiff.comp contMDiff_snd).sub contMDiff_snd))
  have hd : ∀ y t, HasDerivAt (fun t => τ (y, t)) (1 + f y * (deriv σ t - 1)) t := fun y t =>
    (hasDerivAt_id t).add ((((hσ.differentiable (by simp)) t).hasDerivAt.sub
      (hasDerivAt_id t)).const_mul (f y))
  have hτ' : ∀ y t, 0 < deriv (fun t => τ (y, t)) t := fun y t => by
    rw [(hd y t).deriv]
    have h₁ := mul_nonneg (hf y).1 (hσ' t).le
    rcases (hf y).2.eq_or_lt with h | h
    · rw [h]
      linarith [hσ' t]
    · linarith
  have hout : ∀ y, ∀ t ∉ Ioo a c, τ (y, t) = t := fun y t ht => by simp [τ, hσ₀ t ht]
  have hs : ∀ y, Surjective fun t => τ (y, t) := fun y => by
    refine Continuous.surjective (continuous_iff_continuousAt.2 fun t => (hd y t).continuousAt)
      (tendsto_id.congr' ?_) (tendsto_id.congr' ?_)
    · filter_upwards [eventually_ge_atTop c] with t ht using (hout y t fun h => h.2.not_ge ht).symm
    · filter_upwards [eventually_le_atBot a] with t ht using (hout y t fun h => h.1.not_ge ht).symm
  obtain ⟨j, hj⟩ := exists_diffeomorph_time hτ hτ' hs
  refine ⟨j, fun p => ⟨by rw [hj], ?_⟩, fun p hp => ?_, fun p hp => ?_⟩
  · have hm : StrictMono fun t => τ (p.2, t) := strictMono_of_deriv_pos (hτ' p.2)
    have ha := hm.le_iff_le (a := a) (b := p.1)
    have hc := hm.le_iff_le (a := p.1) (b := c)
    rw [hout p.2 a (by simp)] at ha
    rw [hout p.2 c (by simp)] at hc
    rw [hj]
    exact and_congr ha hc
  · rw [hj]
    refine Prod.ext (hp.elim (hout _ _) fun h => ?_) rfl
    simp [τ, show f p.2 = 0 from hf₀ h]
  · rw [hj]
    simp [τ, show f p.2 = 1 from hf₁ hp]

/-- **Changes at different places** can be exchanged.  The surfaces `D₁`, `D₁'` change only over
`A`, and there they are the same; the surfaces `D₂`, `D₂'` change only over `A'`. -/
theorem LinkGroups.exists_comm (T : LinkGroups U L₀) {A A' : Set Y} (hA : IsClosed A)
    (hA' : IsClosed A') (hAA' : Disjoint A A') (hAU : Disjoint A (closure U))
    (hAU' : Disjoint A' (closure U)) {D₁ D₂ D₁' D₂' : Set (ℝ × Y)} {a b : ℝ}
    {L L₁ L₂ L' : Set Y} {m₁ : T.Group L →+ T.Group L₁} {m₂ : T.Group L →+ T.Group L₂}
    {m₁' : T.Group L₂ →+ T.Group L'} {m₂' : T.Group L₁ →+ T.Group L'}
    (h₁ : T.IsMap D₁ a b L L₁ m₁) (h₂ : T.IsMap D₂ a b L L₂ m₂) (h₁' : T.IsMap D₁' a b L₂ L' m₁')
    (h₂' : T.IsMap D₂' a b L₁ L' m₂')
    (hD₁ : ∀ t ∈ Icc a b, ∀ y, (y ∉ A → ((t, y) ∈ D₁ ↔ y ∈ L) ∧ ((t, y) ∈ D₁' ↔ y ∈ L₂)) ∧
      (y ∉ A' → ((t, y) ∈ D₁ ↔ (t, y) ∈ D₁')))
    (hD₂ : ∀ t ∈ Icc a b, ∀ y, (y ∉ A' → ((t, y) ∈ D₂ ↔ y ∈ L) ∧ ((t, y) ∈ D₂' ↔ y ∈ L₁)) ∧
      (y ∉ A → ((t, y) ∈ D₂ ↔ (t, y) ∈ D₂'))) :
    ∃ s : ℤˣ, ∀ x, m₂' (m₁ x) = s • m₁' (m₂ x) := by
  have s₁ := T.isSurface h₁
  have s₂ := T.isSurface h₂
  have hlt := s₁.lt
  have hc : b - (a - b) = 2 * b - a := by ring
  obtain ⟨e, he, hel⟩ := Metric.eventually_nhds_iff.1 (s₁.eventually_left.and s₂.eventually_left)
  obtain ⟨e', he', her⟩ := Metric.eventually_nhds_iff.1
    (s₁.eventually_right.and s₂.eventually_right)
  obtain ⟨ε, hε, hεm⟩ := exists_between (lt_min (half_pos (sub_pos.2 hlt)) (lt_min he he'))
  obtain ⟨hab, hεe, hεe'⟩ : ε < (b - a) / 2 ∧ ε < e ∧ ε < e' := by simpa using hεm
  have hab : 2 * ε < b - a := by linarith
  have hl : ∀ t ∈ Icc a (a + ε), _ := fun t ht => hel (y := t) (by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2])
  have hr : ∀ t ∈ Icc (b - ε) b, _ := fun t ht => her (y := t) (by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2])
  obtain ⟨σ, hσ, hσ', hσ₀, hσ₁⟩ := exists_delay hε hab
  have hσm : StrictMono σ := strictMono_of_deriv_pos hσ'
  obtain ⟨m, hm, u, hu⟩ := T.exists_isMap_join h₁ h₂' (add_sub_cancel b a)
    (s₁.join_of_disjoint hAA' (T.isSurface h₂') (add_sub_cancel b a)
      (fun t ht y hy => ((hD₁ t ht y).1 hy).1) fun t ht y hy => ((hD₂ t ht y).1 hy).2)
  obtain ⟨m', hm', u', hu'⟩ := T.exists_isMap_join h₂ h₁' (add_sub_cancel b a)
    (s₂.join_of_disjoint hAA'.symm (T.isSurface h₁') (add_sub_cancel b a)
      (fun t ht y hy => ((hD₂ t ht y).1 hy).1) fun t ht y hy => ((hD₁ t ht y).1 hy).2)
  rw [hc] at hm hm'
  obtain ⟨j, hj, hj₀, hjA⟩ := exists_diffeomorph_delay hσ hσ' hσ₀ hA (hA'.union isClosed_closure)
    (hAA'.union_right hAU)
  obtain ⟨j', hj', hj₀', hjA'⟩ := exists_diffeomorph_delay hσ hσ' hσ₀ hA'
    (hA.union isClosed_closure) (hAA'.symm.union_right hAU')
  set E := joinSurface D₁ D₂' b (a - b)
  set E' := joinSurface D₂ D₁' b (a - b)
  have hE : ∀ {p : ℝ × Y}, p.1 ∈ Icc a (2 * b - a) → (p.2 ∈ A → (p ∈ E ↔ (σ p.1, p.2) ∈ E')) ∧
      (p.2 ∈ A' → (p ∈ E' ↔ (σ p.1, p.2) ∈ E)) ∧
        (p.2 ∉ A → p.2 ∉ A' → (p ∈ E ↔ p.2 ∈ L) ∧ (p ∈ E' ↔ p.2 ∈ L)) := fun {p} hp => by
    refine ⟨fun hy => ?_, fun hy => ?_, fun hy hy' => ?_⟩
    · have hy' := fun h => hAA'.le_bot ⟨hy, h⟩
      exact mem_joinSurface_iff_of_delay hε hab hσm hσ₀ hσ₁ (fun t ht => (hl t ht).1 p.2)
        (fun t ht => (hr t ht).1 p.2) (fun t ht => ⟨((hD₂ t ht _).1 hy').1,
          ((hD₂ t ht _).1 hy').2, (hD₁ t ht _).2 hy'⟩) hp
    · have hy' := fun h => hAA'.le_bot ⟨h, hy⟩
      exact mem_joinSurface_iff_of_delay hε hab hσm hσ₀ hσ₁ (fun t ht => (hl t ht).2 p.2)
        (fun t ht => (hr t ht).2 p.2) (fun t ht => ⟨((hD₁ t ht _).1 hy').1,
          ((hD₁ t ht _).1 hy').2, (hD₂ t ht _).2 hy'⟩) hp
    · have hb := right_mem_Icc.2 hlt.le
      have hL₁ := (s₁.eventually_right.self_of_nhds p.2).symm.trans ((hD₁ b hb _).1 hy).1
      have hL₂ := (s₂.eventually_right.self_of_nhds p.2).symm.trans ((hD₂ b hb _).1 hy').1
      rcases le_or_gt p.1 b with h | h
      · exact ⟨(mem_joinSurface_of_le h).trans ((hD₁ _ ⟨hp.1, h⟩ _).1 hy).1,
          (mem_joinSurface_of_le h).trans ((hD₂ _ ⟨hp.1, h⟩ _).1 hy').1⟩
      · have hI : p.1 + (a - b) ∈ Icc a b := ⟨by linarith, by linarith [hp.2]⟩
        exact ⟨(mem_joinSurface_of_lt h).trans (((hD₂ _ hI _).1 hy').2.trans hL₁),
          (mem_joinSurface_of_lt h).trans (((hD₁ _ hI _).1 hy).2.trans hL₂)⟩
  have hfix : ∀ p : ℝ × Y, p.1 ∉ Ioo a (2 * b - a) ∨ p.2 ∈ U → j'.symm (j p) = p := fun p hp => by
    have hp' : p.1 ∉ Ioo a (2 * b - a) ∨ p.2 ∈ closure U := hp.imp_right fun h => subset_closure h
    conv_rhs => rw [← j'.symm_apply_apply p, hj₀' p (hp'.imp_right Or.inr)]
    rw [hj₀ p (hp'.imp_right Or.inr)]
  have hmem : ∀ p : ℝ × Y, p.1 ∈ Icc a (2 * b - a) → (p ∈ E ↔ j'.symm (j p) ∈ E') := fun p hp => by
    have hq := j'.apply_symm_apply (j p)
    generalize j'.symm (j p) = q at hq ⊢
    have hqp : q.2 = p.2 := by rw [← (hj' q).1, hq, (hj p).1]
    have hqI : q.1 ∈ Icc a (2 * b - a) := by rw [← (hj' q).2, hq, (hj p).2]; exact hp
    by_cases h : p.2 ∈ A
    · rw [hjA p h, hj₀' q (Or.inr (Or.inl (hqp ▸ h)))] at hq
      exact hq ▸ (hE hp).1 h
    by_cases h' : p.2 ∈ A'
    · rw [hj₀ p (Or.inr (Or.inl h')), hjA' q (hqp ▸ h')] at hq
      exact hq ▸ ((hE hqI).2.1 (hqp ▸ h')).symm
    · exact ((hE hp).2.2 h h').1.trans (hqp ▸ ((hE hqI).2.2 (hqp ▸ h) (hqp ▸ h')).2.symm)
  obtain ⟨s, hs⟩ := T.exists_eq_of_diffeomorph (j.trans j'.symm) hm hm' hfix hmem
  refine ⟨u * s * u', fun x => ?_⟩
  rw [hu, hu', hs, smul_smul, smul_smul, mul_assoc (u * s), Int.units_mul_self, mul_one, mul_assoc,
    Int.units_mul_self, mul_one]

end Exchange

end FurtherProofs.SingularCube
