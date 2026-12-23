/-
The arcs about a positive triple point carry the double points of a positive third move.
-/
import Canon.Lemmas.FloerLinks.DiscArcs.Proofs.EventLinks

/-!
# The shapes about a positive triple point

At a triple point of a moving link with positive signs, over every small round disc about the
point the link lies at times near in three arcs.  Off that time each two of them have one double
point, the higher branch the same as at the triple point and the signs those there, and on each
arc the two double points come in opposite orders before and after.

## Main results

* `FloerLinks.DiscArcs.hasEventShapes_of_isTripleAt`: the statement.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace FloerLinks.DiscArcs

variable {F : Canon.CurveFamily} {s : ℝ}

/-- Differences that are not zero and have one whole part have one sign. -/
theorem opposite_orders {x y x' y' : ℝ} (h : x ≠ y) (h' : x' ≠ y')
    (hf : ⌊y - x⌋ = ⌊x' - y'⌋) : x < y ∧ y' < x' ∨ y < x ∧ x' < y' := by
  rcases h.lt_or_gt with hlt | hlt
  · refine .inl ⟨hlt, lt_of_le_of_ne (sub_nonneg.1 (Int.floor_nonneg.1 ?_)) h'.symm⟩
    rw [← hf]
    exact Int.floor_nonneg.2 (sub_nonneg.2 hlt.le)
  · refine .inr ⟨hlt, sub_neg.1 (not_le.1 fun hle => ?_)⟩
    have h₁ := Int.floor_nonneg.2 hle
    rw [← hf] at h₁
    linarith [Int.floor_nonneg.1 h₁]

/-- Orders of numbers pass to their translates scaled by a positive factor. -/
theorem opposite_orders_scale {x y x' y' c d : ℝ} (hd : 0 < d)
    (h : x < y ∧ y' < x' ∨ y < x ∧ x' < y') :
    d * (x + c) < d * (y + c) ∧ d * (y' + c) < d * (x' + c) ∨
      d * (y + c) < d * (x + c) ∧ d * (x' + c) < d * (y' + c) := by
  simpa only [mul_lt_mul_iff_of_pos_left hd, add_lt_add_iff_right] using h

/-- A bound below which no parameters that differ at a time come together up to whole turns. -/
theorem exists_sep {C : Type*} [Finite C] (P : C → Fin F.numComponents × ℝ) {n : ℕ}
    (pt : Fin n → Fin F.numComponents × ℝ) :
    ∃ ρ > 0, ρ < 1 / 4 ∧ ∀ x q, (P x).1 = (pt q).1 → ¬ Canon.SameParam (P x) (pt q) →
      ∀ k : ℤ, 2 * ρ < |(pt q).2 - (P x).2 - k| := by
  have h₁ : ∀ x q, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), (P x).1 = (pt q).1 →
      ¬ Canon.SameParam (P x) (pt q) → ∀ k : ℤ, 2 * ρ < |(pt q).2 - (P x).2 - k| := fun x q => by
    by_cases h : (P x).1 = (pt q).1 ∧ ¬ Canon.SameParam (P x) (pt q)
    · obtain ⟨δ, hδ, hle⟩ := exists_pos_le_abs_sub (d := (pt q).2 - (P x).2) fun k e =>
        h.2 ⟨h.1, k, by linarith⟩
      filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with ρ hρ _ _ k
      linarith [hle k, hρ.2]
    · exact Eventually.of_forall fun ρ h1 h2 => absurd ⟨h1, h2⟩ h
  obtain ⟨ρ, ⟨hρ, hρ4⟩, h⟩ := ((Filter.eventually_of_mem (Ioo_mem_nhdsGT
      (by norm_num : (0 : ℝ) < 1 / 4)) fun ρ hρ => (hρ : ρ ∈ Ioo (0 : ℝ) (1 / 4))).and
    (eventually_all.2 fun x => eventually_all.2 (h₁ x))).exists
  exact ⟨ρ, hρ, hρ4, h⟩

/-- **A positive triple point has the shapes of a positive third move.** -/
theorem hasEventShapes_of_isTripleAt {a b c : Fin F.numComponents × ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (h : F.IsTripleAt s a b c)
    (hpos : CyclicThird.IsPositiveSigns (F.cross s a b) (F.cross s a c) (F.cross s b c)) :
    HasEventShapes F s (F.plane a.1 (s, a.2)) := by
  classical
  obtain ⟨C, _, _, P, c₁, c₂, c₃, ⟨h₁₂, h₂₃, h₁₃⟩, htrack, hπ₀, hsplit, -, ⟨hsa, hsb, hsc⟩, G,
    hG, hlist, -, hsign, hfloor⟩ := h.exists_slide (Ioo_subset_Icc_self hs)
  obtain ⟨r₁, r₂, r₃, r₄, r₅, r₆, -⟩ :=
    Canon.LinkDiagram.triangleVisits_apply h₁₂ h₂₃ h₁₃
  set π := Canon.LinkDiagram.triangleVisits c₁ c₂ c₃
  have hA : P s (c₂, true) = P s (c₁, true) := by rw [← hπ₀ (c₁, true), r₁]
  have hB : P s (c₃, true) = P s (c₁, false) := by rw [← hπ₀ (c₁, false), r₃]
  have hC : P s (c₃, false) = P s (c₂, false) := by rw [← hπ₀ (c₂, false), r₅]
  set pt : Fin 3 → Fin F.numComponents × ℝ := ![a, b, c]
  set I : Fin 3 → Fin F.numComponents := fun q => (pt q).1
  set p : Fin 3 → ℝ := fun q => (pt q).2
  obtain ⟨ρ, hρ, hρ4, hsep⟩ := exists_sep (P s) pt
  have hsame : ∀ q q', Canon.SameParam (I q, p q) (I q', p q') → q = q' := by
    intro q q' hq
    fin_cases q <;> fin_cases q' <;> first
      | rfl
      | exact absurd hq h.isMeeting_top_middle.2
      | exact absurd hq.symm h.isMeeting_top_middle.2
      | exact absurd hq h.isMeeting_top_bottom.2
      | exact absurd hq.symm h.isMeeting_top_bottom.2
      | exact absurd hq h.isMeeting_middle_bottom.2
      | exact absurd hq.symm h.isMeeting_middle_bottom.2
  have hat : ∀ q, F.plane (I q) (s, p q) = F.plane a.1 (s, a.2) := fun q => by
    fin_cases q
    exacts [rfl, h.isMeeting_top_middle.1.symm, h.isMeeting_top_bottom.1.symm]
  obtain ⟨r₀, hr₀, harcs⟩ := exists_eventArcs hs (I := I) (p := p) (fun j t hjt => by
      by_cases hj : Canon.SameParam a (j, t)
      · exact ⟨0, hj⟩
      rcases h.sameParam_of_isMeeting (j, t) ⟨hjt.symm, hj⟩ with hq | hq
      exacts [⟨1, hq⟩, ⟨2, hq⟩]) hat hsame
    (fun q => eventually_radialSpeed_pos (hat q) (h.immersed _ _)) hρ
  refine ⟨r₀, hr₀, fun r hr => ?_⟩
  obtain ⟨lo, hi, η, ε, hη, hε, hball, hcont, harc⟩ := harcs r hr
  -- the times at which the followed parameters are close to those of the triple point
  obtain ⟨η', hη', hgood⟩ : ∃ η' > 0, ∀ τ ∈ Metric.ball s η', τ ∈ Metric.ball s η ∧ τ ∈ G ∧
      ∀ x, |(P τ x).2 - (P s x).2| < ρ ∧ |(P τ x).2 - (P s x).2| < ε := by
    have hev : ∀ᶠ τ in 𝓝 s, τ ∈ Metric.ball s η ∧ τ ∈ G ∧
        ∀ x, |(P τ x).2 - (P s x).2| < ρ ∧ |(P τ x).2 - (P s x).2| < ε :=
      Eventually.and (Metric.ball_mem_nhds s hη) (Eventually.and hG (eventually_all.2 fun x =>
        ((((htrack.differentiableAt x).continuousAt.sub continuousAt_const).abs).eventually
          (gt_mem_nhds (by simpa using hρ))).and
        ((((htrack.differentiableAt x).continuousAt.sub continuousAt_const).abs).eventually
          (gt_mem_nhds (by simpa using hε)))))
    obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 hev
    exact ⟨δ, hδ, fun τ hτ => hb hτ⟩
  refine ⟨3, I, lo, hi, η', hη', fun q => ⟨(hcont q).1.mono fun τ hτ => (hgood τ hτ).1,
    (hcont q).2.mono fun τ hτ => (hgood τ hτ).1⟩,
    fun τ hτ hτI => (harc τ (hgood τ hτ).1 hτI).1, ?_⟩
  have hwho : ∀ (d : C) (β : Bool) (q : Fin 3), Canon.SameParam (P s (d, β)) (pt q) →
      (q = 0 ∧ ((d, β) = (c₁, true) ∨ (d, β) = (c₂, true))) ∨
      (q = 1 ∧ ((d, β) = (c₁, false) ∨ (d, β) = (c₃, true))) ∨
      (q = 2 ∧ ((d, β) = (c₂, false) ∨ (d, β) = (c₃, false))) := by
    intro d β q hq
    fin_cases q
    · exact .inl ⟨rfl, r₁ ▸ hsplit _ _ (hsa.trans hq.symm)⟩
    · exact .inr (.inl ⟨rfl, r₃ ▸ hsplit _ _ (hsb.trans hq.symm)⟩)
    · exact .inr (.inr ⟨rfl, r₅ ▸ hsplit _ _ (hsc.trans hq.symm)⟩)
  obtain ⟨ea, kT, hkT⟩ := id hsa
  obtain ⟨eb, kM, hkM⟩ := id hsb
  obtain ⟨ec, kB, hkB⟩ := id hsc
  have h2π := Real.two_pi_pos
  -- the parameter on an arc of a followed parameter
  have hlift : ∀ τ ∈ Metric.ball s η', τ ∈ Icc (0 : ℝ) 1 → ∀ x q (k : ℤ), (P s x).1 = I q →
      p q = (P s x).2 + k →
      2 * Real.pi * ((P τ x).2 + k) ∈ Icc (lo q τ) (hi q τ) ∧
      F.plane (P τ x).1 (τ, (P τ x).2) = F.plane (I q) (τ, (P τ x).2 + k) ∧
      F.height (P τ x).1 (τ, (P τ x).2) = F.height (I q) (τ, (P τ x).2 + k) ∧
      Canon.SameParam (P τ x) (I q, (P τ x).2 + k) ∧
      ∀ t, 2 * Real.pi * t ∈ Icc (lo q τ) (hi q τ) → Canon.SameParam (P τ x) (I q, t) →
        t = (P τ x).2 + k := by
    intro τ hτ hτI x q k he hk
    obtain ⟨hτη, -, hclose⟩ := hgood τ hτ
    obtain ⟨b₁, b₂, b₃, b₄⟩ := (harc τ hτη hτI).2 q
    obtain ⟨c₁', c₂'⟩ := hclose x
    rw [abs_lt] at c₁' c₂'
    have e : (P τ x).1 = I q := (htrack.comp τ x).trans he
    refine ⟨⟨b₂.le.trans (mul_le_mul_of_nonneg_left (by linarith) h2π.le),
      le_trans (mul_le_mul_of_nonneg_left (by linarith) h2π.le) b₃.le⟩,
      by rw [e, F.plane_add_int], by rw [e, F.height_add_int], ⟨e, k, rfl⟩, fun t ht hsp => ?_⟩
    have ht₁ : p q - ρ < t := lt_of_mul_lt_mul_left (b₁.trans_le ht.1) h2π.le
    have ht₂ : t < p q + ρ := lt_of_mul_lt_mul_left (ht.2.trans_lt b₄) h2π.le
    exact Canon.eq_of_sameParam_of_mem_window (i := I q) (i' := I q) (l := p q - ρ) (r := p q + ρ)
      ⟨ht₁.le, ht₂.le⟩ ⟨by linarith, by linarith⟩ (by linarith)
      (hsp.symm.trans ⟨e, k, rfl⟩)
  have haT : (P s (c₂, true)).1 = I 0 ∧ p 0 = (P s (c₂, true)).2 + kT := hA.symm ▸ ⟨ea, hkT⟩
  have hbM : (P s (c₃, true)).1 = I 1 ∧ p 1 = (P s (c₃, true)).2 + kM := hB.symm ▸ ⟨eb, hkM⟩
  have hcB : (P s (c₃, false)).1 = I 2 ∧ p 2 = (P s (c₃, false)).2 + kB := hC.symm ▸ ⟨ec, hkB⟩
  set X : ℝ → ℝ × ℝ := fun τ =>
    (2 * Real.pi * ((P τ (c₁, true)).2 + kT), 2 * Real.pi * ((P τ (c₁, false)).2 + kM))
  set Y : ℝ → ℝ × ℝ := fun τ =>
    (2 * Real.pi * ((P τ (c₂, true)).2 + kT), 2 * Real.pi * ((P τ (c₂, false)).2 + kB))
  set Z : ℝ → ℝ × ℝ := fun τ =>
    (2 * Real.pi * ((P τ (c₃, true)).2 + kM), 2 * Real.pi * ((P τ (c₃, false)).2 + kB))
  -- the double points on the arcs
  have hdbl : ∀ τ ∈ Metric.ball s η', τ ≠ s → ∀ hτI : τ ∈ Icc (0 : ℝ) 1,
      arcDoubles (linkAt F hτI) I (fun q => lo q τ) (fun q => hi q τ) =
        {((0, (X τ).1), 1, (X τ).2), ((0, (Y τ).1), 2, (Y τ).2), ((1, (Z τ).1), 2, (Z τ).2)} := by
    intro τ hτ hne hτI
    obtain ⟨hτη, hτG, hclose⟩ := hgood τ hτ
    have hcl := (hlist τ hτG hne hτI).1
    refine Set.ext fun ⟨⟨q, θ⟩, q', θ'⟩ => ⟨fun hy => ?_, fun hy => ?_⟩
    · obtain ⟨t, rfl⟩ : ∃ t, θ = 2 * Real.pi * t :=
        ⟨θ / (2 * Real.pi), by field_simp⟩
      obtain ⟨t', rfl⟩ : ∃ t', θ' = 2 * Real.pi * t' :=
        ⟨θ' / (2 * Real.pi), by field_simp⟩
      obtain ⟨m₁, m₂, he, hlt⟩ := hy
      simp only [planeProj_linkAt, linkAt_apply_two] at he hlt
      obtain ⟨d, s₁, s₂⟩ := hcl.exists_of_meet (I q, t) (I q', t')
        ((Canon.CurveFamily.link_shadow_eq_iff hτI (I q, t) (I q', t')).2 he)
        ((Canon.CurveFamily.link_height_lt_iff hτI (I q', t') (I q, t)).2 hlt)
      have hback : ∀ x r u, 2 * Real.pi * u ∈ Icc (lo r τ) (hi r τ) →
          Canon.SameParam (P τ x) (I r, u) → Canon.SameParam (P s x) (pt r) := by
        intro x r u hu ⟨e, k, hk⟩
        obtain ⟨b₁, -, -, b₄⟩ := (harc τ hτη hτI).2 r
        have hu₁ : p r - ρ < u := lt_of_mul_lt_mul_left (b₁.trans_le hu.1) h2π.le
        have hu₂ : u < p r + ρ := lt_of_mul_lt_mul_left (hu.2.trans_lt b₄) h2π.le
        by_contra hno
        have := hsep x r ((htrack.comp τ x).symm.trans e) hno k
        have hx := abs_lt.1 (hclose x).1
        rcases lt_abs.1 this with h' | h' <;> simp only [p] at hu₁ hu₂ <;> linarith
      rcases hwho _ _ _ (hback _ q t m₁ s₁) with ⟨rfl, hd⟩ | ⟨rfl, hd⟩ | ⟨rfl, hd⟩ <;>
        rcases hwho _ _ _ (hback _ q' t' m₂ s₂) with ⟨rfl, hd'⟩ | ⟨rfl, hd'⟩ | ⟨rfl, hd'⟩ <;>
        simp only [Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, and_false, and_true,
          or_false, false_or] at hd hd'
      · obtain rfl : d = c₁ := hd'
        obtain rfl := (hlift τ hτ hτI _ 0 kT ea hkT).2.2.2.2 t m₁ s₁
        obtain rfl := (hlift τ hτ hτI _ 1 kM eb hkM).2.2.2.2 t' m₂ s₂
        exact .inl rfl
      · obtain rfl : d = c₂ := by
          rcases hd with rfl | rfl <;> rcases hd' with e | e <;> first | rfl | grind
        obtain rfl := (hlift τ hτ hτI _ 0 kT haT.1 haT.2).2.2.2.2 t m₁ s₁
        obtain rfl := (hlift τ hτ hτI _ 2 kB ec hkB).2.2.2.2 t' m₂ s₂
        exact .inr (.inl rfl)
      · exact absurd (hd'.symm.trans hd) h₁₃
      · obtain rfl : d = c₃ := hd
        obtain rfl := (hlift τ hτ hτI _ 1 kM hbM.1 hbM.2).2.2.2.2 t m₁ s₁
        obtain rfl := (hlift τ hτ hτI _ 2 kB hcB.1 hcB.2).2.2.2.2 t' m₂ s₂
        exact .inr (.inr rfl)
    · have hmem : ∀ (d : C) (i j : Fin 3) (k l : ℤ), (P s (d, true)).1 = I i →
          p i = (P s (d, true)).2 + k → (P s (d, false)).1 = I j →
          p j = (P s (d, false)).2 + l →
          ((i, 2 * Real.pi * ((P τ (d, true)).2 + k)), j,
            2 * Real.pi * ((P τ (d, false)).2 + l)) ∈
              arcDoubles (linkAt F hτI) I (fun q => lo q τ) fun q => hi q τ := by
        intro d i j k l e₁ k₁ e₂ k₂
        obtain ⟨a₁, a₂, a₃, -, -⟩ := hlift τ hτ hτI _ i k e₁ k₁
        obtain ⟨b₁, b₂, b₃, -, -⟩ := hlift τ hτ hτI _ j l e₂ k₂
        refine ⟨a₁, b₁, ?_, ?_⟩
        · simp only [planeProj_linkAt]
          rw [← a₂, ← b₂]
          exact (Canon.CurveFamily.link_shadow_eq_iff hτI _ _).1 (hcl.shadow_eq d)
        · simp only [linkAt_apply_two]
          rw [← a₃, ← b₃]
          exact (Canon.CurveFamily.link_height_lt_iff hτI _ _).1 (hcl.height_lt d)
      simp only [mem_insert_iff, mem_singleton_iff] at hy
      rcases hy with hy | hy | hy <;> rw [hy]
      exacts [hmem c₁ 0 1 kT kM ea hkT eb hkM, hmem c₂ 0 2 kT kB haT.1 haT.2 ec hkB,
        hmem c₃ 1 2 kM kB hbM.1 hbM.2 hcB.1 hcB.2]
  intro σ hσ τ hτ hσs hsτ hσI hτI
  obtain ⟨-, hσG, -⟩ := hgood σ hσ
  obtain ⟨-, hτG, -⟩ := hgood τ hτ
  have hdσ := hdbl σ hσ hσs.ne hσI
  have hdτ := hdbl τ hτ hsτ.ne' hτI
  have hthree : ∀ {u v w u' v' w' : ℝ},
      ({((0, u), 1, u'), ((0, v), 2, v'), ((1, w), 2, w')} : Set ((Fin 3 × ℝ) × Fin 3 × ℝ)).ncard =
        3 := fun {_ _ _ _ _ _} =>
    ncard_eq_three.2 ⟨_, _, _, by simp, by simp, by simp, rfl⟩
  refine ⟨.inr (.inr (.inr (.inr ⟨rfl, by rw [hdσ, hthree], by rw [hdτ, hthree]⟩))),
    fun _ => ⟨fun y hy => ?_, fun y hy => ?_⟩, fun h2 => absurd h2 (by omega), fun _ => ?_⟩
  · rw [hdσ] at hy
    rcases hy with rfl | rfl | rfl <;> simp
  · rw [hdτ] at hy
    rcases hy with rfl | rfl | rfl <;> simp
  -- on each strand the orders are opposite
  have hord : ∀ x, π x ≠ x →
      (P σ x).2 < (P σ (π x)).2 ∧ (P τ (π x)).2 < (P τ x).2 ∨
        (P σ (π x)).2 < (P σ x).2 ∧ (P τ x).2 < (P τ (π x)).2 := by
    intro x hx
    have he : (P σ x).1 = (P σ (π x)).1 := by rw [htrack.comp, htrack.comp σ (π x), hπ₀]
    have he' : (P τ x).1 = (P τ (π x)).1 := by rw [htrack.comp, htrack.comp τ (π x), hπ₀]
    have hf := (hfloor σ hσG τ hτG hσs.ne hsτ.ne' x (π x) he (Ne.symm hx)).2
      (mul_neg_of_neg_of_pos (sub_neg.2 hσs) (sub_pos.2 hsτ))
    rw [Canon.LinkDiagram.triangleVisits_triangleVisits h₁₂ h₂₃ h₁₃] at hf
    exact opposite_orders (fun e => hx ((hlist σ hσG hσs.ne hσI).1.eq_of_sameParam _ _
        ⟨he, 0, by simp [e]⟩).symm)
      (fun e => hx ((hlist τ hτG hsτ.ne' hτI).1.eq_of_sameParam _ _
        ⟨he', 0, by simp [e]⟩).symm) hf
  have o₁ := hord (c₁, true) (by simp [r₁, h₁₂.symm])
  have o₂ := hord (c₁, false) (by simp [r₃])
  have o₃ := hord (c₂, false) (by simp [r₅, h₂₃.symm])
  rw [r₁] at o₁
  rw [r₃] at o₂
  rw [r₅] at o₃
  refine ⟨0, 1, 2, X σ, Y σ, Z σ, X τ, Y τ, Z τ, by decide, by decide, by decide, hdσ, hdτ, ?_,
    opposite_orders_scale h2π o₁, opposite_orders_scale h2π o₂, opposite_orders_scale h2π o₃⟩
  have hcr : ∀ (d : C) (i j : Fin 3) (k l : ℤ), (P s (d, true)).1 = I i →
      p i = (P s (d, true)).2 + k → (P s (d, false)).1 = I j → p j = (P s (d, false)).2 + l →
      0 < F.cross s (pt i) (pt j) → 0 < arcDet (linkAt F hσI) I
        ((i, 2 * Real.pi * ((P σ (d, true)).2 + k)), j,
          2 * Real.pi * ((P σ (d, false)).2 + l)) := by
    intro d i j k l e₁ k₁ e₂ k₂ hp
    rw [arcDet_linkAt_pos_iff, Canon.CurveFamily.cross_eq_of_sameParam
      (hlift σ hσ hσI _ i k e₁ k₁).2.2.2.1 (hlift σ hσ hσI _ j l e₂ k₂).2.2.2.1, hsign σ hσG d,
      ← Canon.CurveFamily.cross_eq_of_sameParam (p' := pt i) (q' := pt j) ⟨e₁, k, k₁⟩
        ⟨e₂, l, k₂⟩]
    exact hp
  exact ⟨hcr c₁ 0 1 kT kM ea hkT eb hkM hpos.1, hcr c₂ 0 2 kT kB haT.1 haT.2 ec hkB hpos.2.1,
    hcr c₃ 1 2 kM kB hbM.1 hbM.2 hcB.1 hcB.2 hpos.2.2⟩

end FloerLinks.DiscArcs

end
