/-
An arc of a disc that crosses itself once.
-/
import Canon.Lemmas.FloerLinks.MoveStep.Placement.MatchingTurn
import Canon.Lemmas.Jordan.PlaneSchoenflies

/-!
# Tethers of kinks

An arc that crosses itself once is cut by a tether: the arc up to a point of its loop, followed by
an arc to the circle on the side of the loop.  The rest of the loop and the last tail lie in the
two cells of the tether, and the sign of the crossing tells the side of the loop.

## Main definitions and results

* `FloerLinks.MovePlacement.IsTether`: a tether of a kink.
* `FloerLinks.MovePlacement.IsTether.sides`: the two pieces in the cells of a tether.
* `FloerLinks.MovePlacement.IsTether.turn_iff`: the sign of the crossing and the side.
* `FloerLinks.MovePlacement.IsUnitArcs.exists_tether`: tethers exist.
-/

open Set Metric Filter Topology Jordan FoamCat ComplexConjugate

noncomputable section

namespace FloerLinks.MovePlacement

variable {α β : Fin 1 → ℝ → ℂ} {P Q : Set ((Fin 1 × ℝ) × Fin 1 × ℝ)} {s t u : ℝ} {g : ℝ → ℂ}
  {J J' : Set ℂ} {m : ℂ}

/-- The double points of a kink. -/
theorem IsUnitArcs.eq_iff_kink (h : IsUnitArcs α P) (hP : P = {((0, s), 0, t)}) {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    α 0 x = α 0 y ↔ x = y ∨ (x = s ∧ y = t) ∨ (x = t ∧ y = s) := by
  obtain ⟨-, -, -, hst⟩ := h.mem ((0, s), 0, t) (by simp [hP])
  dsimp only at hst
  constructor
  · intro he
    by_cases hxy : x = y
    · exact Or.inl hxy
    rcases h.meet 0 0 x hx y hy he (by simp [hxy]) with hp | hp <;> simp [hP] at hp
    exacts [Or.inr (Or.inl hp), Or.inr (Or.inr ⟨hp.2, hp.1⟩)]
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [rfl, hst, hst.symm]

/-- **A tether of a kink**: the arc up to a point `u` of the loop, then off the arc to the
circle. -/
structure IsTether (α : Fin 1 → ℝ → ℂ) (s t u : ℝ) (g : ℝ → ℂ) : Prop where
  /-- It is continuous. -/
  continuousOn : ContinuousOn g (Icc 0 1)
  /-- It is simple. -/
  injOn : InjOn g (Icc 0 1)
  /-- It starts as the arc. -/
  eqOn : EqOn g (α 0) (Icc 0 u)
  /-- It leaves the arc on the loop. -/
  mem : u ∈ Ioo s t
  /-- It ends on the circle. -/
  norm_one : ‖g 1‖ = 1
  /-- It runs inside. -/
  norm_lt : ∀ x ∈ Ioo u 1, ‖g x‖ < 1
  /-- It leaves the arc for good. -/
  off : ∀ x ∈ Ioc u 1, g x ∉ α 0 '' Icc 0 1

/-- The parameters of a kink and of a point of its loop are inner ones. -/
theorem IsUnitArcs.kink_mem (h : IsUnitArcs α P) (hP : P = {((0, s), 0, t)}) :
    s ∈ Ioo (0 : ℝ) 1 ∧ t ∈ Ioo (0 : ℝ) 1 ∧ ∀ x ∈ Ioo s t, x ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨hs, ht, -⟩ := h.mem ((0, s), 0, t) (by simp [hP])
  exact ⟨hs, ht, fun x hx => ⟨hs.1.trans hx.1, hx.2.trans ht.2⟩⟩

/-- The tether as a system of one arc without crossings. -/
theorem IsTether.arcs (hg : IsTether α s t u g) (h : IsUnitArcs α P) (hP : P = {((0, s), 0, t)}) :
    IsUnitArcs ![g] ∅ := by
  obtain ⟨-, -, hin⟩ := h.kink_mem hP
  have hu := hin u hg.mem
  refine ⟨fun i => ?_, fun i => ?_, fun i x hx => ?_, fun i j x hx y hy he hne => ?_,
    fun p hp => absurd hp (notMem_empty p), fun p hp => absurd hp (notMem_empty p)⟩
  · fin_cases i
    exact hg.continuousOn
  · fin_cases i
    show ‖g 0‖ = 1 ∧ ‖g 1‖ = 1
    exact ⟨(hg.eqOn ⟨le_rfl, hu.1.le⟩).symm ▸ (h.norm_ends 0).1, hg.norm_one⟩
  · fin_cases i
    show ‖g x‖ < 1
    rcases le_or_gt x u with hle | hlt
    · exact (hg.eqOn ⟨hx.1.le, hle⟩).symm ▸ h.norm_lt 0 x hx
    · exact hg.norm_lt x ⟨hlt, hx.2⟩
  · fin_cases i
    fin_cases j
    exact absurd (congrArg _ (hg.injOn hx hy he)) hne

/-- Where a tether meets its arc. -/
theorem IsTether.eq_iff (hg : IsTether α s t u g) (h : IsUnitArcs α P)
    (hP : P = {((0, s), 0, t)}) {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    α 0 x = g y ↔ y ≤ u ∧ (x = y ∨ (x = t ∧ y = s)) := by
  obtain ⟨hs, -, hin⟩ := h.kink_mem hP
  constructor
  · intro he
    rcases le_or_gt y u with hle | hlt
    · rw [hg.eqOn ⟨hy.1, hle⟩, h.eq_iff_kink hP hx hy] at he
      refine ⟨hle, ?_⟩
      rcases he with he | ⟨-, rfl⟩ | he
      exacts [Or.inl he, absurd hle hg.mem.2.not_ge, Or.inr he]
    · exact absurd ⟨x, hx, he⟩ (hg.off y ⟨hlt, hy.2⟩)
  · rintro ⟨hle, hxy⟩
    rw [hg.eqOn ⟨hy.1, hle⟩, h.eq_iff_kink hP hx hy]
    rcases hxy with he | he
    exacts [Or.inl he, Or.inr (Or.inr he)]

/-- The end of a tether is neither end of the arc, and its start is the first. -/
theorem IsTether.ends (hg : IsTether α s t u g) (h : IsUnitArcs α P)
    (hP : P = {((0, s), 0, t)}) : g 0 = α 0 0 ∧ g 1 ≠ α 0 0 ∧ g 1 ≠ α 0 1 := by
  obtain ⟨-, -, hin⟩ := h.kink_mem hP
  have hu := hin u hg.mem
  exact ⟨hg.eqOn ⟨le_rfl, hu.1.le⟩,
    fun he => hg.off 1 ⟨hu.2, le_rfl⟩ (he ▸ mem_image_of_mem _ (left_mem_Icc.2 zero_le_one)),
    fun he => hg.off 1 ⟨hu.2, le_rfl⟩ (he ▸ mem_image_of_mem _ (right_mem_Icc.2 zero_le_one))⟩

/-- **The pieces beside a tether.**  The last tail is on the side of its end on the circle, the
rest of the loop on the other. -/
theorem IsTether.sides (hg : IsTether α s t u g) (h : IsUnitArcs α P)
    (hP : P = {((0, s), 0, t)}) {K K' : Set ℂ}
    (hc : IsCut (sphere 0 1) K K' (g '' Icc 0 1) (g 0) (g 1)) (hq : α 0 1 ∈ K) :
    (IsArc (α 0 '' Icc t 1) (α 0 t) (α 0 1) ∧
      α 0 '' Icc t 1 \ {α 0 t, α 0 1} ⊆ inside (K ∪ g '' Icc 0 1)) ∧
    (IsArc (α 0 '' Icc u t) (α 0 u) (α 0 t) ∧
      α 0 '' Icc u t \ {α 0 u, α 0 t} ⊆ inside (K' ∪ g '' Icc 0 1)) := by
  obtain ⟨hs, ht, hin⟩ := h.kink_mem hP
  have hu := hin u hg.mem
  obtain ⟨hg0, hg₁, hg₂⟩ := hg.ends h hP
  have hinj : ∀ {a b : ℝ}, s < a → 0 ≤ a → b ≤ 1 → InjOn (α 0) (Icc a b) := by
    intro a b ha ha0 hb x hx y hy he
    rcases (h.eq_iff_kink hP ⟨ha0.trans hx.1, hx.2.trans hb⟩ ⟨ha0.trans hy.1, hy.2.trans hb⟩).1 he
      with he | ⟨rfl, -⟩ | ⟨-, rfl⟩
    exacts [he, absurd hx.1 ha.not_ge, absurd hy.1 ha.not_ge]
  have hst : s < t := hg.mem.1.trans hg.mem.2
  have i₁ := hinj hst ht.1.le (le_refl (1 : ℝ))
  have i₂ := hinj hg.mem.1 hu.1.le ht.2.le
  have a₁ : IsArc (α 0 '' Icc t 1) (α 0 t) (α 0 1) := IsArc.of_Icc ht.2
    ((h.continuousOn 0).mono (Icc_subset_Icc ht.1.le le_rfl)) i₁
  have a₂ : IsArc (α 0 '' Icc u t) (α 0 u) (α 0 t) := IsArc.of_Icc hg.mem.2
    ((h.continuousOn 0).mono (Icc_subset_Icc hu.1.le ht.2.le)) i₂
  have hdiff : ∀ {a b : ℝ}, a ≤ b → InjOn (α 0) (Icc a b) →
      α 0 '' Icc a b \ {α 0 a, α 0 b} = α 0 '' Ioo a b := fun {a b} hab hi => by
    rw [← image_pair, ← hi.image_sdiff_subset (show ({a, b} : Set ℝ) ⊆ Icc a b from
      insert_subset (left_mem_Icc.2 hab) (singleton_subset_iff.2 (right_mem_Icc.2 hab))),
      Icc_sdiff_both]
  rw [hdiff ht.2.le i₁, hdiff hg.mem.2.le i₂]
  have hoff : ∀ {a b : ℝ}, u ≤ a → b ≤ 1 → (∀ x ∈ Ioo a b, x ≠ t) →
      Disjoint (α 0 '' Ioo a b) (g '' Icc 0 1) := by
    intro a b ha hb hne
    refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    obtain ⟨hyu, hxy⟩ := (hg.eq_iff h hP
      ⟨(hu.1.le.trans ha).trans hx.1.le, hx.2.le.trans hb⟩ hy).1 he.symm
    rcases hxy with rfl | ⟨rfl, -⟩
    exacts [absurd hyu (ha.trans_lt hx.1).not_ge, hne _ hx rfl]
  have hd₁ := hoff hg.mem.2.le le_rfl fun x hx => hx.1.ne'
  have hsub : α 0 '' Ioo t 1 ⊆ inside (sphere (0 : ℂ) 1) := h.image_Ioo_subset 0 ht.1.le le_rfl
  have h₁ : α 0 '' Ioo t 1 ⊆ inside (K ∪ g '' Icc 0 1) := by
    refine (subset_inside_or hc (isPreconnected_Ioo.image _ ((h.continuousOn 0).mono
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc ht.1.le le_rfl)))) hsub hd₁).resolve_right
      fun h₂ => ?_
    have hm := mem_of_subset_inside hc.symm a₁ ((hdiff ht.2.le i₁).symm ▸ h₂)
      (Or.inl (mem_sphere_zero_iff_norm.2 (h.norm_ends 0).2))
    rcases hm with hm | ⟨y, hy, he⟩
    · rcases hc.inter_eq.subset ⟨hq, hm⟩ with he | he
      · rcases (h.eq_iff_kink hP (by simp) (by simp)).1 (he.trans hg0) with he | ⟨he, -⟩ | ⟨he, -⟩
        exacts [one_ne_zero he, hs.2.ne' he, ht.2.ne' he]
      · exact hg₂ he.symm
    · rcases ((hg.eq_iff h hP (by simp) hy).1 he.symm) with ⟨hyu, rfl | ⟨he', -⟩⟩
      exacts [hu.2.not_ge hyu, ht.2.ne' he']
  refine ⟨⟨a₁, h₁⟩, a₂, ?_⟩
  obtain ⟨v, w, hvw, hd⟩ := h.cross ((0, s), 0, t) (by simp [hP])
  have hgs : g s = α 0 s := hg.eqOn ⟨hs.1.le, hg.mem.1.le⟩
  have hline : ∀ᶠ z in 𝓝 (g s), z ∈ g '' Icc 0 1 → chordSide (g s) (g s + v) z = 0 := by
    refine (hg.arcs h hP).eventually_on_line (i := 0) hg.injOn (Ioo_subset_Icc_self hs) rfl ?_
    have hnear : Tendsto (fun x : ℝ => s + x) (𝓝 0) (𝓝 s) :=
      (continuous_const_add s).tendsto' 0 s (add_zero s)
    filter_upwards [hvw, hnear.eventually (Ioo_mem_nhds hs.1 hg.mem.1)] with x hx hx'
    show g (s + x) = g s + x • v
    rw [hgs, hg.eqOn ⟨hx'.1.le, hx'.2.le⟩]
    exact hx.1
  have hz : α 0 t = g s := hgs ▸ ((h.eq_iff_kink hP (Ioo_subset_Icc_self ht)
    (Ioo_subset_Icc_self hs)).2 (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  have hzin : g s ∈ inside (sphere (0 : ℂ) 1) := by
    rw [inside_sphere one_pos, mem_ball_zero_iff, hgs]
    exact h.norm_lt 0 s hs
  have key := crossing_sides hc (f := 1) (y := u) hz hzin
    (mem_image_of_mem g (Ioo_subset_Icc_self hs)) hline hd (hvw.mono fun x hx => hx.2)
    (by rw [uIoo_of_gt hu.2]; exact ⟨hg.mem.2, ht.2⟩)
    ((h.continuousOn 0).mono (by
      rw [uIoo_of_gt hg.mem.2]
      exact Ioo_subset_Icc_self.trans (Icc_subset_Icc hu.1.le ht.2.le)))
    (by rw [uIoo_of_gt hg.mem.2]; exact h.image_Ioo_subset 0 hu.1.le ht.2.le)
    (by
      rw [uIoo_of_gt hg.mem.2]
      exact fun x hx hm => disjoint_left.1 (hoff le_rfl ht.2.le fun y hy => hy.2.ne)
        (mem_image_of_mem _ hx) hm)
    (by rw [uIoo_of_gt ht.2]; exact h₁)
  rwa [uIoo_of_gt hg.mem.2] at key

/-- The loop of a kink lies on one side of its two tails. -/
theorem IsUnitArcs.exists_loopSide (h : IsUnitArcs α P) (hP : P = {((0, s), 0, t)}) (hlt : s < t) :
    ∃ J J' : Set ℂ,
      IsCut (sphere 0 1) J J' (α 0 '' Icc 0 s ∪ α 0 '' Icc t 1) (α 0 0) (α 0 1) ∧
      α 0 '' Ioo s t ⊆ inside (J ∪ (α 0 '' Icc 0 s ∪ α 0 '' Icc t 1)) := by
  obtain ⟨hs, ht, hin⟩ := h.kink_mem hP
  have h0 : Icc (0 : ℝ) s ⊆ Icc 0 1 := Icc_subset_Icc le_rfl hs.2.le
  have h1 : Icc t (1 : ℝ) ⊆ Icc 0 1 := Icc_subset_Icc ht.1.le le_rfl
  have hst : α 0 s = α 0 t := (h.eq_iff_kink hP (Ioo_subset_Icc_self hs)
    (Ioo_subset_Icc_self ht)).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have iA : InjOn (α 0) (Icc 0 s) := fun x hx y hy he => by
    rcases (h.eq_iff_kink hP (h0 hx) (h0 hy)).1 he with he | ⟨-, rfl⟩ | ⟨rfl, -⟩
    exacts [he, absurd hy.2 hlt.not_ge, absurd hx.2 hlt.not_ge]
  have iB : InjOn (α 0) (Icc t 1) := fun x hx y hy he => by
    rcases (h.eq_iff_kink hP (h1 hx) (h1 hy)).1 he with he | ⟨rfl, -⟩ | ⟨-, rfl⟩
    exacts [he, absurd hx.1 hlt.not_ge, absurd hy.1 hlt.not_ge]
  have hC : IsArc (α 0 '' Icc 0 s ∪ α 0 '' Icc t 1) (α 0 0) (α 0 1) := by
    refine (IsArc.of_Icc hs.1 ((h.continuousOn 0).mono h0) iA).union
      (hst ▸ IsArc.of_Icc ht.2 ((h.continuousOn 0).mono h1) iB) (subset_antisymm ?_ ?_)
    · rintro _ ⟨⟨x, hx, rfl⟩, y, hy, he⟩
      rcases (h.eq_iff_kink hP (h1 hy) (h0 hx)).1 he with rfl | ⟨rfl, -⟩ | ⟨-, rfl⟩
      exacts [absurd (hy.1.trans hx.2) hlt.not_ge, absurd hy.1 hlt.not_ge, rfl]
    · rintro _ rfl
      exact ⟨mem_image_of_mem _ (right_mem_Icc.2 hs.1.le),
        hst ▸ mem_image_of_mem _ (left_mem_Icc.2 ht.2.le)⟩
  have hball : α 0 '' Icc 0 s ∪ α 0 '' Icc t 1 ⊆ ball 0 1 ∪ {α 0 0, α 0 1} := by
    rintro z (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · rcases hx.1.eq_or_lt with rfl | hpos
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (mem_ball_zero_iff.2 (h.norm_lt 0 x ⟨hpos, hx.2.trans_lt hs.2⟩))
    · rcases hx.2.eq_or_lt with rfl | hlt'
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl (mem_ball_zero_iff.2 (h.norm_lt 0 x ⟨ht.1.trans_le hx.1, hlt'⟩))
  have hcut := isCut_leftRim hC (h.norm_ends 0).1 (h.norm_ends 0).2 hball
  have hd : Disjoint (α 0 '' Ioo s t) (α 0 '' Icc 0 s ∪ α 0 '' Icc t 1) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ (⟨y, hy, he⟩ | ⟨y, hy, he⟩)
    · rcases (h.eq_iff_kink hP (h0 hy) (Ioo_subset_Icc_self (hin x hx))).1 he with
        rfl | ⟨-, rfl⟩ | ⟨rfl, -⟩
      exacts [hx.1.not_ge hy.2, lt_irrefl _ hx.2, hlt.not_ge hy.2]
    · rcases (h.eq_iff_kink hP (h1 hy) (Ioo_subset_Icc_self (hin x hx))).1 he with
        rfl | ⟨rfl, -⟩ | ⟨-, rfl⟩
      exacts [hx.2.not_ge hy.1, hlt.not_ge hy.1, lt_irrefl _ hx.1]
  rcases subset_inside_or hcut (isPreconnected_Ioo.image _ ((h.continuousOn 0).mono
    (Ioo_subset_Icc_self.trans (Icc_subset_Icc hs.1.le ht.2.le))))
    (h.image_Ioo_subset 0 hs.1.le ht.2.le) hd with hm | hm
  · exact ⟨_, _, hcut, hm⟩
  · exact ⟨_, _, hcut.symm, hm⟩

/-- **A tether to any point of the rim on the side of the loop.** -/
theorem IsUnitArcs.exists_tether (h : IsUnitArcs α P) (hP : P = {((0, s), 0, t)}) (hlt : s < t)
    (hc : IsCut (sphere 0 1) J J' (α 0 '' Icc 0 s ∪ α 0 '' Icc t 1) (α 0 0) (α 0 1))
    (hloop : α 0 '' Ioo s t ⊆ inside (J ∪ (α 0 '' Icc 0 s ∪ α 0 '' Icc t 1))) (hm : m ∈ J)
    (hm' : m ∉ ({α 0 0, α 0 1} : Set ℂ)) : ∃ u g, IsTether α s t u g ∧ g 1 = m := by
  obtain ⟨hs, ht, hin⟩ := h.kink_mem hP
  set C := α 0 '' Icc 0 s ∪ α 0 '' Icc t 1 with hC
  obtain ⟨Ψ, hΨ⟩ := hc.isJordanCurve_left.exists_homeomorph_image_eq_sphere
  have hball : ∀ z, Ψ z ∈ ball (0 : ℂ) 1 ↔ z ∈ inside (J ∪ C) := fun z => by
    rw [← inside_sphere one_pos, ← hΨ, inside_image, Ψ.injective.mem_set_image]
  have hm1 : ‖m‖ = 1 := mem_sphere_zero_iff_norm.1 (hc.left_subset hm)
  have hmf : ∀ x ∈ Icc (0 : ℝ) 1, α 0 x ≠ m := fun x hx he => by
    rcases h.eq_zero_or_one hx (he ▸ hm1) with rfl | rfl
    exacts [hm' (Or.inl he.symm), hm' (Or.inr he.symm)]
  set x₀ := (s + t) / 2 with hx₀
  have hx₀' : x₀ ∈ Ioo s t := ⟨by rw [hx₀]; linarith, by rw [hx₀]; linarith⟩
  have hy : Ψ (α 0 x₀) ∈ ball (0 : ℂ) 1 := (hball _).2 (hloop (mem_image_of_mem _ hx₀'))
  have hm0 : Ψ m ∈ closedBall (0 : ℂ) 1 :=
    sphere_subset_closedBall (hΨ ▸ mem_image_of_mem Ψ (Or.inl hm))
  set γ : ℝ → ℂ := fun θ => Ψ.symm (AffineMap.lineMap (Ψ m) (Ψ (α 0 x₀)) θ) with hγ
  have hγc : Continuous γ := Ψ.symm.continuous.comp AffineMap.lineMap_continuous
  have hγin : ∀ θ ∈ Ioc (0 : ℝ) 1, γ θ ∈ inside (J ∪ C) := fun θ hθ => by
    rw [← hball, hγ, Ψ.apply_symm_apply]
    rcases hθ.2.eq_or_lt with rfl | hlt'
    · rwa [AffineMap.lineMap_apply_one]
    · exact openSegment_subset_ball_of_ne hm0 (ball_subset_closedBall hy)
        (fun he => hmf x₀ (Ioo_subset_Icc_self (hin x₀ hx₀')) (Ψ.injective he).symm)
        (openSegment_eq_image_lineMap ℝ (Ψ m) _ ▸ ⟨θ, ⟨hθ.1, hlt'⟩, rfl⟩)
  have hne : Ψ m ≠ Ψ (α 0 x₀) := fun he =>
    hmf x₀ (Ioo_subset_Icc_self (hin x₀ hx₀')) (Ψ.injective he).symm
  have hL : IsClosed (α 0 '' Icc s t) := (isCompact_Icc.image_of_continuousOn
    ((h.continuousOn 0).mono (Icc_subset_Icc hs.1.le ht.2.le))).isClosed
  obtain ⟨θ₀, ⟨hθ₀, hθ₀m⟩, hleast⟩ := (isCompact_Icc.inter_right (hL.preimage hγc)).exists_isLeast
    (show (Icc (0 : ℝ) 1 ∩ γ ⁻¹' (α 0 '' Icc s t)).Nonempty from
      ⟨1, right_mem_Icc.2 zero_le_one, x₀, Ioo_subset_Icc_self hx₀', by simp [hγ]⟩)
  obtain ⟨u, hu, hue⟩ := hθ₀m
  have hγ0 : γ 0 = m := by simp [hγ]
  have hθpos : 0 < θ₀ := hθ₀.1.lt_of_ne fun he =>
    hmf u ⟨hs.1.le.trans hu.1, hu.2.trans ht.2.le⟩ (by rw [hue, ← he, hγ0])
  have huC : α 0 u ∉ C := fun hm => (hue ▸ hγin θ₀ ⟨hθpos, hθ₀.2⟩).1 (Or.inr hm)
  have hu' : u ∈ Ioo s t := by
    refine ⟨hu.1.lt_of_ne fun he => huC (Or.inl ?_), hu.2.lt_of_ne fun he => huC (Or.inr ?_)⟩
    · exact he ▸ mem_image_of_mem _ (right_mem_Icc.2 hs.1.le)
    · rw [he]
      exact mem_image_of_mem _ (left_mem_Icc.2 ht.2.le)
  obtain ⟨hu0, hu1⟩ := hin u hu'
  have hden : 0 < 1 - u := sub_pos.2 hu1
  set par : ℝ → ℝ := fun x => θ₀ * (1 - x) / (1 - u) with hpar
  have hparmem : ∀ {x : ℝ}, u < x → x ≤ 1 → par x ∈ Ico 0 θ₀ := fun {x} h₁ h₂ => by
    refine ⟨div_nonneg (mul_nonneg hθpos.le (sub_nonneg.2 h₂)) hden.le, ?_⟩
    rw [hpar, div_lt_iff₀ hden]
    exact mul_lt_mul_of_pos_left (by linarith) hθpos
  set g : ℝ → ℂ := fun x => if x ≤ u then α 0 x else γ (par x) with hg
  have hlow : ∀ {x : ℝ}, x ≤ u → g x = α 0 x := fun hx => if_pos hx
  have hhigh : ∀ {x : ℝ}, u < x → g x = γ (par x) := fun hx => if_neg hx.not_ge
  have hγoff : ∀ θ ∈ Ico (0 : ℝ) θ₀, γ θ ∉ α 0 '' Icc 0 1 := by
    rintro θ hθ ⟨x, hx, he⟩
    rcases hθ.1.eq_or_lt with rfl | hpos
    · exact hmf x hx (he.trans hγ0)
    have hK := hγin θ ⟨hpos, hθ.2.le.trans hθ₀.2⟩
    rcases le_or_gt x s with hxs | hxs
    · exact hK.1 (Or.inr (Or.inl ⟨x, ⟨hx.1, hxs⟩, he⟩))
    rcases le_or_gt t x with hxt | hxt
    · exact hK.1 (Or.inr (Or.inr ⟨x, ⟨hxt, hx.2⟩, he⟩))
    exact hθ.2.not_ge (hleast ⟨⟨hθ.1, hθ.2.le.trans hθ₀.2⟩, x, ⟨hxs.le, hxt.le⟩, he⟩)
  refine ⟨u, g, ⟨?_, ?_, fun x hx => hlow hx.2, hu', ?_, ?_, ?_⟩, ?_⟩
  · rw [← Icc_union_Icc_eq_Icc hu0.le hu1.le]
    refine (((h.continuousOn 0).mono (Icc_subset_Icc le_rfl hu1.le)).congr
      fun x hx => hlow hx.2).union_of_isClosed ?_ isClosed_Icc isClosed_Icc
    refine ((hγc.comp (by fun_prop : Continuous par)).continuousOn).congr fun x hx => ?_
    rcases hx.1.eq_or_lt with rfl | hlt'
    · simp [hlow le_rfl, hpar, hden.ne', hue]
    · exact hhigh hlt'
  · intro x hx y hy he
    rcases le_or_gt x u with hxu | hxu <;> rcases le_or_gt y u with hyu | hyu
    · rw [hlow hxu, hlow hyu, h.eq_iff_kink hP hx hy] at he
      rcases he with he | ⟨-, rfl⟩ | ⟨rfl, -⟩
      exacts [he, absurd hyu hu'.2.not_ge, absurd hxu hu'.2.not_ge]
    · exact absurd ⟨x, hx, by rw [← hlow hxu, he, hhigh hyu]⟩
        (hγoff _ (hparmem hyu hy.2))
    · exact absurd ⟨y, hy, by rw [← hlow hyu, ← he, hhigh hxu]⟩
        (hγoff _ (hparmem hxu hx.2))
    · rw [hhigh hxu, hhigh hyu, hγ] at he
      have := AffineMap.lineMap_injective ℝ hne (Ψ.symm.injective he)
      rw [hpar, div_left_inj' hden.ne', mul_right_inj' hθpos.ne'] at this
      linarith
  · rw [hhigh hu1, hpar]
    simp [hγ0, hm1]
  · intro x hx
    rw [hhigh hx.1]
    obtain ⟨-, hlt'⟩ := hparmem hx.1 hx.2.le
    have hpos : 0 < par x := div_pos (mul_pos hθpos (sub_pos.2 hx.2)) hden
    have := hc.inside_left_subset (hγin _ ⟨hpos, hlt'.le.trans hθ₀.2⟩)
    rwa [inside_sphere one_pos, mem_ball_zero_iff] at this
  · exact fun x hx => hhigh hx.1 ▸ hγoff _ (hparmem hx.1 hx.2)
  · rw [hhigh hu1, hpar]
    simp [hγ0]

/-- **The sign of the crossing and the side of the tether**, read through a homeomorphism of the
disc that is a scaling far out. -/
theorem IsTether.turn_iff (hg : IsTether α s t u g) (h : IsUnitArcs α P)
    (hP : P = {((0, s), 0, t)}) {v w : ℂ} (hvw : IsUnitStraight α ((0, s), 0, t) v w)
    (hd : (w * conj v).im ≠ 0) {T : ℂ ≃ₜ ℂ} {l R : ℝ} (hl : 0 < l)
    (hTfar : ∀ z : ℂ, R ≤ ‖z‖ → T z = l • z) (hT : T '' closedBall 0 1 = closedBall 0 1) :
    (0 < (w * conj v).im ↔ 0 < chordSide (T (α 0 0)) (T (g 1)) (T (α 0 1))) := by
  obtain ⟨hs, ht, hin⟩ := h.kink_mem hP
  have hu := hin u hg.mem
  obtain ⟨hg0, hg₁, hg₂⟩ := hg.ends h hP
  have hA := hg.arcs h hP
  have hq1 : ‖α 0 1‖ = 1 := (h.norm_ends 0).2
  obtain ⟨K, K', hc, hq⟩ : ∃ K K', IsCut (sphere 0 1) K K' (g '' Icc 0 1) (g 0) (g 1) ∧
      α 0 1 ∈ K := by
    have hc : IsCut (sphere 0 1) (leftRim (g 0) (g 1)) (leftRim (g 1) (g 0)) (g '' Icc 0 1) (g 0)
        (g 1) := hA.isCut (i := 0) hg.injOn
    rcases (hc.union_eq.symm ▸ mem_sphere_zero_iff_norm.2 hq1 : α 0 1 ∈ _ ∪ _) with hm | hm
    exacts [⟨_, _, hc, hm⟩, ⟨_, _, hc.symm, hm⟩]
  obtain ⟨⟨-, htail⟩, hLarc, hloop⟩ := hg.sides h hP hc hq
  set u₂ := (u + t) / 2 with hu₂
  have hu₂' : u₂ ∈ Ioo u t := ⟨by rw [hu₂]; linarith [hg.mem.2], by rw [hu₂]; linarith [hg.mem.2]⟩
  obtain ⟨n, hn, hn'⟩ := closure_nonempty_iff.1 ⟨g 0, hc.right.left_mem_closure_diff⟩
  have hn1 : ‖n‖ = 1 := mem_sphere_zero_iff_norm.1 (hc.right_subset hn)
  -- the loop piece splits the cell; go from `n` to it
  have hLends : α 0 u ∈ K' ∪ g '' Icc 0 1 ∧ α 0 t ∈ K' ∪ g '' Icc 0 1 :=
    ⟨Or.inr ⟨u, Ioo_subset_Icc_self hu, hg.eqOn ⟨hu.1.le, le_rfl⟩⟩,
      Or.inr ⟨s, Ioo_subset_Icc_self hs, ((hg.eq_iff h hP (Ioo_subset_Icc_self ht)
        (Ioo_subset_Icc_self hs)).2 ⟨hg.mem.1.le, Or.inr ⟨rfl, rfl⟩⟩).symm⟩⟩
  obtain ⟨S₁, S₂, hS₁, hS₂, hSu, hSi⟩ :=
    hc.isJordanCurve_right.exists_arcs hLends.1 hLends.2 hLarc.ne
  have hLsub : α 0 '' Icc u t ⊆ inside (K' ∪ g '' Icc 0 1) ∪ {α 0 u, α 0 t} := fun z hz => by
    by_cases hz' : z ∈ ({α 0 u, α 0 t} : Set ℂ)
    exacts [Or.inr hz', Or.inl (hloop ⟨hz, hz'⟩)]
  obtain ⟨S, S', hS, hnS⟩ : ∃ S S',
      IsCut (K' ∪ g '' Icc 0 1) S S' (α 0 '' Icc u t) (α 0 u) (α 0 t) ∧ n ∈ S := by
    have hcut : IsCut (K' ∪ g '' Icc 0 1) S₁ S₂ (α 0 '' Icc u t) (α 0 u) (α 0 t) :=
      ⟨hc.isJordanCurve_right, hS₁, hS₂, hSu, hSi, hLarc, hLsub⟩
    rcases (hSu.symm ▸ Or.inl hn : n ∈ S₁ ∪ S₂) with hm | hm
    exacts [⟨_, _, hcut, hm⟩, ⟨_, _, hcut.symm, hm⟩]
  have hu₂in : u₂ ∈ Ioo (0 : ℝ) 1 := hin u₂ ⟨hg.mem.1.trans hu₂'.1, hu₂'.2⟩
  have hne : n ≠ α 0 u₂ := fun he => (h.norm_lt 0 u₂ hu₂in).ne (he ▸ hn1)
  obtain ⟨E, ⟨e, hec, hei, rfl, he0, he1⟩, hEsub⟩ := hS.isJordanCurve_left.exists_crosscut
    (Or.inl hnS) (Or.inr (mem_image_of_mem _ (Ioo_subset_Icc_self hu₂'))) hne
  have hEin : ∀ x ∈ Ioo (0 : ℝ) 1, e x ∈ inside (S ∪ α 0 '' Icc u t) := fun x hx =>
    (hEsub (mem_image_of_mem e (Ioo_subset_Icc_self hx))).resolve_right fun hm => by
      rcases hm with hm | hm
      · exact hx.1.ne' (hei (Ioo_subset_Icc_self hx) (left_mem_Icc.2 zero_le_one)
          (hm.trans he0.symm))
      · exact hx.2.ne (hei (Ioo_subset_Icc_self hx) (right_mem_Icc.2 zero_le_one)
          (hm.trans he1.symm))
  set b : ℝ → ℂ := fun x => if x < u₂ then e (x / u₂) else α 0 x with hb
  have hlow : ∀ {x : ℝ}, x < u₂ → b x = e (x / u₂) := fun hx => if_pos hx
  have hhigh : ∀ {x : ℝ}, u₂ ≤ x → b x = α 0 x := fun hx => if_neg hx.not_gt
  have hb0 : b 0 = n := by rw [hlow hu₂in.1, zero_div, he0]
  have hpar : ∀ {x : ℝ}, 0 < x → x < u₂ → x / u₂ ∈ Ioo (0 : ℝ) 1 := fun hx hx' =>
    ⟨div_pos hx hu₂in.1, (div_lt_one hu₂in.1).2 hx'⟩
  have hnA : ∀ x ∈ Icc u₂ 1, α 0 x ≠ n := fun x hx he => by
    rcases h.eq_zero_or_one ⟨hu₂in.1.le.trans hx.1, hx.2⟩ (he ▸ hn1) with rfl | rfl
    · exact hu₂in.1.not_ge hx.1
    · exact hn' (hc.inter_eq.subset ⟨he ▸ hq, hn⟩)
  have hnew : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → x < u₂ → b x ∉ g '' Icc 0 1 ∧
      ∀ y ∈ Icc u₂ 1, α 0 y ≠ b x := by
    intro x hx hxu
    rcases hx.1.eq_or_lt with rfl | hpos
    · rw [hb0]
      refine ⟨fun ⟨y, hy, he⟩ => ?_, hnA⟩
      rcases hA.eq_zero_or_one (i := 0) hy (show ‖g y‖ = 1 from he ▸ hn1) with rfl | rfl
      exacts [hn' (Or.inl he.symm), hn' (Or.inr he.symm)]
    · rw [hlow hxu]
      have hin' := hEin _ (hpar hpos hxu)
      have hin₂ := hS.inside_left_subset hin'
      refine ⟨fun hm => hin₂.1 (Or.inr hm), fun y hy he => ?_⟩
      rcases le_or_gt y t with hle | hgt
      · exact hin'.1 (Or.inr ⟨y, ⟨hu₂'.1.le.trans hy.1, hle⟩, he⟩)
      rcases hy.2.eq_or_lt with rfl | hlt'
      · have := hc.inside_right_subset hin₂
        rw [inside_sphere one_pos, mem_ball_zero_iff, ← he] at this
        exact this.ne hq1
      · refine disjoint_left.1 hc.disjoint_inside (htail ⟨mem_image_of_mem _ ⟨hgt.le, hy.2⟩, ?_⟩)
          (he ▸ hin₂)
        rintro (he' | he')
        · rcases (h.eq_iff_kink hP ⟨hu₂in.1.le.trans hy.1, hy.2⟩ (Ioo_subset_Icc_self ht)).1 he'
            with h' | ⟨h', -⟩ | ⟨h', -⟩
          exacts [hgt.ne' h', (hg.mem.1.trans (hu₂'.1.trans (hu₂'.2.trans hgt))).ne' h',
            hgt.ne' h']
        · have h1 : ‖α 0 y‖ = 1 := by rw [show α 0 y = α 0 1 from he']; exact hq1
          exact (h.norm_lt 0 y ⟨ht.1.trans hgt, hlt'⟩).ne h1
  have hcases : ∀ {x y : ℝ}, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 → g x = b y →
      x = s ∧ y = t := by
    intro x y hx hy he
    rcases lt_or_ge y u₂ with hyu | hyu
    · exact absurd ⟨x, hx, he⟩ (hnew hy hyu).1
    · rw [hhigh hyu] at he
      obtain ⟨hxu, hxy⟩ := (hg.eq_iff h hP hy hx).1 he.symm
      rcases hxy with rfl | ⟨h₁, h₂⟩
      exacts [absurd (hyu.trans hxu) hu₂'.1.not_ge, ⟨h₂, h₁⟩]
  have hbinj : InjOn b (Icc 0 1) := by
    intro x hx y hy he
    rcases lt_or_ge x u₂ with hxu | hxu <;> rcases lt_or_ge y u₂ with hyu | hyu
    · rw [hlow hxu, hlow hyu] at he
      have := hei ⟨div_nonneg hx.1 hu₂in.1.le, (div_le_one hu₂in.1).2 hxu.le⟩
        ⟨div_nonneg hy.1 hu₂in.1.le, (div_le_one hu₂in.1).2 hyu.le⟩ he
      rwa [div_left_inj' hu₂in.1.ne'] at this
    · exact absurd ((hhigh hyu).symm.trans he.symm) ((hnew hx hxu).2 y ⟨hyu, hy.2⟩)
    · exact absurd ((hhigh hxu).symm.trans he) ((hnew hy hyu).2 x ⟨hxu, hx.2⟩)
    · rw [hhigh hxu, hhigh hyu, h.eq_iff_kink hP hx hy] at he
      have hsu : s < u₂ := hg.mem.1.trans hu₂'.1
      rcases he with he | ⟨rfl, -⟩ | ⟨-, rfl⟩
      exacts [he, absurd hxu hsu.not_ge, absurd hyu hsu.not_ge]
  have hvw' : IsUnitStraight ![g, b] ((0, s), 1, t) v w := by
    have hns : Tendsto (fun x : ℝ => s + x) (𝓝 0) (𝓝 s) :=
      (continuous_const_add s).tendsto' 0 s (add_zero s)
    have hnt : Tendsto (fun x : ℝ => t + x) (𝓝 0) (𝓝 t) :=
      (continuous_const_add t).tendsto' 0 t (add_zero t)
    filter_upwards [hvw, hns.eventually (Ioo_mem_nhds hs.1 hg.mem.1),
      hnt.eventually (Ioi_mem_nhds hu₂'.2)] with x hx hxs hxt
    constructor
    · show g (s + x) = g s + x • v
      rw [hg.eqOn ⟨hxs.1.le, hxs.2.le⟩, hg.eqOn ⟨hs.1.le, hg.mem.1.le⟩]
      exact hx.1
    · show b (t + x) = b t + x • w
      rw [hhigh (le_of_lt hxt), hhigh hu₂'.2.le]
      exact hx.2
  have hpair : IsUnitArcs ![g, b] {((0, s), 1, t)} := by
    refine ⟨fun i => ?_, fun i => ?_, fun i x hx => ?_, fun i j x hx y hy hij hne' => ?_,
      fun p hp => ?_, fun p hp => ?_⟩
    · fin_cases i
      · exact hg.continuousOn
      · show ContinuousOn b (Icc 0 1)
        rw [← Icc_union_Icc_eq_Icc hu₂in.1.le hu₂in.2.le]
        refine ContinuousOn.union_of_isClosed ?_ ((h.continuousOn 0).mono
          (Icc_subset_Icc hu₂in.1.le le_rfl) |>.congr fun x hx => hhigh hx.1)
          isClosed_Icc isClosed_Icc
        refine (hec.comp (by fun_prop) fun x hx => (⟨div_nonneg hx.1 hu₂in.1.le,
          (div_le_one hu₂in.1).2 hx.2⟩ : x / u₂ ∈ Icc (0 : ℝ) 1)).congr fun x hx => ?_
        rcases hx.2.eq_or_lt with rfl | hlt'
        · simp [hhigh le_rfl, div_self hu₂in.1.ne', he1]
        · exact hlow hlt'
    · fin_cases i
      · exact hA.norm_ends 0
      · show ‖b 0‖ = 1 ∧ ‖b 1‖ = 1
        exact ⟨hb0.symm ▸ hn1, (hhigh hu₂in.2.le).symm ▸ hq1⟩
    · fin_cases i
      · exact hA.norm_lt 0 x hx
      · show ‖b x‖ < 1
        rcases lt_or_ge x u₂ with hxu | hxu
        · rw [hlow hxu]
          have := hc.inside_right_subset (hS.inside_left_subset (hEin _ (hpar hx.1 hxu)))
          rwa [inside_sphere one_pos, mem_ball_zero_iff] at this
        · exact (hhigh hxu).symm ▸ h.norm_lt 0 x hx
    · fin_cases i <;> fin_cases j
      · exact absurd (congrArg _ (hg.injOn hx hy hij)) hne'
      · obtain ⟨rfl, rfl⟩ := hcases hx hy hij
        exact Or.inl rfl
      · obtain ⟨rfl, rfl⟩ := hcases hy hx hij.symm
        exact Or.inr rfl
      · exact absurd (congrArg _ (hbinj hx hy hij)) hne'
    · rw [mem_singleton_iff.1 hp]
      refine ⟨hs, ht, by simp, ?_⟩
      show g s = b t
      rw [hhigh hu₂'.2.le]
      exact ((hg.eq_iff h hP (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hs)).2
        ⟨hg.mem.1.le, Or.inr ⟨rfl, rfl⟩⟩).symm
    · rw [mem_singleton_iff.1 hp]
      exact ⟨v, w, hvw', hd⟩
  have key := (turn_iff_chordSide hpair rfl hvw' hd hl hTfar hT).1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at key
  rwa [hg0, hhigh hu₂in.2.le] at key

end FloerLinks.MovePlacement

end
