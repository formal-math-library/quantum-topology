/-
The annuli from the loops to the axes.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Export.Proofs.Bodies
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Export.Proofs.Tent

/-!
# The annuli of the closed diagram

The cylinder over an axis in the layer, with the pushed disc of the arc attached along the core as
a tent, is an annulus from the closed loop to the axis on the boundary.

## Main definitions

* `FloerTheory.BorderedUniqueness.axisSet`: the points of the surface over an axis.

## Main results

* `FloerTheory.BorderedUniqueness.IsExportSetting.exists_annulus`: **the annulus**.
-/

open scoped Manifold Topology Real
open Set Metric Function BorderedFloer BorderedFloer.Gluing BorderedFloer.AnalyticDiagramTest
  BorderedFloer.PointedMatchedCircle

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {M : Type*}

/-- The points of the surface over the axis `s`. -/
def axisSet (φ : ℝ × ℝ → M) (ψ : torusCircle.Surface → M) (s : Fin 2) :
    Set torusCircle.Surface :=
  {z | ∃ t : ℝ, ψ z = φ (axisPoint s t)}

/-- The parameters of an axis that lie in the marked disc. -/
def diameterTimes : Set ℝ :=
  Icc 0 (1 / 4) ∪ Icc (3 / 4) 1

/-- The height of the tent over the parameter `t` of an axis. -/
private def tentHeight (t : ℝ) : ℝ :=
  max 0 ((2 * t - 1 / 2) * (1 - (2 * t - 1 / 2)))

/-- The level of the point with parameters `t` and `r`, below zero in the layer and above in the
disc. -/
private def level (t r : ℝ) : ℝ :=
  (1 - r) * (1 + tentHeight t) - 1

private theorem tentHeight_nonneg (t : ℝ) : 0 ≤ tentHeight t :=
  le_max_left _ _

private theorem tentHeight_eq_zero_iff {t : ℝ} :
    tentHeight t = 0 ↔ t ≤ 1 / 4 ∨ 3 / 4 ≤ t := by
  rw [tentHeight, max_eq_left_iff]
  constructor
  · intro h
    by_contra hn
    rw [not_or, not_le, not_le] at hn
    nlinarith
  · rintro (h | h) <;> nlinarith

private theorem mem_tent_of_pos {t y : ℝ} (hy : 0 < y) (hle : y ≤ tentHeight t) :
    (2 * t - 1 / 2, y) ∈ tent :=
  ⟨hy.le, by
    rcases le_total ((2 * t - 1 / 2) * (1 - (2 * t - 1 / 2))) 0 with h | h
    · rw [tentHeight, max_eq_left h] at hle
      linarith
    · rwa [tentHeight, max_eq_right h] at hle⟩

private theorem level_le {t r : ℝ} (hr : 0 ≤ r) : level t r ≤ tentHeight t := by
  unfold level
  nlinarith [tentHeight_nonneg t]

private theorem level_injective {t r r' : ℝ} (h : level t r = level t r') : r = r' := by
  have h' : (1 - r) * (1 + tentHeight t) = (1 - r') * (1 + tentHeight t) := sub_left_inj.1 h
  have := mul_right_cancel₀ (by linarith [tentHeight_nonneg t] : (1 + tentHeight t : ℝ) ≠ 0) h'
  linarith

variable [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) (⊤ : ℕ∞) M] {H : AnalyticBorderedDiagram torusCircle}
  {o : Manifold.Orientation (𝓡∂ 3) M} {φ : ℝ × ℝ → M} {ψ : torusCircle.Surface → M}
  {e : H.Surface → M} {Hα Hβ : Set M} {turn : ℝ → ℝ} {Κ : torusCircle.Surface × ℝ → M}
  {h : M → M} (hE : IsExportSetting H o φ ψ e Hα Hβ turn Κ h)

include hE

/-- The axes lifted to the surface. -/
theorem IsExportSetting.exists_axisLift (s : Fin 2) :
    ∃ ζ : ℝ → torusCircle.Surface, Continuous ζ ∧ ∀ t, ψ (ζ t) = φ (axisPoint s t) := by
  have hψ := hE.piece.bordered.isEmbedding_boundary.1
  have hm : ∀ t, φ (axisPoint s t) ∈ range ψ := fun t => hE.range_eq ▸ mem_range_self _
  have hc : Continuous fun t => φ (axisPoint s t) := by
    refine hE.continuous.comp ?_
    unfold axisPoint
    split_ifs <;> fun_prop
  refine ⟨fun t => hψ.toHomeomorph.symm ⟨_, hm t⟩,
    hψ.toHomeomorph.symm.continuous.comp (hc.subtype_mk _), fun t => ?_⟩
  exact congrArg Subtype.val (hψ.toHomeomorph.apply_symm_apply ⟨_, hm t⟩)

omit [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) (⊤ : ℕ∞) M] hE in
/-- An axis is periodic. -/
theorem IsTorusPair.axis_fract (hT : IsTorusPair φ ψ) (s : Fin 2) (t : ℝ) :
    φ (axisPoint s t) = φ (axisPoint s (Int.fract t)) := by
  rw [hT.apply_eq_iff]
  fin_cases s
  · exact ⟨0, ⌊t⌋, by simp [axisPoint]⟩
  · exact ⟨⌊t⌋, 0, by simp [axisPoint]⟩

/-- **The annulus from a closed loop to its axis.** -/
theorem IsExportSetting.exists_annulus (s : Fin 2)
    {D : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → M} (hD : Topology.IsEmbedding D)
    (hDα : range D ⊆ Hα)
    (hDF : ∀ z, D z ∈ e '' {H.puncture}ᶜ ∪ ψ '' Surface.markedComplement torusCircle ↔
      ‖(z : EuclideanSpace ℝ (Fin 2))‖ = 1)
    (hDc : D '' {z | ‖(z : EuclideanSpace ℝ (Fin 2))‖ = 1} =
      e '' (range (H.arc s) \ {H.puncture}) ∪ ψ '' Surface.handleCore torusCircle s) :
    ∃ A : Circle × Icc (0 : ℝ) 1 → M, Topology.IsEmbedding A ∧
      range A = h '' range D ∪ Κ '' (axisSet φ ψ s ×ˢ Icc (0 : ℝ) 1) ∧
      range A ⊆ pushedLower h Κ Hα ∧
      (∀ u r, A (u, r) ∈ pushedUpper h Hβ ↔ r = 0) ∧
      (∀ u r, A (u, r) ∈ range ψ ↔ r = 1) ∧
      (∀ t : ℝ, A (Circle.exp (2 * π * t), 1) = φ (axisPoint s t)) ∧
      (range fun u => A (u, 0)) =
        h '' (e '' (range (H.arc s) \ {H.puncture}) ∪
          (fun t => φ (axisPoint s t)) '' diameterTimes) ∧
      (∀ t ∈ diameterTimes, A (Circle.exp (2 * π * t), 0) = h (φ (axisPoint s t))) ∧
      ∀ (z : torusCircle.Surface) (r : Icc (0 : ℝ) 1), ψ z = φ (axisPoint s 0) →
        A (1, r) = Κ (z, 1 - r) := by
  classical
  obtain ⟨ζ, hζc, hζ⟩ := hE.exists_axisLift s
  have hψi := hE.injective
  have hT := hE.torus
  -- the core as an arc in the rim of the disc
  have hcore : ∀ u ∈ Icc (0 : ℝ) 1, φ (axisPoint s (1 / 4 + u / 2)) ∈
      D '' {z | ‖(z : EuclideanSpace ℝ (Fin 2))‖ = 1} := fun u hu => by
    rw [hDc]
    exact .inr ((hT.mem_core_iff s _).2
      ⟨_, ⟨by linarith [hu.1], by linarith [hu.2]⟩, rfl⟩)
  let α₀ : Icc (0 : ℝ) 1 → closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun u =>
    hD.toHomeomorph.symm ⟨φ (axisPoint s (1 / 4 + (u : ℝ) / 2)),
      image_subset_range _ _ (hcore u u.2)⟩
  have hα₀ : ∀ u, D (α₀ u) = φ (axisPoint s (1 / 4 + (u : ℝ) / 2)) := fun u =>
    congrArg Subtype.val (hD.toHomeomorph.apply_symm_apply _)
  have hα₀c : Continuous α₀ := by
    refine hD.toHomeomorph.symm.continuous.comp (Continuous.subtype_mk ?_ _)
    exact ((hζc.comp (by fun_prop : Continuous fun u : Icc (0 : ℝ) 1 => 1 / 4 + (u : ℝ) / 2)) |>
      (hE.piece.bordered.isEmbedding_boundary.1.continuous.comp ·)).congr fun u => hζ _
  have hα₀n : ∀ u, ‖(α₀ u : EuclideanSpace ℝ (Fin 2))‖ = 1 := fun u => by
    obtain ⟨z, hz, he⟩ := hcore u u.2
    rw [hD.injective ((hα₀ u).trans he.symm)]
    exact hz
  let α : ℝ → EuclideanSpace ℝ (Fin 2) := fun u =>
    if hu : u ∈ Icc (0 : ℝ) 1 then (α₀ ⟨u, hu⟩ : _) else 0
  have hαe : ∀ u (hu : u ∈ Icc (0 : ℝ) 1), α u = α₀ ⟨u, hu⟩ := fun u hu => dif_pos hu
  obtain ⟨ω, hω0, hωn⟩ := exists_tentChart (α := α)
    (by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_subtype_val.comp hα₀c).congr fun u => (hαe u u.2).symm)
    (fun u hu v hv he => by
      rw [hαe u hu, hαe v hv] at he
      have := congrArg D (Subtype.ext he)
      rw [hα₀, hα₀] at this
      have := ((hT.axis_eq_iff ⟨by linarith [hu.1], by linarith [hu.2]⟩
        ⟨by linarith [hv.1], by linarith [hv.2]⟩).1 this).1
      linarith)
    fun u hu => by rw [hαe u hu, mem_sphere_zero_iff_norm]; exact hα₀n _
  have hbottom : ∀ p : tent, (p : ℝ × ℝ).2 = 0 →
      D (ω p) = φ (axisPoint s (1 / 4 + (p : ℝ × ℝ).1 / 2)) := fun p hp => by
    rw [← hα₀ ⟨_, fst_mem_of_mem_tent p.2⟩]
    exact congrArg D (Subtype.ext ((hω0 p hp).trans (hαe _ _)))
  -- the part of the rim off the core
  have htop : ∀ p : tent, (p : ℝ × ℝ).2 ≠ 0 → ∀ x, D (ω p) ≠ ψ x := fun p hp x he => by
    have hx : x ∈ Surface.markedComplement torusCircle :=
      hE.boundary_mem_lower_iff.1 (he ▸ hDα (mem_range_self _))
    have hn : ‖(ω p : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
      (hDF _).1 (he ▸ .inr (mem_image_of_mem ψ hx))
    rcases hDc.le (mem_image_of_mem D hn) with ⟨y, hy, hye⟩ | hc
    · exact hE.piece.ne_boundary hy.2 x (hye.trans he)
    obtain ⟨t, ht, hte⟩ := (hT.mem_core_iff s _).1 hc
    have hu : 2 * t - 1 / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hq : (2 * t - 1 / 2, (0 : ℝ)) ∈ tent :=
      ⟨le_rfl, mul_nonneg hu.1 (by linarith [hu.2])⟩
    have hh := hbottom ⟨_, hq⟩ rfl
    simp only [show 1 / 4 + (2 * t - 1 / 2) / 2 = t by ring] at hh
    rw [ω.injective (hD.injective (hte.trans hh.symm))] at hp
    exact hp rfl
  have hrimU : ∀ p : tent, (p : ℝ × ℝ).2 ≠ 0 → (D (ω p) ∈ Hβ ↔
      (p : ℝ × ℝ).2 = (p : ℝ × ℝ).1 * (1 - (p : ℝ × ℝ).1)) := fun p hp => by
    constructor
    · intro hm
      have hF : D (ω p) ∈ e '' {H.puncture}ᶜ ∪ ψ '' Surface.markedComplement torusCircle := by
        refine (hE.mem_both_iff.1 ⟨hDα (mem_range_self _), hm⟩).imp id fun hc => ?_
        exact image_mono (range_subset_iff.2 fun t => (markedCircle_mem t).2) hc
      exact ((hωn p).2 ((hDF _).1 hF)).resolve_left hp
    · intro hy
      rcases hDc.le (mem_image_of_mem D ((hωn p).1 (.inr hy))) with ⟨y, hy', hye⟩ | ⟨z, -, hz⟩
      · exact (hE.mem_both_iff.2 (.inl ⟨y, hy'.2, hye⟩)).2
      · exact absurd hz.symm (htop p hp z)
  -- the map of the rectangle
  set X : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc 0 1
  have : CompactSpace X := isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  let δ : ℝ × ℝ → M := fun v => if hv : v ∈ tent then h (D (ω ⟨v, hv⟩)) else h (D (α₀ 0))
  let F : X → M := fun p =>
    if level p.1.1 p.1.2 ≤ 0 then Κ (ζ p.1.1, 1 + level p.1.1 p.1.2)
    else δ (2 * p.1.1 - 1 / 2, level p.1.1 p.1.2)
  have hlc : Continuous fun p : X => level p.1.1 p.1.2 := by
    unfold level tentHeight
    fun_prop
  have hl1 : ∀ p : X, level p.1.1 p.1.2 ≤ 0 → 1 + level p.1.1 p.1.2 ∈ Icc (0 : ℝ) 1 :=
    fun p hp => ⟨by
      unfold level
      nlinarith [p.2.2.2, tentHeight_nonneg p.1.1], by linarith⟩
  have hFd : ∀ (p : X) (hp : ¬level p.1.1 p.1.2 ≤ 0), F p = h (D (ω
      ⟨(2 * p.1.1 - 1 / 2, level p.1.1 p.1.2),
        mem_tent_of_pos (not_le.1 hp) (level_le p.2.2.1)⟩)) := fun p hp => by
    simp only [F, if_neg hp]
    exact dif_pos _
  have hFl : ∀ p : X, level p.1.1 p.1.2 ≤ 0 → F p = Κ (ζ p.1.1, 1 + level p.1.1 p.1.2) :=
    fun p hp => if_pos hp
  have hFc : Continuous F := by
    rw [← continuousOn_univ, ← show {p : X | level p.1.1 p.1.2 ≤ 0} ∪
        {p : X | 0 ≤ level p.1.1 p.1.2 ∧ 2 * p.1.1 - 1 / 2 ∈ Icc (0 : ℝ) 1} = univ from
      eq_univ_of_forall fun p => (le_or_gt (level p.1.1 p.1.2) 0).imp id fun hp =>
        ⟨hp.le, fst_mem_of_mem_tent (mem_tent_of_pos hp (level_le p.2.2.1))⟩]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_le hlc continuous_const) ?_
    · refine ContinuousOn.congr ?_ hFl
      exact hE.push.continuousOn_layer.comp
        ((hζc.comp (by fun_prop)).prodMk (continuous_const.add hlc)).continuousOn
        fun p hp => ⟨mem_univ _, hl1 p hp⟩
    · have hmem : ∀ p ∈ {p : X | 0 ≤ level p.1.1 p.1.2 ∧ 2 * p.1.1 - 1 / 2 ∈ Icc (0 : ℝ) 1},
          (2 * p.1.1 - 1 / 2, level p.1.1 p.1.2) ∈ tent := fun p hp => ⟨hp.1, by
        have hh := level_le (t := p.1.1) p.2.2.1
        rwa [tentHeight, max_eq_right (mul_nonneg hp.2.1 (by linarith [hp.2.2]))] at hh⟩
      rw [continuousOn_iff_continuous_domRestrict]
      refine ((hE.push.isEmbedding.continuous.comp (hD.continuous.comp ω.continuous)).comp
        (Continuous.subtype_mk (((by fun_prop : Continuous fun p : X => 2 * p.1.1 - 1 / 2).prodMk
          hlc).comp continuous_subtype_val) fun p => hmem p.1 p.2)).congr fun ⟨p, hp⟩ => ?_
      show _ = F p
      by_cases h0 : level p.1.1 p.1.2 ≤ 0
      · rw [hFl p h0]
        have h0' : level p.1.1 p.1.2 = 0 := le_antisymm h0 hp.1
        show h (D (ω ⟨_, _⟩)) = _
        rw [hbottom _ h0']
        show h (φ (axisPoint s (1 / 4 + (2 * p.1.1 - 1 / 2) / 2))) = _
        rw [show 1 / 4 + (2 * p.1.1 - 1 / 2) / 2 = p.1.1 by ring, ← hζ,
          hE.push.apply_boundary, h0', add_zero]
      · exact (hFd p h0).symm
    · exact (isClosed_le continuous_const hlc).inter
        (isClosed_Icc.preimage (by fun_prop : Continuous fun p : X => 2 * p.1.1 - 1 / 2))
  let q : X → Circle × Icc (0 : ℝ) 1 := fun p =>
    (Circle.exp (2 * π * p.1.1), ⟨p.1.2, p.2.2⟩)
  have hqc : Continuous q := by fun_prop
  have hqi : ∀ p p' : X, q p = q p' ↔ SameTurn p.1.1 p'.1.1 ∧ p.1.2 = p'.1.2 := fun p p' => by
    rw [← exp_two_pi_eq_iff p.2.1 p'.2.1, ← Circle.coe_exp, ← Circle.coe_exp]
    simp only [q, Prod.mk.injEq, Subtype.mk.injEq, Circle.coe_inj]
  have hsame : ∀ p p' : X, SameTurn p.1.1 p'.1.1 → ζ p.1.1 = ζ p'.1.1 ∧
      tentHeight p.1.1 = tentHeight p'.1.1 := fun p p' hs => by
    have h0 : ζ 0 = ζ 1 := hψi (by
      rw [hζ, hζ, hT.axis_fract s 1, Int.fract_one])
    rcases hs with e' | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e']; exact ⟨rfl, rfl⟩
    · rw [e1, e2]; exact ⟨h0, by norm_num [tentHeight]⟩
    · rw [e1, e2]; exact ⟨h0.symm, by norm_num [tentHeight]⟩
  have hcross : ∀ p p' : X, level p.1.1 p.1.2 ≤ 0 → ¬level p'.1.1 p'.1.2 ≤ 0 → F p ≠ F p' :=
    fun p p' hp hp' he => by
      rw [hFl p hp, hFd p' hp'] at he
      obtain ⟨-, hy⟩ := (hE.push.apply_eq_layer_iff (hl1 p hp)).1 he.symm
      exact htop _ (ne_of_gt (not_le.1 hp')) _ hy
  have hfib : ∀ p p' : X, q p = q p' ↔ F p = F p' := fun p p' => by
    rw [hqi]
    constructor
    · rintro ⟨hs, hr⟩
      obtain ⟨hz, ht⟩ := hsame p p' hs
      have hlev : level p.1.1 p.1.2 = level p'.1.1 p'.1.2 := by rw [level, level, ht, hr]
      by_cases hp : level p.1.1 p.1.2 ≤ 0
      · rw [hFl p hp, hFl p' (hlev ▸ hp), hz, hlev]
      · have ht0 : ¬(p.1.1 ≤ 1 / 4 ∨ 3 / 4 ≤ p.1.1) := fun hh => hp <| by
          have := level_le (t := p.1.1) p.2.2.1
          rwa [tentHeight_eq_zero_iff.2 hh] at this
        rcases hs with e' | ⟨e1, -⟩ | ⟨e1, -⟩
        · exact congrArg F (Subtype.ext (Prod.ext e' hr))
        all_goals exact absurd (by rw [e1]; norm_num) ht0
    · intro he
      by_cases hp : level p.1.1 p.1.2 ≤ 0 <;> by_cases hp' : level p'.1.1 p'.1.2 ≤ 0
      · rw [hFl p hp, hFl p' hp'] at he
        have h2 := hE.push.injOn_layer (show (_, _) ∈ univ ×ˢ Icc (0 : ℝ) 1 from
          ⟨mem_univ _, hl1 p hp⟩) (show (_, _) ∈ univ ×ˢ Icc (0 : ℝ) 1 from
          ⟨mem_univ _, hl1 p' hp'⟩) he
        obtain ⟨hz, hl⟩ := Prod.mk.injEq _ _ _ _ ▸ h2
        have ha := congrArg ψ hz
        rw [hζ, hζ, hT.axis_fract s p.1.1, hT.axis_fract s p'.1.1] at ha
        have hfr := ((hT.axis_eq_iff ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
          ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩).1 ha).1
        have hs : SameTurn p.1.1 p'.1.1 := by
          rcases p.2.1.2.lt_or_eq with h1 | h1 <;> rcases p'.2.1.2.lt_or_eq with h2 | h2
          · exact .inl (by rwa [Int.fract_eq_self.2 ⟨p.2.1.1, h1⟩,
              Int.fract_eq_self.2 ⟨p'.2.1.1, h2⟩] at hfr)
          · exact .inr (.inl ⟨by rwa [Int.fract_eq_self.2 ⟨p.2.1.1, h1⟩, h2, Int.fract_one] at hfr,
              h2⟩)
          · exact .inr (.inr ⟨h1, by
              rw [h1, Int.fract_one, Int.fract_eq_self.2 ⟨p'.2.1.1, h2⟩] at hfr
              exact hfr.symm⟩)
          · exact .inl (h1.trans h2.symm)
        refine ⟨hs, level_injective (t := p.1.1) ?_⟩
        rw [level, level] at hl ⊢
        rw [(hsame p p' hs).2] at hl ⊢
        linarith
      · exact absurd he (hcross p p' hp hp')
      · exact absurd he.symm (hcross p' p hp' hp)
      · rw [hFd p hp, hFd p' hp'] at he
        have h2 := congrArg Subtype.val
          (ω.injective (hD.injective (hE.push.isEmbedding.injective he)))
        simp only [Prod.mk.injEq] at h2
        obtain ⟨ht, hl⟩ := h2
        have ht' : p.1.1 = p'.1.1 := by linarith
        rw [ht'] at hl
        exact ⟨.inl ht', level_injective hl⟩
  have hqs : Surjective q := fun ⟨u, r⟩ => by
    obtain ⟨x, rfl⟩ := Circle.exp_surjective u
    refine ⟨⟨(Int.fract (x / (2 * π)), r), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, r.2⟩,
      Prod.ext (Circle.exp_eq_exp.2 ⟨-⌊x / (2 * π)⌋, ?_⟩) rfl⟩
    show 2 * π * Int.fract (x / (2 * π)) = _
    rw [← Int.self_sub_floor]
    push_cast
    field_simp
    ring
  have : Nonempty M := ⟨ψ (ζ 0)⟩
  obtain ⟨A, hA, hAr, hAq⟩ := exists_embedding_of_fibres hqc hqs hFc hfib
  have hout : ∀ t ∈ diameterTimes, t ∈ Icc (0 : ℝ) 1 ∧ tentHeight t = 0 := fun t ht => by
    rcases ht with ht | ht
    · exact ⟨⟨ht.1, ht.2.trans (by norm_num)⟩, tentHeight_eq_zero_iff.2 (.inl ht.2)⟩
    · exact ⟨⟨le_trans (by norm_num) ht.1, ht.2⟩, tentHeight_eq_zero_iff.2 (.inr ht.1)⟩
  have hzero : ∀ t ∈ diameterTimes, A (Circle.exp (2 * π * t), 0) = h (φ (axisPoint s t)) :=
    fun t ht => by
      obtain ⟨ht1, ht0⟩ := hout t ht
      have hl : level t 0 = 0 := by rw [level, ht0]; ring
      refine ((hAq ⟨(t, 0), ht1, left_mem_Icc.2 zero_le_one⟩).trans (hFl _ hl.le)).trans ?_
      show Κ (ζ t, 1 + level t 0) = _
      rw [hl, add_zero, ← hE.push.apply_boundary, hζ]
  refine ⟨A, hA, ?_, ?_, fun u r => ?_, fun u r => ?_, fun t => ?_, ?_, hzero, fun z r hz => ?_⟩
  · rw [hAr]
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      by_cases hp : level p.1.1 p.1.2 ≤ 0
      · exact .inr ⟨(ζ p.1.1, 1 + level p.1.1 p.1.2), ⟨⟨_, hζ _⟩, hl1 p hp⟩, (hFl p hp).symm⟩
      · exact .inl ⟨_, mem_range_self _, (hFd p hp).symm⟩
    · rintro (⟨_, ⟨w, rfl⟩, rfl⟩ | ⟨⟨z, l⟩, ⟨⟨t, hz⟩, hl⟩, rfl⟩)
      · obtain ⟨⟨⟨u, y⟩, hv⟩, rfl⟩ := ω.surjective w
        have hu := fst_mem_of_mem_tent hv
        set t := 1 / 4 + u / 2 with htdef
        have hu' : 2 * t - 1 / 2 = u := by rw [htdef]; ring
        have hτ : tentHeight t = u * (1 - u) := by
          rw [tentHeight, hu', max_eq_right (mul_nonneg hu.1 (by linarith [hu.2]))]
        set r := 1 - (1 + y) / (1 + tentHeight t) with hr
        have hpos : (0 : ℝ) < 1 + tentHeight t := by linarith [tentHeight_nonneg t]
        have hr01 : r ∈ Icc (0 : ℝ) 1 := by
          have h1 : (1 + y) / (1 + tentHeight t) ≤ 1 := by
            rw [div_le_one hpos, hτ]
            linarith [hv.2]
          have h2 : 0 ≤ (1 + y) / (1 + tentHeight t) := div_nonneg (by linarith [hv.1]) hpos.le
          exact ⟨by linarith, by linarith⟩
        have hlev : level t r = y := by
          rw [level, hr]
          field_simp
          ring
        have htI : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
        refine ⟨⟨(t, r), htI, hr01⟩, ?_⟩
        rcases hv.1.eq_or_lt with h0 | h0
        · have h0' : y = 0 := h0.symm
          subst h0'
          rw [hFl _ (show level t r ≤ 0 from hlev.le)]
          show Κ (ζ t, 1 + level t r) = _
          rw [hlev, add_zero, ← hE.push.apply_boundary, hζ, hbottom ⟨(u, 0), hv⟩ rfl]
        · rw [hFd _ (show ¬level t r ≤ 0 by rw [hlev]; exact not_le.2 h0)]
          simp only [hu', hlev]
      · set t' := Int.fract t
        have hz' : z = ζ t' := hψi (by rw [hζ, hz, hT.axis_fract s t])
        have hpos : (0 : ℝ) < 1 + tentHeight t' := by linarith [tentHeight_nonneg t']
        have hr01 : 1 - l / (1 + tentHeight t') ∈ Icc (0 : ℝ) 1 := by
          have h1 : l / (1 + tentHeight t') ≤ 1 := by
            rw [div_le_one hpos]
            linarith [hl.2, tentHeight_nonneg t']
          have h2 : 0 ≤ l / (1 + tentHeight t') := div_nonneg hl.1 hpos.le
          exact ⟨by linarith, by linarith⟩
        have hlev : level t' (1 - l / (1 + tentHeight t')) = l - 1 := by
          rw [level]
          field_simp
          ring
        refine ⟨⟨(t', 1 - l / (1 + tentHeight t')),
          ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, hr01⟩, ?_⟩
        rw [hFl _ (show level t' (1 - l / (1 + tentHeight t')) ≤ 0 by rw [hlev]; linarith [hl.2]),
          hz']
        show Κ (ζ t', 1 + level t' _) = _
        rw [hlev, add_sub_cancel]
  · rintro _ ⟨v, rfl⟩
    obtain ⟨p, rfl⟩ := hqs v
    rw [hAq]
    by_cases hp : level p.1.1 p.1.2 ≤ 0
    · rw [hFl p hp]
      exact layer_mem_lower (hl1 p hp)
    · rw [hFd p hp]
      exact hE.apply_mem_lower_iff.2 (.inl (hDα (mem_range_self _)))
  · obtain ⟨p, hp⟩ := hqs (u, r)
    rw [← hp, hAq, ← show (q p).2 = r from congrArg Prod.snd hp, Subtype.ext_iff]
    show F p ∈ pushedUpper h Hβ ↔ p.1.2 = 0
    by_cases hl : level p.1.1 p.1.2 ≤ 0
    · rw [hFl p hl, hE.layer_mem_upper_iff (hl1 p hl), ← hψi.mem_set_image, hζ,
        hT.axis_mem_markedDisc_iff s p.2.1, ← tentHeight_eq_zero_iff]
      constructor
      · rintro ⟨h1, h2⟩
        rw [level, h2] at h1
        linarith
      · intro h0
        have hτ : tentHeight p.1.1 = 0 := by
          refine le_antisymm ?_ (tentHeight_nonneg _)
          rw [level, h0] at hl
          linarith
        exact ⟨by rw [level, h0, hτ]; ring, hτ⟩
    · rw [hFd p hl, hE.apply_mem_upper_iff, hrimU _ (ne_of_gt (not_le.1 hl))]
      have hv := mem_tent_of_pos (not_le.1 hl) (level_le (t := p.1.1) p.2.2.1)
      have hτ : (2 * p.1.1 - 1 / 2) * (1 - (2 * p.1.1 - 1 / 2)) = tentHeight p.1.1 :=
        (max_eq_right (hv.1.trans hv.2)).symm
      show level p.1.1 p.1.2 = (2 * p.1.1 - 1 / 2) * (1 - (2 * p.1.1 - 1 / 2)) ↔ _
      rw [hτ]
      refine ⟨fun h0 => level_injective (t := p.1.1) (h0.trans ?_), fun h0 => ?_⟩
      · rw [level]; ring
      · rw [level, h0]; ring
  · obtain ⟨p, hp⟩ := hqs (u, r)
    rw [← hp, hAq, ← show (q p).2 = r from congrArg Prod.snd hp, Subtype.ext_iff]
    show F p ∈ range ψ ↔ p.1.2 = 1
    by_cases hl : level p.1.1 p.1.2 ≤ 0
    · rw [hFl p hl, hE.layer_mem_boundary_iff (hl1 p hl)]
      refine ⟨fun h0 => level_injective (t := p.1.1) ?_, fun h0 => ?_⟩
      · have h1 : level p.1.1 1 = -1 := by rw [level]; ring
        linarith
      · rw [level, h0]; ring
    · rw [hFd p hl]
      refine iff_of_false (hE.apply_notMem_boundary _) fun h0 => hl ?_
      rw [level, h0]
      norm_num
  · have ht : Int.fract t ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    have he : Circle.exp (2 * π * t) = Circle.exp (2 * π * Int.fract t) := Circle.exp_eq_exp.2
      ⟨⌊t⌋, by rw [← Int.self_sub_floor]; ring⟩
    have hl : level (Int.fract t) 1 = -1 := by rw [level]; ring
    rw [he, hT.axis_fract s t]
    refine ((hAq ⟨(Int.fract t, 1), ht, right_mem_Icc.2 zero_le_one⟩).trans
      (hFl _ (by rw [hl]; norm_num))).trans ?_
    show Κ (ζ (Int.fract t), 1 + level (Int.fract t) 1) = _
    rw [hl, show (1 : ℝ) + -1 = 0 by norm_num, hE.push.apply_zero, hζ]
  · ext x
    constructor
    · rintro ⟨u, rfl⟩
      obtain ⟨p, hp⟩ := hqs (u, 0)
      have h0 : p.1.2 = 0 := congrArg (fun v : Circle × Icc (0 : ℝ) 1 => (v.2 : ℝ)) hp
      show A (u, 0) ∈ _
      by_cases hl : level p.1.1 p.1.2 ≤ 0
      · have hτ : tentHeight p.1.1 = 0 := by
          refine le_antisymm ?_ (tentHeight_nonneg _)
          rw [level, h0] at hl
          linarith
        refine ⟨φ (axisPoint s p.1.1), .inr ⟨p.1.1, (tentHeight_eq_zero_iff.1 hτ).imp
          (fun h' => ⟨p.2.1.1, h'⟩) fun h' => ⟨h', p.2.1.2⟩, rfl⟩, ?_⟩
        rw [← hp, hAq, hFl p hl, level, h0, hτ, ← hζ, hE.push.apply_boundary]
        norm_num
      · rw [← hp, hAq, hFd p hl]
        refine mem_image_of_mem h ?_
        have hv := mem_tent_of_pos (not_le.1 hl) (level_le (t := p.1.1) p.2.2.1)
        have hτ : (2 * p.1.1 - 1 / 2) * (1 - (2 * p.1.1 - 1 / 2)) = tentHeight p.1.1 :=
          (max_eq_right (hv.1.trans hv.2)).symm
        have hn : ‖(ω ⟨_, hv⟩ : EuclideanSpace ℝ (Fin 2))‖ = 1 := (hωn _).1 (.inr (by
          show level p.1.1 p.1.2 = _
          rw [hτ, level, h0]; ring))
        rcases hDc.le (mem_image_of_mem D hn) with hy | ⟨z, -, hz⟩
        · exact .inl hy
        · exact absurd hz.symm (htop _ (ne_of_gt (not_le.1 hl)) z)
    · rintro ⟨y, hy | ⟨t, ht, rfl⟩, rfl⟩
      · obtain ⟨w, hw, rfl⟩ := hDc.ge (Or.inl hy)
        obtain ⟨⟨⟨u, v⟩, hv⟩, rfl⟩ := ω.surjective w
        have hv0 : v ≠ 0 := fun h0 => by
          obtain ⟨x, hx, hxe⟩ := hy
          have hb := hbottom ⟨(u, v), hv⟩ h0
          rw [← hζ] at hb
          exact hE.piece.ne_boundary hx.2 _ (hxe.trans hb)
        have hvτ : v = u * (1 - u) := ((hωn ⟨(u, v), hv⟩).2 hw).resolve_left hv0
        set t := 1 / 4 + u / 2 with htdef
        have hu' : 2 * t - 1 / 2 = u := by rw [htdef]; ring
        have hu := fst_mem_of_mem_tent hv
        have hlev : level t 0 = v := by
          rw [level, tentHeight, hu', max_eq_right (mul_nonneg hu.1 (by linarith [hu.2])), hvτ]
          ring
        have hl : ¬level t 0 ≤ 0 := by
          rw [hlev]
          exact not_le.2 (lt_of_le_of_ne' hv.1 hv0)
        refine ⟨Circle.exp (2 * π * t), ((hAq ⟨(t, 0), ⟨by linarith [hu.1], by linarith [hu.2]⟩,
          left_mem_Icc.2 zero_le_one⟩).trans (hFd _ hl)).trans ?_⟩
        simp only [hu', hlev]
      · exact ⟨_, hzero t ht⟩
  · have hz' : z = ζ 0 := hψi (hz.trans (hζ 0).symm)
    have hl : level 0 (r : ℝ) = -(r : ℝ) := by
      rw [level, tentHeight_eq_zero_iff.2 (.inl (by norm_num))]; ring
    have h1 := (hAq ⟨(0, (r : ℝ)), left_mem_Icc.2 zero_le_one, r.2⟩).trans
      (hFl _ (show level 0 (r : ℝ) ≤ 0 by rw [hl]; linarith [r.2.1]))
    simp only [q, mul_zero, Circle.exp_zero, hl] at h1
    rw [hz', h1, sub_eq_add_neg]

end FloerTheory.BorderedUniqueness

end
