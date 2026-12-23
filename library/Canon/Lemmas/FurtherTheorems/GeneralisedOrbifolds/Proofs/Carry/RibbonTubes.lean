/-
Tubes round the ribbons of a graph.
-/
import Canon.Homfly.GraphBasis.Proofs.Spanning.GraphEnds
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Carry.RibbonTimes

/-!
# Tubes round the ribbons of a graph

The ribbons of a graph have disjoint tubes, in which the graph is only the axis.  Near a free base
a ribbon is vertical, and so the tube meets the levels near the face in neighbourhoods of the end.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_tubes`: the tubes.
* `FurtherTheorems.GeneralisedOrbifolds.ribbonPoints_framedColumn`: the ribbons in a tube.
-/

open CategoryTheory DGGPR DGGPR.Spanning MonoidalCategory RibbonGraphB Set SkeinStructure.GraphBasis
open TangleB (revParam revParam_revParam)
open scoped ContDiff Topology

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D : Diagram A B} {r : Fin D.graph.ribbons}

/-- **The tube towards a free base** follows a vertical strand to the face. -/
theorem IsTubeTime.exists_freeHeights {G : Set (ℝ × ℝ × ℝ)} {f : ℝ → ℝ} (hf : IsTubeTime D G r f)
    (hbase : ∃ e c top, (r, e) ∈ D.graph.legs c top) {e : Bool} (he : D.graph.IsFree (r, e)) :
    ∃ top, ∃ a ∈ (if top then B else A).pts, ∃ c₀ > (0 : ℝ),
      orientedStrand D r (level (e == D.graph.dir r)) = (a.1.1, a.1.2, level top) ∧
      ∀ η > (0 : ℝ), ∃ z₀ ∈ tubeMiddle D r, ∀ z ∈ Icc (-1 : ℝ) 2 ∪ tubeMiddle D r,
        (if e = D.graph.dir r then z₀ ≤ z else z ≤ z₀) →
        (orientedStrand D r (f z)).1 = a.1.1 ∧ (orientedStrand D r (f z)).2.1 = a.1.2 ∧
        orientedFraming D r (f z) = (a.2.1.1, a.2.1.2, 0) ∧
        (deriv (orientedStrand D r) (f z)).1 = 0 ∧ (deriv (orientedStrand D r) (f z)).2.1 = 0 ∧
        c₀ < |(deriv (orientedStrand D r) (f z)).2.2| ∧
        |(orientedStrand D r (f z)).2.2 - level top| < η := by
  obtain ⟨top, a, ha, θ, hθ, hend, hv⟩ := exists_verticalEnd he
  have hl : level (e == D.graph.dir r) ∈ Icc (0 : ℝ) 1 := by
    cases e == D.graph.dir r <;> simp [level]
  have hne := (hv _ hl (by rw [sub_self, abs_zero]; exact hθ.le)).2.2.2.2.2
  refine ⟨top, a, ha, |(deriv (orientedStrand D r) (level (e == D.graph.dir r))).2.2| / 2,
    half_pos (abs_pos.2 hne), hend, fun η hη => ?_⟩
  set ze : ℝ := if e = D.graph.dir r then 3 else -2 with hze
  have hfe : f ze = level (e == D.graph.dir r) := hf.free e he
  have hc : Continuous fun z => orientedStrand D r (f z) :=
    contDiff_orientedStrand.continuous.comp hf.smooth.continuous
  have hd : Continuous fun z => deriv (orientedStrand D r) (f z) :=
    (contDiff_infty_iff_deriv.1 contDiff_orientedStrand).2.continuous.comp hf.smooth.continuous
  have hev : ∀ᶠ z in 𝓝 ze, |f z - f ze| < θ ∧
      |(deriv (orientedStrand D r) (f ze)).2.2| / 2 < |(deriv (orientedStrand D r) (f z)).2.2| ∧
      |(orientedStrand D r (f z)).2.2 - level top| < η := by
    refine ((hf.smooth.continuous.sub continuous_const).abs.tendsto ze).eventually_lt_const ?_
      |>.and (((hd.snd.snd.abs.tendsto ze).eventually_const_lt ?_).and
        (((hc.snd.snd.sub continuous_const).abs.tendsto ze).eventually_lt_const ?_))
    · simpa using hθ
    · exact half_lt_self (abs_pos.2 (hfe ▸ hne))
    · simpa [hfe, hend] using hη
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨z₀, hz₀, hnear⟩ : ∃ z₀ ∈ tubeMiddle D r, ∀ z ∈ Icc (-1 : ℝ) 2 ∪ tubeMiddle D r,
      (if e = D.graph.dir r then z₀ ≤ z else z ≤ z₀) → |z - ze| < ρ := by
    rw [tubeMiddle_of_isFree hbase he]
    have := lt_min (half_pos hρ) one_pos
    have := min_le_left (ρ / 2) 1
    have := min_le_right (ρ / 2) 1
    split_ifs at hze ⊢
    · refine ⟨3 - min (ρ / 2) 1, ⟨by linarith, by linarith⟩, fun z hz hz0 => abs_lt.2 ?_⟩
      rcases hz with hz | hz <;> constructor <;> linarith [hz.1, hz.2]
    · refine ⟨-2 + min (ρ / 2) 1, ⟨by linarith, by linarith⟩, fun z hz hz0 => abs_lt.2 ?_⟩
      rcases hz with hz | hz <;> constructor <;> linarith [hz.1, hz.2]
  refine ⟨z₀, hz₀, fun z hz hzz => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hball (show dist z ze < ρ from hnear z hz hzz)
  rw [hfe] at h1 h2
  obtain ⟨k1, k2, k3, k4, k5, -⟩ := hv _ (Ioo_subset_Icc_self (hf.mem_Ioo z hz)) h1.le
  exact ⟨k1, k2, k3, k4, k5, h2, h3⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Where an arc is vertical its column holds a neighbourhood in the level. -/
theorem exists_level_nhd {w c₀ : ℝ} (hw : 0 < w) (hc₀ : 0 < c₀) (a : ℝ × ℝ) {v : ℝ × ℝ}
    (hv : v ≠ 0) : ∃ Q : Set (ℝ × ℝ), IsOpen Q ∧ a ∈ Q ∧
      ∀ q ∈ Q, ∀ (γ ν : ℝ → ℝ × ℝ × ℝ) (f : ℝ → ℝ) (t : ℝ), (γ (f t)).1 = a.1 →
        (γ (f t)).2.1 = a.2 → ν (f t) = (v.1, v.2, 0) → (deriv γ (f t)).1 = 0 →
        (deriv γ (f t)).2.1 = 0 → c₀ < |(deriv γ (f t)).2.2| →
        ∃ p : ℝ × ℝ × ℝ, (p.1, p.2.1) ∈ openSquare ∧ p.2.2 = t ∧
          framedColumn γ ν w f p = (q.1, q.2, (γ (f t)).2.2) := by
  have hn : 0 < v.1 ^ 2 + v.2 ^ 2 := by
    by_contra hcon
    exact hv (Prod.ext (show v.1 = 0 by nlinarith [sq_nonneg v.1, sq_nonneg v.2])
      (show v.2 = 0 by nlinarith [sq_nonneg v.1, sq_nonneg v.2]))
  refine ⟨{q | |(q.1 - a.1) * v.1 + (q.2 - a.2) * v.2| < w / 2 * (v.1 ^ 2 + v.2 ^ 2) ∧
      |-(q.1 - a.1) * v.2 + (q.2 - a.2) * v.1| < w / 2 * (v.1 ^ 2 + v.2 ^ 2) * c₀},
    ?_, ⟨by simp; positivity, by simp; positivity⟩, fun q hq γ ν f t k1 k2 k3 k4 k5 k6 => ?_⟩
  · have h1 : Continuous fun q : ℝ × ℝ => |(q.1 - a.1) * v.1 + (q.2 - a.2) * v.2| := by fun_prop
    have h2 : Continuous fun q : ℝ × ℝ => |-(q.1 - a.1) * v.2 + (q.2 - a.2) * v.1| := by fun_prop
    exact (isOpen_lt h1 continuous_const).inter (isOpen_lt h2 continuous_const)
  obtain ⟨hq1, hq2⟩ := hq
  set c := (deriv γ (f t)).2.2 with hc
  have hc0 : c ≠ 0 := fun h0 => by
    rw [h0, abs_zero] at k6
    linarith
  set n := v.1 ^ 2 + v.2 ^ 2 with hndef
  set X := ((q.1 - a.1) * v.1 + (q.2 - a.2) * v.2) / n with hX
  set Y := (-(q.1 - a.1) * v.2 + (q.2 - a.2) * v.1) / (c * n) with hY
  have hXb : |X| < w / 2 := by
    rw [hX, abs_div, abs_of_pos hn, div_lt_iff₀ hn]
    exact hq1
  have hYb : |Y| < w / 2 := by
    rw [hY, abs_div, abs_mul, abs_of_pos hn, div_lt_iff₀ (mul_pos (abs_pos.2 hc0) hn)]
    calc _ < w / 2 * n * c₀ := hq2
      _ ≤ w / 2 * n * |c| := mul_le_mul_of_nonneg_left k6.le (by positivity)
      _ = _ := by ring
  have key : ∀ Z, |Z| < w / 2 → 1 / 2 + Z / w ∈ Ioo (0 : ℝ) 1 := fun Z hZ => by
    have h1 : |Z / w| < 1 / 2 := by
      rw [abs_div, abs_of_pos hw, div_lt_iff₀ hw]
      linarith
    obtain ⟨h2, h3⟩ := abs_lt.1 h1
    constructor <;> linarith
  refine ⟨(1 / 2 + X / w, 1 / 2 + Y / w, t), ⟨key X hXb, key Y hYb⟩, rfl, ?_⟩
  have e1 : γ (f t) = (a.1, a.2, (γ (f t)).2.2) := Prod.ext k1 (Prod.ext k2 rfl)
  have e2 : deriv γ (f t) = (0, 0, c) := Prod.ext k4 (Prod.ext k5 rfl)
  generalize (γ (f t)).2.2 = z at e1 ⊢
  simp only [framedColumn, Function.comp_apply, columnScale, strandTube, add_sub_cancel_left,
    mul_div_cancel₀ _ hw.ne', e1, e2, k3, cross3, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
    Prod.mk.injEq]
  refine ⟨?_, ?_, by ring⟩ <;> rw [hX, hY] <;> field_simp <;> rw [hndef] <;> ring

/-- Inside a ribbon all is in the open cube. -/
theorem orientedStrand_mem_openCube_of_mem_Ioo {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    orientedStrand D r s ∈ openCube :=
  orientedStrand_mem_openCube (Or.inr (Ioo_subset_Icc_self hs)) fun e _ es => by
    rw [es] at hs
    revert hs
    cases e == D.graph.dir r <;> simp [level]

/-- A point of a ribbon without its number. -/
theorem mem_ribbonPoints_iff
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × Fin D.graph.ribbons} :
    z ∈ ribbonPoints D ↔ (z.1, z.2.1, z.2.2.1, 𝟙_ C) ∈ shape D (fun _ => 𝟙_ C) ∧
      ∃ s ∈ Icc (0 : ℝ) 1, z.1 = orientedStrand D z.2.2.2 s := by
  constructor
  · rintro ⟨hz, r, s, hs, x, hx, y, hy, k, rfl⟩
    exact ⟨⟨hz, r, s, hs, x, hx, y, hy, k, rfl⟩, revParam (!D.graph.dir r) s,
      revParam_mem_Icc_iff.2 hs, by rw [orientedStrand, revParam_revParam]⟩
  · obtain ⟨p, τ, ν, r⟩ := z
    rintro ⟨⟨hz, r', s, hs, x, hx, y, hy, k, e⟩, s', hs', e'⟩
    simp only [Prod.mk.injEq, and_true] at e
    obtain ⟨e₁, e₂, e₃⟩ := e
    obtain rfl := (D.strand_injective r' r s _ hs (revParam_mem_Icc_iff.2 hs')
      (e₁.symm.trans e')).1
    exact ⟨hz, r', s, hs, x, hx, y, hy, k, by rw [e₁, e₂, e₃]⟩

/-- **The ribbons in a column round an arc.** -/
theorem ribbonPoints_framedColumn {L : Set ℝ} {w : ℝ} {f : ℝ → ℝ} (hw : 0 < w)
    (hf : ContDiff ℝ ∞ f) (hf' : ∀ t, 0 < deriv f t) (hL : ∀ t ∈ L, f t ∈ Ioo (0 : ℝ) 1)
    (hax : ∀ p : ℝ × ℝ × ℝ, (p.1, p.2.1) ∈ unitSquare → p.2.2 ∈ L →
      framedColumn (orientedStrand D r) (orientedFraming D r) w f p ∈ D.support →
        p.1 = 1 / 2 ∧ p.2.1 = 1 / 2) :
    {z ∈ ribbonPoints D | z.1 ∈ framedColumn (orientedStrand D r) (orientedFraming D r) w f ''
        {p | (p.1, p.2.1) ∈ unitSquare ∧ p.2.2 ∈ L}} =
      push (framedColumn (orientedStrand D r) (orientedFraming D r) w f) ''
        {w | ∃ t ∈ L, ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ k : ℝ,
          w = ((1 / 2, 1 / 2, t), (0, 0, x), (y, 0, k), r)} := by
  have hdom : ∀ t ∈ L, f t ∈ Icc (0 : ℝ) 1 := fun t ht => Ioo_subset_Icc_self (hL t ht)
  have h := shape_framedColumn hw hf hf' (fun t ht => Or.inr (hdom t ht))
    (fun t ht => orientedStrand_mem_openCube_of_mem_Ioo (hL t ht)) hax fun _ => 𝟙_ C
  have hval : ∀ t, framedColumn (orientedStrand D r) (orientedFraming D r) w f (1 / 2, 1 / 2, t) =
      orientedStrand D r (f t) := fun t => by
    rw [framedColumn, Function.comp_apply, columnScale_middle, strandTube_axis]
  ext ⟨p, τ, ν, r'⟩
  constructor
  · rintro ⟨hz, hzt⟩
    obtain ⟨hsh, s, hs, es⟩ := mem_ribbonPoints_iff.1 hz
    obtain ⟨z', hz', e⟩ := h.subset ⟨hsh, hzt⟩
    obtain ⟨t, ht, x, hx, y, hy, k, rfl⟩ := mem_rowLines_of.1 hz'
    simp only [Prod.mk.injEq] at e es
    obtain ⟨rfl, rfl, rfl, -⟩ := e
    rw [hval] at es
    obtain rfl := (orientedStrand_injective (Or.inr (hdom t ht)) (Or.inr hs) es).1
    exact ⟨_, ⟨t, ht, x, hx, y, hy, k, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨t, ht, x, hx, y, hy, k, rfl⟩, e⟩
    obtain ⟨hsh, hzt⟩ := h.symm.subset ⟨_, mem_rowLines_of.2 ⟨t, ht, x, hx, y, hy, k, rfl⟩, rfl⟩
    simp only [push, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    exact ⟨mem_ribbonPoints_iff.2 ⟨hsh, f t, hdom t ht, hval t⟩, hzt⟩

/-- Round a ribbon the tube is in the cube, up to the free bases. -/
theorem exists_cube_nhd {O : Set (ℝ × ℝ × ℝ)} (hO : IsOpen O) (hD : D.support ⊆ O)
    (r : Fin D.graph.ribbons) : ∃ P : Set (ℝ × ℝ × ℝ), IsOpen P ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ((0 : ℝ), (0 : ℝ), s) ∈ P) ∧
      ∀ p ∈ P, p.2.2 ∈ Ioo (0 : ℝ) 1 →
        strandTube (orientedStrand D r) (orientedFraming D r) p ∈ O ∩ openCube := by
  set T := strandTube (orientedStrand D r) (orientedFraming D r) with hT
  have hTc : Continuous T :=
    (contDiff_strandTube contDiff_orientedStrand contDiff_orientedFraming).continuous
  choose top a ha θ hθ hend hvert using fun e (he : D.graph.IsFree (r, e)) => exists_verticalEnd he
  refine ⟨T ⁻¹' (O ∩ {p | (p.1, p.2.1) ∈ openSquare}) ∩ ({p | (T p).2.2 ∈ Ioo (0 : ℝ) 1} ∪
      ⋃ e, ⋃ he, {p | |p.2.2 - level (e == D.graph.dir r)| < θ e he}),
    ((hO.inter ((isOpen_Ioo.prod isOpen_Ioo).preimage
      (continuous_fst.prodMk continuous_snd.fst))).preimage hTc).inter
      ((isOpen_Ioo.preimage hTc.snd.snd).union (isOpen_iUnion fun e => isOpen_iUnion fun he =>
        isOpen_lt (continuous_snd.snd.sub continuous_const).abs continuous_const)),
    fun s hs => ?_, ?_⟩
  · have hsup := orientedStrand_mem_support (D := D) (r := r) (Or.inr hs)
    refine ⟨?_, ?_⟩
    · rw [mem_preimage, hT, strandTube_axis]
      refine ⟨hD hsup, ?_⟩
      rcases mem_openCube_or_face D hsup with h | ⟨top', a', ha', e⟩
      · exact h.1
      · rw [e]
        exact (if top' then B else A).mem_openSquare a' ha'
    · by_cases h : ∀ e, D.graph.IsFree (r, e) → s ≠ level (e == D.graph.dir r)
      · refine Or.inl ?_
        rw [mem_ofPred_eq, hT, strandTube_axis]
        exact (orientedStrand_mem_openCube (Or.inr hs) h).2
      · push Not at h
        obtain ⟨e, he, rfl⟩ := h
        exact Or.inr (mem_iUnion₂.2 ⟨e, he, by
          rw [mem_ofPred_eq, sub_self, abs_zero]
          exact hθ e he⟩)
  · rintro p ⟨⟨hpO, hpsq⟩, hp⟩ hs
    refine ⟨hpO, hpsq, ?_⟩
    rcases hp with hp | hp
    · exact hp
    · obtain ⟨e, he, hp⟩ := mem_iUnion₂.1 hp
      obtain ⟨-, -, k3, k4, k5, -⟩ := hvert e he _ (Ioo_subset_Icc_self hs) (le_of_lt hp)
      rw [hT, show p = (p.1, p.2.1, p.2.2) from rfl, strandTube_height k4 k5 (by rw [k3])]
      exact (orientedStrand_mem_openCube_of_mem_Ioo hs).2

/-- All over the square between the ends of the heights of a tube. -/
def tubeHull (D : Diagram A B) (r : Fin D.graph.ribbons) : Set (ℝ × ℝ × ℝ) :=
  {p | (p.1, p.2.1) ∈ unitSquare ∧ p.2.2 ∈ Icc (tubeEnd D r false) (tubeEnd D r true)}

/-- The tube of a ribbon is in its hull. -/
theorem tubeBox_subset : tubeBox D r ⊆ tubeHull D r :=
  fun _ h => ⟨h.1, tubeHeights_subset h.2⟩

/-- The middle of a tube is in the tube. -/
theorem tubeCore_subset (r : Fin D.graph.ribbons) : tubeCore D r ⊆ tubeBox D r :=
  fun _ h => ⟨⟨Ioo_subset_Icc_self h.1.1, Ioo_subset_Icc_self h.1.2⟩, Or.inr h.2⟩

/-- The heights of the middle of a tube are open. -/
theorem isOpen_tubeMiddle (r : Fin D.graph.ribbons) : IsOpen (tubeMiddle D r) := by
  rw [tubeMiddle_eq]
  split_ifs <;> exact isOpen_Ioo

/-- The middle of a tube is open. -/
theorem isOpen_tubeCore (r : Fin D.graph.ribbons) : IsOpen (tubeCore D r) :=
  ((isOpen_Ioo.prod isOpen_Ioo).preimage (continuous_fst.prodMk continuous_snd.fst)).inter
    ((isOpen_tubeMiddle r).preimage continuous_snd.snd)

/-- **Tubes round the ribbons.** -/
theorem exists_tubes {O : Set (ℝ × ℝ × ℝ)} (hO : IsOpen O) (hD : D.support ⊆ O)
    {G : Set (ℝ × ℝ × ℝ)} (hG : IsOpen G) {f : Fin D.graph.ribbons → ℝ → ℝ}
    (hf : ∀ r, IsTubeTime D G r (f r)) (hann : ∀ r, D.graph.annular r = false) :
    ∃ (w : Fin D.graph.ribbons → ℝ) (U : Fin D.graph.ribbons → Set (ℝ × ℝ × ℝ))
      (tube : Fin D.graph.ribbons → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ),
      (∀ r, 0 < w r ∧ tube r =
        framedColumn (orientedStrand D r) (orientedFraming D r) (w r) (f r)) ∧
      (∀ r, IsChartInto (O ∩ openCube) (tubeBox D r) (U r) (tube r)) ∧
      (∀ r, ∀ p ∈ tubeHull D r, tube r p ∈ D.support → p.1 = 1 / 2 ∧ p.2.1 = 1 / 2) ∧
      (∀ r, ∀ p ∈ tubeBox D r, p.2.2 ∉ tubeMiddle D r → tube r p ∈ G) ∧
      ∀ r r', ∀ p ∈ tubeHull D r, ∀ p' ∈ tubeHull D r', tube r p = tube r' p' →
        r = r' ∧ p = p' := by
  obtain ⟨N', hN'o, hKN', hN'd⟩ := exists_pairwise_disjoint_open
    (K := fun r => orientedStrand D r '' Icc (0 : ℝ) 1)
    (fun r => isCompact_Icc.image contDiff_orientedStrand.continuous)
    (fun r r' hne => Set.disjoint_left.2 fun p hp hp' => by
      obtain ⟨s, hs, rfl⟩ := hp
      obtain ⟨s', hs', e⟩ := hp'
      exact hne (orientedStrand_injective (Or.inr hs) (Or.inr hs') e.symm).1)
  choose P hPo hPax hPc using exists_cube_nhd hO hD
  have hm : ∀ r, StrictMono (f r) := fun r => strictMono_of_deriv_pos (hf r).deriv_pos
  have hle : ∀ r, tubeEnd D r false ≤ tubeEnd D r true := fun r => by
    obtain ⟨h1, h2⟩ := tubeHeights_subset (D := D) (r := r) (Or.inl (show (0 : ℝ) ∈ Icc (-1) 2 by
      constructor <;> norm_num))
    exact h1.trans h2
  set T := fun r => strandTube (orientedStrand D r) (orientedFraming D r) with hT
  have hTax : ∀ r s, T r (0, 0, s) = orientedStrand D r s := fun r s => strandTube_axis _ _ s
  have hTc : ∀ r, Continuous (T r) := fun r =>
    (contDiff_strandTube contDiff_orientedStrand contDiff_orientedFraming).continuous
  have hval : ∀ r, ∀ s ∈ Icc (f r (tubeEnd D r false)) (f r (tubeEnd D r true)),
      ∃ z ∈ Icc (tubeEnd D r false) (tubeEnd D r true), f r z = s := fun r s hs =>
    intermediate_value_Icc (hle r) (hf r).smooth.continuous.continuousOn hs
  have hEc : ∀ r, IsClosed (f r '' (Icc (-1) 2 \ tubeMiddle D r)) := fun r =>
    ((isCompact_Icc.diff (isOpen_tubeMiddle r)).image (hf r).smooth.continuous).isClosed
  have htube : ∀ r, ∃ W > (0 : ℝ), ∃ N : Set (ℝ × ℝ × ℝ), IsOpen N ∧
      N ⊆ P r ∩ T r ⁻¹' N' r ∩
        ({p | p.2.2 ∉ f r '' (Icc (-1) 2 \ tubeMiddle D r)} ∪ T r ⁻¹' G) ∧ _ := fun r =>
    exists_arc_tube (D := D) (r := r) (a := f r (tubeEnd D r false))
      (b := f r (tubeEnd D r true))
      ⟨(hm r).monotone (hle r), by
        rw [if_neg (by simp [hann r])]
        exact ⟨((hf r).mem_Icc _ ⟨le_rfl, hle r⟩).1, ((hf r).mem_Icc _ ⟨hle r, le_rfl⟩).2⟩⟩
      (((hPo r).inter ((hN'o r).preimage (hTc r))).inter (((hEc r).isOpen_compl.preimage
        continuous_snd.snd).union (hG.preimage (hTc r))))
      (fun s hs => by
        obtain ⟨z, hz, rfl⟩ := hval r s hs
        have hz' := (hf r).mem_Icc z hz
        refine ⟨⟨hPax r _ hz', ?_⟩, ?_⟩
        · rw [mem_preimage, hTax]
          exact hKN' r ⟨_, hz', rfl⟩
        · by_cases h : f r z ∈ f r '' (Icc (-1) 2 \ tubeMiddle D r)
          · obtain ⟨z', ⟨h1, h2⟩, e⟩ := h
            refine Or.inr ?_
            rw [mem_preimage, hTax, ← e]
            exact (hf r).ends z' h1 h2
          · exact Or.inl h)
      (fun s hs c q hq => by
        obtain ⟨z, hz, rfl⟩ := hval r s hs
        exact (hf r).off z hz c q hq)
  choose W hW N hNo hNP hbox hinj hdet hax using htube
  have hmem : ∀ r, ∀ p ∈ tubeHull D r, columnScale (2 * W r) (f r) p ∈ N r := fun r p hp => by
    obtain ⟨h1, h2⟩ := abs_columnScale_le (w := 2 * W r) (f := f r) (by linarith [hW r]) hp.1
    exact hbox r _ (by linarith) (by linarith) ⟨(hm r).monotone hp.2.1, (hm r).monotone hp.2.2⟩
  have hin : ∀ r, ∀ p ∈ tubeBox D r, T r (columnScale (2 * W r) (f r) p) ∈ O ∩ openCube :=
    fun r p hp => hPc r _ (hNP r (hmem r p (tubeBox_subset hp))).1.1 ((hf r).mem_Ioo _ hp.2)
  refine ⟨fun r => 2 * W r, _, _, fun r => ⟨by linarith [hW r], rfl⟩, fun r =>
    isChartInto_framedColumn contDiff_orientedStrand contDiff_orientedFraming
      (hO.inter isOpen_openCube) (hNo r) (hinj r) (hdet r) (by linarith [hW r]) (hf r).smooth
      (hf r).deriv_pos (fun p hp => hmem r p (tubeBox_subset hp)) (hin r),
    fun r p hp hs => ?_, fun r p hp hpz => ?_, fun r r' p hp p' hp' e => ?_⟩
  · obtain ⟨h1, h2⟩ := hax r _ (hmem r p hp) hs
    simp only [columnScale, mul_eq_zero, OfNat.ofNat_ne_zero, (hW r).ne', false_or,
      sub_eq_zero] at h1 h2
    exact ⟨h1, h2⟩
  · refine (hNP r (hmem r p (tubeBox_subset hp))).2.resolve_left fun h => h ⟨p.2.2, ⟨?_, hpz⟩, rfl⟩
    exact hp.2.resolve_right hpz
  · obtain rfl : r = r' := by
      by_contra hne
      refine Set.disjoint_left.1 (hN'd hne) (hNP r (hmem r p hp)).1.2 ?_
      have e' : T r _ = T r' _ := e
      rw [e']
      exact (hNP r' (hmem r' p' hp')).1.2
    exact ⟨rfl, columnScale_injective (by linarith [hW r]) (hm r)
      (hinj r (hmem r p hp) (hmem r p' hp') e)⟩

end FurtherTheorems.GeneralisedOrbifolds

end
