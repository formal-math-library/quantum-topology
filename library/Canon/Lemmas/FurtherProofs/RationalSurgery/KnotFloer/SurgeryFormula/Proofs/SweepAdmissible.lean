/-
Admissibility of the first two quadruples of the sweep across the leftmost strand.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductPush
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.SweepPurity
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.WaveQuadrupleVanish

/-!
# Admissibility just across the leftmost strand

Without turns left of the middle, let three families of waves have at the meridian the second
curve of a twisted system, a graph and a graph carried by a map that fixes some places of the
band.  Read them just right of the leftmost strand of the cluster at the height of the second
basepoint `z`.  A multi-periodic domain without negative values is then minus the jump `J` along
the second curve at `z` and `N - 1` times it below both graphs, `N` being the degree of the curve:
so `J = 0`, and the jumps along the graphs are opposite.  Below both graphs one reaches a far
point, so nothing jumps across the lower circles, and the two graphs are met in both orders at
places that are zero above both: they do not jump either.  So the quadruple is admissible.

## Main definitions

* `KnotFloer.SurgeryFormula.sweepPlaces`: the places that the map fixes.
* `KnotFloer.SurgeryFormula.IsSweepHeights`: the two heights.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedSystem.notMem_range_sweepPlaces`: the places miss the curve.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.isAdmissible_sweep`: admissibility.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.isAdmissible_sweep_first`,
  `isAdmissible_sweep_second`: the quadruples of the first two steps.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer
open FloerAnalysis.Isotopy (IsBand wave periodic_wave abs_wave_le contDiff_wave)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ}

/-- *The places of the band of the meridian* that the map of a sweep fixes: about the first half
of the meridian up to the height of the second basepoint, a row below the graphs, the radii `R`
on to the far points, and about the meridian beyond the cluster; `B` bounds the slots. -/
def sweepPlaces (F : WindingFrame S (t + 1)) (B : ℝ) (R : Set ℝ) : Set (ℝ × ℝ) :=
  Icc B (F.s₀ + π) ×ˢ Icc (-(3 / 5)) (1 / 4) ∪ Icc F.s₀ B ×ˢ {1 / 4} ∪
    Icc B (F.s₀ + 2 * π) ×ˢ {-(3 / 5)} ∪ R ×ˢ Icc (-(15 / 16)) (-(3 / 5)) ∪
    Icc (F.s₀ + π + 1 / 2) (F.s₀ + 2 * π) ×ˢ Icc (-(1 / 4)) (1 / 4)

/-- The places form a compact set. -/
theorem isCompact_sweepPlaces (F : WindingFrame S (t + 1)) (B : ℝ) {R : Set ℝ} (hR : R.Finite) :
    IsCompact (sweepPlaces F B R) :=
  ((((isCompact_Icc.prod isCompact_Icc).union (isCompact_Icc.prod isCompact_singleton)).union
    (isCompact_Icc.prod isCompact_singleton)).union (hR.isCompact.prod isCompact_Icc)).union
    (isCompact_Icc.prod isCompact_Icc)

/-- *Two heights of a sweep*: in the band between the row below and the second basepoint, the
second below the first over the first half of the meridian and above it somewhere beyond the
cluster. -/
structure IsSweepHeights (s₀ : ℝ) (g₁ g₂ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ g₁
  smooth' : ContDiff ℝ ∞ g₂
  periodic : Periodic g₁ (2 * π)
  periodic' : Periodic g₂ (2 * π)
  mem : ∀ s, g₁ s ∈ Ioo (-(3 / 5) : ℝ) (1 / 4)
  mem' : ∀ s, g₂ s ∈ Ioo (-(3 / 5) : ℝ) (1 / 4)
  below : g₂ (s₀ + π - 1 / 2) < g₁ (s₀ + π - 1 / 2)
  above : ∃ s ∈ Ioo (s₀ + π + 1 / 2) (s₀ + 2 * π), g₁ s < g₂ s ∧ -(1 / 4) < g₂ s

/-- The meridian and the first height. -/
theorem isSweepHeights_dip {κ : ℝ} (hκ : 0 ≤ κ) (hκ' : κ < 1 / 8) (s₀ : ℝ) :
    IsSweepHeights s₀ (fun _ => 0) (dipHeight κ s₀) where
  smooth := contDiff_const
  smooth' := (moveHeight_spec κ 0 s₀).1.1
  periodic _ := rfl
  periodic' := (moveHeight_spec κ 0 s₀).1.2
  mem _ := ⟨by norm_num, by norm_num⟩
  mem' s := by
    obtain ⟨⟨h1, h2⟩, -⟩ := productHeight_mem (δ := 0) hκ le_rfl (s - (s₀ + π))
    constructor <;> simp only [dipHeight] <;> linarith
  below := by
    rw [dipHeight, show s₀ + π - 1 / 2 - (s₀ + π) = -(1 / 2 : ℝ) by ring,
      (productHeight_of_le (κ := κ) (δ := 0) (by norm_num) (by norm_num)).1]
    norm_num
  above := by
    have hπ := Real.pi_gt_three
    refine ⟨s₀ + π + 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [dipHeight, show s₀ + π + 2 - (s₀ + π) = (2 : ℝ) by ring, dippedHeight,
      cosineHump_self (by norm_num) (by linarith),
      cosineHump_eq_zero (by norm_num)
        (by rw [abs_of_neg (by linarith)]; linarith)
        (by rw [abs_of_neg (by linarith)]; linarith [Real.pi_lt_four])]
    constructor <;> norm_num

/-- The first and the second height. -/
theorem isSweepHeights_low {κ ν : ℝ} (hκ : 0 ≤ κ) (hν : 0 < ν) (hκν : κ + ν < 1 / 8) (s₀ : ℝ) :
    IsSweepHeights s₀ (dipHeight κ s₀) (lowHeight κ ν s₀) where
  smooth := (moveHeight_spec κ ν s₀).1.1
  smooth' := (moveHeight_spec κ ν s₀).2.1
  periodic := (moveHeight_spec κ ν s₀).1.2
  periodic' := (moveHeight_spec κ ν s₀).2.2
  mem s := (isSweepHeights_dip hκ (by linarith) s₀).mem' s
  mem' s := by
    obtain ⟨-, h1, h2⟩ := productHeight_mem hκ hν.le (s - (s₀ + π))
    constructor <;> simp only [lowHeight] <;> linarith
  below := by
    have hπ := Real.pi_gt_three
    rw [dipHeight, lowHeight, show s₀ + π - 1 / 2 - (s₀ + π) = -(1 / 2 : ℝ) by ring,
      (productHeight_of_le (κ := κ) (δ := ν) (by norm_num) (by norm_num)).1,
      (productHeight_of_le (κ := κ) (δ := ν) (by norm_num) (by norm_num)).2,
      cosineHump_eq_zero (by norm_num) (by rw [abs_of_neg (by norm_num)]; norm_num)
        (by rw [abs_of_neg (by norm_num)]; linarith)]
    linarith
  above := by
    have hπ := Real.pi_gt_three
    refine ⟨s₀ + π + 3 / 4, ⟨by linarith, by linarith⟩, ?_⟩
    rw [dipHeight, lowHeight, show s₀ + π + 3 / 4 - (s₀ + π) = (3 / 4 : ℝ) by ring,
      (productHeight_of_le (κ := κ) (δ := ν) (by norm_num) (by norm_num)).1,
      (productHeight_of_le (κ := κ) (δ := ν) (by norm_num) (by norm_num)).2,
      cosineHump_self (by norm_num) (by linarith)]
    constructor <;> linarith

variable [RiemannSurface S] {F : WindingFrame S (t + 1)}

/-- A loop homotopic to a graph over the meridian has the degree of the meridian. -/
theorem exists_lift_of_homotopy {h : ℝ → ℝ} (hc : Continuous h) (hper : Periodic h (2 * π))
    {c : Circle → S} {H : ℝ × Circle → S} (hH : Continuous H)
    (h₀ : (fun u => H (0, u)) = graphCircle (F.band F.μ) h) (h₁ : (fun u => H (1, u)) = c) :
    ∃ L, IsCircleLift F.map c L ∧ ∀ y, L (y + 2 * π) = L y + (1 : ℤ) * (2 * π) := by
  obtain ⟨M, hM⟩ := exists_isBandLifts F
  have hc' : Continuous c := h₁ ▸ hH.comp (continuous_const.prodMk continuous_id)
  have hg : Continuous (graphCircle (F.band F.μ) h) :=
    h₀ ▸ hH.comp (continuous_const.prodMk continuous_id)
  obtain ⟨L, hL⟩ := exists_isCircleLift F.map hc'
  have hdeg : Circle.degree (F.map.comp ⟨c, hc'⟩) = 1 := by
    rw [degree_comp_eq_of_homotopy hH (γ := ⟨_, hg⟩) (γ' := ⟨c, hc'⟩) (congrFun h₀) (congrFun h₁)]
    refine Circle.degree_eq_of_lift (F := fun s => M F.μ (s, h s))
      ((hM.continuous F.μ).comp (continuous_id.prodMk hc)) (fun s => ?_) (t := 0) ?_
    · rw [hM.lift]
      exact congrArg F.map
        (Manifold.circleDescent_exp ((F.isBand F.μ).periodic_graph hper) s).symm
    · rw [hper 0, hM.period, if_pos rfl, Int.cast_one, one_mul]
  refine ⟨L, hL, fun y => ?_⟩
  rw [← hdeg]
  exact Circle.lift_add_two_pi hL.1 hL.2 y

/-- A graph over the meridian has the degree of the meridian. -/
theorem exists_lift_graph {h : ℝ → ℝ} (hc : Continuous h) (hper : Periodic h (2 * π)) :
    ∃ L, IsCircleLift F.map (graphCircle (F.band F.μ) h) L ∧
      ∀ y, L (y + 2 * π) = L y + (1 : ℤ) * (2 * π) := by
  obtain ⟨M, hM⟩ := exists_isBandLifts F
  refine ⟨fun s => M F.μ (s, h s),
    ⟨(hM.continuous F.μ).comp (continuous_id.prodMk hc), fun s => ?_⟩, fun s => ?_⟩
  · rw [hM.lift, graphCircle,
      Manifold.circleDescent_exp ((F.isBand F.μ).periodic_graph hper)]
  · simp only [hper s, hM.period, if_true, Int.cast_one, one_mul]

namespace IsWaveQuadruple

variable {v : Fin 3 → ℝ × ℝ} {γ : Fin 3 → Circle → S} (W : IsWaveQuadruple F v γ)

include W

omit [RiemannSurface S] in
/-- A point of the band of the meridian off the three curves and the levels is off the families. -/
theorem band_notMem_families {y θ : ℝ} (hθ : |θ| < 1) (hlev : ∀ k, y ∉ F.level F.μ k)
    (h : ∀ i, F.band F.μ (y, θ) ∉ range (γ i)) :
    F.band F.μ (y, θ) ∉ ⋃ i, circleSet (waveFamilies F v γ i) := fun hm => by
  obtain ⟨i, hi⟩ := mem_iUnion.1 hm
  obtain ⟨k, hk⟩ := mem_iUnion.1 hi
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
  · exact hlev k (((F.isRadial F.μ).mem_iff k (y, θ) hθ).1 hk)
  rw [waveFamilies_succ] at hk
  rcases eq_or_ne k F.μ with rfl | hk'
  · rw [waveFamily_self] at hk
    exact h i hk
  · exact band_notMem_wave (W.small_half i) (γ i) hk' (p := (y, θ)) hθ hk

omit [RiemannSurface S] in
/-- A point of one curve on no level and on no other curve is on no other family. -/
theorem band_notMem_others {i : Fin 3} {y θ : ℝ} (hθ : |θ| < 1) (hlev : ∀ k, y ∉ F.level F.μ k)
    (h : ∀ l, l ≠ i → F.band F.μ (y, θ) ∉ range (γ l)) :
    F.band F.μ (y, θ) ∉ ⋃ j ∈ {j : Fin 4 | j ≠ i.succ}, circleSet (waveFamilies F v γ j) :=
  fun hm => by
  obtain ⟨j, hj, hm⟩ := mem_iUnion₂.1 hm
  obtain ⟨k, hk⟩ := mem_iUnion.1 hm
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨l, rfl⟩
  · exact hlev k (((F.isRadial F.μ).mem_iff k (y, θ) hθ).1 hk)
  rw [waveFamilies_succ] at hk
  rcases eq_or_ne k F.μ with rfl | hk'
  · rw [waveFamily_self] at hk
    exact h l (fun e => hj (congrArg Fin.succ e)) hk
  · exact band_notMem_wave (W.small_half l) (γ l) hk' (p := (y, θ)) hθ hk

/-- Near such a point only that curve is met. -/
theorem eventually_mem_curve {i : Fin 3} {y θ : ℝ} (hθ : |θ| < 1)
    (h : F.band F.μ (y, θ) ∉
      ⋃ j ∈ {j : Fin 4 | j ≠ i.succ}, circleSet (waveFamilies F v γ j)) :
    ∀ᶠ x in 𝓝 (F.band F.μ (y, θ)),
      x ∈ (⋃ j, circleSet (waveFamilies F v γ j)) → x ∈ range (γ i) := by
  have := F.isOfType.compactSpace
  have hcl : ∀ j k, IsClosed (range (waveFamilies F v γ j k)) := fun j k =>
    (isCompact_range ((W.isCurveFamily j).continuous k)).isClosed
  have hoth : IsClosed ((⋃ j ∈ {j : Fin 4 | j ≠ i.succ}, circleSet (waveFamilies F v γ j)) ∪
      ⋃ k ∈ {k | k ≠ F.μ}, range (waveFamilies F v γ i.succ k)) :=
    ((toFinite _).isClosed_biUnion fun j _ => isClosed_iUnion_of_finite (hcl j)).union
      ((toFinite _).isClosed_biUnion fun k _ => hcl _ k)
  have hpt : F.band F.μ (y, θ) ∉ (⋃ j ∈ {j : Fin 4 | j ≠ i.succ},
      circleSet (waveFamilies F v γ j)) ∪
      ⋃ k ∈ {k | k ≠ F.μ}, range (waveFamilies F v γ i.succ k) := by
    rintro (hm | hm)
    · exact h hm
    · obtain ⟨k, hk, hm⟩ := mem_iUnion₂.1 hm
      exact band_notMem_wave (W.small_half i) (γ i) hk (p := (y, θ)) hθ hm
  filter_upwards [hoth.isOpen_compl.mem_nhds hpt] with x hx hm
  obtain ⟨j, hj⟩ := mem_iUnion.1 hm
  rcases eq_or_ne j i.succ with rfl | hne
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hj
    rcases eq_or_ne k F.μ with rfl | hk'
    · rwa [waveFamilies_succ, waveFamily_self] at hk
    · exact absurd (Or.inr (mem_biUnion (show k ∈ {k | k ≠ F.μ} from hk') hk)) hx
  · exact absurd (Or.inl (mem_biUnion (show j ∈ {j : Fin 4 | j ≠ i.succ} from hne) hj)) hx

variable [Nonempty S] {x : S} {hx : ∀ i, x ∉ circleSet (waveFamilies F v γ i)} {f : S → ℤ}
  (hf : (W.diagram x hx).IsMultiPeriodicDomain f)

include hf

/-- One value along a segment of the band off the families. -/
theorem apply_band_eq {γ' : ℝ → ℝ × ℝ} (hγ' : Continuous γ') {a b : ℝ} (hab : a ≤ b)
    (h : ∀ r ∈ Icc a b, F.band F.μ (γ' r) ∉ ⋃ i, circleSet (waveFamilies F v γ i)) :
    f (F.band F.μ (γ' a)) = f (F.band F.μ (γ' b)) :=
  Plus.eq_of_isPreconnected (W.apply_eq_of_mem_component hf)
    ((isPreconnected_Icc (a := a) (b := b)).image _
      ((F.isBand F.μ).contMDiff.continuous.comp hγ').continuousOn)
    (by rintro _ ⟨r, hr, rfl⟩; exact h r hr)
    ⟨a, left_mem_Icc.2 hab, rfl⟩ ⟨b, right_mem_Icc.2 hab, rfl⟩

/-- **Across a graph**: a segment of the radius of `s` that meets the families only on a curve
that is the graph of `g` carried by a map fixed nearby changes a domain by the jump of the
curve. -/
theorem sub_eq_across {i : Fin 3} {A : ℤ}
    (hA : ∀ r, γ i (Circle.exp r) ∉
        ⋃ j ∈ {j : Fin 4 | j ≠ i.succ}, circleSet (waveFamilies F v γ j) →
      HasJump f (γ i) r A)
    {e : S → S} {g : ℝ → ℝ} (hg : Differentiable ℝ g) (hgp : Periodic g (2 * π))
    (hγ : γ i = e ∘ graphCircle (F.band F.μ) g) {s θa θb : ℝ} (ha : -1 < θa) (hga : θa < g s)
    (hgb : g s < θb) (hb : θb < 1)
    (hfix : ∀ᶠ y in 𝓝 (F.band F.μ (s, g s)), e y = y)
    (honly : F.band F.μ (s, g s) ∉
      ⋃ j ∈ {j : Fin 4 | j ≠ i.succ}, circleSet (waveFamilies F v γ j))
    (hoff : ∀ θ ∈ Icc θa θb, θ ≠ g s →
      F.band F.μ (s, θ) ∉ ⋃ j, circleSet (waveFamilies F v γ j)) :
    f (F.band F.μ (s, θb)) - f (F.band F.μ (s, θa)) = A := by
  set τ := min (g s - θa) (θb - g s)
  have hτ : 0 < τ := lt_min (by linarith) (by linarith)
  have hτa : τ ≤ g s - θa := min_le_left _ _
  have hτb : τ ≤ θb - g s := min_le_right _ _
  have hg1 : |g s| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
  have hfam := W.isCurveFamily i.succ
  have hγc : waveFamilies F v γ i.succ F.μ = γ i := by rw [waveFamilies_succ, waveFamily_self]
  have hgraph : ∀ r, graphCircle (F.band F.μ) g (Circle.exp r) = F.band F.μ (r, g r) := fun r => by
    rw [graphCircle, Manifold.circleDescent_exp ((F.isBand F.μ).periodic_graph hgp)]
  have hcγ : ∀ᶠ r in 𝓝 s, γ i (Circle.exp r) = F.band F.μ (r, g r) := by
    filter_upwards [(((F.isBand F.μ).contMDiff.continuous.comp
      (continuous_id.prodMk hg.continuous)).tendsto s).eventually hfix] with r hr
    rw [hγ, comp_apply, hgraph]
    exact hr
  have hpt : γ i (Circle.exp s) = F.band F.μ (s, g s) := hcγ.self_of_nhds
  have key := Plus.sub_eq_of_hasJump_coords_near (P := F.band F.μ) W.isClosed_families
    (W.apply_eq_of_mem_component hf) (c := γ i) (hγc ▸ hfam.injective F.μ)
    (hγc ▸ hfam.contMDiff F.μ) (hγc ▸ hfam.velocity_ne_zero F.μ)
    (hA s (by rwa [hpt])) (by rw [hpt]; exact W.eventually_mem_curve hg1 honly)
    (γ := fun r => (r, g r)) (v := (1, deriv g s))
    ((hasDerivAt_id _).prodMk (hg s).hasDerivAt) hcγ
    ((F.isBand F.μ).contMDiff.mdifferentiableAt (by simp)) (F.band_pos F.μ _ hg1)
    (e := ((0 : ℝ), (1 : ℝ))) (by norm_num) hτ
    ((F.isBand F.μ).contMDiff.continuous.comp (by fun_prop)).continuousOn
    (fun r hr hr0 => by
      simp only [Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, Prod.mk_add_mk, add_zero]
      exact hoff _ ⟨by linarith [hr.1], by linarith [hr.2]⟩ fun h => hr0 (by linarith))
  simp only [Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, Prod.mk_add_mk, add_zero] at key
  have e1 := W.apply_band_eq hf (γ' := fun r => (s, r)) (by fun_prop)
    (show θa ≤ g s + -τ by linarith)
    fun r hr => hoff r ⟨hr.1, by linarith [hr.2]⟩ fun h => by linarith [hr.2]
  have e2 := W.apply_band_eq hf (γ' := fun r => (s, r)) (by fun_prop)
    (show g s + τ ≤ θb by linarith)
    fun r hr => hoff r ⟨by linarith [hr.1], hr.2⟩ fun h => by linarith [hr.1]
  linarith

end IsWaveQuadruple

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {L : Knot.Link (𝓡 3) Y 1}
  {T : Knot.Tube L} {φT : Fin t → E3 → Y} {ι : S → Y} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ}
  {q : ℕ} {n : ℤ} {m : ℕ} {ε b c η φ : ℝ} {γ₀ δ : Circle → S} {e : ℕ} {cs : Fin e → Circle → S}
  {Q K C : Set S} {circ : S → Fin (t + 1)} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {qf : S → ZMod 4 → S} {z : Finset S} {p : S}
  {R : Set ℝ}

namespace IsTwistedSystem

variable (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m 0 ε b c η φ γ₀ δ)
  (hb8 : b + ε * q ≤ F.s₀ + 1 / 8)

include D hb8

omit [RiemannSurface S] hb8 in
/-- **The strands up to the second basepoint**: a turn, the offset and part of a half turn. -/
theorem exists_offset_of_le {j : ℤ} {θ : ℝ} (hθ : θ ≤ 1 / 4) :
    ∃ (k : ℤ) (o : ℝ), o ∈ Icc (b + c - F.s₀) (b + ε * q - F.s₀) ∧ 0 < o ∧
      o < b + ε * q - F.s₀ ∧
      twistLevel q n m 0 ε (b + c) j θ =
        F.s₀ + k * (2 * π) + o - π * Real.smoothStep (-(1 / 2)) (-(1 / 4)) θ := by
  obtain ⟨h1, h2⟩ := D.strandOffset_mem j
  have h0 : (0 : ℝ) ≤ (j % q : ℤ) := by
    exact_mod_cast Int.emod_nonneg j (by have := D.second.strands.pos; omega)
  refine ⟨j / q, strandOffset q ε (b + c) F.s₀ j,
    ⟨by simp only [strandOffset]; nlinarith [D.width_pos], h2.le⟩, h1, h2, ?_⟩
  rw [twistLevel, turnLevel_of_le (hθ.trans (by norm_num)), twistDescent,
    Real.smoothStep_of_le (by norm_num) hθ, strandOffset, slotLevel]
  push_cast
  ring

omit [RiemannSurface S] in
/-- **Where the curve is not**: right of the slots up to the opposite radius down to the row
below, on that row, and on the middle beyond the cluster. -/
theorem ne_twistLevel {y θ : ℝ} (j : ℤ)
    (h : (y ∈ Icc (b + ε * q) (F.s₀ + π) ∧ θ ≤ 1 / 4) ∨
      (y ∈ Ico F.s₀ (b + c + π) ∧ θ = 1 / 4) ∨
      (y ∈ Icc (b + ε * q) (F.s₀ + 2 * π) ∧ θ ≤ -(1 / 2)) ∨
      (y ∈ Icc (F.s₀ + π + 1 / 2) (F.s₀ + 2 * π) ∧ θ ∈ Icc (-(1 / 4) : ℝ) (1 / 4))) :
    y ≠ twistLevel q n m 0 ε (b + c) j θ := by
  have hπ := Real.pi_gt_three
  have hθ : θ ≤ 1 / 4 := by
    rcases h with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
    exacts [h, h.le, h.trans (by norm_num), h.2]
  obtain ⟨k, o, ho, ho0, ho1, he⟩ := D.exists_offset_of_le (j := j) hθ
  rw [he]
  intro e
  set w := Real.smoothStep (-(1 / 2)) (-(1 / 4)) θ
  have hw0 : 0 ≤ w := Real.smoothTransition.nonneg _
  have hw1 : w ≤ 1 := Real.smoothTransition.le_one _
  have hk : ∀ i : ℤ, k ≤ i ∨ i + 1 ≤ k := fun i => by omega
  rcases h with ⟨hy, -⟩ | ⟨hy, h4⟩ | ⟨hy, h2⟩ | ⟨hy, h4⟩
  · rcases hk 0 with h | h
    · have : (k : ℝ) ≤ 0 := by exact_mod_cast h
      nlinarith [hy.1]
    · have : (1 : ℝ) ≤ k := by exact_mod_cast h
      nlinarith [hy.2]
  · rw [show w = 1 from Real.smoothStep_of_ge (by norm_num) (by rw [h4]; norm_num)] at e
    rcases hk 0 with h | h
    · have : (k : ℝ) ≤ 0 := by exact_mod_cast h
      nlinarith [hy.1]
    · have : (1 : ℝ) ≤ k := by exact_mod_cast h
      nlinarith [hy.2, ho.1]
  · rw [show w = 0 from Real.smoothStep_of_le (by norm_num) h2] at e
    rcases hk 0 with h | h
    · have : (k : ℝ) ≤ 0 := by exact_mod_cast h
      nlinarith [hy.1]
    · have : (1 : ℝ) ≤ k := by exact_mod_cast h
      nlinarith [hy.2]
  · rw [show w = 1 from Real.smoothStep_of_ge (by norm_num) h4.1] at e
    rcases hk 1 with h | h
    · have : (k : ℝ) ≤ 1 := by exact_mod_cast h
      nlinarith [hy.1]
    · have : (2 : ℝ) ≤ k := by exact_mod_cast h
      nlinarith [hy.2]

omit [RiemannSurface S] in
/-- **The places miss the curve.** -/
theorem notMem_range_sweepPlaces (P : IsFarPicture F cs Q K C circ lo hi ch qf z p R)
    (G : IsFarGap T φT ι F σ (K ∪ C) R η) {x : ℝ × ℝ}
    (hx : x ∈ sweepPlaces F (b + ε * q) R) : F.band F.μ x ∉ range δ := by
  obtain ⟨y, θ⟩ := x
  have hπ := Real.pi_gt_three
  have mid : |θ| ≤ 3 / 4 → (∀ j, y ≠ twistLevel q n m 0 ε (b + c) j θ) →
      F.band F.μ (y, θ) ∉ range δ := fun hθ h hm =>
    (((D.second.curve.band_mem_middle_iff D.second.strands D.second.frame D.second.injective
      hθ).1 hm).elim fun j hj => h j hj)
  rcases hx with (((⟨hy, hθ⟩ | ⟨hy, hθ⟩) | ⟨hy, hθ⟩) | ⟨hy, hθ⟩) | ⟨hy, hθ⟩
  · exact mid (abs_le.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩) fun j =>
      D.ne_twistLevel hb8 j (Or.inl ⟨hy, hθ.2⟩)
  · obtain rfl : θ = 1 / 4 := hθ
    refine mid (by norm_num) fun j => D.ne_twistLevel hb8 j (Or.inr (Or.inl ⟨⟨hy.1, ?_⟩, rfl⟩))
    linarith [hy.2, D.radius_lt]
  · obtain rfl : θ = -(3 / 5) := hθ
    exact mid (by norm_num) fun j =>
      D.ne_twistLevel hb8 j (Or.inr (Or.inr (Or.inl ⟨hy, by norm_num⟩)))
  · rcases le_or_gt θ (-(3 / 4)) with h | h
    · have := D.second.band_radius_notMem G hy 0 (x := θ)
        (by rw [abs_of_neg (by linarith)]; linarith) (abs_lt.2 ⟨by linarith [hθ.1], by linarith⟩)
      simpa using this
    · have hr := P.radii_mem hy
      have hge := G.le_abs_radius D.second.frame hy 0
      simp only [Int.cast_zero, zero_mul, add_zero, abs_of_pos (sub_pos.2 hr.1)] at hge
      exact mid (abs_le.2 ⟨h.le, by linarith [hθ.2]⟩) fun j => D.ne_twistLevel hb8 j
        (Or.inr (Or.inr (Or.inl ⟨⟨by linarith [D.lt_gap], hr.2.le⟩, by linarith [hθ.2]⟩)))
  · exact mid (abs_le.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩) fun j =>
      D.ne_twistLevel hb8 j (Or.inr (Or.inr (Or.inr ⟨hy, hθ⟩)))

omit [RiemannSurface S] hb8 in
/-- The leftmost strand of the cluster at the height of the second basepoint. -/
theorem twistLevel_leftmost : twistLevel q n m 0 ε (b + c) q (1 / 4) = b + c + π := by
  have h := slotLevel_add_mul D.second.strands.pos ε 0 1
  simp only [one_mul, zero_add] at h
  rw [twistLevel_middle ⟨by norm_num, le_rfl⟩, h, slotLevel, Int.zero_ediv, Int.zero_emod]
  push_cast
  ring

variable [Nonempty S] (hι : Topology.IsEmbedding ι) (hsmall : |b + c - F.s₀| + ε * q ≤ η / 2)
  (hN : 2 ≤ n + q * m)
  (P : IsFarPicture F cs Q K C circ lo hi ch qf z p R) (G : IsFarGap T φT ι F σ (K ∪ C) R η)
  (hfree : ∀ i, ∀ y ∈ Icc F.s₀ (F.s₀ + π), y ∉ F.level F.μ i)
  (hquad : ∀ᶠ s in 𝓝[>] F.s₀, F.band F.μ (s, -(15 / 16)) ∈
    connectedComponentIn (univ \ (circleSet F.lower ∪ circleSet cs)) p)
  {v : Fin 3 → ℝ × ℝ}

include hι hsmall hN P G hfree hquad

/-- **Admissibility across the leftmost strand** of the second curve, a graph and a carried
graph, at a basepoint in the region just right of that strand. -/
theorem isAdmissible_sweep {g₁ g₂ : ℝ → ℝ} (hg : IsSweepHeights F.s₀ g₁ g₂)
    (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) (hδ : ∀ u, e (δ u) = δ u)
    (hfix : ∀ x ∈ sweepPlaces F (b + ε * q) R, ∀ᶠ y in 𝓝 (F.band F.μ x), e y = y)
    (hrow : ∀ y ∈ Ioo (F.s₀ + π) (b + c + π), e (F.band F.μ (y, 1 / 4)) = F.band F.μ (y, 1 / 4))
    (hKC : ∀ y ∈ K ∪ C, e y = y)
    (hlift : ∃ H, IsCircleLift F.map (⇑e ∘ graphCircle (F.band F.μ) g₂) H ∧
      ∀ y, H (y + 2 * π) = H y + (1 : ℤ) * (2 * π))
    (W : IsWaveQuadruple F v
      ![δ, graphCircle (F.band F.μ) g₁, ⇑e ∘ graphCircle (F.band F.μ) g₂])
    {x : S} {hx : ∀ i, x ∉ circleSet (waveFamilies F v
      ![δ, graphCircle (F.band F.μ) g₁, ⇑e ∘ graphCircle (F.band F.μ) g₂] i)}
    (hbase : ∀ᶠ τ in 𝓝[>] (0 : ℝ), F.band F.μ (b + c + π + τ, 1 / 4) ∈
      connectedComponentIn (⋃ i, circleSet (waveFamilies F v
        ![δ, graphCircle (F.band F.μ) g₁, ⇑e ∘ graphCircle (F.band F.μ) g₂] i))ᶜ x) :
    (W.diagram x hx).IsAdmissible := by
  set γs := ![δ, graphCircle (F.band F.μ) g₁, ⇑e ∘ graphCircle (F.band F.μ) g₂] with hγs
  set U := ⋃ i, circleSet (waveFamilies F v γs i) with hU
  have hπ := Real.pi_gt_three
  have := F.isOfType.compactSpace
  have hband := (F.isBand F.μ).contMDiff.continuous
  have hB : F.s₀ < b + ε * q ∧ b + ε * q < F.s₀ + π - 1 / 2 := by
    constructor <;> nlinarith [D.radius_lt, D.neg, D.width_pos, Nat.cast_nonneg (α := ℝ) q]
  have hg1 : ∀ s, |g₁ s| < 1 := fun s =>
    abs_lt.2 ⟨by linarith [(hg.mem s).1], by linarith [(hg.mem s).2]⟩
  have hg2 : ∀ s, |g₂ s| < 1 := fun s =>
    abs_lt.2 ⟨by linarith [(hg.mem' s).1], by linarith [(hg.mem' s).2]⟩
  -- the points of the band off the three curves
  have hgraph₁ : ∀ {y θ : ℝ}, |θ| < 1 → θ ≠ g₁ y → F.band F.μ (y, θ) ∉ range (γs 1) :=
    fun {y θ} hθ hne hm =>
      hne (((F.isBand F.μ).mem_range_graphCircle_iff hg.periodic hg1 hθ).1 hm)
  have hgraph₂ : ∀ {y θ : ℝ}, |θ| < 1 → θ ≠ g₂ y → e (F.band F.μ (y, θ)) = F.band F.μ (y, θ) →
      F.band F.μ (y, θ) ∉ range (γs 2) := fun {y θ} hθ hne hfx hm => by
    obtain ⟨u, hu⟩ := hm
    have hm' : F.band F.μ (y, θ) ∈ range (graphCircle (F.band F.μ) g₂) := ⟨u, ?_⟩
    · exact hne (((F.isBand F.μ).mem_range_graphCircle_iff hg.periodic' hg2 hθ).1 hm')
    exact e.injective (hu.trans hfx.symm)
  have hoff : ∀ {y θ : ℝ}, |θ| < 1 → (∀ k, y ∉ F.level F.μ k) →
      (y, θ) ∈ sweepPlaces F (b + ε * q) R → θ ≠ g₁ y → θ ≠ g₂ y → F.band F.μ (y, θ) ∉ U :=
    fun {y θ} hθ hlev hpl h1 h2 => W.band_notMem_families hθ hlev fun i => by
      fin_cases i
      exacts [D.notMem_range_sweepPlaces hb8 P G hpl, hgraph₁ hθ h1,
        hgraph₂ hθ h2 (hfix _ hpl).self_of_nhds]
  have hlevrow : ∀ y ∈ Icc F.s₀ (b + c + π), ∀ k, y ∉ F.level F.μ k := fun y hy k hk => by
    rcases le_or_gt y (F.s₀ + π) with h | h
    · exact hfree k y ⟨hy.1, h⟩ hk
    · refine (D.second.gap.level k y hk 1).not_gt ?_
      rw [Int.cast_one, one_mul, abs_of_pos (by linarith)]
      nlinarith [hy.2, D.lt_gap, D.neg, D.width_pos, Nat.cast_nonneg (α := ℝ) q]
  have hrowoff : ∀ y ∈ Ico F.s₀ (b + c + π), F.band F.μ (y, 1 / 4) ∉ U := fun y hy => by
    refine W.band_notMem_families (by norm_num) (hlevrow y ⟨hy.1, hy.2.le⟩) fun i => ?_
    fin_cases i
    · exact fun hm => ((D.second.curve.band_mem_middle_iff D.second.strands D.second.frame
        D.second.injective (by norm_num)).1 hm).elim fun j hj =>
          D.ne_twistLevel hb8 j (Or.inr (Or.inl ⟨hy, rfl⟩)) hj
    · exact hgraph₁ (by norm_num) (hg.mem y).2.ne'
    · refine hgraph₂ (by norm_num) (hg.mem' y).2.ne' ?_
      rcases le_or_gt y (b + ε * q) with h | h
      · exact (hfix _ (Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨hy.1, h⟩, mem_singleton _⟩))))).self_of_nhds
      rcases le_or_gt y (F.s₀ + π) with h' | h'
      · exact (hfix _ (Or.inl (Or.inl (Or.inl (Or.inl
          ⟨⟨h.le, h'⟩, ⟨by norm_num, le_rfl⟩⟩))))).self_of_nhds
      · exact hrow y ⟨h', hy.2⟩
  -- the families miss the compact sets
  have hdis : ∀ i, Disjoint (circleSet (waveFamily F (v i) (γs i))) (K ∪ C) := fun i => by
    refine disjoint_left.2 fun y hy hyK => ?_
    obtain ⟨j, hj⟩ := mem_iUnion.1 hy
    obtain ⟨u, hu⟩ := hj
    rcases eq_or_ne j F.μ with rfl | hj
    · rw [waveFamily_self] at hu
      obtain ⟨s, rfl⟩ := Circle.exp_surjective u
      have hgr : ∀ {g : ℝ → ℝ}, Periodic g (2 * π) → (∀ r, g r ∈ Ioo (-(3 / 5) : ℝ) (1 / 4)) →
          graphCircle (F.band F.μ) g (Circle.exp s) ∉ K ∪ C := fun {g} hp hm => by
        rw [graphCircle, Manifold.circleDescent_exp ((F.isBand F.μ).periodic_graph hp)]
        exact P.strip F.μ _ (abs_le.2 ⟨by linarith [(hm s).1], by linarith [(hm s).2]⟩)
      fin_cases i
      · refine disjoint_left.1 (D.disjoint_compact P G (i := 2) (by decide)) ?_ hyK
        show y ∈ circleSet (fractionalFamily F δ)
        exact mem_iUnion.2 ⟨F.μ, Circle.exp s, by rw [fractionalFamily_self]; exact hu⟩
      · refine hgr hg.periodic hg.mem ?_
        rwa [show graphCircle (F.band F.μ) g₁ (Circle.exp s) = y from hu]
      · refine hgr hg.periodic' hg.mem' ?_
        have : graphCircle (F.band F.μ) g₂ (Circle.exp s) = y :=
          e.injective (hu.trans (hKC y hyK).symm)
        rwa [this]
    · obtain ⟨s, rfl⟩ := Circle.exp_surjective u
      rw [waveFamily_exp _ _ hj] at hu
      exact P.strip j _ (((abs_wave_le _ s).trans (W.small i)).trans (by norm_num)) (hu ▸ hyK)
  -- the degrees
  obtain ⟨M, hM⟩ := exists_isBandLifts F
  obtain ⟨Rg, hRg⟩ := exists_isGapLift D.second.frame hι D.second.gap
    (hM.continuous F.μ) (hM.lift F.μ)
  obtain ⟨H₀, hH₀⟩ := D.second.exists_isFractionalLift D.width_pos hsmall (hM.continuous F.μ)
    (hM.lift F.μ) (fun s u => by rw [hM.period, if_pos rfl]) hRg
  obtain ⟨H₁, hH₁, hn₁⟩ := exists_lift_graph (F := F) hg.smooth.continuous hg.periodic
  obtain ⟨H₂, hH₂, hn₂⟩ := hlift
  have hz0 : F.band F.μ (F.s₀, 1 / 4) ∉ U :=
    hrowoff _ ⟨le_rfl, by linarith [D.radius_lt]⟩
  refine W.isAdmissible_of_hasJump_zero P hdis hquad (θ := 1 / 4) (by norm_num) hz0
    fun f hf hpos => ?_
  choose A hA using W.exists_hasJump_curve hf
  have hsum : (n + q * m) * A 0 + A 1 + A 2 = 0 := by
    have h := W.sum_jump_mul_degree hf hA (H := ![H₀, H₁, H₂])
      (fun i => by fin_cases i; exacts [hH₀.isLift, hH₁, hH₂]) (n := ![n + q * m, 1, 1])
      (fun i y => by fin_cases i; exacts [hH₀.degree y, hn₁ y, hn₂ y])
    rw [Fin.sum_univ_three] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, mul_one] at h
    linarith
  -- across the leftmost strand
  set sL := b + c + π with hsL
  have hsLp : F.band F.μ (sL, 1 / 4) ∈ range δ :=
    (D.second.curve.band_mem_middle_iff D.second.strands D.second.frame D.second.injective
      (by norm_num)).2 ⟨q, D.twistLevel_leftmost.symm⟩
  have honly : F.band F.μ (sL, 1 / 4) ∉
      ⋃ j ∈ {j : Fin 4 | j ≠ (0 : Fin 3).succ}, circleSet (waveFamilies F v γs j) := by
    refine W.band_notMem_others (by norm_num)
      (hlevrow sL ⟨by linarith [D.radius_lt], le_rfl⟩) fun l hl => ?_
    fin_cases l
    · exact absurd rfl hl
    · exact hgraph₁ (by norm_num) (hg.mem sL).2.ne'
    · obtain ⟨u, hu⟩ := hsLp
      exact hgraph₂ (by norm_num) (hg.mem' sL).2.ne' (hu ▸ hδ u)
  have hjump : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      f (F.band F.μ (sL + τ, 1 / 4)) - f (F.band F.μ (sL - τ, 1 / 4)) = A 0 := by
    have hpt := D.second.apply_strandParam (q : ℤ) (θ := 1 / 4) (by norm_num)
    rw [D.twistLevel_leftmost] at hpt
    have := D.second.eventually_sub_eq (j := (q : ℤ)) (θ := 1 / 4)
      (W.isCurveFamily (0 : Fin 3).succ)
      (waveFamily_self (v 0) δ) W.isClosed_families (W.apply_eq_of_mem_component hf)
      (by norm_num) (hA 0 _ (by
        rw [show γs 0 = δ from rfl]
        rw [show Circle.exp ((a₀ + strandWindow q (n + q * m) (q : ℤ) * (2 * π) - δ₀ * (1 / 4)) / q)
          = strandParam a₀ δ₀ q (n + q * m) (q : ℤ) (1 / 4) from rfl, hpt]
        exact honly))
      (by rw [D.twistLevel_leftmost]; exact W.eventually_mem_curve (by norm_num) honly)
    rwa [D.twistLevel_leftmost] at this
  obtain ⟨τ, ⟨hτ1, hτ2⟩, hτ3⟩ := ((hbase.and hjump).and (Ioo_mem_nhdsGT
    (show (0 : ℝ) < b + c - F.s₀ by linarith [D.radius_lt]))).exists
  have hxU : x ∉ U := fun hm => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    exact hx i hi
  rw [W.apply_eq_of_mem_component hf x hxU _ hτ1,
    (hf 0).2.1 x ⟨(0 : Fin 1), rfl⟩] at hτ2
  have hrowval : ∀ y ∈ Ico F.s₀ (sL - τ + 0), f (F.band F.μ (y, 1 / 4)) = -A 0 := fun y hy => by
    rw [W.apply_band_eq hf (γ' := fun r => (r, (1 / 4 : ℝ))) (by fun_prop)
      (show y ≤ sL - τ by linarith [hy.2]) fun r hr => hrowoff r
        ⟨hy.1.trans hr.1, by linarith [hr.2, hτ3.1]⟩]
    linarith
  set s₁ := F.s₀ + π - 1 / 2 with hs₁
  have hs₁τ : s₁ < sL - τ := by
    simp only [hs₁, hsL]
    linarith [hτ3.2]
  have htop₁ := hrowval s₁ ⟨by linarith, by linarith⟩
  have hz := hrowval F.s₀ ⟨le_rfl, by linarith⟩
  -- down the first sample
  have hlev₁ : ∀ k, s₁ ∉ F.level F.μ k := fun k =>
    hfree k s₁ ⟨by linarith, by linarith⟩
  have hpl₁ : ∀ θ ∈ Icc (-(3 / 5) : ℝ) (1 / 4), (s₁, θ) ∈ sweepPlaces F (b + ε * q) R :=
    fun θ hθ => Or.inl (Or.inl (Or.inl (Or.inl ⟨⟨hB.2.le, by linarith⟩, hθ⟩)))
  obtain ⟨m₁, hm₁, hm₁'⟩ := exists_between hg.below
  rw [← hs₁] at hm₁ hm₁'
  have hA1 : f (F.band F.μ (s₁, 1 / 4)) - f (F.band F.μ (s₁, m₁)) = A 1 :=
    W.sub_eq_across hf (hA 1) (e := id) (hg.smooth.differentiable (by simp)) hg.periodic rfl
      (by linarith [(hg.mem' s₁).1]) hm₁' (hg.mem s₁).2 (by norm_num)
      (Eventually.of_forall fun _ => rfl)
      (W.band_notMem_others (hg1 s₁) hlev₁ fun l hl => by
        have hp := hpl₁ _ ⟨(hg.mem s₁).1.le, (hg.mem s₁).2.le⟩
        fin_cases l
        exacts [D.notMem_range_sweepPlaces hb8 P G hp, absurd rfl hl,
          hgraph₂ (hg1 s₁) (by linarith) (hfix _ hp).self_of_nhds])
      fun θ hθ hne => hoff (abs_lt.2 ⟨by linarith [hθ.1, (hg.mem' s₁).1], by linarith [hθ.2]⟩)
        hlev₁ (hpl₁ θ ⟨by linarith [hθ.1, (hg.mem' s₁).1], hθ.2⟩) hne (by linarith [hθ.1])
  have hA2 : f (F.band F.μ (s₁, m₁)) - f (F.band F.μ (s₁, -(3 / 5))) = A 2 :=
    W.sub_eq_across hf (hA 2) (e := e) (hg.smooth'.differentiable (by simp)) hg.periodic' rfl
      (by norm_num) (hg.mem' s₁).1 hm₁ (by linarith [(hg.mem s₁).2])
      (hfix _ (hpl₁ _ ⟨(hg.mem' s₁).1.le, (hg.mem' s₁).2.le⟩))
      (W.band_notMem_others (hg2 s₁) hlev₁ fun l hl => by
        have hp := hpl₁ _ ⟨(hg.mem' s₁).1.le, (hg.mem' s₁).2.le⟩
        fin_cases l
        exacts [D.notMem_range_sweepPlaces hb8 P G hp, hgraph₁ (hg2 s₁) (by linarith),
          absurd rfl hl])
      fun θ hθ hne => hoff (abs_lt.2 ⟨by linarith [hθ.1], by linarith [hθ.2, (hg.mem s₁).2]⟩)
        hlev₁ (hpl₁ θ ⟨hθ.1, by linarith [hθ.2, (hg.mem s₁).2]⟩) (by linarith [hθ.2]) hne
  have hbot : F.band F.μ (s₁, -(3 / 5)) ∉ U := hoff (by norm_num) hlev₁
    (hpl₁ _ ⟨le_rfl, by norm_num⟩) (hg.mem s₁).1.ne (hg.mem' s₁).1.ne
  have h0 := hpos _ hz0
  rw [hz] at h0
  have hbotval : f (F.band F.μ (s₁, -(3 / 5))) = (n + q * m - 1) * A 0 := by linarith
  have hJ : A 0 = 0 := by
    have := hpos _ hbot
    rw [hbotval] at this
    nlinarith
  have hmid₁ : F.band F.μ (s₁, m₁) ∉ U :=
    hoff (abs_lt.2 ⟨by linarith [(hg.mem' s₁).1], by linarith [(hg.mem s₁).2]⟩) hlev₁
      (hpl₁ _ ⟨by linarith [(hg.mem' s₁).1], by linarith [(hg.mem s₁).2]⟩) hm₁'.ne hm₁.ne'
  have hA1le : A 1 ≤ 0 := by linarith [hpos _ hmid₁]
  -- on to a far point
  obtain ⟨r, hr, k, hr1, hr2, hreach⟩ := P.exists_reach_above G D.second.frame
  obtain rfl : k = 0 := by
    have h := P.radii_mem hr
    have e1 : (-1 : ℝ) < k := by nlinarith [h.2, D.second.gap.pos]
    have e2 : (k : ℝ) < 1 := by nlinarith [h.1]
    have e1' : (-1 : ℤ) < k := by exact_mod_cast e1
    have e2' : k < (1 : ℤ) := by exact_mod_cast e2
    omega
  simp only [Int.cast_zero, zero_mul, add_zero] at hr1 hr2 hreach
  have hlevfar : ∀ y ∈ uIcc s₁ r, ∀ k, y ∉ F.level F.μ k := fun y hy => by
    rcases le_or_gt y (F.s₀ + π) with h | h
    · refine fun k => hfree k y ⟨?_, h⟩
      rcases mem_uIcc.1 hy with h' | h' <;> linarith [h'.1, D.second.gap.pos]
    · refine (hreach y ⟨by linarith, ?_⟩).1
      rcases mem_uIcc.1 hy with h' | h' <;> linarith [h'.1, h'.2]
  have hplrow : ∀ y ∈ uIcc s₁ r, (y, (-(3 / 5) : ℝ)) ∈ sweepPlaces F (b + ε * q) R :=
    fun y hy => Or.inl (Or.inl (Or.inr ⟨⟨by
      rcases mem_uIcc.1 hy with h' | h' <;> linarith [h'.1, D.lt_gap, hB.2], by
      rcases mem_uIcc.1 hy with h' | h' <;> linarith [h'.2]⟩, mem_singleton _⟩))
  have hfar₀ : ∃ b₀ ∈ Q, b₀ ∈ connectedComponentIn
      (univ \ (circleSet F.lower ∪ circleSet cs)) p ∧ f b₀ = 0 := by
    refine ⟨_, (P.radii_far r hr).1,
      P.far_mem_component hquad (by linarith [D.second.gap.pos]) hreach, ?_⟩
    have e2 := W.apply_band_eq hf (γ' := fun u => (r, u)) (by fun_prop)
      (show (-(15 / 16) : ℝ) ≤ -(3 / 5) by norm_num) fun u hu =>
        hoff (abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩) (hlevfar r right_mem_uIcc)
          (Or.inl (Or.inr ⟨hr, hu⟩)) (by linarith [hu.2, (hg.mem r).1])
          (by linarith [hu.2, (hg.mem' r).1])
    have e1 : f (F.band F.μ (s₁, -(3 / 5))) = f (F.band F.μ (r, -(3 / 5))) :=
      Plus.eq_of_isPreconnected (W.apply_eq_of_mem_component hf)
        (isPreconnected_uIcc.image (fun y => F.band F.μ (y, -(3 / 5)))
          (hband.comp (by fun_prop)).continuousOn)
        (by
          rintro _ ⟨y, hy, rfl⟩
          exact hoff (by norm_num) (hlevfar y hy) (hplrow y hy) (hg.mem y).1.ne (hg.mem' y).1.ne)
        ⟨s₁, left_mem_uIcc, rfl⟩ ⟨r, right_mem_uIcc, rfl⟩
    rw [e2, ← e1, hbotval, hJ, mul_zero]
  -- the second sample
  obtain ⟨s₂, hs₂I, ⟨hs₂a, hs₂b⟩, hlev₂⟩ : ∃ s₂ ∈ Ioo (F.s₀ + π + 1 / 2) (F.s₀ + 2 * π),
      (g₁ s₂ < g₂ s₂ ∧ -(1 / 4) < g₂ s₂) ∧ ∀ k, s₂ ∉ F.level F.μ k := by
    obtain ⟨s, hs, hs1, hs2⟩ := hg.above
    obtain ⟨s₂, ⟨h1, h2, h3⟩, h4⟩ :=
      (((countable_iUnion fun k => countable_level F F.μ k).dense_compl ℝ).inter_open_nonempty
        (Ioo (F.s₀ + π + 1 / 2) (F.s₀ + 2 * π) ∩
          ({r | g₁ r < g₂ r} ∩ {r | -(1 / 4) < g₂ r}))
        (isOpen_Ioo.inter ((isOpen_lt hg.smooth.continuous hg.smooth'.continuous).inter
          (isOpen_lt continuous_const hg.smooth'.continuous))) ⟨s, hs, hs1, hs2⟩)
    exact ⟨s₂, h1, ⟨h2, h3⟩, fun k hk => h4 (mem_iUnion.2 ⟨k, hk⟩)⟩
  obtain ⟨m₂, hm₂, hm₂'⟩ := exists_between (max_lt hs₂a hs₂b)
  obtain ⟨hm₂a, hm₂b⟩ := max_lt_iff.1 hm₂
  have hpl₂ : ∀ θ ∈ Icc (-(1 / 4) : ℝ) (1 / 4), (s₂, θ) ∈ sweepPlaces F (b + ε * q) R :=
    fun θ hθ => Or.inr ⟨Ioo_subset_Icc_self hs₂I, hθ⟩
  have hA2' : f (F.band F.μ (s₂, 1 / 4)) - f (F.band F.μ (s₂, m₂)) = A 2 :=
    W.sub_eq_across hf (hA 2) (e := e) (hg.smooth'.differentiable (by simp)) hg.periodic' rfl
      (by linarith) hm₂' (hg.mem' s₂).2 (by norm_num)
      (hfix _ (hpl₂ _ ⟨hs₂b.le, (hg.mem' s₂).2.le⟩))
      (W.band_notMem_others (hg2 s₂) hlev₂ fun l hl => by
        have hp := hpl₂ _ ⟨hs₂b.le, (hg.mem' s₂).2.le⟩
        fin_cases l
        exacts [D.notMem_range_sweepPlaces hb8 P G hp, hgraph₁ (hg2 s₂) hs₂a.ne',
          absurd rfl hl])
      fun θ hθ hne => hoff (abs_lt.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩) hlev₂
        (hpl₂ θ ⟨by linarith [hθ.1], hθ.2⟩) (by linarith [hθ.1]) hne
  have htop₂ : f (F.band F.μ (s₂, 1 / 4)) = 0 := by
    set Cup := ⋃ j ∈ {j : Fin 4 | j ≠ 0}, circleSet (waveFamilies F v γs j) with hCup
    set seg : Set (ℝ × ℝ) := Icc s₂ (F.s₀ + 2 * π) ×ˢ {1 / 4} with hseg
    have hopen : IsOpen ({w : ℝ × ℝ | |w.2| < 1} ∩ F.band F.μ ⁻¹' Cupᶜ) :=
      (isOpen_lt continuous_snd.abs continuous_const).inter
        (((toFinite _).isClosed_biUnion fun j _ => isClosed_iUnion_of_finite fun k =>
          (isCompact_range ((W.isCurveFamily j).continuous k)).isClosed).isOpen_compl.preimage
            hband)
    have hsub : seg ⊆ {w : ℝ × ℝ | |w.2| < 1} ∩ F.band F.μ ⁻¹' Cupᶜ := by
      rintro ⟨y, θ⟩ ⟨hy, hθ⟩
      obtain rfl : θ = 1 / 4 := hθ
      have hp : (y, (1 / 4 : ℝ)) ∈ sweepPlaces F (b + ε * q) R :=
        Or.inr ⟨⟨by linarith [hy.1, hs₂I.1], hy.2⟩, by norm_num, le_rfl⟩
      refine ⟨by norm_num, fun hm => ?_⟩
      obtain ⟨j, hj, hm⟩ := mem_iUnion₂.1 hm
      obtain ⟨i, rfl⟩ := (Fin.eq_zero_or_eq_succ j).resolve_left hj
      obtain ⟨l, hl⟩ := mem_iUnion.1 hm
      rw [waveFamilies_succ] at hl
      rcases eq_or_ne l F.μ with rfl | hl'
      · rw [waveFamily_self] at hl
        revert hl
        fin_cases i
        exacts [D.notMem_range_sweepPlaces hb8 P G hp,
          hgraph₁ (by norm_num) (hg.mem y).2.ne',
          hgraph₂ (by norm_num) (hg.mem' y).2.ne' (hfix _ hp).self_of_nhds]
      · exact band_notMem_wave (W.small_half i) (γs i) hl' (p := (y, 1 / 4)) (by norm_num) hl
    obtain ⟨d, hd, hdsub⟩ := (isCompact_Icc.prod isCompact_singleton).exists_thickening_subset_open
      hopen hsub
    have hmem : ∀ w ∈ seg, F.band F.μ w ∈ F.band F.μ '' Metric.thickening d seg := fun w hw =>
      ⟨w, Metric.self_subset_thickening hd _ hw, rfl⟩
    have htopU : F.band F.μ (s₂, 1 / 4) ∉ U := hoff (by norm_num) hlev₂
      (hpl₂ _ ⟨by norm_num, le_rfl⟩) (hg.mem s₂).2.ne' (hg.mem' s₂).2.ne'
    have hper : F.band F.μ (F.s₀ + 2 * π, 1 / 4) = F.band F.μ (F.s₀, 1 / 4) :=
      (F.isBand F.μ).periodic _ _
    rw [W.eq_of_hasJump_zero hf
      ((F.isBand F.μ).isOpen_image Metric.isOpen_thickening fun w hw => (hdsub hw).1)
      ((((convex_Icc _ _).prod (convex_singleton _)).thickening d).isPreconnected.image _
        hband.continuousOn) (fun i l y hy honly => ?_)
      (hmem _ ⟨left_mem_Icc.2 hs₂I.2.le, mem_singleton _⟩) htopU
      (hper ▸ hmem _ ⟨right_mem_Icc.2 hs₂I.2.le, mem_singleton _⟩) hz0, hz, hJ, neg_zero]
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
    · exact W.hasJump_zero_lower hf P hdis hpos hfar₀ honly
    · obtain ⟨w, hw, hwe⟩ := hy
      refine absurd (mem_biUnion (show i.succ ∈ {j : Fin 4 | j ≠ 0} from Fin.succ_ne_zero i) ?_)
        (hdsub hw).2
      exact mem_iUnion.2 ⟨l, Circle.exp y, hwe.symm⟩
  have hmid₂ : F.band F.μ (s₂, m₂) ∉ U :=
    hoff (abs_lt.2 ⟨by linarith, by linarith [(hg.mem' s₂).2]⟩) hlev₂
      (hpl₂ _ ⟨hm₂b.le, by linarith [(hg.mem' s₂).2]⟩) hm₂a.ne' hm₂'.ne
  rw [hJ, mul_zero, zero_add] at hsum
  have hA2le : A 2 ≤ 0 := by linarith [hpos _ hmid₂]
  have h1 : A 1 = 0 := le_antisymm hA1le (by linarith)
  have h2 : A 2 = 0 := le_antisymm hA2le (by linarith)
  refine ⟨fun i y hy => ?_, by rw [hz, hJ, neg_zero]⟩
  have hAi : A i = 0 := by
    fin_cases i
    exacts [hJ, h1, h2]
  exact hAi ▸ hA i y hy

section Band

omit hι hsmall hN P G hfree hquad

variable {ρ : ℝ} {Λ : ℝ → ℝ} {Gb : ℝ × ℝ → S} (hG : IsCurveBand T ι q Λ ρ Gb)
  (hG0 : ∀ y, δ (Circle.exp y) = Gb (y, 0))

include hG hG0

omit [RiemannSurface S] [Nonempty S] hb8 in
/-- At the height of the second basepoint a band along the curve is centred at the angles of the
strands. -/
theorem exists_band_angle (k : ℤ) : ∃ l : ℤ,
    Λ (q * windowParam a₀ δ₀ q k (1 / 4)) =
      σ (twistLevel q n m 0 ε (b + c) ((n + q * m) * k) (1 / 4), 1 / 4) + l * (2 * π) := by
  have hpt := (hG0 (windowParam a₀ δ₀ q k (1 / 4))).symm.trans
    (D.second.curve.apply_exp_band D.second.strands D.second.frame D.second.injective k
      (θ := 1 / 4) (by norm_num))
  have e := congrArg ι hpt
  rw [hG.apply_eq _ (by simp), D.second.frame.level_band _ (by norm_num)] at e
  obtain ⟨-, l, hl⟩ := torusPoint_eq_iff.1 e
  simp only [mul_zero, add_zero] at hl
  exact ⟨l, hl⟩

omit [RiemannSurface S] [Nonempty S] hb8 hG0 in
/-- A point of the band at that height. -/
theorem band_eq_of_angle (k : ℤ) {u s : ℝ} (hu : |u| < 1) {l : ℤ}
    (h : Λ (q * windowParam a₀ δ₀ q k (1 / 4)) + ρ * u = σ (s, 1 / 4) + l * (2 * π)) :
    Gb (windowParam a₀ δ₀ q k (1 / 4), u) = F.band F.μ (s, 1 / 4) := by
  refine D.second.injective ?_
  rw [hG.apply_eq _ hu, D.second.frame.level_band _ (by norm_num)]
  refine torusPoint_eq_iff.2 ⟨⟨k, ?_⟩, l, h⟩
  rw [windowParam, mul_div_cancel₀ _ (by exact_mod_cast D.second.strands.pos.ne' : (q : ℝ) ≠ 0)]
  ring

omit [RiemannSurface S] [Nonempty S] in
/-- **The row left of the cluster is not on the positive side of a band along the curve** that
misses the second basepoint. -/
theorem band_row_notMem {y : ℝ} (hy : y ∈ Ioo (F.s₀ + π) (b + c + π)) {x : ℝ × ℝ}
    (hx : x.2 ∈ Ioo (0 : ℝ) 1) (hmiss : ∀ u, |u| < 1 → Gb (x.1, u) ≠ F.band F.μ (F.s₀, 1 / 4)) :
    Gb x ≠ F.band F.μ (y, 1 / 4) := fun he => by
  have W := D.second.frame
  have hπ := Real.pi_gt_three
  have hx2 : |x.2| < 1 := abs_lt.2 ⟨by linarith [hx.1], hx.2⟩
  obtain ⟨k, hk⟩ := hG.exists_windowParam W D.second.strands.pos hx2 (by norm_num) he
  obtain ⟨l₀, hl₀⟩ := D.exists_band_angle hG hG0 k
  obtain ⟨i, o, ho, ho0, ho1, hL⟩ :=
    D.exists_offset_of_le (j := (n + q * m) * k) (le_refl (1 / 4 : ℝ))
  rw [Real.smoothStep_of_ge (by norm_num) (by norm_num), mul_one] at hL
  set L' := F.s₀ + π + o with hL'
  rw [show F.s₀ + i * (2 * π) + o - π = L' + ((i - 1 : ℤ) : ℝ) * (2 * π) by
    rw [hL']; push_cast; ring] at hL
  rw [hL, angle_add_int_mul W] at hl₀
  have e := congrArg ι he
  rw [hG.apply_eq x hx2, W.level_band _ (by norm_num), hk, hl₀] at e
  obtain ⟨-, l, hl⟩ := torusPoint_eq_iff.1 e
  have hmono := strictMono_angle W D.second.injective (u := 1 / 4) (by norm_num)
  have hlt : σ (y, 1 / 4) < σ (L', 1 / 4) := hmono (by linarith [hy.2, ho.1])
  have hup : σ (L', 1 / 4) < σ (F.s₀, 1 / 4) + (1 : ℤ) * (2 * π) := by
    rw [← angle_add_int_mul W]
    exact hmono (by push_cast; linarith)
  have hlo : σ (F.s₀, 1 / 4) < σ (y, 1 / 4) := hmono (by linarith [hy.1])
  set u := (σ (F.s₀, 1 / 4) + (1 : ℤ) * (2 * π) - σ (L', 1 / 4)) / ρ with hu
  have hρ := hG.pos
  have hρu : ρ * x.2 = σ (y, 1 / 4) - σ (L', 1 / 4) + ((l - (i - 1) - l₀ : ℤ) : ℝ) * (2 * π) := by
    push_cast at hl ⊢
    linarith
  have hl1 : (1 : ℝ) ≤ ((l - (i - 1) - l₀ : ℤ) : ℝ) := by
    have h : (0 : ℝ) < ((l - (i - 1) - l₀ : ℤ) : ℝ) := by nlinarith [mul_pos hρ hx.1]
    have h' : (0 : ℤ) < l - (i - 1) - l₀ := by exact_mod_cast h
    exact_mod_cast h'
  have hu0 : 0 ≤ u := div_nonneg (by linarith) hρ.le
  have hux : u ≤ x.2 := by
    rw [hu, div_le_iff₀ hρ]
    push_cast at hup ⊢
    nlinarith
  refine hmiss u (abs_lt.2 ⟨by linarith, by linarith [hx.2]⟩) ?_
  rw [hk]
  refine D.band_eq_of_angle hG k (abs_lt.2 ⟨by linarith, by linarith [hx.2]⟩)
    (l := (i - 1) + l₀ + 1) ?_
  rw [hl₀, hu, mul_div_cancel₀ _ hρ.ne']
  push_cast
  ring

omit [RiemannSurface S] [Nonempty S] hb8 in
/-- **Just right of the leftmost strand** the row lies in the region of the points of the band
there. -/
theorem eventually_band_mem_component {U : Set S} {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hseg : ∀ u ∈ Ioc 0 r, Gb (windowParam a₀ δ₀ q 0 (1 / 4), u) ∉ U) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), F.band F.μ (b + c + π + τ, 1 / 4) ∈
      connectedComponentIn Uᶜ (Gb (windowParam a₀ δ₀ q 0 (1 / 4), r)) := by
  have W := D.second.frame
  obtain ⟨l₀, hl₀⟩ := D.exists_band_angle hG hG0 0
  rw [mul_zero, twistLevel_middle ⟨by norm_num, le_rfl⟩] at hl₀
  have hL : b + c + slotLevel q ε 0 - π * (2 * ((0 : ℕ) : ℝ) + 1) =
      b + c + π + ((-1 : ℤ) : ℝ) * (2 * π) := by
    simp only [slotLevel, Int.zero_ediv, Int.zero_emod]
    push_cast
    ring
  rw [hL, angle_add_int_mul W] at hl₀
  set sL := b + c + π
  have hρ := hG.pos
  have hmono := strictMono_angle W D.second.injective (u := 1 / 4) (by norm_num)
  have hev : ∀ᶠ τ in 𝓝 (0 : ℝ), (σ (sL + τ, 1 / 4) - σ (sL, 1 / 4)) / ρ < r := by
    have hc : Continuous fun τ : ℝ => (σ (sL + τ, 1 / 4) - σ (sL, 1 / 4)) / ρ :=
      ((W.contDiff_angle.continuous.comp (by fun_prop)).sub continuous_const).div_const _
    exact hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by simpa using hr.1))
  filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with τ hτ (hτ0 : 0 < τ)
  set u := (σ (sL + τ, 1 / 4) - σ (sL, 1 / 4)) / ρ with hu
  have hu0 : 0 < u := div_pos (sub_pos.2 (hmono (by linarith))) hρ
  rw [← D.band_eq_of_angle hG 0 (u := u) (s := sL + τ) (l := l₀ - 1)
    (abs_lt.2 ⟨by linarith, by linarith [hr.2]⟩)
    (by rw [hl₀, hu, mul_div_cancel₀ _ hρ.ne']; push_cast; ring)]
  refine ((isPreconnected_Icc (a := u) (b := r)).image
    (fun w => Gb (windowParam a₀ δ₀ q 0 (1 / 4), w))
    (hG.isBand.contMDiff.continuous.comp (by fun_prop)).continuousOn).subset_connectedComponentIn
    ⟨r, right_mem_Icc.2 hτ.le, rfl⟩ ?_ ⟨u, left_mem_Icc.2 hτ.le, rfl⟩
  rintro _ ⟨w, hw, rfl⟩
  exact hseg w ⟨hu0.trans_le hw.1, hw.2⟩

variable {κ : ℝ} (hκ : 0 ≤ κ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)

include hι hsmall hN P G hfree hquad hκ hr

/-- **The quadruple of the first step is admissible** just across the leftmost strand. -/
theorem isAdmissible_sweep_first (hκ' : κ < 1 / 8)
    (W : IsWaveQuadruple F v ![δ, F.core F.μ, graphCircle (F.band F.μ) (dipHeight κ F.s₀)])
    {hx : ∀ i, Gb (windowParam a₀ δ₀ q 0 (1 / 4), r) ∉ circleSet (waveFamilies F v
      ![δ, F.core F.μ, graphCircle (F.band F.μ) (dipHeight κ F.s₀)] i)}
    (hseg : ∀ u ∈ Ioc 0 r, Gb (windowParam a₀ δ₀ q 0 (1 / 4), u) ∉ ⋃ i, circleSet (waveFamilies F v
      ![δ, F.core F.μ, graphCircle (F.band F.μ) (dipHeight κ F.s₀)] i)) :
    (W.diagram _ hx).IsAdmissible := by
  obtain ⟨⟨hs, hp⟩, -⟩ := moveHeight_spec κ 0 F.s₀
  exact D.isAdmissible_sweep hb8 hι hsmall hN P G hfree hquad
    (isSweepHeights_dip hκ hκ' F.s₀) (Diffeomorph.refl 𝓘(ℝ, ℂ) S ∞) (fun _ => rfl)
    (fun _ _ => Eventually.of_forall fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (exists_lift_graph hs.continuous hp) W (D.eventually_band_mem_component hG hG0 hr hseg)

omit hG0

/-- **The quadruple of the second step is admissible** just across the leftmost strand, if the
push fixes the places and the compact sets. -/
theorem isAdmissible_sweep_second {ν : ℝ} (hν : 0 < ν) (hκν : κ + ν < 1 / 8) {i : ℤ} {Z : Set S}
    {e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S} (E : IsFingerPush F a₀ δ₀ q i κ ν δ Z Gb e)
    (hZ : F.band F.μ '' sweepPlaces F (b + ε * q) R ⊆ Z) (hKC : K ∪ C ⊆ Z)
    (W : IsWaveQuadruple F v ![δ, graphCircle (F.band F.μ) (dipHeight κ F.s₀),
      ⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)])
    {hx : ∀ j, Gb (windowParam a₀ δ₀ q 0 (1 / 4), r) ∉ circleSet (waveFamilies F v
      ![δ, graphCircle (F.band F.μ) (dipHeight κ F.s₀),
        ⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)] j)}
    (hseg : ∀ u ∈ Ioc 0 r, Gb (windowParam a₀ δ₀ q 0 (1 / 4), u) ∉ ⋃ j, circleSet (waveFamilies F v
      ![δ, graphCircle (F.band F.μ) (dipHeight κ F.s₀),
        ⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)] j)) :
    (W.diagram _ hx).IsAdmissible := by
  have := F.isOfType.t2Space
  have hν' : ν < 1 / 8 := by linarith
  have hbox : IsClosed (Gb '' (fingerSpan a₀ δ₀ q i ν ×ˢ Icc (1 / 4 : ℝ) (3 / 4))) :=
    ((isCompact_Icc.prod isCompact_Icc).image hG.isBand.contMDiff.continuous).isClosed
  have hfix : ∀ y ∈ Z, ∀ᶠ x in 𝓝 y, e x = x := fun y hy => by
    have hy' : y ∉ Gb '' (fingerSpan a₀ δ₀ q i ν ×ˢ Icc (1 / 4 : ℝ) (3 / 4)) := by
      rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
      exact E.misses w hw1 (abs_lt.2 ⟨by linarith [hw2.1], by linarith [hw2.2]⟩) hy
    filter_upwards [hbox.isOpen_compl.mem_nhds hy'] with x hx
    exact E.fixes x fun hm =>
      hx (image_mono (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) hm)
  have hrow : ∀ y ∈ Ioo (F.s₀ + π) (b + c + π),
      e (F.band F.μ (y, 1 / 4)) = F.band F.μ (y, 1 / 4) := fun y hy => E.fixes _ <| by
    rintro ⟨w, hw, hwe⟩
    obtain ⟨hw1, hw2⟩ := fingerBox_subset hw
    refine D.band_row_notMem hb8 hG E.apply_zero hy (x := w)
      ⟨by linarith [hw.2.1], (abs_lt.1 hw2).2⟩ (fun u hu he => E.misses (w.1, u) hw1 hu ?_) hwe
    refine he ▸ hZ ⟨(F.s₀, 1 / 4), ?_, rfl⟩
    have hεq : (0 : ℝ) ≤ ε * q := mul_nonneg D.width_pos.le (Nat.cast_nonneg q)
    exact Or.inl (Or.inl (Or.inl (Or.inr
      ⟨⟨le_rfl, by linarith [D.radius_lt, D.neg]⟩, mem_singleton _⟩)))
  obtain ⟨-, hs, hp⟩ := moveHeight_spec κ ν F.s₀
  obtain ⟨H, hH, h0, h1⟩ := E.exists_pushed_homotopy D.second.strands.pos D.second.frame.pos
    D.second.frame.le_one hν hν'
  exact D.isAdmissible_sweep hb8 hι hsmall hN P G hfree hquad
    (isSweepHeights_low hκ hν hκν F.s₀) e
    (fun u => E.apply_eq_self (Or.inl (Or.inl ⟨u, rfl⟩)))
    (fun x hx => hfix _ (hZ ⟨x, hx, rfl⟩)) hrow
    (fun y hy => E.apply_eq_self (Or.inr (hKC hy)))
    (exists_lift_of_homotopy hs.continuous hp hH h0 h1) W
    (D.eventually_band_mem_component hG E.apply_zero hr hseg)

end Band

end IsTwistedSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
