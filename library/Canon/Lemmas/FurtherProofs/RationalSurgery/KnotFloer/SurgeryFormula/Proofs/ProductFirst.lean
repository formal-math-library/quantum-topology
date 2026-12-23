/-
The first step of the move of the basepoint: from the meridian to the dipped curve.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.ProductCrossings
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductConnected
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductFlat
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductMeridian
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductRegular
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductSteps

/-!
# The first step

The first new family has a small wave over every tunnel and the dipped graph at the meridian.  It
meets the cores twice at the meridian, and the two lenses there lie beside the points of the
radius of the longitude that the dip does not pass.  So the product of the corner of a strand with
the top crossing of the cores and the new family is the corner of the same strand, at points of
that radius off the lens.

## Main definitions

* `KnotFloer.SurgeryFormula.dipWave`, `dipFamily`: the new family.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedSystem.isMoveTriple_first`: the three pairs.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.exists_firstProduct`: the products.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Weighted HeegaardFloer
  HeegaardFloer.CurveFamily
open FloerAnalysis.Isotopy (wave periodic_wave abs_wave_le topPoint)
open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- An interval inside a period meets no translate of one outside it. -/
theorem add_int_mul_notMem_Ioo {u c d : ℝ} (h₁ : d - 2 * π ≤ u) (h₂ : u ≤ c + 2 * π)
    (h : u ≤ c ∨ d ≤ u) (k : ℤ) : u + k * (2 * π) ∉ Ioo c d := fun hk => by
  have hπ := Real.two_pi_pos
  rcases lt_trichotomy k 0 with hk0 | rfl | hk0
  · have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
    nlinarith [hk.1]
  · simp at hk
    rcases h with h | h <;> linarith [hk.1, hk.2]
  · have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
    nlinarith [hk.2]

/-- The wave of the first new family. -/
def dipWave : ℝ × ℝ :=
  (0, 1 / 32)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ}

/-- *The first new family*: small waves at the tunnels and the dipped graph at the meridian. -/
def dipFamily (F : WindingFrame S (t + 1)) (κ : ℝ) : Fin (t + 1) → Circle → S :=
  waveFamily F dipWave (graphCircle (F.band F.μ) (dipHeight κ F.s₀))

variable {F : WindingFrame S (t + 1)} {κ : ℝ}

/-- The first height is at most a sixteenth and meets the meridian transversally. -/
theorem dipHeight_facts (hκ : 0 ≤ κ) (s₀ s : ℝ) :
    dipHeight κ s₀ s ≤ 1 / 16 ∧ (dipHeight κ s₀ s = 0 → deriv (dipHeight κ s₀) s ≠ 0) :=
  ⟨(productHeight_mem (δ := 0) hκ le_rfl _).1.2, fun h => by
    rw [(deriv_moveHeight κ 0 s₀ s).1]
    exact dippedHeight_eq_zero hκ h⟩

variable [RiemannSurface S] {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y]
  {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K} {φT : Fin t → E3 → Y} {ι : S → Y} {a₀ δ₀ : ℝ}
  {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ : ℝ} {γ δ : Circle → S}

namespace IsTwistedSystem

variable (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ) (hκ : 0 ≤ κ)
  (hκ' : κ < 1 / 8)
  (hclear : ∀ s, |dipHeight κ F.s₀ s| ≤ 1 / 4 ∨
    F.band F.μ (s, dipHeight κ F.s₀ s) ∉ circleSet (fractionalFamily F δ))

include D hκ hκ' hclear

/-- **The three pairs of the first step.** -/
theorem isMoveTriple_first :
    IsMoveTriple F (1 / 4, 0) 0 dipWave δ (F.core F.μ)
      (graphCircle (F.band F.μ) (dipHeight κ F.s₀)) := by
  obtain ⟨⟨hs, hp⟩, -⟩ := moveHeight_spec κ 0 F.s₀
  have hb : ∀ s, |dipHeight κ F.s₀ s| < 1 / 2 := fun s =>
    (moveHeight_mem hκ le_rfl (by linarith) F.s₀ s).1
  have hb1 : ∀ s, |dipHeight κ F.s₀ s| < 1 := fun s => (hb s).trans (by norm_num)
  have hc1 : ∀ s : ℝ, |(fun _ : ℝ => (0 : ℝ)) s| < 1 := fun _ => by norm_num
  have hcore : F.core F.μ = graphCircle (F.band F.μ) (fun _ => (0 : ℝ)) := rfl
  have hδ := D.second.preconnected
  rw [← waveFamily_translate] at hδ
  have sdip : |dipWave.1| + |dipWave.2| ≤ 1 / 4 := by norm_num [dipWave]
  have sδ : |((1 / 4 : ℝ), (0 : ℝ)).1| + |((1 / 4 : ℝ), (0 : ℝ)).2| ≤ 1 / 4 := by norm_num
  have s0 : |(0 : ℝ × ℝ).1| + |(0 : ℝ × ℝ).2| ≤ 1 / 4 := by norm_num
  have mcore : MissesTunnels F (F.core F.μ) := hcore ▸ missesTunnels_graphCircle hc1
  have ecore : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (F.core F.μ) :=
    hcore ▸ (F.isBand F.μ).isSmoothEmbedding_graph contDiff_const (fun _ => rfl) hc1
  have edip : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞
      (graphCircle (F.band F.μ) (dipHeight κ F.s₀)) :=
    (F.isBand F.μ).isSmoothEmbedding_graph hs hp hb1
  have pdip : ∀ v : ℝ × ℝ, |v.1| + |v.2| ≤ 1 / 2 → IsPreconnected
      (circleSet (waveFamily F v (graphCircle (F.band F.μ) (dipHeight κ F.s₀))))ᶜ :=
    fun v hv => isPreconnected_waveFamily_graph hv hp fun s => (hb s).trans (by norm_num)
  have pcore : IsPreconnected (circleSet (waveFamily F 0 (F.core F.μ)))ᶜ := by
    rw [waveFamily_core]
    exact F.core_isPreconnected
  exact {
    first := {
      small := sδ
      small' := s0
      ne := by simp
      smooth := D.second.curve.isSmoothEmbedding
      smooth' := ecore
      misses := D.second.missesTunnels
      misses' := mcore
      crosses := fun u w he => D.im_graph_ne_zero contDiff_const (fun _ => rfl) hc1
        (fun _ => Or.inl (by norm_num)) u w he
      preconnected := hδ
      preconnected' := pcore }
    second := {
      small := s0
      small' := sdip
      ne := by simp [dipWave, Prod.ext_iff]
      smooth := ecore
      smooth' := edip
      misses := mcore
      misses' := missesTunnels_graphCircle hb1
      crosses := fun u w he => im_graph_graph_ne_zero F.μ contDiff_const hs (fun _ => rfl) hp hc1
        hb1 (fun s e => by
          rw [deriv_const]
          exact ((dipHeight_facts hκ F.s₀ s).2 e.symm).symm) u w he
      preconnected := pcore
      preconnected' := pdip _ (sdip.trans (by norm_num)) }
    third := {
      small := sδ
      small' := sdip
      ne := by simp [dipWave]
      smooth := D.second.curve.isSmoothEmbedding
      smooth' := edip
      misses := D.second.missesTunnels
      misses' := missesTunnels_graphCircle hb1
      crosses := fun u w he => D.im_graph_ne_zero hs hp hb1 hclear u w he
      preconnected := hδ
      preconnected' := pdip _ (sdip.trans (by norm_num)) }
    det := by simp [dipWave]
    connected := pdip 0 (by simp) }

variable [Nonempty S] [PreconnectedSpace S]

/-- **The products of the first step.**  The top of the cores and the new family is one tuple, and
at points of the band of the meridian out of the lens and the rectangle of the region its product
with the corner of a strand is the corner of that strand. -/
theorem exists_firstProduct (hb8 : b + ε * q ≤ F.s₀ + 1 / 8) :
    ∃ (θ : Gen F.core (dipFamily F κ)) (Z : ℝ), Z ∈ Ioo (8 / 5 : ℝ) 2 ∧ dippedHeight κ Z = 0 ∧
      θ.1 = moveTuple F 0 dipWave (F.band F.μ (F.s₀ + π + Z, 0)) ∧
      ∀ j : ℤ, ∃ (x : Gen (fractionalFamily F δ) F.core)
        (z₀ : Gen (fractionalFamily F δ) (dipFamily F κ))
        (R : MoveRegions (fractionalFamily F δ) F.core (dipFamily F κ)),
        x.1 = moveTuple F (1 / 4, 0) 0
          (F.band F.μ (F.s₀ + π + strandOffset q ε (b + c) F.s₀ j, 0)) ∧
        z₀.1 = moveTuple F (1 / 4, 0) dipWave
          (F.band F.μ (F.s₀ + π + strandOffset q ε (b + c) F.s₀ j,
            dipHeight κ F.s₀ (F.s₀ + π + strandOffset q ε (b + c) F.s₀ j))) ∧
        R.IsReference x θ z₀ ∧
        ∀ (N m' : ℕ) (w : Fin 3 → S),
          (∃ s r, |r| < 1 / 2 ∧ w 0 = F.band F.μ (s, r) ∧
            r ∉ uIcc 0 (dipHeight κ F.s₀ s) ∧ w 0 ∉ circleSet (fractionalFamily F δ)) →
          (∀ i, w i ∉ F.band F.μ '' {p | p.1 - (F.s₀ + π) ∈ Icc (-1) 2 ∧ |p.2| ≤ 1 / 8}) →
          (∀ i, i ≠ 0 →
            w i ∈ tripleOutside F (fractionalFamily F δ) F.core (dipFamily F κ)) →
          (∀ k, w 0 ∉ R.K k) ∧
          ∀ (L : ℂ → ∀ p : SymmetricProductSpace S (t + 1),
            TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) p),
          (∀ z (s : Triangle (fractionalFamily F δ) F.core (dipFamily F κ) L x θ z) (p : S),
            p ∉ circleSet (fractionalFamily F δ) ∪ circleSet F.core ∪ circleSet (dipFamily F κ) →
              ∀ k, IsTriangleMultiplicity p s.1.1 k → 0 ≤ k) →
          Odd (Nat.card {s : Triangle (fractionalFamily F δ) F.core (dipFamily F κ) L x θ z₀ //
            ∀ p ∈ R.testSet, IsTriangleMultiplicity p s.1.1 0}) →
          ∀ z [Decidable (z = z₀)], triangleSum (twistedValue N m') (fractionalFamily F δ) F.core
            (dipFamily F κ) w L x θ z = if z = z₀ then 1 else 0 := by
  classical
  have hπ := Real.pi_gt_three
  have hπ' := Real.pi_lt_four
  have htri := D.isMoveTriple_first hκ hκ' hclear
  have hA : fractionalFamily F δ = waveFamily F (1 / 4, 0) δ := (waveFamily_translate δ).symm
  have hB : F.core = waveFamily F 0 (F.core F.μ) := waveFamily_core.symm
  have hcore : F.core F.μ = graphCircle (F.band F.μ) (fun _ => (0 : ℝ)) := rfl
  obtain ⟨⟨hs, hp⟩, -⟩ := moveHeight_spec κ 0 F.s₀
  have hb : ∀ s, |dipHeight κ F.s₀ s| < 1 / 2 := fun s =>
    (moveHeight_mem hκ le_rfl (by linarith) F.s₀ s).1
  have hb1 : ∀ s, |dipHeight κ F.s₀ s| < 1 := fun s => (hb s).trans (by norm_num)
  have hc1 : ∀ s : ℝ, |(fun _ : ℝ => (0 : ℝ)) s| < 1 := fun _ => by norm_num
  obtain ⟨Z₁, hZ₁, hX⟩ := exists_isTwoCrossing_dippedHeight hκ
  have hmC : MissesTunnels F (graphCircle (F.band F.μ) (dipHeight κ F.s₀)) := htri.second.misses'
  -- the regions and their vertices
  have key : ∀ j : ℤ, ∃ R : MoveRegions (fractionalFamily F δ) F.core (dipFamily F κ),
      (∀ k, k ≠ F.μ → R.K k ⊆ F.band k '' {p | |p.2| ≤ 1 / 4 ∧
        p.2 ∈ uIcc (wave (1 / 4, 0) p.1) (wave 0 p.1) ∧
        p.2 ∈ uIcc (wave 0 p.1) (wave dipWave p.1)}) ∧
      R.K F.μ ⊆ F.band F.μ '' {p | p.1 - (F.s₀ + π) ∈ Icc (-1) 2 ∧ |p.2| ≤ 1 / 8} ∧
      (∀ k, k ≠ F.μ → R.Ψ k Complex.I = topPoint F.band (1 / 4, 0) dipWave k) ∧
      (SymmetricProductSpace.mk fun k => R.Ψ k (-Complex.I)) = moveTuple F (1 / 4, 0) 0
        (F.band F.μ (F.s₀ + π + strandOffset q ε (b + c) F.s₀ j, 0)) ∧
      (SymmetricProductSpace.mk fun k => R.Ψ k (-1)) =
        moveTuple F 0 dipWave (F.band F.μ (F.s₀ + π + Z₁, 0)) ∧
      (SymmetricProductSpace.mk fun k => R.Ψ k Complex.I) = moveTuple F (1 / 4, 0) dipWave
        (F.band F.μ (F.s₀ + π + strandOffset q ε (b + c) F.s₀ j,
          dipHeight κ F.s₀ (F.s₀ + π + strandOffset q ε (b + c) F.s₀ j))) := by
    intro j
    obtain ⟨K₀, E₀, Φ₀, Ψ₀, φ₀, Z, hZ, hZ0, hreg, hK₀, hm, h1, hI⟩ :=
      D.exists_dipRegion hb8 hκ hκ' j
    obtain rfl : Z = Z₁ := by
      obtain ⟨k, hk⟩ := (hX.eq_zero_iff Z).1 hZ0
      have hk0 : k = 0 := by
        by_contra h
        have h' : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs h
        rcases le_abs.1 h' with h' | h' <;> rcases hk with hk | hk <;>
          nlinarith [hZ.1, hZ.2, hZ₁.1, hZ₁.2]
      simp only [hk0, Int.cast_zero, zero_mul, add_zero] at hk
      exact hk.resolve_right fun e => by linarith [hZ.2, hZ₁.2]
    obtain ⟨R, hR, hΨ, hRk⟩ := D.exists_moveRegions (vb := 0) (vc := dipWave) (by norm_num)
      (by norm_num [dipWave]) (by norm_num) (by norm_num [dipWave]) (by simp [dipWave])
      htri.first.misses' hmC hreg fun k hk p hp hmem => by
        obtain ⟨r, ⟨-, hr⟩, e⟩ := hK₀ hmem
        exact hk (F.band_disjoint k F.μ p r (hp.trans_lt (by norm_num)) (hr.trans_lt (by norm_num))
          e.symm)
    have hcast : waveFamily F 0 (F.core F.μ) = F.core := waveFamily_core
    revert R
    rw [hcast]
    intro R hR hΨ hRk
    refine ⟨R, fun k hk => (hRk k hk).1, hR ▸ hK₀, fun k hk => (hRk k hk).2.2.2, ?_, ?_, ?_⟩ <;>
      refine congrArg SymmetricProductSpace.mk (funext fun k => ?_) <;>
      rcases eq_or_ne k F.μ with rfl | hk
    · rw [hΨ, update_self, hm]
    · rw [update_of_ne hk, (hRk k hk).2.1]
    · rw [hΨ, update_self, h1]
    · rw [update_of_ne hk, (hRk k hk).2.2.1]
    · rw [hΨ, update_self, hI]
    · rw [update_of_ne hk, (hRk k hk).2.2.2]
  have hAf := hA ▸ htri.first.isCurveFamily
  have hBf : IsCurveFamily F.core := waveFamily_core (F := F) ▸ htri.first.isCurveFamily'
  have hBC : Crosses F.core (dipFamily F κ) :=
    waveFamily_core (F := F) ▸ htri.second.crosses_families
  have hCf : IsCurveFamily (dipFamily F κ) := htri.second.isCurveFamily'
  obtain ⟨R₀, -, -, -, -, hy₀, -⟩ := key 0
  obtain ⟨-, θ, -, -, -, -, eθ, -⟩ := R₀.exists_reference hAf hBf hCf
  refine ⟨θ, Z₁, hZ₁, hX.eq_zero_left, eθ.trans hy₀, fun j => ?_⟩
  obtain ⟨R, hband, hμ, hI, hx₁, hy₁, hz₁⟩ := key j
  obtain ⟨x, -, z₀, -, -, ex, -, ez, -⟩ := R.exists_reference hAf hBf hCf
  have hT : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have hcl : ∀ {f : Fin (t + 1) → Circle → S}, IsCurveFamily f → IsClosed (circleSet f) :=
    fun hf => isClosed_iUnion_of_finite fun i => (isCompact_range (hf.continuous i)).isClosed
  have hKband : ∀ k, k ≠ F.μ → R.K k ⊆ F.band k '' {p | |p.2| ≤ 1 / 4} := fun k hk =>
    (hband k hk).trans (image_mono fun _ h => h.1)
  have hbeside : ∀ s r, 1 / 4 < |r| → |r| < 1 / 2 → F.band F.μ (s, r) ∉ ⋃ k, R.K k :=
    MoveRegions.notMem_beside (F.isBand F.μ) hKband
      (hμ.trans (image_mono fun _ h => h.2.trans (by norm_num)))
      fun p hp k hk u hu e => hk (F.band_disjoint k F.μ u p (hu.trans_lt (by norm_num))
        (hp.trans (by norm_num)) e)
  have hexit : ∀ {f : Fin (t + 1) → Circle → S} {h : ℝ → ℝ}, IsCurveFamily f →
      (∀ s r, |r| ≤ 1 / 4 → F.band F.μ (s, r) ∈ circleSet f → r = h s) →
      ∀ p ∈ R.K F.μ, p ∉ circleSet (fractionalFamily F δ) ∪ circleSet f →
      ¬ connectedComponentIn (circleSet (fractionalFamily F δ) ∪ circleSet f)ᶜ p ⊆
        ⋃ k, R.K k := fun hf hgraph p hp' hp'' => by
    obtain ⟨⟨s, r⟩, ⟨-, hr'⟩, rfl⟩ := hμ hp'
    have hr : |r| ≤ 1 / 4 := hr'.trans (by norm_num)
    exact not_subset_of_vertical (F.isBand F.μ).contMDiff.continuous (hcl hAf) (hcl hf)
      (fun s r r' hr hr' => D.band_mem_translates hr hr') hgraph hbeside hr
      (fun e => hp'' (Or.inl e)) fun e => hp'' (Or.inr e)
  have hμtun : ∀ k, k ≠ F.μ → ∀ p : ℝ × ℝ, |p.2| ≤ 1 / 2 → F.band k p ∉ R.K F.μ :=
    fun k hk p hp h => by
      obtain ⟨u, hu, e⟩ := hμ h
      exact hk (F.band_disjoint k F.μ p u (hp.trans_lt (by norm_num))
        (hu.2.trans_lt (by norm_num)) e.symm)
  have href : R.IsReference x θ z₀ :=
    R.isReference_of_exits hA hB rfl hAf hBf hCf (by norm_num) (by norm_num)
      (by norm_num [dipWave]) (by norm_num [dipWave]) D.second.missesTunnels htri.first.misses' hmC
      hband hμtun
      (hexit (h := fun _ => 0) hBf fun s r hr hm => eq_height_of_mem_waveFamily (v := (0 : ℝ × ℝ))
        (by norm_num) (fun _ => rfl) hc1 (hr.trans_lt (by norm_num)) (by
          rw [← hcore, waveFamily_core]
          exact hm))
      (hexit hCf fun s r hr hm => eq_height_of_mem_waveFamily (by norm_num [dipWave]) hp hb1
        (hr.trans_lt (by norm_num)) hm) ex (eθ.trans (hy₀.trans hy₁.symm)) ez
  refine ⟨x, z₀, R, ex.trans hx₁, ez.trans hz₁, href, fun N m' w hw hrect hw' => ?_⟩
  -- the discs from the third top are flat
  have hflat : HasFlatDiscs F (fractionalFamily F δ) (dipFamily F κ) z₀ := by
    refine D.second.hasFlatDiscs D.isMiddleCluster hCf (θ₁ := 1 / 8) (by norm_num) (fun r hr => ?_)
      hp (fun u hu => ?_) z₀
    · have := eq_height_of_mem_waveFamily (by norm_num [dipWave]) hp hb1 (by norm_num) hr
      linarith [(dipHeight_facts hκ F.s₀ r).1]
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hu
      rcases eq_or_ne i F.μ with rfl | hiμ
      swap
      · obtain ⟨v, hv⟩ := hi
        obtain ⟨x', rfl⟩ := Circle.exp_surjective v
        rw [dipFamily, waveFamily_exp _ _ hiμ] at hv
        exact absurd hv (D.second.missesTunnels i hiμ _
          ((abs_wave_le _ x').trans (by norm_num [dipWave])) _)
      rw [dipFamily, waveFamily_self, range_graphCircle ((F.isBand F.μ).periodic_graph hp)] at hi
      obtain ⟨s, hs'⟩ := hi
      simp only at hs'
      have hθ : |dipHeight κ F.s₀ s| ≤ 1 / 4 := (hclear s).resolve_right fun hn =>
        hn (hs' ▸ mem_iUnion.2 ⟨F.μ, Circle.exp u, by rw [fractionalFamily_self]⟩)
      obtain ⟨i, hi⟩ := (D.second.curve.band_mem_middle_iff D.second.strands D.second.frame
        D.second.injective (hθ.trans (by norm_num))).1 ⟨Circle.exp u, hs'.symm⟩
      refine ⟨i, dipHeight κ F.s₀ s, ⟨(abs_le.1 hθ).1, (dipHeight_facts hκ F.s₀ s).1.trans
        (by norm_num)⟩, D.second.curve.isSmoothEmbedding.isEmbedding.injective ?_, by rw [← hi]⟩
      rw [D.second.apply_strandParam i (hθ.trans (by norm_num)), ← hi, hs']
  -- points out of the tunnels and the region
  have hpt : ∀ {s r : ℝ}, |r| < 1 → r ≠ 0 → r ≠ dipHeight κ F.s₀ s →
      F.band F.μ (s, r) ∉ circleSet (fractionalFamily F δ) →
      F.band F.μ (s, r) ∉ F.band F.μ '' {p | p.1 - (F.s₀ + π) ∈ Icc (-1) 2 ∧ |p.2| ≤ 1 / 8} →
      F.band F.μ (s, r) ∈ tripleOutside F (fractionalFamily F δ) F.core (dipFamily F κ) ∧
        F.band F.μ (s, r) ∉ R.K F.μ := by
    intro s r hr h0 h1 hA' hK'
    refine ⟨?_, fun hm => ?_⟩
    · have := band_mem_tripleOutside (A := fractionalFamily F δ) (F := F) (vb := 0) (vc := dipWave)
        (f := fun _ => 0) (by norm_num) (by norm_num [dipWave]) (fun _ => rfl) hp hc1 hb1 hr h0 h1
        hA'
      rwa [← hcore, waveFamily_core] at this
    · exact hK' (hμ hm)
  have hnot : ∀ {s r : ℝ}, |r| < 1 →
      (∀ k : ℤ, s - (F.s₀ + π) + k * (2 * π) ∉ Icc (-1) (2 : ℝ)) →
      F.band F.μ (s, r) ∉ F.band F.μ '' {p | p.1 - (F.s₀ + π) ∈ Icc (-1) 2 ∧ |p.2| ≤ 1 / 8} := by
    rintro s r hr hK' ⟨u, ⟨hu, hu'⟩, e⟩
    obtain ⟨-, k, hk⟩ := (F.isBand F.μ).injective u (s, r) (hu'.trans_lt (by norm_num)) hr e
    simp only at hk
    exact hK' k (by
      rw [show s - (F.s₀ + π) + k * (2 * π) = u.1 - (F.s₀ + π) by linarith]
      exact hu)
  set u₁ := F.s₀ + π + (3 - Z₁ / 2) with hu₁
  set u₂ := F.s₀ + π + (2 * π - 2) with hu₂
  have hd₁ : 0 < dipHeight κ F.s₀ u₁ := by
    rw [dipHeight, hu₁, add_sub_cancel_left]
    exact hX.pos _ ⟨by linarith [hZ₁.2], by linarith [hZ₁.2]⟩
  have hd₂ : dipHeight κ F.s₀ u₂ < 0 := by
    rw [dipHeight, hu₂, add_sub_cancel_left]
    exact hX.neg _ ⟨by linarith [hZ₁.1], by linarith [hZ₁.1]⟩
  have hclu : b + ε * q - F.s₀ ≤ 1 / 8 := by linarith
  have hIcc : ∀ u : ℝ, 2 < u → u < 2 * π - 1 → ∀ k : ℤ, u + k * (2 * π) ∉ Icc (-1) (2 : ℝ) :=
    fun u h h' k hk => by
      rcases lt_trichotomy k 0 with hk0 | rfl | hk0
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
        nlinarith [hk.1]
      · simp at hk
        linarith [hk.2]
      · have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
        nlinarith [hk.2]
  have hlens : ∀ u : ℝ, 2 < u → u < 2 * π - 1 → dipHeight κ F.s₀ (F.s₀ + π + u) ≠ 0 →
      |dipHeight κ F.s₀ (F.s₀ + π + u)| ≤ 1 / 2 →
      F.band F.μ (F.s₀ + π + u, (0 + dipHeight κ F.s₀ (F.s₀ + π + u)) / 2) ∈
          tripleOutside F (fractionalFamily F δ) F.core (dipFamily F κ) ∧
        F.band F.μ (F.s₀ + π + u, (0 + dipHeight κ F.s₀ (F.s₀ + π + u)) / 2) ∉ R.K F.μ := by
    intro u h h' hne hle
    have hr : |(0 + dipHeight κ F.s₀ (F.s₀ + π + u)) / 2| ≤ 1 / 4 := by
      rw [zero_add, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      linarith
    refine hpt (hr.trans_lt (by norm_num)) (fun e => hne (by linarith)) (fun e => hne (by linarith))
      (D.notMem_translates hr fun k => ?_) (hnot (hr.trans_lt (by norm_num)) fun k => ?_) <;>
      rw [add_sub_cancel_left]
    · exact add_int_mul_notMem_Ioo (by linarith) (by linarith) (Or.inr (by linarith)) k
    · exact hIcc u h h' k
  have hw₀ : w 0 ∈ tripleOutside F (fractionalFamily F δ) F.core (dipFamily F κ) ∧
      w 0 ∉ R.K F.μ := by
    obtain ⟨s, r, hr, e, hr', hA'⟩ := hw
    rw [e] at hA' ⊢
    exact hpt (hr.trans (by norm_num)) (fun h => hr' (h ▸ left_mem_uIcc))
      (fun h => hr' (h ▸ right_mem_uIcc)) hA' (e ▸ hrect 0)
  have hwin : ∀ i, w i ∈ tripleOutside F (fractionalFamily F δ) F.core (dipFamily F κ) ∧
      w i ∉ R.K F.μ := fun i => by
    rcases eq_or_ne i 0 with rfl | hi
    exacts [hw₀, ⟨hw' i hi, fun h => hrect i (hμ h)⟩]
  refine ⟨fun k => ?_, fun L hnn hodd z _ => ?_⟩
  · rcases eq_or_ne k F.μ with rfl | hk
    · exact hw₀.2
    · obtain ⟨s, r, hr, e, -⟩ := hw
      exact e ▸ MoveRegions.notMem_tunnel hKband (hr.trans (by norm_num)) hk
  have hX' := isTwoCrossing_comp_sub hX (F.s₀ + π)
  have hP : HasMeridianClasses F F.core (dipFamily F κ) (w 0)
      {F.band F.μ (u₁, (0 + dipHeight κ F.s₀ u₁) / 2),
        F.band F.μ (u₂, (0 + dipHeight κ F.s₀ u₂) / 2)} θ := by
    refine hasMeridianClasses_of_graphs (f := fun _ => 0) (g := dipHeight κ F.s₀)
      (a := Z₁ + (F.s₀ + π)) (b := 4 - Z₁ + (F.s₀ + π)) hBf hCf
      hBC hcore (waveFamily_self _ _) ?_ contDiff_const hs
      (fun _ => rfl) hp (fun _ => by norm_num) hb (by
        simp only [sub_zero]
        exact hX') hd₁ hd₂ (fun hm => (hwin 0).1.1 (hm.elim (fun h => Or.inl (Or.inr h)) Or.inr))
      ?_ θ
    · intro k hk p hp'
      rw [hB]
      exact fun h => h.elim (band_notMem_wave (by norm_num) _ hk hp')
        (band_notMem_wave (by norm_num [dipWave]) _ hk hp')
    · intro s r hr e hmem
      obtain ⟨s₁, r₀, hr₀, e₀, hout, -⟩ := hw
      obtain ⟨h2, k, hk⟩ := (F.isBand F.μ).injective (s, r) (s₁, r₀) (hr.trans (by norm_num))
        (hr₀.trans (by norm_num)) (e.trans e₀)
      simp only at h2 hk
      rw [h2, show s = s₁ + k * (2 * π) by linarith, hp.int_mul k] at hmem
      exact hout hmem
  refine R.triangleSum_eq htri hA hB rfl hband hμtun hI ex (eθ.trans (hy₀.trans hy₁.symm))
    ez hflat hwin (fun p h => ?_) hP hnn hodd z
  rcases h with rfl | rfl
  · exact hlens _ (by linarith [hZ₁.2]) (by linarith [hZ₁.1]) hd₁.ne' (hb _).le
  · exact hlens _ (by linarith) (by linarith) hd₂.ne (hb _).le

end IsTwistedSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
