/-
The second step of the move of the basepoint: from the dipped curve to the pushed lower curve.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductFirst

/-!
# The second step

The second new family has another small wave over every tunnel and, at the meridian, the lower
graph carried by a diffeomorphism that is the identity near the tunnels, on the translates, on the
dipped curve and on a line between the lower curve and the meridian.  In the image of the band of
the meridian it is a graph again, and it crosses the dipped curve twice there.  So the product of
the corner of a strand of the first step with the top crossing of the two new families is the
corner of the same strand, at points of the radius of the longitude that the diffeomorphism fixes
and that lie off the lens.

## Main definitions

* `KnotFloer.SurgeryFormula.lowWave`, `pushedFamily`: the second new family.

## Main results

* `KnotFloer.SurgeryFormula.waveFamily_comp`: a family carried along.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.isMoveTriple_second`: the three pairs.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.exists_secondProduct`: the products.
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

/-- The wave of the second new family. -/
def lowWave : ℝ × ℝ :=
  (0, 1 / 16)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ}

/-- *The second new family*: small waves at the tunnels and at the meridian the lower graph
carried by `e`. -/
def pushedFamily (F : WindingFrame S (t + 1)) (κ ν : ℝ) (e : S → S) : Fin (t + 1) → Circle → S :=
  waveFamily F lowWave (e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀))

variable {F : WindingFrame S (t + 1)}

/-- A map that fixes the middle halves of the tunnels carries a family of waves to the family of
the carried curve. -/
theorem waveFamily_comp {e : S → S} (hfix : ∀ p ∈ halfBands F, e p = p) {v : ℝ × ℝ}
    (hv : |v.1| + |v.2| ≤ 1 / 2) (γ : Circle → S) :
    waveFamily F v (e ∘ γ) = fun i => e ∘ waveFamily F v γ i := by
  funext i
  rcases eq_or_ne i F.μ with rfl | hi
  · rw [waveFamily_self, waveFamily_self]
  · funext u
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    rw [comp_apply, waveFamily_exp _ _ hi, waveFamily_exp _ _ hi,
      hfix _ (band_mem_halfBands hi ((abs_wave_le v s).trans hv))]

/-- **A fixed curve is transverse to a carried one** if it is to the curve itself. -/
theorem im_comp_ne_zero_of_fixed (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) {γ γ' : Circle → S}
    (hγ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ)
    (hγ' : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ') (hfix : ∀ u, e (γ u) = γ u)
    (hx : ∀ u w, γ u = γ' w → ((starRingEnd ℂ) (velocity γ u) * velocity γ' w).im ≠ 0)
    (u w : Circle) (he : γ u = (e ∘ γ') w) :
    ((starRingEnd ℂ) (velocity γ u) * velocity (e ∘ γ') w).im ≠ 0 := by
  have he' : γ u = γ' w := e.injective ((hfix u).trans he)
  have hc : ⇑e ∘ γ = γ := funext hfix
  have hv := MOV.velocity_comp hγ.contMDiff e.contMDiff u
  rw [hc] at hv
  rw [hv, MOV.velocity_comp hγ'.contMDiff e.contMDiff w, ← he']
  exact (MOV.im_conj_mul_apply (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (γ u) : ℂ →L[ℝ] ℂ)
    (velocity γ u) (velocity γ' w)).trans_ne
      (mul_ne_zero (MOV.det_mfderiv_ne_zero e _) (hx u w he'))

/-- **A point out of three families and the tunnels, carried along.** -/
theorem apply_mem_tripleOutside (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S)
    {A B C : Fin (t + 1) → Circle → S} (hA : ∀ p ∈ circleSet A, e p = p)
    (hB : ∀ p ∈ circleSet B, e p = p) (hband : ∀ p ∈ halfBands F, e p = p) {p : S}
    (h : p ∈ tripleOutside F A B C) : e p ∈ tripleOutside F A B fun i => e ∘ C i := by
  obtain ⟨hoff, htun⟩ := h
  refine ⟨?_, fun j hj q hq he => ?_⟩
  · rintro ((hm | hm) | hm)
    · exact hoff (Or.inl (Or.inl (e.injective (hA _ hm) ▸ hm)))
    · exact hoff (Or.inl (Or.inr (e.injective (hB _ hm) ▸ hm)))
    · rw [HS.circleSet_diffeomorph_comp] at hm
      exact hoff (Or.inr ((Injective.mem_set_image e.injective).1 hm))
  · have hmem : tunnelBand F j q ∈ halfBands F := band_mem_halfBands hj (by
      rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      linarith)
    exact htun j hj q hq (e.injective ((hband _ hmem).trans he))

variable [RiemannSurface S] {κ ν : ℝ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y]
  {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K} {φT : Fin t → E3 → Y} {ι : S → Y} {a₀ δ₀ : ℝ}
  {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ : ℝ} {γ δ : Circle → S}

namespace IsTwistedSystem

variable (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ) (hκ : 0 ≤ κ) (hν : 0 < ν)
  (hκν : κ + ν < 1 / 16)
  (hclear : ∀ s, |dipHeight κ F.s₀ s| ≤ 1 / 4 ∨
    F.band F.μ (s, dipHeight κ F.s₀ s) ∉ circleSet (fractionalFamily F δ))
  (hclear' : ∀ s, |lowHeight κ ν F.s₀ s| ≤ 1 / 4 ∨
    F.band F.μ (s, lowHeight κ ν F.s₀ s) ∉ circleSet (fractionalFamily F δ))
  (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S)
  (hfix : ∀ p ∈ circleSet (fractionalFamily F δ) ∪
    range (graphCircle (F.band F.μ) (dipHeight κ F.s₀)) ∪ halfBands F ∪
    range (graphCircle (F.band F.μ) fun _ => -(1 / 16)), e p = p)

include D hκ hν hκν hclear hclear' hfix

/-- **The three pairs of the second step.** -/
theorem isMoveTriple_second :
    IsMoveTriple F (1 / 4, 0) dipWave lowWave δ (graphCircle (F.band F.μ) (dipHeight κ F.s₀))
      (e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)) := by
  obtain ⟨⟨hfs, hfp⟩, hgs, hgp⟩ := moveHeight_spec κ ν F.s₀
  have hm := fun s => moveHeight_mem hκ hν.le (hκν.trans (by norm_num)) F.s₀ s
  have hfb : ∀ s, |dipHeight κ F.s₀ s| < 1 := fun s => (hm s).1.trans (by norm_num)
  have hgb : ∀ s, |lowHeight κ ν F.s₀ s| < 1 := fun s => (hm s).2.1.trans (by norm_num)
  have hband : ∀ p ∈ halfBands F, e p = p := fun p hp => hfix p (Or.inl (Or.inr hp))
  have hδ := D.second.preconnected
  rw [← waveFamily_translate] at hδ
  have sdip : |dipWave.1| + |dipWave.2| ≤ 1 / 4 := by norm_num [dipWave]
  have slow : |lowWave.1| + |lowWave.2| ≤ 1 / 4 := by norm_num [lowWave]
  have sδ : |((1 / 4 : ℝ), (0 : ℝ)).1| + |((1 / 4 : ℝ), (0 : ℝ)).2| ≤ 1 / 4 := by norm_num
  have edip : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞
      (graphCircle (F.band F.μ) (dipHeight κ F.s₀)) :=
    (F.isBand F.μ).isSmoothEmbedding_graph hfs hfp hfb
  have elow : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞
      (graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)) :=
    (F.isBand F.μ).isSmoothEmbedding_graph hgs hgp hgb
  have mlow : MissesTunnels F (e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)) :=
    fun j hj p hp u he => missesTunnels_graphCircle hgb j hj p hp u
      (e.injective ((hband _ (band_mem_halfBands hj hp)).trans he))
  have pdip : IsPreconnected
      (circleSet (waveFamily F dipWave (graphCircle (F.band F.μ) (dipHeight κ F.s₀))))ᶜ :=
    isPreconnected_waveFamily_graph (sdip.trans (by norm_num)) hfp
      fun s => (hm s).1.trans (by norm_num)
  have plow : ∀ v : ℝ × ℝ, |v.1| + |v.2| ≤ 1 / 2 → IsPreconnected
      (circleSet (waveFamily F v (e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀))))ᶜ :=
    fun v hv => by
      rw [waveFamily_comp hband hv, HS.circleSet_diffeomorph_comp,
        ← image_compl_eq (f := ⇑e) e.bijective]
      exact (isPreconnected_waveFamily_graph hv hgp fun s => (hm s).2.1.trans (by norm_num)).image
        _ e.continuous.continuousOn
  exact {
    first := {
      small := sδ
      small' := sdip
      ne := by simp [dipWave]
      smooth := D.second.curve.isSmoothEmbedding
      smooth' := edip
      misses := D.second.missesTunnels
      misses' := missesTunnels_graphCircle hfb
      crosses := fun u w he => D.im_graph_ne_zero hfs hfp hfb hclear u w he
      preconnected := hδ
      preconnected' := pdip }
    second := {
      small := sdip
      small' := slow
      ne := by simp [dipWave, lowWave]
      smooth := edip
      smooth' := elow.diffeomorph_comp e
      misses := missesTunnels_graphCircle hfb
      misses' := mlow
      crosses := im_comp_ne_zero_of_fixed e edip elow
        (fun u => hfix _ (Or.inl (Or.inl (Or.inr (mem_range_self u)))))
        fun u w he => im_graph_graph_ne_zero F.μ hfs hgs hfp hgp hfb hgb (fun s h => by
          refine fun h' => loweredHeight_eq_dippedHeight (κ := κ) hν (u := s - (F.s₀ + π)) h.symm ?_
          rw [← (deriv_moveHeight κ ν F.s₀ s).2, h', sub_self]) u w he
      preconnected := pdip
      preconnected' := plow _ (slow.trans (by norm_num)) }
    third := {
      small := sδ
      small' := slow
      ne := by simp [lowWave]
      smooth := D.second.curve.isSmoothEmbedding
      smooth' := elow.diffeomorph_comp e
      misses := D.second.missesTunnels
      misses' := mlow
      crosses := im_comp_ne_zero_of_fixed e D.second.curve.isSmoothEmbedding elow
        (fun u => hfix _ (Or.inl (Or.inl (Or.inl (mem_iUnion.2
          ⟨F.μ, u, congrFun (fractionalFamily_self δ) u⟩)))))
        fun u w he => D.im_graph_ne_zero hgs hgp hgb hclear' u w he
      preconnected := hδ
      preconnected' := plow _ (slow.trans (by norm_num)) }
    det := by norm_num [dipWave, lowWave]
    connected := plow 0 (by simp) }

variable [Nonempty S] [PreconnectedSpace S]

set_option maxHeartbeats 1000000 in
/-- **The products of the second step.**  The top of the two new families is one tuple, and at
fixed points of the band of the meridian out of the lens and the rectangle of the region its
product with the corner of a strand of the first step is the corner of that strand. -/
theorem exists_secondProduct
    (hdet : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e p : ℂ →L[ℝ] ℂ).det)
    (hb8 : b + ε * q ≤ F.s₀ + 1 / 8) :
    ∃ (θ : Gen (dipFamily F κ) (pushedFamily F κ ν e)) (Z : ℝ), Z ∈ Ioo (1 / 2 : ℝ) (3 / 4) ∧
      loweredHeight κ ν Z = dippedHeight κ Z ∧
      θ.1 = moveTuple F dipWave lowWave (F.band F.μ (F.s₀ + π + Z, -(1 / 8))) ∧
      ∀ j : ℤ, ∃ (x : Gen (fractionalFamily F δ) (dipFamily F κ))
        (z₀ : Gen (fractionalFamily F δ) (pushedFamily F κ ν e))
        (R : MoveRegions (fractionalFamily F δ) (dipFamily F κ) (pushedFamily F κ ν e)),
        x.1 = moveTuple F (1 / 4, 0) dipWave
          (F.band F.μ (F.s₀ + π + strandOffset q ε (b + c) F.s₀ j,
            dipHeight κ F.s₀ (F.s₀ + π + strandOffset q ε (b + c) F.s₀ j))) ∧
        z₀.1 = moveTuple F (1 / 4, 0) lowWave
          (F.band F.μ (F.s₀ + π + strandOffset q ε (b + c) F.s₀ j,
            lowHeight κ ν F.s₀ (F.s₀ + π + strandOffset q ε (b + c) F.s₀ j))) ∧
        R.IsReference x θ z₀ ∧
        ∀ (N m' : ℕ) (w : Fin 3 → S),
          (∃ s r, |r| < 1 / 2 ∧ w 0 = F.band F.μ (s, r) ∧
            r ∉ uIcc (dipHeight κ F.s₀ s) (lowHeight κ ν F.s₀ s) ∧
            w 0 ∉ circleSet (fractionalFamily F δ)) →
          (∀ i, e (w i) = w i ∧ w i ∉ F.band F.μ '' {p | p.1 - (F.s₀ + π) ∈ Icc (-1) (3 / 4) ∧
            |p.2 + 1 / 8| ≤ ν}) →
          (∀ i, i ≠ 0 →
            w i ∈ tripleOutside F (fractionalFamily F δ) (dipFamily F κ)
              (pushedFamily F κ ν e)) →
          (∀ k, w 0 ∉ R.K k) ∧
          ∀ (L : ℂ → ∀ p : SymmetricProductSpace S (t + 1),
            TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) p),
          (∀ z (s : Triangle (fractionalFamily F δ) (dipFamily F κ) (pushedFamily F κ ν e) L x θ z)
            (p : S), p ∉ circleSet (fractionalFamily F δ) ∪ circleSet (dipFamily F κ) ∪
              circleSet (pushedFamily F κ ν e) →
              ∀ k, IsTriangleMultiplicity p s.1.1 k → 0 ≤ k) →
          Odd (Nat.card {s : Triangle (fractionalFamily F δ) (dipFamily F κ) (pushedFamily F κ ν e)
              L x θ z₀ //
            ∀ p ∈ R.testSet, IsTriangleMultiplicity p s.1.1 0}) →
          ∀ z [Decidable (z = z₀)], triangleSum (twistedValue N m') (fractionalFamily F δ)
            (dipFamily F κ) (pushedFamily F κ ν e) w L x θ z = if z = z₀ then 1 else 0 := by
  classical
  have hπ := Real.pi_gt_three
  have hπ' := Real.pi_lt_four
  have htri := D.isMoveTriple_second hκ hν hκν hclear hclear' e hfix
  have hA : fractionalFamily F δ = waveFamily F (1 / 4, 0) δ := (waveFamily_translate δ).symm
  obtain ⟨⟨hfs, hfp⟩, hgs, hgp⟩ := moveHeight_spec κ ν F.s₀
  have hm := fun s => moveHeight_mem hκ hν.le (hκν.trans (by norm_num)) F.s₀ s
  have hfb : ∀ s, |dipHeight κ F.s₀ s| < 1 := fun s => (hm s).1.trans (by norm_num)
  have hgb : ∀ s, |lowHeight κ ν F.s₀ s| < 1 := fun s => (hm s).2.1.trans (by norm_num)
  have hfixA : ∀ p ∈ circleSet (fractionalFamily F δ), e p = p :=
    fun p hp => hfix p (Or.inl (Or.inl (Or.inl hp)))
  have hband : ∀ p ∈ halfBands F, e p = p := fun p hp => hfix p (Or.inl (Or.inr hp))
  have hdip : ⇑e ∘ graphCircle (F.band F.μ) (dipHeight κ F.s₀) =
      graphCircle (F.band F.μ) (dipHeight κ F.s₀) :=
    funext fun u => hfix _ (Or.inl (Or.inl (Or.inr (mem_range_self u))))
  have sdip : |dipWave.1| + |dipWave.2| ≤ 1 / 2 := by norm_num [dipWave]
  have slow : |lowWave.1| + |lowWave.2| ≤ 1 / 2 := by norm_num [lowWave]
  have hBimg : dipFamily F κ = fun i => e ∘ dipFamily F κ i := by
    rw [dipFamily, ← waveFamily_comp hband sdip, hdip]
  have hCimg : pushedFamily F κ ν e = fun i =>
      e ∘ waveFamily F lowWave (graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)) i :=
    waveFamily_comp hband slow _
  have hfixB : ∀ p ∈ circleSet (dipFamily F κ), e p = p := by
    intro p hp
    obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hp
    exact (congrFun (congrFun hBimg i) u).symm
  -- points of the pushed family that are fixed
  have hback : ∀ p, e p = p → p ∈ circleSet (pushedFamily F κ ν e) →
      p ∈ circleSet (waveFamily F lowWave (graphCircle (F.band F.μ) (lowHeight κ ν F.s₀))) := by
    intro p hp h
    rw [hCimg, HS.circleSet_diffeomorph_comp, ← hp] at h
    exact (Injective.mem_set_image e.injective).1 h
  obtain ⟨Z₁, hZ₁, hX⟩ := exists_isTwoCrossing_loweredHeight κ hν
  -- the regions and their vertices
  have key : ∀ j : ℤ,
      ∃ R : MoveRegions (fractionalFamily F δ) (dipFamily F κ) (pushedFamily F κ ν e),
      (∀ k, k ≠ F.μ → R.K k ⊆ F.band k '' {p | |p.2| ≤ 1 / 4 ∧
        p.2 ∈ uIcc (wave (1 / 4, 0) p.1) (wave dipWave p.1) ∧
        p.2 ∈ uIcc (wave dipWave p.1) (wave lowWave p.1)}) ∧
      R.K F.μ ⊆ e '' (F.band F.μ '' {p | p.1 - (F.s₀ + π) ∈ Icc (-1) (3 / 4) ∧
        |p.2 + 1 / 8| ≤ ν}) ∧
      (∀ k, k ≠ F.μ → R.Ψ k Complex.I = topPoint F.band (1 / 4, 0) lowWave k) ∧
      (SymmetricProductSpace.mk fun k => R.Ψ k (-Complex.I)) = moveTuple F (1 / 4, 0) dipWave
        (F.band F.μ (F.s₀ + π + strandOffset q ε (b + c) F.s₀ j,
          dipHeight κ F.s₀ (F.s₀ + π + strandOffset q ε (b + c) F.s₀ j))) ∧
      (SymmetricProductSpace.mk fun k => R.Ψ k (-1)) =
        moveTuple F dipWave lowWave (F.band F.μ (F.s₀ + π + Z₁, -(1 / 8))) ∧
      (SymmetricProductSpace.mk fun k => R.Ψ k Complex.I) = moveTuple F (1 / 4, 0) lowWave
        (F.band F.μ (F.s₀ + π + strandOffset q ε (b + c) F.s₀ j,
          lowHeight κ ν F.s₀ (F.s₀ + π + strandOffset q ε (b + c) F.s₀ j))) := by
    intro j
    obtain ⟨K₀, E₀, Φ₀, Ψ₀, φ₀, Z, hZ, hZ0, hreg, hK₀, hm', h1, hI⟩ :=
      D.exists_lowRegion hb8 hκ hν hκν e hdet
        (fun p hp => hfix p (Or.inl (Or.inl hp))) j
    obtain rfl : Z = Z₁ := by
      obtain ⟨k, hk⟩ := (hX.eq_zero_iff Z).1 (sub_eq_zero.2 hZ0)
      have hk0 : k = 0 := by
        by_contra h
        have h' : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs h
        rcases le_abs.1 h' with h' | h' <;> rcases hk with hk | hk <;>
          nlinarith [hZ.1, hZ.2, hZ₁.1, hZ₁.2]
      simp only [hk0, Int.cast_zero, zero_mul, add_zero] at hk
      exact hk.resolve_right fun e => by linarith [hZ.2, hZ₁.2]
    obtain ⟨R, hR, hΨ, hRk⟩ := D.exists_moveRegions (vb := dipWave) (vc := lowWave)
      (by norm_num [dipWave]) (by norm_num [lowWave]) (by norm_num [dipWave])
      (by norm_num [lowWave]) (by norm_num [dipWave, lowWave]) htri.second.misses
      htri.second.misses' hreg fun k hk p hp hmem => by
        obtain ⟨x, ⟨r, ⟨-, hr⟩, rfl⟩, he⟩ := hK₀ hmem
        have he' := e.injective (he.trans (hband _ (band_mem_halfBands hk hp)).symm)
        refine hk (F.band_disjoint k F.μ p r (hp.trans_lt (by norm_num)) ?_ he'.symm)
        obtain ⟨h1, h2⟩ := abs_le.1 hr
        exact abs_lt.2 ⟨by linarith, by linarith⟩
    refine ⟨R, fun k hk => (hRk k hk).1, hR ▸ hK₀, fun k hk => (hRk k hk).2.2.2, ?_, ?_, ?_⟩ <;>
      refine congrArg SymmetricProductSpace.mk (funext fun k => ?_) <;>
      rcases eq_or_ne k F.μ with rfl | hk
    · rw [hΨ, update_self, hm']
    · rw [update_of_ne hk, (hRk k hk).2.1]
    · rw [hΨ, update_self, h1]
    · rw [update_of_ne hk, (hRk k hk).2.2.1]
    · rw [hΨ, update_self, hI]
    · rw [update_of_ne hk, (hRk k hk).2.2.2]
  have hAf := hA ▸ htri.first.isCurveFamily
  have hBf : IsCurveFamily (dipFamily F κ) := htri.second.isCurveFamily
  have hCf : IsCurveFamily (pushedFamily F κ ν e) := htri.second.isCurveFamily'
  obtain ⟨R₀, -, -, -, -, hy₀, -⟩ := key 0
  obtain ⟨-, θ, -, -, -, -, eθ, -⟩ := R₀.exists_reference hAf hBf hCf
  refine ⟨θ, Z₁, hZ₁, sub_eq_zero.1 hX.eq_zero_left, eθ.trans hy₀, fun j => ?_⟩
  obtain ⟨R, hwaves, hμ, hI, hx₁, hy₁, hz₁⟩ := key j
  obtain ⟨x, -, z₀, -, -, ex, -, ez, -⟩ := R.exists_reference hAf hBf hCf
  have hT : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have hcl : ∀ {f : Fin (t + 1) → Circle → S}, IsCurveFamily f → IsClosed (circleSet f) :=
    fun hf => isClosed_iUnion_of_finite fun i => (isCompact_range (hf.continuous i)).isClosed
  have hKband : ∀ k, k ≠ F.μ → R.K k ⊆ F.band k '' {p | |p.2| ≤ 1 / 4} := fun k hk =>
    (hwaves k hk).trans (image_mono fun _ h => h.1)
  have hν4 : ∀ r : ℝ, |r + 1 / 8| ≤ ν → |r| ≤ 1 / 4 := fun r hr => by
    obtain ⟨h1, h2⟩ := abs_le.1 hr
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hμtun : ∀ k, k ≠ F.μ → ∀ p : ℝ × ℝ, |p.2| ≤ 1 / 2 → F.band k p ∉ R.K F.μ :=
    fun k hk p hp h => by
      obtain ⟨y, ⟨u, ⟨-, hu⟩, rfl⟩, he⟩ := hμ h
      have he' := e.injective (he.trans (hband _ (band_mem_halfBands hk hp)).symm)
      exact hk (F.band_disjoint k F.μ p u (hp.trans_lt (by norm_num))
        ((hν4 _ hu).trans_lt (by norm_num)) he'.symm)
  have hG : Isotopy.IsBand (⇑e ∘ F.band F.μ) := ((F.transport e hdet).isBand F.μ)
  have hμG : R.K F.μ ⊆ (⇑e ∘ F.band F.μ) '' {p | |p.2| ≤ 1 / 4} :=
    fun p hp => by
      obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := hμ hp
      exact ⟨u, hν4 _ hu.2, rfl⟩
  have hbeside : ∀ s r, 1 / 4 < |r| → |r| < 1 / 2 →
      (⇑e ∘ F.band F.μ) (s, r) ∉ ⋃ k, R.K k :=
    MoveRegions.notMem_beside hG hKband hμG fun p hp k hk u hu he =>
      hk (F.band_disjoint k F.μ u p (hu.trans_lt (by norm_num)) (hp.trans (by norm_num))
        (e.injective ((hband _ (band_mem_halfBands hk (hu.trans (by norm_num)))).trans he)))
  have hfixmem : ∀ {A : Set S} {p : S}, (∀ x ∈ A, e x = x) → e p ∈ A → p ∈ A :=
    fun hA hm => e.injective (hA _ hm) ▸ hm
  have hexit : ∀ {f : Fin (t + 1) → Circle → S} {h : ℝ → ℝ}, IsCurveFamily f →
      (∀ s r, |r| ≤ 1 / 4 → (⇑e ∘ F.band F.μ) (s, r) ∈ circleSet f → r = h s) →
      ∀ p ∈ R.K F.μ, p ∉ circleSet (fractionalFamily F δ) ∪ circleSet f →
      ¬ connectedComponentIn (circleSet (fractionalFamily F δ) ∪ circleSet f)ᶜ p ⊆
        ⋃ k, R.K k := fun hf hgraph p hp' hp'' => by
    obtain ⟨⟨s, r⟩, hr, rfl⟩ := hμG hp'
    refine not_subset_of_vertical hG.contMDiff.continuous (hcl hAf) (hcl hf)
      (fun s r r' hr hr' hm => ?_) hgraph hbeside hr
      (fun e => hp'' (Or.inl e)) fun e => hp'' (Or.inr e)
    have h2 := D.band_mem_translates hr hr' (hfixmem hfixA hm)
    rw [comp_apply, hfixA _ h2]
    exact h2
  have href : R.IsReference x θ z₀ :=
    R.isReference_of_exits hA rfl rfl hAf hBf hCf (by norm_num) (by norm_num [dipWave])
      (by norm_num [lowWave]) (by norm_num [dipWave, lowWave]) D.second.missesTunnels
      htri.second.misses htri.second.misses' hwaves hμtun
      (hexit hBf fun s r hr hm => eq_height_of_mem_waveFamily sdip hfp hfb
        (hr.trans_lt (by norm_num)) (hfixmem hfixB hm))
      (hexit hCf fun s r hr hm => eq_height_of_mem_waveFamily slow hgp hgb
        (hr.trans_lt (by norm_num)) (by
          rw [comp_apply, hCimg, HS.circleSet_diffeomorph_comp] at hm
          exact (Injective.mem_set_image e.injective).1 hm))
      ex (eθ.trans (hy₀.trans hy₁.symm)) ez
  refine ⟨x, z₀, R, ex.trans hx₁, ez.trans hz₁, href, fun N m' w hw hrect hw' => ?_⟩
  -- the discs from the third top are flat
  have hflat : HasFlatDiscs F (fractionalFamily F δ) (pushedFamily F κ ν e) z₀ := by
    refine D.second.hasFlatDiscs D.isMiddleCluster hCf (θ₁ := -(1 / 16)) (by norm_num)
      (fun r hr => ?_) hgp (fun u hu => ?_) z₀
    · have h := eq_height_of_mem_waveFamily slow hgp hgb (by norm_num) (hback _ (hfix _
        (Or.inr (((F.isBand F.μ).mem_range_graphCircle_iff (f := fun _ => -(1 / 16))
          (fun _ => rfl) (fun _ => by norm_num) (by norm_num)).2 rfl))) hr)
      have := (productHeight_mem (δ := ν) hκ hν.le (r - (F.s₀ + π))).2.2
      unfold lowHeight at h
      linarith
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hback _ (hfixA _
        (mem_iUnion.2 ⟨F.μ, Circle.exp u, by rw [fractionalFamily_self]⟩)) hu)
      rcases eq_or_ne i F.μ with rfl | hiμ
      swap
      · obtain ⟨v, hv⟩ := hi
        obtain ⟨x', rfl⟩ := Circle.exp_surjective v
        rw [waveFamily_exp _ _ hiμ] at hv
        exact absurd hv (D.second.missesTunnels i hiμ _ ((abs_wave_le _ x').trans slow) _)
      rw [waveFamily_self, range_graphCircle ((F.isBand F.μ).periodic_graph hgp)] at hi
      obtain ⟨s, hs'⟩ := hi
      simp only at hs'
      have hθ : |lowHeight κ ν F.s₀ s| ≤ 1 / 4 := (hclear' s).resolve_right fun hn =>
        hn (hs' ▸ mem_iUnion.2 ⟨F.μ, Circle.exp u, by rw [fractionalFamily_self]⟩)
      obtain ⟨i, hi⟩ := (D.second.curve.band_mem_middle_iff D.second.strands D.second.frame
        D.second.injective (hθ.trans (by norm_num))).1 ⟨Circle.exp u, hs'.symm⟩
      have hle := (productHeight_mem (δ := ν) hκ hν.le (s - (F.s₀ + π))).2.2
      refine ⟨i, lowHeight κ ν F.s₀ s, ⟨(abs_le.1 hθ).1, by unfold lowHeight; linarith⟩,
        D.second.curve.isSmoothEmbedding.isEmbedding.injective ?_, by rw [← hi]⟩
      rw [D.second.apply_strandParam i (hθ.trans (by norm_num)), ← hi, hs']
  -- points out of the tunnels and the region
  have hpt : ∀ {s r : ℝ}, |r| < 1 → r ≠ dipHeight κ F.s₀ s → r ≠ lowHeight κ ν F.s₀ s →
      F.band F.μ (s, r) ∉ circleSet (fractionalFamily F δ) →
      F.band F.μ (s, r) ∉ F.band F.μ '' {p | p.1 - (F.s₀ + π) ∈ Icc (-1) (3 / 4) ∧
        |p.2 + 1 / 8| ≤ ν} →
      e (F.band F.μ (s, r)) ∈ tripleOutside F (fractionalFamily F δ) (dipFamily F κ)
          (pushedFamily F κ ν e) ∧ e (F.band F.μ (s, r)) ∉ R.K F.μ := by
    intro s r hr h0 h1 hA' hK'
    refine ⟨hCimg ▸ apply_mem_tripleOutside e hfixA hfixB hband
      (band_mem_tripleOutside sdip slow hfp hgp hfb hgb hr h0 h1 hA'), fun hm' => ?_⟩
    obtain ⟨y, ⟨u, hu, rfl⟩, he⟩ := hμ hm'
    exact hK' ⟨u, hu, e.injective he⟩
  have hnot : ∀ {s r : ℝ}, |r| < 1 →
      (∀ k : ℤ, s - (F.s₀ + π) + k * (2 * π) ∉ Icc (-1) (3 / 4 : ℝ)) →
      F.band F.μ (s, r) ∉ F.band F.μ '' {p | p.1 - (F.s₀ + π) ∈ Icc (-1) (3 / 4) ∧
        |p.2 + 1 / 8| ≤ ν} := by
    rintro s r hr hK' ⟨u, ⟨hu, hu'⟩, he⟩
    obtain ⟨h1', h2'⟩ := abs_le.1 hu'
    obtain ⟨-, k, hk⟩ := (F.isBand F.μ).injective u (s, r)
      (abs_lt.2 ⟨by linarith, by linarith⟩) hr he
    simp only at hk
    exact hK' k (by
      rw [show s - (F.s₀ + π) + k * (2 * π) = u.1 - (F.s₀ + π) by linarith]
      exact hu)
  have hIcc : ∀ u : ℝ, 3 / 4 < u → u < 2 * π - 1 → ∀ k : ℤ,
      u + k * (2 * π) ∉ Icc (-1) (3 / 4 : ℝ) := fun u h h' k hk => by
    rcases lt_trichotomy k 0 with hk0 | rfl | hk0
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      nlinarith [hk.1]
    · simp at hk
      linarith [hk.2]
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
      nlinarith [hk.2]
  set f := dipHeight κ F.s₀ with hf
  set g := lowHeight κ ν F.s₀ with hg
  have hclu : b + ε * q - F.s₀ ≤ 1 / 8 := by linarith
  have hlens : ∀ u : ℝ, 3 / 4 < u → u ≤ 2 → f (F.s₀ + π + u) ≠ g (F.s₀ + π + u) →
      e (F.band F.μ (F.s₀ + π + u, (f (F.s₀ + π + u) + g (F.s₀ + π + u)) / 2)) ∈
          tripleOutside F (fractionalFamily F δ) (dipFamily F κ) (pushedFamily F κ ν e) ∧
        e (F.band F.μ (F.s₀ + π + u, (f (F.s₀ + π + u) + g (F.s₀ + π + u)) / 2)) ∉ R.K F.μ := by
    intro u h h' hne
    have hr : |(f (F.s₀ + π + u) + g (F.s₀ + π + u)) / 2| ≤ 1 / 4 := by
      have hb : cosineHump (1 / 4) π u = 0 := cosineHump_eq_zero (by norm_num)
        (by rw [abs_of_neg (by linarith)]; linarith) (by rw [abs_of_neg (by linarith)]; linarith)
      obtain ⟨a0, a1⟩ := (cosineHump_spec (2 / 5) 2).2.2 u
      obtain ⟨c0, c1⟩ := (cosineHump_spec (1 / 4) (3 / 4)).2.2 u
      simp only [hf, hg, dipHeight, lowHeight, add_sub_cancel_left, dippedHeight, loweredHeight, hb]
      refine abs_le.2 ⟨?_, ?_⟩ <;> nlinarith
    refine hpt (hr.trans_lt (by norm_num)) (fun e => hne (by linarith))
      (fun e => hne (by linarith)) (D.notMem_translates hr fun k => ?_)
      (hnot (hr.trans_lt (by norm_num)) fun k => ?_) <;> rw [add_sub_cancel_left]
    · exact add_int_mul_notMem_Ioo (by linarith) (by linarith) (Or.inr (by linarith)) k
    · exact hIcc u h (by linarith) k
  have hw₀ : w 0 ∈ tripleOutside F (fractionalFamily F δ) (dipFamily F κ)
      (pushedFamily F κ ν e) ∧ w 0 ∉ R.K F.μ := by
    obtain ⟨s, r, hr, er, hr', hA'⟩ := hw
    rw [← (hrect 0).1, er]
    exact hpt (hr.trans (by norm_num)) (fun h => hr' (h ▸ left_mem_uIcc))
      (fun h => hr' (h ▸ right_mem_uIcc)) (er ▸ hA') (er ▸ (hrect 0).2)
  have hwin : ∀ i, w i ∈ tripleOutside F (fractionalFamily F δ) (dipFamily F κ)
      (pushedFamily F κ ν e) ∧ w i ∉ R.K F.μ := fun i => by
    rcases eq_or_ne i 0 with rfl | hi
    · exact hw₀
    refine ⟨hw' i hi, fun h => (hrect i).2 ?_⟩
    obtain ⟨y, hy, he⟩ := hμ h
    rwa [← e.injective (he.trans (hrect i).1.symm)]
  refine ⟨fun k => ?_, fun L hnn hodd z _ => ?_⟩
  · rcases eq_or_ne k F.μ with rfl | hk
    · exact hw₀.2
    · obtain ⟨s, r, hr, er, -⟩ := hw
      exact er ▸ MoveRegions.notMem_tunnel hKband (hr.trans (by norm_num)) hk
  set u₁ := F.s₀ + π + (9 / 8 - Z₁ / 2) with hu₁
  set u₂ := F.s₀ + π + 2 with hu₂
  have hd₁ : f u₁ < g u₁ := by
    simp only [hf, hg, dipHeight, lowHeight, hu₁, add_sub_cancel_left]
    linarith [hX.pos (9 / 8 - Z₁ / 2) ⟨by linarith [hZ₁.2], by linarith [hZ₁.2]⟩]
  have hd₂ : g u₂ < f u₂ := by
    simp only [hf, hg, dipHeight, lowHeight, hu₂, add_sub_cancel_left]
    linarith [hX.neg 2 ⟨by linarith [hZ₁.1], by linarith [hZ₁.1]⟩]
  have hX' := isTwoCrossing_comp_sub hX (F.s₀ + π)
  have hP : HasMeridianClasses F (dipFamily F κ) (pushedFamily F κ ν e) (w 0)
      {e (F.band F.μ (u₁, (f u₁ + g u₁) / 2)), e (F.band F.μ (u₂, (f u₂ + g u₂) / 2))} θ := by
    refine hasMeridianClasses_of_graphs (F := F.transport e hdet) (f := f) (g := g)
      (a := Z₁ + (F.s₀ + π)) (b := 3 / 2 - Z₁ + (F.s₀ + π)) hBf hCf
      htri.second.crosses_families ((waveFamily_self _ _).trans hdip.symm) (waveFamily_self _ _)
      ?_ hfs hgs hfp hgp (fun s => (hm s).1) (fun s => (hm s).2.1) hX' hd₁ hd₂
      (fun h => (hwin 0).1.1 (h.elim (fun h => Or.inl (Or.inr h)) Or.inr)) ?_ θ
    · intro k hk p hp h
      have hp' : (F.transport e hdet).band (F.transport e hdet).μ p = e (F.band F.μ p) := rfl
      rw [hp', hBimg, hCimg, range_comp, range_comp] at h
      rcases h with ⟨y, hy, he⟩ | ⟨y, hy, he⟩ <;> rw [e.injective he] at hy
      exacts [band_notMem_wave (F := F) sdip _ hk hp hy,
        band_notMem_wave (F := F) slow _ hk hp hy]
    · intro s r hr he hmem
      obtain ⟨s₁, r₀, hr₀, e₀, hout, -⟩ := hw
      have he' : F.band F.μ (s, r) = w 0 := e.injective (he.trans (hrect 0).1.symm)
      obtain ⟨h2, k, hk⟩ := (F.isBand F.μ).injective (s, r) (s₁, r₀) (hr.trans (by norm_num))
        (hr₀.trans (by norm_num)) (he'.trans e₀)
      simp only at h2 hk
      rw [h2, show s = s₁ + k * (2 * π) by linarith, hfp.int_mul k, hgp.int_mul k] at hmem
      exact hout hmem
  refine R.triangleSum_eq htri hA rfl rfl hwaves hμtun hI ex
    (eθ.trans (hy₀.trans hy₁.symm)) ez hflat hwin (fun p h => ?_) hP hnn hodd z
  rcases h with rfl | rfl
  · exact hlens _ (by linarith [hZ₁.2]) (by linarith [hZ₁.1]) hd₁.ne
  · exact hlens _ (by norm_num) le_rfl hd₂.ne'

end IsTwistedSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
