/-
The index of the classes of discs of two families of waves with curves in place of the meridian.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductFamilies
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedProductLenses

/-!
# Pairs of families of waves

Two families of different waves bound two lenses in the band of every tunnel, and every other
region reaches out of the middle halves of these bands.  So a class of discs whose domain has the
value `n` off the middle halves has the index `2 n` plus the change of the number of tunnels at
which the tuple misses the top crossing of the two waves.

## Main definitions

* `KnotFloer.SurgeryFormula.IsMovePair`: two families of waves that are a diagram off their points.

## Main results

* `KnotFloer.SurgeryFormula.IsMovePair.exists_degree`: the index.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer
open FloerAnalysis.Isotopy (wave periodic_wave abs_wave_le waveArg topAngle topPoint)
open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {t : ℕ}

/-- *A pair of families of waves*: two small different waves with transverse curves out of the
tunnels, the families not disconnecting the surface. -/
structure IsMovePair (F : WindingFrame S (t + 1)) (v v' : ℝ × ℝ) (γ γ' : Circle → S) : Prop where
  small : |v.1| + |v.2| ≤ 1 / 4
  small' : |v'.1| + |v'.2| ≤ 1 / 4
  ne : v ≠ v'
  smooth : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ
  smooth' : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ'
  misses : MissesTunnels F γ
  misses' : MissesTunnels F γ'
  crosses : ∀ u w, γ u = γ' w → ((starRingEnd ℂ) (velocity γ u) * velocity γ' w).im ≠ 0
  preconnected : IsPreconnected (circleSet (waveFamily F v γ))ᶜ
  preconnected' : IsPreconnected (circleSet (waveFamily F v' γ'))ᶜ

namespace IsMovePair

variable {F : WindingFrame S (t + 1)} {v v' : ℝ × ℝ} {γ γ' : Circle → S}
  (h : IsMovePair F v v' γ γ')

include h

/-- The first family is a curve family. -/
theorem isCurveFamily : CurveFamily.IsCurveFamily (waveFamily F v γ) :=
  isCurveFamily_waveFamily (h.small.trans (by norm_num)) h.smooth h.misses

/-- So is the second. -/
theorem isCurveFamily' : CurveFamily.IsCurveFamily (waveFamily F v' γ') :=
  isCurveFamily_waveFamily (h.small'.trans (by norm_num)) h.smooth' h.misses'

/-- They cross. -/
theorem crosses_families : CurveFamily.Crosses (waveFamily F v γ) (waveFamily F v' γ') :=
  crosses_waveFamily (h.small.trans (by norm_num)) (h.small'.trans (by norm_num)) h.ne h.misses
    h.misses' h.crosses

/-- The diagram of the pair about a point off it. -/
def diagram [Nonempty S] {p₀ : S}
    (hp₀ : p₀ ∉ circleSet (waveFamily F v γ) ∪ circleSet (waveFamily F v' γ')) :
    PointedDiagram where
  genus := t + 1
  k := 1
  d := t + 1
  d_add_one := rfl
  d_pos := Nat.succ_pos t
  Surface := S
  isOfType := F.isOfType
  lower := waveFamily F v γ
  upper := waveFamily F v' γ'
  w := fun _ => p₀
  lower_isSmoothEmbedding :=
    isSmoothEmbedding_waveFamily (h.small.trans_lt (by norm_num)) h.smooth
  upper_isSmoothEmbedding :=
    isSmoothEmbedding_waveFamily (h.small'.trans_lt (by norm_num)) h.smooth'
  lower_disjoint := h.isCurveFamily.disjoint
  upper_disjoint := h.isCurveFamily'.disjoint
  transverse := h.crosses_families
  w_injective := fun _ _ _ => Subsingleton.elim _ _
  w_notMem := fun _ => hp₀
  lower_component := fun x hx => existsUnique_of_exists_of_unique
    ⟨0, h.preconnected.subset_connectedComponentIn hx subset_rfl fun e => hp₀ (Or.inl e)⟩
    fun _ _ _ _ => Subsingleton.elim _ _
  upper_component := fun x hx => existsUnique_of_exists_of_unique
    ⟨0, h.preconnected'.subset_connectedComponentIn hx subset_rfl fun e => hp₀ (Or.inr e)⟩
    fun _ _ _ _ => Subsingleton.elim _ _

omit h [RiemannSurface S] in
/-- In a halved band the doubled wave is the wave. -/
theorem waveFamily_tunnel (u : ℝ × ℝ) (δ : Circle → S) {j : Fin (t + 1)} (hj : j ≠ F.μ) (s : ℝ) :
    waveFamily F u δ j (Circle.exp s) = tunnelBand F j (s, wave ((2 : ℝ) • u) s) := by
  rw [waveFamily_exp u δ hj, tunnelBand]
  refine congrArg (fun x => F.band j (s, x)) ?_
  simp [wave]
  ring

omit h in
/-- The top of two doubled waves in a halved band is the top of the waves in the band. -/
theorem topPoint_tunnelBand (u u' : ℝ × ℝ) (j : Fin (t + 1)) :
    topPoint (tunnelBand F) ((2 : ℝ) • u) ((2 : ℝ) • u') j = topPoint F.band u u' j := by
  classical
  have harg : waveArg ((2 : ℝ) • u) ((2 : ℝ) • u') = waveArg u u' := by
    simp only [waveArg]
    rw [← Complex.arg_real_mul ⟨(u' - u).1, -(u' - u).2⟩ (two_pos : (0 : ℝ) < 2)]
    congr 1
    apply Complex.ext <;> simp <;> ring
  rw [topPoint, topPoint, topAngle, topAngle, if_pos (isPositiveAt_tunnelBand j),
    if_pos (F.isPositiveAt_band j), harg, add_zero, tunnelBand]
  refine congrArg (fun x => F.band j (waveArg u u', x)) ?_
  simp [wave]
  ring

/-- In the halved bands they are two families of waves. -/
theorem isWavePair : IsWavePair F ((2 : ℝ) • v) ((2 : ℝ) • v') (waveFamily F v γ)
    (waveFamily F v' γ') := by
  have hs := h.small
  have hs' := h.small'
  have hmiss : ∀ {u : ℝ × ℝ} {δ : Circle → S}, MissesTunnels F δ → ∀ j, j ≠ F.μ →
      ∀ p : ℝ × ℝ, |p.2| ≤ 1 → tunnelBand F j p ∉ range (waveFamily F u δ F.μ) := by
    rintro u δ hδ j hj p hp ⟨w, hw⟩
    rw [waveFamily_self] at hw
    refine hδ j hj (p.1, p.2 / 2) ?_ w hw.symm
    rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    linarith
  have hsm : ∀ {c : Fin (t + 1) → Circle → S},
      (∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c k)) → ∀ k,
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun r : ℝ => c k (Circle.exp r) := fun hc k =>
    ((hc k).contMDiff.comp contMDiff_circleExp).of_le (by simp)
  exact {
    small := by simp [abs_mul]; linarith
    small' := by simp [abs_mul]; linarith
    ne := fun e => h.ne (smul_right_injective _ two_ne_zero e)
    family := h.isCurveFamily
    family' := h.isCurveFamily'
    crosses := h.crosses_families
    smooth := hsm (isSmoothEmbedding_waveFamily (hs.trans_lt (by norm_num)) h.smooth)
    smooth' := hsm (isSmoothEmbedding_waveFamily (hs'.trans_lt (by norm_num)) h.smooth')
    apply_tunnel := fun j hj => waveFamily_tunnel v γ hj
    apply_tunnel' := fun j hj => waveFamily_tunnel v' γ' hj
    notMem := hmiss h.misses
    notMem' := hmiss h.misses' }

/-- **The index.**  There is a height on the common points of the tori, zero exactly at those
through the top crossings of all tunnels, so that the index of a class from one at height zero with
the value `n` out of the middle halves of the tunnels is the height of its end plus `2 n`. -/
theorem exists_degree [Nonempty S] {p₀ : S}
    (hp₀ : p₀ ∉ circleSet (waveFamily F v γ) ∪ circleSet (waveFamily F v' γ')) :
    ∃ Dg : Gen (waveFamily F v γ) (waveFamily F v' γ') → ℕ,
      (∀ z, Dg z = 0 ↔
        ∀ k, k ≠ F.μ → topPoint F.band v v' k ∈ SymmetricProductSpace.points z.1) ∧
      ∀ z₀, Dg z₀ = 0 → ∀ z
        (φ : WhitneyClass (torus (range ∘ waveFamily F v γ)) (torus (range ∘ waveFamily F v' γ'))
          z₀.1 z.1) (μ n : ℤ) (f : S → ℤ),
        IsMaslovIndex (range ∘ waveFamily F v γ) (range ∘ waveFamily F v' γ') φ μ →
        IsDomain (range ∘ waveFamily F v γ) (range ∘ waveFamily F v' γ') φ f →
        (∀ p ∈ tunnelOutside F (waveFamily F v γ) (waveFamily F v' γ'), f p = n) →
        μ = Dg z + 2 * n := by
  classical
  have := F.isOfType.compactSpace
  obtain ⟨T, hT⟩ := h.isWavePair.exists_table
  have hne : ∀ c ∉ range (Sum.inl : Tunnel F × Bool → _), ∀ j, T.quarter c j = none := by
    rintro (c | p) hc j
    exacts [absurd ⟨c, rfl⟩ hc, hT.quarter_meet p j]
  have hchoice := fun z : Gen (waveFamily F v γ) (waveFamily F v' γ') =>
    hT.choice h.isCurveFamily z.2
  have htop : ∀ i : Tunnel F, (T.crossing (.inl (i, true)) : S) = topPoint F.band v v' i.1 :=
    fun i => (hT.crossing_top i).trans (topPoint_tunnelBand v v' i.1)
  refine ⟨fun z => Isotopy.LensTable.lowerCount T Sum.inl z.1, fun z => ?_,
    fun z₀ h₀ z φ μ n f hμ hf hW => ?_⟩
  · show ∑ i, _ = 0 ↔ _
    rw [Finset.sum_eq_zero_iff]
    refine ⟨fun hz k hk => ?_, fun hz i _ => ?_⟩
    · have h2 := (hchoice z).2 ⟨k, hk⟩
      rw [hz ⟨k, hk⟩ (Finset.mem_univ _), add_zero, htop] at h2
      exact Multiset.count_pos.1 (lt_of_lt_of_eq Nat.one_pos h2.symm)
    · have h2 := (hchoice z).2 i
      have h3 := Multiset.count_pos.2 (hz i.1 i.2)
      rw [← htop] at h3
      omega
  · have key := Isotopy.LensTable.maslovIndex_eq_lowerCount (D := h.diagram hp₀) (T := T)
      Sum.inl_injective hT.quarter hne rfl (x := z₀) (y := z) (hchoice z₀) (hchoice z) hμ hf hW
    have h₀' : Isotopy.LensTable.lowerCount T Sum.inl z₀.1 = 0 := h₀
    rw [key]
    show _ - (Isotopy.LensTable.lowerCount T Sum.inl z₀.1 : ℤ) + _ = _
    erw [h₀']
    simp
    rfl

end IsMovePair

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
