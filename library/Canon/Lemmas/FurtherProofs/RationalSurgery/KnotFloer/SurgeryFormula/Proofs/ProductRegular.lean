/-
Odd counts at the regions of the products.
-/
import Canon.Lemmas.FloerAnalysis.HS.Proofs.RotatedTranslateCount
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Plus.Proofs.GenericEnds
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.RegionFactor
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.TranslateCounts
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductReference

/-!
# The regions of the products are counted oddly

A component of the complement of two of the families of a step is not inside the regions of the
step: in a tunnel a lens of two waves reaches past the third wave, and at the meridian one leaves
the region along the translates, which are straight there.  So the points outside the regions meet
every region of each pair, and near the complex structure generic families have an odd number of
triangles in the classes that vanish there, and non-negative multiplicities.

## Main definitions

* `KnotFloer.SurgeryFormula.MoveRegions.IsReference`: regions at three corners that every region
  of a pair of the families leaves.

## Main results

* `KnotFloer.SurgeryFormula.not_subset_of_vertical`: leaving along straight strands.
* `KnotFloer.SurgeryFormula.MoveRegions.subset_interior`: connected sets inside a region.
* `KnotFloer.SurgeryFormula.MoveRegions.isReference_of_exits`: regions of waves leave everywhere.
* `KnotFloer.SurgeryFormula.MoveRegions.IsReference.exists_nhds_forall_generic`: one generic
  family for finitely many regions.
-/

open scoped Manifold ContDiff Topology Real ENNReal
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer HeegaardFloer.CurveFamily
open FloerAnalysis.Isotopy
  (IsBand wave periodic_wave abs_wave_le wave_sub waveNorm waveArg wave_sub_eq_sin)
open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

variable {S : Type} [TopologicalSpace S] [LocallyConnectedSpace S]

/-- A component leaves a set once a connected part of it comes to the closure of the complement. -/
theorem not_subset_of_isPreconnected {U L C : Set S} {p q : S} (hU : IsClosed U)
    (hC : IsPreconnected C) (hp : p ∈ C) (hoff : ∀ x ∈ C, x ∉ U) (hq : q ∈ C)
    (hqL : q ∈ closure Lᶜ) : ¬ connectedComponentIn Uᶜ p ⊆ L := fun hsub => by
  obtain ⟨x, hxU, hxL⟩ := mem_closure_iff.1 hqL _ hU.isOpen_compl.connectedComponentIn
    (hC.subset_connectedComponentIn hp hoff hq)
  exact hxL (hsub hxU)

/-- **Leaving along straight strands.**  In the middle quarter of a band let one set be straight
and another lie on a graph.  Off both one may go on away from the graph until one leaves every
set inside that quarter. -/
theorem not_subset_of_vertical {G : ℝ × ℝ → S} (hG : Continuous G) {A B L : Set S}
    (hAc : IsClosed A) (hBc : IsClosed B) {h : ℝ → ℝ}
    (hA : ∀ s r r', |r| ≤ 1 / 4 → |r'| ≤ 1 / 4 → G (s, r) ∈ A → G (s, r') ∈ A)
    (hB : ∀ s r, |r| ≤ 1 / 4 → G (s, r) ∈ B → r = h s)
    (hL : ∀ s r, 1 / 4 < |r| → |r| < 1 / 2 → G (s, r) ∉ L) {s r : ℝ} (hr : |r| ≤ 1 / 4)
    (hpA : G (s, r) ∉ A) (hpB : G (s, r) ∉ B) :
    ¬ connectedComponentIn (A ∪ B)ᶜ (G (s, r)) ⊆ L := by
  have hc : Continuous fun u : ℝ => G (s, u) := hG.comp (continuous_const.prodMk continuous_id)
  have key : ∀ I : Set ℝ, IsPreconnected I → r ∈ I → I ⊆ Icc (-(1 / 4)) (1 / 4) →
      (∀ u ∈ I, u = h s → u = r) → ∀ e ∈ I, ∀ J : Set ℝ, e ∈ closure J →
      (∀ u ∈ J, 1 / 4 < |u| ∧ |u| < 1 / 2) →
      ¬ connectedComponentIn (A ∪ B)ᶜ (G (s, r)) ⊆ L := by
    intro I hI hrI hI4 hu e he J heJ hJ
    refine not_subset_of_isPreconnected (hAc.union hBc) (hI.image _ hc.continuousOn)
      ⟨r, hrI, rfl⟩ ?_ ⟨e, he, rfl⟩ ?_
    · rintro _ ⟨u, hu', rfl⟩ (hm | hm)
      · exact hpA (hA s u r (abs_le.2 (hI4 hu')) hr hm)
      · rw [hu u hu' (hB s u (abs_le.2 (hI4 hu')) hm)] at hm
        exact hpB hm
    · refine closure_mono ?_ (image_closure_subset_closure_image hc ⟨e, heJ, rfl⟩)
      rintro _ ⟨u, hu', rfl⟩
      exact hL s u (hJ u hu').1 (hJ u hu').2
  obtain ⟨hr₁, hr₂⟩ := abs_le.1 hr
  rcases le_total (h s) r with hle | hle
  · refine key (Icc r (1 / 4)) isPreconnected_Icc ⟨le_rfl, hr₂⟩ (Icc_subset_Icc hr₁ le_rfl)
      (fun u hu e => le_antisymm (e ▸ hle) hu.1) _ ⟨hr₂, le_rfl⟩ (Ioo (1 / 4) (1 / 2))
      (by rw [closure_Ioo (by norm_num)]; constructor <;> norm_num) fun u hu => ?_
    rw [abs_of_pos (by linarith [hu.1])]
    exact ⟨hu.1, hu.2⟩
  · refine key (Icc (-(1 / 4)) r) isPreconnected_Icc ⟨hr₁, le_rfl⟩ (Icc_subset_Icc le_rfl hr₂)
      (fun u hu e => le_antisymm hu.2 (e ▸ hle)) _ ⟨le_rfl, hr₁⟩ (Ioo (-(1 / 2)) (-(1 / 4)))
      (by rw [closure_Ioo (by norm_num)]; constructor <;> norm_num) fun u hu => ?_
    rw [abs_of_neg (by linarith [hu.2])]
    constructor <;> linarith [hu.1, hu.2]

variable [ChartedSpace ℂ S]

/-- **Leaving a triangle of waves**: a component of the complement of two waves in a band meets
points beyond the third one. -/
theorem not_subset_of_waves {G : ℝ × ℝ → S} (hG : IsBand G) {U L : Set S} (hUc : IsClosed U)
    {v w x : ℝ × ℝ} (hv : |v.1| + |v.2| ≤ 1 / 4) (hw : |w.1| + |w.2| ≤ 1 / 4)
    (hind : (w - v).1 * (x - w).2 - (w - v).2 * (x - w).1 ≠ 0)
    (hU : ∀ s r, |r| ≤ 1 / 2 → G (s, r) ∈ U → r = wave v s ∨ r = wave w s)
    (hL : ∀ s r, |r| ≤ 1 / 2 → G (s, r) ∈ L →
      |r| ≤ 1 / 4 ∧ r ∈ uIcc (wave w s) (wave x s))
    {s r : ℝ} (hr : |r| ≤ 1 / 4) (hp : G (s, r) ∉ U) :
    ¬ connectedComponentIn Uᶜ (G (s, r)) ⊆ L := by
  have hc : Continuous G := hG.contMDiff.continuous
  have hπ := Real.pi_pos
  have hvb : ∀ u, |wave v u| ≤ 1 / 4 := fun u => (abs_wave_le v u).trans hv
  have hwb : ∀ u, |wave w u| ≤ 1 / 4 := fun u => (abs_wave_le w u).trans hw
  have hline : ∀ I : Set ℝ, IsPreconnected I → r ∈ I → I ⊆ Icc (-(1 / 2)) (1 / 2) →
      (∀ u ∈ I, u = wave v s ∨ u = wave w s → u = r) → ∀ e ∈ I, 1 / 4 < |e| →
      ¬ connectedComponentIn Uᶜ (G (s, r)) ⊆ L := by
    intro I hI hrI hI2 hu e he he4
    refine not_subset_of_isPreconnected hUc
      (hI.image _ (hc.comp (continuous_const.prodMk continuous_id)).continuousOn) ⟨r, hrI, rfl⟩ ?_
      ⟨e, he, rfl⟩ (subset_closure fun hm => he4.not_ge (hL s e (abs_le.2 (hI2 he)) hm).1)
    rintro _ ⟨u, hu', rfl⟩ hm
    obtain rfl := hu u hu' (hU s u (abs_le.2 (hI2 hu')) hm)
    exact hp hm
  obtain ⟨hr₁, hr₂⟩ := abs_le.1 hr
  -- strictly between two waves
  have hbetween : ∀ v' w' : ℝ × ℝ, v' = v ∧ w' = w ∨ v' = w ∧ w' = v →
      wave v' s < r → r < wave w' s → ¬ connectedComponentIn Uᶜ (G (s, r)) ⊆ L := by
    intro v' w' hcase h₁ h₂
    have hb : (∀ u, |wave v' u| ≤ 1 / 4) ∧ ∀ u, |wave w' u| ≤ 1 / 4 := by
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨hvb, hwb⟩, ⟨hwb, hvb⟩]
    obtain ⟨y, hy, hout⟩ : ∃ y, wave v' y < wave w' y ∧
        (wave v' y + wave w' y) / 2 ∉ uIcc (wave w y) (wave x y) := by
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨y, hy₁, hy₂⟩ := exists_wave_pos hind
        rw [wave_sub] at hy₁ hy₂
        refine ⟨y, sub_pos.1 hy₁, fun hm => ?_⟩
        rw [uIcc_of_le (sub_nonneg.1 hy₂.le)] at hm
        linarith [hm.1]
      · obtain ⟨y, hy₁, hy₂⟩ := exists_wave_pos (v := w' - v') (w := v' - x) <| by
          intro e
          refine hind ?_
          simp only [Prod.fst_sub, Prod.snd_sub] at e ⊢
          linear_combination e
        rw [wave_sub] at hy₁ hy₂
        refine ⟨y, sub_pos.1 hy₁, fun hm => ?_⟩
        rw [uIcc_of_ge (sub_nonneg.1 hy₂.le)] at hm
        linarith [hm.2]
    have hN : 0 < waveNorm v' w' := by
      refine lt_of_le_of_ne (norm_nonneg _) fun e => ?_
      have := wave_sub_eq_sin v' w' y
      rw [← e, zero_mul] at this
      linarith
    set φ₀ := waveArg v' w'
    have hlens : ∀ u, wave v' u < wave w' u ↔ 0 < Real.sin (u - φ₀) := fun u => by
      rw [← sub_pos, wave_sub_eq_sin, mul_pos_iff_of_pos_left hN]
    have hmove : ∀ u, wave v' u < wave w' u → ∃ k : ℤ, u + k * (2 * π) ∈ Ioo φ₀ (φ₀ + π) := by
      intro u hu
      rw [hlens] at hu
      refine ⟨-toIcoDiv Real.two_pi_pos φ₀ u, ?_⟩
      have hm := toIcoMod_mem_Ico Real.two_pi_pos φ₀ u
      rw [toIcoMod, zsmul_eq_mul] at hm
      push_cast
      set u' := u + -(toIcoDiv Real.two_pi_pos φ₀ u : ℝ) * (2 * π) with hu'
      have hsin : 0 < Real.sin (u' - φ₀) := by
        rw [hu', show u + -(toIcoDiv Real.two_pi_pos φ₀ u : ℝ) * (2 * π) - φ₀ =
          u - φ₀ + ((-toIcoDiv Real.two_pi_pos φ₀ u : ℤ) : ℝ) * (2 * π) by push_cast; ring,
          Real.sin_add_int_mul_two_pi]
        exact hu
      refine ⟨lt_of_le_of_ne (by linarith [hm.1]) fun e => ?_, ?_⟩
      · rw [← e, sub_self, Real.sin_zero] at hsin
        exact lt_irrefl _ hsin
      · by_contra hge
        rw [not_lt] at hge
        have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (x := u' - φ₀ - 2 * π)
          (by linarith [hm.2]) (by linarith)
        rw [Real.sin_sub_two_pi] at this
        linarith
    obtain ⟨k, hk⟩ := hmove s (h₁.trans h₂)
    obtain ⟨l, hl⟩ := hmove y hy
    have hf : Continuous fun z : ℝ × ℝ =>
        G (z.1, wave v' z.1 + z.2 * (wave w' z.1 - wave v' z.1)) := by
      have hwc : ∀ d : ℝ × ℝ, Continuous (wave d) := fun d =>
        (Isotopy.contDiff_wave d).continuous
      exact hc.comp (continuous_fst.prodMk (((hwc v').comp continuous_fst).add
        (continuous_snd.mul (((hwc w').comp continuous_fst).sub
          ((hwc v').comp continuous_fst)))))
    refine not_subset_of_isPreconnected hUc
      (((convex_Ioo φ₀ (φ₀ + π)).prod (convex_Ioo (0 : ℝ) 1)).isPreconnected.image _
        hf.continuousOn)
      ⟨(s + k * (2 * π), (r - wave v' s) / (wave w' s - wave v' s)), ⟨hk, ?_, ?_⟩, ?_⟩ ?_
      ⟨(y + l * (2 * π), 1 / 2), ⟨hl, by norm_num, by norm_num⟩, rfl⟩ (subset_closure ?_)
    · exact div_pos (by linarith) (by linarith)
    · rw [div_lt_one (by linarith)]
      linarith
    · simp only [(periodic_wave v').int_mul k s, (periodic_wave w').int_mul k s, hG.periodic_int]
      rw [div_mul_cancel₀ _ (by linarith), add_sub_cancel]
    · rintro _ ⟨⟨u, l'⟩, ⟨hu, hl'⟩, rfl⟩ hm
      simp only at hm hl' hu
      have hlt : wave v' u < wave w' u := (hlens u).2
        (Real.sin_pos_of_pos_of_lt_pi (by linarith [hu.1]) (by linarith [hu.2]))
      have h₁' : wave v' u < wave v' u + l' * (wave w' u - wave v' u) := by nlinarith [hl'.1]
      have h₂' : wave v' u + l' * (wave w' u - wave v' u) < wave w' u := by nlinarith [hl'.2]
      have := hU u _ (abs_le.2 ⟨by linarith [(abs_le.1 (hb.1 u)).1],
        by linarith [(abs_le.1 (hb.2 u)).2]⟩) hm
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases this with e | e <;> linarith
    · simp only [mem_compl_iff, (periodic_wave v').int_mul l y, (periodic_wave w').int_mul l y,
        hG.periodic_int]
      intro hm
      rw [show wave v' y + 1 / 2 * (wave w' y - wave v' y) =
        (wave v' y + wave w' y) / 2 by ring] at hm
      exact hout (hL y _ (abs_le.2 ⟨by linarith [(abs_le.1 (hb.1 y)).1, (abs_le.1 (hb.2 y)).1],
        by linarith [(abs_le.1 (hb.1 y)).2, (abs_le.1 (hb.2 y)).2]⟩) hm).2
  by_cases hup : wave v s ≤ r ∧ wave w s ≤ r
  · exact hline (Icc r (3 / 8)) isPreconnected_Icc ⟨le_rfl, by linarith⟩
      (Icc_subset_Icc (by linarith) (by norm_num))
      (fun u hu e => le_antisymm (e.elim (fun e => e ▸ hup.1) fun e => e ▸ hup.2) hu.1)
      _ ⟨by linarith, le_rfl⟩ (by norm_num)
  by_cases hdown : r ≤ wave v s ∧ r ≤ wave w s
  · exact hline (Icc (-(3 / 8)) r) isPreconnected_Icc ⟨by linarith, le_rfl⟩
      (Icc_subset_Icc (by norm_num) (by linarith))
      (fun u hu e => le_antisymm hu.2 (e.elim (fun e => e ▸ hdown.1) fun e => e ▸ hdown.2))
      _ ⟨le_rfl, by linarith⟩ (by norm_num)
  rcases not_and_or.1 hup with h | h <;> rw [not_le] at h
  · exact hbetween w v (Or.inr ⟨rfl, rfl⟩) (not_le.1 fun e => hdown ⟨h.le, e⟩) h
  · exact hbetween v w (Or.inl ⟨rfl, rfl⟩) (not_le.1 fun e => hdown ⟨e, h.le⟩) h

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

namespace MoveRegions

/-- *Regions at three corners that every pair leaves*: their vertices are the corners and points
dense outside them meet every region of each pair of the families. -/
structure IsReference {d : ℕ} {a b c : Fin d → Circle → S} (R : MoveRegions a b c)
    (x : Gen a b) (y : Gen b c) (v : Gen a c) : Prop where
  /-- The first corner. -/
  eq_x : x.1 = SymmetricProductSpace.mk fun k => R.Ψ k (-Complex.I)
  /-- The second corner. -/
  eq_y : y.1 = SymmetricProductSpace.mk fun k => R.Ψ k (-1)
  /-- The third corner. -/
  eq_v : v.1 = SymmetricProductSpace.mk fun k => R.Ψ k Complex.I
  /-- The points outside meet every region of the pairs. -/
  meets : ∀ D : Set S, (⋃ k, R.K k)ᶜ ⊆ closure D →
    MeetsEveryRegion (range ∘ a) (range ∘ b) D ∧ MeetsEveryRegion (range ∘ b) (range ∘ c) D ∧
      MeetsEveryRegion (range ∘ a) (range ∘ c) D

variable {t : ℕ} {F : WindingFrame S (t + 1)} {va vb vc : ℝ × ℝ} {γa γb γc : Circle → S}
  {a b c : Fin (t + 1) → Circle → S} {R' : MoveRegions a b c}

/-- **Regions of waves leave everywhere**: at the tunnels they are triangles of three waves, and
at the meridian the pairs of the first family leave by the hypotheses. -/
theorem isReference_of_exits (R : MoveRegions a b c) (hea : a = waveFamily F va γa)
    (heb : b = waveFamily F vb γb) (hec : c = waveFamily F vc γc)
    (hac' : IsCurveFamily a) (hbc' : IsCurveFamily b) (hcc' : IsCurveFamily c)
    (hva : |va.1| + |va.2| ≤ 1 / 4) (hvb : |vb.1| + |vb.2| ≤ 1 / 4)
    (hvc : |vc.1| + |vc.2| ≤ 1 / 4)
    (hind : (vb - va).1 * (vc - va).2 - (vb - va).2 * (vc - va).1 ≠ 0)
    (hγa : MissesTunnels F γa) (hγb : MissesTunnels F γb) (hγc : MissesTunnels F γc)
    (hband : ∀ k, k ≠ F.μ → R.K k ⊆ F.band k '' {p | |p.2| ≤ 1 / 4 ∧
      p.2 ∈ uIcc (wave va p.1) (wave vb p.1) ∧ p.2 ∈ uIcc (wave vb p.1) (wave vc p.1)})
    (hμ : ∀ k, k ≠ F.μ → ∀ p : ℝ × ℝ, |p.2| ≤ 1 / 2 → F.band k p ∉ R.K F.μ)
    (hab : ∀ p ∈ R.K F.μ, p ∉ circleSet a ∪ circleSet b →
      ¬ connectedComponentIn (circleSet a ∪ circleSet b)ᶜ p ⊆ ⋃ k, R.K k)
    (hac : ∀ p ∈ R.K F.μ, p ∉ circleSet a ∪ circleSet c →
      ¬ connectedComponentIn (circleSet a ∪ circleSet c)ᶜ p ⊆ ⋃ k, R.K k)
    {x : Gen a b} {y : Gen b c} {v : Gen a c}
    (hx : x.1 = SymmetricProductSpace.mk fun k => R.Ψ k (-Complex.I))
    (hy : y.1 = SymmetricProductSpace.mk fun k => R.Ψ k (-1))
    (hv : v.1 = SymmetricProductSpace.mk fun k => R.Ψ k Complex.I) :
    R.IsReference x y v := by
  have : T2Space S := F.isOfType.t2Space
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have hcl : ∀ {e : Fin (t + 1) → Circle → S}, IsCurveFamily e →
      ∀ i, IsClosed ((range ∘ e) i) := fun he i => (isCompact_range (he.continuous i)).isClosed
  have hcs : ∀ {e : Fin (t + 1) → Circle → S}, IsCurveFamily e → IsClosed (circleSet e) :=
    fun he => isClosed_iUnion_of_finite fun i => hcl he i
  have hKc : ∀ k, IsClosed (R.K k) := fun k => ((R.region k).region.image_eq ▸
    (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
      (R.region k).region.inv_continuousOn).isClosed
  -- a point of a tunnel in the regions
  have hcoord : ∀ k, k ≠ F.μ → ∀ s r, |r| ≤ 1 / 2 → F.band k (s, r) ∈ ⋃ i, R.K i →
      |r| ≤ 1 / 4 ∧ r ∈ uIcc (wave vb s) (wave vc s) := by
    intro k hk s r hr hm
    obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    rcases eq_or_ne i F.μ with rfl | hiμ
    · exact absurd hi (hμ k hk _ hr)
    obtain ⟨⟨s', r'⟩, ⟨h4, -, hbc⟩, e⟩ := hband i hiμ hi
    have h1 : |r'| < 1 := h4.trans_lt (by norm_num)
    have h2 : |r| < 1 := hr.trans_lt (by norm_num)
    obtain rfl := F.band_disjoint i k (s', r') (s, r) h1 h2 e
    obtain ⟨h3, m, hm'⟩ := (F.isBand i).injective (s', r') (s, r) h1 h2 e
    simp only at h3 hm' hbc h4
    subst h3
    have hw : ∀ d : ℝ × ℝ, wave d s' = wave d s := fun d => by
      have := (periodic_wave d).int_mul (-m) s'
      rw [show s' + ((-m : ℤ) : ℝ) * (2 * π) = s by push_cast; linarith] at this
      exact this.symm
    exact ⟨h4, by rwa [hw, hw] at hbc⟩
  have hwave : ∀ {d : ℝ × ℝ} {γ : Circle → S} {e : Fin (t + 1) → Circle → S},
      |d.1| + |d.2| ≤ 1 / 4 → MissesTunnels F γ → e = waveFamily F d γ → ∀ k, k ≠ F.μ → ∀ s r,
        |r| ≤ 1 / 2 → F.band k (s, r) ∈ circleSet e → r = wave d s := by
    rintro d γ e hd hγ rfl k hk s r hr hm
    obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    exact (eq_wave_of_mem_waveFamily (hd.trans (by norm_num)) hγ hk hr hi).2
  have hu : ∀ e e' : Fin (t + 1) → Circle → S,
      (⋃ i, (range ∘ e) i ∪ (range ∘ e') i) = circleSet e ∪ circleSet e' := fun e e' =>
    iUnion_union_distrib (fun i => range (e i)) fun i => range (e' i)
  refine ⟨hx, hy, hv, fun D hD => ⟨?_, ?_, ?_⟩⟩
  · refine meetsEveryRegion_of_dense (hcl hac') (hcl hbc') (isClosed_iUnion_of_finite hKc) hD
      fun p hp hp' => ?_
    rw [hu] at hp' ⊢
    obtain ⟨k, hk⟩ := mem_iUnion.1 hp
    rcases eq_or_ne k F.μ with rfl | hkμ
    · exact hab p hk hp'
    obtain ⟨⟨s, r⟩, ⟨hr, -, -⟩, rfl⟩ := hband k hkμ hk
    refine not_subset_of_waves (F.isBand k) ((hcs hac').union (hcs hbc')) hva hvb (x := vc) ?_
      (fun s r hr hm => hm.imp (hwave hva hγa hea k hkμ s r hr) (hwave hvb hγb heb k hkμ s r hr))
      (fun s r hr hm => hcoord k hkμ s r hr hm) hr hp'
    intro e
    refine hind ?_
    simp only [Prod.fst_sub, Prod.snd_sub] at e ⊢
    linear_combination e
  · refine meetsEveryRegion_of_triangleRegions (A := ∅)
      (B := circleSet b ∪ circleSet c)
      (fun k => { (R.region k).region with
        side_right := fun q _ h => absurd h (notMem_empty q)
        side_left := fun q hq h => (R.region k).region.side_left q hq (R.other k q hq h) })
      hKc R.disjoint (hcl hbc') (hcl hcc')
      (fun i q hq => Or.inr (hq.imp (fun h => mem_iUnion.2 ⟨i, h⟩)
        fun h => mem_iUnion.2 ⟨i, h⟩)) (fun k => ⟨1, norm_one, fun h => ?_⟩) hD
    have h1 : (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
    rw [hu] at h
    have h' := ((R.region k).region.side_left _ ((R.region k).region.inv_mapsTo h1)
      (R.other k _ ((R.region k).region.inv_mapsTo h1) h)).2
    rw [(R.region k).region.right_inv _ h1] at h'
    norm_num at h'
  · refine meetsEveryRegion_of_dense (hcl hac') (hcl hcc') (isClosed_iUnion_of_finite hKc) hD
      fun p hp hp' => ?_
    rw [hu] at hp' ⊢
    obtain ⟨k, hk⟩ := mem_iUnion.1 hp
    rcases eq_or_ne k F.μ with rfl | hkμ
    · exact hac p hk hp'
    obtain ⟨⟨s, r⟩, ⟨hr, -, -⟩, rfl⟩ := hband k hkμ hk
    refine not_subset_of_waves (F.isBand k) ((hcs hac').union (hcs hcc')) hva hvc (x := vb) ?_
      (fun s r hr hm => hm.imp (hwave hva hγa hea k hkμ s r hr) (hwave hvc hγc hec k hkμ s r hr))
      (fun s r hr hm => ⟨(hcoord k hkμ s r hr hm).1, uIcc_comm (wave vb s) (wave vc s) ▸
        (hcoord k hkμ s r hr hm).2⟩) hr hp'
    intro e
    refine hind ?_
    simp only [Prod.fst_sub, Prod.snd_sub] at e ⊢
    linear_combination -e

omit [RiemannSurface S] in
/-- The regions miss the middle of a band beside the band of the meridian. -/
theorem notMem_beside {G : ℝ × ℝ → S} (hG : IsBand G)
    (hband : ∀ k, k ≠ F.μ → R'.K k ⊆ F.band k '' {p | |p.2| ≤ 1 / 4})
    (hμ : R'.K F.μ ⊆ G '' {p | |p.2| ≤ 1 / 4})
    (hG' : ∀ p : ℝ × ℝ, |p.2| < 1 / 2 → ∀ k, k ≠ F.μ → ∀ u : ℝ × ℝ, |u.2| ≤ 1 / 4 →
      F.band k u ≠ G p) (s r : ℝ) (hr : 1 / 4 < |r|) (hr' : |r| < 1 / 2) :
    G (s, r) ∉ ⋃ k, R'.K k := fun hm => by
  obtain ⟨k, hk⟩ := mem_iUnion.1 hm
  rcases eq_or_ne k F.μ with rfl | hkμ
  · obtain ⟨u, hu, e⟩ := hμ hk
    have h2 : u.2 = r := (hG.injective u (s, r) (hu.trans_lt (by norm_num))
      (hr'.trans (by norm_num)) e).1
    rw [← h2] at hr
    exact hr.not_ge hu
  · obtain ⟨u, hu, e⟩ := hband k hkμ hk
    exact hG' (s, r) hr' k hkμ u hu e

omit [RiemannSurface S] in
/-- A point of the band of the meridian is in no region of a tunnel. -/
theorem notMem_tunnel (hband : ∀ k, k ≠ F.μ → R'.K k ⊆ F.band k '' {p | |p.2| ≤ 1 / 4})
    {p : ℝ × ℝ} (hp : |p.2| < 1) {k : Fin (t + 1)} (hk : k ≠ F.μ) :
    F.band F.μ p ∉ R'.K k := fun hm => by
  obtain ⟨u, hu, e⟩ := hband k hk hm
  exact hk (F.band_disjoint k F.μ u p (hu.trans_lt (by norm_num)) hp e)

/-- **A connected set off the three families that meets a region is inside it.** -/
theorem subset_interior {d : ℕ} {a b c : Fin d → Circle → S} (R : MoveRegions a b c)
    (k : Fin d) {C : Set S} (hC : IsPreconnected C)
    (hoff : ∀ p ∈ C, p ∉ circleSet a ∪ circleSet b ∪ circleSet c) {p : S} (hp : p ∈ C)
    (hpK : p ∈ R.K k) : ∀ q ∈ C, ∃ z : ℂ, ‖z‖ < 1 ∧ R.Ψ k z = q := by
  have hR := (R.region k).region
  have hKc : IsClosed (R.K k) := (hR.image_eq ▸
    (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hR.inv_continuousOn).isClosed
  have hball : ∀ q ∈ C, q ∈ R.K k → ‖R.Φ k q‖ < 1 := fun q hq hqK => by
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 (hR.mapsTo hqK)) fun hn => hoff q hq ?_
    obtain ⟨ha, hb, hc⟩ := (R.region k).hasFactorTurns.mem hn
    rw [hR.left_inv q hqK] at ha hb hc
    rcases le_total 0 (R.Φ k q).re with hre | hre
    · exact Or.inl (Or.inl (mem_iUnion.2 ⟨k, ha hre⟩))
    rcases le_total (R.Φ k q).im 0 with him | him
    · exact Or.inl (Or.inr (mem_iUnion.2 ⟨k, hb hre him⟩))
    · exact Or.inr (mem_iUnion.2 ⟨k, hc hre him⟩)
  have hint : ∀ q ∈ C, q ∈ R.K k → q ∈ interior (R.K k) := fun q hq hqK => by
    rw [← hR.left_inv q hqK]
    exact (hR.mem_interior_of_ball (hball q hq hqK)).1
  have hsub : C ⊆ interior (R.K k) := hC.subset_left_of_subset_union isOpen_interior
    hKc.isOpen_compl (disjoint_compl_right.mono_left interior_subset)
    (fun q hq => (em (q ∈ R.K k)).imp (hint q hq) id) ⟨p, hp, hint p hp hpK⟩
  exact fun q hq => ⟨R.Φ k q, hball q hq (interior_subset (hsub hq)),
    hR.left_inv q (interior_subset (hsub hq))⟩

namespace IsReference

variable {N : ℕ} {M : MultiDiagram N} {i j l : Fin N}

/-- **The odd count at reference regions**, in an admissible diagram with its basepoints out of
them. -/
theorem hasOddCountAt {R : MoveRegions (M.curve i) (M.curve j) (M.curve l)}
    {x : M.Generator i j} {y : M.Generator j l} {v : M.Generator i l}
    (hR : R.IsReference x y v) (Δ : MultiAnalyticData M) (hadm : M.IsAdmissible)
    (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (hw : ∀ m k, M.w m ∉ R.K k) :
    Surgery.HasOddCountAt Δ i j l x.1 y.1 v.1 R.testSet := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨hfred, hindex⟩ := Δ.hasTriangleFredholm_and_index_complexStructurePath
    (p := (3 : ℝ≥0∞)) (by norm_num) ENNReal.ofNat_ne_top hij hjl hil 1
  have hKc : ∀ k, IsClosed (R.K k) := fun k => ((R.region k).region.image_eq ▸
    (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
      (R.region k).region.inv_continuousOn).isClosed
  have hdense : (⋃ k, R.K k)ᶜ ⊆ closure R.testSet :=
    (MultiAnalyticData.compl_subset_closure_offRegions (M := M) hKc).trans (closure_mono fun p hp =>
      ⟨fun h => (mem_iUnion.1 h).elim hp.2,
        fun h => h.elim (fun h => h.elim (hp.1 i) (hp.1 j)) (hp.1 l)⟩)
  obtain ⟨h₁, h₂, h₃⟩ := hR.meets _ hdense
  refine hasTranslateCounts_of_fredholm (by norm_num) ENNReal.ofNat_ne_top Δ hij hjl hil hfred
    hindex hadm x y v R.testSet ⟨1, R.K, R.E, R.Φ, R.Ψ, R.φ, R.region, R.disjoint, R.other,
      hR.eq_x, hR.eq_y, hR.eq_v, hdense, fun p hp => hp.2,
      fun p hp k h => hp.1 (mem_iUnion.2 ⟨k, h⟩)⟩ ?_ h₁ h₂ h₃
  rintro _ ⟨m, rfl⟩
  refine ⟨fun h => (mem_iUnion.1 h).elim (hw m), fun h => ?_⟩
  have hout : ∀ c, M.w m ∉ circleSet (M.curve c) := fun c hc =>
    M.w_notMem_familySet m (mem_iUnion.2 ⟨c, hc⟩)
  exact h.elim (fun h => h.elim (hout i) (hout j)) (hout l)

/-- **One generic family for finitely many reference regions**: near the complex structure every
generic set holds a family with non-negative multiplicities and an odd count at each. -/
theorem exists_nhds_forall_generic {M : MultiDiagram 4} {i j l : Fin 4} {κ : Type*} [Finite κ]
    {R : κ → MoveRegions (M.curve i) (M.curve j) (M.curve l)}
    {x : κ → M.Generator i j} {y : κ → M.Generator j l} {v : κ → M.Generator i l}
    (hR : ∀ o, (R o).IsReference (x o) (y o) (v o)) (Δ : MultiAnalyticData M)
    (hadm : M.IsAdmissible) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hw : ∀ o m k, M.w m ∉ (R o).K k) :
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace M.Surface M.d)),
      Plus.MeetsGeneric Δ O i j l hij hjl hil fun _ _ _
        (L : ℂ → ∀ p : SymmetricProductSpace M.Surface M.d,
          TangentSpace 𝓘(ℝ, Fin M.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) p) =>
        (∀ a b c (s : Weighted.Triangle (M.curve i) (M.curve j) (M.curve l) L a b c)
          (p : M.Surface),
          p ∉ circleSet (M.curve i) ∪ circleSet (M.curve j) ∪ circleSet (M.curve l) →
            ∀ n, IsTriangleMultiplicity p s.1.1 n → 0 ≤ n) ∧
        ∀ o, Odd (Nat.card {s : Weighted.Triangle (M.curve i) (M.curve j) (M.curve l) L
            (x o) (y o) (v o) // ∀ p ∈ (R o).testSet, IsTriangleMultiplicity p s.1.1 0}) := by
  obtain ⟨_, hJ₀⟩ := Δ.exists_isNearlySymmetric
  obtain ⟨O, hO, h⟩ := FloerAnalysis.exists_nhds_forall_generic (hJ₀ i j).1 (hJ₀ j l).1
    (Q := fun L => ∀ o,
      Odd (trianglesVanishingAt M i j l L (x o).1 (y o).1 (v o).1 (R o).testSet).ncard)
    fun J hJ hlim K hK hKlim => eventually_all.2 fun o =>
      (hR o).hasOddCountAt Δ hadm hij hjl hil (hw o) J hJ hlim K hK hKlim
  refine ⟨O, hO, fun J₁ m₁ J₂ m₂ J₃ m₃ p₁ p₂ p₃ P hP => ?_⟩
  obtain ⟨L, ⟨hPL, T, hfam⟩, hL⟩ := h J₁ m₁ J₂ m₂ J₃ m₃ p₁ p₂ p₃
    (fun L => P L ∧ ∃ T, IsTriangleFamily (range ∘ M.curve i) (range ∘ M.curve j)
      (range ∘ M.curve l) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ T L) fun T hT => by
    obtain ⟨hne, G, hG, hGd, hGP⟩ := hP T hT
    exact ⟨hne, G, hG, hGd, fun J hJ => ⟨hGP J hJ, T, J.2⟩⟩
  refine ⟨L, hPL, fun a b c s p hp n hn => ?_, fun o => ?_⟩
  · obtain ⟨g, -, hnn, hg⟩ := HS.exists_nonneg_domain_of_mem_triangleModuli Δ hfam s.2.2
    simp only [mem_union, not_or] at hp
    rw [(hg p hp.1.1 hp.1.2 hp.2 n).1 hn]
    exact hnn p ⟨⟨trivial, fun h => h.elim hp.1.1 hp.1.2⟩, hp.2⟩
  · rw [natCard_triangles_vanishing hij hjl hil]
    exact hL o

end IsReference

end MoveRegions

section Translates

variable {t : ℕ} {F : WindingFrame S (t + 1)} {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y]
  {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K} {φT : Fin t → E3 → Y} {ι : S → Y} {a₀ δ₀ : ℝ}
  {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ : ℝ} {γ δ : Circle → S}

omit [RiemannSurface S] in
/-- **The translates are straight in the middle quarter** of the band of the meridian. -/
theorem IsTwistedSystem.band_mem_translates
    (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ) {s r r' : ℝ} (hr : |r| ≤ 1 / 4)
    (hr' : |r'| ≤ 1 / 4) (hm : F.band F.μ (s, r) ∈ circleSet (fractionalFamily F δ)) :
    F.band F.μ (s, r') ∈ circleSet (fractionalFamily F δ) := by
  rw [← waveFamily_translate] at hm ⊢
  obtain ⟨i, hi⟩ := mem_iUnion.1 hm
  rcases eq_or_ne i F.μ with rfl | hiμ
  · rw [waveFamily_self] at hi
    obtain ⟨j, hj⟩ := (D.second.curve.band_mem_middle_iff D.second.strands D.second.frame
      D.second.injective (hr.trans (by norm_num))).1 hi
    refine mem_iUnion.2 ⟨F.μ, ?_⟩
    rw [waveFamily_self]
    exact (D.second.curve.band_mem_middle_iff D.second.strands D.second.frame
      D.second.injective (hr'.trans (by norm_num))).2
      ⟨j, by rw [hj, twistLevel_middle (abs_le.1 hr), twistLevel_middle (abs_le.1 hr')]⟩
  · obtain ⟨u, hu⟩ := hi
    obtain ⟨x, rfl⟩ := Circle.exp_surjective u
    rw [waveFamily_exp _ _ hiμ] at hu
    exact absurd (F.band_disjoint i F.μ _ _ (((abs_wave_le _ x).trans
      (show |((1 / 4 : ℝ), (0 : ℝ)).1| + |((1 / 4 : ℝ), (0 : ℝ)).2| ≤ 1 / 2 by norm_num)).trans_lt
        (by norm_num)) (hr.trans_lt (by norm_num)) hu) hiμ

end Translates

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
