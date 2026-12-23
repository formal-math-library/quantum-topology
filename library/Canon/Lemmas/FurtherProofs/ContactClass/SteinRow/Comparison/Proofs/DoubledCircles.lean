/-
Circles on the surface of a book that bound discs of the tunnels and leave a band of the meridian.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.Hairpins
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.UpperGraph

/-!
# Doubled arcs on the surface of a book

Over every tunnel of the surface of a book a circle leads along the top and back along the bottom.
It crosses the last lower circle in the gap beside the meridian only, and misses the longitude and
the rest of the band of the meridian.

## Main results

* `FurtherProofs.ContactClass.BookFrame.IsFrame.exists_circles_of_mem`: circles on the surface
  from circles on the tube with tunnels.
* `FurtherProofs.ContactClass.BookFrame.IsFrame.exists_doubledCircles`: the circles.
-/

open Set Filter Function Topology Manifold3 FloerAnalysis FloerAnalysis.Surgery HeegaardFloer Metric
open FarFloer.LensSpace Diag
open Isotopy (IsBand)
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass.BookFrame

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ} {B : BookFrame S} {F : WindingFrame B.Surface (B.number + 1)}

/-- The side of a tunnel off its ends misses the torus. -/
theorem tunnel_notMem_torus (B : BookFrame S) (j : Fin B.number) {t : ℝ} (ht : |t| < 1)
    (u : Circle) (p : ℝ × ℝ) : B.tunnel j (sidePoint t u) ≠ rimPoint B.tube p := fun e => by
  have hm : B.tunnel j (sidePoint t u) ∈ B.tube.boundaryTorus 0 := by
    rw [e]
    exact B.tube.apply_mem_boundaryTorus_iff.2 ⟨rfl, by rw [norm_neg, Circle.norm_coe]⟩
  rw [← mem_preimage, preimage_boundaryTorus B.isPageTunnels.isTunnelCharts, mem_ofPred_eq,
    sidePoint_two] at hm
  exact ht.ne hm

/-- A point of the side of a tunnel determines the tunnel, the height and the angle. -/
theorem eq_of_tunnel_eq (B : BookFrame S) {i j : Fin B.number} {t t' : ℝ} (ht : |t| ≤ 1)
    {u u' : Circle} (e : B.tunnel i (sidePoint t u) = B.tunnel j (sidePoint t' u')) :
    i = j ∧ t = t' ∧ u = u' := by
  obtain rfl : i = j := by
    by_contra hne
    exact disjoint_left.1 (B.isPageTunnels.isTunnelCharts.2.1 hne) (mem_range_self _) ⟨_, e.symm⟩
  exact ⟨rfl, sidePoint_injective ht ((B.isPageTunnels.isTunnelCharts.1 i).2 e)⟩

/-- The surface is embedded. -/
theorem isEmbedding_inclusion (B : BookFrame S) : IsEmbedding B.inclusion := by
  have : CompactSpace B.Surface := B.toLevel.symm.toHomeomorph.compactSpace
  have := X.t2Space
  exact (((contMDiff_level B.isCollar.isLocalDiffeomorph).continuous.comp
    B.toLevel.continuous).isClosedEmbedding B.injective_inclusion).isEmbedding

/-- The torus in both coordinates. -/
theorem backTube_eq_rimPoint (B : BookFrame S) (a s : ℝ) :
    backTube B.tube 0 (a, (Circle.exp s : ℂ)) = rimPoint B.tube (a, -s) := by
  rw [backTube_apply, rimPoint, ← Circle.coe_inv_eq_conj, ← Circle.exp_neg]

/-- The angle of the pages on the torus. -/
theorem angle_rimPoint (B : BookFrame S) (p : ℝ × ℝ) :
    ρ (rimPoint B.tube p) = -(Circle.exp p.2 : ℂ) := by
  rw [rimPoint, B.isPageTunnels.angle_tube _ _ (neg_ne_zero.2 (Circle.coe_ne_zero _)), norm_neg,
    Circle.norm_coe, Complex.ofReal_one, div_one]

/-- The tunnels do not stand on the torus beside the meridian. -/
theorem notMem_feet_of_abs_le {δ : ℝ} {σ : ℝ × ℝ → ℝ}
    (hT : IsTubeFrame (backTube B.tube) B.tunnel B.inclusion F B.place δ σ) (p : ℝ × ℝ)
    (hp : |p.1 - (B.place + δ / 32)| ≤ 2 * (15 / 32 * δ)) :
    rimPoint B.tube p ∉ ⋃ i, B.tunnel i '' closedFeet := by
  have hδ := hT.pos
  have h1 := hT.band_notMem_feet p.1 (-p.2) (by
    rw [abs_le] at hp ⊢
    constructor <;> linarith)
  rwa [B.backTube_eq_rimPoint, neg_neg] at h1

/-- **Circles on the surface of a book** from circles on the tube with tunnels that stay on one half
of the torus, off the band of the meridian, and cross the page on the torus only in the gap beside
the meridian. -/
theorem IsFrame.exists_circles_of_mem (hF : B.IsFrame F) {δ : ℝ} {σ : ℝ × ℝ → ℝ}
    (hT : IsTubeFrame (backTube B.tube) B.tunnel B.inclusion F B.place δ σ)
    {e : Fin B.number → Circle → X.carrier} (he : ∀ j, IsEmbedding (e j))
    (hed : Pairwise fun i j => Disjoint (range (e i)) (range (e j)))
    (hfr : ∀ j z, e j z ∈ frontier (tunnelBody B.tube B.tunnel))
    (hdisc : ∀ j, Bridge.BoundsSingularDisc (tunnelBody B.tube B.tunnel) (range (e j)))
    (hmem : ∀ j, ∀ x ∈ range (e j), (∃ p : ℝ × ℝ,
      p.1 ∈ Ioo (B.place + δ / 32) (B.place + δ / 32 + 2 * π - 2 * (15 / 32 * δ)) ∧
        p.2 ∈ Ioo (-(π / 2)) (π / 2) ∧ (p.2 = 0 → p.1 < B.place + δ / 32 + 15 / 32 * δ) ∧
          x = rimPoint B.tube p) ∨
      ∃ i, ∃ t : ℝ, ∃ u : Circle, |t| < 1 ∧ (u : ℂ).re ≠ 0 ∧ x = B.tunnel i (sidePoint t u)) :
    ∃ a : Fin B.number → Circle → B.Surface, (∀ j, B.inclusion ∘ a j = e j) ∧
      (∀ j, IsEmbedding (a j)) ∧ (Pairwise fun i j => Disjoint (range (a i)) (range (a j))) ∧
      (∀ j, Bridge.BoundsSingularDisc (tunnelBody (backTube B.tube) B.tunnel)
        (B.inclusion '' range (a j))) ∧
      (∀ j, Disjoint (range (a j)) (range F.long)) ∧
      (∀ j s, ∀ t ∈ Icc (-(1 / 32) : ℝ) (7 / 8), F.band F.μ (s, t) ∉ range (a j)) ∧
      ∀ j, range (a j) ∩ range (F.lower (Fin.last B.number)) ⊆
        (fun t => F.band F.μ (0, t)) '' Ioo (-(1 / 2)) (-(1 / 32)) := by
  have h := B.isPageTunnels
  have hp := Real.pi_pos
  obtain ⟨b, hb⟩ : ∃ b, b = B.place + δ / 32 := ⟨_, rfl⟩
  rw [← hb] at hmem
  have hδ := hT.pos
  have hbody : tunnelBody (backTube B.tube) B.tunnel = tunnelBody B.tube B.tunnel := by
    rw [tunnelBody, tunnelBody, closedTube_backTube]
  have hlift : ∀ j z, ∃ x, B.inclusion x = e j z := fun j z => by
    have h1 := hfr j z
    rw [← hbody, ← B.isCollar.range_level] at h1
    obtain ⟨y, hy⟩ := h1
    exact ⟨B.toLevel.symm y, (congrArg _ (B.toLevel.apply_symm_apply y)).trans hy⟩
  choose a ha using hlift
  have hae : ∀ j, B.inclusion ∘ a j = e j := fun j => funext (ha j)
  have har : ∀ j x, x ∈ range (a j) ↔ B.inclusion x ∈ range (e j) := fun j x => by
    rw [← hae, range_comp, B.injective_inclusion.mem_set_image]
  have hband : ∀ q : ℝ × ℝ, |q.2| < 1 →
      B.inclusion (F.band F.μ q) = rimPoint B.tube (B.place - δ * q.2, -σ q) := fun q hq => by
    rw [hT.level_band q hq, B.backTube_eq_rimPoint]
  refine ⟨a, hae, fun j => ?_, fun i j hij => ?_, fun j => ?_, fun j => ?_, fun j s t ht hm => ?_,
    fun j => ?_⟩
  · exact (B.isEmbedding_inclusion.of_comp_iff).1 (hae j ▸ he j)
  · exact disjoint_left.2 fun x hi hj =>
      disjoint_left.1 (hed hij) ((har i x).1 hi) ((har j x).1 hj)
  · rw [← range_comp, hae, hbody]
    exact hdisc j
  · refine disjoint_left.2 fun x hj hl => ?_
    obtain ⟨c, hc⟩ : B.inclusion x ∈ range fun c : ℝ =>
        backTube B.tube 0 (c, (Circle.exp F.s₀ : ℂ)) := hT.level_long ▸
      (hl.imp fun u hu => congrArg B.inclusion hu :)
    have hs := hF.s₀_eq ▸ B.isUpperBands.angle_mem
    simp only [B.backTube_eq_rimPoint] at hc
    rcases hmem j _ ((har j x).1 hj) with ⟨p, -, hp2, -, e⟩ | ⟨i, t, u, ht, -, e⟩
    · have h1 := pageAngle_rimPoint h (p := p) ⟨by linarith [hp2.1], by linarith [hp2.2]⟩
      rw [← e, ← hc, pageAngle_rimPoint h ⟨by linarith [hs.2], by linarith [hs.1]⟩] at h1
      linarith [hs.1, hp2.1]
    · exact B.tunnel_notMem_torus i ht _ _ (e.symm.trans hc.symm)
  · have ht1 : |t| < 1 := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rcases hmem j _ ((har j _).1 hm) with ⟨p, hp1, -, -, e⟩ | ⟨i, t', u, ht', -, e⟩
    · rw [hband _ ht1] at e
      obtain ⟨-, -, k, hk⟩ := B.tube.injective e
      simp only at hk
      have h1 : δ * t ≤ δ * (7 / 8) := mul_le_mul_of_nonneg_left ht.2 hδ.le
      have h2 : δ * -(1 / 32) ≤ δ * t := mul_le_mul_of_nonneg_left ht.1 hδ.le
      have h3 : (-1 : ℝ) < k := by
        by_contra! hn
        nlinarith [hp1.1, hp1.2]
      have h4 : (k : ℝ) < 0 := by
        by_contra! hn
        nlinarith [hp1.1, hp1.2]
      have h5 : -1 < k := by exact_mod_cast h3
      have h6 : k < 0 := by exact_mod_cast h4
      omega
    · exact B.tunnel_notMem_torus i ht' _ _ (e.symm.trans (hband _ ht1))
  · rintro x ⟨hj, hl⟩
    rw [hF.mem_last_iff] at hl
    rcases hmem j _ ((har j x).1 hj) with ⟨p, hp1, hp2, hp0, e⟩ | ⟨i, t, u, ht, hu, e⟩
    · rw [e, B.angle_rimPoint, neg_inj, Circle.coe_eq_one] at hl
      have h1 : p.2 = 0 := by
        rw [← Circle.arg_exp (x := p.2) (by linarith [hp2.1]) (by linarith [hp2.2]), hl,
          Circle.coe_one, Complex.arg_one]
      have h2 : (B.place - p.1) / δ ∈ Ioo (-(1 / 2) : ℝ) (-(1 / 32)) := by
        constructor
        · rw [lt_div_iff₀ hδ]
          linarith [hp0 h1]
        · rw [div_lt_iff₀ hδ]
          linarith [hp1.1]
      have h3 : |(B.place - p.1) / δ| < 1 := abs_lt.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩
      refine ⟨_, h2, B.injective_inclusion ?_⟩
      have h4 : F.band F.μ (0, (B.place - p.1) / δ) ∈ range (F.lower (Fin.last B.number)) := by
        rw [(F.isRadial F.μ).mem_iff _ _ h3, ← (F.isRadial F.μ).mem_iff _ (0, 0) (by simp),
          hF.mem_last_iff, hband _ (by simp), B.angle_rimPoint, hT.angle_zero]
        simp
      rw [hF.mem_last_iff, hband _ h3, B.angle_rimPoint, neg_inj, Circle.coe_eq_one] at h4
      simp only at h4
      have h5 : B.place - δ * ((B.place - p.1) / δ) = p.1 := by
        field_simp
        ring
      rw [e, hband _ h3]
      simp only [rimPoint, h4, h5, h1, Circle.exp_zero]
    · rw [e] at hl
      exact absurd ((B.angle_sidePoint_eq_neg_one_iff i ht.le _).1 hl) hu

/-- **Doubled arcs on the surface of a book.** -/
theorem IsFrame.exists_doubledCircles (hF : B.IsFrame F) {g : Fin B.number → ℝ → ℝ}
    (hgc : ∀ j, Continuous (g j)) (hg0 : ∀ j t, |t| = 1 → g j t = 0)
    (hg1 : ∀ j t, |t| ≤ 1 → |g j t| < π / 2) :
    ∃ a : Fin B.number → Circle → B.Surface, (∀ j, IsEmbedding (a j)) ∧
      (Pairwise fun i j => Disjoint (range (a i)) (range (a j))) ∧
      (∀ j, Bridge.BoundsSingularDisc (tunnelBody (backTube B.tube) B.tunnel)
        (B.inclusion '' range (a j))) ∧
      (∀ j, Disjoint (range (a j)) (range F.long)) ∧
      (∀ j s, ∀ t ∈ Icc (-(1 / 32) : ℝ) (7 / 8), F.band F.μ (s, t) ∉ range (a j)) ∧
      (∀ j, range (a j) ∩ range (F.lower (Fin.last B.number)) ⊆
        (fun t => F.band F.μ (0, t)) '' Ioo (-(1 / 2)) (-(1 / 32))) ∧
      ∀ (i j : Fin B.number) (t : ℝ) (u : Circle) (x : B.Surface), |t| < 1 → 0 ≤ (u : ℂ).re →
        B.inclusion x = B.tunnel i (sidePoint t u) →
          (x ∈ range (a j) ↔ i = j ∧ u = Circle.exp (g j t)) := by
  obtain ⟨δ, σ, hT⟩ := hF.exists_isTubeFrame
  obtain ⟨e, he, hed, hfr, hdisc, hup, hmem⟩ := exists_doubledArcs B.isPageTunnels
    (mul_pos (by norm_num) hT.pos) (notMem_feet_of_abs_le hT) hgc hg0 hg1
  have hcos : ∀ j (t : ℝ), |t| < 1 → 0 < Real.cos (g j t) := fun j t ht =>
    Real.cos_pos_of_mem_Ioo (abs_lt.1 (hg1 j t ht.le))
  obtain ⟨a, hae, ha, had, hd, hlong, hband, hlast⟩ := hF.exists_circles_of_mem hT he hed hfr hdisc
    fun j x hx => (hmem j x hx).imp_right fun ⟨t, s, ht, hs, e⟩ => ⟨j, t, _, ht, by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
      rcases hs with rfl | rfl
      · exact (hcos j t ht).ne'
      · rw [Real.cos_pi_sub]
        exact (neg_neg_of_pos (hcos j t ht)).ne, e⟩
  refine ⟨a, ha, had, hd, hlong, hband, hlast, fun i j t u x ht hu hx => ?_⟩
  rw [← B.injective_inclusion.mem_set_image, ← range_comp, hae, hx]
  refine ⟨fun hm => ?_, ?_⟩
  · rcases hmem j _ hm with ⟨p, -, -, -, e⟩ | ⟨t', s, ht', hs, e⟩
    · exact absurd e (B.tunnel_notMem_torus i ht u p)
    · obtain ⟨rfl, rfl, rfl⟩ := B.eq_of_tunnel_eq ht.le e
      refine ⟨rfl, ?_⟩
      rcases hs with rfl | rfl
      · rfl
      · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_pi_sub, neg_nonneg] at hu
        exact absurd hu (hcos i t ht).not_ge
  · rintro ⟨rfl, rfl⟩
    exact hup i t ht

end FurtherProofs.ContactClass.BookFrame

end
