/-
A parametrisation of the middle level by the chart at the puncture and the arcs.
-/
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.TorusSpokes
import Canon.Lemmas.Jordan.DiscNormal
import Canon.Lemmas.FurtherProofs.BorderedMoves.Proofs.PolygonExtension
import Canon.Lemmas.FurtherProofs.BorderedMoves.Proofs.SpokeGerm

/-!
# The parametrisation along the arcs

When a map carries the surface of a diagram less its α-circles openly and injectively into a closed
surface whose genus is at most that of the pointed matched circle, that closed surface is
parametrised by the surface of the circle: near the centre by the conjugated chart at the
puncture, scaled, and with the cores on the arcs.

## Main results

* `FurtherProofs.exists_spokeParametrisation`.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Filter Metric Function Topology BorderedFloer BorderedFloer.PointedMatchedCircle
  FloerTheory.BorderedMoves FloerTheory.BorderedUniqueness

noncomputable section

namespace FurtherProofs

variable {k : ℕ}

/-- The disc of radius nine tenths is shrunk to half the radius along the radii. -/
theorem exists_rescale (Z : PointedMatchedCircle k) : ∃ D : Z.Surface ≃ₜ Z.Surface,
    (∀ z : ℂ, ‖z‖ ≤ 9 / 10 → D (Z.planePoint z) = Z.planePoint (((5 / 9 : ℝ) : ℂ) * z)) ∧
    ∀ u : ℂ, ‖u‖ = 1 → (fun r : ℝ => D (Z.planePoint (r * u))) '' Icc (1 / 2) 1 =
      (fun r : ℝ => Z.planePoint (r * u)) '' Icc (5 / 18) 1 := by
  set μ := Jordan.radialProfile (9 / 10) (1 / 2) 1
  set ν := Jordan.radialProfile (1 / 2) (9 / 10) 1
  have h1 : (0 : ℝ) < 9 / 10 := by norm_num
  have h2 : (9 / 10 : ℝ) < 1 := by norm_num
  have h3 : (0 : ℝ) < 1 / 2 := by norm_num
  have h4 : (1 / 2 : ℝ) < 1 := by norm_num
  have hμ0 : μ 0 = 0 := (Jordan.radialProfile_of_le h1.le).trans (mul_zero _)
  have hν0 : ν 0 = 0 := (Jordan.radialProfile_of_le h3.le).trans (mul_zero _)
  set Φ : ℂ ≃ₜ ℂ := Schoenflies.radialHomeo 0 μ ν (Jordan.continuous_radialProfile h1 h2)
    (Jordan.continuous_radialProfile h3 h4) hμ0 hν0
    (fun s hs => Jordan.radialProfile_nonneg h1 h2 h3 h4 hs)
    (fun s hs => Jordan.radialProfile_nonneg h3 h4 h1 h2 hs)
    (fun s _ => Jordan.radialProfile_radialProfile h1 h2 h3 h4 s)
    (fun s _ => Jordan.radialProfile_radialProfile h3 h4 h1 h2 s)
  have hΦ : ∀ z, Φ z = (μ ‖z‖ / ‖z‖) • z := fun z => by
    show Schoenflies.radialFun 0 μ z = _
    simp [Schoenflies.radialFun]
  obtain ⟨D, hD⟩ := FloerTheory.BorderedSides.exists_discHomeomorph Z Φ fun z hz => by
    rw [hΦ, show μ ‖z‖ = ‖z‖ from Jordan.radialProfile_of_ge h2 hz, div_self (by linarith),
      one_smul]
  have hrad : ∀ u : ℂ, ‖u‖ = 1 → ∀ r ∈ Icc (0 : ℝ) 1,
      D (Z.planePoint (r * u)) = Z.planePoint ((μ r : ℝ) * u) := fun u hu r hr => by
    have hn : ‖(r : ℂ) * u‖ = r := by
      rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.1]
    rw [hD _ (hn.trans_le hr.2), hΦ, hn]
    rcases hr.1.eq_or_lt with rfl | h0
    · simp [hμ0]
    · rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ h0.ne']
  refine ⟨D, fun z hz => ?_, fun u hu => ?_⟩
  · rw [hD z (by linarith), hΦ, show μ ‖z‖ = 1 / 2 / (9 / 10) * ‖z‖ from
      Jordan.radialProfile_of_le hz]
    rcases eq_or_ne z 0 with rfl | h0
    · simp
    · rw [mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 h0), Complex.real_smul]
      norm_num
  · ext x
    constructor
    · rintro ⟨r, hr, rfl⟩
      refine ⟨μ r, ?_, (hrad u hu r ⟨by linarith [hr.1], hr.2⟩).symm⟩
      simp only [μ, Jordan.radialProfile]
      split_ifs <;> constructor <;> linarith [hr.1, hr.2]
    · rintro ⟨r, hr, rfl⟩
      have hν : ν r ∈ Icc (1 / 2 : ℝ) 1 := by
        simp only [ν, Jordan.radialProfile]
        split_ifs <;> constructor <;> linarith [hr.1, hr.2]
      refine ⟨ν r, hν, ?_⟩
      simp only [hrad u hu _ ⟨by linarith [hν.1], hν.2⟩, μ, ν,
        Jordan.radialProfile_radialProfile h3 h4 h1 h2]

/-- The core of a handle by radii. -/
theorem handleCore_eq_iUnion (Z : PointedMatchedCircle k) (i : Fin (2 * k)) :
    Surface.handleCore Z i = ⋃ q : {q // Z.matching q = i},
      (fun r : ℝ => Z.planePoint (r * Complex.exp (midAngle q.1 * Complex.I))) ''
        Icc (1 / 2) 1 := by
  have h : ∀ q : Fin (4 * k), ∀ r ∈ Icc (1 / 2 : ℝ) 1,
      Surface.polar Z r (((q : ℝ) + 1 / 2) / (4 * k)) =
        Z.planePoint (r * Complex.exp (midAngle q * Complex.I)) := fun q r hr => by
    rw [Z.polar_eq_planePoint ⟨by linarith [hr.1], hr.2⟩, midAngle, mul_div_assoc]
  ext x
  simp only [mem_iUnion, Subtype.exists]
  constructor
  · rintro ⟨q, r, hq, hr, rfl⟩
    exact ⟨q, hq, r, hr, (h q r hr).symm⟩
  · rintro ⟨q, hq, r, hr, rfl⟩
    exact ⟨q, r, hq, hr, (h q r hr).symm⟩

/-- **The parametrisation along the arcs.** -/
theorem exists_spokeParametrisation {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)
    (hang : ∀ q, H.angle q = -midAngle q) {M : Type} [TopologicalSpace M] {g : ℕ}
    (hM : _root_.Surface.IsOfType M g 0 0) (hg : g ≤ k) {sh : H.Surface → M}
    (hsh : IsOpenEmbedding ((⋃ i, range (H.alpha i))ᶜ.domRestrict sh)) :
    ∃ ε ∈ Ioc (0 : ℝ) 1, ∃ ψ : Z.Surface ≃ₜ M,
      (∀ z : ℂ, ‖z‖ ≤ 9 / 10 → ψ (Z.planePoint z) = sh (H.endChart.symm ((ε : ℂ) * conj z))) ∧
      ∀ i, ψ '' Surface.handleCore Z i =
        sh '' range (H.arc i) \ sh '' (H.endChart.symm '' ball 0 (ε / 2)) := by
  set S := (⋃ i, range (H.alpha i))ᶜ
  have hi : InjOn sh S := fun a ha b hb h =>
    congrArg Subtype.val (hsh.injective (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) h)
  have hcs : ContinuousOn sh S := continuousOn_iff_continuous_domRestrict.2 hsh.continuous
  have hsurj : ∀ i, ∃ p, Z.matching p = i := fun i => by
    obtain ⟨p, hp⟩ := Finset.card_pos.1 (by rw [Z.card_fiber i]; norm_num :
      0 < (Finset.univ.filter fun x => Z.matching x = i).card)
    exact ⟨p, (Finset.mem_filter.1 hp).2⟩
  choose foot hfoot using hsurj
  let A : AlphaSystem H := AlphaSystem.mk' ⟨one_pos, le_rfl⟩ (AlphaCurves.self H)
  obtain ⟨ε₀, ⟨O, f, hf⟩, hε₀⟩ :=
    ((exists_isSpokeGerm hang A hfoot).and (Ioo_mem_nhdsGT one_pos)).exists
  obtain ⟨ψ₀, hψ₀⟩ := exists_homeomorph_of_radii Z hM hg hf.isOpen hf.subset (f := sh ∘ f)
    (hcs.comp hf.continuousOn hf.mapsTo) fun x hx y hy h =>
      hf.injOn hx hy (hi (hf.mapsTo hx) (hf.mapsTo hy) h)
  have hrad : ∀ x ∈ Z.radii (1 / 2), ψ₀ x = sh (f x) := hψ₀.self_of_nhdsSet
  have hdisc : ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ψ₀ (Z.planePoint z) = sh (H.endChart.symm (ε₀ * conj z)) :=
    fun z hz => by
      have hz' := mem_closedBall_zero_iff.2 hz
      rw [hrad _ (Or.inl (mem_image_of_mem _ hz')), hf.disc.self_of_nhdsSet z hz']
  have harc : ∀ i, range (H.arc i) ⊆ S := fun i x hx hA => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hA
    exact disjoint_left.1 ((H.arc_spec.1 i).2.2.2 j) hx hj
  have hend : ∀ ε ≤ (1 : ℝ), endDisc H ε ⊆ S := fun ε hε x hx hA => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hA
    exact disjoint_left.1 (H.circle_spec.2.1 j).2 hj (endDisc_subset_source hε hx)
  obtain ⟨D, hD, hDr⟩ := exists_rescale Z
  refine ⟨5 / 9 * ε₀, ⟨by linarith [hε₀.1], by linarith [hε₀.2]⟩, D.trans ψ₀, fun z hz => ?_,
    fun i => ?_⟩
  · rw [Homeomorph.trans_apply, hD z hz, hdisc, map_mul, Complex.conj_ofReal, ← mul_assoc,
      mul_comm (ε₀ : ℂ), ← Complex.ofReal_mul]
    rw [norm_mul, Complex.norm_real]
    norm_num
    linarith
  have hdir : ∀ q, ∀ r : ℝ, conj ((r : ℂ) * Complex.exp (midAngle q * Complex.I)) =
      r * Complex.exp (H.angle q * Complex.I) := fun q r => by
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, hang q]
    simp
  have hL : D.trans ψ₀ '' Surface.handleCore Z i = ⋃ q : {q // Z.matching q = i},
      (fun r : ℝ => ψ₀ (Z.planePoint (r * Complex.exp (midAngle q.1 * Complex.I)))) ''
        Icc (5 / 18) 1 := by
    rw [handleCore_eq_iUnion, image_iUnion]
    refine iUnion_congr fun q => ?_
    have h := congrArg (ψ₀ '' ·) (hDr _ (Complex.norm_exp_ofReal_mul_I (midAngle q.1)))
    simp only [image_image] at h ⊢
    exact h
  have hcore : ∀ q, Z.matching q = i → ∀ r ∈ Icc (1 / 2 : ℝ) 1,
      Z.planePoint (r * Complex.exp (midAngle q * Complex.I)) ∈ Surface.handleCore Z i :=
    fun q hq r hr => by
      rw [handleCore_eq_iUnion]
      exact mem_iUnion.2 ⟨⟨q, hq⟩, r, hr, rfl⟩
  have hcr : Surface.handleCore Z i ⊆ Z.radii (1 / 2) := by
    rintro _ ⟨q, r, -, hr, rfl⟩
    exact Or.inr ⟨q, r, ⟨by linarith [hr.1], hr.2⟩, rfl⟩
  rw [hL]
  ext x
  constructor
  · intro hx
    obtain ⟨⟨q, hq⟩, r, hr, rfl⟩ := mem_iUnion.1 hx
    suffices h : ∃ y ∈ range (H.arc i) \ endDisc H (5 / 9 * ε₀ / 2),
        ψ₀ (Z.planePoint (r * Complex.exp (midAngle q * Complex.I))) = sh y by
      obtain ⟨y, hy, h⟩ := h
      refine ⟨⟨y, hy.1, h.symm⟩, ?_⟩
      rintro ⟨z, hz, hzy⟩
      exact hy.2 (hi (hend _ (by linarith [hε₀.2]) hz) (harc i hy.1) (hzy.trans h) ▸ hz)
    rcases le_total (1 / 2) r with h | h
    · have hc := hcore q hq r ⟨h, hr.2⟩
      have hm := (hf.image i).subset (mem_image_of_mem f hc)
      exact ⟨_, ⟨hm.1, fun h => hm.2 (endDisc_mono (by linarith [hε₀.1]) h)⟩, hrad _ (hcr hc)⟩
    · have hr0 : 0 ≤ r := by linarith [hr.1]
      have hn : ‖(r : ℂ) * Complex.exp (midAngle q * Complex.I)‖ = r := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg hr0]
      have hu : ε₀ * r ∈ Ico (0 : ℝ) 1 := ⟨mul_nonneg hε₀.1.le hr0, by nlinarith [hε₀.1, hε₀.2]⟩
      have hy : H.endChart.symm (ε₀ * conj ((r : ℂ) * Complex.exp (midAngle q * Complex.I))) =
          Baer.linePoint H q (ε₀ * r) := by
        rw [hdir, Baer.linePoint, Complex.ofReal_mul, mul_assoc]
      refine ⟨_, ⟨?_, ?_⟩, hdisc _ (hn.trans_le h)⟩ <;> rw [hy]
      · exact hq ▸ Baer.linePoint_mem q hu
      · rintro ⟨w, hw, h⟩
        rw [mem_ball_zero_iff] at hw
        have h1 := H.endChart.symm.injOn
          (show w ∈ H.endChart.target from H.endChart_spec.2.2.1.symm ▸
            mem_ball_zero_iff.2 (hw.trans (by linarith [hε₀.2])))
          (Baer.line_mem_target q (by rw [abs_of_nonneg hu.1]; exact hu.2)) h
        rw [h1, Baer.norm_line, abs_of_nonneg hu.1] at hw
        nlinarith [hr.1, hε₀.1]
  · rintro ⟨⟨y, hy, rfl⟩, hyd⟩
    suffices h : ∃ q, Z.matching q = i ∧ ∃ r ∈ Icc (5 / 18 : ℝ) 1,
        ψ₀ (Z.planePoint (r * Complex.exp (midAngle q * Complex.I))) = sh y by
      obtain ⟨q, hq, r, hr, h⟩ := h
      exact mem_iUnion.2 ⟨⟨q, hq⟩, r, hr, h⟩
    by_cases hy' : y ∈ endDisc H (ε₀ / 2)
    · obtain ⟨w, hw, rfl⟩ := hy'
      rw [mem_ball_zero_iff] at hw
      have hwn : 5 / 18 * ε₀ ≤ ‖w‖ := not_lt.1 fun h =>
        hyd ⟨_, ⟨w, mem_ball_zero_iff.2 (h.trans_eq (by ring)), rfl⟩, rfl⟩
      rcases (H.arc_rays i w (mem_ball_zero_iff.2 (by linarith [hε₀.2]))).1 hy with h | ⟨q, hq, h⟩
      · rw [h, norm_zero] at hwn
        linarith [hε₀.1]
      · have hr0 : 0 ≤ ‖w‖ / ε₀ := div_nonneg (norm_nonneg w) hε₀.1.le
        have hr1 : ‖w‖ / ε₀ ≤ 1 / 2 := by rw [div_le_iff₀ hε₀.1]; linarith
        refine ⟨q, hq, ‖w‖ / ε₀, ⟨by rwa [le_div_iff₀ hε₀.1], by linarith⟩, ?_⟩
        rw [hdisc, hdir, ← mul_assoc, ← Complex.ofReal_mul, mul_div_cancel₀ _ hε₀.1.ne', ← h]
        rwa [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg hr0]
    · obtain ⟨x, hx, rfl⟩ := (hf.image i).ge ⟨hy, hy'⟩
      have hx' := hx
      rw [handleCore_eq_iUnion] at hx'
      obtain ⟨⟨q, hq⟩, r, hr, rfl⟩ := mem_iUnion.1 hx'
      exact ⟨q, hq, r, ⟨by linarith [hr.1], hr.2⟩, hrad _ (hcr hx)⟩

end FurtherProofs

end
