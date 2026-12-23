/-
Small meridians of the axis of a slab are rings of the slab.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Assembly.EllipseRing
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Assembly.Meridian
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Realisation.BesideCube
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Realisation.PushGraph
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Removal.Transfer
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.Moves
import Canon.Lemmas.RibbonGraph.Surface.CubeTilt

/-!
# The normal form of a meridian

A cube that contains a piece of the axis of a slab as its vertical middle line is, read in the
coordinates of the slab, an embedding that carries that line into the axis. Near the centre it is
close to a linear map, so a small horizontal circle round the line becomes, off the axis and near
it, first an ellipse and then a ring of the slab, in one of the two directions.

## Main results

* `LatticeConjectures.Skein.exists_isLooseMove_linearised`: the circle becomes an ellipse.
* `LatticeConjectures.Skein.exists_isLooseIsotopic_slabRing`: the circle becomes the ring of
  radius `2` in the middle of the slab.
-/

open CategoryTheory MonoidalCategory Set Function Filter RibbonGraphB RibbonGraphB.Exists
open RibbonSkein RibbonSkein.EmbeddedRibbonGraph
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace LatticeConjectures.Skein

/-- The shrunk round circle, as a point and an offset from the centre. -/
theorem shrinkCube_roundStrand (ε s : ℝ) :
    shrinkCube ε (roundStrand s) = cubeCentre +
      ((ε / 4 * Real.cos (ringAngle s), ε / 4 * Real.sin (ringAngle s), 0) : ℝ × ℝ × ℝ) := by
  simp only [shrinkCube, roundStrand, cubeCentre, ringAngle, Prod.mk_add_mk]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ring

/-- A map that carries a vertical line into the axis has derivative with vertical third column
on it. -/
theorem fderiv_middleLine {N : Set (ℝ × ℝ × ℝ)} {φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hN : IsOpen N)
    (hd : DifferentiableAt ℝ φ cubeCentre) (hc : cubeCentre ∈ N)
    (hz : ∀ t : ℝ, ((1 / 2, 1 / 2, t) : ℝ × ℝ × ℝ) ∈ N →
      (φ (1 / 2, 1 / 2, t)).1 = 0 ∧ (φ (1 / 2, 1 / 2, t)).2.1 = 0) :
    (fderiv ℝ φ cubeCentre (0, 0, 1)).1 = 0 ∧ (fderiv ℝ φ cubeCentre (0, 0, 1)).2.1 = 0 := by
  set L := fderiv ℝ φ cubeCentre
  have hline : ∀ᶠ t in 𝓝 (1 / 2 : ℝ), ((1 / 2, 1 / 2, t) : ℝ × ℝ × ℝ) ∈ N :=
    (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousAt.preimage_mem_nhds
      (hN.mem_nhds hc)
  have h : HasDerivAt (fun t : ℝ => φ (1 / 2, 1 / 2, t)) (L (0, 0, 1)) (1 / 2) :=
    HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => ((1 / 2, 1 / 2, t) : ℝ × ℝ × ℝ)) (1 / 2)
      hd.hasFDerivAt
      ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _)))
  have h₁ : HasDerivAt (fun t : ℝ => (φ (1 / 2, 1 / 2, t)).1) (L (0, 0, 1)).1 (1 / 2) :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt _ h
  have h₂ : HasDerivAt (fun t : ℝ => (φ (1 / 2, 1 / 2, t)).2.1) (L (0, 0, 1)).2.1 (1 / 2) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt _ h
  exact ⟨h₁.unique ((hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq
      (hline.mono fun t ht => (hz t ht).1)),
    h₂.unique ((hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq
      (hline.mono fun t ht => (hz t ht).2))⟩

/-- Near a point where its derivative is injective a smooth map is close to its linear map: closer
than what separates that map from zero. -/
theorem exists_ball_linearised {N : Set (ℝ × ℝ × ℝ)} {φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hN : IsOpen N)
    (hφ : ContDiffOn ℝ ∞ φ N) {c : ℝ × ℝ × ℝ} (hc : c ∈ N)
    (hinj : Injective (fderiv ℝ φ c)) :
    ∃ η > 0, ∃ r₀ > 0, (∀ u, ‖fderiv ℝ φ c u‖ ≤ η * ‖u‖ → u = 0) ∧
      (∀ y ∈ Metric.ball c r₀, y ∈ N ∧ ‖fderiv ℝ φ y - fderiv ℝ φ c‖ < η) ∧
      ∀ y ∈ Metric.ball c r₀, ∀ y' ∈ Metric.ball c r₀,
        ‖φ y - φ y' - fderiv ℝ φ c (y - y')‖ ≤ η * ‖y - y'‖ := by
  set L := fderiv ℝ φ c
  have hd : ∀ y ∈ N, DifferentiableAt ℝ φ y := fun y hy =>
    (hφ.contDiffAt (hN.mem_nhds hy)).differentiableAt (by simp)
  obtain ⟨K, hK, hKL⟩ := (L : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ).exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 hinj)
  have hK' : (0 : ℝ) < K := NNReal.coe_pos.2 hK
  have hlow : ∀ u : ℝ × ℝ × ℝ, ‖u‖ ≤ K * ‖L u‖ := fun u => by
    simpa [dist_eq_norm] using hKL.le_mul_dist u 0
  set η : ℝ := 1 / (2 * K) with hηdef
  have hη : 0 < η := by positivity
  have hnear : ∀ᶠ y in 𝓝 c, y ∈ N ∧ ‖fderiv ℝ φ y - L‖ < η := by
    refine (hN.eventually_mem hc).and ?_
    have h := ((hφ.continuousOn_fderiv_of_isOpen hN (by simp)).continuousAt
      (hN.mem_nhds hc)).sub (continuousAt_const (y := L))
    exact h.norm.eventually_lt_const (by simpa [L] using hη)
  obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.1 hnear
  have happrox : ∀ y ∈ Metric.ball c r₀, ∀ y' ∈ Metric.ball c r₀,
      ‖φ y - φ y' - L (y - y')‖ ≤ η * ‖y - y'‖ := fun y hy y' hy' =>
    (convex_ball c r₀).norm_image_sub_le_of_norm_fderiv_le' (fun x hx => hd x (hball hx).1)
      (fun x hx => (hball hx).2.le) hy' hy
  have hsmallKη : ∀ u : ℝ × ℝ × ℝ, ‖L u‖ ≤ η * ‖u‖ → u = 0 := fun u hu => by
    have h := (hlow u).trans (mul_le_mul_of_nonneg_left hu hK'.le)
    rw [← mul_assoc, hηdef, show (K : ℝ) * (1 / (2 * K)) = 1 / 2 by field_simp] at h
    exact norm_le_zero_iff.1 (by linarith [norm_nonneg u])
  exact ⟨η, hη, r₀, hr₀, hsmallKη, fun y hy => hball hy, happrox⟩

/-- Between a derivative near an injective one and that one, velocity and framing of a shrunk
round circle stay independent. -/
theorem linearIndependent_between {L L' : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ} {η : ℝ}
    (hsmall : ∀ u, ‖L u‖ ≤ η * ‖u‖ → u = 0) (hL' : ‖L' - L‖ < η) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    LinearIndependent ℝ ![((1 - t) • L' + t • L) (ε • deriv roundStrand s),
      ((1 - t) • L' + t • L) (0, 0, ε)] := by
  set G := (1 - t) • L' + t • L with hG
  have hGinj : ∀ u, G u = 0 → u = 0 := fun u hu => hsmall u <| by
    have e : L u = -((1 - t) • ((L' - L) u)) := by
      simp only [hG, add_apply, smul_apply] at hu
      rw [sub_apply, smul_sub, sub_smul (1 : ℝ) t (L u), one_smul, neg_sub]
      linear_combination (norm := module) hu
    rw [e, norm_neg, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht.2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1])).trans
      (((L' - L).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right hL'.le (norm_nonneg u)))
  have hli : LinearIndependent ℝ ![ε • deriv roundStrand s, ((0, 0, ε) : ℝ × ℝ × ℝ)] := by
    rw [LinearIndependent.pair_iff]
    intro x₁ x₂ h
    simp only [deriv_roundStrand, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk_eq_zero,
      mul_zero, add_zero, zero_add] at h
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨?_, (mul_eq_zero.1 h3).resolve_right hε.ne'⟩
    have h4 : x₁ * (ε * (Real.pi / 2)) = 0 := by
      linear_combination (-Real.sin (2 * Real.pi * s)) * h1 + Real.cos (2 * Real.pi * s) * h2 -
        x₁ * (ε * (Real.pi / 2)) * Real.sin_sq_add_cos_sq (2 * Real.pi * s)
    simpa [hε.ne', Real.pi_ne_zero] using h4
  rw [LinearIndependent.pair_iff] at hli ⊢
  intro x₁ x₂ h
  refine hli x₁ x₂ (hGinj _ ?_)
  rw [map_add, map_smul G x₁, map_smul G x₂]
  exact h

/-- A vector near a horizontal offset under a map close to a linear one stays off the axis. -/
theorem horizontal_ne_zero {L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hsmall : ∀ u, ‖L u‖ ≤ η * ‖u‖ → u = 0)
    (hL₃ : (L (0, 0, 1)).1 = 0 ∧ (L (0, 0, 1)).2.1 = 0) (hμ : (L (0, 0, 1)).2.2 ≠ 0)
    {h e : ℝ × ℝ × ℝ} (hh : h.2.2 = 0) (h0 : h ≠ 0) (he : ‖e‖ ≤ η * ‖h‖) :
    (e + L h).1 ≠ 0 ∨ (e + L h).2.1 ≠ 0 := by
  by_contra hno
  rw [not_or, not_not, not_not] at hno
  set μ := (L (0, 0, 1)).2.2 with hμd
  -- otherwise a vector off the middle line would be nearly carried to zero
  set u : ℝ × ℝ × ℝ := h - ((e + L h).2.2 / μ) • ((0, 0, 1) : ℝ × ℝ × ℝ) with hu
  have hLu : L u = -e := by
    have e₃ : L (((e + L h).2.2 / μ) • ((0, 0, 1) : ℝ × ℝ × ℝ)) = e + L h := by
      rw [map_smul]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hL₃.1, hL₃.2, hno.1, hno.2,
          mul_zero, ← hμd]
      exact div_mul_cancel₀ _ hμ
    rw [hu, map_sub, e₃]
    abel
  have hhu : ‖h‖ ≤ ‖u‖ := by
    simp only [hu, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, mul_zero, mul_one, sub_zero, hh, norm_zero]
    exact max_le_max le_rfl (max_le_max le_rfl (norm_nonneg _))
  have hu0 : u = 0 := hsmall u <| by
    rw [hLu, norm_neg]
    exact he.trans (mul_le_mul_of_nonneg_left hhu hη)
  rw [hu0, norm_zero, norm_le_zero_iff] at hhu
  exact h0 hhu

/-- A point between a point near the image of a horizontal offset and that image lies near the
axis and off it. -/
theorem between_mem_axisTube {L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hsmall : ∀ u, ‖L u‖ ≤ η * ‖u‖ → u = 0)
    (hL₃ : (L (0, 0, 1)).1 = 0 ∧ (L (0, 0, 1)).2.1 = 0) (hμ : (L (0, 0, 1)).2.2 ≠ 0)
    {p u h : ℝ × ℝ × ℝ} (hp : p.1 = 0 ∧ p.2.1 = 0) (hh : h.2.2 = 0) (h0 : h ≠ 0)
    (herr : ‖u - p - L h‖ ≤ η * ‖h‖) {δ : ℝ} (hδ : 2 * ((‖L‖ + η) * ‖h‖) < δ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) • u + t • (p + L h) ∈ axisTube p.2.2 δ := by
  set e := (1 - t) • (u - p - L h) with he
  have he' : ‖e‖ ≤ η * ‖h‖ := by
    rw [he, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht.2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1])).trans herr
  have hq : (1 - t) • u + t • (p + L h) = p + (e + L h) := by
    simp only [he]
    module
  rw [hq]
  set q := e + L h
  have hqb : ‖q‖ ≤ (‖L‖ + η) * ‖h‖ := by
    refine (norm_add_le _ _).trans ?_
    linarith [L.le_opNorm h]
  refine mem_axisTube ?_ ?_ ?_
  · simp only [Prod.fst_add, Prod.snd_add, hp.1, hp.2, zero_add]
    have h₁ : |q.1| ≤ ‖q‖ := norm_fst_le q
    have h₂ : |q.2.1| ≤ ‖q‖ := (norm_fst_le q.2).trans (norm_snd_le q)
    linarith
  · simp only [Prod.snd_add, add_sub_cancel_left]
    have h₃ : |q.2.2| ≤ ‖q‖ := (norm_snd_le q.2).trans (norm_snd_le q)
    linarith [norm_nonneg q]
  · simp only [Prod.fst_add, Prod.snd_add, hp.1, hp.2, zero_add]
    exact horizontal_ne_zero hη hsmall hL₃ hμ hh h0 he'

/-- Between a map close to a linear one and that linear map two points stay apart. -/
theorem eq_of_between_eq {L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ} {η : ℝ}
    (hsmall : ∀ u, ‖L u‖ ≤ η * ‖u‖ → u = 0) {c p u u' y y' : ℝ × ℝ × ℝ}
    (herr : ‖u - u' - L (y - y')‖ ≤ η * ‖y - y'‖) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (e : (1 - t) • u + t • (p + L (y - c)) = (1 - t) • u' + t • (p + L (y' - c))) : y = y' := by
  have he : L (y - y') = -((1 - t) • (u - u' - L (y - y'))) := by
    simp only [map_sub] at e ⊢
    linear_combination (norm := module) e
  refine sub_eq_zero.1 (hsmall _ ?_)
  rw [he, norm_neg, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht.2)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1])).trans herr

/-- The ellipse of a linear map with vertical third column: an orientation and small semi-axes. -/
theorem exists_ellipse_data {L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ}
    (hμΔ : 0 < (L (0, 0, 1)).2.2 *
      ((L (1, 0, 0)).1 * (L (0, 1, 0)).2.1 - (L (1, 0, 0)).2.1 * (L (0, 1, 0)).1))
    {ε η δ : ℝ} (hε : 0 < ε) (hη : 0 < η) (hεδ : 8 * (‖L‖ + η + 1) * ε ≤ δ) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      0 < σ * (((ε / 4) • L (1, 0, 0)).1 * ((ε / 4) • L (0, 1, 0)).2.1 -
        ((ε / 4) • L (1, 0, 0)).2.1 * ((ε / 4) • L (0, 1, 0)).1) ∧
      0 < σ * (ε * (L (0, 0, 1)).2.2) ∧
      8 * (‖(ε / 4) • L (1, 0, 0)‖ + ‖(ε / 4) • L (0, 1, 0)‖) < δ := by
  set μ := (L (0, 0, 1)).2.2
  have hμ0 : μ ≠ 0 := fun h => by simp [h] at hμΔ
  obtain ⟨σ, hσ, hσμ⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * μ := by
    rcases lt_or_gt_of_ne hμ0 with h | h
    exacts [⟨-1, Or.inr rfl, by linarith⟩, ⟨1, Or.inl rfl, by linarith⟩]
  set a := (ε / 4) • L (1, 0, 0) with ha
  set b := (ε / 4) • L (0, 1, 0) with hb
  have hσΔ : 0 < σ * (a.1 * b.2.1 - a.2.1 * b.1) := by
    have h : 0 < σ * ((L (1, 0, 0)).1 * (L (0, 1, 0)).2.1 -
        (L (1, 0, 0)).2.1 * (L (0, 1, 0)).1) := by
      rcases hσ with rfl | rfl <;> nlinarith
    refine (mul_pos (sq_pos_of_pos (by linarith [hε] : (0 : ℝ) < ε / 4)) h).trans_eq ?_
    simp only [ha, hb, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hab : 8 * (‖a‖ + ‖b‖) < δ := by
    have hn : ∀ u : ℝ × ℝ × ℝ, ‖u‖ ≤ 1 → ‖(ε / 4) • L u‖ ≤ ε / 4 * ‖L‖ := fun u hu => by
      rw [norm_smul, Real.norm_of_nonneg (by linarith [hε])]
      exact mul_le_mul_of_nonneg_left (L.unit_le_opNorm u hu) (by linarith [hε])
    have h₁ := hn (1, 0, 0) (by simp [Prod.norm_def])
    have h₂ := hn (0, 1, 0) (by simp [Prod.norm_def])
    simp only [ha, hb]
    nlinarith [norm_nonneg L, hε]
  exact ⟨σ, hσ, hσΔ, by nlinarith [hσμ, hε], hab⟩

/-- A linear map with vertical third column carries a shrunk round circle, framed vertically, to
an ellipse round the axis, framed vertically. -/
theorem linear_roundCircle {L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ}
    (hL₃ : (L (0, 0, 1)).1 = 0 ∧ (L (0, 0, 1)).2.1 = 0) {p : ℝ × ℝ × ℝ}
    (hp : p.1 = 0 ∧ p.2.1 = 0) (ε s : ℝ) :
    p + L (ε / 4 * Real.cos (ringAngle s), ε / 4 * Real.sin (ringAngle s), 0) =
        ellipsePoint ((ε / 4) • L (1, 0, 0)) ((ε / 4) • L (0, 1, 0)) p.2.2 s ∧
      L (0, 0, ε) = (0, 0, ε * (L (0, 0, 1)).2.2) := by
  refine ⟨?_, ?_⟩
  · rw [show ((ε / 4 * Real.cos (ringAngle s), ε / 4 * Real.sin (ringAngle s), 0) : ℝ × ℝ × ℝ) =
        (ε / 4 * Real.cos (ringAngle s)) • ((1, 0, 0) : ℝ × ℝ × ℝ) +
          (ε / 4 * Real.sin (ringAngle s)) • ((0, 1, 0) : ℝ × ℝ × ℝ) by simp,
      map_add, map_smul, map_smul, ellipsePoint, add_assoc]
    congr 1
    · exact Prod.ext hp.1 (Prod.ext hp.2 rfl)
    · module
  · rw [show ((0, 0, ε) : ℝ × ℝ × ℝ) = ε • ((0, 0, 1) : ℝ × ℝ × ℝ) by simp, map_smul]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [hL₃.1, hL₃.2]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M}
  {ψ : ℝ × ℝ × ℝ → M}

/-- **A small circle round the middle line becomes an ellipse round the axis.** Let the map `φ` be
smooth on a neighbourhood of the centre of the cube, with a positive Jacobian there, and carry
the middle line to the axis. Then the images of small shrunk round circles move off the axis to
ellipses round it, whose semi-axes and framing have the orientation `σ`. -/
theorem exists_isLooseMove_linearised {N : Set (ℝ × ℝ × ℝ)} (hψ : IsSpaceChart o ψ slabDom)
    {φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hN : IsOpen N) (hφ : ContDiffOn ℝ ∞ φ N) (hc : cubeCentre ∈ N)
    (hdet : 0 < det3 (fderiv ℝ φ cubeCentre (1, 0, 0)) (fderiv ℝ φ cubeCentre (0, 1, 0))
      (fderiv ℝ φ cubeCentre (0, 0, 1)))
    (haxis : ∀ t : ℝ, ((1 / 2, 1 / 2, t) : ℝ × ℝ × ℝ) ∈ N →
      planarNorm (φ (1 / 2, 1 / 2, t)) = 0)
    {δ : ℝ} (hδ : 0 < δ) (hδN : axisTube (φ cubeCentre).2.2 δ ⊆ slabDom) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ (X : C) (T : InManifold C o),
      (∀ s, shrinkCube ε (roundStrand s) ∈ N) ∧
      (T.figure = Figure.image I ψ (shapeFigure (ringShape X true
          (fun s => φ (shrinkCube ε (roundStrand s)))
          fun s => fderiv ℝ φ (shrinkCube ε (roundStrand s)) (0, 0, ε))) →
        ∃ (σ : ℝ) (a b : ℝ × ℝ × ℝ) (κ : ℝ) (T' : InManifold C o), (σ = 1 ∨ σ = -1) ∧
          0 < σ * (a.1 * b.2.1 - a.2.1 * b.1) ∧ 0 < σ * κ ∧ 8 * (‖a‖ + ‖b‖) < δ ∧
          T'.figure = Figure.image I ψ (shapeFigure (ringShape X true
            (ellipsePoint a b (φ cubeCentre).2.2) fun _ => (0, 0, κ))) ∧
          IsLooseMove (ψ '' axisTube (φ cubeCentre).2.2 δ) T T') := by
  set c : ℝ × ℝ × ℝ := cubeCentre with hcdef
  set L := fderiv ℝ φ c
  set w := (φ c).2.2
  have hd : ∀ y ∈ N, DifferentiableAt ℝ φ y := fun y hy =>
    (hφ.contDiffAt (hN.mem_nhds hy)).differentiableAt (by simp)
  have hz : ∀ t, ((1 / 2, 1 / 2, t) : ℝ × ℝ × ℝ) ∈ N →
      (φ (1 / 2, 1 / 2, t)).1 = 0 ∧ (φ (1 / 2, 1 / 2, t)).2.1 = 0 := fun t ht => by
    have h := abs_le_planarNorm (φ (1 / 2, 1 / 2, t))
    rw [haxis t ht] at h
    exact ⟨abs_nonpos_iff.1 h.1, abs_nonpos_iff.1 h.2⟩
  have hφc : (φ c).1 = 0 ∧ (φ c).2.1 = 0 := hz _ hc
  have hL₃ : (L (0, 0, 1)).1 = 0 ∧ (L (0, 0, 1)).2.1 = 0 :=
    fderiv_middleLine hN (hd c hc) hc hz
  set μ := (L (0, 0, 1)).2.2 with hμ
  have hμΔ : 0 < μ *
      ((L (1, 0, 0)).1 * (L (0, 1, 0)).2.1 - (L (1, 0, 0)).2.1 * (L (0, 1, 0)).1) := by
    refine hdet.trans_eq ?_
    simp only [det3, hL₃.1, hL₃.2, ← hμ]
    ring
  have hμ0 : μ ≠ 0 := fun h => by simp [h] at hμΔ
  -- on a small ball the map is close to the linear one
  obtain ⟨η, hη, r₀, hr₀, hsmallKη, hball, happrox⟩ :=
    exists_ball_linearised hN hφ hc (injective_of_det3_pos L hdet)
  refine ⟨min r₀ (δ / (8 * (‖L‖ + η + 1))), lt_min hr₀ (by positivity), fun ε hε X T => ?_⟩
  have hεδ : 8 * (‖L‖ + η + 1) * ε ≤ δ := by
    have h := hε.2.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  set y : ℝ → ℝ × ℝ × ℝ := fun s => shrinkCube ε (roundStrand s) with hy
  set h₀ : ℝ → ℝ × ℝ × ℝ :=
    fun s => (ε / 4 * Real.cos (ringAngle s), ε / 4 * Real.sin (ringAngle s), 0) with hh₀
  have hys : ∀ s, y s = c + h₀ s := shrinkCube_roundStrand ε
  have hnorm : ∀ s, ‖h₀ s‖ ≤ ε / 4 := fun s => by
    have h1 := Real.abs_cos_le_one (ringAngle s)
    have h2 := Real.abs_sin_le_one (ringAngle s)
    simp only [hh₀, Prod.norm_def, Real.norm_eq_abs, abs_mul, abs_zero, max_le_iff]
    rw [abs_of_pos (by linarith [hε.1] : (0 : ℝ) < ε / 4)]
    exact ⟨by nlinarith [hε.1], by nlinarith [hε.1], by linarith [hε.1]⟩
  have hmem : ∀ s, y s ∈ Metric.ball c r₀ := fun s => by
    rw [mem_ball_iff_norm, hys, add_sub_cancel_left]
    linarith [hnorm s, hε.1, hε.2.trans (min_le_left r₀ _)]
  refine ⟨fun s => (hball _ (hmem s)).1, fun hT => ?_⟩
  obtain ⟨σ, hσ, hσΔ, hσκ, hab⟩ := exists_ellipse_data hμΔ hε.1 hη hεδ
  set a := (ε / 4) • L (1, 0, 0) with ha
  set b := (ε / 4) • L (0, 1, 0) with hb
  set κ := ε * μ with hκ
  obtain ⟨T', hT'⟩ := exists_graph_ellipse hψ X true (a := a) (b := b) (κ := κ) (w := w) (δ := δ)
    (fun h => by simp [h] at hσΔ) (mul_ne_zero hε.1.ne' hμ0)
    (by linarith [norm_nonneg a, norm_nonneg b]) hδN
  refine ⟨σ, a, b, κ, T', hσ, hσΔ, hσκ, hab, hT', ?_⟩
  -- the straight homotopy from the map to the linear one
  have hy' : ContDiff ℝ ∞ y := by
    simp only [hy, shrinkCube, roundStrand]
    fun_prop
  have hyp : Periodic y 1 := fun s => by simp only [hy, periodic_roundStrand s]
  have hφy : ContDiff ℝ ∞ fun s => φ (y s) := hφ.comp_contDiff hy' fun s => (hball _ (hmem s)).1
  have hDy : ContDiff ℝ ∞ fun s => fderiv ℝ φ (y s) (0, 0, ε) :=
    ((hφ.fderiv_of_isOpen hN (by simp)).comp_contDiff hy' fun s => (hball _ (hmem s)).1).clm_apply
      contDiff_const
  have hφy₂ : ContDiff ℝ ∞ fun z : ℝ × ℝ => φ (y z.2) := hφy.comp contDiff_snd
  have hDy₂ : ContDiff ℝ ∞ fun z : ℝ × ℝ => fderiv ℝ φ (y z.2) (0, 0, ε) := hDy.comp contDiff_snd
  have hy₂ : ContDiff ℝ ∞ fun z : ℝ × ℝ => L (y z.2 - c) :=
    L.contDiff.comp ((hy'.comp contDiff_snd).sub contDiff_const)
  refine isLooseMove_ring hψ
    (F := fun z => (1 - z.1) • φ (y z.2) + z.1 • (φ c + L (y z.2 - c)))
    (ν := fun z => (1 - z.1) • fderiv ℝ φ (y z.2) (0, 0, ε) + z.1 • L (0, 0, ε))
    (((contDiff_const.sub contDiff_fst).smul hφy₂).add
      (contDiff_fst.smul (contDiff_const.add hy₂)))
    (((contDiff_const.sub contDiff_fst).smul hDy₂).add (contDiff_fst.smul contDiff_const))
    (fun t s => by simp only [hyp s]) (fun t s => by simp only [hyp s])
    (fun t ht s _ => ?_) (fun t ht s hs s' hs' e => ?_) (fun t ht s _ => ?_) hδN
    (by simpa using hT) ?_
  · -- the derivative of the homotopy is injective
    set G := (1 - t) • fderiv ℝ φ (y s) + t • L
    have hyd : HasDerivAt y (ε • deriv roundStrand s) s := by
      have h := (hasFDerivAt_shrinkCube ε (roundStrand s)).comp_hasDerivAt s
        (hasDerivAt_roundStrand s)
      simpa [deriv_roundStrand, Function.comp_def, hy] using h
    have hFd : HasDerivAt (fun s => (1 - t) • φ (y s) + t • (φ c + L (y s - c)))
        (G (ε • deriv roundStrand s)) s :=
      (((hd _ (hball _ (hmem s)).1).hasFDerivAt.comp_hasDerivAt s hyd).const_smul (1 - t)).add
        (((L.hasFDerivAt.comp_hasDerivAt s (hyd.sub_const c)).const_add (φ c)).const_smul t)
    have hν : (1 - t) • fderiv ℝ φ (y s) (0, 0, ε) + t • L (0, 0, ε) = G (0, 0, ε) := rfl
    simp only [hFd.deriv, hν]
    exact linearIndependent_between hsmallKη (hball _ (hmem s)).2 ht hε.1 s
  · -- no double points
    have h₂ := hys s ▸ hys s' ▸ eq_of_between_eq hsmallKη (happrox _ (hmem s) _ (hmem s')) ht e
    simp only [hh₀, add_right_inj, Prod.mk.injEq, and_true] at h₂
    have hε4 : ε / 4 ≠ 0 := by linarith [hε.1]
    exact eq_or_abs_sub_eq_one hs hs' (mul_left_cancel₀ hε4 h₂.1) (mul_left_cancel₀ hε4 h₂.2)
  · -- off the axis and near it
    have hs : y s - c = h₀ s := by rw [hys, add_sub_cancel_left]
    have herr := happrox _ (hmem s) c (Metric.mem_ball_self hr₀)
    rw [hs] at herr ⊢
    refine between_mem_axisTube hη.le hsmallKη hL₃ hμ0 hφc rfl (fun h => ?_) herr
      (by nlinarith [hnorm s, norm_nonneg L, hε.1]) ht
    simp only [hh₀, Prod.mk_eq_zero, mul_eq_zero, and_true] at h
    have hε4 : ε / 4 ≠ 0 := by linarith [hε.1]
    simpa [h.1.resolve_left hε4, h.2.resolve_left hε4] using
      Real.sin_sq_add_cos_sq (ringAngle s)
  · rw [hT']
    have e₁ : (fun s => (1 - (1 : ℝ)) • φ (y s) + (1 : ℝ) • (φ c + L (y s - c))) =
        ellipsePoint a b w := funext fun s => by
      rw [sub_self, zero_smul, zero_add, one_smul, hys, add_sub_cancel_left]
      exact (linear_roundCircle hL₃ hφc ε s).1
    have e₂ : (fun s => (1 - (1 : ℝ)) • fderiv ℝ φ (y s) (0, 0, ε) + (1 : ℝ) • L (0, 0, ε)) =
        fun _ => ((0, 0, κ) : ℝ × ℝ × ℝ) := funext fun s => by
      rw [sub_self, zero_smul, zero_add, one_smul]
      exact (linear_roundCircle hL₃ hφc ε s).2
    rw [e₁, e₂]

variable [CompleteSpace E] {P : Type*} {slab : P → ℝ × ℝ × ℝ → M}

/-- **Meridians are rings of the slab.** For a cube whose vertical middle line is what it contains
of the axes and whose centre is in the middle of the slab `p`, every sufficiently small round
circle about the line is isotopic, in the middle of the slab off its axis, to the ring of radius
`2`, in one of the two directions. -/
theorem exists_isLooseIsotopic_slabRing (hslab : IsChartFamily o slab slabDom) (p : P)
    {β : ℝ × ℝ × ℝ → M} (hβ : IsOrientedCube o β)
    (hmid : β cubeCentre ∈ slab p '' {q ∈ slabDom | |q.2.2| < 1 / 2})
    (haxis : ∀ y ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
      β y ∈ slabAxes slab ↔ y.1 = 1 / 2 ∧ y.2.1 = 1 / 2) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ (X : C) (K : InManifold C o),
      K.figure = Figure.image I (β ∘ shrinkCube ε) (Diagram.roundAnnulus X true).figure →
      ∃ (d : Bool) (L : InManifold C o),
        L.figure = Figure.image I (slab p) (shapeFigure (slabRing X d 2 0)) ∧
        IsLooseIsotopic (slab p '' slabShell) K L := by
  have hs := hslab.isSpaceChart p
  obtain ⟨q₀, ⟨hq₀, hw₀⟩, hq₀β⟩ := hmid
  obtain ⟨hN, hφ⟩ := Removal.contDiffOn_chartChange (isSpaceChart_openCube hβ) hs
  set N := openCube ∩ β ⁻¹' (slab p '' slabDom)
  set φ := invFunOn (slab p) slabDom ∘ β
  have hc : cubeCentre ∈ N :=
    ⟨by norm_num [openCube, openSquare, cubeCentre], q₀, hq₀, hq₀β⟩
  have hφmem : ∀ y ∈ N, φ y ∈ slabDom ∧ slab p (φ y) = β y := fun y hy =>
    ⟨invFunOn_mem hy.2, invFunOn_eq hy.2⟩
  have hφc : φ cubeCentre = q₀ :=
    hs.injOn (hφmem _ hc).1 hq₀ ((hφmem _ hc).2.trans hq₀β.symm)
  have hline : ∀ t : ℝ, ((1 / 2, 1 / 2, t) : ℝ × ℝ × ℝ) ∈ N →
      planarNorm (φ (1 / 2, 1 / 2, t)) = 0 := fun t ht => by
    obtain ⟨p', z, ⟨hz, hz0⟩, hzy⟩ := mem_iUnion.1 ((haxis _
      (interior_subset (openCube_subset_interior_cube ht.1))).2 ⟨rfl, rfl⟩)
    obtain rfl : p' = p := by
      by_contra hne
      exact disjoint_left.1 (hslab.disjoint hne) (mem_image_of_mem _ hz) (hzy ▸ ht.2)
    rwa [hs.injOn (hφmem _ ht).1 hz ((hφmem _ ht).2.trans hzy.symm)]
  have hdet : 0 < det3 (fderiv ℝ φ cubeCentre (1, 0, 0)) (fderiv ℝ φ cubeCentre (0, 1, 0))
      (fderiv ℝ φ cubeCentre (0, 0, 1)) := by
    refine det3_fderiv_pos_of_preservesAt_space
      (Manifold.Orientation.PreservesAt.comp ?_ (hβ.2.1 _) ?_
      (hβ.1.mdifferentiable (by simp) _))
    · exact hq₀β ▸ hs.isRegionEmbedding_invFunOn.preservesAt _ (mem_image_of_mem _ hq₀)
    · rw [← hq₀β]
      exact (hs.inverse.2.contMDiffAt (hs.inverse.1.mem_nhds (mem_image_of_mem _ hq₀)))
        |>.mdifferentiableAt (by simp)
  set w₀ := q₀.2.2
  set δ := min (1 / 2 - |w₀|) 1 with hδdef
  have hδ : 0 < δ := lt_min (sub_pos.2 hw₀) one_pos
  have htube : axisTube w₀ δ ⊆ slabShell := fun q hq => by
    obtain ⟨h₁, h₂, h₃⟩ := hq
    have h₄ : |q.2.2| < 1 / 2 := by
      linarith [abs_sub_abs_le_abs_sub q.2.2 w₀, min_le_left (1 / 2 - |w₀|) 1]
    exact ⟨⟨by linarith [min_le_right (1 / 2 - |w₀|) 1], abs_lt.1 (by linarith)⟩, h₄, h₁.ne'⟩
  obtain ⟨ε₀, hε₀, hlin⟩ := exists_isLooseMove_linearised (C := C) hs hN hφ hc hdet hline hδ
    (by rw [hφc]; exact fun q hq => (htube hq).1)
  refine ⟨ε₀, hε₀, fun ε hε X K hK => ?_⟩
  obtain ⟨hmem, hlin⟩ := hlin ε hε X K
  set D := (Diagram.roundAnnulus X true : Diagram (Boundary.empty : Boundary C) Boundary.empty)
  have hDp : ∀ z ∈ shapePoints D.shape, shrinkCube ε z ∈ N := by
    rw [shapePoints_shape, Diagram.roundAnnulus_support]
    rintro _ ⟨s, rfl⟩
    exact hmem s
  have hK' : K.figure = Figure.image I (slab p) (shapeFigure (ringShape X true
      (fun s => φ (shrinkCube ε (roundStrand s)))
      fun s => fderiv ℝ φ (shrinkCube ε (roundStrand s)) (0, 0, ε))) := by
    have e : ∀ s, fderiv ℝ (φ ∘ shrinkCube ε) (roundStrand s) (0, 0, 1) =
        fderiv ℝ φ (shrinkCube ε (roundStrand s)) (0, 0, ε) := fun s => by
      rw [((hφ.contDiffAt (hN.mem_nhds (hmem s))).differentiableAt (by simp)).hasFDerivAt.comp
        (roundStrand s) (hasFDerivAt_shrinkCube ε _) |>.fderiv,
        show ((0, 0, ε) : ℝ × ℝ × ℝ) = ε • ((0, 0, 1) : ℝ × ℝ × ℝ) by simp, map_smul]
      simp
    rw [hK, ← shapeFigure_shape, ← image_shapeFigure_move_eq (ψ := slab p)
      (ψ' := β ∘ shrinkCube ε)
      (Θ := φ ∘ shrinkCube ε) D.isLoose_shape (fun z hz => hs.mdifferentiableAt
        (hφmem _ (hDp z hz)).1) (fun z hz => DifferentiableAt.comp z
        ((hφ.contDiffAt (hN.mem_nhds (hDp z hz))).differentiableAt (by simp))
        (hasFDerivAt_shrinkCube ε z).differentiableAt) fun z hz =>
        Filter.eventually_of_mem ((hN.preimage (contDiff_shrinkCube ε).continuous).mem_nhds
          (hDp z hz)) fun x hx => (hφmem _ hx).2]
    congr 2
    exact Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Prod.ext rfl (Prod.ext
      (funext fun _ => funext e) (funext fun c => Fin.elim0 c)))))
  obtain ⟨σ, a, b, κ, T₁, hσ, hΔ, hκ, hsmall, hT₁, hmove⟩ := hlin hK'
  rw [hφc] at hT₁ hmove
  obtain ⟨d, α, r, hr, hrδ, T₂, hT₂, hiso⟩ := exists_isLooseIsotopic_ellipse hs X true hσ hΔ hκ
    hsmall (fun q hq => (htube hq).1) hT₁
  have hring : shapePoints (slabRing X d 2 0) ⊆ slabDom := by
    rw [shapePoints_framedRing X d two_pos]
    exact fun q hq => ⟨by linarith [hq.1], by rw [hq.2]; norm_num⟩
  obtain ⟨L, hL⟩ := exists_looseGraph hs (isLoose_framedRing X d two_pos 0 0) hring
  refine ⟨d, L, hL, .trans _ T₁ _ ((IsLooseIsotopic.mono (.rel _ _ hmove) (image_mono htube)))
    (.trans _ T₂ _ (hiso.mono (image_mono htube)) (.rel _ _ ?_))⟩
  refine isLooseMove_framedRing hs X d hr two_pos (fun q hq hqw => ?_) α 0 hT₂ hL
  have hr3 : r < 1 := hrδ.trans_le (min_le_right _ _)
  have hq' : q.2.2 ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) :=
    ordConnected_Ioo.uIcc_subset ⟨by linarith [(abs_lt.1 hw₀).1], (abs_lt.1 hw₀).2⟩
      (by norm_num) hqw
  have hq'' : planarNorm q ∈ Icc r 2 := by rwa [uIcc_of_le (by linarith)] at hq
  have hmemDom : q ∈ slabDom :=
    ⟨by linarith [hq''.2], by linarith [hq'.1], by linarith [hq'.2]⟩
  exact ⟨hmemDom, mem_image_of_mem _
    ⟨hmemDom, abs_lt.2 hq', (hr.trans_le hq''.1).ne'⟩⟩

end LatticeConjectures.Skein
