/-
The disc of a small finger of the right β-circles.
-/
import Canon.Lemmas.FurtherProofs.BorderedInvariance.BandChart
import Canon.Lemmas.FurtherProofs.BorderedInvariance.GraphPath
import Canon.Lemmas.FurtherProofs.BorderedInvariance.LensChart
import Canon.Lemmas.FurtherProofs.BorderedInvariance.PeriodicUpdate
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Count.OrderRegions
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Lower.Basic

/-!
# The disc of a finger

A right β-circle that is a graph over a band and crosses the glued lower circles twice in a box of
the band, where these are a graph as well, has a finger over them: the box is a disc in which the
circle is pushed over the lower circles.  Below, the circle is the graph of a function that stays on
the other side.

## Main definitions

* `FurtherProofs.BorderedGlue.IsLensBox`: two graphs that bound a lens in a box.

## Main results

* `FurtherProofs.BorderedGlue.exists_finger`: the disc of the finger and the circles below.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function HeegaardFloer Manifold3 FloerAnalysis BorderedFloer BorderedFloer.Gluing
open BorderedFloer.Isotopy (BirthDisc)
open FloerAnalysis.Isotopy (IsBandFamily IsCircleSystem IsTransverse IsPositiveAt)

noncomputable section

namespace FurtherProofs.BorderedGlue

/-- In a box of the band `G` the set `A` is the graph of `q` and the graph of `f` crosses it at `a`
and `b`, between which it is on the side of the sign `τ`. -/
structure IsLensBox {S : Type*} (G : ℝ × ℝ → S) (A : Set S) (q f : ℝ → ℝ) (lo a b hi ρ τ : ℝ) :
    Prop where
  /-- The sign. -/
  sign : τ = 1 ∨ τ = -1
  /-- The box is not empty. -/
  radius_pos : 0 < ρ
  /-- It lies in the strip. -/
  radius_le : ρ ≤ 1
  /-- It is not wider than a turn. -/
  width : hi - lo ≤ 2 * π
  /-- The first crossing is in the interval. -/
  lo_lt : lo < a
  /-- The crossings are in order. -/
  lt : a < b
  /-- The second crossing is in the interval. -/
  lt_hi : b < hi
  /-- The first function is smooth. -/
  contDiffOn : ContDiffOn ℝ ∞ q (Ioo lo hi)
  /-- Both graphs are in the box. -/
  abs_lt : ∀ u ∈ Ioo lo hi, |q u| < ρ ∧ |f u| < ρ
  /-- They meet at the two crossings. -/
  eq_iff : ∀ u ∈ Ioo lo hi, f u = q u ↔ u = a ∨ u = b
  /-- They are transverse there. -/
  deriv_ne : deriv f a ≠ deriv q a ∧ deriv f b ≠ deriv q b
  /-- The side. -/
  pos : ∀ u ∈ Ioo a b, 0 < τ * (f u - q u)
  /-- The set is the graph. -/
  mem_iff : ∀ u ∈ Ioo lo hi, ∀ y, |y| < ρ → (G (u, y) ∈ A ↔ y = q u)

variable {k : ℕ} {W : PointedMatchedCircle k} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W} {K : Set (GluedSurface L H)}
  {G : Fin H.genus → ℝ × ℝ → GluedSurface L H} {c : Fin H.genus → Circle → GluedSurface L H}
  {f : Fin H.genus → ℝ → ℝ} {i₀ : Fin H.genus} {q : ℝ → ℝ} {lo a b hi ρ τ : ℝ}

/-- **The chart of a box of a band, read on the right piece.** -/
theorem exists_rightChart (hG : IsBandFamily K G) (hK : fixedSide L H ⊆ K) (i₀ : Fin H.genus)
    {Ψ : ℝ × ℝ → ℝ × ℝ} {e lo hi : ℝ} (he : 0 < e ↔ IsPositiveAt (G i₀) 0) (he0 : e ≠ 0)
    (hw : hi - lo ≤ 2 * π) (hΨ : ContDiff ℝ ∞ Ψ) (hinj : Injective Ψ)
    (hr : ∀ p, (Ψ p).1 ∈ Ioo lo hi ∧ |(Ψ p).2| < 1)
    (hd : ∀ p, ∃ Ψ' : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt Ψ Ψ' p ∧
      0 < e * ((Ψ' (1, 0)).1 * (Ψ' (0, 1)).2 - (Ψ' (1, 0)).2 * (Ψ' (0, 1)).1)) :
    ∃ c : OpenPartialHomeomorph H.Surface ℂ, c.target = univ ∧
      c ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface ∧
      (∀ z, c.symm z = (right L H).symm (G i₀ (Ψ (z.re, z.im)))) ∧
      ∀ x ∈ c.source, 0 < CPT.planeDet (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c x) := by
  have hR : (right L H).MDifferentiable 𝓘(ℂ) 𝓘(ℂ) := mdifferentiableOn_right L H
  have ht : ∀ p, G i₀ (Ψ p) ∈ (right L H).target := fun p =>
    (symm_notMem_closure L H fun h => hG.notMem i₀ _ (hr p).2 (hK h)).1
  have hs : ∀ p, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (right L H).symm (G i₀ (Ψ p)) := fun p =>
    (StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn (right L H).open_target
      hR.2).contMDiffAt ((right L H).open_target.mem_nhds (ht p))
  have hφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun z : ℂ => G i₀ (Ψ (z.re, z.im)) :=
    (hG.isBand i₀).contMDiff.comp (hΨ.comp (Complex.equivRealProdCLM.contDiff)).contMDiff
  have hi : Injective ((right L H).symm ∘ fun z : ℂ => G i₀ (Ψ (z.re, z.im))) := fun z w h => by
    obtain ⟨h2, m, hm⟩ := (hG.isBand i₀).injective _ _ (hr _).2 (hr _).2
      ((right L H).symm.injOn (ht _) (ht _) h)
    have hm0 : m = 0 := by
      have h3 : |(m : ℝ)| < 1 := by
        refine lt_of_mul_lt_mul_right ?_ Real.two_pi_pos.le
        rw [← abs_of_pos Real.two_pi_pos, ← abs_mul, abs_of_pos Real.two_pi_pos, ← hm, abs_lt]
        constructor <;> linarith [(hr (z.re, z.im)).1.1, (hr (z.re, z.im)).1.2,
          (hr (w.re, w.im)).1.1, (hr (w.re, w.im)).1.2]
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
    rw [hm0, Int.cast_zero, zero_mul, sub_eq_zero] at hm
    have h4 := hinj (Prod.ext hm h2)
    exact Complex.ext (congrArg Prod.fst h4) (congrArg Prod.snd h4)
  obtain ⟨c, hc, hm, hcs, hdet⟩ := exists_chart_of_planeDet_pos
    (fun z => (hs _).comp z (hφ z)) hi fun z => by
      have h1 := mfderiv_comp (I'' := 𝓘(ℝ, ℂ)) (g := (right L H).symm)
        (f := fun z : ℂ => G i₀ (Ψ (z.re, z.im))) z ((hs _).mdifferentiableAt (by simp))
        ((hφ z).mdifferentiableAt (by simp))
      refine lt_of_lt_of_eq (mul_pos ?_ (planeDet_band_pos (hG.isBand i₀) he he0 (hr _).2 (hd _)))
        ((CPT.planeDet_comp _ _).symm.trans (congrArg CPT.planeDet h1.symm))
      exact lt_of_lt_of_eq (BP.det_mfderiv_pos_of_complex (hR.mdifferentiableAt_symm (ht _))
        (hR.symm.mfderiv_injective (ht _))) (planeDet_eq_det _).symm
  exact ⟨c, hc, hm, fun z => congrFun hcs z, hdet⟩

/-- A point of a band is on the graph over another one only if the bands are the same. -/
theorem mem_range_graph_iff (hG : IsBandFamily K G) (hf : IsStripFunction f) {i j : Fin H.genus}
    {p : ℝ × ℝ} (hp : |p.2| < 1) :
    G i p ∈ range (fun u => G j (u, f j u)) ↔ j = i ∧ p.2 = f i p.1 := by
  constructor
  · rintro ⟨u, hu⟩
    obtain rfl := hG.eq_of_apply_eq j i (u, f j u) p (hf.abs_lt j u) hp hu
    obtain ⟨h2, m, hm⟩ := (hG.isBand j).injective _ _ (hf.abs_lt j u) hp hu
    refine ⟨rfl, h2.symm.trans ?_⟩
    show f j u = f j p.1
    rw [show u = p.1 + m * (2 * π) by simp only at hm; linarith]
    exact (hf.periodic j).int_mul m p.1
  · rintro ⟨rfl, h⟩
    exact ⟨p.1, congrArg (G j) (Prod.ext rfl h.symm)⟩

/-- **The disc of a finger.**  Below, the circle is the graph of a function on the other side. -/
theorem exists_finger (h : IsRightSystem L H c) (hx : CrossesLower L H c) (hG : IsBandFamily K G)
    (hK : fixedSide L H ⊆ K) (hf : IsStripFunction f)
    (hc : ∀ i, range (c i) = range fun u => G i (u, f i u))
    (hB : IsLensBox (G i₀) (circleSet (lowerCircle L H)) q (f i₀) lo a b hi ρ τ) :
    ∃ (D : BirthDisc (rightDiagram h hx)) (g : Fin H.genus → ℝ → ℝ), D.IsFinger ∧
      IsStripFunction g ∧ (∀ i ≠ i₀, g i = f i) ∧
      (∀ u ∈ Ioo lo hi, |g i₀ u| < ρ ∧ τ * (g i₀ u - q u) < 0) ∧
      (∃ l r, lo < l ∧ r < hi ∧ ∀ u, (∀ m : ℤ, u + m * (2 * π) ∉ Icc l r) → g i₀ u = f i₀ u) ∧
      ∀ (c₀ : Fin H.genus → Circle → GluedSurface L H) (h₀ : IsRightSystem L H c₀)
        (hx₀ : CrossesLower L H c₀), (∀ i, range (c₀ i) = range fun u => G i (u, g i u)) →
          Nonempty (DiagramEquiv D.twisted.lower (rightDiagram h₀ hx₀)) := by
  classical
  obtain ⟨e, he, he1⟩ : ∃ e : ℝ, (0 < e ↔ IsPositiveAt (G i₀) 0) ∧ (e = 1 ∨ e = -1) := by
    by_cases hp : IsPositiveAt (G i₀) 0
    · exact ⟨1, iff_of_true one_pos hp, .inl rfl⟩
    · exact ⟨-1, iff_of_false (by norm_num) hp, .inr rfl⟩
  have he0 : e ≠ 0 := by rcases he1 with rfl | rfl <;> norm_num
  obtain ⟨Ψ, P, f₀, hΨ, hinj, hrange, hd, hα, hβ, hline, hP, hPc, hP1, hP2, hf₀,
    ⟨l, r, hl, hr, hfe⟩, hside⟩ := exists_lensChart hB.sign he1 hB.radius_pos hB.lo_lt hB.lt
      hB.lt_hi hB.contDiffOn (hf.contDiff i₀).contDiffOn (fun u hu => (hB.abs_lt u hu).1)
      (fun u hu => (hB.abs_lt u hu).2) hB.eq_iff hB.deriv_ne.1 hB.deriv_ne.2 hB.pos
  have hbox : ∀ p, (Ψ p).1 ∈ Ioo lo hi ∧ |(Ψ p).2| < ρ := fun p => by
    have hp := hrange.le (mem_range_self p)
    exact ⟨hp.1, abs_lt.2 hp.2⟩
  have hbox1 : ∀ p, (Ψ p).1 ∈ Ioo lo hi ∧ |(Ψ p).2| < 1 := fun p =>
    ⟨(hbox p).1, (hbox p).2.trans_le hB.radius_le⟩
  obtain ⟨g₀, hg₀, hgp, hgin, hgout⟩ := exists_periodic_update (hf.contDiff i₀) (hf.periodic i₀)
    hB.width hf₀ hl hr hfe
  set g : Fin H.genus → ℝ → ℝ := update f i₀ g₀ with hg
  have hgi : g i₀ = g₀ := update_self i₀ g₀ f
  have hgj : ∀ i ≠ i₀, g i = f i := fun i hi => update_of_ne hi g₀ f
  obtain ⟨ch, hct, hcm, hcs, hcd⟩ := exists_rightChart hG hK i₀ he he0 hB.width hΨ hinj hbox1 hd
  have hch : ∀ x ∈ ch.source, x = (right L H).symm (G i₀ (Ψ ((ch x).re, (ch x).im))) :=
    fun x hx => by rw [← hcs, ch.left_inv hx]
  have hgs : IsStripFunction g := by
    refine ⟨fun i => ?_, fun i => ?_, fun i u => ?_⟩ <;> by_cases hii : i = i₀
    · exact hii ▸ hgi ▸ hg₀
    · exact hgj i hii ▸ hf.contDiff i
    · exact hii ▸ hgi ▸ hgp
    · exact hgj i hii ▸ hf.periodic i
    · rw [hii, hgi]
      by_cases hu : ∃ m : ℤ, u + m * (2 * π) ∈ Ioo lo hi
      · obtain ⟨m, hm⟩ := hu
        rw [← hgp.int_mul m u, hgin _ hm]
        exact (hside _ hm).1.trans_le hB.radius_le
      · rw [hgout u fun m hm => hu ⟨m, hl.trans_le hm.1, hm.2.trans_lt hr⟩]
        exact hf.abs_lt i₀ u
    · rw [hgj i hii]
      exact hf.abs_lt i u
  -- the points of the bands on the piece
  have ht : ∀ (i : Fin H.genus) (p : ℝ × ℝ), |p.2| < 1 → G i p ∈ (right L H).target ∧
      (right L H).symm (G i p) ∉ closure H.endChart.source := fun i p hp =>
    symm_notMem_closure L H fun h' => hG.notMem i _ hp (hK h')
  have hsrc : ∀ x ∈ ch.source, x ∉ closure H.endChart.source := fun x hx => by
    rw [hch x hx]
    exact (ht i₀ _ (hbox1 _).2).2
  have hright : ∀ x ∈ ch.source, right L H x = G i₀ (Ψ ((ch x).re, (ch x).im)) := fun x hx => by
    conv_lhs => rw [hch x hx]
    exact (right L H).right_inv (ht i₀ _ (hbox1 _).2).1
  have hmem : ∀ {w : Fin H.genus → ℝ → ℝ} {d : Fin H.genus → Circle → GluedSurface L H},
      IsStripFunction w → (∀ i, range (d i) = range fun u => G i (u, w i u)) →
        ∀ x ∉ closure H.endChart.source, ∀ j,
          x ∈ range ((right L H).symm ∘ d j) ↔ right L H x ∈ range fun u => G j (u, w j u) := by
    intro w d hw hd x hx j
    have hdt : range (d j) ⊆ (right L H).target := by
      rw [hd]
      rintro _ ⟨u, rfl⟩
      exact (ht j (u, w j u) (hw.abs_lt j u)).1
    rw [← hd, range_comp]
    refine ⟨fun ⟨p, hp, hpx⟩ => ?_, fun h' => ⟨_, h', ?_⟩⟩
    · rw [← hpx, (right L H).right_inv (hdt hp)]
      exact hp
    · exact (right L H).left_inv (mem_source_of_notMem_closure L H hx)
  have hin : ∀ {w : Fin H.genus → ℝ → ℝ} {d : Fin H.genus → Circle → GluedSurface L H},
      IsStripFunction w → (∀ i, range (d i) = range fun u => G i (u, w i u)) → ∀ x ∈ ch.source, ∀ j,
        x ∈ range ((right L H).symm ∘ d j) ↔
          j = i₀ ∧ (Ψ ((ch x).re, (ch x).im)).2 = w i₀ (Ψ ((ch x).re, (ch x).im)).1 :=
    fun {w d} hw hd x hx j => by
      rw [hmem hw hd x (hsrc x hx), hright x hx, mem_range_graph_iff hG hw (hbox1 _).2]
  have hαc : ∀ x ∈ ch.source, x ∈ (rightDiagram h hx).alphaSet ↔ (ch x).im = 1 := fun x hx => by
    have h1 := right_mem_lower_iff L H (notMem_disc H (fun h' => hsrc x hx (subset_closure h'))
      (Metric.ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1)))
    rw [hright x hx] at h1
    exact h1.symm.trans ((hB.mem_iff _ (hbox _).1 _ (hbox _).2).trans (hα _))
  have hβc : ∀ x ∈ ch.source, x ∈ (rightDiagram h hx).betaSet ↔ (ch x).im = P (ch x).re :=
    fun x hx => mem_iUnion.trans ⟨fun ⟨j, hj⟩ => (hβ _).1 ((hin hf hc x hx j).1 hj).2,
      fun h' => ⟨i₀, (hin hf hc x hx i₀).2 ⟨rfl, (hβ _).2 h'⟩⟩⟩
  -- the disc
  obtain ⟨D, rfl, rfl, hDi⟩ : ∃ D : BirthDisc (rightDiagram h hx), D.chart = ch ∧ D.profile = P ∧
      ∀ x ∈ ch.source, D.isotopy 1 x ∈ (rightDiagram h hx).betaSet ↔ (ch x).im = 0 :=
    ⟨.ofGraph (H := rightDiagram h hx) ch hcm hct hP hPc hcd (disjoint_left.2 fun x hx h' =>
      hsrc x hx (subset_closure h')) hαc hβc, rfl, rfl, fun x hx =>
        BirthDisc.ofGraph_isotopy_mem_betaSet_iff (H := rightDiagram h _) ch hcm hct hP hPc hcd _
          hαc hβc hx⟩
  refine ⟨D, g, ⟨hP1, hP2⟩, hgs, hgj, fun u hu => ?_,
    ⟨l, r, hl, hr, fun u hu => hgi ▸ hgout u hu⟩, fun c₀ h₀ hx₀ hc₀ => ?_⟩
  · rw [hgi, hgin u hu]
    exact hside u hu
  -- the circles below
  have hbx : ∀ u ∈ Ioo lo hi, ∀ y, |y| < ρ → (right L H).symm (G i₀ (u, y)) ∈ D.chart.source :=
    fun u hu y hy => by
      obtain ⟨p, hp⟩ := hrange.ge (show (u, y) ∈ Ioo lo hi ×ˢ Ioo (-ρ) ρ from ⟨hu, abs_lt.1 hy⟩)
      have h1 := hcs ⟨p.1, p.2⟩
      rw [Prod.mk.eta, hp] at h1
      exact h1 ▸ D.chart.map_target (D.mem_target _)
  have hoff : ∀ {w w' : Fin H.genus → ℝ → ℝ} {d d' : Fin H.genus → Circle → GluedSurface L H},
      IsStripFunction w → (∀ i, range (d i) = range fun u => G i (u, w i u)) →
      (∀ i, range (d' i) = range fun u => G i (u, w' i u)) → (∀ u ∈ Ioo lo hi, |w i₀ u| < ρ) →
      (∀ i u, (i = i₀ → ∀ m : ℤ, u + m * (2 * π) ∉ Ioo lo hi) → w i u = w' i u) →
      ∀ x ∉ D.chart.source, ∀ j, x ∈ range ((right L H).symm ∘ d j) →
        x ∈ range ((right L H).symm ∘ d' j) := by
    intro w w' d d' hw hd hd' hwρ hww x hx j hj
    rw [range_comp, hd] at hj
    rw [range_comp, hd']
    obtain ⟨_, ⟨u, rfl⟩, rfl⟩ := hj
    refine ⟨_, ⟨u, rfl⟩, ?_⟩
    show (right L H).symm (G j (u, w' j u)) = (right L H).symm (G j (u, w j u))
    rw [hww j u]
    rintro rfl m hm
    refine hx ?_
    have hper : Periodic (fun u => G j (u, w j u)) (2 * π) := fun u => by
      show G j (u + 2 * π, w j (u + 2 * π)) = _
      rw [hw.periodic j u]
      exact (hG.isBand j).periodic u _
    have h1 := hbx _ hm _ (hwρ _ hm)
    rwa [show G j (u + m * (2 * π), w j (u + m * (2 * π))) = G j (u, w j u) from
      hper.int_mul m u] at h1
  have hagree : ∀ i u, (i = i₀ → ∀ m : ℤ, u + m * (2 * π) ∉ Ioo lo hi) → f i u = g i u := by
    intro i u hu
    by_cases hii : i = i₀
    · subst hii
      rw [hgi]
      exact (hgout u fun m hm => hu rfl m ⟨hl.trans_le hm.1, hm.2.trans_lt hr⟩).symm
    · rw [hgj i hii]
  have hlow : ∀ j x, x ∈ range (D.twisted.lower.beta j) ↔ x ∈ range ((right L H).symm ∘ c₀ j) := by
    intro j x
    have h1 : x ∈ range (D.twisted.lower.beta j) ↔
        D.isotopy 1 x ∈ range ((right L H).symm ∘ c j) := by
      have hb : ∀ s, D.twisted.lower.beta j s = (D.isotopy 1).symm ((right L H).symm (c j s)) :=
        fun s => by
          have h2 := D.twist_bot 0 ((right L H).symm (c j s))
          rwa [Complex.ofReal_zero, zero_mul] at h2
      constructor
      · rintro ⟨s, rfl⟩
        exact ⟨s, (hb s ▸ (D.isotopy 1).apply_symm_apply _).symm⟩
      · rintro ⟨s, hs⟩
        exact ⟨s, (hb s).trans ((D.isotopy 1).symm_apply_eq.2 hs)⟩
    rw [h1]
    by_cases hxs : x ∈ D.chart.source
    · have hys : D.isotopy 1 x ∈ D.chart.source := by
        by_contra hy
        have h2 := D.isotopy_of_notMem 1 _ fun h' => hy (D.disc_subset h')
        exact hy (((D.isotopy 1).injective h2).symm ▸ hxs)
      refine (hin hf hc _ hys j).trans (Iff.trans (and_congr_right fun _ => ?_)
        (hin hgs hc₀ _ hxs j).symm)
      rw [hgi, hgin _ (hbox _).1]
      exact (hβ _).trans ((hβc _ hys).symm.trans ((hDi x hxs).trans
        (hline ((D.chart x).re, (D.chart x).im)).symm))
    · rw [D.isotopy_of_notMem 1 x fun h' => hxs (D.disc_subset h')]
      exact ⟨hoff hf hc hc₀ (fun u hu => (hB.abs_lt u hu).2) hagree x hxs j,
        hoff hgs hc₀ hc (fun u hu => by rw [hgi, hgin u hu]; exact (hside u hu).1)
          (fun i u hu => (hagree i u hu).symm) x hxs j⟩
  have hdet : ∀ x : H.Surface, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
      (Diffeomorph.refl 𝓘(ℝ, ℂ) H.Surface ∞) x : ℂ →L[ℝ] ℂ).det := fun x => by
    rw [show ⇑(Diffeomorph.refl 𝓘(ℝ, ℂ) H.Surface ∞) = id from rfl, mfderiv_id]
    show 0 < (ContinuousLinearMap.id ℝ ℂ).det
    simp [ContinuousLinearMap.det]
  exact ⟨{
    map := Diffeomorph.refl 𝓘(ℝ, ℂ) H.Surface ∞
    positive := hdet
    angle_eq := rfl
    chart_image := image_id _
    chart_eq := fun _ _ => rfl
    alphaPerm := .refl _
    betaPerm := .refl _
    alpha_image := fun _ => image_id _
    beta_image := fun j => (image_id _).trans (Set.ext (hlow j))
    arc_image := fun _ => image_id _ }⟩

end FurtherProofs.BorderedGlue

end
