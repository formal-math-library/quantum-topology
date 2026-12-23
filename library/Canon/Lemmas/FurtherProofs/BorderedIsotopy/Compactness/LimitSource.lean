/-
The source of a limit of tautological maps.
-/
import Canon.Lemmas.BorderedFloer.Strips.Compactness.LimitSource
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.ClosedStrip
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.LimitDisc

/-!
# The source of the limit

The tuples of a limit of tautological maps, completed by the generators at the two ends, are the
fibres of a branched cover of the closed disc, so they are the values of a map of a compact
Riemann surface with boundary over its projection to the strip.  Off the exceptional points that
map follows the sheets of the limit, so it is a curve there.

## Main definitions

* `BorderedFloer.Isotopy.IsLimitSource`: a surface over the strip with the tuples of a map.

## Main results

* `BorderedFloer.Isotopy.IsLimitMap.exists_source`: it exists.
* `BorderedFloer.Isotopy.IsLimitMap.isSurfaceCurveOn_of_mem`: continuous choices of points of the
  limit are curves.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Metric FloerAnalysis DiscBranchedCover CauchyTransform

noncomputable section

namespace BorderedFloer.Isotopy

open Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {J : H.StructureFamily} {M : ℕ} {V : Set H.Surface}

namespace IsLimitMap

variable {w : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {W : ℝ × ℝ → SymmetricProductSpace H.Surface H.genus} {B : Set ℂ}

/-- **The limit has a source.** -/
theorem exists_source (h : IsLimitMap H J M w W B)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) (hV : IsOpen V)
    (hpV : H.puncture ∈ V) :
    ∃ (x y : H.Generator) (X : Type) (_ : TopologicalSpace X)
      (_ : ChartedSpace (EuclideanHalfSpace 2) X) (Pm Pp : Set X) (f : X → ℂ)
      (u : X → H.Surface) (v : X → ℂ), IsLimitSource H.1 W B x y Pm Pp f u v ∧
        (∀ a ∈ x.1, ∀ᶠ b in 𝓝 a, ∀ z, H.twist.bot z b = b) ∧
        ∀ a ∈ y.1, ∀ᶠ b in 𝓝 a, ∀ z, H.twist.top z b = b := by
  obtain ⟨x, y, wW, hW, hwx, hwy, hfix⟩ := h.exists_disc hJ
  set F : ℂ → SymmetricProductSpace H.Surface H.genus :=
    fun ζ => diskExtension wW (-Complex.I * ζ) with hF
  have hrot : MapsTo (fun ζ : ℂ => -Complex.I * ζ) (closedBall 0 1) (closedBall 0 1) :=
    fun ζ hζ => by simpa using hζ
  have hFc : ContinuousOn F (closedBall 0 1) :=
    StripDisc.continuousOn_diskExtension.comp (by fun_prop) hrot
  have hdisc : ∀ z : ℂ, -Complex.I * StripCover.toDisc z = stripMap z := fun z => by
    rw [StripCover.toDisc, stripMap, ← mul_div_assoc, mul_comm Complex.I (Real.pi : ℂ)]
  have hFW : ∀ z : ℂ, z.re ∈ Icc (0 : ℝ) 1 → F (StripCover.toDisc z) = W (z.re, z.im) :=
    fun z hz => by
      rw [← hW (z.re, z.im) ⟨hz, mem_univ _⟩, hF]
      simp only [hdisc, stripForm, Complex.re_add_im]
  -- points of the disc other than the ends
  have hback : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ζ ≠ 1 → ζ ≠ -1 →
      (stripInv (-Complex.I * ζ)).re ∈ Icc (0 : ℝ) 1 ∧
        StripCover.toDisc (stripInv (-Complex.I * ζ)) = ζ :=
    fun ζ hζ h1 h2 => StripCover.toDisc_stripInv hζ h1 h2
  have hF1 : F 1 = diskExtension wW (-Complex.I) := by simp [hF]
  have hF2 : F (-1) = diskExtension wW Complex.I := by simp [hF]
  set B' := StripCover.toDisc '' (B ∩ {z | z.re ∈ Icc (0 : ℝ) 1})
  have hn : ∀ ζ ∈ closedBall (0 : ℂ) 1, ζ ∉ B' →
      (SymmetricProductSpace.points (F ζ)).Nodup := fun ζ hζ hζB => by
    by_cases h1 : ζ = 1
    · rw [h1, hF1]; exact hwx.1
    by_cases h2 : ζ = -1
    · rw [h2, hF2]; exact hwy.1
    obtain ⟨hre, hd⟩ := hback ζ (mem_closedBall_zero_iff.1 hζ) h1 h2
    rw [← hd, hFW _ hre]
    exact h.nodup_closedStrip hJ hV hpV hre fun hz => hζB ⟨_, ⟨hz, hre⟩, hd⟩
  obtain ⟨X, _, f, u, _, _, hpar, hu, hmem, hfin⟩ :=
    SymmetricProductSpace.exists_tupleCover ((h.finite.inter_of_left _).image _) hFc hn
  obtain ⟨_, hB, hdm, hnc, hbd⟩ := hpar.exists_borderedRiemannSurface
  have hfib : ∀ z : ℂ, z.re ∈ Icc (0 : ℝ) 1 → ∀ q, f q = StripCover.toDisc z ↔
      q ∉ {q | f q = 1} ∪ {q | f q = -1} ∧ stripInv (-Complex.I * f q) = z := fun z hz q => by
    refine ⟨fun e => ⟨?_, by rw [e, hdisc, stripInv_stripMap hz]⟩, fun ⟨h1, h2⟩ => ?_⟩
    · rintro (e' | e')
      · exact (StripCover.toDisc_ne hz).1 (e.symm.trans e')
      · exact (StripCover.toDisc_ne hz).2 (e.symm.trans e')
    · rw [← h2, (hback (f q) (hdm.norm_le q) (fun e => h1 (.inl e)) fun e => h1 (.inr e)).2]
  have hend : ∀ (c : ℂ) (g : H.Generator), ‖c‖ = 1 → (SymmetricProductSpace.points (F c)).Nodup →
      (∀ a, a ∈ SymmetricProductSpace.points (F c) ↔ a ∈ g.1) →
      InjOn u {q | f q = c} ∧ u '' {q | f q = c} = g.1 := fun c g hc hnd hg => by
    obtain ⟨s, hs, hsw⟩ := hfin c (mem_closedBall_zero_iff.2 hc.le) (.inr hc)
    refine ⟨fun a ha b hb => Multiset.inj_on_of_nodup_map (hsw ▸ hnd) a ((hs a).2 ha) b
      ((hs b).2 hb), ext fun a => ?_⟩
    rw [← hg a, hmem c (mem_closedBall_zero_iff.2 hc.le) a]
    rfl
  refine ⟨x, y, X, inferInstance, _, {q | f q = 1}, {q | f q = -1}, f, u,
    fun q => stripInv (-Complex.I * f q), ⟨⟨inferInstance, hB⟩, hpar, ⟨hdm, hnc⟩, hbd,
      fun q => ⟨Iff.rfl, Iff.rfl⟩, fun q => rfl, hu, fun z hz a => ?_, fun z hz hzB => ?_,
      hend 1 x norm_one (hF1 ▸ hwx.1) (hF1 ▸ hwx.2),
      hend (-1) y (by simp) (hF2 ▸ hwy.1) (hF2 ▸ hwy.2)⟩, hfix⟩
  · rw [← hFW z hz, hmem _ (mem_closedBall_zero_iff.2 (StripCover.norm_toDisc_le hz))]
    simp only [hfib z hz, and_assoc]
  · obtain ⟨s, hs, hsw⟩ := hfin (StripCover.toDisc z)
      (mem_closedBall_zero_iff.2 (StripCover.norm_toDisc_le hz)) (by
        rcases hzB with hzB | hzB
        · refine .inl fun ⟨z', ⟨h1, h2⟩, e⟩ => hzB ?_
          rwa [← StripCover.toDisc_inj h2 hz e]
        · exact .inr (StripCover.norm_toDisc_of_line hzB))
    exact ⟨s, fun q => (hs q).trans (hfib z hz q), by rw [← hFW z hz, hsw]⟩

/-- **Continuous choices of points of the limit give curves.**  For a continuous map picking a
point of the limit over a holomorphic family of unexceptional points of the open strip the moving
map is a curve. -/
theorem isSurfaceCurveOn_of_mem (h : IsLimitMap H J M w W B)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) {D : Set ℂ}
    (hD : IsOpen D) {γ : ℂ → ℂ} (hγ : DifferentiableOn ℂ γ D)
    (hγD : ∀ z ∈ D, (γ z).re ∈ Ioo (0 : ℝ) 1 ∧ γ z ∉ B) {c : ℂ → H.Surface}
    (hc : ContinuousOn c D)
    (hmem : ∀ z ∈ D, c z ∈ SymmetricProductSpace.points (W ((γ z).re, (γ z).im))) :
    IsSurfaceCurveOn J (fun z => H.twist (γ z) (c z)) γ D := by
  have hcT : ContinuousOn (fun z => H.twist (γ z) (c z)) D :=
    H.twist.contMDiff_toFun.continuous.comp_continuousOn (f := fun z => (γ z, c z))
      (hγ.continuousOn.prodMk hc)
  have hloc : ∀ z₀ ∈ D, ∃ U, IsOpen U ∧ z₀ ∈ U ∧ U ⊆ D ∧ ∃ T, IsSurfaceCurveOn J T γ U ∧
      EqOn (fun z => H.twist (γ z) (c z)) T U := fun z₀ hz₀ => by
    obtain ⟨r, hr, hsub, φ, Tn, T, -, hmk, hT, -, -⟩ :=
      h.exists_sheets hJ (hγD z₀ hz₀).1 (hγD z₀ hz₀).2
    have hγc : ContinuousAt γ z₀ := (hγ.differentiableAt (hD.mem_nhds hz₀)).continuousAt
    have hinj : Function.Injective (T (γ z₀)) := by
      rw [← SymmetricProductSpace.nodup_points_mk, hmk _ (mem_ball_self hr)]
      exact h.nodup hJ (hγD z₀ hz₀).1 (hγD z₀ hz₀).2
    have h0 := hmem z₀ hz₀
    rw [← hmk _ (mem_ball_self hr), SymmetricProductSpace.mem_points_mk] at h0
    obtain ⟨i, hi⟩ := h0
    have hev : ∀ᶠ z in 𝓝 z₀, z ∈ D ∧ γ z ∈ ball (γ z₀) r ∧
        ∀ j, j ≠ i → H.twist (γ z) (c z) ≠ H.twist (γ z) (T (γ z) j) := by
      refine (hD.eventually_mem hz₀).and ((hγc.eventually_mem (ball_mem_nhds _ hr)).and
        (eventually_all.2 fun j => ?_))
      by_cases hj : j = i
      · exact .of_forall fun _ hne => absurd hj hne
      have hTj : ContinuousAt (fun z => H.twist (γ z) (T (γ z) j)) z₀ :=
        ((((hT j).smooth _ (mem_ball_self hr)).contMDiffAt
          (isOpen_ball.mem_nhds (mem_ball_self hr))).continuousAt).comp hγc
      filter_upwards [((hcT z₀ hz₀).continuousAt (hD.mem_nhds hz₀)).ne_iff_eventually_ne hTj |>.1
        (fun e => hj (hinj (hi.trans ((H.twist.injective _).eq_iff.1 e))).symm)]
        with z hz _ using hz
    obtain ⟨U, hUsub, hUo, hz₀U⟩ := _root_.mem_nhds_iff.1 hev
    refine ⟨U, hUo, hz₀U, fun z hz => (hUsub hz).1, fun z => H.twist (γ z) (T (γ z) i),
      (hT i).comp_holomorphic hUo (hγ.mono fun z hz => (hUsub hz).1)
        fun z hz => (hUsub hz).2.1, fun z hz => ?_⟩
    obtain ⟨hzD, hzb, hne⟩ := hUsub hz
    have h1 := hmem z hzD
    rw [← hmk _ hzb, SymmetricProductSpace.mem_points_mk] at h1
    obtain ⟨j, hj⟩ := h1
    by_cases hji : j = i
    · simp only [← hj, hji]
    · exact absurd (by rw [hj]) (hne j hji)
  refine ⟨hJ.1, fun t ht a e he => (hJ.2 t ht).1 a e he, hD, fun z hz => ?_, hγ,
    fun z hz => (hγD z hz).1, fun z hz => ?_⟩
  · obtain ⟨U, hUo, hzU, -, T, hT, heq⟩ := hloc z hz
    exact (((hT.smooth z hzU).contMDiffAt (hUo.mem_nhds hzU)).congr_of_eventuallyEq
      (heq.eventuallyEq_of_mem (hUo.mem_nhds hzU))).contMDiffWithinAt
  · obtain ⟨U, hUo, hzU, -, T, hT, heq⟩ := hloc z hz
    rw [(heq.eventuallyEq_of_mem (hUo.mem_nhds hzU)).mfderiv_eq,
      show H.twist (γ z) (c z) = T z from heq hzU]
    exact hT.equation z hzU

end IsLimitMap

end BorderedFloer.Isotopy

end
