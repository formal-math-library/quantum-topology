/-
Slides of the arcs of a diagram and slides of stages.
-/
import Canon.Bridge.Proofs.Sutured.Nice.BandSum.Handleslide
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.Proofs.DiscClearing
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.Curves
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.CurveSlides
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Normalise.AlphaImage
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.FurtherProofs.BorderedNice.Proofs.Stage
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.SlidLine

/-!
# Slides of the arcs

An arc of a diagram slides over an α-circle, along an annulus on one side of the circle.  At a site
whose bridge runs in this annulus the lower circle over the arc is slid over that of the circle.
The α-curves after the slide are moved, off the chart at the puncture, to curves whose lower circles
are those after the slide at the site.

## Main definitions

* `FurtherProofs.BorderedSlides.IsArcAnnulus`: the annuli.

## Main results

* `FurtherProofs.BorderedSlides.exists_isArcAnnulus`: the two kinds of slides of α-curves.
* `FurtherProofs.BorderedSlides.IsArcAnnulus.exists_alphaCurves`: the moved α-curves.
-/

open scoped Manifold ContDiff Real
open Set Function Metric FloerAnalysis
open BorderedFloer BorderedFloer.Gluing BoundaryCoordinates
open Canon.Floer.Heegaard
open FloerAnalysis.Isotopy (AmbientIsotopy)
open FloerTheory.BorderedMoves (AlphaCurves BetaCurves slideAnnulus slideProfile)
open FloerTheory.BorderedUniqueness.Glue (curvesDiagram IsSlideOff)
open FurtherProofs.BorderedNice

noncomputable section

namespace FurtherProofs.BorderedSlides

variable {k : ℕ} {Z : PointedMatchedCircle k} {C : AnalyticBorderedDiagram Z.reverse}
  {H : AnalyticBorderedDiagram Z}

/-- An annulus on one side of the α-circle `j`, off the closed chart and the other α-curves, in
which the arc `i` passes the hole on one side before a slide and on the other side after it. -/
structure IsArcAnnulus (A : AlphaCurves H 1) (b : Bool) (i : Fin (2 * k)) (j : Fin H.alphaCount)
    (U : Set ℂ) (g : ℂ → H.Surface) : Prop where
  isOpen : IsOpen U
  subset : slideAnnulus ⊆ U
  injOn : InjOn g U
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g U
  injective_mfderiv : ∀ z ∈ U, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z)
  image_sphere : g '' sphere 0 1 = range (H.alpha j)
  disjoint_chart : Disjoint (g '' slideAnnulus) (closure H.endChart.source)
  disjoint_arc : ∀ i', i' ≠ i → Disjoint (g '' slideAnnulus) (range (H.arc i'))
  disjoint_alpha : ∀ j', j' ≠ j → Disjoint (g '' slideAnnulus) (range (H.alpha j'))
  arc_inter : range (H.arc i) ∩ g '' slideAnnulus =
    g '' (slideAnnulus ∩ {z | z.im = if b then slideProfile z.re else 2})
  new_inter : range (A.arc i) ∩ g '' slideAnnulus =
    g '' (slideAnnulus ∩ {z | z.im = if b then 2 else slideProfile z.re})
  diff_eq : range (A.arc i) \ g '' slideAnnulus = range (H.arc i) \ g '' slideAnnulus
  arc_eq : ∀ i', i' ≠ i → range (A.arc i') = range (H.arc i')

/-- Off the half disc a glued arc is its arc. -/
theorem right_mem_gluedArc_iff {y : H.Surface} (hy : y ∉ H.endChart.symm '' ball 0 (1 / 2))
    (i : Fin (2 * k)) : right C H y ∈ gluedArc C H i ↔ y ∈ range (H.arc i) :=
  ⟨mem_arc_of_right C H hy, fun h => (mem_gluedArc_iff C H i _).2 (.inr (.inl ⟨y, ⟨h, hy⟩, rfl⟩))⟩

/-- A point off the closed chart is off the half disc. -/
theorem notMem_halfDisc {y : H.Surface} (hy : y ∉ closure H.endChart.source) :
    y ∉ H.endChart.symm '' ball 0 (1 / 2) :=
  notMem_disc H (fun h => hy (subset_closure h)) (ball_subset_ball (by norm_num))

variable {A : AlphaCurves H 1} {b : Bool} {i : Fin (2 * k)} {j : Fin H.alphaCount} {U : Set ℂ}
  {g : ℂ → H.Surface}

/-- **The two kinds of slides** off the chart: a circle over a circle, or an arc over a circle along
an annulus. -/
theorem exists_isArcAnnulus
    (h : IsSlideOff (closure H.endChart.source) H.alpha H.arc A.alpha A.arc) :
    ((∀ i, range (A.arc i) = range (H.arc i)) ∧ IsSmoothHandleslide
      (closure H.endChart.source ∪ ⋃ i, range (H.arc i)) H.alpha A.alpha) ∨
    ∃ σ : Equiv.Perm (Fin H.alphaCount), (∀ l, range (A.alpha (σ l)) = range (H.alpha l)) ∧
      ∃ b i j U g, IsArcAnnulus A b i j U g := by
  refine h.imp_right ?_
  rintro ⟨ha, i, j, U, g, hl, hU, hsub, hinj, hg, hdiff, hgj, hav, hli, haj, hend, hout⟩
  have hmem : ∀ l, ∃ l', range (A.alpha l') = range (H.alpha l) := fun l => by
    have h : range (H.alpha l) ∈ range (range ∘ A.alpha) := ha ▸ mem_range_self l
    exact h
  choose σ hσ using hmem
  have hσi : Injective σ := fun l l' h => by
    by_contra hne
    have hd : Disjoint (range (H.alpha l)) (range (H.alpha l')) := H.circle_spec.2.2.2 hne
    rw [← hσ l, ← hσ l', h, disjoint_self] at hd
    exact (range_nonempty (A.alpha (σ l'))).ne_empty hd
  refine ⟨Equiv.ofBijective σ hσi.bijective_of_finite, hσ, ?_⟩
  rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨false, i, j, U, g, hU, hsub, hinj, hg, hdiff, hgj, hav, hli, haj, h1, h2, hout, hl⟩
  · exact ⟨true, i, j, U, g, hU, hsub, hinj, hg, hdiff, hgj, hav, hli, haj, h2, h1, hout, hl⟩

/-- A point of the annulus is on a curve when its coordinate is on the model of the curve. -/
theorem IsArcAnnulus.mem_iff (h : IsArcAnnulus A b i j U g) {R : Set H.Surface} {T : Set ℂ}
    (hR : R ∩ g '' slideAnnulus = g '' (slideAnnulus ∩ T)) {z : ℂ} (hz : z ∈ slideAnnulus) :
    g z ∈ R ↔ z ∈ T := by
  refine ⟨fun h' => ?_, fun h' => (hR.superset ⟨z, ⟨hz, h'⟩, rfl⟩).1⟩
  obtain ⟨y, hy, hyz⟩ := hR.subset ⟨h', z, hz, rfl⟩
  exact h.injOn (h.subset hy.1) (h.subset hz) hyz ▸ hy.2

/-- The annulus is in smooth coordinates of the surface. -/
theorem IsArcAnnulus.exists_chart (h : IsArcAnnulus A b i j U g) :
    ∃ c : OpenPartialHomeomorph ℂ H.Surface, c.source = U ∧ ⇑c = g ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c c.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c.symm c.target := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real H.Surface
  have hbij : ∀ {L : ℂ →L[ℝ] ℂ}, Injective L → Bijective L := fun {L} hL =>
    ⟨hL, LinearMap.surjective_of_injective (f := L.toLinearMap) hL⟩
  obtain ⟨c, hcs, -, hcg, hc, hc'⟩ := Manifold.exists_openPartialHomeomorph_of_injOn
    (I := 𝓘(ℝ, ℂ)) (J := 𝓘(ℝ, ℂ)) (n := ∞) h.isOpen h.injOn fun z hz =>
      Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint
        (Filter.eventually_of_mem (h.isOpen.mem_nhds hz) fun y hy =>
          h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hy))
        (hbij (h.injective_mfderiv z hz))
  exact ⟨c, hcs, hcg, hc, hc'⟩

/-- **The moved curves.**  An isotopy in coordinates off the closed chart, the α-circles and all
arcs but one moves this arc alone. -/
theorem exists_movedCurves {e : OpenPartialHomeomorph ℂ H.Surface}
    (he : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e e.source)
    (he' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e.symm e.target) {V : Set ℂ} (hV : V ⊆ e.source)
    {Θ : ℝ → ℂ → ℂ} (hΘ : Manifold.IsSupportedFamily V Θ)
    (hchart : Disjoint (e '' V) (closure H.endChart.source)) {σ : Equiv.Perm (Fin H.alphaCount)}
    (hα : ∀ l, range (A.alpha (σ l)) = range (H.alpha l))
    (harc : ∀ i', i' ≠ i → range (A.arc i') = range (H.arc i'))
    (hVα : ∀ j, Disjoint (e '' V) (range (H.alpha j)))
    (hVarc : ∀ i', i' ≠ i → Disjoint (e '' V) (range (H.arc i'))) :
    ∃ (A' : AlphaCurves H 1) (Φ : AmbientIsotopy 𝓘(ℝ, ℂ) (closure H.endChart.source)),
      (∀ l, A'.alpha l = Φ.map 1 ∘ A.alpha (σ l)) ∧ (∀ l, A'.arc l = Φ.map 1 ∘ A.arc l) ∧
      (∀ l, range (A'.alpha l) = range (H.alpha l)) ∧
      (∀ i', i' ≠ i → range (A'.arc i') = range (H.arc i')) ∧
      range (A'.arc i) \ e '' V = range (A.arc i) \ e '' V ∧
      ∀ v ∈ V, e (Θ 1 v) ∈ range (A'.arc i) ↔ e v ∈ range (A.arc i) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real H.Surface
  obtain ⟨Φ₀, hΦ₀⟩ := Sutured.Slides.exists_isotopy_in_coordinates e he he' hV hΘ
  set Φ := Φ₀.restrict (fun x hx hxV => Set.disjoint_right.1 hchart hx hxV :
    closure H.endChart.source ⊆ (e '' V)ᶜ)
  have hmap : ∀ v ∈ V, Φ.map 1 (e v) = e (Θ 1 v) := fun v hv => hΦ₀ 1 v (hV hv)
  have hfix : ∀ x, x ∉ e '' V → Φ.map 1 x = x := fun x hx => Φ₀.map_eq_self 1 x hx
  have hfixed : ∀ {s : Set H.Surface}, Disjoint (e '' V) s → Φ.map 1 '' s = s := fun {s} hs =>
    (EqOn.image_eq fun x hx => hfix x (Set.disjoint_right.1 hs hx)).trans (image_id s)
  obtain ⟨A', hα', harc'⟩ := FloerTheory.BorderedUniqueness.Lower.exists_alphaCurves_image A (Φ.map 1)
    (fun x hx => Φ.map_eq_self 1 x hx) σ
  refine ⟨A', Φ, hα', harc', fun l => ?_, fun i' hi' => ?_, ?_, fun v hv => ?_⟩
  · rw [hα', range_comp, hα, hfixed (hVα l)]
  · rw [harc', range_comp, harc i' hi', hfixed (hVarc i' hi')]
  · rw [harc', range_comp]
    refine Subset.antisymm ?_ fun x hx => ⟨⟨x, hx.1, hfix x hx.2⟩, hx.2⟩
    rintro _ ⟨⟨y, hy, rfl⟩, hyV⟩
    have hyV' : y ∉ e '' V := by
      rintro ⟨v, hv, rfl⟩
      exact hyV ⟨Θ 1 v, hΘ.mapsTo 1 hv, (hmap v hv).symm⟩
    rw [hfix y hyV']
    exact ⟨hy, hyV'⟩
  · have hinj : Injective (Φ.map 1) := (Φ.map 1).injective
    rw [harc', range_comp, ← hmap v hv, hinj.mem_set_image]

/-- **The lower circles of curves that differ in one arc.**  When the glued arc is a given set in
the place where the arcs differ and elsewhere, it is this set. -/
theorem range_lowerFamily_eq {A' : AlphaCurves H 1} {B : BetaCurves H 1} (hx : A'.Crosses B)
    (hα : ∀ l, range (A'.alpha l) = range (H.alpha l))
    (harc : ∀ i', i' ≠ i → range (A'.arc i') = range (H.arc i')) {D : Set H.Surface}
    (hD : Disjoint D (closure H.endChart.source))
    (hdiff : range (A'.arc i) \ D = range (H.arc i) \ D) {S : Set (Capped C H)}
    (hS : S \ right C H '' D = gluedArc C H i \ right C H '' D)
    (hSD : ∀ y ∈ D, right C H y ∈ S ↔ y ∈ range (A'.arc i)) (l : Fin (curveCount C H)) :
    range (lowerFamily C (curvesDiagram A' B hx) l) =
      if lowerIndex C H l = .inr i then S else range (lowerFamily C H l) := by
  show range (lowerCircle C (curvesDiagram A' B hx) (lowerIndex C H l)) =
    if lowerIndex C H l = .inr i then S else range (lowerCircle C H (lowerIndex C H l))
  have hhalf : ∀ y ∈ D, y ∉ H.endChart.symm '' ball 0 (1 / 2) := fun y hy =>
    notMem_halfDisc (Set.disjoint_left.1 hD hy)
  rcases lowerIndex C H l with (l | l) | l
  · rw [if_neg (by simp)]
    rfl
  · rw [if_neg (by simp)]
    show range (right C H ∘ A'.alpha l) = range (right C H ∘ H.alpha l)
    rw [range_comp, hα, range_comp]
  · have hrange : ∀ p : Capped C H,
        p ∈ range (lowerCircle C (curvesDiagram A' B hx) (.inr l)) ↔
          p ∈ gluedArc C (curvesDiagram A' B hx) l := fun p =>
      Set.ext_iff.1 (range_gluedArcCircle C (curvesDiagram A' B hx) l) p
    have hnew : ∀ p : Capped C H, p ∈ gluedArc C (curvesDiagram A' B hx) l ↔
        (∃ x ∈ range (C.arc l) \ C.endChart.symm '' ball 0 (1 / 2), left C H x = p) ∨
        (∃ y ∈ range (A'.arc l) \ H.endChart.symm '' ball 0 (1 / 2), right C H y = p) ∨
        ∃ q, Z.reverse.matching q = l ∧ ∃ r ∈ Ioo (1 / 8 : ℝ) (1 / 2), neckPoint C H q r = p :=
      mem_gluedArc_iff C (curvesDiagram A' B hx) l
    have hold : range (lowerCircle C H (.inr l)) = gluedArc C H l := range_gluedArcCircle C H l
    rw [hold]
    refine Set.ext fun (p : Capped C H) => (hrange p).trans ?_
    by_cases hl : l = i
    · subst hl
      rw [if_pos rfl]
      by_cases hp : p ∈ right C H '' D
      · obtain ⟨y, hy, rfl⟩ := hp
        exact (right_mem_gluedArc_iff (H := curvesDiagram A' B hx) (hhalf y hy) l).trans
          (hSD y hy).symm
      · have h1 : p ∈ S ↔ p ∈ gluedArc C H l :=
          ⟨fun h => (hS.subset ⟨h, hp⟩).1, fun h => (hS.superset ⟨h, hp⟩).1⟩
        refine (hnew p).trans (Iff.trans ?_ ((mem_gluedArc_iff C H l p).symm.trans h1.symm))
        refine or_congr Iff.rfl (or_congr ⟨?_, ?_⟩ Iff.rfl)
        · rintro ⟨y, hy, rfl⟩
          exact ⟨y, ⟨(hdiff.subset ⟨hy.1, fun h => hp ⟨y, h, rfl⟩⟩).1, hy.2⟩, rfl⟩
        · rintro ⟨y, hy, rfl⟩
          exact ⟨y, ⟨(hdiff.superset ⟨hy.1, fun h => hp ⟨y, h, rfl⟩⟩).1, hy.2⟩, rfl⟩
    · rw [if_neg fun h => hl (Sum.inr_injective h)]
      refine (hnew p).trans (Iff.trans ?_ (mem_gluedArc_iff C H l p).symm)
      rw [harc l hl]

/-- The slid circle of a site is a smooth circle. -/
theorem exists_slidEmbedding {m n : ℕ} {X : CurveSystem (Capped C H) m n}
    {o : Canon.ManifoldOrientation (𝓡 2) (Capped C H)} (site : X.SlideSite o) :
    ∃ f : Circle → Capped C H, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ f ∧
      range f = site.slidCircle := by
  obtain ⟨(f : Circle → Capped C H), hf, hfγ⟩ := site.slidCurve.exists_isSmoothEmbedding_circle o
  refine ⟨f, Sutured.Nice.isSmoothEmbedding_complex (F := cappedFrame C H) hf,
    Subset.antisymm ?_ (range_subset_iff.2 fun u => ⟨_, hfγ u⟩)⟩
  rintro _ ⟨z, rfl⟩
  obtain ⟨u, rfl⟩ := Circle.exp_surjective z
  refine ⟨u / (2 * π), (hfγ _).symm.trans ?_⟩
  rw [mul_div_cancel₀ u Real.two_pi_pos.ne']

/-- **An arc slid over a circle.**  At a site whose bridge runs in the gate, the slid circle of the
capped surface is, up to an isotopy off the chart, the circle of the arc after the slide. -/
theorem IsArcAnnulus.exists_alphaCurves (h : IsArcAnnulus A b i j U g)
    {σ : Equiv.Perm (Fin H.alphaCount)} (hα : ∀ l, range (A.alpha (σ l)) = range (H.alpha l)) :
    ∃ O : Set (Capped C H), IsOpen O ∧ range (lowerCircle C H (.inr i)) ⊆ O ∧
      range (lowerCircle C H (.inl (.inr j))) ⊆ O ∧
      ∀ {n : ℕ} {X : CurveSystem (Capped C H) (curveCount C H) n}
        {o : Canon.ManifoldOrientation (𝓡 2) (Capped C H)} (site : X.SlideSite o),
        (∀ l, X.beta l = range (lowerFamily C H l)) → lowerIndex C H site.src = .inr i →
        lowerIndex C H site.over = .inl (.inr j) →
        (∀ q ∈ bridgeDomain site.width, 2 ≤ q.2 → site.map q ∈ O) →
        (∀ x y, |x| < site.width → 0 < y → y < 3 →
          site.map (x, y) ∈ right C H '' (g '' slideGate)) →
        ∃ (A' : AlphaCurves H 1) (Φ : AmbientIsotopy 𝓘(ℝ, ℂ) (closure H.endChart.source)),
          (∀ l, A'.alpha l = Φ.map 1 ∘ A.alpha (σ l)) ∧ (∀ l, A'.arc l = Φ.map 1 ∘ A.arc l) ∧
          ∀ B (hx : A'.Crosses B) l,
            range (lowerFamily C (curvesDiagram A' B hx) l) = site.slidSystem.beta l := by
  obtain ⟨Ψ, φ, hs, hΨ, hΨ', hball, ht, hW, hcurves⟩ := exists_slideWindow b
  obtain ⟨c₀, hc₀s, hc₀g, hc₀, hc₀'⟩ := h.exists_chart
  set e : OpenPartialHomeomorph ℂ H.Surface := Ψ.trans c₀ with hedef
  have heg : ∀ v, e v = g (Ψ v) := fun v => congrFun hc₀g (Ψ v)
  have he : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e e.source :=
    hc₀.comp hΨ.contMDiff.contMDiffOn fun v hv => hv.2
  have he' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e.symm e.target :=
    hΨ'.contMDiffOn.comp (hc₀'.mono inter_subset_left) fun y hy => hy.2
  set W : Set ℂ := Ψ ⁻¹' {z | 1 ≤ ‖z‖} with hWdef
  set K : Set ℂ := Ψ ⁻¹' closedBall 0 1 with hKdef
  have hann : ∀ v ∈ W, Ψ v ∈ slideAnnulus := fun v hv =>
    ⟨hv, (mem_ball_zero_iff.1 (hball (Ψ.map_source (hs ▸ mem_univ v)))).le⟩
  have hchart : ∀ v ∈ W, e v ∉ closure H.endChart.source := fun v hv =>
    Set.disjoint_left.1 h.disjoint_chart ⟨Ψ v, hann v hv, (heg v).symm⟩
  have hWe : W ⊆ e.source := fun v hv =>
    ⟨show v ∈ Ψ.source from hs ▸ mem_univ v, show Ψ v ∈ c₀.source from hc₀s ▸ h.subset (hann v hv)⟩
  -- the coordinates of the capped surface
  set E : OpenPartialHomeomorph ℂ (Capped C H) := e.trans (right C H) with hE
  have hWE : W ⊆ E.source := fun v hv => ⟨hWe hv, mem_piece' C H (notMem_halfDisc (hchart v hv))⟩
  have hright : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (right C H) (right C H).source :=
    Stab.contMDiffOn_real ConformalSewing.contMDiffOn_toRight_symm
  have hright' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (right C H).symm (right C H).target :=
    Stab.contMDiffOn_real ConformalSewing.contMDiffOn_toRight
  have hEs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ E E.source :=
    hright.comp (he.mono inter_subset_left) fun v hv => hv.2
  have hEs' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ E.symm E.target :=
    he'.comp (hright'.mono inter_subset_left) fun y hy => hy.2
  have hEe : ∀ v, E v = right C H (e v) := fun v => rfl
  -- points of the annulus in the middle are in the plane
  have hmid : ∀ z : ℂ, |z.re| ≤ 2 → z.im ∈ Icc (-3 : ℝ) 2 → Ψ (Ψ.symm z) = z := fun z h1 h2 =>
    Ψ.right_inv (ht z (by linarith) (by rw [slideProfile_of_abs_le h1]; exact h2.1) h2.2)
  have hdisc : ∀ z : ℂ, ‖z‖ < 3 / 2 → Ψ (Ψ.symm z) = z := fun z hz => by
    have h1 := (Complex.abs_re_le_norm z).trans_lt hz
    have h2 := abs_lt.1 ((Complex.abs_im_le_norm z).trans_lt hz)
    exact hmid z (by linarith) ⟨by linarith, by linarith⟩
  -- the circles in the plane
  set a : Set (Capped C H) := range (lowerCircle C H (.inr i)) with hadef
  set c : Set (Capped C H) := range (lowerCircle C H (.inl (.inr j))) with hcdef
  have haarc : a = gluedArc C H i := range_gluedArcCircle C H i
  have hold : ∀ v ∈ W, E v ∈ a ↔ v.im = 0 := fun v hv => by
    rw [← (hcurves v).1, haarc, hEe, right_mem_gluedArc_iff (notMem_halfDisc (hchart v hv)), heg]
    exact h.mem_iff h.arc_inter (hann v hv)
  have hc : c = right C H '' (g '' sphere 0 1) := by
    rw [h.image_sphere, ← range_comp]
    rfl
  have hcE : c ⊆ E '' (W ∩ K) := by
    rw [hc]
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    have hz := mem_sphere_zero_iff_norm.1 hz
    have hz' := hdisc z (by linarith)
    refine ⟨Ψ.symm z, ⟨?_, ?_⟩, by rw [hEe, heg, hz']⟩
    · rw [hWdef, mem_preimage, hz']
      exact hz.ge
    · rw [hKdef, mem_preimage, hz']
      exact mem_closedBall_zero_iff.2 hz.le
  have hEc : ∀ v ∈ W ∩ K, E v ∈ c := fun v hv => by
    rw [hc, hEe, heg]
    exact mem_image_of_mem _ (mem_image_of_mem _
      (mem_sphere_zero_iff_norm.2 ((mem_closedBall_zero_iff.1 hv.2).antisymm hv.1)))
  -- the neighbourhood of both circles
  have hopen : ∀ {T : Set ℂ}, IsOpen T → IsOpen (E '' (E.source ∩ Ψ ⁻¹' T)) := fun hT =>
    E.isOpen_image_source_inter (hT.preimage hΨ.continuous)
  have hspec := lowerCircle_spec C H
  obtain ⟨O, hO, haO, hcO, hpar⟩ := exists_isOpen_parallel (a := a) (c := c)
    (isCompact_range (hspec.1 _).contMDiff.continuous)
    (isCompact_range (hspec.1 _).contMDiff.continuous) (hspec.2 (by simp))
    (hopen (T := ball 0 (5 / 4)) isOpen_ball)
    (fun y hy => by
      obtain ⟨v, hv, rfl⟩ := hcE hy
      exact mem_image_of_mem _ ⟨hWE hv.1, mem_ball_zero_iff.2
        ((mem_closedBall_zero_iff.1 hv.2).trans_lt (by norm_num))⟩)
    (hopen (T := ball 0 1) isOpen_ball)
    (hopen (T := {z | 1 < ‖z‖ ∧ ‖z‖ < 5 / 4})
      ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)))
    (Set.disjoint_left.2 fun y hy hy' => by
      obtain ⟨v, hv, rfl⟩ := hy
      obtain ⟨v', hv', he'⟩ := hy'
      obtain rfl := E.injOn hv'.1 hv.1 he'
      exact hv'.2.1.not_gt (mem_ball_zero_iff.1 hv.2))
    (fun y hy => by
      obtain ⟨⟨v, hv, rfl⟩, hyc⟩ := hy
      have hv2 := mem_ball_zero_iff.1 hv.2
      rcases lt_trichotomy ‖Ψ v‖ 1 with h1 | h1 | h1
      · exact .inl ⟨v, ⟨hv.1, mem_ball_zero_iff.2 h1⟩, rfl⟩
      · exact absurd (hEc v ⟨h1.ge, mem_closedBall_zero_iff.2 h1.le⟩) hyc
      · exact .inr ⟨v, ⟨hv.1, h1, hv2⟩, rfl⟩)
  refine ⟨O, hO, haO, hcO, fun {n X o} site hX hsrc hover hends hstrip => ?_⟩
  have hXsrc : X.beta site.src = a := by
    rw [hX]
    exact congrArg (fun l => range (lowerCircle C H l)) hsrc
  have hXover : X.beta site.over = c := by
    rw [hX]
    exact congrArg (fun l => range (lowerCircle C H l)) hover
  have hgate : ∀ z ∈ slideGate, Ψ (Ψ.symm z) = z := fun z hz =>
    hmid z hz.2.1.le (Ioo_subset_Icc_self hz.2.2)
  have hstrip' : ∀ x y, |x| < site.width → 0 < y → y < 3 →
      site.map (x, y) ∈ E '' (Ψ ⁻¹' slideGate) := fun x y h1 h2 h3 => by
    obtain ⟨_, ⟨z, hz, rfl⟩, hze⟩ := hstrip x y h1 h2 h3
    exact ⟨Ψ.symm z, by rw [mem_preimage, hgate z hz]; exact hz, by rw [hEe, heg, hgate z hz, hze]⟩
  have hring : ∀ x, site.map (x, 5 / 2) ∈ E '' (Ψ ⁻¹' slideGate) := fun x => by
    obtain ⟨v, hv, hve⟩ := hpar site hXover hends (fun ⟨v, hv, hve⟩ => by
      obtain ⟨v', hv', hve'⟩ := hstrip' 0 (5 / 2) (by simpa using site.width_pos) (by norm_num)
        (by norm_num)
      obtain rfl := E.injOn hv.1 (hWE hv'.1.le) (hve.trans hve'.symm)
      exact hv'.1.not_gt (mem_ball_zero_iff.1 hv.2)) x
    have h1 := (Complex.abs_re_le_norm (Ψ v)).trans_lt hv.2.2
    have h2 := abs_lt.1 ((Complex.abs_im_le_norm (Ψ v)).trans_lt hv.2.2)
    exact ⟨v, ⟨hv.2.1, by linarith, by linarith, by linarith⟩, hve⟩
  obtain ⟨f, hf, hfr⟩ := exists_slidEmbedding site
  obtain ⟨Θ, hΘ, hΘ₁, hΘ₂⟩ := exists_supportedFamily_slid site
    (fun l l' hl => by
      show Disjoint (X.beta l) (X.beta l')
      rw [hX, hX]
      exact hspec.2 ((lowerIndex C H).injective.ne hl))
    hf hfr (hspec.1 (.inr i)).contMDiff.continuous (hspec.1 (.inr i)).isEmbedding.injective
    hXsrc.symm hEs hEs' hW hWE (fun v hv => hXsrc ▸ hold v hv) (fun v hv => hXover ▸ hEc v hv)
    (hXover ▸ hcE) hstrip' hring
  have hKW : Kᶜ ⊆ W := hW.compl_subset
  have hKann : e '' Kᶜ ⊆ g '' slideAnnulus := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨Ψ v, hann v (hKW hv), (heg v).symm⟩
  have hjK : Disjoint (e '' Kᶜ) (range (H.alpha j)) := by
    rw [← h.image_sphere]
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨v, hv, rfl⟩ ⟨z, hz, hze⟩
    rw [heg] at hze
    have hz := mem_sphere_zero_iff_norm.1 hz
    have hzv := h.injOn (h.subset ⟨hz.ge, by linarith⟩) (h.subset (hann v (hKW hv))) hze
    exact hv (mem_closedBall_zero_iff.2 (hzv ▸ hz.le))
  obtain ⟨A', Φ, hΦ, hΦα, hα', harc', hdiff, hmoved⟩ := exists_movedCurves he he' (hKW.trans hWe) hΘ
    (h.disjoint_chart.mono_left hKann) hα h.arc_eq
    (fun j' => by
      rcases eq_or_ne j' j with rfl | hj
      · exact hjK
      · exact (h.disjoint_alpha j' hj).mono_left hKann)
    (fun i' hi' => (h.disjoint_arc i' hi').mono_left hKann)
  refine ⟨A', Φ, hΦ, hΦα, fun B hx l => ?_⟩
  have hdiff' : range (A.arc i) \ e '' Kᶜ = range (H.arc i) \ e '' Kᶜ := by
    ext x
    refine and_congr_left fun hx => ?_
    by_cases hxa : x ∈ g '' slideAnnulus
    · obtain ⟨z, hz, rfl⟩ := hxa
      rw [h.mem_iff h.new_inter hz, h.mem_iff h.arc_inter hz]
      have key : z.im = 2 ↔ z.im = slideProfile z.re := by
        have hsmall : |z.re| ≤ 3 → slideProfile z.re ≤ z.im → z.im ≤ 2 → ‖z‖ ≤ 1 := by
          intro h1 h2 h3
          have hz' := Ψ.right_inv (ht z h1 h2 h3)
          by_contra h4
          refine hx ⟨Ψ.symm z, fun h5 => h4 ?_, by rw [heg, hz']⟩
          rw [← hz']
          exact mem_closedBall_zero_iff.1 h5
        have hle := (slideProfile_mem z.re).2
        by_cases h1 : |z.re| ≤ 3
        · refine ⟨fun h2 => ?_, fun h2 => ?_⟩
          · have h3 := hsmall h1 (h2 ▸ hle) h2.le
            linarith [(abs_le.1 ((Complex.abs_im_le_norm z).trans h3)).2]
          · have h3 := hsmall h1 h2.ge (h2 ▸ hle)
            rw [slideProfile_of_abs_le (by linarith [(Complex.abs_re_le_norm z).trans h3])] at h2
            linarith [(abs_le.1 ((Complex.abs_im_le_norm z).trans h3)).1]
        · rw [slideProfile_of_le (not_le.1 h1).le]
      cases b
      exacts [key.symm, key]
    · exact ⟨fun h' => (h.diff_eq.subset ⟨h', hxa⟩).1, fun h' => (h.diff_eq.superset ⟨h', hxa⟩).1⟩
  have hEK : E '' Kᶜ = right C H '' (e '' Kᶜ) := image_comp (right C H) e Kᶜ
  rw [range_lowerFamily_eq hx hα' harc' (h.disjoint_chart.mono_left hKann) (hdiff.trans hdiff')
    (S := site.slidCircle) ?_ ?_ l]
  · show _ = update X.beta site.src site.slidCircle l
    rcases eq_or_ne l site.src with rfl | hl
    · rw [if_pos hsrc, update_self]
    · rw [if_neg fun h => hl ((lowerIndex C H).injective (h.trans hsrc.symm))]
      exact (hX l).symm.trans (update_of_ne hl _ _).symm
  · rw [← hEK, ← haarc, ← hXsrc, hΘ₂]
  · rintro _ ⟨v', hv', rfl⟩
    obtain ⟨v, rfl⟩ := (hΘ.bijective 1).2 v'
    have hv : v ∈ Kᶜ := (hΘ.mem_iff 1 v).1 hv'
    rw [hmoved v hv, heg v, h.mem_iff h.new_inter (hann v (hKW hv))]
    exact (hΘ₁ v hv).trans (hcurves v).2.symm

end FurtherProofs.BorderedSlides
