/-
The static curves below are counted by the lower diagram.
-/
import Canon.Lemmas.BorderedFloer.EmbeddedCurve.Link
import Canon.Lemmas.BorderedFloer.Strips.Assembly.OrbitSpace
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Count.CountBoundary
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Lower.Index

/-!
# Static curves and the lower diagram

The translation classes of the curves of the static twist are the points of the moduli spaces of
the lower diagram, class by class with the same index.

## Main results

* `BorderedFloer.Isotopy.TwistedDiagram.bijOn_lowerOrbits`: the correspondence.
* `BorderedFloer.Isotopy.TwistedDiagram.lowerCount_ofLower`: the static curves of index one are
  counted by the lower diagram.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer FloerAnalysis StripCover

noncomputable section

namespace BorderedFloer.Isotopy.TwistedDiagram

open AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z} {X : Type}
  [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] {J : H.StructureFamily}
  {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X}
  {u U : X → H.Surface} {v : X → ℂ} {V : Set H.Surface} {x' y' : H.lower.Generator}

variable (H) in
/-- The static twist applied to a subset of the surface times the strip. -/
def twistImage (C : Set (H.Surface × ℂ)) : Set (H.Surface × ℂ) :=
  (fun a => (H.twist.bot a.2 a.1, a.2)) '' C

omit [ChartedSpace (EuclideanHalfSpace 2) X] in
/-- The image of the moving map. -/
theorem IsLowerMap.image_eq (hl : H.IsLowerMap Pm Pp u v U) :
    (fun q => (U q, v q)) '' (Pm ∪ Pp ∪ E)ᶜ =
      H.twistImage ((fun q => (u q, v q)) '' (Pm ∪ Pp ∪ E)ᶜ) := by
  rw [twistImage, image_image]
  exact image_congr fun q hq => by rw [hl.eq_apply q fun h => hq (.inl h)]

/-- The static twist commutes with the translations. -/
theorem twistImage_translate (τ : ℝ) (C : Set (H.Surface × ℂ)) :
    H.twistImage (H.toAnalyticBorderedDiagram.translatePoint τ '' C) =
      H.toAnalyticBorderedDiagram.translatePoint τ '' H.twistImage C := by
  rw [twistImage, twistImage, image_image, image_image]
  refine image_congr fun a _ => ?_
  show (H.twist.bot (a.2 + τ * Complex.I) a.1, _) = (H.twist.bot a.2 a.1, _)
  rw [H.twist.bot_apply_eq (z := a.2 + τ * Complex.I) (w := a.2) (by simp)]
  rfl

/-- The images of the translates of a static map. -/
theorem image_orbit
    (w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)) :
    (fun w => H.twistImage (Strips.graph H.toAnalyticBorderedDiagram w)) ''
        range (fun τ => translate τ w) =
      H.lower.translates (H.twistImage (Strips.graph H.toAnalyticBorderedDiagram w)) := by
  rw [← range_comp]
  have key : ∀ τ, H.twistImage (Strips.graph H.toAnalyticBorderedDiagram (translate τ w)) =
      H.toAnalyticBorderedDiagram.translatePoint (-τ) ''
        H.twistImage (Strips.graph H.toAnalyticBorderedDiagram w) := fun τ => by
    rw [Strips.graph_translate, twistImage_translate]
  exact (congrArg range (funext key)).trans ((Equiv.neg ℝ).surjective.range_comp fun r =>
    H.toAnalyticBorderedDiagram.translatePoint r ''
      H.twistImage (Strips.graph H.toAnalyticBorderedDiagram w))

omit [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] in
/-- The windings of the tautological map of a curve. -/
theorem exists_hasWindingAt {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
    {H : TwistedDiagram Z} {J : H.StructureFamily} {x y : H.Generator} {Pm Pp E : Set X}
    {u : X → H.Surface} {v : X → ℂ} (h : H.IsCurve J x y ρs Pm Pp E u v)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw : Strips.IsTautological H.toAnalyticBorderedDiagram Pm Pp u v w) :
    ∃ n : H.Surface → ℤ, ∀ a ∉ H.alphaSet ∪ H.betaSet, HasWindingAt a w (n a) := by
  have : T2Space H.Surface := RiemannSurface.toT2Space
  have h' := isSimpleCurve_of_isCurve h
  choose! n hn using fun a (ha : a ∉ H.alphaSet ∪ H.betaSet) =>
    FloerAnalysis.exists_hasWindingAt (u := w) (w := a) fun z hz p hp i e => ha <| by
      have hmem := hp ▸ SymmetricProductSpace.mem_points_mk.2 ⟨i, e⟩
      rcases le_total 0 z.re with hr | hr
      exacts [.inl ((h'.points_mem hw hz).1 hr a hmem), .inr ((h'.points_mem hw hz).2 hr a hmem)]
  exact ⟨n, hn⟩

/-- A static map is determined by the image of the moving map. -/
theorem IsLowerMap.eq_of_image_eq {X' : Type} [TopologicalSpace X']
    [ChartedSpace (EuclideanHalfSpace 2) X'] {Pm' Pp' E' : Set X'} {u' U' : X' → H.Surface}
    {v' : X' → ℂ} (hl : H.IsLowerMap Pm Pp u v U) (hl' : H.IsLowerMap Pm' Pp' u' v' U')
    (h : H.lower.IsEmbeddedCurve J x' y' ρs Pm Pp E U v)
    (h' : H.lower.IsEmbeddedCurve J x' y' ρs Pm' Pp' E' U' v')
    {w w' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw : Strips.IsTautological H.toAnalyticBorderedDiagram Pm Pp u v w)
    (hw' : Strips.IsTautological H.toAnalyticBorderedDiagram Pm' Pp' u' v' w')
    (hC : (fun q => (U q, v q)) '' (Pm ∪ Pp ∪ E)ᶜ =
      (fun q => (U' q, v' q)) '' (Pm' ∪ Pp' ∪ E')ᶜ) : w = w' := by
  obtain ⟨Φ, hm, hp, hE, hu, hv⟩ := h.exists_homeomorph_of_image_eq h' hC
  have hPP : ∀ q, Φ q ∈ Pm' ∪ Pp' ↔ q ∈ Pm ∪ Pp := fun q => by
    rw [← hm, ← hp, ← image_union, Φ.injective.mem_set_image]
  have hEE : ∀ q, Φ q ∈ E' ↔ q ∈ E := fun q => by rw [← hE, Φ.injective.mem_set_image]
  have hin : ∀ {c : ℂ}, c.re ∈ Ioo (0 : ℝ) 1 → ∀ q, q ∉ Pm ∪ Pp →
      (v q = c ∨ v' (Φ q) = c) → v' (Φ q) = v q := fun {c} hc q hq hqc => by
    refine hv q fun hq' => hq'.elim hq fun hqE => hc.2.ne ?_
    rcases hqc with hqc | hqc
    · exact hqc ▸ CurveProjection.re_east h hqE
    · exact hqc ▸ CurveProjection.re_east h' ((hEE q).2 hqE)
  refine hw.unique_of_equiv hw' (φ := Φ) (fun c hc => ⟨fun q hq => ⟨fun hh => hq.1 ((hPP q).1 hh),
    (hin hc q hq.1 (.inl hq.2)).trans hq.2⟩, Φ.injective.injOn, fun q' hq' => ?_⟩) fun q hq hre => ?_
  · obtain ⟨q, rfl⟩ := Φ.surjective q'
    have hq : q ∉ Pm ∪ Pp := fun hh => hq'.1 ((hPP q).2 hh)
    exact ⟨q, ⟨hq, (hin hc q hq (.inr hq'.2)).symm.trans hq'.2⟩, rfl⟩
  · have h1 := hl'.eq_apply (Φ q) fun hh => hq ((hPP q).1 hh)
    rw [hu q, hl.eq_apply q hq, hin hre q hq (.inl rfl)] at h1
    exact (H.twist.bot.injective _ h1).symm

/-- **The static curves below are the curves of the lower diagram**, up to translation and with the
same index. -/
theorem bijOn_lowerOrbits {W : H.Surface → ℂ} (hW : IsAngularField H W) (hV : V ∈ 𝓝 H.puncture)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hx : x'.1 = x.1) (hy : y'.1 = y.1) (m : ℚ) :
    BijOn (fun O => (fun w => H.twistImage (Strips.graph H.toAnalyticBorderedDiagram w)) '' O)
      {O | ∃ n, H.embeddedIndex x y n ρs = m ∧ O ∈ H.lowerOrbits J x y n ρs}
      {O | ∃ n, H.lower.embeddedIndex x' y' n ρs = m ∧
        O ∈ H.lower.imageModuliSpace J x' y' n ρs} := by
  have hcurve : ∀ {n w}, w ∈ tautMaps H.bot J x y n ρs →
      ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 2) X)
        (Pm Pp E : Set X) (u U : X → H.Surface) (v : X → ℂ), H.IsLowerMap Pm Pp u v U ∧
        H.bot.IsCurve J x y ρs Pm Pp E u v ∧
        H.lower.IsEmbeddedCurve J x' y' ρs Pm Pp E U v ∧
        Strips.IsTautological H.toAnalyticBorderedDiagram Pm Pp u v w ∧
        H.twistImage (Strips.graph H.toAnalyticBorderedDiagram w) =
          (fun q => (U q, v q)) '' (Pm ∪ Pp ∪ E)ᶜ := by
    rintro n w ⟨-, X, _, _, Pm, Pp, E, u, v, h, hw⟩
    have hl := isLowerMap_moving h
    refine ⟨X, _, _, Pm, Pp, E, u, _, v, hl, h, (hl.isCurve_iff hJ hx hy).1 h, hw, ?_⟩
    rw [hl.image_eq]
    exact congrArg H.twistImage (graph_eq_image h hw)
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨n, hm, w, hw, rfl⟩
    obtain ⟨X, _, _, Pm, Pp, E, u, U, v, hl, h, hK, hwt, hC⟩ := hcurve hw
    have := h.source.1
    have := h.source.2
    obtain ⟨n', hn', -⟩ := CurveLocalDegree.exists_isDomain (H := H.lower) hJ
      (Strips.isSimpleCurve_of_isCurve hK)
    exact ⟨n', (hl.embeddedIndex_eq h hW hV hJ hx hy ⟨w, hwt, hw.1⟩ hn').trans hm, _,
      ⟨X, _, _, Pm, Pp, E, U, v, hK, hn', hC⟩, (image_orbit w).symm⟩
  · rintro _ ⟨n, -, w, hw, rfl⟩ _ ⟨n', -, w', hw', rfl⟩ he
    obtain ⟨X, _, _, Pm, Pp, E, u, U, v, hl, h, hK, hwt, hC⟩ := hcurve hw
    obtain ⟨X', _, _, Pm', Pp', E', u', U', v', hl', h', hK', hwt', hC'⟩ := hcurve hw'
    have he' := (congrArg H.lower.translates hC.symm).trans (((image_orbit (H := H) w).symm.trans
      he).trans ((image_orbit (H := H) w').trans (congrArg H.lower.translates hC')))
    have hself : ∀ C, C ∈ H.lower.translates C := fun C => ⟨0, by simp⟩
    obtain ⟨r, hr⟩ := he'.symm ▸ hself ((fun q => (U' q, v' q)) '' (Pm' ∪ Pp' ∪ E')ᶜ)
    have hlr : H.IsLowerMap Pm Pp u (fun q => v q + r * Complex.I) U :=
      ⟨fun q hq => (hl.eq_apply q hq).trans (congrFun (H.twist.bot_apply_eq (by simp)) _),
        hl.eventually_eq⟩
    have hww : translate (-r) w = w' := hlr.eq_of_image_eq hl' (hK.translate r) hK'
      (Strips.isTautological_translate hwt r) hwt' ((image_image _ _ _).symm.trans hr)
    refine ((Equiv.subRight r).surjective.range_comp fun τ => translate τ w).symm.trans
      (congrArg range (funext fun τ => ?_))
    rw [← hww, Orbits.translate_translate, neg_add_eq_sub]
    rfl
  · rintro _ ⟨n', hm, _, ⟨X, _, _, Pm, Pp, E, U, v, hK, hn', rfl⟩, rfl⟩
    obtain ⟨u, hl⟩ := exists_isLowerMap hK
    have h : H.bot.IsCurve J x y ρs Pm Pp E u v := (hl.isCurve_iff hJ hx hy).2 hK
    obtain ⟨w, hw, -⟩ := (isSimpleCurve_of_isCurve h).exists_isTautological
    obtain ⟨n, hn⟩ := exists_hasWindingAt h hw
    refine ⟨_, ⟨n, (hl.embeddedIndex_eq h hW hV hJ hx hy ⟨w, hw, hn⟩ hn').symm.trans hm, w,
      ⟨hn, X, _, _, Pm, Pp, E, u, v, h, hw⟩, rfl⟩,
        (image_orbit (H := H) w).trans (congrArg H.lower.translates ?_)⟩
    exact (congrArg H.twistImage (graph_eq_image h hw)).trans hl.image_eq.symm

/-- **The static curves of index one are counted by the lower diagram.** -/
theorem lowerCount_ofLower {W : H.Surface → ℂ} (hW : IsAngularField H W) (hV : V ∈ 𝓝 H.puncture)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (x y : H.lower.Generator) (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) :
    lowerCount J (H.ofLower x) (H.ofLower y) ρs = H.lower.curveCount J x y ρs := by
  have h := bijOn_lowerOrbits (x := H.ofLower x) (y := H.ofLower y) (x' := x) (y' := y) (ρs := ρs)
    hW hV hJ rfl rfl 1
  exact (congrArg Nat.cast (h.image_eq ▸ h.injOn.ncard_image).symm).trans
    (AnalyticBorderedDiagram.curveCount_eq_imageCount (H := H.lower) ⟨V, hV, hJ⟩ x y ρs).symm

end BorderedFloer.Isotopy.TwistedDiagram
