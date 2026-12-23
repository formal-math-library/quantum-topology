/-
Readings of a surface in a bordism of 3-spheres through charts of two linked balls.
-/
import Canon.Lemmas.Manifold.OrientedBoundaryPreserves
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.ReadingsAgree
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.ShellChange
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.SurfaceReading

/-!
# Readings of a surface in a bordism

The ends of a bordism of 3-spheres are made the boundaries of two linked balls.  Product coordinates
and a chart of the sphere whose point misses the surface at all heights give a link cobordism between
the links in charts of these balls, and the map of its homology depends on none of the choices.

## Main definitions and results

* `FurtherTheorems.LinksInSpheres.IsChartReading`: a surface read through charts of two linked balls.
* `FurtherTheorems.LinksInSpheres.agree_of_isChartReading`: any two readings agree.
-/

open BordismB FoamCat Set Manifold Function Metric Module FloerLinks FloerLinks.Ball
open Lasagna.GlTwo (R3)
open scoped ContDiff Topology

noncomputable section

namespace FurtherTheorems.LinksInSpheres

/-- Euclidean four-space. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of four-space. -/
private abbrev S₃ : Type := sphere (0 : E₄) 1

variable {M N : ClosedOrientedManifold 3} {W : BordismB M N} {X Y : BallLink}

/-- The link cobordism `S` is the surface `C` read in the coordinates `Θ` and the chart `τ` of the
sphere less `q`, and its ends are seen in the charts `a` and `b` of the linked balls whose boundaries
are the ends of the bordism through `i` and `j`. -/
structure IsChartReading (i : M.carrier → X.space) (j : N.carrier → Y.space)
    (C : OrientedSurface (𝓡∂ 4) W.carrier) (f : S₃ → M.carrier) (g : S₃ → N.carrier)
    (Θ : S₃ × ℝ → W.carrier) (q : S₃) (τ : R3 → S₃) {a : LinkChart X} {b : LinkChart Y}
    (S : Knot.LinkCobordism a.link b.link) : Prop where
  /-- The chart of the sphere. -/
  isSphereChart : IsSphereChart q τ
  /-- Its point misses the surface at all heights. -/
  off : ∀ t ∈ Icc (0 : ℝ) 1, Θ (q, t) ∉ C.carrier
  /-- The point of the first chart. -/
  lower_point : a.point = i (f q)
  /-- The map of the first chart. -/
  lower_toFun : ∀ x, a.toFun x = i (f (τ x))
  /-- The point of the second chart. -/
  upper_point : b.point = j (g q)
  /-- The map of the second chart. -/
  upper_toFun : ∀ x, b.toFun x = j (g (τ x))
  /-- The surface is read. -/
  isReadIn : IsReadIn C Θ τ S

/-- A positive parametrisation of a boundary followed by a positive diffeomorphism. -/
theorem isBoundary_comp {i : M.carrier → X.space} (hi : M.orientation.IsBoundary i X.orientation)
    {f : S₃ ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M.carrier} (hf : (sphereOrientation 3).Preserves M.orientation f) :
    (sphereOrientation 3).IsBoundary (i ∘ f) X.orientation :=
  hi.comp_of_preserves (f.contMDiff.of_le (by simp)) f.toHomeomorph.isEmbedding f.surjective hf

variable {N' : ℕ} {k : Type} [CommRing k] (hM : HasLinkMaps N' k)
  (hS : ∀ n, Lasagna.SphereBlind (linkFunctor hM n))
  (hT : ∀ n, Lasagna.ForgetsTurns (linkFunctor hM n)) (hP : HasChartPaths)
  (hind : IsPathIndependent N' k)
include hM hS hT hP hind

/-- **Readings of one surface agree.** -/
theorem agree_of_isChartReading {i : M.carrier → X.space} {j : N.carrier → Y.space}
    (his : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ i) (hib : M.orientation.IsBoundary i X.orientation)
    (hjs : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ j) (hjb : N.orientation.IsBoundary j Y.orientation)
    {C : OrientedSurface (𝓡∂ 4) W.carrier} {f f' : S₃ ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M.carrier}
    {g g' : S₃ ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N.carrier}
    (hf : (sphereOrientation 3).Preserves M.orientation f)
    (hf' : (sphereOrientation 3).Preserves M.orientation f')
    (hg : (sphereOrientation 3).Preserves N.orientation g)
    {Θ Θ' : S₃ × ℝ → W.carrier} {Φ : W.carrier → S₃ × ℝ} (hΘ : IsSlabChart W f g Θ)
    (hΦ : IsSlabInverse Θ Φ) (hΘ' : IsSlabChart W f' g' Θ') {q q' : S₃} {τ τ' : R3 → S₃}
    {a a' : LinkChart X} {b b' : LinkChart Y} {S : Knot.LinkCobordism a.link b.link}
    {T : Knot.LinkCobordism a'.link b'.link} (h : IsChartReading i j C f g Θ q τ S)
    (h' : IsChartReading i j C f' g' Θ' q' τ' T) : Agree N' k S T := by
  let R : ShellFrame X Y :=
    { omitted := q
      chart := τ
      isSphereChart' := h.isSphereChart
      bottom := i ∘ f
      contMDiff_bottom' := his.comp f.contMDiff
      isBoundary_bottom' := isBoundary_comp hib hf
      top := j ∘ g
      contMDiff_top' := hjs.comp g.contMDiff
      isBoundary_top' := isBoundary_comp hjb hg
      lower := a
      upper := b
      lower_point' := h.lower_point
      lower_toFun' := h.lower_toFun
      upper_point' := h.upper_point
      upper_toFun' := h.upper_toFun
      cobordism := S }
  have hid : ∀ (p : S₃), ∀ t ∈ Icc (0 : ℝ) 1,
      Θ (p, t) = Θ (LinkedBall.radialDir (id (shellAt p t)), shellLevel (id (shellAt p t))) :=
    fun p t ht => by
      rw [id, radialDir_shellAt p (by linarith [ht.1]), shellLevel_shellAt p (by linarith [ht.1])]
  have hends : ∀ {D : E₄ → E₄} (_ : IsShellMap D) {f' : S₃ → M.carrier} {g' : S₃ → N.carrier}
      {Θ' : S₃ × ℝ → W.carrier} (_ : IsSlabChart W f' g' Θ') (_ : ∀ p : S₃, ∀ t ∈ Icc (0 : ℝ) 1,
        Θ' (p, t) = Θ (LinkedBall.radialDir (D (shellAt p t)), shellLevel (D (shellAt p t)))),
      (∀ p, f' p = f (endMap D 0 p)) ∧ ∀ p, g' p = g (endMap D 1 p) := by
    intro D hD f' g' Θ' hΘ' hDΘ
    refine ⟨fun p => ?_, fun p => ?_⟩
    · have h := hDΘ p 0 ⟨le_rfl, zero_le_one⟩
      rw [hD.apply_shellAt (Or.inl rfl), radialDir_shellAt _ (by norm_num),
        shellLevel_shellAt _ (by norm_num), hΘ'.bottom, hΘ.bottom] at h
      exact congrArg Prod.snd (W.injective_inCollar h)
    · have h := hDΘ p 1 ⟨zero_le_one, le_rfl⟩
      rw [hD.apply_shellAt (Or.inr rfl), radialDir_shellAt _ (by norm_num),
        shellLevel_shellAt _ (by norm_num), hΘ'.top, hΘ.top] at h
      exact congrArg Prod.snd (W.injective_outCollar h)
  have hread : ∀ {D : E₄ → E₄} (_ : IsShellMap D) {f' : S₃ → M.carrier} {g' : S₃ → N.carrier}
      {Θ' : S₃ × ℝ → W.carrier} (_ : IsSlabChart W f' g' Θ') (_ : ∀ p : S₃, ∀ t ∈ Icc (0 : ℝ) 1,
        Θ' (p, t) = Θ (LinkedBall.radialDir (D (shellAt p t)), shellLevel (D (shellAt p t))))
      {q' : S₃} {τ' : R3 → S₃} {a' : LinkChart X} {b' : LinkChart Y}
      {T : Knot.LinkCobordism a'.link b'.link} (_ : IsChartReading i j C f' g' Θ' q' τ' T),
      ∃ T₁ : Knot.LinkCobordism a'.link b'.link, R.IsShellReading D q' τ' T₁ ∧ T.IsotopicB T₁ := by
    intro D hD f' g' Θ' hΘ' hDΘ q' τ' a' b' T h'
    obtain ⟨hf', hg'⟩ := hends hD hΘ' hDΘ
    exact isotopicB_of_chartChange hΘ.contMDiffOn h.isReadIn h.off hD hDΘ h'.isSphereChart h'.off
      ⟨h'.lower_point.trans (congrArg i (hf' _)), fun x => (h'.lower_toFun x).trans
        (congrArg i (hf' _)), h'.upper_point.trans (congrArg j (hg' _)),
        fun x => (h'.upper_toFun x).trans (congrArg j (hg' _))⟩ h'.isReadIn
  obtain ⟨D, hD, hDΘ⟩ := exists_shellMap hf hf' hΘ hΦ hΘ'
  obtain ⟨S₁, hS₁, hSS₁⟩ := hread IsShellMap.refl hΘ hid h
  obtain ⟨T₁, hT₁, hTT₁⟩ := hread hD hΘ' hDΘ h'
  exact Agree.trans hM hP hind (agree_of_isotopicB hM hP hind hSS₁)
    (Agree.trans hM hP hind (agree_id hM hS hT hP hind (R := R) rfl hS₁ hT₁)
      (Agree.symm hM hP hind (agree_of_isotopicB hM hP hind hTT₁)))

end FurtherTheorems.LinksInSpheres

end
