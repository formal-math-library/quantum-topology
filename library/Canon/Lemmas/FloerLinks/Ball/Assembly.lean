/-
Functoriality in boundaries of 4-balls from the facts about movies and about the annulus.
-/
import Canon.Knot.CobordismCategory
import Canon.Lemmas.FloerLinks.Ball.ChartExists
import Canon.Lemmas.FloerLinks.Ball.Functor
import Canon.Lemmas.FloerLinks.Ball.ChartClauses
import Canon.Lemmas.FloerLinks.Ball.StandardForm
import Canon.Lemmas.FloerLinks.Core.PictureAlgebra
import Canon.Lemmas.Knot.SphereBridge

/-!
# The assembly of functoriality in boundaries of 4-balls

The clauses about links of `ℝ³` follow from one map for each movie, and the clauses about linked
balls from the functor of the maps read in coordinates.

## Main results

* `FloerLinks.Ball.exists_unique_maps`: the clauses about links of `ℝ³`.
* `FloerLinks.Ball.exists_functor_and_charts`: the clauses about the functor.
-/

open FoamCat Knot CategoryTheory
open scoped Manifold ContDiff DirectSum

noncomputable section

namespace FloerLinks.Ball

/-- The standard form of a cobordism is a reading. -/
theorem isReading_of_isStandard {X Y : BallLink} {c : LinkChart X} {c' : LinkChart Y}
    {φ : EuclideanSpace ℝ (Fin 4) → X.space} {φ' : EuclideanSpace ℝ (Fin 4) → Y.space}
    (hc : c.IsStandard φ) (hc' : c'.IsStandard φ') {S : LinkCobordism c.link c'.link}
    {f : BallCobordism X Y} (hf : f.IsStandard φ φ' S) : IsReading f c c' S := by
  obtain ⟨-, -, hemb, hco⟩ := hf
  obtain ⟨q, hq, hoff⟩ := hco.2.1
  obtain rfl : q = spherePole := by
    have h := hq.2.2.1.symm.trans range_stereoInv_eq_compl_pole
    exact Set.singleton_eq_singleton_iff.1 (compl_injective h)
  have hhalf : ∀ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      f.embedding (φ y) = φ' (((1 + (0 : ℝ)) / 2) • (y : EuclideanSpace ℝ (Fin 4))) := fun y => by
    rw [hemb _ (Metric.sphere_subset_closedBall y.2), add_zero]
  refine ⟨_, _, spherePole, hq, hoff, ?_, fun x => ?_, ?_, fun x => ?_, hco⟩
  · rw [hc.2.1]
    exact hhalf spherePole
  · rw [hc.2.2 x]
    exact hhalf (stereoInv x)
  · show c'.point = φ' (((1 + (1 : ℝ)) / 2) • (spherePole : EuclideanSpace ℝ (Fin 4)))
    rw [hc'.2.1, add_self_div_two, one_smul]
    rfl
  · show c'.toFun x = φ' (((1 + (1 : ℝ)) / 2) • (stereoInv x : EuclideanSpace ℝ (Fin 4)))
    rw [hc'.2.2 x, add_self_div_two, one_smul]

variable {N : ℕ} {k : Type} [CommRing k]

/-- A map is that of every cobordism of the same class. -/
theorem isKhRMap_of_mk_eq (hM : HasLinkMaps N k) {a b : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) a} {M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) b}
    {S U : LinkCobordism L M} (h : Quot.mk LinkCobordism.IsotopicB S = Quot.mk _ U)
    {g : LinkKhR N k L →ₗ[k] LinkKhR N k M} :
    IsKhRMap N k S g ↔ IsKhRMap N k U g := by
  have hgen := Quot.eqvGen_exact h
  clear h
  induction hgen with
  | rel S U h => exact ⟨hM.isotopic h, hM.isotopic h.symm⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- The clauses about pictures, standard balls and maps of link cobordisms. -/
theorem exists_unique_maps (hP : HasPictures) (hM : HasOneMovieMap N k)
    (hD : HasMovieDegree N k) :
    ∃ d : ℤ, ∀ (a b : ℕ) (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) a)
      (M : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) b),
      (Nonempty (LinkPicture L) ∧
        ∀ P : LinkPicture L, Function.Bijective (LinkKhR.eval (N := N) (k := k) P)) ∧
      (∃ (X : BallLink) (φ : EuclideanSpace ℝ (Fin 4) → X.space) (l : LinkChart X)
        (h : a = X.numComponents), l.IsStandard φ ∧ ∀ i t, l.link (Fin.cast h i) t = L i t) ∧
      ∀ S : Knot.LinkCobordism L M, (∃ g, ∀ g', IsKhRMap N k S g' ↔ g' = g) ∧
        ∀ g, IsKhRMap N k S g →
          (∀ p, ∀ x ∈ LinkKhR.part L p, g x ∈ LinkKhR.part M
            (p + (0, d * AlgebraicTopology.eulerCharacteristic S.surface))) ∧
          (∀ S', S.IsotopicB S' → IsKhRMap N k S' g) ∧
          ∀ c P (T : Knot.LinkCobordism M P) (U : Knot.LinkCobordism L P) h,
            @CategoryStruct.comp Knot.LinkCob _ ⟨a, L⟩ ⟨b, M⟩ ⟨c, P⟩ (Quot.mk _ S) (Quot.mk _ T) =
              Quot.mk _ U →
            IsKhRMap N k T h → IsKhRMap N k U (h.comp g) := by
  have hL := hasLinkMaps hP hM hD
  refine ⟨1 - N, fun a b L M => ⟨⟨hP a L, eval_bijective hM hD⟩, exists_standard_chart L,
    fun S => ⟨?_, fun g hg => ⟨hL.mem_part hg, fun S' hS => hL.isotopic hS hg,
      fun c P T U h hU hh => (isKhRMap_of_mk_eq hL hU).1 (hL.stack hg hh)⟩⟩⟩⟩
  obtain ⟨g, hg, huniq⟩ := hL.existsUnique S
  exact ⟨g, fun g' => ⟨huniq g', fun e => e ▸ hg⟩⟩

/-- The clauses about the functor and the charts of linked balls. -/
theorem exists_functor_and_charts (hP : HasPictures) (hM : HasOneMovieMap N k)
    (hD : HasMovieDegree N k) (hind : IsPathIndependent N k) (hK : HasCoordinates)
    (hE : RespectsEquivalence N k) (hC : RespectsComposites N k) :
    ∃ (F : BallCat ⥤ BigradedModule k)
      (Ψ : ∀ (X : BallLink) (c : LinkChart X),
        (⨁ d, (F.obj ⟨X⟩).part d) ≃ₗ[k] LinkKhR N k c.link),
      (∀ (X : BallLink) (p : X.space) (ψ : EuclideanSpace ℝ (Fin 3) → X.space),
        X.IsChart p ψ → ∃ c : LinkChart X, c.point = p ∧ c.toFun = ψ) ∧
      (∀ (X : BallLink) (c : LinkChart X) (d : ℤ × ℤ) (m : (F.obj ⟨X⟩).part d),
        Ψ X c (DirectSum.lof k _ (fun d => (F.obj ⟨X⟩).part d) d m) ∈ LinkKhR.part c.link d) ∧
      (∀ (X : BallLink) (c c' : LinkChart X),
        (∃ q χ, BallLink.IsChartPath c c' q χ) ∧
        ∀ q χ, BallLink.IsChartPath c c' q χ →
          (∃ φ : Knot.Link.Isotopy c.link c'.link, ∀ t, X.IsLinkInChart (χ t) (φ.toFun t)) ∧
          ∀ φ : Knot.Link.Isotopy c.link c'.link, (∀ t, X.IsLinkInChart (χ t) (φ.toFun t)) →
            (∃ S : Knot.LinkCobordism c.link c'.link, S.IsTrackOf φ) ∧
            ∀ S : Knot.LinkCobordism c.link c'.link, S.IsTrackOf φ →
              IsKhRMap N k S ((Ψ X c').toLinearMap.comp (Ψ X c).symm.toLinearMap)) ∧
      (∀ (X Y : BallLink) (f : BallCobordism X Y),
        Exists f.IsAnnulusChart ∧ (∀ q, Exists (IsSphereChart q)) ∧
        ∀ Θ, f.IsAnnulusChart Θ →
          (∃ j, (∀ p, f.embedding (j p) = Θ (p, 0)) ∧
            (Manifold.sphereOrientation 3).IsBoundary j X.orientation) ∧
          (∃ q, ∀ t ∈ Set.Icc (0 : ℝ) 1, Θ (q, t) ∉ f.surface.carrier) ∧
          ∀ q τ, IsSphereChart q τ → (∀ t ∈ Set.Icc (0 : ℝ) 1, Θ (q, t) ∉ f.surface.carrier) →
            ∃ (c : LinkChart X) (c' : LinkChart Y),
              f.embedding c.point = Θ (q, 0) ∧ (∀ x, f.embedding (c.toFun x) = Θ (τ x, 0)) ∧
              c'.point = Θ (q, 1) ∧ (∀ x, c'.toFun x = Θ (τ x, 1)) ∧
              (∃ S : Knot.LinkCobordism c.link c'.link, f.IsCobordismInCoordinates Θ τ S) ∧
              ∀ S : Knot.LinkCobordism c.link c'.link, f.IsCobordismInCoordinates Θ τ S →
                IsKhRMap N k S ((Ψ Y c').toLinearMap.comp
                  ((F.map (BallCat.homMk f)).toLinearMap.comp (Ψ X c).symm.toLinearMap))) ∧
      ∀ (X Y : BallLink) (c : LinkChart X) (c' : LinkChart Y) (φ φ'),
        c.IsStandard φ → c'.IsStandard φ' → ∀ S : Knot.LinkCobordism c.link c'.link,
          (∃ f : BallCobordism X Y, f.IsStandard φ φ' S) ∧
          ∀ f : BallCobordism X Y, f.IsStandard φ φ' S →
            IsKhRMap N k S ((Ψ Y c').toLinearMap.comp
              ((F.map (BallCat.homMk f)).toLinearMap.comp (Ψ X c).symm.toLinearMap)) := by
  obtain ⟨F, Ψ, hpart, hpath, hread⟩ := exists_ballFunctor (hasLinkMaps hP hM hD) hasChartPaths
    hind hK hE hC nonempty_linkChart
  refine ⟨F, Ψ, exists_linkChart, hpart, hpath, fun X Y f => ⟨(hK X Y f).1, (hK X Y f).2.1,
    fun Θ hΘ => ?_⟩, fun X Y c c' φ φ' hc hc' S => ⟨exists_isStandard hc hc' S,
      fun f hf => hread X Y f c c' S (isReading_of_isStandard hc hc' hf)⟩⟩
  obtain ⟨hj, hq, hτ⟩ := (hK X Y f).2.2 Θ hΘ
  refine ⟨hj, hq, fun q τ hqτ hoff => ?_⟩
  obtain ⟨c, c', h1, h2, h3, h4, hS⟩ := hτ q τ hqτ hoff
  exact ⟨c, c', h1, h2, h3, h4, hS, fun S hS' =>
    hread X Y f c c' S ⟨Θ, τ, q, hqτ, hoff, h1, h2, h3, h4, hS'⟩⟩

end FloerLinks.Ball

end
