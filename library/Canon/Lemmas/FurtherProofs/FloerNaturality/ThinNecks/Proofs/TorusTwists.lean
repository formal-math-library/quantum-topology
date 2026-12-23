/-
Twists of the torus off a thin pair of circles act trivially on Floer complexes.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.MovedSystems.Proofs.TrivialMotions
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.BentSystems
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.QuietData
import Canon.Lemmas.FurtherProofs.FloerNaturality.ThinNecks.Proofs.TwistTransport
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.ExistsSetup

/-!
# Twists of the torus

A torus takes the place of a disc of a surface. Two families of circles off the disc get one more
circle each: the lower circle of the torus and a thin circle over it. A diffeomorphism of the torus
that is the identity near the disc and near these two circles, for example a twist along them, acts
on the complexes of circles of the new surface. It fixes the circles of one vertex, and over a short
neck the identification of the two complexes at this vertex is the identity. So it acts as the
identifications of the complexes.

## Main results

* `FurtherProofs.FloerNaturality.exists_isPositivePath_thinMarks`: the paths on the neck.
* `FurtherProofs.FloerNaturality.moveIso_torusTwist`: twists act as the identifications.
-/

open CategoryTheory Set Function Metric HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality FurtherProofs.NeckTriangles
open FloerAnalysis.Isotopy
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- **Positive paths that are the complex structure when a disc passes a marked point** of thin
circles. -/
theorem exists_isPositivePath_thinMarks {D : MultiDiagram 3} (Δ : MultiAnalyticData D)
    {S : Set (D.Generator 0 1)} (hS : FlavourLevels.IsClassClosed (D.pair 0 1 (by decide)) S)
    {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1 / 8) :
    ∃ (R : ℝ) (q : Fin 3 → ℂ) (hq : IsThinMarking h q R) (J : D.PathOn),
      (Δ.pairData 0 1 (by decide)).IsPath J ∧
      IsPositivePath (D := D.pair 0 1 (by decide)) S J ∧
      ∀ e, (thinCircles h0 h1 hq).IsDisc 0 1 e → ∀ z, e z ∈ markDiscs q (2 * R) →
        ∀ x, ∀ v : Fin D.d → ℂ, J (stripCoordinate z) x v = Complex.I • v := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨J, hJ, hI⟩ := exists_isRegularPath_eq_I Δ (p := 3) (by norm_num) ENNReal.ofNat_ne_top
    (show (0 : Fin 3) ≠ 1 by decide)
  obtain ⟨q, z₀, hq⟩ := exists_thinMarks h0 h1 1
  obtain ⟨R, hR, -, hD⟩ := (hq univ Filter.univ_mem).exists
  have hlow : IsLowRegular (D := D.pair 0 1 (by decide)) 3 S J :=
    fun x _ y _ φ μ _ _ u hu hne => hJ.regular hJ.path x y u ⟨hu.2.1, hu.2.2.2⟩ hne
  refine ⟨R, q, hR, J, hJ.path, ⟨fun x hx y h => (hS x y h).1 hx, fun x hx y hy φ μ hμ u hu hne =>
    hlow.one_le (A := Δ.pairData 0 1 (by decide)) (by norm_num) ENNReal.ofNat_ne_top hJ.path hx hy
      hμ hu hne⟩, fun e he z hz x v => ?_⟩
  obtain ⟨⟨a, b, -, hW⟩, hol⟩ := he
  have h4 := hD e ⟨⟨a, b, hW⟩, hol⟩ z hz
  exact hI _ (stripCoordinate_mem_Icc_of_norm_le (mem_closedBall_zero_iff.1 z.2)
    (fun h => by norm_num [h, stripCoordinate] at h4)
    fun h => by norm_num [h, stripCoordinate] at h4) h4 x v

section System

variable {E : PointedDiagram} {N : NeckPlace E} {c : BoundaryCoordinates E.Surface 1}
  {hc : IsShrunkCoordinate c N.coord (1 / 2)} [Fact (1 ≤ (3 : ℝ≥0∞))] {m : Fin E.k} {f : Flavour}
  {S' : TupleSystem (N.model hc)}
  {Q' : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily (N.model hc)) → Set (Fin n) → Set (Fin n) →
    Prop} {a₀' b₀' : CircleFamily (N.model hc)} (hQ' : IsSidedClass (E := N.model hc) m S' Q')
  (hR' : HasReferences (E := N.model hc) m Q' a₀' b₀')
  {φ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus}
  (hφ : ∀ y ∈ (torusCoordinates.coord 0).source, φ y = y)
  (hflat : ∀ z : ℂ, |z.im| < 1 / 4 → φ (AngleTorus.proj z) = AngleTorus.proj z)

include hflat in
/-- **Twists of the torus off a thin pair of circles** act as the identifications. -/
theorem moveIso_torusTwist (hk : E.k = 1) {X : SurfaceMotion (N.model hc)}
    (hX : X.Carries m S' Q' a₀' b₀' S' Q' a₀' b₀')
    (hXφ : X.map = extendTorusDiffeomorph hφ hc.target) {a : Fin 3 → CircleFamily E}
    (H : AreFamilies E a) (ha : ∀ i, N.Misses (a i)) {Δ : MultiAnalyticData H.multi}
    (hΔ : N.IsQuietSet Δ.nearDiagonal) {S : Set (H.multi.Generator 0 1)}
    (hS : FlavourLevels.IsClassClosed (H.multi.pair 0 1 (by decide)) S) {B : ℕ}
    (hB : HasLowDomainBound (H.multi.pair 0 1 (by decide)) S B)
    (hset : Q' .minus ![N.addCircle hc (a 0) torusLower,
      N.addCircle hc (a 1) (thinLower (1 / 8))] {0} {1})
    (hl : AreEquivalentFamilies ((N.model hc).w m) a₀' (N.addCircle hc (a 0) torusLower))
    (hu : AreEquivalentFamilies ((N.model hc).w m) b₀' (N.addCircle hc (a 1) (thinLower (1 / 8))))
    (hmem : ∀ x ∈ torus (range ∘ N.addCircle hc (a 0) torusLower) ∩
        torus (range ∘ N.addCircle hc (a 1) (thinLower (1 / 8))),
      x ∈ S' (N.addCircle hc (a 0) torusLower) (N.addCircle hc (a 1) (thinLower (1 / 8))) ↔
        ∃ y ∈ S, ∃ e, x = gluePoint (oldMap c) (y.1, newMap c e))
    (v v' : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀') :
    moveIso hX hQ' hR' hQ' hR' v v' = vertexIso hQ' hR' v v' := by
  have h0 : (0 : ℝ) < 1 / 8 := by norm_num
  obtain ⟨R, q, hq, J, hJ, hpos, hI⟩ := exists_isPositivePath_thinMarks Δ hS h0 le_rfl
  let N' : MultiPlace H.multi := ⟨N.coord, N.target, disjoint_left.2 fun x hx hx' => by
    rcases hx' with hx' | hx'
    · obtain ⟨i, j, t, rfl⟩ := mem_iUnion₂.1 hx'
      exact ha i j t hx
    · exact disjoint_left.1 N.disjoint hx (.inr hx')⟩
  have hs := hQ'.isSided hset
  have hd := hs.choose.isDiagramFamily
  have hx := hs.choose.crosses 0 1 (by decide)
  obtain ⟨h₁, h₂⟩ := hs.isStrong (i := 0) (j := 1) rfl rfl (ha := hd 0) (hb := hd 1) (hx := hx)
  have key : ∀ G : Set (N'.thinModel hc (thinCircles h0 le_rfl hq)).Generator,
      G = N'.thinGenerators hc (thinCircles h0 le_rfl hq) S →
      ∀ (h₁ : FlavourLevels.IsClassClosed (N'.thinModel hc (thinCircles h0 le_rfl hq)) G)
        (h₂ : HasDomainOrder (N'.thinModel hc (thinCircles h0 le_rfl hq)) G),
      ∃ (Y : MarkedSurface (ModelSurface c))
        (r : PathDatum (D := N'.thinModel hc (thinCircles h0 le_rfl hq)) G Y)
        (q : PathDatum (D := N'.thinModel hc (thinCircles h0 le_rfl hq)) G (X.marked Y)),
        q.2.1 = r.2.1 ∧ IsIdentityTransport (D := N'.thinModel hc (thinCircles h0 le_rfl hq))
          m f hk h₁ h₂ q r := by
    rintro _ rfl h₁ h₂
    obtain ⟨X, hX, hw⟩ := X
    obtain rfl : X = _ := hXφ
    exact N'.exists_transport_torusMarking h0 le_rfl hq hφ hk hΔ hJ hpos hB hI hflat hc m f h₁ h₂
  obtain ⟨Y, r, q', hqr, ht⟩ := key {x | x.1 ∈ S' (N.addCircle hc (a 0) torusLower)
    (N.addCircle hc (a 1) (thinLower (1 / 8)))} (Set.ext fun x => hmem x.1 x.2) h₁ h₂
  have hfix : ∀ (i : Fin 3) (_ : i ≠ 2) (k : Fin (E.d + 1)) (t : Circle),
      X.map (N.addCircle hc (a i) (thinTriple (1 / 8) i) k t) =
        N.addCircle hc (a i) (thinTriple (1 / 8) i) k t := fun i hi k t => by
    rw [hXφ]
    exact N'.extendTorusDiffeomorph_curve h0 le_rfl hq hφ hc hflat hi k t
  exact moveIso_eq_of_transport hQ' hR' hX
    (u := ⟨_, _, hd 0, hd 1, hx, hl, hu, hQ'.of_minus hset, Y, r⟩) hset (hfix 0 (by decide))
    (hfix 1 (by decide)) hqr ht v v'

end System

end FurtherProofs.FloerNaturality
