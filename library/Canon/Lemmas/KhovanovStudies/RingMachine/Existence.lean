/-
The foam lasagna algebra over a commutative ring from a split product that adds degrees.
-/
import Canon.Lemmas.KhovanovStudies.RingMachine.Foam.FoamClauses

/-!
# The foam algebra over a ring from a split product

A product of separated links that adds degrees gives products for balls that add them, so over
every commutative ring it gives a lasagna algebra of foam homology once straight split diagrams
send two classes to their split product.

Route: as `Canon.Lemmas.FloerLinks.Algebra.Degree` does over a field.

## Main results

* `KhovanovStudies.RingMachine.Grading.addsDegrees_ballProduct`
* `KhovanovStudies.RingMachine.exists_isFoamKhRAlgebra_of_splitProduct`
-/

open scoped Manifold ContDiff
open FoamCat Knot Lasagna Lasagna.GlTwo FloerLinks FloerLinks.Ball

noncomputable section

namespace KhovanovStudies.RingMachine

namespace Grading

open FloerLinks.Grading

variable {k : Type} [CommRing k] {A : SpaceTheory k} {σ : ℤ} (G : Grading A σ)

/-- A product of separated links adds the degrees and its empty class has degree zero. -/
def AddsSplitDegrees (P : SplitProduct A) : Prop :=
  (∀ L hL, P.one L hL ∈ G.part L 0 0) ∧
    ∀ {L K : SpaceLink} (hLK : IsSeparated L K) {a b c : ℤ} (hc : a + b = c)
      (i j : ℤ) (x : A.space L a) (y : A.space K b),
      x ∈ G.part L a i → y ∈ G.part K b j → P.mul hLK hc x y ∈ G.part (L.join K hLK) c (i + j)

/-- A diffeomorphism of the sphere keeps the degree. -/
theorem act_mem_part (g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3)
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    {L L' : SpaceLink} (hL : RoundLink.IsImage g L.round L'.round) (n j : ℤ) (x : A.space L n) :
    (sphereTheory A).act g hg L L' hL n x ∈ G.part L' n j ↔ x ∈ G.part L n j := by
  have h : (G.part L n j).map ((sphereTheory A).act g hg L L' hL n).toLinearMap =
      G.part L' n j := by
    rw [← G.spherePart_chart L' n j, ← G.spherePart_transport g hg _ _ hL n j,
      ← G.spherePart_chart L n j, ← Submodule.map_comp, ← Submodule.map_comp]
    congr 1
    ext z
    simp [SphereTheory.act]
  rw [← h]
  refine ⟨fun hx => ?_, fun hx => ⟨x, hx, rfl⟩⟩
  obtain ⟨y, hy, e⟩ := hx
  rwa [← ((sphereTheory A).act g hg L L' hL n).injective e]

/-- **The products for balls add the degrees.** -/
theorem addsDegrees_ballProduct {P : SplitProduct A} (hP : G.AddsSplitDegrees P) :
    G.AddsDegrees (SphereTheory.ballProduct (sphereTheory A) P) := by
  refine ⟨hP.1, fun {L K o ρ} hs {a b c} hc i j x y hx hy => ?_⟩
  have h := hs.straightens
  refine (G.act_mem_part (ballMap o ρ hs.pos) (preserves_ballMap o hs.pos)
    (h.isImage_imageLeft.join hs.disjoint (h.isSeparated h.isImage_imageLeft h.isImage_imageRight)
      h.isImage_imageRight) c (i + j) _).1 ?_
  erw [SphereTheory.act_prodAlong (sphereTheory A) P
    (preserves_ballMap o hs.pos) h h.isImage_imageLeft h.isImage_imageRight hc]
  exact hP.2 _ hc i j _ _ ((G.act_mem_part _ _ _ a i x).2 hx) ((G.act_mem_part _ _ _ b j y).2 hy)

end Grading

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

set_option maxHeartbeats 1600000 in
-- the clauses of the algebra compare long terms of the mirrored theory
/-- A product on the mirrored theory that adds degrees and is read as the split product on
straight split diagrams gives a lasagna algebra of foam homology. -/
theorem exists_isFoamKhRAlgebra_of_splitProduct {N : ℕ} {k : Type} [CommRing k]
    (hM : Ball.HasLinkMaps N k) (hN : 2 ≤ N) (hblind : ∀ n, SphereBlind (linkFunctor hM n))
    (hturn : ∀ n, ForgetsTurns (linkFunctor hM n)) (hO : Ball.HasOneMovieMap N k)
    (hD : Ball.HasMovieDegree N k) (P : SplitProduct (mirrorTheory hM hN hblind hturn))
    (hP : (mirrorGrading hM hN hblind hturn).AddsSplitDegrees P)
    (hside : ∀ (X Y Z : DrawnLink) (L : Bool → SphereLink) (T : SphereLink)
      (hX : IsVerticalLink (L false) X.link) (hY : IsVerticalLink (L true) Y.link)
      (hZ : IsVerticalLink T Z.link) (E : Lasagna.Diagram L T),
      IsSplitUnion X Y Z → IsStraightSplit E →
      ∀ (d : Bool → ℤ × ℤ) (v : ∀ b, (foamAlgebra hM hN hblind hturn
          ((mirrorGrading hM hN hblind hturn).addsDegrees_ballProduct hP)).space (L b) (d b))
        (z : KhR N k Z.diagram),
        IsSplitProduct N k (foamEquiv hM hN hblind hturn hO hD
          ((mirrorGrading hM hN hblind hturn).addsDegrees_ballProduct hP) X _ hX _ (v false)).1
          (foamEquiv hM hN hblind hturn hO hD
          ((mirrorGrading hM hN hblind hturn).addsDegrees_ballProduct hP) Y _ hY _ (v true)).1 z →
          (foamEquiv hM hN hblind hturn hO hD
          ((mirrorGrading hM hN hblind hturn).addsDegrees_ballProduct hP) Z T hZ _
            ((foamAlgebra hM hN hblind hturn
          ((mirrorGrading hM hN hblind hturn).addsDegrees_ballProduct hP)).evaluate E d v)).1 = z) :
    ∃ A : Lasagna.Theory.{0} k N, IsFoamKhRAlgebra A :=
  ⟨_, isFoamKhRAlgebra_of_split hM hN hblind hturn hO hD _ hside⟩

end KhovanovStudies.RingMachine

end
