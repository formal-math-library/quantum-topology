/-
The lasagna algebra over a commutative ring: the product on drawn links.
-/
import Canon.Lemmas.KhovanovStudies.LasagnaAlgebra.Proofs.DrawnUnion
import Canon.Lemmas.KhovanovStudies.RingMachine.Foam.DrawnClasses
import Canon.Lemmas.KhovanovStudies.RingMachine.Proofs.Mirror.MirrorProduct

/-!
# Over a commutative ring: the product on drawn links

The statements of
`Canon.Lemmas.KhovanovStudies.LasagnaAlgebra.Proofs.DrawnUnion`
that involve coefficients, for coefficients in a commutative ring.

Route: the proofs given there for a field.

## Main results

* `eval_linkMap_sideMul_drawn`: the statement for foam homology.
* `eval_drawnPicture_mirrorMul`: **the statement for the mirrored theory.**
-/

open Knot FoamCat Lasagna Lasagna.GlTwo FloerLinks FloerLinks.Ball
open FurtherProofs.LasagnaAlgebra hiding stillPicture
open scoped Manifold ContDiff

noncomputable section

open KhovanovStudies.LasagnaAlgebra

namespace KhovanovStudies.RingMachine

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [CommRing k] {n : ℕ}

variable (hone : HasOneMovieMap N k) (hD : HasMovieDegree N k) (hM : HasLinkMaps N k)
  (hμ : IsMovieNatural (diagramMul N k))

include hμ in
set_option maxHeartbeats 800000 in
-- the classes of the pictures unfold slowly
/-- **Drawn links in a split union are split pictures of themselves**: the product of separated
links, carried to the union along products, is the product of diagrams side by side. -/
theorem eval_linkMap_sideMul_drawn {X Y Z : DrawnLink} (hXY : IsSplitUnion X Y Z)
    (h : IsSeparated ⟨X.numComponents, X.link⟩ ⟨Y.numComponents, Y.link⟩)
    {C : LinkCobordism
      (SpaceLink.join ⟨X.numComponents, X.link⟩ ⟨Y.numComponents, Y.link⟩ h).2 Z.link}
    (hC : IsUnionOf (L := ⟨_, X.link⟩) (L' := ⟨_, X.link⟩) (K := ⟨_, Y.link⟩)
      (K' := ⟨_, Y.link⟩) (U' := ⟨_, Z.link⟩) C (LinkCobordism.cylinder X.link)
      (LinkCobordism.cylinder Y.link))
    (x : LinkKhR N k X.link) (y : LinkKhR N k Y.link) :
    LinkKhR.eval (stillPicture Z) (linkMap hM C (sideMul hone hD h x y)) =
      FurtherProofs.SplitProduct.splitMul N k
        (FurtherProofs.SplitProduct.isBeside_of_isSplitUnion hXY).sideBySide
        (LinkKhR.eval (stillPicture X) x)
        (LinkKhR.eval (stillPicture Y) y) := by
  let σ : SplitPictures h 0 0 :=
    { left := stillPicture X
      right := stillPicture Y
      whole := ⟨Z, C, _, hC.isTrack (isTrack_cylinder ⟨_, X.link⟩) (isTrack_cylinder ⟨_, Y.link⟩)
        (Set.disjoint_left.2 fun p hp hp' => lt_asymm (hXY.1 p.1 hp) (hXY.2.1 p.1 hp'))⟩
      isBeside := FurtherProofs.SplitProduct.isBeside_of_isSplitUnion hXY
      isUnionOf := hC
      lt_left := fun p hp => hXY.1 p.1 hp
      lt_right := fun p hp => hXY.2.1 p.1 hp }
  have key := isKhRMap_linkMap hM C (sideMul hone hD h x y) σ.whole (stillPicture Z)
    (LinkCobordism.cylinder Z.link) LinearMap.id (isMovieMap_cylinder k Z)
    (isotopicB_of_eqOn (S := C.stack (LinkCobordism.cylinder Z.link)) rfl fun _ _ => rfl)
  exact key.symm.trans (eval_sideMul hone hD hμ hM h le_rfl σ x y)

/-- Evaluation at the picture of a drawn link from an equal link. -/
theorem eval_castSource (X : DrawnLink) {L : Link (𝓡 3) R3 X.numComponents} (e : L = X.link)
    (hP) (x : LinkKhR N k L) :
    LinkKhR.eval (⟨X, castSource e (LinkCobordism.cylinder X.link), hP⟩ : LinkPicture L) x =
      LinkKhR.eval (stillPicture X) (linkCast e x) := by
  subst e; rfl

include hμ in
/-- The same for links equal to the drawn ones. -/
theorem eval_linkMap_sideMul_cast {X Y Z : DrawnLink} (hXY : IsSplitUnion X Y Z)
    {A : Link (𝓡 3) R3 X.numComponents} (hA : A = X.link)
    {B : Link (𝓡 3) R3 Y.numComponents} (hB : B = Y.link)
    {Z' : Link (𝓡 3) R3 Z.numComponents} (hZ : Z' = Z.link)
    {h : IsSeparated ⟨X.numComponents, A⟩ ⟨Y.numComponents, B⟩}
    {U : Link (𝓡 3) R3 (X.numComponents + Y.numComponents)}
    (e : U = (SpaceLink.join ⟨X.numComponents, A⟩ ⟨Y.numComponents, B⟩ h).2)
    {C : LinkCobordism U Z'}
    (hC : IsUnionOf (L := ⟨_, A⟩) (L' := ⟨_, A⟩) (K := ⟨_, B⟩) (K' := ⟨_, B⟩) (U := ⟨_, U⟩)
      (U' := ⟨_, Z'⟩) C (LinkCobordism.cylinder A) (LinkCobordism.cylinder B))
    (hPX) (hPY) (hPZ) (x : LinkKhR N k A) (y : LinkKhR N k B) :
    LinkKhR.eval (⟨Z, castSource hZ (LinkCobordism.cylinder Z.link), hPZ⟩ : LinkPicture Z')
        (linkMap hM C (linkCast e.symm (sideMul hone hD h x y))) =
      FurtherProofs.SplitProduct.splitMul N k
        (FurtherProofs.SplitProduct.isBeside_of_isSplitUnion hXY).sideBySide
        (LinkKhR.eval (⟨X, castSource hA (LinkCobordism.cylinder X.link), hPX⟩ :
          LinkPicture A) x)
        (LinkKhR.eval (⟨Y, castSource hB (LinkCobordism.cylinder Y.link), hPY⟩ :
          LinkPicture B) y) := by
  subst hA hB hZ e
  exact eval_linkMap_sideMul_drawn hone hD hM hμ hXY h hC x y

variable (hN : 2 ≤ N) (hblind : ∀ n, SphereBlind (linkFunctor hM n))
  (hturn : ∀ n, ForgetsTurns (linkFunctor hM n))

include hμ in
set_option maxHeartbeats 1600000 in
-- the classes of the mirrored theory unfold slowly
/-- **The product of the mirrored theory, carried to a drawn split union along products and read
at the drawn links, is the product of diagrams side by side.** -/
theorem eval_drawnPicture_mirrorMul {X Y Z : DrawnLink} (hXY : IsSplitUnion X Y Z)
    (h : IsSeparated ⟨X.numComponents, X.link.mirror⟩ ⟨Y.numComponents, Y.link.mirror⟩)
    {C : LinkCobordism
      (SpaceLink.join ⟨X.numComponents, X.link.mirror⟩ ⟨Y.numComponents, Y.link.mirror⟩ h).2
      Z.link.mirror}
    (hC : IsUnionOf (L := ⟨_, X.link.mirror⟩) (L' := ⟨_, X.link.mirror⟩)
      (K := ⟨_, Y.link.mirror⟩) (K' := ⟨_, Y.link.mirror⟩) (U' := ⟨_, Z.link.mirror⟩) C
      (LinkCobordism.cylinder X.link.mirror) (LinkCobordism.cylinder Y.link.mirror))
    {a b c : ℤ} (e : a + b = c)
    (x : (mirrorTheory hM hN hblind hturn).space ⟨X.numComponents, X.link.mirror⟩ a)
    (y : (mirrorTheory hM hN hblind hturn).space ⟨Y.numComponents, Y.link.mirror⟩ b) :
    LinkKhR.eval (drawnPicture Z) (classMap hM hN hblind hturn ⟨Z.numComponents, Z.link.mirror⟩ c
        ((mirrorTheory hM hN hblind hturn).map (M := ⟨Z.numComponents, Z.link.mirror⟩) C c
          (mirrorMul hone hD hM hμ hN hblind hturn h e x y))) =
      FurtherProofs.SplitProduct.splitMul N k
        (FurtherProofs.SplitProduct.isBeside_of_isSplitUnion hXY).sideBySide
        (LinkKhR.eval (drawnPicture X)
          (classMap hM hN hblind hturn ⟨X.numComponents, X.link.mirror⟩ a x))
        (LinkKhR.eval (drawnPicture Y)
          (classMap hM hN hblind hturn ⟨Y.numComponents, Y.link.mirror⟩ b y)) :=
  eval_linkMap_sideMul_cast hone hD hM hμ hXY (mirror_mirror X.link) (mirror_mirror Y.link)
    (mirror_mirror Z.link) (h := isSeparated_mirror h) (mirror_join h)
    (C := mirrorCobordism C) (isUnionOf_mirror_cylinders hC) _ _ _ _ _

end KhovanovStudies.RingMachine

end
