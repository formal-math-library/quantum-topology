/-
Over a commutative ring: the product on separated links.
-/
import Canon.Lemmas.FurtherProofs.LasagnaAlgebra.LinkProduct
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.Natural.Image
import Canon.Lemmas.KhovanovStudies.RingMachine.Proofs.Product.PictureProduct

/-!
# Over a commutative ring: the product on separated links

The statements of
`Canon.Lemmas.FurtherProofs.LasagnaAlgebra.LinkProduct`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, unchanged.

## Main definitions and results

* `linkMul`: **The product of classes of separated links.**
* `pictureMul_congr`: two pictures that serve one plane give one product.
* `linkMul_eq_pictureMul`: the product is the one read in any split pictures.
* `eval_linkMul`: read in split pictures the product is that of diagrams.
-/

open FoamCat Knot GlFoam Lasagna.GlTwo FloerLinks FloerLinks.Ball
open scoped Manifold ContDiff

noncomputable section

open Lasagna FurtherProofs.LasagnaAlgebra

namespace KhovanovStudies.RingMachine

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [CommRing k] (μ : DiagramProduct N k)
  (hO : Ball.HasOneMovieMap N k) (hD : Ball.HasMovieDegree N k) (hP : HasSplitPictures)
  {A A' B B' : SpaceLink}

/-- **The product of classes of separated links.** -/
def linkMul (h : IsSeparated A B) :
    LinkKhR N k A.2 →ₗ[k] LinkKhR N k B.2 →ₗ[k] LinkKhR N k (A.join B h).2 :=
  pictureMul μ hO hD (hP h le_rfl h.choose_spec.1 h.choose_spec.2).some

variable {μ}

/-- Two pictures that serve one plane give one product. -/
theorem pictureMul_congr (hμ : IsMovieNatural μ) (hM : Ball.HasLinkMaps N k)
    {h : IsSeparated A B} {a b a' b' : ℝ} (P : SplitPictures h a b) (Q : SplitPictures h a' b')
    {c : ℝ} (ha : a ≤ c) (hb : c ≤ b) (ha' : a' ≤ c) (hb' : c ≤ b')
    (x : LinkKhR N k A.2) (y : LinkKhR N k B.2) :
    pictureMul μ hO hD P x y = pictureMul μ hO hD Q x y := by
  have hl : ∀ z ∈ A.2.carrier, z 0 < c := fun z hz =>
    ((ends_subset (L := A) (L' := ⟨_, P.left.target.link⟩) (P := fun w => w 0 < a) P.lt_left).1
      z hz).trans_le ha
  have hr : ∀ z ∈ B.2.carrier, c < z 0 := fun z hz =>
    hb.trans_lt ((ends_subset (L := B) (L' := ⟨_, P.right.target.link⟩)
      (P := fun w => b < w 0) P.lt_right).1 z hz)
  have e := linkMap_pictureMul hO hD hμ hM P Q ha hb ha' hb'
    (S := LinkCobordism.cylinder A.2) (S' := LinkCobordism.cylinder B.2)
    (T := LinkCobordism.cylinder (A.join B h).2) (fun p hp => hl p.1 hp) (fun p hp => hr p.1 hp)
    (isUnionOf_cylinder h.disjoint) x y
  simpa only [linkMap_cylinder, LinearMap.id_apply] using e

/-- The product is the one read in any split pictures. -/
theorem linkMul_eq_pictureMul (hμ : IsMovieNatural μ) (hM : Ball.HasLinkMaps N k)
    {h : IsSeparated A B} {a b : ℝ} (hab : a ≤ b) (P : SplitPictures h a b)
    (x : LinkKhR N k A.2) (y : LinkKhR N k B.2) :
    linkMul μ hO hD hP h x y = pictureMul μ hO hD P x y := by
  obtain ⟨hA, hB⟩ := h.choose_spec
  set c₀ := h.choose
  have hA' := (ends_subset (L := A) (L' := ⟨_, P.left.target.link⟩) (P := fun w => w 0 < a)
    P.lt_left).1
  have hB' := (ends_subset (L := B) (L' := ⟨_, P.right.target.link⟩) (P := fun w => b < w 0)
    P.lt_right).1
  obtain ⟨R⟩ := hP h (min_le_max : min c₀ a ≤ max c₀ a)
    (fun z hz => lt_min (hA z hz) (hA' z hz))
    (fun z hz => max_lt (hB z hz) (hab.trans_lt (hB' z hz)))
  exact (pictureMul_congr hO hD hμ hM _ R le_rfl le_rfl (min_le_left c₀ a) (le_max_left c₀ a)
    x y).trans (pictureMul_congr hO hD hμ hM R P (min_le_right c₀ a) (le_max_right c₀ a) le_rfl hab
      x y)

/-- Read in split pictures the product is that of diagrams. -/
theorem eval_linkMul (hμ : IsMovieNatural μ) (hM : Ball.HasLinkMaps N k)
    {h : IsSeparated A B} {a b : ℝ} (hab : a ≤ b) (P : SplitPictures h a b)
    (x : LinkKhR N k A.2) (y : LinkKhR N k B.2) :
    LinkKhR.eval P.whole (linkMul μ hO hD hP h x y) =
      μ P.isBeside.sideBySide (LinkKhR.eval P.left x) (LinkKhR.eval P.right y) := by
  rw [linkMul_eq_pictureMul hO hD hP hμ hM hab P, eval_pictureMul]

/-- **The product is natural** for cobordisms on the two sides of a plane. -/
theorem linkMap_linkMul (hμ : IsMovieNatural μ) (hM : Ball.HasLinkMaps N k)
    {h : IsSeparated A B} {h' : IsSeparated A' B'} {c : ℝ} {S : LinkCobordism A.2 A'.2}
    {S' : LinkCobordism B.2 B'.2} {T : LinkCobordism (A.join B h).2 (A'.join B' h').2}
    (hS : ∀ p ∈ S.carrier, p.1 0 < c) (hS' : ∀ p ∈ S'.carrier, c < p.1 0) (hT : IsUnionOf T S S')
    (x : LinkKhR N k A.2) (y : LinkKhR N k B.2) :
    linkMap hM T (linkMul μ hO hD hP h x y) =
      linkMul μ hO hD hP h' (linkMap hM S x) (linkMap hM S' y) := by
  obtain ⟨hA, hA'⟩ := ends_subset (L := A) (L' := A') (P := fun w => w 0 < c) hS
  obtain ⟨hB, hB'⟩ := ends_subset (L := B) (L' := B') (P := fun w => c < w 0) hS'
  obtain ⟨P⟩ := hP h le_rfl hA hB
  obtain ⟨Q⟩ := hP h' le_rfl hA' hB'
  rw [linkMul_eq_pictureMul hO hD hP hμ hM le_rfl P, linkMul_eq_pictureMul hO hD hP hμ hM le_rfl Q]
  exact linkMap_pictureMul hO hD hμ hM P Q le_rfl le_rfl le_rfl le_rfl hS hS' hT x y

end KhovanovStudies.RingMachine

end
