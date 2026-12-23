/-
The product of separated links in the mirrored theory.
-/
import Canon.Lemmas.FurtherProofs.LasagnaAlgebra.MirrorTheory
import Canon.Lemmas.FurtherProofs.LasagnaAlgebra.Proofs.Product.Turn

/-!
# The product of the mirrored theory

The mirror keeps the first coordinate, so mirrors of separated links are separated and the mirror
of their union is the union of the mirrors.  The product of the mirrored theory is the product of
foam homology of separated links between these.

* `KhovanovStudies.LasagnaAlgebra.mirrorMul`: the product.
* `KhovanovStudies.LasagnaAlgebra.map_mirrorMul`: **cobordisms act on the two factors.**
* `KhovanovStudies.LasagnaAlgebra.map_mirrorMul_turn`: **half turns exchange the factors.**
* `KhovanovStudies.LasagnaAlgebra.mirrorMul_mem_exactPart`: degrees add.
-/

open Knot FoamCat Lasagna Lasagna.GlTwo FloerLinks FloerLinks.Ball
open FurtherProofs.LasagnaAlgebra
open scoped Manifold ContDiff Real

noncomputable section

namespace KhovanovStudies.LasagnaAlgebra

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [Field k] {n : ℕ}

/-- Mirrors of separated links are separated. -/
theorem isSeparated_mirror {L K : SpaceLink} (h : IsSeparated L K) :
    IsSeparated (mirrorSpaceLink L) (mirrorSpaceLink K) := by
  obtain ⟨c, hL, hK⟩ := h
  refine ⟨c, fun x hx => ?_, fun x hx => ?_⟩
  · have e := hL _ ((mem_carrier_mirror L.2 x).1 hx)
    simpa [mirrorMap_apply] using e
  · have e := hK _ ((mem_carrier_mirror K.2 x).1 hx)
    simpa [mirrorMap_apply] using e

/-- The mirror of a union is the union of the mirrors. -/
theorem mirror_join {L K : SpaceLink} (h : IsSeparated L K) :
    (L.join K h).2.mirror =
      ((mirrorSpaceLink L).join (mirrorSpaceLink K) (isSeparated_mirror h)).2 :=
  Link.ext fun i s => by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · show (L.2.append K.2 h.disjoint).mirror _ s = (L.2.mirror.append K.2.mirror (isSeparated_mirror h).disjoint) _ s
      rw [mirror_apply, Link.append_castAdd, Link.append_castAdd, mirror_apply]
    · show (L.2.append K.2 h.disjoint).mirror _ s = (L.2.mirror.append K.2.mirror (isSeparated_mirror h).disjoint) _ s
      rw [mirror_apply, Link.append_natAdd, Link.append_natAdd, mirror_apply]

/-- The classes of a link as those of an equal link. -/
def linkCast {A B : Link (𝓡 3) R3 n} (e : A = B) : LinkKhR N k A →ₗ[k] LinkKhR N k B :=
  e ▸ LinearMap.id

/-- Casting keeps the bidegree. -/
theorem linkCast_mem_part {A B : Link (𝓡 3) R3 n} (e : A = B) {x : LinkKhR N k A} {p : ℤ × ℤ}
    (hx : x ∈ LinkKhR.part A p) : linkCast e x ∈ LinkKhR.part B p := by
  subst e; exact hx

/-- Casting keeps the homological degree. -/
theorem linkCast_mem_column {A B : Link (𝓡 3) R3 n} (e : A = B) {x : LinkKhR N k A} {a : ℤ}
    (hx : x ∈ column A a) : linkCast e x ∈ column B a := by
  subst e; exact hx

/-- Casting is linear. -/
theorem linkCast_smul {A B : Link (𝓡 3) R3 n} (e : A = B) (r : k) (x : LinkKhR N k A) :
    linkCast e (r • x) = r • linkCast e x :=
  map_smul _ _ _

variable (hone : HasOneMovieMap N k) (hD : HasMovieDegree N k) (hM : HasLinkMaps N k)
  (hμ : IsMovieNatural (diagramMul N k))

include hM hμ in
/-- The product of columns lies in the column of the sum. -/
theorem sideMul_mem_column {A B : SpaceLink} (h : IsSeparated A B) {a b : ℤ}
    {x : LinkKhR N k A.2} (hx : x ∈ column A.2 a) {y : LinkKhR N k B.2} (hy : y ∈ column B.2 b) :
    sideMul hone hD h x y ∈ column (A.join B h).2 (a + b) := by
  have key : column A.2 a ≤
      (column (A.join B h).2 (a + b)).comap ((sideMul hone hD h).flip y) := by
    refine iSup_le fun q x hx => ?_
    have h2 : column B.2 b ≤ (column (A.join B h).2 (a + b)).comap (sideMul hone hD h x) :=
      iSup_le fun q' y hy => Submodule.mem_comap.2
        (part_le_column (A.join B h).2 (a + b) (q + q')
          (sideMul_mem_part (p := (a, q)) (q := (b, q')) hone hD hμ hM h hx hy))
    exact h2 hy
  exact key hx

include hM hμ in
/-- Half turns exchange the factors on columns. -/
theorem linkMap_sideMul_turn_column {L K L' K' : SpaceLink} (h : IsSeparated L K)
    (h' : IsSeparated K' L') {θ θL θK : ℝ → ℝ}
    {S : LinkCobordism (L.join K h).2 (K'.join L' h').2} {SL : LinkCobordism L.2 L'.2}
    {SK : LinkCobordism K.2 K'.2}
    (hS : IsTurnTrack π θ S) (hSL : IsTurnTrack π θL SL) (hSK : IsTurnTrack π θK SK)
    {a b : ℤ} {x : LinkKhR N k L.2} (hx : x ∈ column L.2 a) {y : LinkKhR N k K.2}
    (hy : y ∈ column K.2 b) :
    linkMap hM S (sideMul hone hD h x y) =
      ((-1 : k) ^ (a * b)) • sideMul hone hD h' (linkMap hM SK y) (linkMap hM SL x) := by
  have key : column L.2 a ≤ LinearMap.eqLocus ((linkMap hM S).comp ((sideMul hone hD h).flip y))
      (((-1 : k) ^ (a * b)) • (sideMul hone hD h' (linkMap hM SK y)).comp (linkMap hM SL)) := by
    refine iSup_le fun q x hx => ?_
    have h2 : column K.2 b ≤ LinearMap.eqLocus ((linkMap hM S).comp (sideMul hone hD h x))
        (((-1 : k) ^ (a * b)) •
          ((sideMul hone hD h').flip (linkMap hM SL x)).comp (linkMap hM SK)) :=
      iSup_le fun q' y hy => LinearMap.mem_eqLocus.2
        (linkMap_sideMul_turn (p := (a, q)) (q := (b, q')) hone hD hM hμ h h' hS hSL hSK hx hy)
    exact h2 hy
  exact key hx

include hμ in
/-- Naturality of the product, the unions given up to equality. -/
theorem linkMap_sideMul_of_eq {A A' B B' : SpaceLink} {h : IsSeparated A B}
    {h' : IsSeparated A' B'} {U : Link (𝓡 3) R3 (A.1 + B.1)} {U' : Link (𝓡 3) R3 (A'.1 + B'.1)}
    (e : U = (A.join B h).2) (e' : U' = (A'.join B' h').2) {c : ℝ}
    {S : LinkCobordism A.2 A'.2} {S' : LinkCobordism B.2 B'.2} {T : LinkCobordism U U'}
    (hS : ∀ p ∈ S.carrier, p.1 0 < c) (hS' : ∀ p ∈ S'.carrier, c < p.1 0)
    (hT : IsUnionOf (U := ⟨_, U⟩) (U' := ⟨_, U'⟩) T S S') (x : LinkKhR N k A.2)
    (y : LinkKhR N k B.2) :
    linkMap hM T (linkCast e.symm (sideMul hone hD h x y)) =
      linkCast e'.symm (sideMul hone hD h' (linkMap hM S x) (linkMap hM S' y)) := by
  subst e e'
  exact linkMap_linkMul hone hD hasSplitPictures hμ hM hS hS' hT x y

include hμ in
/-- Half turns exchange the factors, the unions given up to equality. -/
theorem linkMap_sideMul_turn_of_eq {L K L' K' : SpaceLink} {h : IsSeparated L K}
    {h' : IsSeparated K' L'} {U : Link (𝓡 3) R3 (L.1 + K.1)} {U' : Link (𝓡 3) R3 (K'.1 + L'.1)}
    (e : U = (L.join K h).2) (e' : U' = (K'.join L' h').2) {θ θL θK : ℝ → ℝ}
    {S : LinkCobordism U U'} {SL : LinkCobordism L.2 L'.2} {SK : LinkCobordism K.2 K'.2}
    (hS : IsTurnTrack (L := ⟨_, U⟩) (M := ⟨_, U'⟩) π θ S) (hSL : IsTurnTrack π θL SL)
    (hSK : IsTurnTrack π θK SK) {a b : ℤ} {x : LinkKhR N k L.2} (hx : x ∈ column L.2 a)
    {y : LinkKhR N k K.2} (hy : y ∈ column K.2 b) :
    linkMap hM S (linkCast e.symm (sideMul hone hD h x y)) =
      linkCast e'.symm (((-1 : k) ^ (a * b)) •
        sideMul hone hD h' (linkMap hM SK y) (linkMap hM SL x)) := by
  subst e e'
  exact linkMap_sideMul_turn_column hone hD hM hμ h h' hS hSL hSK hx hy

/-- The mirror of a union of cobordisms is the union of the mirrors. -/
theorem isUnionOf_mirrorCobordism {L L' K K' U U' : SpaceLink} {T : LinkCobordism U.2 U'.2}
    {S : LinkCobordism L.2 L'.2} {S' : LinkCobordism K.2 K'.2} (hT : IsUnionOf T S S') :
    IsUnionOf (L := mirrorSpaceLink L) (L' := mirrorSpaceLink L') (K := mirrorSpaceLink K)
      (K' := mirrorSpaceLink K') (U := mirrorSpaceLink U) (U' := mirrorSpaceLink U')
      (mirrorCobordism T) (mirrorCobordism S) (mirrorCobordism S') := by
  have back : ∀ {n m : ℕ} {A : Link (𝓡 3) R3 n} {B : Link (𝓡 3) R3 m} (R : LinkCobordism A B) V φ,
      IsPositiveChart (mirrorCobordism R).carrier (mirrorCobordism R).coframe V φ →
      IsPositiveChart R.carrier R.coframe V fun q => heightMirror (φ q) := by
    intro n m A B R V φ hφ
    have e := isPositiveChart_mirror hφ
    refine ⟨e.1, e.2.1, e.2.2.1, fun V' hV' ho => ?_, fun q hq => ?_⟩
    · obtain ⟨O, hO, h'⟩ := e.2.2.2.1 V' hV' ho
      exact ⟨O, hO, by rw [h']; ext a; simp [mirrorCobordism]⟩
    · simpa [mirrorCobordism, mirrorForms, wedge] using e.2.2.2.2 q hq
  refine ⟨?_, fun V φ hφ => ?_, fun V φ hφ => ?_⟩
  · show heightMirror ⁻¹' T.carrier = _
    rw [hT.1, Set.preimage_union]
    rfl
  · have e := isPositiveChart_mirror (hT.2.1 V _ (back S V φ hφ))
    simp only [heightMirror_heightMirror] at e
    exact e
  · have e := isPositiveChart_mirror (hT.2.2 V _ (back S' V φ hφ))
    simp only [heightMirror_heightMirror] at e
    exact e

variable (hN : 2 ≤ N) (hblind : ∀ n, SphereBlind (linkFunctor hM n))
  (hturn : ∀ n, ForgetsTurns (linkFunctor hM n))

/-- The product of two classes of the mirrored theory, as a class of the mirror of the union. -/
def mirrorValue {L K : SpaceLink} (h : IsSeparated L K) :
    LinkKhR N k L.2.mirror →ₗ[k] LinkKhR N k K.2.mirror →ₗ[k] LinkKhR N k (L.join K h).2.mirror :=
  (sideMul hone hD (isSeparated_mirror h)).compr₂ (linkCast (mirror_join h).symm)

include hμ in
/-- It keeps to the columns. -/
theorem mirrorValue_mem_column {L K : SpaceLink} (h : IsSeparated L K) {a b c : ℤ}
    (e : a + b = c) (x : (mirrorTheory hM hN hblind hturn).space L a)
    (y : (mirrorTheory hM hN hblind hturn).space K b) :
    mirrorValue hone hD h (classMap hM hN hblind hturn L a x)
      (classMap hM hN hblind hturn K b y) ∈ column (L.join K h).2.mirror c := by
  subst e
  exact linkCast_mem_column _ (sideMul_mem_column hone hD hM hμ _
    (classMap_mem_column hM hN hblind hturn L a x) (classMap_mem_column hM hN hblind hturn K b y))

/-- **The product of the mirrored theory.** -/
def mirrorMul {L K : SpaceLink} (h : IsSeparated L K) {a b c : ℤ} (e : a + b = c) :
    (mirrorTheory hM hN hblind hturn).space L a →ₗ[k]
      (mirrorTheory hM hN hblind hturn).space K b →ₗ[k]
        (mirrorTheory hM hN hblind hturn).space (L.join K h) c :=
  LinearMap.mk₂ k
    (fun x y => ⟨_, mirrorValue_mem_column hone hD hM hμ hN hblind hturn h e x y⟩)
    (fun x x' y => Subtype.ext (by simp only [map_add, LinearMap.add_apply]; rfl))
    (fun r x y => Subtype.ext (by simp only [map_smul, LinearMap.smul_apply]; rfl))
    (fun x y y' => Subtype.ext (by simp only [map_add]; rfl))
    (fun r x y => Subtype.ext (by simp only [map_smul]; rfl))

/-- Its class is the product of foam homology of the mirrors. -/
theorem classMap_mirrorMul {L K : SpaceLink} (h : IsSeparated L K) {a b c : ℤ} (e : a + b = c)
    (x : (mirrorTheory hM hN hblind hturn).space L a)
    (y : (mirrorTheory hM hN hblind hturn).space K b) :
    classMap hM hN hblind hturn (L.join K h) c
        (mirrorMul hone hD hM hμ hN hblind hturn h e x y) =
      linkCast (mirror_join h).symm (sideMul hone hD (isSeparated_mirror h)
        (classMap hM hN hblind hturn L a x) (classMap hM hN hblind hturn K b y)) :=
  rfl

/-- **Cobordisms on the two sides of a plane act on the two factors.** -/
theorem map_mirrorMul {L L' K K' : SpaceLink} (h : IsSeparated L K) (h' : IsSeparated L' K')
    {c₀ : ℝ} {S : LinkCobordism L.2 L'.2} {S' : LinkCobordism K.2 K'.2}
    {T : LinkCobordism (L.join K h).2 (L'.join K' h').2} (hS : ∀ p ∈ S.carrier, p.1 0 < c₀)
    (hS' : ∀ p ∈ S'.carrier, c₀ < p.1 0) (hT : IsUnionOf T S S') {a b c : ℤ} (e : a + b = c)
    (x : (mirrorTheory hM hN hblind hturn).space L a)
    (y : (mirrorTheory hM hN hblind hturn).space K b) :
    (mirrorTheory hM hN hblind hturn).map T c (mirrorMul hone hD hM hμ hN hblind hturn h e x y) =
      mirrorMul hone hD hM hμ hN hblind hturn h' e
        ((mirrorTheory hM hN hblind hturn).map S a x)
        ((mirrorTheory hM hN hblind hturn).map S' b y) :=
  Subtype.ext (linkMap_sideMul_of_eq hone hD hM hμ (h := isSeparated_mirror h)
    (h' := isSeparated_mirror h') (mirror_join h) (mirror_join h') (c := c₀)
    (fun p hp => by simpa [mirrorMap_apply] using hS _ ((mem_mirrorCobordism S p).1 hp))
    (fun p hp => by simpa [mirrorMap_apply] using hS' _ ((mem_mirrorCobordism S' p).1 hp))
    (isUnionOf_mirrorCobordism hT) _ _)

/-- **A half turn exchanges the factors with the Koszul sign.** -/
theorem map_mirrorMul_turn {L K L' K' : SpaceLink} (h : IsSeparated L K)
    (h' : IsSeparated K' L') {θ θL θK : ℝ → ℝ} {SL : LinkCobordism L.2 L'.2}
    {SK : LinkCobordism K.2 K'.2} {S : LinkCobordism (L.join K h).2 (K'.join L' h').2}
    (hSL : IsTurnTrack π θL SL) (hSK : IsTurnTrack π θK SK) (hS : IsTurnTrack π θ S) {a b c : ℤ}
    (hab : a + b = c) (hba : b + a = c) (x : (mirrorTheory hM hN hblind hturn).space L a)
    (y : (mirrorTheory hM hN hblind hturn).space K b) :
    (mirrorTheory hM hN hblind hturn).map S c
        (mirrorMul hone hD hM hμ hN hblind hturn h hab x y) =
      ((-1 : k) ^ (a * b)) • mirrorMul hone hD hM hμ hN hblind hturn h' hba
        ((mirrorTheory hM hN hblind hturn).map SK b y)
        ((mirrorTheory hM hN hblind hturn).map SL a x) :=
  Subtype.ext ((linkMap_sideMul_turn_of_eq hone hD hM hμ (h := isSeparated_mirror h)
    (h' := isSeparated_mirror h') (mirror_join h) (mirror_join h')
    (isTurnTrack_mirrorCobordism hS) (isTurnTrack_mirrorCobordism hSL)
    (isTurnTrack_mirrorCobordism hSK) x.2 y.2).trans (linkCast_smul _ _ _))

set_option maxHeartbeats 400000 in
-- the classes of the mirrored theory unfold slowly
/-- **Quantum degrees add.** -/
theorem mirrorMul_mem_exactPart {L K : SpaceLink} (h : IsSeparated L K) {a b c : ℤ}
    (e : a + b = c) {i j : ℤ} {x : (mirrorTheory hM hN hblind hturn).space L a}
    (hx : x ∈ exactPart hM hN hblind hturn L a i)
    {y : (mirrorTheory hM hN hblind hturn).space K b}
    (hy : y ∈ exactPart hM hN hblind hturn K b j) :
    mirrorMul hone hD hM hμ hN hblind hturn h e x y ∈
      exactPart hM hN hblind hturn (L.join K h) c (i + j) := by
  subst e
  have key := sideMul_mem_part (p := (a, -i)) (q := (b, -j)) hone hD hμ hM (isSeparated_mirror h)
    (Submodule.mem_comap.1 hx) (Submodule.mem_comap.1 hy)
  rw [Prod.mk_add_mk, ← neg_add] at key
  exact Submodule.mem_comap.2 (linkCast_mem_part (p := (a + b, -(i + j))) (mirror_join h).symm key)

end KhovanovStudies.LasagnaAlgebra

end
