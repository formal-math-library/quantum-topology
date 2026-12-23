/-
Band sums of two components of a framed link along a band in normal form.
-/
import Canon.Bridge.Proofs.Kirby.BandedSlideMove
import Canon.Bridge.Proofs.Kirby.HandleSlideOriented
import Canon.Lemmas.Links2.Proofs.Knot.SpatialFramedLink

/-!
# Band sums in normal form are handle slides

The proofs on surgery slide one component of a framed link of `ℝ³` over another along a band in
normal form: `Canon.Skein.Slide.SlideData.IsSumLink` says that a framed link arises from another by
putting the band sum of the components `i` and `j` in the place of `i`, the component `j` being
lowered to the far edge of an annulus below it.  Officially this is the handle slide of `i` over `j`
of framed links of the 3-sphere, `Kirby.IsHandleSlideAt`.

## Main results

* `Published2.Links.KirbyMoves.exists_isSumLink_iff`: the two kinds of slides give the same pairs of
  framed links, up to isotopy.

That the band sum of the components `i` and `j` gives the official slide of the same component `i`
over the same component `j` is `Canon.SpatialFramedLink.exists_isHandleSlideAt_of_isSumLink`.
-/

open scoped Manifold
open Canon Metric Skein.Slide
open Published2.Links.SpatialFramedLink (sphereLink)

namespace Published2.Links.KirbyMoves

/-- **Band sums in normal form are handle slides.**  For all framed links `F` and `G` the following
are equivalent.  Up to isotopy `G` arises from `F` by a band sum in the sense of the proofs: `F` is
isotopic to a framed link `L` with a band in normal form between two of its components `i` and `j`,
and `G` to the link with the band sum in the place of `i`.  Up to isotopy the framed link of the
3-sphere that `G` gives arises from the one that `F` gives by sliding a component over another, in
the sense of the official `Kirby.IsHandleSlideAt`. -/
theorem exists_isSumLink_iff {F G : SpatialFramedLink} :
    (∃ (L M : SpatialFramedLink) (i j : Fin L.numComponents)
      (D : SlideData (spectators L i j))
      (c d : ℝ → EuclideanSpace ℝ (Fin 3)) (f : Fin L.numComponents ≃ Fin M.numComponents),
      F.IsIsotopicUnoriented L ∧ IsBandCap c ∧ IsBandCap d ∧
        D.a = L.curve i ∧ D.va = L.framing i ∧ D.b = L.curve j ∧ D.vb = L.framing j ∧
        D.IsSumLink L i j c d M f ∧ M.IsIsotopicUnoriented G) ↔
      ∃ (m n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
        (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
        (e : Fin m ≃ Fin n) (i j : Fin m),
        (sphereLink F).IsotopicB L ∧ Kirby.IsHandleSlideAt e i j L L' ∧
          L'.IsotopicB (sphereLink G) := by
  have iso {A B : SpatialFramedLink} {m n : ℕ} (a : Fin m ≃ Fin A.numComponents)
      (b : Fin n ≃ Fin B.numComponents) :=
    Knot.IntFramedLink.isIsotopicUnoriented_iff_isotopicB_toSphere a b
  constructor
  · rintro ⟨L, M, i, j, D, c, d, f, hF, hc, hd, ha, hva, hb, hvb, hM, hG⟩
    obtain ⟨N, M', g, f', hN, hM', e, i', j', h⟩ :=
      SpatialFramedLink.exists_isHandleSlide_of_isSumLink hM hc hd ha hva hb hvb
    exact ⟨_, _, _, _, e, i', j',
      ((iso (Equiv.refl _) (Equiv.refl _)).1 hF).trans ((iso _ g).1 hN), h,
      ((iso (Equiv.refl _) f').1 hM').symm.trans ((iso _ (Equiv.refl _)).1 hG)⟩
  · rintro ⟨m, n, L, L', e, i, j, hF, h, hG⟩
    obtain ⟨δ, A, B, a, b, -, hA, hAf, hB, hBf, w, φ, hAB, -⟩ := h.exists_isOrientedBandSlide
    obtain ⟨N, eA, D, c, d, M, f, r, r', hc, hd, ha, hva, hb, hvb, hM, hAN, hBM, -, -⟩ :=
      hAB.exists_sumLink_via
    have hLA : L.IsotopicB (Knot.IntFramedLink.ofPeriodOne A a).toSphere :=
      ⟨Equiv.refl _, Function.update (fun _ => false) i δ, hA, fun k => (hAf k).symm⟩
    have hLB : L'.IsotopicB (Knot.IntFramedLink.ofPeriodOne B b).toSphere :=
      Knot.IntFramedLink.isotopicB_of_toLink hB fun k => (hBf k).symm
    exact ⟨N, M, _, _, D, c, d, f,
      (iso (Equiv.refl _) (Equiv.refl _)).2 (hF.trans (hLA.trans ((iso a _).1 ⟨r, eA, hAN⟩))),
      hc, hd, ha, hva, hb, hvb, hM,
      (iso (Equiv.refl _) (Equiv.refl _)).2
        ((hLB.trans ((iso b _).1 ⟨r', _, hBM⟩)).symm.trans hG)⟩

end Published2.Links.KirbyMoves
