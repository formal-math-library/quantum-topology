/-
Lescop's coefficient of a link in the 3-sphere: the version of the proofs is the official one.
-/
import Canon.Bridge.Proofs.Lescop.Family
import Canon.Bridge.Proofs.Lescop.Zeta
import Canon.Bridge.Proofs.Surgery.Linking
import Canon.Lemmas.Links2.Proofs.Alexander.SymmetrizedLink
import Canon.Lemmas.FurtherProofs.RationalSurgery.IntegralGamma.Proofs.ZetaInvariance
import Canon.Lescop.Formula

/-!
# The coefficient `ζ` of a link in the 3-sphere

The proof of the rational surgery formula reads Lescop's coefficient `ζ(L)` from the symmetrised
Alexander polynomials of the parts of `L` together with a knot that links every component once; the
signs of these polynomials are fixed by the relations of Torres.  For every link but the empty one
this is the coefficient `ζ` of the Alexander–Conway function, and so the official coefficient.

## Main results

* `Published2.Links.Lescop.hasZeta_iff_sphereZeta_eq`: the coefficient of the Alexander–Conway
  function.
* `Published2.Links.Lescop.isZeta_iff_sphereZeta_eq`: the official coefficient.
-/

open Finset Metric
open scoped Manifold

noncomputable section

namespace Published2.Links.Lescop

open FurtherProofs.RationalSurgery.IntegralGamma

variable {n : ℕ}

/-- The numerator of the Alexander–Conway function of a sublink is a symmetrised Alexander
polynomial of this part of the link. -/
theorem isPartPolynomial_of_isSublinkNumerator
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) {J : Finset (Fin n)}
    {q : AddMonoidAlgebra ℤ (Fin n → ℚ)} (h : K.toPeriodOne.IsSublinkNumerator J q) :
    IsPartPolynomial K.toSphere J q := by
  obtain ⟨p, -, hp, -, rfl⟩ := h
  exact ⟨_, (J.orderEmbOfFin rfl).toEmbedding, p, J.map_orderEmbOfFin_univ rfl,
    (Alexander.isSymmetrisedAlexanderPolynomial_toPeriodOne_iff
      (K.sublink (J.orderEmbOfFin rfl).toEmbedding) p).1 hp, rfl⟩

/-- The coefficient of the proofs is that of the Alexander–Conway function. -/
theorem hasZeta_sphereZeta (hn : 0 < n)
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (h₀ : L.IsotopicB L₀.toSphere) :
    L₀.toPeriodOne.HasZeta (sphereZeta L) := by
  obtain ⟨M, hM, hl, -⟩ := exists_snoc_one L (k := 0) Fin.elim0
  obtain ⟨M₀, h⟩ := M.exists_isotopic_toSphere
  obtain ⟨F, hF⟩ := M₀.toPeriodOne.exists_potentialFamily M₀.toSphere.sphereLinkingNumber
    fun i j hij => M₀.sphereLinkingNumber_toSphere_eq_toPeriodOne hij
  have hF' : IsFamily M₀.toSphere F :=
    ⟨fun _ _ _ => rfl, fun J hJ => isPartPolynomial_of_isSublinkNumerator M₀ (hF J hJ).1⟩
  have hsub : M.sublink Fin.castSuccEmb = L := Knot.Link.ext hM
  have hz : sphereZeta L = F.zeta (univ.map Fin.castSuccEmb) := by
    rw [← hsub, ← sphereZeta_eq_of_isotopicB hn (h.sublink Fin.castSuccEmb)]
    exact hF'.sphereZeta_sublink hn Fin.castSuccEmb (d := Fin.last n)
      (fun i => Fin.castSucc_ne_last _) fun i => (h.sphereLinkingNumber_eq _ _).symm.trans (hl i)
  have hJ : (univ.map (Fin.castSuccEmb (n := n))).Nonempty := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact univ_nonempty.map
  have key : ∀ (k : ℕ) (hk : (univ.map (Fin.castSuccEmb (n := n))).card = k),
      (M₀.sublink ((univ.map (Fin.castSuccEmb (n := n))).orderEmbOfFin
        hk).toEmbedding).toPeriodOne.HasZeta (F.zeta (univ.map Fin.castSuccEmb)) := by
    rintro _ rfl
    exact (hF _ hJ).2
  have hcard : (univ.map (Fin.castSuccEmb (n := n))).card = n := by simp
  have he : ((univ.map (Fin.castSuccEmb (n := n))).orderEmbOfFin hcard).toEmbedding =
      Fin.castSuccEmb :=
    congrArg RelEmbedding.toEmbedding (orderEmbOfFin_unique' hcard
      (f := Fin.castSuccOrderEmb) fun i => mem_map_of_mem _ (mem_univ i)).symm
  have hk := key n hcard
  rw [he, ← hz] at hk
  exact hk.of_isIsotopic (Knot.Link.isIsotopic_toPeriodOne
    (Knot.Link.isotopic_of_isotopic_toSphere
      ((h.sublink Fin.castSuccEmb).symm.trans (hsub ▸ h₀))))

/-- **The coefficient of the proofs is that of the Alexander–Conway function**, for a link `L` of
the 3-sphere with at least one component that is isotopic to the image of a link `L₀` in space: the
rational number `z` is the coefficient `ζ` of the Alexander–Conway function of `L₀` exactly when it
is `sphereZeta L`. -/
theorem hasZeta_iff_sphereZeta_eq (hn : 0 < n)
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (h₀ : L.IsotopicB L₀.toSphere) {z : ℚ} :
    L₀.toPeriodOne.HasZeta z ↔ sphereZeta L = z :=
  ⟨fun h => (Canon.Link.existsUnique_hasZeta L₀.toPeriodOne hn.ne').unique
    (hasZeta_sphereZeta hn h₀) h, fun h => h ▸ hasZeta_sphereZeta hn h₀⟩

/-- **Lescop's coefficients agree**: for a link `L` of the 3-sphere with at least one component, the
rational number `z` is the official coefficient `ζ(L)` exactly when it is the coefficient
`sphereZeta L` of the proofs. -/
theorem isZeta_iff_sphereZeta_eq (hn : 0 < n)
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (z : ℚ) :
    _root_.Lescop.IsZeta L z ↔ sphereZeta L = z := by
  obtain ⟨L₀, h₀⟩ := L.exists_isotopic_toSphere
  exact (_root_.Lescop.isZeta_iff hn L L₀ h₀ z).trans (hasZeta_iff_sphereZeta_eq hn h₀)

end Published2.Links.Lescop
