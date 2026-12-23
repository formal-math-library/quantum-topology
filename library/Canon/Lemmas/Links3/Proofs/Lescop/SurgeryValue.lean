import Canon.Bridge.Proofs.Lescop.Family
import Canon.Bridge.Proofs.Lescop.HasZeta
import Canon.Bridge.Proofs.Lescop.Invariance
import Canon.Bridge.Proofs.Surgery.Linking
import Canon.Lemmas.Links3.Proofs.Alexander.SymmetrisedLink
import Canon.Lemmas.Links3.Proofs.Lescop.FormulaValue
import Canon.Lemmas.FurtherProofs.RationalSurgery.IntegralGamma.Proofs.SurgeryValue

/-!
# Lescop's formula from families of symmetrised Alexander polynomials

The proof on rational surgeries reads Lescop's coefficient `ζ` of a link from a family of
symmetrised Alexander polynomials of its sublinks.  This is the coefficient of the Alexander–Conway
function of the link in space, and so is the official one, read from a diagram.

## Main results

* `Published3.Links.LescopFormula.isFamily_iff`: the members of a family are the official
  symmetrised Alexander polynomials of the sublinks.
* `Published3.Links.LescopFormula.hasZeta_iff_eq_sphereZeta`
* `Published3.Links.LescopFormula.ofFormulaValue_eq_surgeryValue_iff`: the value of the proof by the
  functions in space.
* `Published3.Links.LescopFormula.isFormulaValue_iff`: the official value and the proof's.
-/

noncomputable section

open Finset Function FurtherProofs.RationalSurgery.IntegralGamma
open scoped Manifold
open Metric (sphere)

namespace Published3.Links.LescopFormula

variable {n : ℕ}

/-- **Families of symmetrised polynomials.** A potential family belongs to a link exactly when its
matrix has the linking numbers off the diagonal and its member on a set of components is an official
symmetrised Alexander polynomial of that sublink, in the variables of its components. -/
theorem isFamily_iff {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {e : Matrix (Fin n) (Fin n) ℤ} (F : Lescop.PotentialFamily e) :
    IsFamily K F ↔ (∀ i j, i ≠ j → e i j = K.sphereLinkingNumber i j) ∧
      ∀ J : Finset (Fin n), J.Nonempty → ∃ p : AddMonoidAlgebra ℤ (Fin J.card → ℚ),
        (K.sublink (J.orderEmbOfFin rfl).toEmbedding).IsSymmetrizedAlexanderPolynomial p ∧
          F.poly J = AddMonoidAlgebra.mapDomain (fun v => extend (J.orderEmbOfFin rfl) v 0) p := by
  refine and_congr_right fun _ => forall₂_congr fun J hJ => ⟨fun h => ?_, fun ⟨p, hp, h⟩ => ?_⟩
  · exact h.exists_of_map_eq (map_orderEmbOfFin_univ J rfl)
  · exact ⟨_, _, p, map_orderEmbOfFin_univ J rfl, hp, h⟩

/-- A link of space has a family whose coefficients are those of the Alexander–Conway functions of
its sublinks. -/
theorem exists_isFamily_hasZeta (k : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ F : Lescop.PotentialFamily k.toSphere.sphereLinkingNumber, IsFamily k.toSphere F ∧
      ∀ J : Finset (Fin n), J.Nonempty → (k.toPeriodOne.sublink J).HasZeta (F.zeta J) := by
  obtain ⟨F, hF⟩ := k.toPeriodOne.exists_potentialFamily k.toSphere.sphereLinkingNumber
    fun i j h => (k.sphereLinkingNumber_toSphere i j).trans
      (Knot.Link.linkingNumber_toPeriodOne k h).symm
  refine ⟨F, (isFamily_iff F).2 ⟨fun _ _ _ => rfl, fun J hJ => ?_⟩, fun J hJ => (hF J hJ).2⟩
  obtain ⟨p, -, hp, -, h⟩ := (hF J hJ).1
  exact ⟨p, (SymmetrisedAlexander.isSymmetrisedAlexanderPolynomial_iff
    (k.sublink (J.orderEmbOfFin rfl).toEmbedding) p).1 hp, h⟩

/-- The part of a link in space on the image of an order embedding, in both numberings. -/
theorem hasZeta_sublink_iff (k : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) {m : ℕ}
    (σ : Fin m ↪ Fin n) (z : ℚ) :
    (k.toPeriodOne.sublink (univ.map σ)).HasZeta z ↔ (k.sublink σ).toPeriodOne.HasZeta z := by
  have hσ : ∀ i, σ i ∈ univ.map σ := fun i => mem_map_of_mem σ (mem_univ i)
  let e : Fin (univ.map σ).card ≃ Fin m := Equiv.symm <| Equiv.ofBijective
    (fun i => ((univ.map σ).orderIsoOfFin rfl).symm ⟨σ i, hσ i⟩)
    ⟨fun i j h => σ.injective (by simpa using h), fun a => by
      obtain ⟨i, -, hi⟩ := mem_map.1 ((univ.map σ).orderEmbOfFin_mem rfl a)
      exact ⟨i, ((univ.map σ).orderIsoOfFin rfl).symm_apply_eq.2 (Subtype.ext hi)⟩⟩
  have he : ∀ a, σ (e a) = (univ.map σ).orderEmbOfFin rfl a := fun a => by
    have h := congrArg (fun b => (univ.map σ).orderIsoOfFin rfl b) (e.symm_apply_apply a)
    have h' := ((univ.map σ).orderIsoOfFin rfl).apply_symm_apply ⟨σ (e a), hσ (e a)⟩
    exact congrArg Subtype.val (h'.symm.trans h)
  have h : (k.toPeriodOne.sublink (univ.map σ)).IsIsotopic (k.sublink σ).toPeriodOne :=
    ⟨e, .refl, fun _ => .id, fun a t => congrArg (fun i => k i (2 * Real.pi * t)) (he a).symm⟩
  exact ⟨fun hz => hz.of_isIsotopic h, fun hz => hz.of_isIsotopic h.symm⟩

/-- **Lescop's coefficient.** For a link with a component, isotopic to the image of a link in space,
the coefficient read from a family is that of the Alexander–Conway function of the link in space. -/
theorem hasZeta_iff_eq_sphereZeta (hn : 0 < n)
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hL : L.IsotopicB L₀.toSphere) (z : ℚ) :
    L₀.toPeriodOne.HasZeta z ↔ z = sphereZeta L := by
  obtain ⟨M, hM, hl, -⟩ := exists_snoc_one L (k := 0) Fin.elim0
  obtain rfl : M.sublink Fin.castSuccEmb = L := Knot.Link.ext hM
  obtain ⟨k, hk⟩ := M.exists_isotopic_toSphere
  obtain ⟨F, hF, hz⟩ := exists_isFamily_hasZeta k
  have hne : (univ.map (Fin.castSuccEmb (n := n))).Nonempty :=
    (univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩).map
  have h1 : sphereZeta (M.sublink Fin.castSuccEmb) = F.zeta (univ.map Fin.castSuccEmb) := by
    rw [← sphereZeta_eq_of_isotopicB hn (hk.sublink Fin.castSuccEmb)]
    exact hF.sphereZeta_sublink hn Fin.castSuccEmb (fun i => Fin.castSucc_ne_last i)
      fun i => (hk.sphereLinkingNumber_eq _ _).symm.trans (hl i)
  have hiso : (k.sublink Fin.castSuccEmb).IsotopicB L₀ :=
    Knot.Link.isotopic_of_isotopic_toSphere ((hk.sublink Fin.castSuccEmb).symm.trans hL)
  have h2 : L₀.toPeriodOne.HasZeta (F.zeta (univ.map Fin.castSuccEmb)) :=
    ((hasZeta_sublink_iff k Fin.castSuccEmb _).1 (hz _ hne)).of_isIsotopic
      (Knot.Link.isIsotopic_toPeriodOne hiso)
  rw [h1]
  exact ⟨fun h => (L₀.toPeriodOne.existsUnique_hasZeta hn.ne').unique h h2, fun h => h ▸ h2⟩

/-- **The value of the proof** is Lescop's formula, with the sign of the invariant of manifolds, for
the coefficients of the Alexander–Conway functions of the sublinks in space. -/
theorem ofFormulaValue_eq_surgeryValue_iff
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hL : L.toLink.IsotopicB L₀.toSphere)
    (x : ℚ) :
    Lescop.IsLescopInvariant.ofFormulaValue L x = surgeryValue L ↔
      ∃ ζ : Finset (Fin n) → ℚ,
        (∀ J : Finset (Fin n), J.Nonempty → (L₀.toPeriodOne.sublink J).HasZeta (ζ J)) ∧
        x = Lescop.formulaSum (L.toLink.linkingMatrix L.framing) ζ +
          ((L.toLink.linkingMatrix L.framing).det : ℚ) *
            (((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).signature : ℚ) / 8 := by
  have hJ : ∀ J : Finset (Fin n), J.Nonempty → ∀ z, (L₀.toPeriodOne.sublink J).HasZeta z ↔
      z = sphereZeta (L.toLink.sublink (J.orderEmbOfFin rfl).toEmbedding) := fun J hJ z =>
    hasZeta_iff_eq_sphereZeta (L₀ := L₀.sublink (J.orderEmbOfFin rfl).toEmbedding) hJ.card_pos
      (hL.sublink (J.orderEmbOfFin rfl).toEmbedding) z
  rw [surgeryValue, Lescop.IsLescopInvariant.ofFormulaValue,
    Lescop.IsLescopInvariant.ofFormulaValue, mul_right_inj' (pow_ne_zero _ (by norm_num))]
  constructor
  · rintro rfl
    exact ⟨_, fun J h => (hJ J h _).2 rfl, rfl⟩
  · rintro ⟨ζ, hζ, rfl⟩
    rw [formulaSum_congr _ fun J h => (hJ J h _).1 (hζ J h)]

/-- **Lescop's formula.** A rational number is the official value of the formula exactly when, with
the sign of the invariant of manifolds, it is the value of the proof. -/
theorem isFormulaValue_iff
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (x : ℚ) :
    Lescop.IsFormulaValue L x ↔
      Lescop.IsLescopInvariant.ofFormulaValue L x = surgeryValue L := by
  obtain ⟨L₀, hL⟩ := L.toLink.exists_isotopic_toSphere
  rw [isFormulaValue_iff_hasZeta hL, ofFormulaValue_eq_surgeryValue_iff hL]

end Published3.Links.LescopFormula
