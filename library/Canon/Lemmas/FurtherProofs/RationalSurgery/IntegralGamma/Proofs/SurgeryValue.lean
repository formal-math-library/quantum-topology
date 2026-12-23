/-
Lescop's surgery formula with coefficients from symmetrised Alexander polynomials.
-/
import Canon.Lemmas.Lescop.BlowDown
import Canon.Lemmas.Lescop.FormulaInvariance
import Canon.Lemmas.FurtherProofs.IntegralGamma.Proofs.FennRourke
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.Lescop.Invariance
import Canon.Lemmas.FurtherProofs.RationalSurgery.IntegralGamma.Proofs.TwistZeta

/-!
# Lescop's surgery formula

With the coefficients `ζ` of symmetrised Alexander polynomials Lescop's formula, times `(-1)^(b₋)`,
has the same value on framed links that give the same oriented manifold: isotopies may renumber and
reverse the components, and a blow-down twists the potential family of the link.

## Main results

* `FurtherProofs.IntegralGamma.surgeryValue_eq_of_diffeomorphic`
-/

noncomputable section

open Finset Function Lescop FurtherProofs.RationalSurgery.Lescop
open scoped Manifold ContDiff
open Metric (sphere)

namespace FurtherProofs.RationalSurgery.IntegralGamma

open FurtherProofs.IntegralGamma
open FurtherProofs.RationalSurgery

@[reducible] private def S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {m n : ℕ}

/-- Lescop's formula times `(-1)^(b₋)`. -/
def surgeryValue (L : Knot.IntFramedLink (𝓡 3) S3 n) : ℚ :=
  IsLescopInvariant.ofFormulaValue L
    (formulaSum (L.toLink.linkingMatrix L.framing)
        (fun J => sphereZeta (L.toLink.sublink (J.orderEmbOfFin rfl).toEmbedding)) +
      ((L.toLink.linkingMatrix L.framing).det : ℚ) *
        (((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).signature : ℚ) / 8)

/-- Lescop's sum depends on the coefficients of the non-empty sets only. -/
theorem formulaSum_congr {ι : Type*} [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ)
    {ζ ζ' : Finset ι → ℚ} (h : ∀ J : Finset ι, J.Nonempty → ζ J = ζ' J) :
    formulaSum E ζ = formulaSum E ζ' :=
  Finset.sum_congr rfl fun J hJ => by rw [h J (Finset.mem_filter.1 hJ).2]

/-- **Isotopies of framed links**, which may renumber and reverse components, keep the value. -/
theorem surgeryValue_eq_of_isotopicB {L : Knot.IntFramedLink (𝓡 3) S3 m}
    {L' : Knot.IntFramedLink (𝓡 3) S3 n} (h : L.IsotopicB L') :
    surgeryValue L' = surgeryValue L := by
  have hneg := h.negInertia_linkingMatrix_eq
  have hpos := h.posInertia_linkingMatrix_eq
  have hdet := h.det_linkingMatrix_eq
  obtain ⟨e, ε, hiso, hf⟩ := h
  let d : Fin n → ℤ := fun a => bif ε a then -1 else 1
  have hdd : ∀ a, d a * d a = 1 := fun a => by cases ha : ε a <;> simp [d, ha]
  have hM : ∀ a b, L'.toLink.linkingMatrix L'.framing a b =
      d a * L.toLink.linkingMatrix L.framing (e a) (e b) * d b := fun a b => by
    by_cases hab : a = b
    · subst hab
      rw [Knot.Link.linkingMatrix_apply_self, Knot.Link.linkingMatrix_apply_self, hf,
        mul_right_comm, hdd, one_mul]
    · rw [Knot.Link.linkingMatrix_apply_of_ne _ _ hab,
        Knot.Link.linkingMatrix_apply_of_ne _ _ (fun h => hab (e.injective h)),
        ← hiso.sphereLinkingNumber_eq, Knot.Link.sphereLinkingNumber_reorient,
        Knot.Link.sphereLinkingNumber_sublink]
      simp only [d, Equiv.coe_toEmbedding]
      ring
  have hsum : formulaSum (L'.toLink.linkingMatrix L'.framing)
        (fun J => sphereZeta (L'.toLink.sublink (J.orderEmbOfFin rfl).toEmbedding)) =
      formulaSum (L.toLink.linkingMatrix L.framing)
        (fun J => sphereZeta (L.toLink.sublink (J.orderEmbOfFin rfl).toEmbedding)) := by
    refine formulaSum_conj e d hdd hM fun J hJ => ?_
    have hR : ((L.toLink.sublink e.toEmbedding).reorient ε).sublink
        (J.orderEmbOfFin rfl).toEmbedding =
          (L.toLink.sublink ((J.orderEmbOfFin rfl).toEmbedding.trans e.toEmbedding)).reorient
            (ε ∘ J.orderEmbOfFin rfl) := Knot.Link.ext fun _ _ => rfl
    rw [sphereZeta_eq_of_isotopicB_reorient (card_pos.2 hJ) (ε ∘ J.orderEmbOfFin rfl)
      (hR ▸ hiso.sublink (J.orderEmbOfFin rfl).toEmbedding)]
    refine sphereZeta_sublink_of_range (card_pos.2 hJ.map) ?_
    simp only [Embedding.coe_trans, Set.range_comp, RelEmbedding.coe_toEmbedding,
      range_orderEmbOfFin, coe_map]
  rw [surgeryValue, surgeryValue, hsum, IsLescopInvariant.ofFormulaValue,
    IsLescopInvariant.ofFormulaValue, hdet, Matrix.signature, Matrix.signature, hpos, hneg]

/-- **Blow-downs** keep the value. -/
theorem surgeryValue_eq_of_blowDown {L : Knot.IntFramedLink (𝓡 3) S3 m}
    {L' : Knot.IntFramedLink (𝓡 3) S3 n} (h : Kirby.IsFennRourkeBlowDown L L') :
    surgeryValue L' = surgeryValue L := by
  obtain ⟨k, f, σ, T, hf, hε, hk, hσ, hM, hU, hsrc, htgt⟩ := exists_twistData_of_blowDown h
  have hsym := Knot.Link.linkingMatrix_isSymm L.toLink L.framing
  have hid := formulaSum_blowDown _ (hsym.submatrix f) _ hε T hU
  have hE' : blowDownMatrix ((L.toLink.linkingMatrix L.framing).submatrix f f)
        (fun a => L.toLink.linkingMatrix L.framing k (f a)) (L.framing k) =
      L'.toLink.linkingMatrix L'.framing := Matrix.ext fun a b => by
    rw [hM, blowDownMatrix, Matrix.submatrix_apply, hsym.apply k (f a)]
  have hcons : formulaSum (consMatrix ((L.toLink.linkingMatrix L.framing).submatrix f f)
        (fun a => L.toLink.linkingMatrix L.framing k (f a)) (L.framing k))
        (fun J => T.source.zeta (J.map Embedding.some.optionMap)) =
      formulaSum (L.toLink.linkingMatrix L.framing)
        (fun J => sphereZeta (L.toLink.sublink (J.orderEmbOfFin rfl).toEmbedding)) := by
    refine formulaSum_conj σ (fun _ => 1) (fun _ => one_mul 1) (fun a b => ?_) fun J hJ =>
      (hsrc J hJ).symm
    rw [one_mul, mul_one]
    rcases a with _ | a <;> rcases b with _ | b <;>
      simp only [hk, hσ, consMatrix, Knot.Link.linkingMatrix_apply_self, Matrix.submatrix_apply]
    exact hsym.apply _ _
  have htarget : formulaSum (L'.toLink.linkingMatrix L'.framing)
        (fun J => T.target.zeta (J.map Embedding.some)) =
      formulaSum (L'.toLink.linkingMatrix L'.framing)
        (fun J => sphereZeta (L'.toLink.sublink (J.orderEmbOfFin rfl).toEmbedding)) :=
    formulaSum_congr _ fun J hJ => (htgt J hJ).symm
  rw [hE', hcons, htarget] at hid
  exact (ofFormulaValue_eq_of_blowDown hf hε hM hid).symm

/-- **Isotopies and Fenn–Rourke moves** keep the value. -/
theorem surgeryValue_eq_of_fennRourkeEquivalent {L : Knot.IntFramedLink (𝓡 3) S3 m}
    {L' : Knot.IntFramedLink (𝓡 3) S3 n} (h : Kirby.FennRourkeEquivalent L L') :
    surgeryValue L' = surgeryValue L := by
  suffices H : ∀ b : Σ k, Knot.IntFramedLink (𝓡 3) S3 k,
      Relation.ReflTransGen (fun a b : Σ k, Knot.IntFramedLink (𝓡 3) S3 k =>
        a.2.IsotopicB b.2 ∨ Kirby.IsFennRourkeMove a.2 b.2) ⟨m, L⟩ b →
      surgeryValue b.2 = surgeryValue L from H ⟨n, L'⟩ h
  intro b hb
  induction hb with
  | refl => rfl
  | tail _ hbc ih =>
    refine Eq.trans ?_ ih
    rcases hbc with hi | hd | hu
    · exact surgeryValue_eq_of_isotopicB hi
    · exact surgeryValue_eq_of_blowDown hd
    · exact (surgeryValue_eq_of_blowDown hu).symm

/-- **Framed links that give the same oriented manifold have the same value.** -/
theorem surgeryValue_eq_of_diffeomorphic {L : Knot.IntFramedLink (𝓡 3) S3 m}
    {L' : Knot.IntFramedLink (𝓡 3) S3 n} {M M' : BordismB.ClosedOrientedManifold 3}
    (h : Kirby.IsSurgery L M.carrier M.orientation)
    (h' : Kirby.IsSurgery L' M'.carrier M'.orientation)
    (hd : M.orientation.Diffeomorphic M'.orientation) : surgeryValue L' = surgeryValue L :=
  surgeryValue_eq_of_fennRourkeEquivalent (fennRourkeEquivalent_of_diffeomorphic h h' hd)

end FurtherProofs.RationalSurgery.IntegralGamma

end
