/-
Tilde grid homology of a knot as hat knot Floer homology tensored with a power of `V`.
-/
import Canon.Lemmas.FloerAnalysis.Grid.MinusTopClass
import Canon.Lemmas.FloerAnalysis.Grid.TauFromTilde
import Canon.Lemmas.GridConcordance.Symmetry.Reverse

/-!
# Tilde grid homology and hat knot Floer homology

Let a doubly pointed diagram of a knot have a copy of its hat complex whose tensor product with
the `m`-th power of `V` is, up to shifts, the tilde complex of the transpose of a presentation `G`
with `m + 1` columns, as `FloerAnalysis.Grid.exists_gridComparison` gives.  For every pair of
normalised gradings `M`, `A` of its link complex the shifts are then undone, so that in every
bidegree the tilde grid homology of `G` is the bigraded tensor product of the hat knot Floer
homology with that power of `V` (Manolescu, Ozsváth and Sarkar, Theorem 1.1).

The theorems that this rests on are hypotheses, as in `FloerAnalysis.Grid.GradingExists`.

## Main results

* `FloerAnalysis.Grid.eq_zero_of_top_class`: a top class in degree zero pins the Maslov shift.
* `FloerAnalysis.Grid.equivalent_tildeComplex_transpose`: transposing keeps the tilde complex.
-/

open Set HeegaardFloer GridConcordance
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Grid

open _root_.FloerAnalysis _root_.FloerAnalysis.Grid

/-- **A top class in degree zero pins the degree of the quotient class.**  If the quotient by `U`
has its homology in degree `c` alone, with a class there, and the homology of `δ` has its top
class in degree zero, then `c = 0`. -/
theorem eq_zero_of_top_class {G : Type*} [Finite G] {M : G → ℤ}
    {δ : (G →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
      (G →₀ MvPolynomial (Fin 1) (ZMod 2))}
    {dhat : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)} {p : G → Prop} [DecidablePred p]
    (hsq : ∀ v, δ (δ v) = (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) • v.filter p)
    (hdeg : ∀ x, δ (Finsupp.single x 1) ∈ maslovPiece M (M x - 1))
    (hD : ∀ v, constantTerms (δ v) = dhat (constantTerms v)) {c : ℤ}
    (hbound : ∀ d : ℤ, d ≠ c → ∀ b ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | M x = d},
      dhat b = 0 → ∃ a ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | M x = d + 1}, dhat a = b)
    {b : G →₀ ZMod 2} (hb : b ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | M x = c})
    (hdb : dhat b = 0) (hnb : b ∉ LinearMap.range dhat)
    (htop : ∃ v ∈ maslovPiece M 0, δ v = 0 ∧ v ∉ LinearMap.range δ)
    (hle : ∀ e : ℤ, 0 < e → ∀ v ∈ maslovPiece M e, δ v = 0 → v ∈ LinearMap.range δ) : c = 0 := by
  set M' : G → ℤ := fun x => M x - c with hM'
  have hset : ∀ e, {x | M' x = e} = {x | M x = e + c} := fun e =>
    Set.ext fun x => sub_eq_iff_eq_add
  have hpiece : ∀ (e : ℤ) (v : G →₀ MvPolynomial (Fin 1) (ZMod 2)),
      v ∈ maslovPiece M' e ↔ v ∈ maslovPiece M (e + c) := fun e v => by
    rw [mem_maslovPiece_one_iff, mem_maslovPiece_one_iff]
    refine forall_congr' fun x => forall₂_congr fun m _ => ?_
    simp only [hM']
    omega
  have hdeg' : ∀ x, δ (Finsupp.single x 1) ∈ maslovPiece M' (M' x - 1) := fun x => by
    rw [hpiece, show M' x - 1 + c = M x - 1 by simp only [hM']; ring]
    exact hdeg x
  have hpos : ∀ d : ℤ, 0 < d → ∀ b ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | M' x = d},
      dhat b = 0 → ∃ a ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | M' x = d + 1}, dhat a = b :=
    fun d hd b hb hdb => by
      rw [hset] at hb ⊢
      rw [show d + 1 + c = d + c + 1 by ring]
      exact hbound (d + c) (by omega) b hb hdb
  rcases lt_trichotomy c 0 with hc | hc | hc
  · obtain ⟨v, hv, hdv, hnv⟩ := htop
    have hv' : v ∈ maslovPiece M' (-c) := (hpiece _ _).2 (by rwa [neg_add_cancel])
    obtain ⟨a, -, ha⟩ := exists_preimage_of_pos hsq hdeg' hD hpos (neg_pos.2 hc) hv' hdv
    exact absurd ⟨a, ha⟩ hnv
  · exact hc
  · obtain ⟨v, hv, hdv, hnv⟩ := exists_top_class hsq hdeg' hD hpos
      (b := b) (by rwa [hset, zero_add]) hdb hnb
    exact absurd (hle c hc v (by simpa using (hpiece 0 v).1 hv) hdv) hnv

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- Transposing a presentation of a knot keeps the tilde complex up to equivalence. -/
theorem equivalent_tildeComplex_transpose {m : ℕ} {G : _root_.Grid.Diagram (m + 1)}
    (hG : G.Presents K) : (tildeComplex G).Equivalent (tildeComplex G.transpose) := by
  obtain ⟨C₀, h₀⟩ := exists_isHatKnotComplex hG
  exact (tildeComplex_equivalent_tensor_wPower (i := 0) hG.comp_eq (h₀.2 _ G hG 0)).trans
    (tildeComplex_equivalent_tensor_wPower (i := 0) (presents_transpose hG).comp_eq
      (h₀.reverse.2 _ G.transpose (presents_transpose hG) 0)).symm

end FurtherProofs.RationalSurgery.FloerAnalysis.Grid
