/-
Lemmas only: the Euler characteristic of the hat knot Floer homology of a link.
-/
import Canon.Lemmas.FurtherNotions.LinkKnotFloer.Proofs.LinkReference
import Canon.Lemmas.FurtherNotions.LinkKnotFloer.Proofs.ReadOnKnot
import Canon.Lemmas.FurtherNotions.LinkKnotFloer.SymmetricMultiple

/-!
# The Euler characteristic of the homology of a link

The hat knot Floer homology of a link with `m + 1` components is that of the knot `κ(L)`, with the
Maslov grading moved by `m / 2`.  So it is finitely generated, and its Euler characteristic is known
once the signed count of the generators of one diagram with tubes is known.

## Main results

* `FurtherNotions.LinkKnotFloer.gradedEulerChar_of_isLinkHatHomology`.
-/

open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.Link Module FurtherNotions.KnotFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.LinkKnotFloer

/-- The Euler characteristic after a shift of the first grading. -/
theorem gradedEulerChar_sub {R : Type*} [CommRing R] (H : ℤ → ℤ → ModuleCat R) (m : ℤ) :
    gradedEulerChar R (fun e i => H (e - m) i) =
      (m.negOnePow : ℤ) • gradedEulerChar R fun e i => H e i := by
  rw [gradedEulerChar, gradedEulerChar, smul_finsum,
    ← finsum_comp_equiv (Equiv.prodCongr (Equiv.addRight m) (Equiv.refl ℤ))]
  refine finsum_congr fun p => ?_
  change AddMonoidAlgebra.single p.2 ((((p.1 + m).negOnePow : ℤˣ) : ℤ) *
    (finrank R (H (p.1 + m - m) p.2) : ℤ)) = _
  rw [add_sub_cancel_right, AddMonoidAlgebra.smul_single, smul_eq_mul, add_comm, Int.negOnePow_add,
    Units.val_mul, mul_assoc]

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)}
  {P : LinkPointed (m + 1)} {χ : LaurentPolynomial ℤ} {ε : ℤˣ}

/-- **The Euler characteristic of the homology of a link.**  Let the diagram `P` of the link be such
that its Euler sum, with tubes, is `(-1) ^ m * χ`, where `χ` is symmetric up to sign.  Then `χ` is
the Euler characteristic of the hat knot Floer homology of the link. -/
theorem gradedEulerChar_of_isLinkHatHomology
    (hP : P.IsDiagramOfLink (Manifold.sphereOrientation 3) L id) (hA : P.D.IsAdmissible)
    (hχ : LaurentPolynomial.invert χ = (ε : ℤ) • χ)
    (htube : ∀ (E : PointedDiagram) (y : Set E.Surface), E.k = 1 →
      IsTubedChain ⟨P.D, range P.z⟩ ⟨E, y⟩ → HasEulerSum E y (((m : ℤ).negOnePow : ℤ) • χ))
    {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] {H : ℚ → ℤ → ModuleCat.{0} R}
    (hH : IsLinkHatHomology R L H) :
    (∀ d i, Module.Finite R (H d i)) ∧ {q : ℚ × ℤ | Nontrivial (H q.1 q.2)}.Finite ∧
      gradedEulerChar R (fun e i : ℤ => H ((e : ℚ) - (m : ℚ) / 2) i) = χ := by
  obtain ⟨⟨Y, _, _, _, _, o, K, hK, hread⟩, hzero⟩ := hH
  obtain ⟨hc, hconn, E, p, hk, hE, href, hp⟩ := exists_isReference_of_isKnotification hP hA hK
  obtain ⟨hfin, hfin', ⟨k, hk⟩, hinv⟩ :=
    gradedEulerChar_of_isReadOn href hk hp (htube E {p} hk hE) hread
  have hsub : ∀ d i, Nontrivial (H d i) → ∃ e : ℤ, d = e + m / 2 := fun d i hd => by
    by_contra! hno
    exact not_subsingleton (H d i) (hzero d i hno)
  refine ⟨fun d i => ?_,
    (hfin'.image fun q : ℤ × ℤ => ((q.1 : ℚ) + m / 2, q.2)).subset fun q hq => ?_, ?_⟩
  · rcases subsingleton_or_nontrivial (H d i) with hs | hs
    · infer_instance
    · obtain ⟨e, rfl⟩ := hsub d i hs
      exact hfin e i
  · obtain ⟨e, he⟩ := hsub q.1 q.2 hq
    exact ⟨(e, q.2), by simpa [he] using hq, Prod.ext he.symm rfl⟩
  · have hshift : (fun e i : ℤ => H ((e : ℚ) - (m : ℚ) / 2) i) =
        fun e i : ℤ => H (((e - m : ℤ) : ℚ) + (m : ℚ) / 2) i := by
      funext e i
      congr 1
      push_cast
      ring
    refine (congrArg (fun F : ℤ → ℤ → ModuleCat R => gradedEulerChar R fun e i => F e i)
      hshift).trans ?_
    rw [gradedEulerChar_sub fun e i => H ((e : ℚ) + (m : ℚ) / 2) i]
    refine eq_of_eq_T_mul (k := k) ?_ ((map_zsmul _ _ _).trans (by rw [hinv])) hχ
    rw [hk, mul_smul_comm, smul_smul, Int.units_coe_mul_self, one_smul]

end FurtherNotions.LinkKnotFloer

end
