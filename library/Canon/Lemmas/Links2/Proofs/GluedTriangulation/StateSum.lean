/-
Colourings, face weights and Turaev–Viro state sums of the two notions of a triangulation agree.
-/
import Canon.Lemmas.Links2.Proofs.GluedTriangulation.Sides
import Canon.Other.Proofs.Lemmas.QuantumInvariant.TuraevViro.Weights
import Canon.TuraevViro.FaceWeight
import Canon.TuraevViro.Invariant

/-!
# Turaev–Viro state sums

An official triangulation `T : TuraevViro.GluedTetrahedra M` gives a triangulation
`Canon.GluedTriangulation M`, and each of these arises so (`surjective_toOtherTriangulation`).  The
edges and the faces of the two correspond.  Through these bijections the admissible colourings, the
two weights of a face and the state sum of `T` at `A` are those of the other triangulation at `A²`.
The admissible colourings and the state sums agree from level `2` on; the source has levels at
least `3`.

## Main results

* `Published2.Links.GluedTriangulation.faceWeight_eq`, `trihedralFaceWeight_eq`: the two weights of
  a face.
* `Published2.Links.GluedTriangulation.admissibleColourings_iff`: the admissible colourings.
* `Published2.Links.GluedTriangulation.invariant_eq`, `invariant_of_lt_two`: the state sum.
-/

noncomputable section

open TuraevViro

namespace Published2.Links.GluedTriangulation

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)
  (hM : Canon.IsTopologicalManifoldWithBoundary 3 M) {K : Type*} [Field K]

/-- The face symbol is the triangle weight, at the square of the Kauffman variable and with the
colours in the reverse order. -/
theorem faceSymbol_eq (A : Kˣ) (i j k : ℕ) :
    faceSymbol A i j k = Canon.triangleWeight (A ^ 2) k j i := by
  simp only [faceSymbol, Canon.triangleWeight, qFactorial_eq_other]
  rw [show k + j + i = i + j + k by omega, show k + j - i = j + k - i by omega,
    show j + i - k = i + j - k by omega, show i + k - j = k + i - j by omega]
  ring

/-- **The weight of a face in the `6j`-symbol form** of the official triangulation `T` at `A` is
that of the triangulation `Canon.GluedTriangulation M` of `T` at `A²`, for every colouring of the
edges. -/
theorem faceWeight_eq (A : Kˣ) (c : T.toOtherGluing.Edge → ℕ) (f : T.Face) :
    GluedTetrahedra.faceWeight T A (c ∘ T.otherEdgeEquiv) f =
      Canon.GluedTriangulation.sixJFaceWeight (T.toOtherTriangulation hM) (A ^ 2) c
        (T.otherFaceEquiv f) := by
  simp only [GluedTetrahedra.faceWeight, GluedTetrahedra.sideColours,
    GluedTetrahedra.colour_comp_otherEdgeEquiv, faceSymbol_eq]
  rfl

/-- **The trihedral weight of a face** of the official triangulation `T` at `A` is that of the
triangulation `Canon.GluedTriangulation M` of `T` at `A²`, for every colouring of the edges. -/
theorem trihedralFaceWeight_eq (A : Kˣ) (c : T.toOtherGluing.Edge → ℕ) (f : T.Face) :
    GluedTetrahedra.trihedralFaceWeight T A (c ∘ T.otherEdgeEquiv) f =
      Canon.GluedTriangulation.thetaWeight (T.toOtherTriangulation hM) (A ^ 2) c
        (T.otherFaceEquiv f) := by
  simp only [GluedTetrahedra.trihedralFaceWeight, GluedTetrahedra.sideColours,
    GluedTetrahedra.colour_comp_otherEdgeEquiv, theta_eq_other]
  rfl

/-- Below level `2` a triangulation of a nonempty space has no official admissible colouring. -/
theorem admissibleColourings_eq_empty [Nonempty M] {r : ℕ} (hr : r < 2) :
    T.admissibleColourings r = ∅ := by
  obtain ⟨p, -⟩ := Quot.exists_rep (T.homeo.symm (Classical.arbitrary M))
  refine Finset.eq_empty_of_forall_notMem fun c hc => ?_
  have h := ((Finset.mem_filter.1 hc).2 (p.1, 0)).1
  omega

/-- Below level `2` the colouring by `0` is the only one admissible for
`Canon.GluedTriangulation M`. -/
theorem admissibleColorings_eq_singleton (G : Canon.GluedTriangulation M) {r : ℕ} (hr : r < 2) :
    G.admissibleColorings r = {0} := by
  have h : r - 2 = 1 - 2 := by omega
  have h' : G.IsAdmissibleColoring r = G.IsAdmissibleColoring 1 := by
    unfold Canon.GluedTriangulation.IsAdmissibleColoring Canon.IsAdmissibleSextuple
      Canon.IsAdmissibleTriple
    rw [h]
  rw [← G.admissibleColorings_one.1, Canon.GluedTriangulation.admissibleColorings,
    Canon.GluedTriangulation.admissibleColorings, h, h']

/-- **The admissible colourings at the level `r`** of the official triangulation `T` are those of
the triangulation `Canon.GluedTriangulation M` of `T`, for exactly the levels from `2` on. -/
theorem admissibleColourings_iff [Nonempty M] (r : ℕ) :
    (∀ c : T.toOtherGluing.Edge → ℕ,
      c ∘ T.otherEdgeEquiv ∈ GluedTetrahedra.admissibleColourings T r ↔
        c ∈ Canon.GluedTriangulation.admissibleColorings (T.toOtherTriangulation hM) r) ↔
      2 ≤ r := by
  refine ⟨fun h => ?_, fun hr => T.mem_admissibleColourings_iff_other hM hr⟩
  by_contra hr
  have h0 := (h 0).2 (by
    rw [admissibleColorings_eq_singleton _ (not_le.1 hr)]
    exact Finset.mem_singleton_self _)
  rw [admissibleColourings_eq_empty T (not_le.1 hr)] at h0
  exact Finset.notMem_empty _ h0

/-- **The Turaev–Viro state sum** of the official triangulation `T` at `A` is that of the
triangulation `Canon.GluedTriangulation M` of `T` at `A²`, at the levels from `2` on. -/
theorem invariant_eq {r : ℕ} (hr : 2 ≤ r) (A : ℂˣ) :
    GluedTetrahedra.invariant T r A =
      Canon.GluedTriangulation.turaevViroSum (T.toOtherTriangulation hM) r (A ^ 2) := by
  unfold GluedTetrahedra.invariant Canon.GluedTriangulation.turaevViroSum
  congr 1
  · rw [Canon.GluedTriangulation.numInteriorVertices, ← Nat.card_congr T.otherVertexEquiv, pow_mul]
    congr 1
    rw [Canon.turaevViroEta, div_pow, mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
      Real.sq_sqrt (by positivity)]
    simp
  · refine Finset.sum_nbij' (fun c => c ∘ T.otherEdgeEquiv.symm) (fun c => c ∘ T.otherEdgeEquiv)
      ?_ ?_ (fun c _ => by funext e; simp) (fun c _ => by funext e; simp) fun c hc => ?_
    · intro c hc
      refine (T.mem_admissibleColourings_iff_other hM hr _).1 ?_
      simpa [Function.comp_assoc] using hc
    · exact fun c hc => (T.mem_admissibleColourings_iff_other hM hr c).2 hc
    · rw [← T.kauffmanLinsWeight_eq_other hM, Function.comp_assoc, Equiv.symm_comp_self,
        Function.comp_id]
      rfl

/-- Below level `2`, on a nonempty space, the official state sum is `0`, and that of
`Canon.GluedTriangulation M` is the power of its normalising constant. -/
theorem invariant_of_lt_two [Nonempty M] {r : ℕ} (hr : r < 2) (A : ℂˣ) :
    GluedTetrahedra.invariant T r A = 0 ∧
      Canon.GluedTriangulation.turaevViroSum (T.toOtherTriangulation hM) r (A ^ 2) =
        Canon.turaevViroEta r (A ^ 2) ^
          (2 * (T.toOtherTriangulation hM).numInteriorVertices) := by
  constructor
  · rw [GluedTetrahedra.invariant, admissibleColourings_eq_empty T hr, Finset.sum_empty, mul_zero]
  · rw [Canon.GluedTriangulation.turaevViroSum, admissibleColorings_eq_singleton _ hr,
      Finset.sum_singleton, Canon.GluedTriangulation.spinNetworkTerm,
      Finset.prod_eq_one fun e _ => Canon.colorWeight_zero _,
      Finset.prod_eq_one fun t _ => Canon.tetrahedralCoefficient_zero _,
      Finset.prod_eq_one fun F _ => ?_]
    · simp
    · induction F using Quot.ind with
      | mk f => exact Canon.thetaCoefficient_zero _

end Published2.Links.GluedTriangulation

end
