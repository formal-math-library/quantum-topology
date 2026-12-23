import Canon.Other.Proofs.Lemmas.Combinatorics.Farey.Circle
import Canon.Published2.Farey.Edge

/-!
# The triangles of the Farey tessellation

The proofs write a cusp as a primitive integral vector, `Canon.FareyCusp`, and name the triangles of
the Farey tessellation by the words of a free product of groups of orders two and three.  Officially
the cusps are the rational numbers with a point at infinity, and the triangles are named by
matrices. The cusps, their cyclic order, the edges and the triangles with their numbered vertices
agree.

## Main definitions

* `Published2.Links.Farey.cuspEquiv`: the bijection between the two kinds of cusps.

## Main statements

* `Published2.Links.Farey.isEdge_cuspEquiv`: the edges agree.
* `Published2.Links.Farey.cuspEquiv_corner`, `Published2.Links.Farey.existsUnique_corner`: the
  triangles of words are those of matrices.
-/

namespace Published2.Links.Farey

open FareySet.Modular Published2.Farey
open scoped MatrixGroups

/-- The homogeneous coordinates of the cusp of a primitive vector. -/
theorem vec_ofVec_num_den (a : Canon.FareyCusp) : vec (ofVec (a.num, a.den)) = (a.num, a.den) := by
  rcases a.normal with hd | ⟨hd, hn⟩
  · have hc : Nat.Coprime a.num.natAbs a.den.natAbs := Int.isCoprime_iff_gcd_eq_one.1 a.coprime
    rw [ofVec_of_ne_zero hd.ne', vec_ofRat]
    exact Prod.ext (Rat.num_div_eq_of_coprime hd hc) (Rat.den_div_eq_of_coprime hd hc)
  · rw [hd, hn, ofVec_of_eq_zero rfl, vec_infty]

/-- The primitive vectors of the proofs are the rational numbers with a point at infinity. -/
def cuspEquiv : Canon.FareyCusp ≃ Cusp where
  toFun a := ofVec (a.num, a.den)
  invFun x := ⟨(vec x).1, (vec x).2, isCoprime_vec x, by
    induction x using cusp_cases with
    | hp => exact Or.inr ⟨rfl, rfl⟩
    | hv r => exact Or.inl (by simpa [vec_ofRat] using r.den_pos)⟩
  left_inv a := by
    ext
    · exact congrArg Prod.fst (vec_ofVec_num_den a)
    · exact congrArg Prod.snd (vec_ofVec_num_den a)
  right_inv x := ofVec_vec x

/-- The modular group acts on the two kinds of cusps in the same way. -/
theorem cuspEquiv_smul (g : SL(2, ℤ)) (a : Canon.FareyCusp) :
    cuspEquiv (g • a) = g • cuspEquiv a := by
  obtain ⟨e, he, hn, hd⟩ := Canon.FareyCusp.exists_smul g a
  have h0 : (a.num, a.den) ≠ 0 := vec_ofVec_num_den a ▸ vec_ne_zero _
  change ofVec ((g • a).num, (g • a).den) = g • ofVec (a.num, a.den)
  rw [smul_ofVec g h0, hn, hd]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one he with rfl | rfl
  · simp only [one_mul]
    rfl
  · rw [← ofVec_neg]
    simp only [Prod.neg_mk, neg_one_mul, neg_neg]
    rfl

/-- The two cyclic orders agree. -/
theorem sbtw_cuspEquiv (a b c : Canon.FareyCusp) :
    sbtw (cuspEquiv a) (cuspEquiv b) (cuspEquiv c) ↔ sbtw a b c := by
  have h0 : ∀ a : Canon.FareyCusp, (a.num, a.den) ≠ 0 := fun a =>
    vec_ofVec_num_den a ▸ vec_ne_zero _
  exact sbtw_ofVec_iff (h0 a) (h0 b) (h0 c)

/-- The edges agree. -/
theorem isEdge_cuspEquiv (a b : Canon.FareyCusp) :
    IsEdge (cuspEquiv a) (cuspEquiv b) ↔ Canon.FareyCusp.IsEdge a b := by
  change |det (vec (ofVec (a.num, a.den))) (vec (ofVec (b.num, b.den)))| = 1 ↔ _
  rw [vec_ofVec_num_den, vec_ofVec_num_den, abs_eq zero_le_one]
  rfl

/-- If a word acts on the cusps as a matrix does, then the corners of the triangle of the word are
the vertices of the triangle of the matrix, in the same order. -/
theorem cuspEquiv_corner {w : Canon.ModularWord} {g : SL(2, ℤ)}
    (h : ∀ a : Canon.FareyCusp, w • a = g • a) (k : Fin 3) :
    cuspEquiv (w.corner k) = triangleVertex g k := by
  obtain ⟨h0, h1, h2⟩ := Canon.ModularWord.corner_eq w
  have e : ∀ n : ℤ, cuspEquiv (Canon.FareyCusp.ofInt n) = ofRat n := fun n => by
    change ofVec (n, 1) = _
    rw [ofVec_of_ne_zero one_ne_zero]
    simp
  rw [triangleVertex]
  fin_cases k
  · exact (congrArg cuspEquiv (h0.trans (h _))).trans (cuspEquiv_smul _ _)
  · exact ((congrArg cuspEquiv (h1.trans (h _))).trans (cuspEquiv_smul _ _)).trans
      (congrArg _ (e 0))
  · exact ((congrArg cuspEquiv (h2.trans (h _))).trans (cuspEquiv_smul _ _)).trans
      (congrArg _ (by simpa using e 1))

/-- The triangles of words are those of matrices: each matrix has the triangle of exactly one word,
and each word has the triangle of a matrix. -/
theorem existsUnique_corner :
    (∀ g : SL(2, ℤ), ∃! w : Canon.ModularWord, ∀ k, cuspEquiv (w.corner k) = triangleVertex g k) ∧
      ∀ w : Canon.ModularWord, ∃ g : SL(2, ℤ), ∀ k,
        cuspEquiv (w.corner k) = triangleVertex g k := by
  refine ⟨fun g => ?_, fun w => ?_⟩
  · obtain ⟨w, hw⟩ := Canon.ModularWord.exists_word g
    refine ⟨w, cuspEquiv_corner hw, fun v hv => ?_⟩
    have h : ∀ k, v.corner k = w.corner k := fun k =>
      cuspEquiv.injective ((hv k).trans (cuspEquiv_corner hw k).symm)
    obtain ⟨v0, v1, -⟩ := Canon.ModularWord.corner_eq v
    obtain ⟨w0, w1, -⟩ := Canon.ModularWord.corner_eq w
    exact Canon.ModularWord.eq_of_smul_eq (v0 ▸ w0 ▸ h 0) (v1 ▸ w1 ▸ h 1)
  · obtain ⟨g, hg⟩ := Canon.ModularWord.exists_matrix w
    exact ⟨g, cuspEquiv_corner hg⟩

end Published2.Links.Farey
