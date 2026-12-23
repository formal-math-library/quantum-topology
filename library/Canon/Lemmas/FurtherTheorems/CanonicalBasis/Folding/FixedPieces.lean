import Canon.Lemmas.FurtherTheorems.CanonicalBasis.Folding.Classes
import Canon.Lemmas.QuantumGroup.WeightForm

/-!
# Pieces fixed by the rotation

An indecomposable piece of an unfolded datum is fixed by the rotation if its element of the
canonical basis has the same pairings with a word and the rotated word.

* `FurtherTheorems.CanonicalBasis.fixes_of_form_eq`.
-/

namespace QuantumGroup.PositivityRoute

variable {O A : Type} [Ring A] [Algebra ℝ A] {H : GradedHoms O A}

/-- Isomorphic pieces have homomorphisms of the same dimensions. -/
theorem Piece.finrank_homs_eq {P P' : Piece H} (Q : Piece H) {a b : A} (ha : a ∈ P'.homs P 0)
    (hb : b ∈ P.homs P' 0) (hab : a * b = P.idem) (hba : b * a = P'.idem) (n : ℤ) :
    Module.finrank ℝ (P.homs Q n) = Module.finrank ℝ (P'.homs Q n) :=
  (LinearEquiv.ofLinearMap (precomp Q ha (zero_add n)) (precomp Q hb (zero_add n))
    (LinearMap.ext fun f => Subtype.ext ((mul_assoc _ _ _).trans
      ((congrArg _ hba).trans f.2.2.2)))
    (LinearMap.ext fun f => Subtype.ext ((mul_assoc _ _ _).trans
      ((congrArg _ hab).trans f.2.2.2)))).finrank_eq

/-- The automorphism keeps the dimensions of the homomorphisms. -/
theorem Twist.finrank_homs (τ : Twist H) (P Q : Piece H) (n : ℤ) :
    Module.finrank ℝ ((τ.piece P).homs (τ.piece Q) n) = Module.finrank ℝ (P.homs Q n) := by
  have h : (P.homs Q n).map (τ.map.toLinearEquiv : A →ₗ[ℝ] A) = (τ.piece P).homs (τ.piece Q) n := by
    ext f
    refine ⟨?_, fun hf => ⟨τ.map.symm f, τ.mem_homs_of_map_mem ?_, τ.map.apply_symm_apply f⟩⟩
    · rintro ⟨g, hg, rfl⟩
      exact τ.map_mem_homs hg
    · rwa [τ.map.apply_symm_apply]
  rw [← h]
  exact LinearEquiv.finrank_map_eq _ _

end QuantumGroup.PositivityRoute

namespace FurtherTheorems.CanonicalBasis

open QuantumGroup LusztigAlgebraB QuantumGroup.PositivityRoute
open scoped RatFunc

/-- An element of a weight space is determined by its pairings with the words of this weight. -/
theorem eq_of_form_word_eq {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {ν : I → ℕ}
    {x y : LusztigAlgebraB C} (hx : x ∈ weightSpace C (Finsupp.equivFunOnFinite.symm ν))
    (hy : y ∈ weightSpace C (Finsupp.equivFunOnFinite.symm ν))
    (h : ∀ w : List I, (∀ i, w.count i = ν i) →
      form C x (mk C (LusztigFree.word w)) = form C y (mk C (LusztigFree.word w))) : x = y := by
  refine sub_eq_zero.1 (eq_zero_of_form_eq_zero_of_mem_weightSpace C (sub_mem hx hy) fun z hz => ?_)
  have h1 : weightSpace C (Finsupp.equivFunOnFinite.symm ν) ≤ LinearMap.ker (form C (x - y)) :=
    Submodule.span_le.2 (by
      rintro _ ⟨w, hw, rfl⟩
      rw [weight_eq_count] at hw
      change form C (x - y) _ = 0
      rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
      exact h w (congrFun (Finsupp.equivFunOnFinite.symm.injective hw)))
  exact h1 hz

variable {I : Type} [LinearOrder I] [Fintype I] (C : CartanDatum I) {ν : I → ℕ} {J : Type}
  {P : J → Piece (foldHoms C ν)} (hP : IsBasicFamily fun j => (P j).toSummand)
  (hdec : ∀ Q : Piece (foldHoms C ν),
    Nonempty (Decomposition (fun j => (P j).toSummand) Q.toSummand))
  {b : J → canonicalBasis (unfold C)}
  (hw : ∀ j, (b j : LusztigAlgebraB (unfold C)) ∈
    weightSpace (unfold C) (Finsupp.equivFunOnFinite.symm (foldWeight C ν)))
  (hb : open Classical in ∀ (u : Word (foldWeight C ν)) (d : Decomposition
      (fun j => (P j).toSummand)
        ((operatorLaws (unfold C) (pairing_unfold_self C)).wordPiece u).toSummand) (j : J),
        (basis (unfold C)).coord (b j) (mk (unfold C) (LusztigFree.word u.1)) =
          ∑ k with d.index k = j, (RatFunc.X : RatFunc ℚ) ^ d.shift k)

include hP hdec hw hb

/-- **A piece is fixed by the rotation** if the pairings of its element of the canonical basis with
the words do not change under the rotation. -/
theorem fixes_of_form_eq (hbinj : Function.Injective b)
    (hhom : ∀ (j : J) (u : Word (foldWeight C ν)) (n : ℤ), (Module.finrank ℝ ((P j).homs
      ((operatorLaws (unfold C) (pairing_unfold_self C)).wordPiece u) n) : ℚ) =
        (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)
          (form (unfold C) (b j) (mk (unfold C) (LusztigFree.word u.1)))).coeff n) {j : J}
    (h : ∀ u : List (FoldVertex C), (∀ x, u.count x = foldWeight C ν x) →
      form (unfold C) (b j) (mk (unfold C) (LusztigFree.word (u.map (rotation C)))) =
        form (unfold C) (b j) (mk (unfold C) (LusztigFree.word u))) :
    (wordTwist C ν).Fixes (P j) := by
  obtain ⟨j', a, ha, a', ha', haa', haa⟩ := exists_iso_piece C hP hdec hw hb j
  have h1 : ∀ u : Word (foldWeight C ν),
      form (unfold C) (b j') (mk (unfold C) (LusztigFree.word (u.1.map (rotation C)))) =
        form (unfold C) (b j) (mk (unfold C) (LusztigFree.word (u.1.map (rotation C)))) := by
    intro u
    refine (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)).injective
      (HahnSeries.ext (funext fun n => ?_))
    have h2 := Piece.finrank_homs_eq ((wordTwist C ν).piece
      ((operatorLaws (unfold C) (pairing_unfold_self C)).wordPiece u)) ha ha' haa' haa n
    rw [Twist.finrank_homs, show (wordTwist C ν).piece ((operatorLaws (unfold C)
      (pairing_unfold_self C)).wordPiece u) =
        (operatorLaws (unfold C) (pairing_unfold_self C)).wordPiece (rotateWord C u) from
          Piece.ext' rfl rfl (map_one _)] at h2
    rw [h u.1 u.2, ← hhom j u, h2]
    exact (hhom j' (rotateWord C u) n).symm
  obtain rfl : j' = j := hbinj (Subtype.ext (eq_of_form_word_eq (hw j') (hw j) fun w hw' => by
    have h2 := h1 ⟨w.map (rotation C).symm, fun x => by
      rw [← (rotation C).symm_apply_apply x, List.count_map_of_injective _ _
        (rotation C).symm.injective, hw']
      rfl⟩
    simpa using h2))
  exact ⟨a, ha, fun h0 => hP.piece_idem_ne_zero j' (by rw [← haa, h0, mul_zero])⟩

end FurtherTheorems.CanonicalBasis
