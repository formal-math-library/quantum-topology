import Canon.Lemmas.FurtherTheorems.CanonicalBasis.Folding.Expansion
import Canon.Lemmas.FurtherTheorems.CanonicalBasis.Folding.WordTwist
import Canon.Lemmas.QuantumGroup.Positivity.Objects.CentredOfSymmetric

/-!
# Indecomposable pieces and the canonical basis

For a symmetric datum the indecomposable pieces of a weight are the elements of the canonical basis
of this weight, and the terms of a word are counted by its coefficients. Hence the rotation permutes
the indecomposable pieces of an unfolded datum without shifts, and the elements of fixed pieces are
fixed.

* `FurtherTheorems.CanonicalBasis.exists_basicFamily_canonicalBasis`: the pieces of a weight.
* `FurtherTheorems.CanonicalBasis.exists_iso_piece`: the rotation of the pieces.
* `FurtherTheorems.CanonicalBasis.isFixed_of_fixes`: the fixed pieces.
-/

namespace QuantumGroup.PositivityRoute

universe u v

variable {I : Type u} {C : CartanDatum I} {P : Type v} (D : SummandData C P)

/-- The basis of the summands is the canonical basis. -/
theorem SummandData.range_basis : Set.range D.basis = LusztigAlgebraB.canonicalBasis C := by
  refine LusztigAlgebraB.eq_canonicalBasis_of_positive D.isCanonicalBasisUpToSign_range_basis
    (D.mem_range_basis (one_mem _) (map_one _) (by
      rw [LusztigAlgebraB.form_one_one]
      exact isOnePlusExpansion_one) D.toVector_one_apply_mem)
    (fun i n => D.mem_range_basis (LusztigAlgebraB.dividedPower_theta_mem_integralForm C _ i n)
      (LusztigAlgebraB.bar_dividedPower_theta C i n)
      (LusztigAlgebraB.isOnePlusExpansion_form_dividedPower_theta C i n)
      (D.toVector_dividedPower_apply_mem i n)) ?_
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  obtain ⟨c, ⟨h1, -⟩, h2⟩ := exists_unique_combination D.basis
    (Equiv.ofInjective D.basis D.basis.injective) (fun x => (x : LusztigAlgebraB C)) (fun _ => rfl)
    natLaurent (D.basis a * D.basis b) fun c => by
      rw [D.basis_repr_apply, D.toVector_mul, D.toVector_basis, D.toVector_basis,
        bilinExtend_single, one_mul, one_smul]
      exact D.product_mem a b c
  exact ⟨c, h1, h2⟩

/-- The homomorphisms between two pieces are those between them as summands. -/
theorem Piece.finrank_homs {O A : Type} [Ring A] [Algebra ℝ A] {H : GradedHoms O A} (P Q : Piece H)
    (N : ℤ) :
    Module.finrank ℝ (P.homs Q N) = Module.finrank ℝ (P.toSummand.corner Q.toSummand N) :=
  LinearEquiv.finrank_eq
    { toFun f := ⟨Piece.toMatrix f.1, Piece.toMatrix_mem_corner_iff.2 f.2⟩
      invFun f := ⟨f.1 () (), Piece.mem_corner_iff.1 f.2⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv _ := rfl
      right_inv _ := rfl }

section Twist

variable {O A J : Type} [Ring A] [Algebra ℝ A] {H : GradedHoms O A} {P : J → Piece H}
  (hP : IsBasicFamily fun j => (P j).toSummand) (τ : Twist H)
  (hdec : ∀ Q : Piece H, Nonempty (Decomposition (fun j => (P j).toSummand) Q.toSummand))

include hP hdec

/-- The image of an indecomposable piece is a shifted indecomposable piece. -/
theorem IsBasicFamily.exists_iso_shift (j : J) :
    ∃ (j' : J) (m : ℤ), ∃ a ∈ (P j').homs (τ.piece (P j)) m,
      ∃ b ∈ (τ.piece (P j)).homs (P j') (-m), a * b = τ.map (P j).idem ∧ b * a = (P j').idem := by
  obtain ⟨d⟩ := hdec (τ.piece (P j))
  obtain ⟨k, hk⟩ : ∃ k, d.inclHom k * d.projHom k ≠ 0 := by
    by_contra! h
    refine hP.piece_idem_ne_zero j (τ.map.injective ?_)
    rw [map_zero]
    exact d.sum_inclHom_mul_projHom.symm.trans (Finset.sum_eq_zero fun k _ => h k)
  refine ⟨d.index k, d.shift k, d.inclHom k, d.inclHom_mem k, d.projHom k, d.projHom_mem k, ?_,
    d.projHom_mul_inclHom_self k⟩
  obtain ⟨f, hf⟩ := τ.map.surjective (d.inclHom k * d.projHom k)
  have h1 : f ∈ (P j).homs (P j) 0 := τ.mem_homs_of_map_mem
    (hf ▸ Piece.mul_mem_homs (d.projHom_mem k) (d.inclHom_mem k) (neg_add_cancel _))
  have h2 : f * f = f := τ.map.injective (by
    rw [map_mul, hf, mul_assoc, ← mul_assoc (d.projHom k), d.projHom_mul_inclHom_self,
      (d.projHom_mem k).2.1])
  obtain ⟨g, -, hg⟩ := hP.exists_left_inverse j (Piece.toMatrix f)
    (Piece.toMatrix_mem_corner_iff.2 h1) fun h => hk (by
      rw [← hf, show f = 0 from congrFun (congrFun h ()) (), map_zero])
  have h3 : g () () * f = (P j).idem :=
    (Piece.mul_apply _ _).symm.trans (congrFun (congrFun hg ()) ())
  rw [← hf, ← h1.2.1, ← h3, mul_assoc, h2]

/-- **An automorphism permutes the indecomposable pieces**, up to shifts, and multiplies their
multiplicities by the shifts. -/
theorem IsBasicFamily.exists_permutation :
    ∃ (π : J → J) (m : J → ℤ),
      (∀ j, ∃ a ∈ (P (π j)).homs (τ.piece (P j)) (m j),
        ∃ b ∈ (τ.piece (P j)).homs (P (π j)) (-m j),
          a * b = τ.map (P j).idem ∧ b * a = (P (π j)).idem) ∧
      ∀ (Q : Piece H) (d : Decomposition (fun j => (P j).toSummand) Q.toSummand),
        ∃ d' : Decomposition (fun j => (P j).toSummand) (τ.piece Q).toSummand, ∀ j,
          open Classical in ∑ k with d'.index k = π j, (RatFunc.X : RatFunc ℚ) ^ d'.shift k =
            RatFunc.X ^ m j * ∑ k with d.index k = j, RatFunc.X ^ d.shift k := by
  classical
  choose π m a ha b hb hab hba using hP.exists_iso_shift τ hdec
  have hπ : Function.Injective π := fun i j h => by
    have key : ∀ {i j}, π i = π j → a j * b i ∈ (τ.piece (P i)).homs (τ.piece (P j)) (m j - m i) ∧
        a j * b i ≠ 0 := fun {i j} h => by
      refine ⟨Piece.mul_mem_homs (h ▸ hb i) (ha j) (by ring), fun h0 => ?_⟩
      refine hP.piece_idem_ne_zero i (τ.map.injective ?_)
      have h1 : a i * b j * (a j * b i) = τ.map (P i).idem := by
        rw [mul_assoc, ← mul_assoc (b j), hba, ← h, (hb i).2.1, hab]
      rw [← h1, h0, mul_zero, map_zero]
    have key' : ∀ {i j}, π i = π j → ∃ f ∈ (P i).homs (P j) (m j - m i), f ≠ 0 := fun {i j} h => by
      obtain ⟨f, hf⟩ := τ.map.surjective (a j * b i)
      exact ⟨f, τ.mem_homs_of_map_mem (hf ▸ (key h).1), fun h0 => (key h).2 (by
        rw [← hf, h0, map_zero])⟩
    obtain ⟨f, hf, h0⟩ := key' h
    obtain ⟨g, hg, h0'⟩ := key' h.symm
    rcases lt_trichotomy (m j - m i) 0 with h1 | h1 | h1
    · exact absurd (hP.eq_zero_of_mem_homs h1 hf) h0
    · exact hP.eq_of_mem_homs (Piece.mem_homs_of_eq hf h1) h0
    · exact absurd (hP.eq_zero_of_mem_homs (by omega) hg) h0'
  refine ⟨π, m, fun j => ⟨a j, ha j, b j, hb j, hab j, hba j⟩, fun Q d => ⟨{
    Index := d.Index
    index := fun k => π (d.index k)
    shift := fun k => m (d.index k) + d.shift k
    incl := fun k => Piece.toMatrix (τ.map (d.inclHom k) * a (d.index k))
    proj := fun k => Piece.toMatrix (b (d.index k) * τ.map (d.projHom k))
    incl_mem := fun k => Piece.toMatrix_mem_corner_iff.2
      (Piece.mul_mem_homs (ha _) (τ.map_mem_homs (d.inclHom_mem k)) rfl)
    proj_mem := fun k => Piece.toMatrix_mem_corner_iff.2
      (Piece.mul_mem_homs (τ.map_mem_homs (d.projHom_mem k)) (hb _) (by ring))
    proj_mul_incl_self := fun k => ?_
    proj_mul_incl := fun k l h => ?_
    sum_incl_mul_proj := ?_ }, fun j => ?_⟩⟩
  · rw [Piece.toMatrix_mul, mul_assoc, ← mul_assoc (τ.map _), ← map_mul, d.projHom_mul_inclHom_self,
      (ha _).2.1, hba]
  · rw [Piece.toMatrix_mul, mul_assoc, ← mul_assoc (τ.map _), ← map_mul, d.projHom_mul_inclHom h,
      map_zero, zero_mul, mul_zero]
    rfl
  · refine Matrix.ext fun _ _ => ?_
    rw [Matrix.sum_apply]
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_)
      ((map_sum τ.map _ _).symm.trans (congrArg τ.map d.sum_inclHom_mul_projHom))
    rw [Piece.toMatrix_mul, mul_assoc, ← mul_assoc (a _), hab, ← mul_assoc, ← map_mul, ← map_mul,
      (d.inclHom_mem k).2.2]
    rfl
  · rw [Finset.mul_sum]
    refine Finset.sum_congr (Finset.filter_congr fun k _ => hπ.eq_iff) fun k hk => ?_
    rw [← zpow_add₀ RatFunc.X_ne_zero, ← (Finset.mem_filter.1 hk).2]

end Twist

end QuantumGroup.PositivityRoute

namespace FurtherTheorems.CanonicalBasis

open QuantumGroup QuantumGroup.PositivityRoute LusztigAlgebraB
open scoped RatFunc

/-- The coefficients of the words in the canonical basis do not change under `q ↦ q⁻¹`. -/
theorem ratFuncBar_coord_word {I : Type*} {C : CartanDatum I} (b : canonicalBasis C) (u : List I) :
    ratFuncBar ((basis C).coord b (mk C (LusztigFree.word u))) =
      (basis C).coord b (mk C (LusztigFree.word u)) := by
  rw [← coord_bar, bar_mk, LusztigFree.bar_word]

/-- The weight of a word counts its letters. -/
theorem weight_eq_count {I : Type*} [Fintype I] [DecidableEq I] (w : List I) :
    LusztigFree.weight w = Finsupp.equivFunOnFinite.symm fun i => w.count i := by
  induction w with
  | nil => ext i; simp [LusztigFree.weight]
  | cons j w ih =>
    rw [LusztigFree.weight, List.map_cons, List.sum_cons, ← LusztigFree.weight, ih]
    ext i
    simp [List.count_cons, Finsupp.single_apply, add_comm]

/-- A word in which an element of the canonical basis occurs has the weight of this element. -/
theorem count_eq_of_coord_word_ne_zero {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    {ν : I → ℕ} {b : canonicalBasis C}
    (hb : (b : LusztigAlgebraB C) ∈ weightSpace C (Finsupp.equivFunOnFinite.symm ν)) {w : List I}
    (h : (basis C).coord b (mk C (LusztigFree.word w)) ≠ 0) (i : I) : w.count i = ν i := by
  have h1 := eq_of_mem_weightSpace (fun h0 => by
    have h2 := coord_self b
    rw [h0, map_zero] at h2
    exact zero_ne_one h2) hb (mem_weightSpace_of_coord_ne_zero (mk_word_mem_weightSpace C w) h)
  rw [weight_eq_count] at h1
  exact (congrFun (Finsupp.equivFunOnFinite.symm.injective h1) i).symm

variable {I : Type} [LinearOrder I] [Fintype I]

open Classical in
/-- **The indecomposable pieces of a weight are the elements of the canonical basis**: the terms of
a word are counted by the coefficients of the word in the canonical basis. -/
theorem exists_basicFamily_canonicalBasis (C : CartanDatum I) (hC : ∀ i, C.pairing i i = 2)
    (ν : I → ℕ) :
    ∃ (J : Type) (_ : Fintype J) (P : J → Piece ((operatorLaws C hC).wordHoms ν))
      (b : J → canonicalBasis C),
      IsBasicFamily (fun j => (P j).toSummand) ∧
      (∀ j, ∀ f ∈ (P j).homs (P j) 0, ∃ z : ℝ, f = z • (P j).idem) ∧
      (∀ Q : Piece _, Nonempty (Decomposition (fun j => (P j).toSummand) Q.toSummand)) ∧
      Function.Injective b ∧
      (∀ c : canonicalBasis C, c ∈ Set.range b ↔
        (c : LusztigAlgebraB C) ∈ weightSpace C (Finsupp.equivFunOnFinite.symm ν)) ∧
      (∀ (u : Word ν) (d : Decomposition (fun j => (P j).toSummand)
          ((operatorLaws C hC).wordPiece u).toSummand) (j : J),
        (basis C).coord (b j) (mk C (LusztigFree.word u.1)) =
          ∑ k with d.index k = j, (RatFunc.X : RatFunc ℚ) ^ d.shift k) ∧
      ∀ (j : J) (u : Word ν) (n : ℤ),
        (Module.finrank ℝ ((P j).homs ((operatorLaws C hC).wordPiece u) n) : ℚ) =
          (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)
            (form C (b j) (mk C (LusztigFree.word u.1)))).coeff n := by
  obtain ⟨X⟩ := nonempty_indecomposables (operatorLaws C hC) (hasCentredDecomposition C)
  set D := X.summandData with hD
  have hb : ∀ a, D.basis a ∈ canonicalBasis C := fun a => D.range_basis ▸ ⟨a, rfl⟩
  have hcoord : ∀ (a : X.Summands) (x : LusztigAlgebraB C),
      (basis C).coord ⟨D.basis a, hb a⟩ x = D.toVector x a := by
    intro a x
    refine LinearMap.congr_fun (f := (basis C).coord ⟨D.basis a, hb a⟩)
      (g := Finsupp.lapply a ∘ₗ D.toVector) (D.basis.ext fun a' => ?_) x
    rw [LinearMap.comp_apply, D.toVector_basis, Finsupp.lapply_apply]
    by_cases h : a' = a
    · rw [h, Finsupp.single_eq_same]
      exact coord_self ⟨D.basis a, hb a⟩
    · rw [Finsupp.single_eq_of_ne (Ne.symm h)]
      by_contra h'
      exact h (D.basis.injective (congrArg Subtype.val
        (eq_of_coord_ne_zero (c := ⟨D.basis a', hb a'⟩) h')))
  have hword : ∀ (a : X.Summands) (w : List I),
      (basis C).coord ⟨D.basis a, hb a⟩ (mk C (LusztigFree.word w)) = X.wordClass w a :=
    fun a w => by
      rw [hcoord, D.toVector_mk, D.freeVector_word]
      rfl
  have hterm : ∀ (w : List I) (a : X.Summands), X.wordClass w a ≠ 0 →
      ∃ k : (X.decomp (fun i => w.count i) ⟨w, fun _ => rfl⟩).Index,
        a = ⟨fun i => w.count i, (X.decomp (fun i => w.count i) ⟨w, fun _ => rfl⟩).index k⟩ := by
    intro w a h
    by_contra! hk
    refine h ?_
    rw [show X.wordClass w = X.wordClass (⟨w, fun _ => rfl⟩ : Word fun i => w.count i).1 from rfl,
      X.wordClass_eq_sum, Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun k _ => Finsupp.single_eq_of_ne (hk k)
  have hfin : Finite (X.Index ν) := by
    refine Finite.of_surjective (fun p : Σ w : Word ν, (X.decomp ν w).Index =>
      (X.decomp ν p.1).index p.2) fun j => ?_
    obtain ⟨w, hw⟩ := X.exists_wordClass_ne_zero ⟨ν, j⟩
    obtain ⟨k, hk⟩ := hterm w _ hw
    obtain ⟨rfl, hk⟩ := Sigma.mk.inj_iff.1 hk
    exact ⟨⟨⟨w, fun _ => rfl⟩, k⟩, (eq_of_heq hk).symm⟩
  refine ⟨X.Index ν, Fintype.ofFinite _, X.piece ν, fun j => ⟨D.basis ⟨ν, j⟩, hb _⟩, X.basic ν,
    fun j f hf => ?_, X.nonempty_decomposition, fun i j h => ?_, fun c => ⟨?_, fun hc => ?_⟩,
    fun u d j => ?_, fun j u n => ?_⟩
  · have h1 : Module.finrank ℝ ((X.family ν j).corner (X.family ν j) 0) = 1 := by
      have h := D.constantCoeff_pairing_self ⟨ν, j⟩
      rw [show D.pairing = X.pairing from rfl, X.pairing_mk, X.constantCoeff_pairingOn] at h
      exact_mod_cast h
    have h0 : (⟨_, (X.family ν j).idem_mem_corner⟩ : (X.family ν j).corner (X.family ν j) 0) ≠ 0 :=
      fun h => (X.basic ν).idem_ne_zero j (congrArg Subtype.val h)
    obtain ⟨z, hz⟩ := exists_smul_eq_of_finrank_eq_one
      (V := (X.family ν j).corner (X.family ν j) 0) h1 h0
      ⟨Piece.toMatrix f, Piece.toMatrix_mem_corner_iff.2 hf⟩
    exact ⟨z, (congrFun (congrFun (congrArg Subtype.val hz) ()) ()).symm⟩
  · exact eq_of_heq (Sigma.mk.inj_iff.1 (D.basis.injective (congrArg Subtype.val h))).2
  · rintro ⟨j, rfl⟩
    obtain ⟨w, hw⟩ := X.exists_wordClass_ne_zero ⟨ν, j⟩
    obtain ⟨k, hk⟩ := hterm w _ hw
    have h1 := mk_word_mem_weightSpace C w
    rw [weight_eq_count, ← (Sigma.mk.inj_iff.1 hk).1] at h1
    exact mem_weightSpace_of_coord_ne_zero h1 ((hword _ w).trans_ne hw)
  · obtain ⟨⟨ν', j⟩, h⟩ := D.range_basis.ge c.2
    obtain rfl : c = ⟨D.basis ⟨ν', j⟩, hb _⟩ := Subtype.ext h.symm
    suffices hν : ν' = ν by
      subst hν
      exact ⟨j, rfl⟩
    by_contra hν
    have h1 : weightSpace C (Finsupp.equivFunOnFinite.symm ν) ≤
        LinearMap.ker ((basis C).coord ⟨D.basis ⟨ν', j⟩, hb _⟩) := Submodule.span_le.2 (by
      rintro _ ⟨w, hw, rfl⟩
      rw [weight_eq_count] at hw
      refine (hword _ w).trans (not_not.1 fun h2 => hν ?_)
      obtain ⟨k, hk⟩ := hterm w _ h2
      exact (Sigma.mk.inj_iff.1 hk).1.trans (Finsupp.equivFunOnFinite.symm.injective hw))
    exact one_ne_zero ((coord_self _).symm.trans (h1 hc))
  · rw [hword, X.wordClass_eq, X.pieceClass_eq_sum d, Finsupp.finsetSum_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finsupp.single_apply]
    exact if_congr (by simp) rfl rfl
  · rw [Piece.finrank_homs, (X.decomp ν u).finrank_corner_to, ← D.gram_toVector, D.toVector_basis,
      D.toVector_mk, D.freeVector_word]
    change _ = HahnSeries.coeff (D.gram (Finsupp.single ⟨ν, j⟩ 1) (X.wordClass u.1)) n
    rw [X.wordClass_eq_sum, map_sum, HahnSeries.coeff_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [SummandData.gram, bilinExtend_single, one_mul]
    refine (X.coeff_pairingOn ν j _ _ n).symm.trans ?_
    rw [← X.pairing_mk]
    rfl

variable (C : CartanDatum I) {ν : I → ℕ} {J : Type} {P : J → Piece (foldHoms C ν)}
  (hP : IsBasicFamily fun j => (P j).toSummand)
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

/-- The rotation permutes the indecomposable pieces, without shifts, and keeps their
multiplicities. -/
theorem exists_iso_piece_coord (j : J) :
    ∃ j', (∃ a ∈ (P j').homs ((wordTwist C ν).piece (P j)) 0,
      ∃ b ∈ ((wordTwist C ν).piece (P j)).homs (P j') 0,
        a * b = ((wordTwist C ν).piece (P j)).idem ∧ b * a = (P j').idem) ∧
      ∀ u : Word (foldWeight C ν),
        (basis (unfold C)).coord (b j') (mk (unfold C) (LusztigFree.word (u.1.map (rotation C)))) =
          (basis (unfold C)).coord (b j) (mk (unfold C) (LusztigFree.word u.1)) := by
  obtain ⟨π, m, hiso, hd⟩ := hP.exists_permutation (wordTwist C ν) hdec
  have h1 : ∀ u : Word (foldWeight C ν),
      (basis (unfold C)).coord (b (π j))
          (mk (unfold C) (LusztigFree.word (u.1.map (rotation C)))) =
        RatFunc.X ^ m j * (basis (unfold C)).coord (b j)
          (mk (unfold C) (LusztigFree.word u.1)) := fun u => by
    obtain ⟨d⟩ := hdec ((operatorLaws (unfold C) (pairing_unfold_self C)).wordPiece u)
    obtain ⟨d', h⟩ := hd _ d
    rw [hb u d, ← h j]
    have h2 : ∀ R, R = (operatorLaws (unfold C) (pairing_unfold_self C)).wordPiece
        (rotateWord C u) → ∀ d' : Decomposition (fun j => (P j).toSummand) R.toSummand,
          open Classical in (basis (unfold C)).coord (b (π j))
              (mk (unfold C) (LusztigFree.word (u.1.map (rotation C)))) =
            ∑ k with d'.index k = π j, (RatFunc.X : RatFunc ℚ) ^ d'.shift k := by
      rintro _ rfl d'
      exact hb (rotateWord C u) d' (π j)
    exact h2 ((wordTwist C ν).piece _) (Piece.ext' rfl rfl (map_one _)) d'
  have h0 : m j = 0 := by
    obtain ⟨u, hu⟩ : ∃ u : Word (foldWeight C ν),
        (basis (unfold C)).coord (b j) (mk (unfold C) (LusztigFree.word u.1)) ≠ 0 := by
      by_contra! h
      have h2 : weightSpace (unfold C) (Finsupp.equivFunOnFinite.symm (foldWeight C ν)) ≤
          LinearMap.ker ((basis (unfold C)).coord (b j)) := Submodule.span_le.2 (by
        rintro _ ⟨w, hw, rfl⟩
        rw [weight_eq_count] at hw
        exact h ⟨w, congrFun (Finsupp.equivFunOnFinite.symm.injective hw)⟩)
      exact one_ne_zero ((coord_self _).symm.trans (h2 (hw j)))
    have h2 := ratFuncBar_coord_word (b (π j)) (u.1.map (rotation C))
    rw [h1, map_mul, ratFuncBar_coord_word, ratFuncBar_X_zpow] at h2
    have h3 := ratFunc_X_zpow_injective (mul_right_cancel₀ hu h2)
    omega
  refine ⟨π j, ?_, fun u => by rw [h1, h0, zpow_zero, one_mul]⟩
  have h2 := hiso j
  rwa [h0, neg_zero] at h2

/-- **The rotation permutes the indecomposable pieces**, without shifts. -/
theorem exists_iso_piece (j : J) :
    ∃ j', ∃ a ∈ (P j').homs ((wordTwist C ν).piece (P j)) 0,
      ∃ b ∈ ((wordTwist C ν).piece (P j)).homs (P j') 0,
        a * b = ((wordTwist C ν).piece (P j)).idem ∧ b * a = (P j').idem :=
  (exists_iso_piece_coord C hP hdec hw hb j).imp fun _ h => h.1

/-- The elements of the canonical basis that belong to fixed pieces are fixed. -/
theorem isFixed_of_fixes {j : J} (hj : (wordTwist C ν).Fixes (P j)) :
    IsFixed (unfold C) (rotation C) (b j) := by
  intro u
  by_cases hu : ∀ x, u.count x = foldWeight C ν x
  · obtain ⟨j', ⟨a, -, b', hb', hab, -⟩, h⟩ := exists_iso_piece_coord C hP hdec hw hb j
    obtain ⟨f, hf, h0⟩ := hj
    have h1 : b' * f ≠ 0 := fun h1 => h0 (by rw [← hf.2.1, ← hab, mul_assoc, h1, mul_zero])
    obtain rfl := hP.eq_of_mem_homs (Piece.mul_mem_homs hf hb' (add_zero 0)) h1
    exact h ⟨u, hu⟩
  · have key := fun v => count_eq_of_coord_word_ne_zero (hw j) (w := v)
    rw [not_not.1 (mt (key u) hu), not_not.1 (mt (key _) fun h => hu fun x => ?_)]
    rw [← List.count_map_of_injective _ _ (rotation C).injective, h]
    rfl

end FurtherTheorems.CanonicalBasis
