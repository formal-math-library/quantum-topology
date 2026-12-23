import Canon.Lemmas.FurtherTheorems.CanonicalBasis.Folding.Compare
import Canon.Lemmas.FurtherTheorems.CanonicalBasis.Folding.FoldedPieces
import Canon.Lemmas.FurtherTheorems.CanonicalBasis.Folding.PermAlgebra
import Canon.Lemmas.FurtherTheorems.CanonicalBasis.Folding.Reordering
import Canon.Lemmas.FurtherTheorems.CanonicalBasis.Folding.SelfDual
import Canon.Lemmas.FurtherTheorems.CanonicalBasis.Strings

/-!
# Lusztig's signed basis and modules with an automorphism

A Cartan datum is the quotient of the datum of a quiver by a rotation of the vertices. The rotation
acts on the algebras `R(N)` of the quiver, and Lusztig's signed basis of the datum consists of the
classes of the self-dual indecomposable projective modules over these algebras that carry a
semilinear automorphism of finite order. The class of such a module is the element of `f` whose
pairings with the words are the graded traces of the automorphism.

* `FurtherTheorems.CanonicalBasis.foldAut`: the rotation of the algebra.
* `FurtherTheorems.CanonicalBasis.mem_signedBasis_iff_exists_twistedModule`: the signed basis.
-/

namespace FurtherTheorems.CanonicalBasis

open CategoryTheory QuantumGroup KLRAlgebra LusztigAlgebraB QuantumGroup.PositivityRoute
open scoped RatFunc

section SelfDual

variable {I : Type} [Fintype I] [LinearOrder I] (C : CartanDatum I) {Γ : Quiver I}
  (hΓ : ∀ x y, x ≠ y → Nat.card (Γ.Hom x y) = arrows C x y) [hC : Fact (∀ x, C.pairing x x = 2)]
  [Fact (IsHomogeneous C.pairing (orientedDatum (k := ℝ) Γ))] {N : Multiset I}
  {X : GradedModuleCatB (grading C.pairing (orientedDatum (k := ℝ) Γ) N)}

include hΓ in
/-- An indecomposable projective module is self-dual if its dimensions are the pairings of an
element of the canonical basis with the words. -/
theorem isSelfDual_of_finrank_eq (hX : GradedModuleCatB.isFGProjective _ X)
    (hXi : Indecomposable X) {b : canonicalBasis C}
    (hb : (b : LusztigAlgebraB C) ∈ weightSpace C (Finsupp.equivFunOnFinite.symm (seqWeight N)))
    (h : ∀ s n, (Module.finrank ℝ (seqPart X s n) : ℚ) =
      (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)
        (form C b (mk C (LusztigFree.word (seqWord s).1)))).coeff n) :
    IsSelfDual C.pairing _ N X := by
  obtain ⟨t, ht, -⟩ := existsUnique_isSelfDualShift_of_hasPositiveFrame
    (fun ν => hasPositiveFrame_real (ν := ν) Γ C hΓ hC.out C.pairing fun _ _ => rfl) ⟨N, X, hX, hXi⟩
  obtain ⟨b', hb', h'⟩ := exists_canonicalBasis_of_isSelfDual C hΓ hC.out
    ((GradedModuleCatB.isFGProjective_shift_iff t X).2 hX)
    (GradedModuleCatB.indecomposable_shift hXi t) ht
  have h1 : (b' : LusztigAlgebraB C) = (RatFunc.X : RatFunc ℚ) ^ t • (b : LusztigAlgebraB C) := by
    refine eq_of_form_word_eq hb' (Submodule.smul_mem _ _ hb) fun w hw => ?_
    obtain ⟨s, hs⟩ := seqWord_bijective.2 (⟨w, hw⟩ : Word (seqWeight N))
    obtain rfl : (seqWord s).1 = w := congrArg Subtype.val hs
    refine (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)).injective
      (HahnSeries.ext (funext fun n => ?_))
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul, algebraMap_X_zpow,
      HahnSeries.coeff_single_mul, one_mul, ← h', ← h]
    rfl
  have h2 := congrArg ((basis C).coord b) h1
  rw [map_smul, coord_self, smul_eq_mul, mul_one] at h2
  obtain rfl := eq_of_coord_ne_zero (h2.trans_ne (zpow_ne_zero _ RatFunc.X_ne_zero))
  rw [coord_self] at h2
  obtain rfl : t = 0 := by
    by_contra h0
    exact ratFunc_X_zpow_ne_one h0 h2.symm
  exact isSelfDual_of_isSelfDualShift_zero ht

end SelfDual

variable {I : Type} [LinearOrder I] [Fintype I] (C : CartanDatum I) (N : Multiset I)

omit [LinearOrder I] [Fintype I] in
/-- The rotation permutes the letters of the fibres. -/
theorem map_rotation_foldMultiset : (foldMultiset C N).map (rotation C) = foldMultiset C N := by
  rw [foldMultiset, Multiset.map_bind]
  exact Multiset.bind_congr fun i _ => Multiset.coe_eq_coe.2 (map_rotation_fibre_perm C i)

/-- The rotation of the algebra. -/
noncomputable def foldAut :
    KLRAlgebra (orientedDatum (k := ℝ) (foldQuiver C)) (foldMultiset C N) ≃ₐ[ℝ]
      KLRAlgebra (orientedDatum (k := ℝ) (foldQuiver C)) (foldMultiset C N) :=
  (exists_permAlgebra (map_rotation_foldMultiset C N) (foldQuiver C) fun x y => by
    rw [card_foldQuiver, card_foldQuiver, arrows_rotation]).choose

/-- The rotation of the algebra renames the vertices. -/
theorem foldAut_spec :
    (∀ s, foldAut C N (idem _ s) = idem _ (permSeq (map_rotation_foldMultiset C N) s)) ∧
    (∀ a s, foldAut C N (dot _ a s) = dot _ a (permSeq (map_rotation_foldMultiset C N) s)) ∧
    (∀ a s, foldAut C N (cross _ a s) = cross _ a (permSeq (map_rotation_foldMultiset C N) s)) ∧
    ∀ π : Equiv.Perm (Var (seqWeight (foldMultiset C N))),
      (∀ x, (π x).1 = rotation C x.1 ∧ ((π x).2 : ℕ) = x.2) → ∀ j i a,
        operatorEntry (foldQuiver C) (permSeq (map_rotation_foldMultiset C N) j)
            (permSeq (map_rotation_foldMultiset C N) i) (foldAut C N a) =
          permOperators _ π (operatorEntry (foldQuiver C) j i a) :=
  (exists_permAlgebra (map_rotation_foldMultiset C N) (foldQuiver C) fun x y => by
    rw [card_foldQuiver, card_foldQuiver, arrows_rotation]).choose_spec

variable {C N}

/-- **The module of an element of the canonical basis.** -/
theorem exists_module (F : FoldedPieces C (fun i => N.count i) (seqWeight (foldMultiset C N)))
    (b : WeightBasis C fun i => N.count i) (P : TwistedPiece F.twist)
    (hP : P.toPiece = (F.piece b).toPiece) :
    ∃ M : TwistedModule (unfold C).pairing (foldAut C N),
      GradedModuleCatB.isFGProjective _ M.module ∧ Indecomposable M.module ∧
      IsSelfDual (unfold C).pairing _ _ M.module ∧
      (∀ s n, (Module.finrank ℝ (seqPart M.module s n) : ℚ) =
        (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)
          (form (unfold C) ((F.lift b).1 : LusztigAlgebraB _)
            (mk (unfold C) (LusztigFree.word (seqWord s).1)))).coeff n) ∧
      ∀ (w : Word fun i => N.count i) s u
        (hu : IsReordering C s (permSeq (map_rotation_foldMultiset C N) s) u),
        List.ofFn s = foldList C w.1 → ∀ n,
          M.partTrace hu.mem hu.idem_mul n = P.twistTrace (F.word w) n := by
  obtain ⟨M, h1, h2, h3, h4⟩ := exists_twistedModule (c := (unfold C).pairing) (unfold C)
    (fun x y _ => card_foldQuiver C x y) (pairing_unfold_self C) (fun _ _ => rfl)
    (σ := foldAut C N) (r := permSeq (map_rotation_foldMultiset C N)) (τ := F.twist)
    (fun s => Subtype.ext (by
      rw [F.twist_obj]
      exact (List.map_ofFn (f := s.1) (g := rotation C)).symm))
    (fun j i a => ((foldAut_spec C N).2.2.2 F.perm F.perm_apply j i a).trans (F.twist_map _).symm)
    P (by rw [hP]; exact F.idem_ne_zero b) (by rw [hP]; exact F.exists_eq_smul b)
  have h5 : ∀ s n, (Module.finrank ℝ (seqPart M.module s n) : ℚ) =
      (algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (form (unfold C) ((F.lift b).1 : LusztigAlgebraB _)
        (mk (unfold C) (LusztigFree.word (seqWord s).1)))).coeff n := fun s n => by
    rw [h3, hP]
    exact F.finrank_homs b _ n
  exact ⟨M, h1, h2, isSelfDual_of_finrank_eq (unfold C) (fun x y _ => card_foldQuiver C x y) h1 h2
    (F.lift b).2 h5, h5, fun w s u hu hs n => h4 s (F.word w) (F.toPiece_word w _ hs) u _ _
      (hu.operatorEntry_eq_one.trans (F.inv_word w).symm) n⟩

open Classical in
/-- **Lusztig's signed basis consists of the classes of modules with an automorphism.** An element
`x` of the weight `N` belongs to it if and only if there is a self-dual indecomposable projective
module `M` over the algebra of the unfolded datum, with a semilinear automorphism of finite order,
such that the pairing of `x` with every word `w` is the series of the traces of the automorphism on
the components of `1_s M`, where `s` is the sequence of the fibres of `w`. The products of crossings
`u` of strands of one fibre lead from the rotated sequence back to `s`. -/
theorem mem_signedBasis_iff_exists_twistedModule {x : LusztigAlgebraB C}
    (hx : x ∈ weightSpace C (Finsupp.equivFunOnFinite.symm fun i => N.count i)) :
    x ∈ signedBasis C ↔ ∃ M : TwistedModule (unfold C).pairing (foldAut C N),
      GradedModuleCatB.isFGProjective _ M.module ∧ Indecomposable M.module ∧
      IsSelfDual (unfold C).pairing _ _ M.module ∧
      ∀ (w : List I) s u (hu : IsReordering C s (permSeq (map_rotation_foldMultiset C N) s) u),
        List.ofFn s = foldList C w → ∀ n, M.partTrace hu.mem hu.idem_mul n =
          (realSeries (form C x (mk C (LusztigFree.word w)))).coeff n := by
  obtain ⟨F⟩ := nonempty_foldedPieces C (seqWeight_foldMultiset C N)
  have hcount : ∀ {w : List I} {s : Seq (foldMultiset C N)}, List.ofFn s = foldList C w →
      ∀ i, w.count i = N.count i := fun {w s} h i => by
    have h1 := ((seqWord s).2 ⟨i, ⟨0, C.d_pos i⟩⟩).trans
      (congrFun (seqWeight_foldMultiset C N) ⟨i, ⟨0, C.d_pos i⟩⟩)
    rwa [show (seqWord s).1 = foldList C w from h, count_foldList] at h1
  constructor
  · intro h
    rcases (mem_signedBasis_iff (isCanonicalBasisUpToSign_canonicalBasis C)).1 h with h | h
    · obtain ⟨M, h1, h2, h3, -, h4⟩ := exists_module F ⟨⟨x, h⟩, hx⟩ _ rfl
      exact ⟨M, h1, h2, h3, fun w s u hu hs n =>
        (h4 ⟨w, hcount hs⟩ s u hu hs n).trans (F.twistTrace_piece _ _ n)⟩
    · obtain ⟨M, h1, h2, h3, -, h4⟩ := exists_module F ⟨⟨-x, h⟩, neg_mem hx⟩ (F.piece _).neg rfl
      refine ⟨M, h1, h2, h3, fun w s u hu hs n => (h4 ⟨w, hcount hs⟩ s u hu hs n).trans ?_⟩
      rw [TwistedPiece.twistTrace_neg, F.twistTrace_piece]
      simp
  · rintro ⟨M, hM, hMi, hMd, htr⟩
    have hΓ := fun x y (_ : x ≠ y) => card_foldQuiver C x y
    obtain ⟨b', hb', hdim⟩ := exists_canonicalBasis_of_isSelfDual (unfold C) hΓ
      (pairing_unfold_self C) hM hMi hMd
    obtain ⟨b, hb⟩ := F.exists_lift_eq ⟨b', hb'⟩ fun u hu => by
      obtain ⟨s, hs⟩ := seqWord_bijective.2 (⟨u, hu⟩ : Word (seqWeight (foldMultiset C N)))
      obtain rfl : (seqWord s).1 = u := congrArg Subtype.val hs
      refine (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)).injective
        (HahnSeries.ext (funext fun n => ?_))
      rw [← hdim, ← M.finrank_seqPart_eq ((foldAut_spec C N).1 s), hdim]
      exact congrArg (fun l => (algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (form (unfold C) b'
        (mk (unfold C) (LusztigFree.word l)))).coeff n) (List.map_ofFn (f := s.1) (g := rotation C))
    obtain ⟨M', h1, h2, h3, h4, h5⟩ := exists_module F b _ rfl
    obtain ⟨e⟩ := nonempty_iso_of_finrank_seqPart_eq (unfold C) hΓ (pairing_unfold_self C)
      hM hMi hMd h1 h2 h3 fun s n => by
        rw [hb] at h4
        exact_mod_cast (hdim s n).trans (h4 s n).symm
    obtain ⟨m₀, -, hfin⟩ := bddBelow_and_finite_grading (c := (unfold C).pairing)
      (Q := orientedDatum (k := ℝ) (foldQuiver C)) (ν := foldMultiset C N)
    obtain ⟨z, hz, hzt⟩ := TwistedModule.exists_partTrace_eq_mul e
      (GradedModuleCatB.exists_smul_id_of_hasPositiveFrame hfin
        (hasPositiveFrame_real _ (unfold C) hΓ (pairing_unfold_self C) _ fun _ _ => rfl) h1 h2) (by
          by_contra! h0
          exact h2.1 ((Limits.IsZero.iff_id_eq_zero _).2 (Subtype.ext (LinearMap.ext h0))))
    have key : ∀ w : List I, (∀ i, w.count i = N.count i) →
        realSeries (form C x (mk C (LusztigFree.word w))) =
          HahnSeries.C z * realSeries (form C b.1 (mk C (LusztigFree.word w))) := fun w hw => by
      obtain ⟨s, hs⟩ := seqWord_bijective.2 (⟨foldList C w, fun y => by
        rw [count_foldList, hw, seqWeight_foldMultiset]⟩ : Word (seqWeight (foldMultiset C N)))
      replace hs : List.ofFn s = foldList C w := congrArg Subtype.val hs
      obtain ⟨u, hu⟩ := exists_isReordering (t := permSeq (map_rotation_foldMultiset C N) s) hs
        (by
          rw [← hs]
          exact (List.map_ofFn (f := s.1) (g := rotation C)).symm)
      refine HahnSeries.ext (funext fun n => ?_)
      rw [← htr w s u hu hs n, hzt, h5 ⟨w, hw⟩ s u hu hs n, F.twistTrace_piece,
        HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
    refine (mem_signedBasis_iff (isCanonicalBasisUpToSign_canonicalBasis C)).2 ?_
    rcases hz with rfl | rfl
    · refine Or.inl ?_
      rw [eq_of_form_word_eq hx b.2 fun w hw => realSeries.injective (by
        rw [key w hw, map_one, one_mul])]
      exact b.1.2
    · refine Or.inr ?_
      rw [eq_of_form_word_eq (neg_mem hx) b.2 fun w hw => realSeries.injective (by
        rw [map_neg, LinearMap.neg_apply, map_neg, key w hw, map_neg, map_one, neg_one_mul,
          neg_neg])]
      exact b.1.2

end FurtherTheorems.CanonicalBasis
