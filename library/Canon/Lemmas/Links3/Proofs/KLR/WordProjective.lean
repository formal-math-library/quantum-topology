/-
The words of the operators on polynomials are the standard projective modules.
-/
import Canon.GradedModule.GradedHom
import Canon.KLR.StandardProjective
import Canon.Lemmas.KLR.Flip
import Canon.Lemmas.KLR.Positivity.OperatorsIso
import Canon.Lemmas.QuantumGroup.Positivity.Objects.Laws

/-!
# Words and standard projective modules

The proof that the structure constants are positive works with operators on polynomials: a word is
an object, and the homomorphisms between two words are the graded operators. For a quiver whose
arrows are counted by the Cartan datum, the words are the standard projective modules `P_i` of the
Khovanov–Lauda–Rouquier algebra of the quiver over the real numbers: the homomorphisms of degree `N`
from `P_i` to `P_j` are those from the word of `i` to the word of `j`, with the same identities and
composites.

## Main results

* `Published3.Links.WordProjective.gradedHomEquivCorner`: the homomorphisms.
* `Published3.Links.WordProjective.gradedHomEquivCorner_id`,
  `Published3.Links.WordProjective.gradedHomEquivCorner_comp`: identities and composites.
* `Published3.Links.WordProjective.seqWord_surjective`: every word is the word of a sequence.
-/

open CategoryTheory GradedModuleCatB KLRAlgebra QuantumGroup PositivityRoute

namespace Published3.Links.WordProjective

universe u v w

/-- The linear map of a homomorphism of degree `t` between two graded modules. -/
def linearMap {k : Type v} {A : Type u} [CommRing k] [Ring A] [Algebra k A]
    {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {M N : GradedModuleCatB 𝒜} {t : ℤ}
    (f : gradedHom M N t) : M →ₗ[A] N :=
  f.1

section Ring

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)
  (c : I → I → ℤ) [Fact (IsHomogeneous c Q)] {ν : Multiset I}

/-- The generator `1_i` of the standard projective module of the sequence `i`. -/
noncomputable def generator (i : Seq ν) : stdProjective c Q i :=
  ⟨idem Q i, idem_mul_idem Q i⟩

/-- An element of a standard projective module is a multiple of the generator. -/
theorem smul_generator (i : Seq ν) (x : stdProjective c Q i) :
    (x.1 : KLRAlgebra Q ν) • generator Q c i = x :=
  Subtype.ext x.2

/-- The value of a homomorphism of degree `N` from `P_i` to `P_j` at the generator is an element of
degree `N` of `1_i R(ν) 1_j`. -/
theorem apply_generator_mem {i j : Seq ν} {N : ℤ}
    (f : gradedHom (stdProjective c Q i) (stdProjective c Q j) N) :
    (f.1 (generator Q c i)).1 ∈ idemGraded Q c i j N := by
  constructor
  · have h := f.1.map_smul (idem Q i) (generator Q c i)
    rw [show idem Q i • generator Q c i = generator Q c i from
      smul_generator Q c i (generator Q c i)] at h
    have h1 : (f.1 (generator Q c i)).1 = idem Q i * (f.1 (generator Q c i)).1 :=
      congrArg Subtype.val h
    rw [← h1]
    exact (f.1 (generator Q c i)).2
  · have h := f.2 0 (generator Q c i) (idem_mem_grading c Q ν i)
    have h1 : (f.1 (generator Q c i)).1 ∈ grading c Q ν (0 - -N) := h
    rwa [zero_sub, neg_neg] at h1

/-- The homomorphisms of degree `N` from `P_i` to `P_j` are the multiplications on the right by the
elements of degree `N` of `1_i R(ν) 1_j`. -/
noncomputable def homEquiv (i j : Seq ν) (N : ℤ) :
    gradedHom (stdProjective c Q i) (stdProjective c Q j) N ≃ₗ[k] idemGraded Q c i j N where
  toFun f := ⟨(f.1 (generator Q c i)).1, apply_generator_mem Q c f⟩
  map_add' f g := Subtype.ext rfl
  map_smul' r f := Subtype.ext (Algebra.smul_def _ _).symm
  invFun a := ⟨
    { toFun := fun x => ⟨x.1 * a.1, by
        change x.1 * a.1 * idem Q j = x.1 * a.1
        rw [← a.2.1, mul_assoc, mul_assoc, idem_mul_idem]⟩
      map_add' := fun x y => Subtype.ext (add_mul _ _ _)
      map_smul' := fun r x => Subtype.ext (mul_assoc _ _ _) }, fun n x hx => by
        have h := SetLike.mul_mem_graded (A := grading c Q ν) (i := n) (j := N) hx a.2.2
        rw [← sub_neg_eq_add] at h
        exact h⟩
  left_inv f := hom_ext_apply fun x => by
    refine Eq.trans ?_ (congrArg f.1 (smul_generator Q c i x))
    exact (f.1.map_smul _ _).symm
  right_inv a := Subtype.ext <| by
    change idem Q i * a.1 = a.1
    rw [← a.2.1, ← mul_assoc, ← mul_assoc, idem_mul_idem]

/-- The flip of diagrams takes `1_i R(ν) 1_j` to `1_j R(ν) 1_i`, with the same degrees. -/
noncomputable def flipEquiv (hc : ∀ x y, c x y = c y x) (i j : Seq ν) (N : ℤ) :
    idemGraded Q c i j N ≃ₗ[k] idemGraded Q c j i N where
  toFun a := ⟨psi Q ν a.1, by
    rw [← psi_idem_mul_mul_idem, a.2.1], psi_mem_grading Q c hc a.2.2⟩
  map_add' a b := Subtype.ext (map_add _ _ _)
  map_smul' r a := Subtype.ext (map_smul _ _ _)
  invFun a := ⟨psi Q ν a.1, by
    rw [← psi_idem_mul_mul_idem, a.2.1], psi_mem_grading Q c hc a.2.2⟩
  left_inv a := Subtype.ext (psi_psi Q _)
  right_inv a := Subtype.ext (psi_psi Q _)

end Ring

section Words

variable {I : Type} [Fintype I] [LinearOrder I] {C : CartanDatum I} (L : OperatorLaws C)

/-- The homomorphisms of degree `N` between two words are the operators of degree `N`. -/
noncomputable def cornerEquiv {ν : I → ℕ} (u v : Word ν) (N : ℤ) :
    gradedOperators C ν u v N ≃ₗ[ℝ]
      (L.wordPiece u).toSummand.corner (L.wordPiece v).toSummand N where
  toFun f := ⟨Piece.toMatrix f.1, Piece.toMatrix_mem_corner_iff.2
    ⟨(L.wordHoms ν).mem_of_eq f.2 (by simp), one_mul _, mul_one _⟩⟩
  map_add' f g := Subtype.ext rfl
  map_smul' r f := Subtype.ext rfl
  invFun f := ⟨f.1 () (), (L.wordHoms ν).mem_of_eq (Piece.mem_corner_iff.1 f.2).1 (by simp)⟩
  left_inv f := Subtype.ext rfl
  right_inv f := Subtype.ext rfl

omit [Fintype I] in
/-- Every word is the word of a sequence. -/
theorem seqWord_surjective (ν : Multiset I) : Function.Surjective (seqWord (ν := ν)) := by
  rintro ⟨w, hw⟩
  obtain rfl : ν = ↑w := Multiset.ext.2 fun x => (hw x).symm.trans (Multiset.coe_count x w).symm
  exact ⟨⟨w.get, (Fin.univ_val_map w.get).trans (congrArg _ (List.ofFn_get w))⟩,
    Subtype.ext (List.ofFn_get w)⟩

variable (Γ : Quiver.{w} I) (hΓ : ∀ x y, x ≠ y → Nat.card (Γ.Hom x y) = arrows C x y)
  [Fact (IsHomogeneous C.pairing (orientedDatum (k := ℝ) Γ))] {ν : Multiset I}

/-- For a quiver whose arrows are counted by the Cartan datum, **the words are the standard
projective modules** of the Khovanov–Lauda–Rouquier algebra of the quiver over the real numbers: the
homomorphisms of degree `N` from `P_i` to `P_j` are those from the word of `i` to the word
of `j`. -/
noncomputable def gradedHomEquivCorner (i j : Seq ν) (N : ℤ) :
    gradedHom (stdProjective C.pairing (orientedDatum (k := ℝ) Γ) i)
        (stdProjective C.pairing (orientedDatum (k := ℝ) Γ) j) N ≃ₗ[ℝ]
      (L.wordPiece (seqWord i)).toSummand.corner (L.wordPiece (seqWord j)).toSummand N :=
  homEquiv (orientedDatum Γ) C.pairing i j N ≪≫ₗ
    flipEquiv (orientedDatum Γ) C.pairing C.symm i j N ≪≫ₗ
    operatorEntryEquiv Γ C.pairing C hΓ L.pairing_self (fun _ _ => rfl) j i N ≪≫ₗ
    cornerEquiv L (seqWord i) (seqWord j) N

/-- The only entry is the operator of the flipped value at the generator. -/
theorem gradedHomEquivCorner_apply {i j : Seq ν} {N : ℤ}
    (f : gradedHom (stdProjective C.pairing (orientedDatum (k := ℝ) Γ) i)
      (stdProjective C.pairing (orientedDatum (k := ℝ) Γ) j) N) :
    (gradedHomEquivCorner L Γ hΓ i j N f).1 = Piece.toMatrix (operatorEntry Γ j i
      (psi (orientedDatum Γ) ν (linearMap f (generator (orientedDatum Γ) C.pairing i)).1)) :=
  rfl

/-- The identity of a standard projective module is the identity of the word. -/
theorem gradedHomEquivCorner_id {i : Seq ν}
    {f : gradedHom (stdProjective C.pairing (orientedDatum (k := ℝ) Γ) i)
      (stdProjective C.pairing (orientedDatum (k := ℝ) Γ) i) 0} (hf : linearMap f = .id) :
    (gradedHomEquivCorner L Γ hΓ i i 0 f).1 = (L.wordPiece (seqWord i)).toSummand.idem := by
  rw [gradedHomEquivCorner_apply, hf, LinearMap.id_apply, generator, psi_idem, operatorEntry_idem,
    if_pos ⟨rfl, rfl⟩]

/-- The composite of two homomorphisms of standard projective modules is the composite of the
homomorphisms of words. -/
theorem gradedHomEquivCorner_comp {i j l : Seq ν} {N M : ℤ}
    {f : gradedHom (stdProjective C.pairing (orientedDatum (k := ℝ) Γ) i)
      (stdProjective C.pairing (orientedDatum (k := ℝ) Γ) j) N}
    {g : gradedHom (stdProjective C.pairing (orientedDatum (k := ℝ) Γ) j)
      (stdProjective C.pairing (orientedDatum (k := ℝ) Γ) l) M}
    {h : gradedHom (stdProjective C.pairing (orientedDatum (k := ℝ) Γ) i)
      (stdProjective C.pairing (orientedDatum (k := ℝ) Γ) l) (N + M)}
    (hh : linearMap h = linearMap g ∘ₗ linearMap f) :
    (gradedHomEquivCorner L Γ hΓ i l (N + M) h).1 =
      (gradedHomEquivCorner L Γ hΓ j l M g).1 * (gradedHomEquivCorner L Γ hΓ i j N f).1 := by
  have h1 : (linearMap h (generator (orientedDatum Γ) C.pairing i)).1 =
      (linearMap f (generator (orientedDatum Γ) C.pairing i)).1 *
        (linearMap g (generator (orientedDatum Γ) C.pairing j)).1 := by
    rw [hh, LinearMap.comp_apply]
    exact congrArg Subtype.val ((congrArg (linearMap g) (smul_generator _ _ j _).symm).trans
      (map_smul (linearMap g) _ _))
  refine (gradedHomEquivCorner_apply L Γ hΓ h).trans (Eq.trans (congrArg _ ?_)
    (Piece.toMatrix_mul _ _).symm)
  rw [h1, psi_mul, operatorEntry_mul]
  refine (Finset.sum_eq_single j (fun m _ hm => ?_) fun hj => ?_).trans rfl
  · exact (congrArg (_ * ·) (operatorEntry_eq_zero_of_ne Γ C.pairing (flipEquiv (orientedDatum Γ)
      C.pairing C.symm i j N ⟨_, apply_generator_mem _ _ f⟩).2 hm i)).trans (mul_zero _)
  · exact absurd (Finset.mem_univ j) hj

end Words

end Published3.Links.WordProjective
