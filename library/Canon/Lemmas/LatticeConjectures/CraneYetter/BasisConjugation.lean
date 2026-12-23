/-
The state sums of a triangulated cylinder for two families of bases are conjugate.
-/
import Canon.Lemmas.LatticeConjectures.CraneYetter.BasisChange

/-!
# The state sum of a cylinder in other bases

A tetrahedron of the base of an oriented cylinder carries a basis vector at one end and a dual
vector at the other. So the matrices of a change of the bases at the two ends are inverse to each
other, and the state sums for two families of bases are conjugate.

## Main results

* `LatticeConjectures.transpose_changeMatrix_mul_changeMatrix`: the two matrices are inverse.
* `LatticeConjectures.isIdempotentElem_cylinderOperator_of_bases`: if the state sum is idempotent
  for some bases, it is so for all.
-/

namespace LatticeConjectures

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex CraneYetter
open CraneYetter.IsInvariantValue

universe w v u

/-- A tetrahedron does not carry a basis vector and a dual vector in one 4-simplex. -/
theorem not_isDualFace_of_isBasisFace {X : Type*} [TopologicalSpace X] {T : TriangulationB X}
    {P : Prop} {τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron}
    {ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex} (h : IsBasisFace P τ ξ) :
    ¬ IsDualFace P τ ξ := by
  obtain ⟨s, rfl⟩ := ordFourSimplexEquiv.surjective ξ
  obtain ⟨t, rfl⟩ := ordTetrahedronEquiv.surjective τ
  obtain ⟨h0, h1, h2, h3, h4⟩ := face_ordFourSimplexEquiv s
  have key : ∀ i j, s.face i = t → s.face j = t → i = j := fun i j hi hj =>
    (face_eq_face_iff s i j).1 (hi.trans hj.symm)
  simp only [IsBasisFace, IsDualFace, h0, h1, h2, h3, h4, EmbeddingLike.apply_eq_iff_eq] at h ⊢
  rintro (⟨hP, hd | hd⟩ | ⟨hP, hd | hd | hd⟩) <;>
    rcases h with ⟨hP', hb | hb | hb⟩ | ⟨hP', hb | hb⟩ <;>
    first | exact hP hP' | exact hP' hP | exact absurd (key _ _ hb hd) (by decide)

section Ends

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X} (Z : T.Cylinder)
  {o : T.Orientation 3} (ε : Z.Orientation o)
  (h2 : ∀ t : Z.toTriangulationB.Simplex 3,
    Nat.card {s : Z.toTriangulationB.Simplex 4 // t.1 ⊆ s.1} ≤ 2)

include h2 in
/-- A tetrahedron of the base carries a basis vector at the top end exactly if it does not at the
bottom end. -/
theorem exists_isBasisFace_top_iff
    (τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron) :
    (∃ ξ, IsBasisFace (IsPositiveSimplex Z ε ξ) (mapTetrahedron Z.top Z.top_mem τ) ξ) ↔
      ¬ ∃ ξ, IsBasisFace (IsPositiveSimplex Z ε ξ) (mapTetrahedron Z.bottom Z.bottom_mem τ) ξ := by
  obtain ⟨s, rfl⟩ := ordTetrahedronEquiv.surjective τ
  rw [mapTetrahedron_ordTetrahedronEquiv, mapTetrahedron_ordTetrahedronEquiv]
  obtain ⟨ξ, h, hξ⟩ := exists_coface_top Z ε h2 s
  obtain ⟨ζ, h', hζ⟩ := exists_coface_bottom Z ε h2 s
  rcases h with ⟨hs, h⟩ | ⟨hs, h⟩ <;> rcases h' with ⟨hs', h'⟩ | ⟨hs', h'⟩
  · omega
  · refine iff_of_true ⟨ξ, h⟩ fun ⟨ζ', hb⟩ => ?_
    obtain rfl : ζ' = ζ := by_contra fun hne => hζ ζ' hne (isFaceOf_of_isBasisFace hb)
    exact not_isDualFace_of_isBasisFace hb h'
  · refine iff_of_false (fun ⟨ξ', hb⟩ => ?_) fun hn => hn ⟨ζ, h'⟩
    obtain rfl : ξ' = ξ := by_contra fun hne => hξ ξ' hne (isFaceOf_of_isBasisFace hb)
    exact not_isDualFace_of_isBasisFace hb h
  · omega

end Ends

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {I : Type*}
  {ι ι' : I → I → I → I → Type*} {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsPremodular k θ)
  (hend : ∀ (X : C) [Simple X], Module.finrank k (X ⟶ X) = 1) {S : I → C}
  (B : ∀ a b c d, Module.Basis (ι a b c d) k (S a ⊗ S b ⟶ S c ⊗ S d))
  (B' : ∀ a b c d, Module.Basis (ι' a b c d) k (S a ⊗ S b ⟶ S c ⊗ S d))

include hθ hend in
/-- The coordinates of a map in a basis are its traces against the dual vectors. -/
theorem repr_eq_trace {X Y : C} {κ : Type*} (b : Module.Basis κ k (X ⟶ Y)) (f : X ⟶ Y) (i : κ) :
    b.repr f i = endScalar k (ribbonTrace θ (f ≫ dualVector k θ b i)) := by
  classical
  have := hθ.1.monoidalPreadditiveB
  have := hθ.1.monoidalLinear
  have h : b.coord i = (tracePairing hθ.1.unit_end θ X Y).flip (dualVector k θ b i) :=
    b.ext fun j => by
      simp [tracePairing, trace_comp_dualVector_of_isPremodular hθ hend b, Finsupp.single_apply]
  exact LinearMap.congr_fun h f

include hθ hend in
open Classical in
/-- The coefficients of the vectors and those of the dual vectors are inverse to each other. -/
theorem sum_basisCoeff_mul_dualCoeff (q : I × I × I × I)
    [Fintype (ι' q.1 q.2.1 q.2.2.1 q.2.2.2)] (j j' : ι q.1 q.2.1 q.2.2.1 q.2.2.2) :
    ∑ i, basisCoeff S B B' ⟨q, i⟩ ⟨q, j⟩ * dualCoeff θ S B B' ⟨q, i⟩ ⟨q, j'⟩ =
      if j = j' then 1 else 0 := by
  simp only [basisCoeff, dualCoeff, dif_pos, ← repr_eq_trace hθ hend]
  have h := congrArg (fun f => (B q.1 q.2.1 q.2.2.1 q.2.2.2).repr f j)
    ((B' q.1 q.2.1 q.2.2.1 q.2.2.2).sum_repr (B q.1 q.2.1 q.2.2.1 q.2.2.2 j'))
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
    smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply, eq_comm (a := j')] at h
  exact (Finset.sum_congr rfl fun i _ => mul_comm _ _).trans h

variable [Finite I] [∀ a b c d, Finite (ι' a b c d)]
  {X : Type*} [TopologicalSpace X] {T : TriangulationB X} (Z : T.Cylinder) {o : T.Orientation 3}
  (ε : Z.Orientation o)
  (h2 : ∀ t : Z.toTriangulationB.Simplex 3,
    Nat.card {s : Z.toTriangulationB.Simplex 4 // t.1 ⊆ s.1} ≤ 2)

include hθ hend h2 in
open Classical in
/-- **The matrices of a change of the bases at the two ends are inverse to each other.** -/
theorem transpose_changeMatrix_mul_changeMatrix :
    (changeMatrix (endCoeff θ S Z ε B B' Z.bottom Z.bottom_mem)).transpose *
      changeMatrix (endCoeff θ S Z ε B B' Z.top Z.top_mem) = 1 := by
  have hone : ∀ s : State T ι, (1 : Matrix (State T ι) (State T ι) k) s s = 1 :=
    Matrix.one_apply_eq
  have hzero : ∀ s t : State T ι, s ≠ t → (1 : Matrix (State T ι) (State T ι) k) s t = 0 :=
    fun _ _ => Matrix.one_apply_ne
  have : ∀ a b c d, Fintype (ι' a b c d) := fun _ _ _ _ => Fintype.ofFinite _
  have := Fintype.ofFinite I
  have : Fintype T.complex.toPreAbstractSimplicialComplex.OrdTriangle := Fintype.ofFinite _
  have : Fintype T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron := Fintype.ofFinite _
  have key : ∀ (l : T.complex.toPreAbstractSimplicialComplex.OrdTriangle → I)
      (τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron)
      (i j : ι (l τ.face3) (l τ.face1) (l τ.face2) (l τ.face0)),
      ∑ m : ι' (l τ.face3) (l τ.face1) (l τ.face2) (l τ.face0),
        endCoeff θ S Z ε B B' Z.bottom Z.bottom_mem τ
            ⟨(l τ.face3, l τ.face1, l τ.face2, l τ.face0), m⟩
            ⟨(l τ.face3, l τ.face1, l τ.face2, l τ.face0), i⟩ *
          endCoeff θ S Z ε B B' Z.top Z.top_mem τ
            ⟨(l τ.face3, l τ.face1, l τ.face2, l τ.face0), m⟩
            ⟨(l τ.face3, l τ.face1, l τ.face2, l τ.face0), j⟩ = if i = j then 1 else 0 := by
    intro l τ i j
    have h := sum_basisCoeff_mul_dualCoeff hθ hend B B'
      (l τ.face3, l τ.face1, l τ.face2, l τ.face0)
    have he := exists_isBasisFace_top_iff Z ε h2 τ
    simp only [endCoeff]
    by_cases hb : ∃ ξ, IsBasisFace (IsPositiveSimplex Z ε ξ)
        (mapTetrahedron Z.bottom Z.bottom_mem τ) ξ
    · rw [if_pos hb, if_neg (mt he.1 (not_not.2 hb))]
      exact h i j
    · rw [if_neg hb, if_pos (he.2 hb)]
      exact (Finset.sum_congr rfl fun m _ => mul_comm _ _).trans ((h j i).trans
        (if_congr eq_comm rfl rfl))
  ext ⟨l, β⟩ ⟨l', γ⟩
  rw [Matrix.mul_apply, sum_states]
  simp only [Matrix.transpose_apply, changeMatrix, Matrix.of_apply]
  by_cases h : l = l'
  · subst h
    rw [Finset.sum_eq_single l (fun l' _ hne => by simp [hne]) (by simp)]
    simp only [if_true, finprod_eq_prod_of_fintype, ← Finset.prod_mul_distrib]
    refine (Fintype.prod_sum _).symm.trans
      ((Finset.prod_congr rfl fun τ _ => key l τ (β τ) (γ τ)).trans ?_)
    by_cases hβ : β = γ
    · subst hβ
      simp [hone]
    · obtain ⟨τ, hτ⟩ := Function.ne_iff.1 hβ
      rw [hzero _ _ fun e => hβ (eq_of_heq (Sigma.mk.inj_iff.1 e).2)]
      exact Finset.prod_eq_zero (Finset.mem_univ τ) (if_neg hτ)
  · rw [hzero _ _ fun e => h (congrArg Sigma.fst e)]
    refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases hm : m = l
    · rw [if_neg fun e => h (hm.symm.trans e), mul_zero]
    · rw [if_neg hm, zero_mul]

include hθ hend h2 in
/-- **A state sum that is idempotent for some bases is idempotent for all.** -/
theorem isIdempotentElem_cylinderOperator_of_bases [∀ a b c d, Finite (ι a b c d)]
    (h : IsIdempotentElem (cylinderOperator k θ S B Z ε)) :
    IsIdempotentElem (cylinderOperator k θ S B' Z ε) := by
  classical
  rw [IsIdempotentElem, cylinderOperator_eq_changeMatrix_mul hθ hend B B' Z ε h2, Matrix.mul_assoc,
    ← Matrix.mul_assoc (Matrix.transpose _), ← Matrix.mul_assoc (Matrix.transpose _),
    transpose_changeMatrix_mul_changeMatrix hθ hend B B' Z ε h2, Matrix.one_mul,
    ← Matrix.mul_assoc, Matrix.mul_assoc (changeMatrix _), h.eq]

end LatticeConjectures
