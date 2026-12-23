import Canon.Lemmas.FurtherTheory.DefectTQFT.ColourSystem
import Canon.Lemmas.FurtherTheory.TuraevViro.Coordinates
import Canon.Lemmas.FurtherTheory.TuraevViro.SumColourings

/-!
# The state sums of triangulated bordisms in other bases

The state sums of triangulated bordisms are written in bases of the state spaces of the triangles.
In other bases they compute the same theory.

* `FurtherTheory.basisCoordinates`: the state sums in given bases.
* `FurtherTheory.basisChange`: the change of bases.
-/

open CategoryTheory MonoidalCategory DefectTQFT PreAbstractSimplicialComplex TensorCat
open FurtherTheory.StateSumBases
open scoped Matrix

universe u v u₁ w

noncomputable section

namespace FurtherTheory

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]
  {n : ℕ} (S : Fin n → {Y : C // IsSimpleObject k Y})

/-- The colourings of triangulated surfaces and the state sums in given bases. -/
def basisCoordinates (b : TriangleBases k C) : Coordinates k where
  Index τ := Colouring k S τ.toTriangulation.complex.toPreAbstractSimplicialComplex
    fun _ => Finset.univ
  fintype _ := inferInstance
  matrix {_ _ _ τ₁ τ₂} t := stateSumIn S b Finset.univ
    t.toTriangulation.complex.toPreAbstractSimplicialComplex (fun _ => Finset.univ)
    (t.toTriangulation.signedOrderings fun s => -t.sign s)
    τ₁.toTriangulation.complex.toPreAbstractSimplicialComplex (fun _ => Finset.univ) t.inVertex
    τ₂.toTriangulation.complex.toPreAbstractSimplicialComplex (fun _ => Finset.univ) t.outVertex
  IsSum f₁ f₂ a b c := Restricts f₁ c a ∧ Restricts f₂ c b

variable {S}

/-- The change of bases of an end in the other direction. -/
theorem transpose_baseChange {V : Type} [LinearOrder V] [Fintype V]
    {L : PreAbstractSimplicialComplex V} {A : L.OrdEdge → Finset (Fin n)}
    (b b' : TriangleBases k C) (Q Q' : L.OrdTriangle → Prop) (h : ∀ t, Q t ↔ ¬ Q' t) :
    (baseChange b b' Q : Matrix (Colouring k S L A) (Colouring k S L A) k)ᵀ =
      baseChange b' b Q' := by
  classical
  ext ⟨ℓ, s⟩ ⟨ℓ', s'⟩
  rw [Matrix.transpose_apply, baseChange, baseChange]
  by_cases hcd : ℓ = ℓ'
  · subst hcd
    rw [if_pos rfl, if_pos rfl]
    refine finprod_congr fun t => ?_
    by_cases hQ : Q' t
    · rw [if_pos hQ, if_neg fun hQ' => (h t).1 hQ' hQ]
    · rw [if_neg hQ, if_pos ((h t).2 hQ)]
  · rw [if_neg hcd, if_neg (Ne.symm hcd)]

/-- The triangles of a triangulated surface whose sign is positive. -/
def IsPositiveTriangle {X : BordismB.ClosedOrientedManifold 2} (τ : OrderedTriangulation X)
    (r : τ.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdTriangle) : Prop :=
  τ.sign (triangleSimplex r) = 1

open Classical in
/-- The change of bases for the functions on the colourings of a triangulated surface. -/
def basesEquiv (b b' : TriangleBases k C) {X : BordismB.ClosedOrientedManifold 2}
    (τ : OrderedTriangulation X) :
    (Colouring k S τ.toTriangulation.complex.toPreAbstractSimplicialComplex
        (fun _ => Finset.univ) → k) ≃ₗ[k]
      (Colouring k S τ.toTriangulation.complex.toPreAbstractSimplicialComplex
        (fun _ => Finset.univ) → k) :=
  LinearEquiv.ofLinearMap (Matrix.mulVecLin (baseChange b b' (IsPositiveTriangle τ)))
    (Matrix.mulVecLin (baseChange b' b (IsPositiveTriangle τ)))
    (by rw [← Matrix.mulVecLin_mul, baseChange_mul_baseChange, Matrix.mulVecLin_one])
    (by rw [← Matrix.mulVecLin_mul, baseChange_mul_baseChange, Matrix.mulVecLin_one])

section Sum

variable {X Y : BordismB.ClosedOrientedManifold 2} {τ₁ : OrderedTriangulation X}
  {τ₂ : OrderedTriangulation Y} {τ : OrderedTriangulation (X ⊗ Y)}
  {f₁ : Fin τ₁.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices}
  {f₂ : Fin τ₂.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices}

/-- The change of bases of a disjoint union is the product of those of the parts. -/
theorem baseChange_sum (h : τ.IsSum τ₁ τ₂ f₁ f₂) (b b' : TriangleBases k C)
    (c c' : Colouring k S τ.toTriangulation.complex.toPreAbstractSimplicialComplex
      fun _ => Finset.univ) :
    baseChange b b' (IsPositiveTriangle τ) c c' =
      baseChange b b' (IsPositiveTriangle τ₁) (restrictEnd (isSubtriangulation_inl h).isEnd c)
          (restrictEnd (isSubtriangulation_inl h).isEnd c') *
        baseChange b b' (IsPositiveTriangle τ₂) (restrictEnd (isSubtriangulation_inr h).isEnd c)
          (restrictEnd (isSubtriangulation_inr h).isEnd c') := by
  classical
  set h₁ := (isSubtriangulation_inl h).isEnd
  set h₂ := (isSubtriangulation_inr h).isEnd
  obtain ⟨ℓ, s⟩ := c
  obtain ⟨ℓ', s'⟩ := c'
  by_cases hcd : ℓ = ℓ'
  swap
  · have hne : ¬ ((fun e => ℓ (endEdge h₁ e)) = (fun e => ℓ' (endEdge h₁ e)) ∧
        (fun e => ℓ (endEdge h₂ e)) = fun e => ℓ' (endEdge h₂ e)) := fun ⟨e₁, e₂⟩ => hcd <|
      funext fun e => by
        rcases (StateSum.isUnion_edge (isGluing_sum h)).cover e with ⟨r, rfl⟩ | ⟨r, rfl⟩
        exacts [congrFun e₁ r, congrFun e₂ r]
    refine (if_neg hcd).trans (Eq.symm ?_)
    rcases not_and_or.1 hne with hn | hn
    · exact mul_eq_zero_of_left (if_neg hn) _
    · exact mul_eq_zero_of_right _ (if_neg hn)
  subst hcd
  have : Finite τ₁.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdTriangle :=
    Subtype.finite
  have : Finite τ₂.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdTriangle :=
    Subtype.finite
  let _ := Fintype.ofFinite τ₁.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdTriangle
  let _ := Fintype.ofFinite τ₂.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdTriangle
  let e : τ₁.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdTriangle ⊕
      τ₂.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdTriangle ≃
      τ.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdTriangle :=
    Equiv.ofBijective (Sum.elim h₁.triangle h₂.triangle)
      ⟨h₁.triangle_injective.sumElim h₂.triangle_injective fun r₁ r₂ hr =>
        ne_of_isSum h _ _ (congrArg (fun t => t.1.1) hr), fun t => by
          rcases (StateSum.isUnion_triangle (isGluing_sum h)).cover t with ⟨r, rfl⟩ | ⟨r, rfl⟩
          exacts [⟨Sum.inl r, rfl⟩, ⟨Sum.inr r, rfl⟩]⟩
  refine (if_pos rfl).trans (((finprod_comp_equiv e).symm.trans
    (finprod_eq_prod_of_fintype _)).trans ?_)
  rw [Fintype.prod_sum_type]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine Eq.trans ?_ ((if_pos rfl).trans (finprod_eq_prod_of_fintype _)).symm
    refine Finset.prod_congr rfl fun r _ => if_congr ?_ rfl rfl
    change τ.sign (triangleSimplex (h₁.triangle r)) = 1 ↔ τ₁.sign (triangleSimplex r) = 1
    rw [triangleSimplex_triangle (isSubtriangulation_inl h), (sign_simplex_sum h).1]
  · refine Eq.trans ?_ ((if_pos rfl).trans (finprod_eq_prod_of_fintype _)).symm
    refine Finset.prod_congr rfl fun r _ => if_congr ?_ rfl rfl
    change τ.sign (triangleSimplex (h₂.triangle r)) = 1 ↔ τ₂.sign (triangleSimplex r) = 1
    rw [triangleSimplex_triangle (isSubtriangulation_inr h), (sign_simplex_sum h).2]

end Sum

variable (S) in
/-- **Change of bases** for the Turaev–Viro theory. -/
def basisChange (b b' : TriangleBases k C) :
    Coordinates.Change (basisCoordinates S b) (basisCoordinates S b') where
  toEquiv τ := basesEquiv b b' τ
  matrix_mulVec {_ _ _ τ₁ τ₂} t (F : Colouring k S _ _ → k) := by
    classical
    have h := stateSumIn_eq_mul (S := S)
      (K := t.toTriangulation.complex.toPreAbstractSimplicialComplex) (A := fun _ => Finset.univ)
      (K₀ := τ₁.toTriangulation.complex.toPreAbstractSimplicialComplex) (A₀ := fun _ => Finset.univ)
      (K₁ := τ₂.toTriangulation.complex.toPreAbstractSimplicialComplex) (A₁ := fun _ => Finset.univ)
      b b' Finset.univ (isOrientedWithEnds (t := t))
    rw [transpose_baseChange b b' _ (IsPositiveTriangle τ₁) exists_isInput_in,
      show (fun s => ∃ σ, IsInput _ σ _) = IsPositiveTriangle τ₂ from
        funext fun s => propext (exists_isInput_out s)] at h
    refine (congrArg (· *ᵥ basesEquiv b b' τ₁ F) h).trans ?_
    refine (Matrix.mulVec_mulVec F _ (baseChange b b' (IsPositiveTriangle τ₁))).trans ?_
    rw [Matrix.mul_assoc, baseChange_mul_baseChange, Matrix.mul_one]
    exact (Matrix.mulVec_mulVec F _ _).symm
  one τ c := by
    classical
    have : IsEmpty (𝟙_ (BordismB.ClosedOrientedManifold 2)).carrier :=
      inferInstanceAs (IsEmpty (BordismB.ClosedOrientedManifold.empty 2).carrier)
    have hs : ∀ d, IsEmpty (τ.toTriangulation.Simplex d) := fun d =>
      ⟨fun s => isEmptyElim (s.toSingular stdSimplex.barycenter)⟩
    have he : IsEmpty τ.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdEdge :=
      ⟨fun e => (hs 1).elim (τ.toTriangulation.ordEdgeEquiv e)⟩
    have ht : IsEmpty τ.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdTriangle :=
      ⟨fun t => (hs 2).elim (triangleSimplex t)⟩
    have : Subsingleton ((basisCoordinates S b).Index τ) := ⟨fun ⟨ℓ, s⟩ ⟨ℓ', s'⟩ => by
      obtain rfl : ℓ = ℓ' := Subsingleton.elim _ _
      exact congrArg _ (Subsingleton.elim _ _)⟩
    exact (Fintype.sum_subsingleton (ι := (basisCoordinates S b).Index τ) _ c).trans
      ((mul_one _).trans ((if_pos rfl).trans (finprod_of_isEmpty _)))
  mul {X Y τ₁ τ₂ τ f₁ f₂} h (F₁ : Colouring k S _ _ → k) (F₂ : Colouring k S _ _ → k)
      (F : Colouring k S _ _ → k) hF a a' (c : Colouring k S _ _) hc := by
    obtain ⟨rfl, rfl⟩ : restrictEnd (isSubtriangulation_inl h).isEnd c = a ∧
        restrictEnd (isSubtriangulation_inr h).isEnd c = a' :=
      ⟨(restricts_iff_restrictEnd_eq _ _ _).1 hc.1, (restricts_iff_restrictEnd_eq _ _ _).1 hc.2⟩
    refine Eq.trans ?_ (Fintype.sum_mul_sum _ _).symm
    refine Eq.trans ?_ (Fintype.sum_prod_type' _)
    refine Fintype.sum_equiv (Equiv.ofBijective _ (bijective_restrictEnd k S h)) _ _ fun d => ?_
    refine (congrArg₂ (· * ·) (baseChange_sum h b b' c d) (hF _ _ d
      ⟨(restricts_iff_restrictEnd_eq _ _ _).2 rfl,
        (restricts_iff_restrictEnd_eq _ _ _).2 rfl⟩)).trans (mul_mul_mul_comm _ _ _ _)

end FurtherTheory

end
