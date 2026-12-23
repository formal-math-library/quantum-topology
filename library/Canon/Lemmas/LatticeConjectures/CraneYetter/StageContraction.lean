/-
The entry of a stage in the split basis as the sum over junctions of the local models.
-/
import Canon.Lemmas.LatticeConjectures.CraneYetter.SideFaces
import Canon.Lemmas.LatticeConjectures.CraneYetter.StageFaces
import Canon.Lemmas.LatticeConjectures.CraneYetter.SymbolModel

/-!
# A stage in the split basis

In the split basis the indices of the upright tetrahedron over a triangle may be replaced by the
bent junctions of the two loops with the labels of the triangle, over the dimension of its label at
the bottom. The symbol over each tetrahedron is then the trace of its local model, conjugated at a
negative tetrahedron and over the dimension of the middle of the dual coupon. So the entry of a
stage is the sum over junctions of the models, up to the dimensions at the negative tetrahedra.

## Main results

* `LatticeConjectures.stageEntry_couponBasis_eq`.
-/

open CategoryTheory MonoidalCategory FusionTheory PreAbstractSimplicialComplex TriangulationB
  TensorCat

universe u v w w'

namespace LatticeConjectures

variable {M : Type u}

/-- A cast index of the split basis has the same middle label. -/
theorem castIndex_fst [Fintype M] [DecidableEq M] {T : FusionTheory M} {a b c d a' b' c' d' : M}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d') (i : splitIndex T a b c d) :
    (castIndex (ι := splitIndex T) ha hb hc hd i).1 = i.1 := by
  subst ha hb hc hd
  rfl

variable [Fintype M] [DecidableEq M] {T : FusionTheory M} {X : Type w'} [TopologicalSpace X]
  {τ : TriangulationB X} {v : Fin τ.numVertices} {γ β : CraneYetter.State τ (splitIndex T)}
  {j : EdgeAt v → M}

section Junctions

/-- The coupons of a junction over a triangle at `v`. -/
noncomputable def junctionPair (B : T.Braiding) : ∀ t : UprightTriangle v,
    UprightJunction γ β j t → CouponPair T (uprightLabels γ β j t).1 (uprightLabels γ β j t).2.1
      (uprightLabels γ β j t).2.2.1 (uprightLabels γ β j t).2.2.2
  | .inl _ => fun J => firstPair J
  | .inr (.inl _) => fun J => middlePair B J
  | .inr (.inr _) => fun J => lastPair B J

/-- The bent junctions of a triangle have the contraction of the split basis, times the dimension
of its label at the bottom. -/
theorem sum_couponPair_eq_sum_junctionPair (B : T.Braiding) (t : UprightTriangle v)
    (f : _ →ₗ[ℂ] ℂ) (g : _ →ₗ[ℂ] ℂ) :
    ∑ i : splitIndex T (uprightLabels γ β j t).1 (uprightLabels γ β j t).2.1
        (uprightLabels γ β j t).2.2.1 (uprightLabels γ β j t).2.2.2,
      f (couponPair i).1 * g (couponPair i).2 =
    ∑ J : UprightJunction γ β j t, (T.qdim (β.1 t.triangle) : ℂ)⁻¹ *
      (f (junctionPair B t J).1 * g (junctionPair B t J).2) := by
  rw [← Finset.mul_sum, eq_inv_mul_iff_mul_eq₀ (Complex.ofReal_ne_zero.2 (T.qdim_pos _).ne')]
  rcases t with t | t | t
  · exact sum_couponPair_eq_sum_bendFirst _ _ _ _ f g
  · exact sum_couponPair_eq_sum_bendMiddle _ _ _ _ B f g
  · exact sum_couponPair_eq_sum_bendLast _ _ _ _ B f g

end Junctions

/-- A product over the triangles at `v` may be taken by the place of `v` in them. -/
theorem finprod_uprightTriangle (f : τ.complex.toPreAbstractSimplicialComplex.OrdTriangle → ℂ) :
    ∏ᶠ t : UprightTriangle v, f t.triangle = ∏ᶠ t : TriangleAt v, f t.1 :=
  finprod_comp_equiv (uprightTriangleEquiv v) (f := fun t => f t.1)

/-- A value over the dimension of the dual coupon, conjugated at a negative tetrahedron, as a
ratio of the middle dimensions times the oriented value. -/
theorem oriented_ite {q : Bool} {P P' : Prop} [Decidable P] [Decidable P'] (hq : q = true ↔ P')
    (hP : P ↔ P') {b b' g z z' : ℂ} (hb : b' = b) (hb0 : b ≠ 0) (hz : z = z') :
    (if P then b'⁻¹ * z else g⁻¹ * star z) =
      ((if q then 1 else b) / if q then 1 else g) * (b⁻¹ * if P' then z' else star z') := by
  subst hb hz
  simp only [hP, hq]
  split_ifs <;> field_simp

/-- The same when the sign of the four-simplex is opposite to that of the tetrahedron. -/
theorem oriented_ite_not {q : Bool} {P P' : Prop} [Decidable P] [Decidable P']
    (hq : q = true ↔ P') (hP : P ↔ ¬P') {b b' g z z' : ℂ} (hb : b' = b) (hb0 : b ≠ 0)
    (hz : z = z') :
    (if P then g⁻¹ * star z else b'⁻¹ * z) =
      ((if q then 1 else b) / if q then 1 else g) * (b⁻¹ * if P' then z' else star z') := by
  simp only [hP, ite_not]
  exact oriented_ite hq Iff.rfl hb hb0 hz

variable (B : T.Braiding) {o : τ.Orientation 3}
  (G : DualCellulation.Gluing (Tet.{u} τ) (Tri τ) (Edg τ)) (hG : IsGluingOf τ o G)

include hG

/-- At the bent junctions a symbol is the model of its tetrahedron, times at a negative one the
ratio of the middle labels. -/
theorem stageFactor_junctionPair (h : AgreeOff v γ β) (J : ∀ t, UprightJunction γ β j t)
    (a : StarTetrahedron v) :
    stageFactor B o h (fun t => junctionPair B t (J t)) a =
      ((if G.pos ⟨a.tetrahedron⟩ then 1 else (T.qdim (β.2 a.tetrahedron).1 : ℂ)) /
        if G.pos ⟨a.tetrahedron⟩ then 1 else (T.qdim (γ.2 a.tetrahedron).1 : ℂ)) *
      match a with
      | .inl σ => firstStageModel B o h (uprightJunctionEquiv γ β j J) σ
      | .inr (.inl σ) => secondStageModel B o h (uprightJunctionEquiv γ β j J) σ
      | .inr (.inr (.inl σ)) => thirdStageModel B o h (uprightJunctionEquiv γ β j J) σ
      | .inr (.inr (.inr σ)) => fourthStageModel B o h (uprightJunctionEquiv γ β j J) σ := by
  classical
  have hd : ∀ m, (T.qdim m : ℂ) ≠ 0 := fun m => Complex.ofReal_ne_zero.2 (T.qdim_pos m).ne'
  have hneg : ∀ e : ℤˣ, -e = 1 ↔ ¬e = 1 := fun e => by
    rcases Int.units_eq_one_or e with rfl | rfl <;> decide
  have hpos := hG.pos_eq_true_iff ⟨a.tetrahedron⟩
  rcases a with σ | σ | σ | σ
  · exact (theorySymbol_eq_modelTrace₀ B _ _ _ _ _ _).trans (oriented_ite hpos Iff.rfl
      (congrArg (fun m => (T.qdim m : ℂ)) (castIndex_fst _ _ _ _ _)) (hd _) rfl)
  · exact (theorySymbol_eq_modelTrace₁ B _ _ _ _ _ _).trans (oriented_ite_not hpos (hneg _)
      (congrArg (fun m => (T.qdim m : ℂ)) (castIndex_fst _ _ _ _ _)) (hd _) rfl)
  · exact (theorySymbol_eq_modelTrace₂ B _ _ _ _ _ _).trans (oriented_ite hpos Iff.rfl
      (congrArg (fun m => (T.qdim m : ℂ)) (castIndex_fst _ _ _ _ _)) (hd _) rfl)
  · exact (theorySymbol_eq_modelTrace₃ B _ _ _ _ _ _).trans (oriented_ite_not hpos (hneg _)
      (congrArg (fun m => (T.qdim m : ℂ)) (castIndex_fst _ _ _ _ _)) (hd _) rfl)

variable [Fintype (ULift.{u} τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron)]

omit hG in
open DualCellulation in
/-- The ratio of the weights of two states that agree off `v` is a product over the tetrahedra
at `v`. -/
theorem negativeWeight_div_eq_finprod (h : AgreeOff v γ β) :
    negativeWeight τ T G β / negativeWeight τ T G γ =
      ∏ᶠ a : StarTetrahedron v,
        (if G.pos ⟨a.tetrahedron⟩ then 1 else (T.qdim (β.2 a.tetrahedron).1 : ℂ)) /
          if G.pos ⟨a.tetrahedron⟩ then 1 else (T.qdim (γ.2 a.tetrahedron).1 : ℂ) := by
  classical
  have : Finite τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron := Subtype.finite
  have := Fintype.ofFinite (StarTetrahedron v)
  rw [finprod_eq_prod_of_fintype, negativeWeight, negativeWeight, ← Finset.prod_div_distrib]
  refine (Fintype.prod_of_injective (fun a : StarTetrahedron v => (⟨a.tetrahedron⟩ : Tet.{u} τ))
    (fun a b e => StarTetrahedron.tetrahedron_injective (congrArg ULift.down e)) _ _ ?_
    fun a => rfl).symm
  rintro ⟨σ⟩ hσ
  have hv : ∀ a : StarTetrahedron v, a.tetrahedron ≠ σ := fun a e => hσ ⟨a, congrArg ULift.up e⟩
  have hi := congrArg (fun s => s.2.2.2.2.1) (h.index σ
    (fun e => hv (.inl ⟨σ, e⟩) rfl) (fun e => hv (.inr (.inl ⟨σ, e⟩)) rfl)
    (fun e => hv (.inr (.inr (.inl ⟨σ, e⟩))) rfl) fun e => hv (.inr (.inr (.inr ⟨σ, e⟩))) rfl)
  simp only [ComplexState.index] at hi
  simp only [hi]
  split_ifs
  · exact div_one 1
  · exact div_self (Complex.ofReal_ne_zero.2 (T.qdim_pos _).ne')

variable {C : Type w} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [RightRigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {S : M → C} {B} (σ : Skein.Splittings B θ S)

open DualCellulation in
/-- At fixed labels of the new triangles the upright indices give the sum over junctions. -/
theorem mul_finsum_stageSymbols_couponBasis (hC : IsPremodular ℂ θ) (hS : B.IsCoordinatesOf θ S)
    (hend : ∀ (A : C) [Simple A], Module.finrank ℂ (A ⟶ A) = 1) (h : AgreeOff v γ β) :
    (∏ᶠ t : TriangleAt v, (T.qdim (β.1 t.1) : ℂ)) *
        ∑ᶠ w : UprightIndices v γ β j, stageSymbols ℂ θ S σ.couponBasis o h w =
      negativeWeight τ T G β / negativeWeight τ T G γ *
        ∑ᶠ J : StageJunctions v γ β j, stageModels B o h J := by
  classical
  have : Finite τ.complex.toPreAbstractSimplicialComplex.OrdTriangle := Subtype.finite
  have : Finite τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron := Subtype.finite
  have := Fintype.ofFinite τ.complex.toPreAbstractSimplicialComplex.OrdTriangle
  have := Fintype.ofFinite τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron
  have key := finsum_stageSymbols_eq_sum G hG σ hC hS hend h (J := UprightJunction γ β j)
    (fun t _ => (T.qdim (β.1 t.triangle) : ℂ)⁻¹) (junctionPair B)
    (fun t f g => sum_couponPair_eq_sum_junctionPair B t f g)
  rw [key]
  rw [← finsum_comp_equiv (uprightJunctionEquiv γ β j), mul_finsum' _ _ (Set.toFinite _),
    mul_finsum' _ _ (Set.toFinite _)]
  refine finsum_congr fun J => ?_
  rw [finprod_inv_distrib, ← mul_assoc,
    finprod_uprightTriangle (fun t => (T.qdim (β.1 t) : ℂ)),
    mul_inv_cancel₀ (by
      rw [finprod_eq_prod_of_fintype]
      exact Finset.prod_ne_zero_iff.2 fun t _ => Complex.ofReal_ne_zero.2 (T.qdim_pos _).ne'),
    one_mul, finprod_congr (stageFactor_junctionPair B G hG h J), finprod_mul_distrib
      (Set.toFinite _) (Set.toFinite _), ← negativeWeight_div_eq_finprod G h]
  congr 1
  simp only [stageModels, finprod_eq_prod_of_fintype, Fintype.prod_sum_type, mul_assoc]


open DualCellulation in
/-- **The entry of a stage in the split basis** is the sum over junctions of the local models, up
to the dimensions at the negative tetrahedra. -/
theorem stageEntry_couponBasis_eq (hC : IsPremodular ℂ θ) (hS : B.IsCoordinatesOf θ S)
    (hend : ∀ (A : C) [Simple A], Module.finrank ℂ (A ⟶ A) = 1) (v : Fin τ.numVertices)
    (γ β : CraneYetter.State τ (splitIndex T)) :
    stageEntry ℂ θ S σ.couponBasis o v γ β =
      negativeWeight τ T G β / negativeWeight τ T G γ * stageModel B o v γ β := by
  classical
  have : Finite τ.complex.toPreAbstractSimplicialComplex.OrdEdge := Subtype.finite
  have : Finite τ.complex.toPreAbstractSimplicialComplex.OrdTriangle := Subtype.finite
  have : Finite τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron := Subtype.finite
  have hdim : ∀ a, ribbonScalarDim ℂ θ (S a) = (T.qdim a : ℂ) :=
    Skein.ribbonScalarDim_eq_qdim hC hS
  unfold stageEntry stageModel
  split_ifs with h
  swap
  · rw [mul_zero]
  simp only [hdim]
  rw [mul_finsum' _ _ (Set.toFinite _), mul_finsum' _ _ (Set.toFinite _)]
  refine finsum_congr fun j => ?_
  rw [mul_left_comm, mul_left_comm (_ / _), mul_finsum_stageSymbols_couponBasis G hG σ hC hS hend h]

end LatticeConjectures
