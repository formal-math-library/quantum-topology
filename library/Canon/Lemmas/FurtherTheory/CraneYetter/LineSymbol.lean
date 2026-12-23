/-
The 15j symbols of graded lines whose braiding is a bicharacter.
-/
import Canon.Lemmas.CraneYetter.VecGTrivial

/-!
# The 15j symbols of graded lines with a bicharacter as braiding

Let `ζ = (1, c)` be an abelian 3-cocycle with trivial associator on an abelian group `G`, so that
the braiding `c` of the graded vector spaces is a bicharacter.  Between tensor products of lines
every morphism is a scalar, the inward dumbbell of a tetrahedron and the left mate of the outward
one have inverse scalars, and the symbol of a 4-simplex `0 < 1 < 2 < 3 < 4` is the product of the
scalars of its dumbbells and of the crossings `c(g₁₂₃, g₀₃₄) c(g₁₂₃, g₁₃₄)⁻¹` of the strand of the
triangle `123`, all inverted when the 4-simplex is negative.

## Main results

* `FurtherTheory.LineStateSum.symbol_line`: the symbol.
-/

universe u v

open CategoryTheory MonoidalCategory Module groupCohomology groupCohomology.mulAbelianCocycles₃
open TensorCat TensorCat.VecG PreAbstractSimplicialComplex CraneYetter CraneYetter.fifteenJ

namespace FurtherTheory.LineStateSum

attribute [local instance] uniqueLineTensor

/- The state sum takes the left dual of a right dual to be the object itself. -/
attribute [local instance high] hasLeftDualRightDual

section Lines

variable {k : Type u} [Field k] {G : Type v} [CommGroup G] {ζ : mulAbelianCocycles₃ G kˣ}
  {X Y Z : VecG k (toCocycle ζ)} [Unique X.ι] [Unique Y.ι]

/-- The associator of lines has scalar `1` when the associator of the cocycle is trivial. -/
theorem lineScalar_associator_hom (hζ : ∀ a b c, ζ.1.1 a b c = 1) [Unique Z.ι] :
    lineScalar (α_ X Y Z).hom = 1 := by
  rw [lineScalar, mat_associator_hom, if_pos (Subsingleton.elim _ _)]
  exact congrArg Units.val (hζ _ _ _)

/-- The inverse associator of lines has scalar `1` when the associator is trivial. -/
theorem lineScalar_associator_inv (hζ : ∀ a b c, ζ.1.1 a b c = 1) [Unique Z.ι] :
    lineScalar (α_ X Y Z).inv = 1 := by
  have h := lineScalar_comp (α_ X Y Z).hom (α_ X Y Z).inv
  rwa [Iso.hom_inv_id, lineScalar_id, lineScalar_associator_hom hζ, one_mul, eq_comm] at h

/-- The braiding of two lines has the scalar `c` of their degrees. -/
theorem lineScalar_braiding_hom :
    lineScalar (β_ X Y).hom = (ζ.1.2 (X.deg default) (Y.deg default) : k) := by
  change lineScalar (braidingIso ζ.1.2 X Y).hom = _
  rw [lineScalar, braidingIso_hom, mat_mono_apply, if_pos (Subsingleton.elim _ _)]
  rfl

/-- The inverse of the braiding of two lines has the inverse scalar. -/
theorem lineScalar_braiding_inv :
    lineScalar (β_ X Y).inv = ((ζ.1.2 (X.deg default) (Y.deg default))⁻¹ : kˣ) := by
  have h := lineScalar_comp (β_ X Y).hom (β_ X Y).inv
  rw [Iso.hom_inv_id, lineScalar_id, lineScalar_braiding_hom] at h
  rw [Units.val_inv_eq_inv_val]
  exact eq_inv_of_mul_eq_one_right h.symm

/-- The scalar of the trace of an endomorphism of a line. -/
theorem endScalar_ribbonTrace_line (f : X ⟶ X) :
    endScalar k (ribbonTrace (twist ζ) f) = lineScalar f := by
  rw [ribbonTrace_twist, endScalar_smul_id k (id_unit_ne_zero _), Matrix.trace,
    Fintype.sum_unique]
  rfl

/-- A line has dimension `1`. -/
theorem ribbonScalarDim_line : ribbonScalarDim k (twist ζ) X = 1 :=
  (endScalar_ribbonTrace_line (𝟙 X)).trans (lineScalar_id X)

end Lines

section Network

variable {k : Type u} [Field k] {G : Type v} [CommGroup G] {ζ : mulAbelianCocycles₃ G kˣ}
  {X₀₃₄ X₀₂₃ X₀₁₂ X₀₁₃ X₁₂₃ X₀₁₄ X₁₃₄ X₁₂₄ X₂₃₄ X₀₂₄ : VecG k (toCocycle ζ)}
  [Unique X₀₃₄.ι] [Unique X₀₂₃.ι] [Unique X₀₁₂.ι] [Unique X₀₁₃.ι] [Unique X₁₂₃.ι]
  [Unique X₀₁₄.ι] [Unique X₁₃₄.ι] [Unique X₁₂₄.ι] [Unique X₂₃₄.ι] [Unique X₀₂₄.ι]

/-- The scalar of the closed network of lines is the product of those of its five morphisms and
of the two crossings of the strand of the triangle `123`. -/
theorem lineScalar_network (hζ : ∀ a b c, ζ.1.1 a b c = 1)
    (u₄ : X₀₁₂ ⊗ X₀₂₃ ⟶ X₀₁₃ ⊗ X₁₂₃) (u₂ : X₀₁₃ ⊗ X₀₃₄ ⟶ X₀₁₄ ⊗ X₁₃₄)
    (u₀ : X₁₂₃ ⊗ X₁₃₄ ⟶ X₁₂₄ ⊗ X₂₃₄) (d₃ : (X₀₁₂ ⊗ X₀₂₄)ᘁ ⟶ (X₀₁₄ ⊗ X₁₂₄)ᘁ)
    (d₁ : (X₀₂₃ ⊗ X₀₃₄)ᘁ ⟶ (X₀₂₄ ⊗ X₂₃₄)ᘁ) :
    endScalar k (network (twist ζ) u₄ u₂ u₀ d₃ d₁) =
      lineScalar u₄ * lineScalar u₂ * lineScalar u₀ *
        lineScalar (X := X₀₁₄ ⊗ X₁₂₄) (Y := X₀₁₂ ⊗ X₀₂₄) (ᘁd₃) *
        lineScalar (X := X₀₂₄ ⊗ X₂₃₄) (Y := X₀₂₃ ⊗ X₀₃₄) (ᘁd₁) *
        ((ζ.1.2 (X₁₂₃.deg default) (X₀₃₄.deg default) *
          (ζ.1.2 (X₁₂₃.deg default) (X₁₃₄.deg default))⁻¹ : kˣ) : k) := by
  have key : ∀ (e₃ : X₀₁₄ ⊗ X₁₂₄ ⟶ X₀₁₂ ⊗ X₀₂₄) (e₁ : X₀₂₄ ⊗ X₂₃₄ ⟶ X₀₂₃ ⊗ X₀₃₄),
      endScalar k (ribbonTrace (twist ζ)
        ((α_ X₀₁₂ X₀₂₃ X₀₃₄).inv ≫ u₄ ▷ X₀₃₄ ≫ (α_ X₀₁₃ X₁₂₃ X₀₃₄).hom ≫
          X₀₁₃ ◁ (β_ X₁₂₃ X₀₃₄).hom ≫ (α_ X₀₁₃ X₀₃₄ X₁₂₃).inv ≫ u₂ ▷ X₁₂₃ ≫
          (α_ X₀₁₄ X₁₃₄ X₁₂₃).hom ≫ X₀₁₄ ◁ (β_ X₁₂₃ X₁₃₄).inv ≫ X₀₁₄ ◁ u₀ ≫
          (α_ X₀₁₄ X₁₂₄ X₂₃₄).inv ≫ e₃ ▷ X₂₃₄ ≫ (α_ X₀₁₂ X₀₂₄ X₂₃₄).hom ≫ X₀₁₂ ◁ e₁)) =
        lineScalar u₄ * lineScalar u₂ * lineScalar u₀ * lineScalar e₃ * lineScalar e₁ *
        ((ζ.1.2 (X₁₂₃.deg default) (X₀₃₄.deg default) *
          (ζ.1.2 (X₁₂₃.deg default) (X₁₃₄.deg default))⁻¹ : kˣ) : k) := by
    intro e₃ e₁
    rw [endScalar_ribbonTrace_line]
    simp only [lineScalar_comp, lineScalar_whiskerLeft, lineScalar_whiskerRight,
      lineScalar_associator_hom hζ, lineScalar_associator_inv hζ, lineScalar_braiding_hom,
      lineScalar_braiding_inv, one_mul, Units.val_mul]
    ring
  exact key (ᘁd₃) (ᘁd₁)

/-- The scalar of the mirror image of the closed network of lines is the product of those of
its five morphisms and of the inverses of the two crossings. -/
theorem lineScalar_networkMirror (hζ : ∀ a b c, ζ.1.1 a b c = 1)
    (u₁ : X₀₂₃ ⊗ X₀₃₄ ⟶ X₀₂₄ ⊗ X₂₃₄)
    (u₃ : X₀₁₂ ⊗ X₀₂₄ ⟶ X₀₁₄ ⊗ X₁₂₄) (d₀ : (X₁₂₃ ⊗ X₁₃₄)ᘁ ⟶ (X₁₂₄ ⊗ X₂₃₄)ᘁ)
    (d₂ : (X₀₁₃ ⊗ X₀₃₄)ᘁ ⟶ (X₀₁₄ ⊗ X₁₃₄)ᘁ) (d₄ : (X₀₁₂ ⊗ X₀₂₃)ᘁ ⟶ (X₀₁₃ ⊗ X₁₂₃)ᘁ) :
    endScalar k (networkMirror (twist ζ) u₁ u₃ d₀ d₂ d₄) =
      lineScalar u₁ * lineScalar u₃ *
        lineScalar (X := X₁₂₄ ⊗ X₂₃₄) (Y := X₁₂₃ ⊗ X₁₃₄) (ᘁd₀) *
        lineScalar (X := X₀₁₄ ⊗ X₁₃₄) (Y := X₀₁₃ ⊗ X₀₃₄) (ᘁd₂) *
        lineScalar (X := X₀₁₃ ⊗ X₁₂₃) (Y := X₀₁₂ ⊗ X₀₂₃) (ᘁd₄) *
        (((ζ.1.2 (X₁₂₃.deg default) (X₀₃₄.deg default) *
          (ζ.1.2 (X₁₂₃.deg default) (X₁₃₄.deg default))⁻¹)⁻¹ : kˣ) : k) := by
  have key : ∀ (e₀ : X₁₂₄ ⊗ X₂₃₄ ⟶ X₁₂₃ ⊗ X₁₃₄) (e₂ : X₀₁₄ ⊗ X₁₃₄ ⟶ X₀₁₃ ⊗ X₀₃₄)
      (e₄ : X₀₁₃ ⊗ X₁₂₃ ⟶ X₀₁₂ ⊗ X₀₂₃),
      endScalar k (ribbonTrace (twist ζ)
        (X₀₁₂ ◁ u₁ ≫ (α_ X₀₁₂ X₀₂₄ X₂₃₄).inv ≫ u₃ ▷ X₂₃₄ ≫ (α_ X₀₁₄ X₁₂₄ X₂₃₄).hom ≫
          X₀₁₄ ◁ e₀ ≫ X₀₁₄ ◁ (β_ X₁₂₃ X₁₃₄).hom ≫ (α_ X₀₁₄ X₁₃₄ X₁₂₃).inv ≫
          e₂ ▷ X₁₂₃ ≫ (α_ X₀₁₃ X₀₃₄ X₁₂₃).hom ≫ X₀₁₃ ◁ (β_ X₁₂₃ X₀₃₄).inv ≫
          (α_ X₀₁₃ X₁₂₃ X₀₃₄).inv ≫ e₄ ▷ X₀₃₄ ≫ (α_ X₀₁₂ X₀₂₃ X₀₃₄).hom)) =
        lineScalar u₁ * lineScalar u₃ * lineScalar e₀ * lineScalar e₂ * lineScalar e₄ *
        (((ζ.1.2 (X₁₂₃.deg default) (X₀₃₄.deg default) *
          (ζ.1.2 (X₁₂₃.deg default) (X₁₃₄.deg default))⁻¹)⁻¹ : kˣ) : k) := by
    intro e₀ e₂ e₄
    rw [endScalar_ribbonTrace_line]
    simp only [lineScalar_comp, lineScalar_whiskerLeft, lineScalar_whiskerRight,
      lineScalar_associator_hom hζ, lineScalar_associator_inv hζ, lineScalar_braiding_hom,
      lineScalar_braiding_inv, one_mul, mul_one, Units.val_mul, mul_inv, inv_inv]
    ring
  rw [networkMirror_eq _ (isRibbon_twist _)]
  exact key (ᘁd₀) (ᘁd₂) (ᘁd₄)

end Network

section Symbol

variable {k : Type u} [Field k] {G : Type v} [CommGroup G] {ζ : mulAbelianCocycles₃ G kˣ}
  {L : Type*} (S : L → VecG k (toCocycle ζ)) [∀ a, Unique (S a).ι]
  {ι : L → L → L → Type*} (B : ∀ a b c : L, Basis (ι a b c) k (S a ⊗ S b ⟶ S c))
  {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V} (c : Colouring K L ι)

omit [∀ a, Unique (S a).ι] in
/-- The space of morphisms between two lines has a basis of at most one member. -/
theorem subsingleton_index_line {X Y : VecG k (toCocycle ζ)} [Unique X.ι] [Unique Y.ι]
    {κ : Type*} (b : Basis κ k (X ⟶ Y)) : Subsingleton κ := by
  refine ⟨fun i j => ?_⟩
  by_contra hij
  have heq : lineScalar (b j) • b i = lineScalar (b i) • b j := hom_ext_lineScalar (by
    unfold lineScalar
    rw [mat_smul, mat_smul]
    exact mul_comm _ _)
  have h := congrArg (fun f => b.repr f i) heq
  simp only [map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne hij, smul_eq_mul, mul_one, mul_zero] at h
  exact b.ne_zero j (hom_ext_lineScalar h)

include B in
/-- A basis vector of a coupling space of lines is an isomorphism. -/
theorem isIso_basis_line (a b d : L) (i : ι a b d) : IsIso (B a b d i) :=
  isIso_of_lineScalar_ne_zero fun h => (B a b d).ne_zero i (hom_ext_lineScalar h)

/-- The inward dumbbell followed by the left mate of the outward dumbbell has scalar `1`. -/
theorem lineScalar_inward_mul_outward (τ : K.OrdTetrahedron) :
    lineScalar (inward k S B c τ) *
        lineScalar (X := S (c.face τ.face2) ⊗ S (c.face τ.face0))
          (Y := S (c.face τ.face3) ⊗ S (c.face τ.face1)) (ᘁ(outward k S B c τ)) =
      1 := by
  have := fun a b d => subsingleton_index_line (B a b d)
  rw [← lineScalar_comp, inward_comp_outward k S B c (isIso_basis_line S B) τ, lineScalar_id]

/-- The scalar of the inward dumbbell of a tetrahedron, a unit of the field. -/
noncomputable def lineRatio (τ : K.OrdTetrahedron) : kˣ :=
  Units.mk0 (lineScalar (inward k S B c τ))
    (left_ne_zero_of_mul_eq_one (lineScalar_inward_mul_outward S B c τ))

/-- The scalar of the left mate of the outward dumbbell is the inverse ratio. -/
theorem lineScalar_outward (τ : K.OrdTetrahedron) :
    lineScalar (X := S (c.face τ.face2) ⊗ S (c.face τ.face0))
        (Y := S (c.face τ.face3) ⊗ S (c.face τ.face1)) (ᘁ(outward k S B c τ)) =
      (((lineRatio S B c τ)⁻¹ : kˣ) : k) := by
  rw [Units.val_inv_eq_inv_val]
  exact eq_inv_of_mul_eq_one_right (lineScalar_inward_mul_outward S B c τ)

/-- The crossings of the strand of the triangle `123` of a 4-simplex `0 < 1 < 2 < 3 < 4`, for a
family `g` of degrees on the triangles: `c(g₁₂₃, g₀₃₄) c(g₁₂₃, g₁₃₄)⁻¹`. -/
def strandCrossing (ζ : mulAbelianCocycles₃ G kˣ) (g : K.OrdTriangle → G)
    (ξ : K.OrdFourSimplex) : kˣ :=
  ζ.1.2 (g ξ.face0.face3) (g ξ.face2.face1) * (ζ.1.2 (g ξ.face0.face3) (g ξ.face0.face1))⁻¹

open Classical in
/-- **The symbol of a 4-simplex of graded lines.**  It is the alternating product of the scalars
of its dumbbells times the crossings of the strand of the triangle `123`; both are inverted for a
negative 4-simplex. -/
theorem symbol_line (hζ : ∀ a b c, ζ.1.1 a b c = 1) (ξ : K.OrdFourSimplex) (positive : Prop) :
    fifteenJ.symbol k (twist ζ) S B c ξ positive =
      ((if positive then
          lineRatio S B c ξ.face4 * lineRatio S B c ξ.face2 * lineRatio S B c ξ.face0 *
            (lineRatio S B c ξ.face3)⁻¹ * (lineRatio S B c ξ.face1)⁻¹
        else (lineRatio S B c ξ.face4 * lineRatio S B c ξ.face2 * lineRatio S B c ξ.face0 *
            (lineRatio S B c ξ.face3)⁻¹ * (lineRatio S B c ξ.face1)⁻¹)⁻¹ : kˣ) : k) *
        ((if positive then strandCrossing ζ (fun σ => (S (c.face σ)).deg default) ξ
          else (strandCrossing ζ (fun σ => (S (c.face σ)).deg default) ξ)⁻¹ : kˣ) : k) := by
  unfold fifteenJ.symbol
  split_ifs with h
  · refine (lineScalar_network hζ _ _ _ _ _).trans ?_
    have h3 := lineScalar_outward S B c ξ.face3
    have h1 := lineScalar_outward S B c ξ.face1
    refine (congrArg (· * _) (congrArg₂ (· * ·) (congrArg (_ * ·) h3) h1)).trans ?_
    change (lineRatio S B c ξ.face4 : k) * (lineRatio S B c ξ.face2 : k) *
      (lineRatio S B c ξ.face0 : k) * _ * _ *
        ((strandCrossing ζ (fun σ => (S (c.face σ)).deg default) ξ : kˣ) : k) = _
    push_cast
    ring
  · refine (lineScalar_networkMirror hζ _ _ _ _ _).trans ?_
    have h0 := lineScalar_outward S B c ξ.face0
    have h2 := lineScalar_outward S B c ξ.face2
    have h4 := lineScalar_outward S B c ξ.face4
    refine (congrArg (· * _)
      (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg (_ * ·) h0) h2) h4)).trans ?_
    change (lineRatio S B c ξ.face1 : k) * (lineRatio S B c ξ.face3 : k) * _ * _ * _ *
        (((strandCrossing ζ (fun σ => (S (c.face σ)).deg default) ξ)⁻¹ : kˣ) : k) = _
    push_cast
    simp only [mul_inv, inv_inv]
    ring

end Symbol

end FurtherTheory.LineStateSum
