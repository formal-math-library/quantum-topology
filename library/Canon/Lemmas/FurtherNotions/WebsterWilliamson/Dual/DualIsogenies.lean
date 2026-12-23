import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.IsogenyWeights
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.DualHomology
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.TorsionKernels
import Canon.Lemmas.StatementNotions.WebsterWilliamson.FibreSums

/-!
# Isogenies from distinguished triangles

If a power of `ℓ` kills the values of a contravariant homological functor on the third object of a
distinguished triangle and on its first negative shift, then the functor takes the first map of the
triangle to an isogeny.

## Main results

* `FurtherNotions.WebsterWilliamson.isogenies_map_op`
* `FurtherNotions.WebsterWilliamson.exists_isogenies_of_extension`: the values on the first and the
  third object, if those on the second one are torsion.
-/

open CategoryTheory Limits MorphismProperty Opposite Pretriangulated WebsterWilliamson
  WebsterWilliamson.ObjectProperty

namespace FurtherNotions.WebsterWilliamson

/-- The distinguished triangle that a triangulated functor makes of a short exact sequence. -/
theorem exists_distTriang_map_single {A D : Type*} [Category* A] [Category* D] [Abelian A]
    [HasDerivedCategory A] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] (G : DerivedCategory.Plus A ⥤ D)
    [G.CommShift ℤ] [G.IsTriangulated] {X Y Z : A} {f : X ⟶ Y} {g : Y ⟶ Z} {w : f ≫ g = 0}
    (h : (ShortComplex.mk f g w).ShortExact) :
    ∃ δ, Triangle.mk (G.map ((DerivedCategory.Plus.singleFunctor A 0).map f))
      (G.map ((DerivedCategory.Plus.singleFunctor A 0).map g)) δ ∈ distTriang D := by
  obtain ⟨δ, hT⟩ := exists_distTriang_single h
  exact ⟨_, G.map_distinguished _ hT⟩

variable {B : Type*} [Category* B] [Abelian B] {ℓ : ℕ}

/-- A map in an exact sequence is an isogeny, if powers of `ℓ` kill the objects before and after
it. -/
theorem isogenies_of_exact {X₁ X₂ X₃ X₄ : B} {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₃} {h : X₃ ⟶ X₄}
    {w : f ≫ g = 0} {w' : g ≫ h = 0} (h₁ : (ShortComplex.mk f g w).Exact)
    (h₂ : (ShortComplex.mk g h w').Exact) (h₃ : primaryTorsion B ℓ X₁)
    (h₄ : primaryTorsion B ℓ X₄) : isogenies B ℓ g := by
  obtain ⟨m, hm⟩ := h₃
  obtain ⟨n, hn⟩ := h₄
  have : Epi (kernel.lift g f w) := h₁.epi_kernelLift
  have : Mono (cokernel.desc g h w') := h₂.mono_cokernelDesc
  refine isogenies_of_nsmul_eq_zero (r := n + m) ?_ ?_
  · rw [← cancel_epi (kernel.lift g f w), comp_zero, Preadditive.comp_nsmul, kernel.lift_ι,
      ← Category.id_comp f, ← Preadditive.nsmul_comp, pow_add, mul_smul, hm, smul_zero, zero_comp]
  · rw [← cancel_mono (cokernel.desc g h w'), zero_comp, Preadditive.nsmul_comp, cokernel.π_desc,
      ← Category.comp_id h, ← Preadditive.comp_nsmul, add_comm, pow_add, mul_smul, hn, smul_zero,
      comp_zero]

/-- The source of an isogeny is torsion if its target is. -/
theorem primaryTorsion_of_isogenies {X Y : B} {f : X ⟶ Y} (hf : isogenies B ℓ f)
    (hY : primaryTorsion B ℓ Y) : primaryTorsion B ℓ X := by
  obtain ⟨g, m, h, -⟩ := hf
  obtain ⟨n, hn⟩ := hY
  exact ⟨n + m, by
    rw [pow_add, mul_smul, ← h, ← Category.id_comp g, ← Preadditive.comp_nsmul,
      ← Preadditive.nsmul_comp, hn, zero_comp, comp_zero]⟩

variable {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] (H : Dᵒᵖ ⥤ B)
  [H.rightOp.IsHomological]

/-- A contravariant homological functor takes the first map of a distinguished triangle to an
isogeny, if powers of `ℓ` kill its values on the third object and on the first negative shift of
this object. -/
theorem isogenies_map_op {T : Triangle D} (hT : T ∈ distTriang D)
    (h₁ : primaryTorsion B ℓ (H.obj (op T.obj₃)))
    (h₂ : primaryTorsion B ℓ (H.obj (op (T.obj₃⟦(-1 : ℤ)⟧)))) :
    isogenies B ℓ (H.map T.mor₁.op) :=
  isogenies_of_exact (H.rightOp.map_distinguished_exact T hT).unop
    (H.rightOp.map_distinguished_exact _ (inv_rot_of_distTriang T hT)).unop h₁ h₂

variable {H} {H' : Dᵒᵖ ⥤ B} (e : (shiftFunctor D (-1 : ℤ)).op ⋙ H ≅ H') {T : Triangle D}
  (hT : T ∈ distTriang D)

include e hT

/-- The values of a contravariant homological functor on the first two objects of a distinguished
triangle are isogenous, if those on the third object are torsion. -/
theorem exists_isogenies_obj₂ (h₁ : primaryTorsion B ℓ (H.obj (op T.obj₃)))
    (h₂ : primaryTorsion B ℓ (H'.obj (op T.obj₃))) :
    ∃ f : H.obj (op T.obj₂) ⟶ H.obj (op T.obj₁), isogenies B ℓ f :=
  ⟨_, isogenies_map_op H hT h₁ ((primaryTorsion B ℓ).prop_of_iso (e.symm.app (op T.obj₃)) h₂)⟩

/-- The values of a contravariant homological functor on the first and the third object of a
distinguished triangle are isogenous, if those on the second object are torsion. -/
theorem exists_isogenies_obj₁ (h₁ : primaryTorsion B ℓ (H.obj (op T.obj₂)))
    (h₂ : primaryTorsion B ℓ (H'.obj (op T.obj₂))) :
    ∃ f : H.obj (op T.obj₁) ⟶ H'.obj (op T.obj₃), isogenies B ℓ f := by
  have h := isogenies_map_op H (inv_rot_of_distTriang _ hT) h₁
    ((primaryTorsion B ℓ).prop_of_iso (e.symm.app (op T.obj₂)) h₂)
  exact ⟨_, isogenies_comp h (isogenies_hom ℓ (e.app (op T.obj₃)))⟩

omit e hT in
/-- Let an object be an extension of two others, with values that are torsion. Then the values on
the other two objects of a distinguished triangle with it are isogenous. -/
theorem exists_isogenies_of_extension {H : ℤ → Dᵒᵖ ⥤ B} [∀ j, (H j).rightOp.IsHomological]
    (e : ∀ j, Nonempty ((shiftFunctor D (-1 : ℤ)).op ⋙ H j ≅ H (j + 1))) {X Y Z X₁ X₂ : D}
    {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ X⟦(1 : ℤ)⟧} {f' : X₁ ⟶ Y} {g' : Y ⟶ X₂} {h' : X₂ ⟶ X₁⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g h ∈ distTriang D) (hT' : Triangle.mk f' g' h' ∈ distTriang D) {n : ℤ}
    (h₁ : ∀ j ≥ n, primaryTorsion B ℓ ((H j).obj (op X₁)))
    (h₂ : ∀ j ≥ n, primaryTorsion B ℓ ((H j).obj (op X₂))) :
    ∃ f : (H n).obj (op X) ⟶ (H (n + 1)).obj (op Z), isogenies B ℓ f := by
  have key (j) (hj : n ≤ j) : primaryTorsion B ℓ ((H j).obj (op Y)) := by
    obtain ⟨f, hf⟩ := exists_isogenies_obj₂ (e j).some hT' (h₂ j hj) (h₂ (j + 1) (by lia))
    exact primaryTorsion_of_isogenies hf (h₁ j hj)
  exact exists_isogenies_obj₁ (e n).some hT (key n le_rfl) (key (n + 1) (by lia))

end FurtherNotions.WebsterWilliamson
