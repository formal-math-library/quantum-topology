/-
The sliding lemma pushed along a monoidal functor.
-/
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.Pivotal.HaarDecomposition

/-!
# The sliding lemma along a monoidal functor

Let `F : C ⥤ D` be a linear monoidal functor and `s` a finite family of split simple objects of
`C` as in `Pivotal.sum_rightPartialTrace_natural_of_decomposition`. The images `F (s i)` need be
neither simple nor disjoint, but the weighted loop through them still absorbs the image of every
object `U` of `C`: for a family `β W : V ⊗ F W ⟶ V' ⊗ F W` natural in `W`,

`∑ j, d j • tr_{F (s j)} (β (U ⊗ s j)) = (∑ i, d i • tr_{F (s i)} (β (s i))) ▷ F U`.

The completeness of the rotated decompositions is proved in `C`; only the planar identity
`Pivotal.rightPartialTrace_conj` is used in `D`, for the images of the pairings.

## Main results

* `HandleCalculus.rotateIn_map`, `HandleCalculus.rotateOut_map`: rotation commutes with `F`.
* `HandleCalculus.sum_rightPartialTrace_map`: the sliding lemma along `F`.
* `HandleCalculus.sum_encircle_map_whiskerRight_comp_monodromy`: the weighted loop through the
  images absorbs the double braiding with the image of every object of `C`.
-/

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v v' u u'

namespace HandleCalculus

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]

section rotate

variable (X X' Y Y' U : C) [ExactPairing X X'] [ExactPairing X' X] [ExactPairing Y Y']
  [ExactPairing Y' Y]

/-- Bending a right factor commutes with a monoidal functor. -/
theorem tensorRightHomEquiv_map {A B B' Z : C} [ExactPairing B B'] (f : A ⊗ B ⟶ Z) :
    letI := Functor.Monoidal.mapExactPairing F B B'
    tensorRightHomEquiv (F.obj A) (F.obj B) (F.obj B') (F.obj Z) (μ F A B ≫ F.map f) =
      F.map (tensorRightHomEquiv A B B' Z f) ≫ δ F Z B' := by
  let := Functor.Monoidal.mapExactPairing F B B'
  change (ρ_ (F.obj A)).inv ≫ F.obj A ◁ (ε F ≫ F.map (η_ B B') ≫ δ F B B') ≫
    (α_ _ _ _).inv ≫ (μ F A B ≫ F.map f) ▷ F.obj B' =
      F.map ((ρ_ A).inv ≫ A ◁ η_ B B' ≫ (α_ A B B').inv ≫ f ▷ B') ≫ δ F Z B'
  simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_associator_inv, Functor.Monoidal.map_rightUnitor_inv, Category.assoc,
    Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.μ_δ, Category.comp_id,
    MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]

/-- Bending a right factor back commutes with a monoidal functor. -/
theorem tensorRightHomEquiv_symm_map {A B B' Z : C} [ExactPairing B B'] (f : A ⟶ Z ⊗ B') :
    letI := Functor.Monoidal.mapExactPairing F B B'
    (tensorRightHomEquiv (F.obj A) (F.obj B) (F.obj B') (F.obj Z)).symm (F.map f ≫ δ F Z B') =
      μ F A B ≫ F.map ((tensorRightHomEquiv A B B' Z).symm f) := by
  let := Functor.Monoidal.mapExactPairing F B B'
  rw [Equiv.symm_apply_eq, tensorRightHomEquiv_map, Equiv.apply_symm_apply]

/-- Bending a left factor commutes with a monoidal functor. -/
theorem tensorLeftHomEquiv_map {A B B' Z : C} [ExactPairing B B'] (f : B' ⊗ A ⟶ Z) :
    letI := Functor.Monoidal.mapExactPairing F B B'
    tensorLeftHomEquiv (F.obj A) (F.obj B) (F.obj B') (F.obj Z) (μ F B' A ≫ F.map f) =
      F.map (tensorLeftHomEquiv A B B' Z f) ≫ δ F B Z := by
  let := Functor.Monoidal.mapExactPairing F B B'
  change (λ_ (F.obj A)).inv ≫ (ε F ≫ F.map (η_ B B') ≫ δ F B B') ▷ F.obj A ≫
    (α_ _ _ _).hom ≫ F.obj B ◁ (μ F B' A ≫ F.map f) =
      F.map ((λ_ A).inv ≫ η_ B B' ▷ A ≫ (α_ B B' A).hom ≫ B ◁ f) ≫ δ F B Z
  simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_associator, Functor.Monoidal.map_leftUnitor_inv, Category.assoc,
    Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.μ_δ, Category.comp_id,
    MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]

/-- Bending a left factor back commutes with a monoidal functor. -/
theorem tensorLeftHomEquiv_symm_map {A B B' Z : C} [ExactPairing B B'] (f : A ⟶ B ⊗ Z) :
    letI := Functor.Monoidal.mapExactPairing F B B'
    (tensorLeftHomEquiv (F.obj A) (F.obj B) (F.obj B') (F.obj Z)).symm (F.map f ≫ δ F B Z) =
      μ F B' A ≫ F.map ((tensorLeftHomEquiv A B B' Z).symm f) := by
  let := Functor.Monoidal.mapExactPairing F B B'
  rw [Equiv.symm_apply_eq, tensorLeftHomEquiv_map, Equiv.apply_symm_apply]

omit [ExactPairing X' X] [ExactPairing Y' Y] in
/-- Rotation into the dual commutes with a monoidal functor, for the images of the pairings. -/
theorem rotateIn_map (p : U ⊗ Y ⟶ X) :
    letI := Functor.Monoidal.mapExactPairing F X X'
    letI := Functor.Monoidal.mapExactPairing F Y Y'
    Pivotal.rotateIn (F.obj X) (F.obj X') (F.obj Y) (F.obj Y') (F.obj U) (μ F U Y ≫ F.map p) =
      μ F X' U ≫ F.map (Pivotal.rotateIn X X' Y Y' U p) := by
  simp only [Pivotal.rotateIn, Equiv.trans_apply, tensorRightHomEquiv_map,
    tensorLeftHomEquiv_symm_map]

omit [ExactPairing X X'] [ExactPairing Y Y'] in
/-- Rotation out of the dual commutes with a monoidal functor, for the images of the pairings. -/
theorem rotateOut_map (f : X ⟶ U ⊗ Y) :
    letI := Functor.Monoidal.mapExactPairing F X' X
    letI := Functor.Monoidal.mapExactPairing F Y' Y
    Pivotal.rotateOut (F.obj X) (F.obj X') (F.obj Y) (F.obj Y') (F.obj U) (F.map f ≫ δ F U Y) =
      F.map (Pivotal.rotateOut X X' Y Y' U f) ≫ δ F X' U := by
  simp only [Pivotal.rotateOut, Equiv.trans_apply, tensorRightHomEquiv_symm_map,
    tensorLeftHomEquiv_map]

end rotate

section slide

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [Preadditive D] [Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D]
  [F.Additive] [F.Linear k]
  {ι : Type*} [Fintype ι] (s s' : ι → C) [∀ i, ExactPairing (s i) (s' i)]
  [∀ i, ExactPairing (s' i) (s i)]

/-- **The sliding lemma along a monoidal functor.** The weighted sum of the partial traces, over
the images of a finite family of split simple objects, of a family `β W : V ⊗ F W ⟶ V' ⊗ F W`
natural in `W` lets the image of `U` be pulled out of the traced strand. The pairings of the
images are those carried by `F`. -/
theorem sum_rightPartialTrace_map (d : ι → k)
    (hd : ∀ i, Pivotal.leftTrace (s i) (s' i) (𝟙 _) = d i • 𝟙 _) (o : HomOrthogonal s)
    (hend : ∀ i (f : s i ⟶ s i), ∃ c : k, f = c • 𝟙 _) (h0 : ∀ i, 𝟙 (s i) ≠ 0)
    (hu : ∃ u, Nonempty (s u ≅ 𝟙_ C)) (hdec : ∀ Z : C, Nonempty (Decomposition s Z))
    (U : C) (V : D) {V' : D} (β : ∀ W : C, V ⊗ F.obj W ⟶ V' ⊗ F.obj W)
    (hβ : ∀ {W W' : C} (f : W ⟶ W'), V ◁ F.map f ≫ β W' = β W ≫ V' ◁ F.map f) :
    letI := fun i => Functor.Monoidal.mapExactPairing F (s i) (s' i)
    letI := fun i => Functor.Monoidal.mapExactPairing F (s' i) (s i)
    ∑ j, d j • Pivotal.rightPartialTrace (F.obj (s j)) (F.obj (s' j))
        ((α_ V (F.obj U) (F.obj (s j))).hom ≫ V ◁ μ F U (s j) ≫ β (U ⊗ s j) ≫
          V' ◁ δ F U (s j) ≫ (α_ V' (F.obj U) (F.obj (s j))).inv) =
      (∑ i, d i • Pivotal.rightPartialTrace (F.obj (s i)) (F.obj (s' i)) (β (s i))) ▷ F.obj U := by
  classical
  let := fun i => Functor.Monoidal.mapExactPairing F (s i) (s' i)
  let := fun i => Functor.Monoidal.mapExactPairing F (s' i) (s i)
  have hd0 : ∀ i, d i ≠ 0 := fun i =>
    Pivotal.dim_ne_zero_of_decomposition s s' d hd o hend h0 hu i (hdec _)
  have hunit : (𝟙 (𝟙_ C) : 𝟙_ C ⟶ 𝟙_ C) ≠ 0 := by
    obtain ⟨u, ⟨eu⟩⟩ := hu
    intro h
    apply h0 u
    rw [← eu.hom_inv_id, ← Category.comp_id eu.hom, h, Limits.comp_zero, Limits.zero_comp]
  let A : ∀ j, Decomposition s (U ⊗ s j) := fun j => (hdec _).some
  let A' : ∀ i, Decomposition s' (s' i ⊗ U) := fun i =>
    ((hdec (s' i ⊗ U)).some.nonempty_dual o hend h0 fun _ => hdec _).some
  have hcomp := Pivotal.sum_rotateIn_comp_rotateOut s s' hunit d hd hd0 hend
    (fun i j hij f => o.eq_zero hij f)
    (fun i => Pivotal.scalarEnd_dual (s i) (s' i) (hend i))
    (fun i j hij f => (Pivotal.homOrthogonal_dual o).eq_zero hij f) U
    (fun j i => (A j).incl i) (fun j i => (A j).proj i) (fun j => (A j).sum_proj_incl)
    (fun i j => (A' i).incl j) (fun i j => (A' i).proj j) (fun i => (A' i).sum_proj_incl)
  -- the strand of `β (s i)` closed around the image of an endomorphism of `s' i ⊗ U`
  let Φ : ∀ i, (s' i ⊗ U ⟶ s' i ⊗ U) →ₗ[k] (V ⊗ F.obj U ⟶ V' ⊗ F.obj U) := fun i =>
    { toFun := fun φ => 𝟙 _ ⊗≫ V ◁ η_ (F.obj (s i)) (F.obj (s' i)) ▷ F.obj U ⊗≫
        β (s i) ▷ (F.obj (s' i) ⊗ F.obj U) ⊗≫
        (V' ⊗ F.obj (s i)) ◁ (μ F (s' i) U ≫ F.map φ ≫ δ F (s' i) U) ⊗≫
        V' ◁ ε_ (F.obj (s' i)) (F.obj (s i)) ▷ F.obj U ⊗≫ 𝟙 _
      map_add' := fun φ ψ => by simp [monoidalComp]
      map_smul' := fun c φ => by simp [monoidalComp] }
  have hΦone : ∀ i, Φ i (𝟙 _) =
      Pivotal.rightPartialTrace (F.obj (s i)) (F.obj (s' i)) (β (s i)) ▷ F.obj U := by
    intro i
    dsimp only [Φ, Pivotal.rightPartialTrace, LinearMap.coe_mk, AddHom.coe_mk]
    rw [F.map_id, Category.id_comp, Functor.Monoidal.μ_δ]
    monoidal
  have h1 : ∀ j, Pivotal.rightPartialTrace (F.obj (s j)) (F.obj (s' j))
      ((α_ V (F.obj U) (F.obj (s j))).hom ≫ V ◁ μ F U (s j) ≫ β (U ⊗ s j) ≫
        V' ◁ δ F U (s j) ≫ (α_ V' (F.obj U) (F.obj (s j))).inv) =
      ∑ i, ∑ a, Φ i (Pivotal.rotateIn (s i) (s' i) (s j) (s' j) U ((A j).proj i a) ≫
        Pivotal.rotateOut (s i) (s' i) (s j) (s' j) U ((A j).incl i a)) := by
    intro j
    have hsplit : V ◁ μ F U (s j) ≫ β (U ⊗ s j) ≫ V' ◁ δ F U (s j) =
        ∑ i, ∑ a, V ◁ (μ F U (s j) ≫ F.map ((A j).proj i a)) ≫ β (s i) ≫
          V' ◁ (F.map ((A j).incl i a) ≫ δ F U (s j)) := by
      calc V ◁ μ F U (s j) ≫ β (U ⊗ s j) ≫ V' ◁ δ F U (s j)
          = V ◁ μ F U (s j) ≫ V ◁ F.map (∑ i, ∑ a, (A j).proj i a ≫ (A j).incl i a) ≫
              β (U ⊗ s j) ≫ V' ◁ δ F U (s j) := by
            rw [(A j).sum_proj_incl, F.map_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]
        _ = ∑ i, ∑ a, V ◁ μ F U (s j) ≫ V ◁ F.map ((A j).proj i a) ≫
              (V ◁ F.map ((A j).incl i a) ≫ β (U ⊗ s j)) ≫ V' ◁ δ F U (s j) := by
            simp [Functor.map_sum, whiskerLeft_sum, Preadditive.sum_comp, Preadditive.comp_sum]
        _ = _ := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
            rw [hβ]
            simp
    simp only [reassoc_of% hsplit, Preadditive.comp_sum, Preadditive.sum_comp,
      Pivotal.rightPartialTrace_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
    have h := Pivotal.rightPartialTrace_conj (X' := F.obj (s' i)) (Y' := F.obj (s' j))
      (F.map ((A j).incl i a) ≫ δ F U (s j)) (μ F U (s j) ≫ F.map ((A j).proj i a)) (β (s i))
    rw [rotateIn_map, rotateOut_map, Category.assoc] at h
    simpa [Φ] using h
  calc _ = ∑ j, ∑ i, ∑ a, d j • Φ i (Pivotal.rotateIn (s i) (s' i) (s j) (s' j) U ((A j).proj i a) ≫
          Pivotal.rotateOut (s i) (s' i) (s j) (s' j) U ((A j).incl i a)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [h1 j, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.smul_sum
    _ = ∑ i, d i • Φ i (∑ j, ∑ a, (d j / d i) •
          (Pivotal.rotateIn (s i) (s' i) (s j) (s' j) U ((A j).proj i a) ≫
            Pivotal.rotateOut (s i) (s' i) (s j) (s' j) U ((A j).incl i a))) := by
        rw [Finset.sum_comm]
        simp only [map_sum, map_smul, Finset.smul_sum, smul_smul, mul_div_cancel₀ _ (hd0 _)]
    _ = _ := by
        simp only [hcomp, hΦone, sum_whiskerRight, MonoidalLinear.smul_whiskerRight]

variable [BraidedCategory D]

/-- The weighted loop through the images of the family absorbs the double braiding with the image
of every object: the killing identity along a monoidal functor. -/
theorem sum_encircle_map_whiskerRight_comp_monodromy (d : ι → k)
    (hd : ∀ i, Pivotal.leftTrace (s i) (s' i) (𝟙 _) = d i • 𝟙 _) (o : HomOrthogonal s)
    (hend : ∀ i (f : s i ⟶ s i), ∃ c : k, f = c • 𝟙 _) (h0 : ∀ i, 𝟙 (s i) ≠ 0)
    (hu : ∃ u, Nonempty (s u ≅ 𝟙_ C)) (hdec : ∀ Z : C, Nonempty (Decomposition s Z))
    (U : C) (V : D) :
    letI := fun i => Functor.Monoidal.mapExactPairing F (s i) (s' i)
    letI := fun i => Functor.Monoidal.mapExactPairing F (s' i) (s i)
    (∑ i, d i • Pivotal.encircle (F.obj (s i)) (F.obj (s' i)) V) ▷ F.obj U ≫
        Pivotal.monodromy V (F.obj U) =
      (∑ i, d i • Pivotal.encircle (F.obj (s i)) (F.obj (s' i)) V) ▷ F.obj U := by
  let := fun i => Functor.Monoidal.mapExactPairing F (s i) (s' i)
  let := fun i => Functor.Monoidal.mapExactPairing F (s' i) (s i)
  have h := sum_rightPartialTrace_map F s s' d hd o hend h0 hu hdec U V
    (fun W => Pivotal.monodromy V (F.obj W))
    (fun f => Pivotal.monodromy_naturality_right V (F.map f))
  have hμ : ∀ j, V ◁ μ F U (s j) ≫ Pivotal.monodromy V (F.obj (U ⊗ s j)) ≫ V ◁ δ F U (s j) =
      Pivotal.monodromy V (F.obj U ⊗ F.obj (s j)) := fun j => by
    rw [← Category.assoc, Pivotal.monodromy_naturality_right, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp, Functor.Monoidal.μ_δ, MonoidalCategory.whiskerLeft_id,
      Category.comp_id]
  simp only [reassoc_of% hμ, Pivotal.rightPartialTrace_monodromy_tensor] at h
  refine Eq.trans ?_ h
  simp only [sum_whiskerRight, Preadditive.sum_comp, MonoidalLinear.smul_whiskerRight,
    Linear.smul_comp]

end slide

end HandleCalculus
