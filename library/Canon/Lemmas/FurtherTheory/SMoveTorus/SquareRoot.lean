/-
The number in the S-move of a modular functor is a square root of the dimension.
-/
import Canon.Lemmas.FurtherTheory.ExtendedModularFunctor.Capping
import Canon.Lemmas.FurtherTheory.LoopMapSMatrix
import Canon.Lemmas.FurtherTheory.SMoveTorus.HalfTurn.Action
import Canon.Lemmas.FurtherTheory.SMoveTorus.SquareDim

/-!
# The square root of the dimension

Let the S-move of a modular functor over a fusion category have the entries `s_{ij} / r` on the
torus with the unit on its hole, as modular data ask.  Its square is the half turn, which carries
the vector of a class to that of the dual class.  So the S-move alone forces `r` to be a square root
of the dimension and the category to be modular.

## Main results

* `FurtherTheory.SMoveTorus.map_sMorphism_torusVec`: the S-move on the vectors of the torus.
* `FurtherTheory.SMoveTorus.isModular_of_map_sMorphism`: the category is modular.
* `FurtherTheory.SMoveTorus.map_sMorphism_map_sMorphism_torusVec`: charge conjugation.
* `FurtherTheory.SMoveTorus.sq_eq_premodularDim_of_map_sMorphism`: the square root.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat
open BordismB BordismB.ParametrizedSurface
open Manifold.FlatTorus (windingClassOne_ne_zero)

noncomputable section

namespace FurtherTheory.SMoveTorus

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {hθ : IsRibbon θ}
  {hC : IsSemisimple C ∧ Finite (SimpleClass C)} {τ : ExtendedModularFunctor C θ hθ hC} {r : ℂ}

/-! ### The entries of the S-move -/

omit [Preadditive C] [Linear ℂ C] in
/-- The loop word on the coevaluation is the loop on it. -/
theorem coevWord_loopWord (θ : 𝟭 C ≅ 𝟭 C) (X Y : C) :
    coevWord X ≫ loopWord θ (𝟙_ C) X Y =
      η_ X Xᘁ ≫ loopMap θ X Y ≫ Y ◁ (ρ_ (Yᘁ : C)).inv ≫ (λ_ _).inv := by
  show (η_ X Xᘁ ≫ X ◁ (ρ_ (Xᘁ : C)).inv ≫ (λ_ (X ⊗ ((Xᘁ : C) ⊗ 𝟙_ C))).inv) ≫
    𝟙_ C ◁ (X ◁ (ρ_ (Xᘁ : C)).hom ≫ loopMap θ X Y ≫ Y ◁ (ρ_ (Yᘁ : C)).inv) = _
  rw [Category.assoc, Category.assoc, ← leftUnitor_inv_naturality, Category.assoc,
    whiskerLeft_inv_hom_assoc, Category.assoc]

variable [IsFusion ℂ C]

/-- The dimension times the loop on the coevaluation is the entry of the S-matrix. -/
theorem dim_smul_coevWord_loopWord (hθ : IsRibbon θ) (i j : SimpleClass C) :
    (ribbonScalarDim ℂ θ j.out / r) • (coevWord i.out ≫ loopWord θ (𝟙_ C) i.out j.out) =
      (sMatrix ℂ θ i j / r) • coevWord j.out := by
  have h := congrArg (· ≫ j.out ◁ (ρ_ (j.out ᘁ : C)).inv ≫ (λ_ _).inv)
    (BordismPresentation.dim_smul_coevaluation_loopMap ℂ hθ.1 i j)
  simp only [Linear.smul_comp, Category.assoc] at h
  rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, coevWord_loopWord]
  exact congrArg ((r⁻¹ : ℂ) • ·) h

/-- **The S-matrix.**  On the torus without label the S-move has the entries `s_{ij} / r`. -/
theorem map_sMorphism_torusVec (H : τ.HasModularData r) [Fintype (SimpleClass C)]
    (i : SimpleClass C) : τ.map sMorphism (fun _ => 𝟙_ C) (torusVec τ i) =
      ∑ j, (sMatrix ℂ θ i j / r) • torusVec τ j := by
  classical
  refine (τ.glueIso gluing _).injective (DFinsupp.ext fun j =>
    (τ.sphereIso threeHoledStandard _).injective ?_)
  refine (H.sMove threeHoledStandard gluing _ _ isTwistAlong_seam isTwistAlong_longitude sMorphism
    sMorphism_isRepresentedBy rfl (fun _ => 𝟙_ C) (𝟙_ C) i j (word_gluing _ _)
    (word_gluing _ _) (coevWord i.out)).trans ?_
  rw [← Category.assoc, ← Linear.smul_comp, dim_smul_coevWord_loopWord hθ, Linear.smul_comp,
    map_sum, DFinsupp.finsetSum_apply, Finset.sum_eq_single j (fun k _ hk => ?_)
      fun h => absurd (Finset.mem_univ j) h]
  · rw [map_smul, DirectSum.smul_apply, glueIso_torusVec_self, map_smul,
      LinearEquiv.apply_symm_apply]
  · rw [map_smul, DirectSum.smul_apply, glueIso_torusVec_of_ne _ hk, smul_zero]

/-! ### The square -/

/-- The coevaluation of a simple object is not zero. -/
theorem coevWord_ne_zero (θ : 𝟭 C ≅ 𝟭 C) (i : SimpleClass C) : coevWord i.out ≠ 0 := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  intro h
  have h' : η_ i.out (i.out)ᘁ = 0 := by
    have e := congrArg (· ≫ (λ_ (i.out ⊗ ((i.out ᘁ : C) ⊗ 𝟙_ C))).hom ≫
      i.out ◁ (ρ_ (i.out ᘁ : C)).hom) h
    change (η_ i.out (i.out)ᘁ ≫ i.out ◁ (ρ_ (i.out ᘁ : C)).inv ≫ (λ_ _).inv) ≫ _ = _ at e
    simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom, Category.comp_id] at e
    exact e.trans Limits.zero_comp
  apply ribbonScalarDim_ne_zero ℂ θ i.out
  have hunit : Function.Bijective (algebraMap ℂ (End (𝟙_ C))) := IsFusion.unit_end
  rw [ribbonScalarDim, ← BordismPresentation.coevaluation_comp_rightEval, h',
    Limits.zero_comp, ← zero_smul ℂ (𝟙 (𝟙_ C)), endScalar_smul hunit, zero_mul]

/-- The vectors of the torus are linearly independent. -/
theorem eq_zero_of_sum_torusVec (τ : ExtendedModularFunctor C θ hθ hC) [Fintype (SimpleClass C)]
    {c : SimpleClass C → ℂ} (h : ∑ i, c i • torusVec τ i = 0) : c = 0 := by
  funext j
  have hj := congrArg (fun x => τ.sphereIso threeHoledStandard _ (τ.glueIso gluing _ x j)) h
  simp only [map_sum, map_smul, map_zero, DirectSum.zero_apply] at hj
  rw [DFinsupp.finsetSum_apply, Finset.sum_eq_single j
      (fun k _ hk => by rw [DirectSum.smul_apply, glueIso_torusVec_of_ne _ hk, smul_zero])
      fun h => absurd (Finset.mem_univ j) h, DirectSum.smul_apply, glueIso_torusVec_self, map_smul,
    LinearEquiv.apply_symm_apply] at hj
  refine (smul_eq_zero.1 hj).resolve_right fun hz => coevWord_ne_zero θ j ?_
  simpa using congrArg (· ≫ eqToHom (congrArg tensorWord (word_gluing _ _)).symm) hz

theorem torusVec_ne_zero (τ : ExtendedModularFunctor C θ hθ hC) (i : SimpleClass C) :
    torusVec τ i ≠ 0 := by
  classical
  have := hC.2
  have := Fintype.ofFinite (SimpleClass C)
  intro h
  have h1 := eq_zero_of_sum_torusVec τ (c := Pi.single i 1) (by simp [Pi.single_apply, h])
  exact one_ne_zero ((Pi.single_eq_same _ _).symm.trans (congrFun h1 i))

section SMatrix

variable [Fintype (SimpleClass C)]
  (hS : ∀ i, τ.map sMorphism (fun _ => 𝟙_ C) (torusVec τ i) =
    ∑ j, (sMatrix ℂ θ i j / r) • torusVec τ j)

include hS

/-- The number `r` is not zero, as the S-move is invertible. -/
theorem ne_zero_of_map_sMorphism : r ≠ 0 := by
  rintro rfl
  have h := hS (SimpleClass.unit ℂ C)
  simp only [div_zero, zero_smul, Finset.sum_const_zero] at h
  exact torusVec_ne_zero τ _ ((τ.map sMorphism fun _ => 𝟙_ C).injective (h.trans (map_zero _).symm))

/-- **The S-move forces a modular category**, as it is invertible. -/
theorem isModular_of_map_sMorphism : IsModular ℂ θ := by
  classical
  refine ⟨⟨inferInstance, hθ⟩, hC.2, Matrix.nondegenerate_of_det_ne_zero fun h0 => ?_⟩
  obtain ⟨c, hc, h⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  refine hc (eq_zero_of_sum_torusVec τ ((τ.map sMorphism fun _ => 𝟙_ C).injective ?_))
  have h' : ∀ j, ∑ i, c i * sMatrix ℂ θ i j = 0 := fun j => congrFun h j
  simp only [map_sum, map_smul, hS, Finset.smul_sum, smul_smul, map_zero]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← mul_div_assoc, ← Finset.sum_div, h', zero_div, zero_smul,
    Finset.sum_const_zero]

end SMatrix

/-- **The square of the S-move is charge conjugation.** -/
theorem map_sMorphism_map_sMorphism_torusVec (τ : ExtendedModularFunctor C θ hθ hC)
    (G : Gluing pluggedPair (.inl ()) (.inr ()) closedTorus)
    (hG : G.toFun = TorusPlug.plug _ (windingClassOne_ne_zero ℝ)) (i : SimpleClass C) :
    τ.map sMorphism (fun _ => 𝟙_ C) (τ.map sMorphism (fun _ => 𝟙_ C) (torusVec τ i)) =
      torusVec τ (SimpleClass.dual ℂ i) :=
  (map_sMorphism_sMorphism τ G hG (ofHomeo_rep isDiscHomeo_halfTurn 0) rfl _).trans
    (map_halfTurn τ (ofHomeo_rep isDiscHomeo_halfTurn 0) rfl i)

/-- **The S-move forces `r` to be a square root of the dimension.** -/
theorem sq_eq_premodularDim_of_map_sMorphism [Fintype (SimpleClass C)]
    (hS : ∀ i, τ.map sMorphism (fun _ => 𝟙_ C) (torusVec τ i) =
      ∑ j, (sMatrix ℂ θ i j / r) • torusVec τ j)
    (G : Gluing pluggedPair (.inl ()) (.inr ()) closedTorus)
    (hG : G.toFun = TorusPlug.plug _ (windingClassOne_ne_zero ℝ)) :
    r ^ 2 = premodularDim ℂ θ :=
  sq_eq_premodularDim (isModular_of_map_sMorphism hS) (ne_zero_of_map_sMorphism hS)
    (f := (τ.map sMorphism fun _ => 𝟙_ C).toLinearMap) hS
    (map_sMorphism_map_sMorphism_torusVec τ G hG (SimpleClass.unit ℂ C)) (torusVec_ne_zero τ _)

end FurtherTheory.SMoveTorus

end
