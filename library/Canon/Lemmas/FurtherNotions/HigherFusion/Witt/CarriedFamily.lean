import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.CentreAtObject

/-!
# Central endomorphisms from half-braidings past the objects out of one object

## Main results

* `FurtherProofs.Cells.exists_centralEnd_of_family`: natural half-braidings of an endomorphism of
  the unit of `o` past the objects out of `o` come from a central endomorphism, if they differ by
  half-braidings past the other objects.
-/

universe w u

open CategoryTheory Bicategory HigherFusion LinearTwoCat TensorCat

namespace FurtherProofs.Cells

open MultifusionClassification ShortProofs.HigherFusion.WittBimodule CentralExtension

variable {k : Type w} [Field k] {ι : Type} {D : LinearGrayCat.{w, u} k ι} {o : ι}
  (hD : IsDeterminedAt D o) {z : D.EndUnit o} {b : ∀ j, D.EndUnit j}
  (ψ : ∀ {j : ι} (w : D.hom o j), (D.actRight w).obj z ≅ (D.actLeft w).obj (b j))
  (hψ : ∀ {j : ι} {w w' : D.hom o j} (f : w ⟶ w'),
    LegsComm (D.swapRight z f) (D.swapLeft (b j) f) (ψ w).hom (ψ w').hom)
  (θ : ∀ {i j : ι} (y : D.hom i j), (D.actRight y).obj (b i) ≅ (D.actLeft y).obj (b j))
  (hθ : ∀ {i j : ι} (y : D.hom i j) (x : D.hom o i), cell (ψ (D.tensor x y)).hom =
    tensorRight D y (cell (ψ x).hom) * tensorLeft D x (cell (θ y).hom))

include hD hψ hθ

/-- The half-braidings `θ`, by which the half-braidings past `x` and `x ⊗ y` differ, are natural. -/
theorem legsComm_of_family {i j : ι} {y y' : D.hom i j} (f : y ⟶ y') :
    LegsComm (D.swapRight (b i) f) (D.swapLeft (b j) f) (θ y).hom (θ y').hom := by
  obtain ⟨x, x', hx'⟩ := hD.exists_isCondensate o i
  refine eq_of_tensorLeft hx' ?_
  have h := legsComm_iff.1 (hψ (((D.left x).map y y').obj f))
  have h' := cross_natural_left D (ψ x).hom f
  have h₁ : cell (ψ x).inv * cell (ψ x).hom = 1 := by rw [← cell_comp, Iso.inv_hom_id, cell_id]
  rw [cross_actLeft, cross_actRight] at h'
  rw [cell_swapLeft, cell_swapRight, hθ, hθ, map_mul, map_mul, ← mul_assoc (cross _ _ _), ← h',
    mul_assoc, mul_assoc] at h
  replace h := congrArg (right (((D.left x).map y y').obj f)
    (tensorRight D y (cell (ψ x).inv)) * ·) h
  simp only [← mul_assoc, ← map_mul, h₁, map_one, one_mul] at h
  rw [cell_comp, cell_comp, ← right_cell, ← left_cell, cell_swapLeft, cell_swapRight, map_mul,
    map_mul, mapFun_right, mapFun_left, tensorLeft_crossInv]
  exact h

/-- Half-braidings past the objects out of one object come from a central endomorphism if those past
`x` and `x ⊗ y` differ by half-braidings `θ` past `y`. -/
theorem exists_centralEnd_of_family : ∃ c : D.CentralEnd, Nonempty (c.app o ≅ z) := by
  refine ⟨{ app := b, halfBraiding := θ, natural := legsComm_of_family hD ψ hψ θ hθ,
            tensor := fun {i j l} y y' => ?_ }, ⟨?_⟩⟩
  · obtain ⟨x, x', hx'⟩ := hD.exists_isCondensate o i
    refine eq_of_tensorLeft hx' ?_
    have h := hθ (D.tensor y y') x
    have h₁ : cell (ψ x).inv * cell (ψ x).hom = 1 := by rw [← cell_comp, Iso.inv_hom_id, cell_id]
    have h₂ : cell (ψ (D.tensor x (D.tensor y y'))).hom =
        cell (ψ (D.tensor (D.tensor x y) y')).hom := by rw [D.tensor_assoc]
    rw [h₂, hθ y' (D.tensor x y), hθ y x, map_mul, tensorLeft_tensor, tensorRight_tensor,
      mul_assoc] at h
    replace h := congrArg (tensorRight D y' (tensorRight D y (cell (ψ x).inv)) * ·) h
    simp only [← mul_assoc, ← map_mul, h₁, map_one, one_mul] at h
    refine h.symm.trans (Eq.trans ?_ (congrArg _ (cell_tensorBraiding θ y y').symm))
    rw [map_mul, tensorLeft_tensorRight]
  · exact eqToIso (LinearGrayCat.CentralEnd.actLeft_unit_obj o (b o)).symm ≪≫
      (ψ (D.unit o)).symm ≪≫ eqToIso (LinearGrayCat.CentralEnd.actRight_unit_obj o z)

end FurtherProofs.Cells
