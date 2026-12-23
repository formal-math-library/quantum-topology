import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.GeneralDescent

/-!
# Half-braidings past the objects out of one object

An endomorphism of the unit of `o` with natural half-braidings past the objects out of `o` has
half-braidings past all objects of the linear Gray category.

## Main results

* `FurtherNotions.MugerFibre.exists_descended`: these half-braidings.
-/

universe w u

open CategoryTheory Bicategory HigherFusion LinearTwoCat
open FurtherProofs.Cells FurtherProofs.CentralExtension
open FurtherProofs.MultifusionClassification (eq_of_isCondensate_map)
open ShortProofs.HigherFusion.WittBimodule

namespace FurtherNotions.MugerFibre

variable {k : Type w} [Field k] {ι : Type} {D : LinearGrayCat.{w, u} k ι} {o i j : ι}
  {z : D.EndUnit o} {b : ∀ j, D.EndUnit j}
  (ψ : ∀ {j : ι} (w : D.hom o j), (D.actRight w).obj z ≅ (D.actLeft w).obj (b j))

/-- The half-braiding past `y`, tensored with `w`, as the half-braidings past `w` and past the
tensor product of `w` and `y` give it. -/
def carriedIso (w : D.hom o i) (y : D.hom i j) :
    ((D.left w).map y y).obj ((D.actRight y).obj (b i)) ≅
      ((D.left w).map y y).obj ((D.actLeft y).obj (b j)) :=
  eqToIso (D.act_middle w y (b i)).symm ≪≫ ((D.right y).map w w).mapIso (ψ w).symm ≪≫
    eqToIso (D.actRight_tensor w y z).symm ≪≫ ψ (D.tensor w y) ≪≫
      eqToIso (D.actLeft_tensor w y (b j))

/-- Its word. -/
theorem cell_carriedIso (w : D.hom o i) (y : D.hom i j) : cell (carriedIso ψ w y).hom =
    tensorRight D y (cell (ψ w).inv) * cell (ψ (D.tensor w y)).hom := by
  simp only [carriedIso, Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom, Iso.symm_hom, cell_comp,
    cell_eqToHom, one_mul, mul_one, mapFun_cell]

variable (hψ : ∀ {j : ι} {w w' : D.hom o j} (f : w ⟶ w'),
  LegsComm (D.swapRight z f) (D.swapLeft (b j) f) (ψ w).hom (ψ w').hom)

include hψ

/-- It is natural in `w`. -/
theorem legsComm_carriedIso {w w' : D.hom o i} (c : w ⟶ w') (y : D.hom i j) :
    LegsComm (D.interchange c ((D.actRight y).obj (b i))).symm
      (D.interchange c ((D.actLeft y).obj (b j))).symm (carriedIso ψ w y).hom
        (carriedIso ψ w' y).hom := by
  have h₁ := congrArg (tensorRight D y) (legsComm_iff.1 (LegsComm.inv (ψ w) (ψ w') (hψ c)))
  have h₂ := legsComm_iff.1 (hψ (((D.right y).map w w').obj c))
  rw [cell_swapLeft, cell_swapRight, map_mul, map_mul, mapFun_right, mapFun_left, ← mapFun_cell,
    ← mapFun_cell, tensorRight_cross, ← crossInv_actRight] at h₁
  rw [cell_swapLeft, cell_swapRight, ← crossInv_actLeft] at h₂
  rw [legsComm_iff, cell_carriedIso, cell_carriedIso, map_mul, map_mul, mul_assoc]
  change _ * (_ * crossInv D c _) = crossInv D c _ * _
  rw [h₂, ← mul_assoc, h₁, mul_assoc]

/-- **Half-braidings descend**: a natural family of half-braidings of the objects out of `o` gives
half-braidings of all objects. -/
theorem exists_descended (hD : IsDeterminedAt D o) (y : D.hom i j) :
    ∃ θ : (D.actRight y).obj (b i) ≅ (D.actLeft y).obj (b j), ∀ x : D.hom o i,
      cell (ψ (D.tensor x y)).hom =
        tensorRight D y (cell (ψ x).hom) * tensorLeft D x (cell θ.hom) := by
  obtain ⟨x, x', hx⟩ := hD.exists_isCondensate o i
  obtain ⟨θ, hθ⟩ := hD.exists_left_map hx fun c => legsComm_iff.1 (legsComm_carriedIso ψ hψ c y)
  obtain ⟨η, hη⟩ := hD.exists_left_map hx fun c => legsComm_iff.1
    (LegsComm.inv (carriedIso ψ x y) (carriedIso ψ x y) (legsComm_carriedIso ψ hψ c y))
  refine ⟨⟨θ, η, eq_of_tensorLeft hx ?_, eq_of_tensorLeft hx ?_⟩, fun w => ?_⟩
  · rw [mapFun_cell, mapFun_cell, Functor.map_comp, hθ, hη, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id]
  · rw [mapFun_cell, mapFun_cell, Functor.map_comp, hθ, hη, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id]
  · suffices h : ((D.left w).map y y).map θ = (carriedIso ψ w y).hom by
      rw [mapFun_cell (D.left w), h, cell_carriedIso, ← mul_assoc, ← map_mul, ← cell_comp,
        Iso.hom_inv_id, cell_id, map_one, one_mul]
    refine eq_of_isCondensate_map (D.right y) (hD.generates_single hx w) fun _ c => ?_
    have h : LegsComm (D.interchange c ((D.actRight y).obj (b i))).symm
        (D.interchange c ((D.actLeft y).obj (b j))).symm (((D.left w).map y y).map θ)
          (((D.left x).map y y).map θ) := by
      rw [legsComm_iff, ← mapFun_cell, ← mapFun_cell]
      exact crossInv_natural_right D c θ
    rw [hθ] at h
    exact (cancel_mono (D.interchange c ((D.actLeft y).obj (b j))).inv).1
      (h.trans (legsComm_carriedIso ψ hψ c y).symm)

end FurtherNotions.MugerFibre
