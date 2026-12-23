/-
Inner products that make a theory unitary with values in Hilbert spaces.
-/
import Canon.Bordism.HilbertTQFT
import Canon.Lemmas.Bordism.AdjointForms
import Canon.Lemmas.Bordism.MonoidalApply
import Canon.Lemmas.Bordism.TQFT
import Canon.Lemmas.FurtherTheory.UnitaryTQFT3.Conjugation
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# A criterion for a unitary theory with values in Hilbert spaces

Inner products which are multiplicative on disjoint unions and for which reversal of bordisms is
the adjoint satisfy the other laws: they are non-degenerate, preserved by diffeomorphisms, and
give the unit the norm one.

## Main result

* `FurtherTheory.FunctorForm.exists_isHilbertUnitary`.
-/

open CategoryTheory MonoidalCategory BordismB BordismB.ClosedOrientedManifold
open Functor.LaxMonoidal
open scoped TensorProduct Manifold ContDiff

noncomputable section

namespace FurtherTheory.FunctorForm

variable {m : ℕ} (Z : TQFT m (ModuleCat.{0} ℂ))

/-- Multiplicative inner products for which reversal is the adjoint make the theory unitary with
values in Hilbert spaces. -/
theorem exists_isHilbertUnitary (c : ∀ S, InnerProductSpace.Core ℂ (Z.obj S))
    (hμ : ∀ (S T : ClosedOrientedManifold m) (x x' : Z.obj S) (y y' : Z.obj T),
      (c (S ⊗ T)).inner ((μ Z.toFunctor S T).hom (x ⊗ₜ[ℂ] y))
        ((μ Z.toFunctor S T).hom (x' ⊗ₜ[ℂ] y')) = (c S).inner x x' * (c T).inner y y')
    (hrev : ∀ {S T : ClosedOrientedManifold m} (W : BordismB S T) (x : Z.obj S) (y : Z.obj T),
      (c T).inner ((Z.map (Hom.mk W : S ⟶ T)).hom x) y =
        (c S).inner x ((Z.map (Hom.mk W.reverse : T ⟶ S)).hom y)) :
    ∃ h, Z.IsHilbertUnitary h ∧ ∀ S x y, h S x y = (c S).inner x y := by
  let h : ∀ S : ClosedOrientedManifold m, Z.obj S →ₗ⋆[ℂ] Z.obj S →ₗ[ℂ] ℂ := fun S =>
    letI := @InnerProductSpace.Core.toNormedAddCommGroup ℂ (Z.obj S) _ _ _ (c S)
    letI : InnerProductSpace ℂ (Z.obj S) := InnerProductSpace.ofCore _
    innerₛₗ ℂ
  have hh : ∀ S x y, h S x y = (c S).inner x y := fun S x y => rfl
  have hrev' : ∀ {S T : ClosedOrientedManifold m} (W : S ⟶ T) (x : Z.obj S) (y : Z.obj T),
      h T ((Z.map W).hom x) y = h S x ((Z.map (Hom.reverse W : T ⟶ S)).hom y) := by
    intro S T W x y
    obtain ⟨W, rfl⟩ := Hom.exists_rep W
    rw [hh, hh, hrev]
    rfl
  have hd : ∀ {S T : ClosedOrientedManifold m} (f : S.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ T.carrier)
      (hf : S.orientation.Preserves T.orientation f) (x y : Z.obj S),
      h T ((Z.map (Hom.ofDiffeo f hf : S ⟶ T)).hom x)
        ((Z.map (Hom.ofDiffeo f hf : S ⟶ T)).hom y) = h S x y := by
    intro S T f hf x y
    rw [hrev', Hom.reverse_ofDiffeo]
    refine congrArg (h S x) ?_
    refine (mapHom_comp Z (Hom.ofDiffeo f hf) (Hom.ofDiffeo f.symm (preserves_symm f hf))
      y).symm.trans ?_
    rw [Hom.ofDiffeo_comp_ofDiffeo, Hom.ofDiffeo_congr _ (preserves_refl S)
      (g := Diffeomorph.refl (𝓡 m) S.carrier ∞) fun a => f.symm_apply_apply a,
      Hom.ofDiffeo_refl]
    exact congrArg (fun φ : Z.obj S ⟶ Z.obj S => φ.hom y) (Z.toFunctor.map_id S)
  have hε : h (empty m) (one Z) (one Z) = 1 := by
    have hl := TQFT.map_leftUnitor_inv_ε_apply Z (1 : ℂ)
    have h2 := hd (emptySum (empty m)).symm (preserves_symm _ (preserves_emptySum (empty m)))
      (one Z) (one Z)
    have h2' : h _ (one Z) (one Z) * h _ (one Z) (one Z) = h _ (one Z) (one Z) := by
      refine (hμ _ _ (one Z) (one Z) (one Z) (one Z)).symm.trans ?_
      rw [← h2]
      exact congrArg₂ (fun a b => h _ a b) hl.symm hl.symm
    refine (mul_left_eq_self₀.1 h2').resolve_right fun h0 => ?_
    have := (c _).definite (one Z) h0
    exact one_ne_zero ((value_one Z).symm.trans (by rw [this, map_zero]))
  refine ⟨h, ?_, hh⟩
  refine ⟨⟨fun S x y => ((c S).conj_inner_symm y x).symm, fun S => ?_, hd,
    fun W y => TQFT.map_reverse_vector_of_map_reverse Z h hε hrev' W y, hrev'⟩,
    fun S x hx => ?_, hμ, hε⟩
  · let := @InnerProductSpace.Core.toNormedAddCommGroup ℂ (Z.obj S) _ _ _ (c S)
    let : InnerProductSpace ℂ (Z.obj S) := InnerProductSpace.ofCore _
    have : FiniteDimensional ℂ (Z.obj S) := TQFT.finite_obj Z S
    refine ⟨fun x y e => ext_inner_right ℂ fun v => LinearMap.congr_fun e v, fun φ =>
      ⟨(InnerProductSpace.toDual ℂ (Z.obj S)).symm (LinearMap.toContinuousLinearMap φ),
        LinearMap.ext fun v => ?_⟩⟩
    exact InnerProductSpace.toDual_symm_apply
  · refine lt_of_le_of_ne ((c S).re_inner_nonneg x) fun h0 => hx ((c S).definite x ?_)
    refine Complex.ext h0.symm ?_
    have := congrArg Complex.im ((c S).conj_inner_symm x x)
    rw [Complex.conj_im] at this
    rw [Complex.zero_im]
    linarith

end FurtherTheory.FunctorForm

end
