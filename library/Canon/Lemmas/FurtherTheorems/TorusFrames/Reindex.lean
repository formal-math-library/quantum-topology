/-
Other names of the circles of a torus.
-/
import Canon.Lemmas.FurtherTheorems.TorusFrames.Structure
import Canon.Lemmas.FurtherTheorems.TorusFrames.Transport

/-!
# Other names of the circles

## Main results

* `FurtherTheorems.TorusFrames.Framing.exists_isInvertible_iff_of_equiv`: a bijection between the
  circles carries frames to frames.
-/

noncomputable section

open Bundle Set Function CategoryTheory HigherCat HigherCat.TwoFold HigherBord HigherBord.Torus
open scoped ContDiff

namespace FurtherTheorems.TorusFrames

variable {ι κ : Type} [Fintype ι] [Fintype κ] {X : Type} [TopologicalSpace X] {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {E : X → Type} [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℝ F E] {n : ℕ}
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}
  {Z : (symmMonoidalFun (PBordStrGamma F E n (1 + 1)) C).Obj} {hι : n = Fintype.card ι + 1}
  {hκ : n = Fintype.card κ + 1}

/-- **A bijection between the circles** carries frames to frames. -/
theorem Framing.exists_isInvertible_iff_of_equiv (hC : IsSymmetricMonoidalComplete C) (e : ι ≃ κ)
    (ℓ : Framing F E (κ → Circle) (Speeds κ)) :
    ∃ ℓ' : Framing F E (ι → Circle) (Speeds ι), ℓ'.IsInvertible Z hι ↔ ℓ.IsInvertible Z hκ := by
  let r : Speeds ι ≃ₗ[ℝ] Speeds κ :=
    (LinearEquiv.funCongrLeft ℝ ℝ e.symm).prodCongr (LinearEquiv.refl ℝ ℝ)
  have he : Continuous fun z : ι → Circle => z ∘ e.symm :=
    continuous_pi fun i => continuous_apply _
  let ℓ' : Framing F E (ι → Circle) (Speeds ι) :=
    { base := fun z => ℓ.base (z ∘ e.symm)
      continuous_base := ℓ.continuous_base.comp he
      frame := fun z => r.trans (ℓ.frame (z ∘ e.symm))
      continuous_frame := ℓ.continuous_total (he.comp continuous_fst)
        ((r : Speeds ι →ₗ[ℝ] Speeds κ).continuous_of_finiteDimensional.comp continuous_snd) }
  let g : (ι → Fin 2 → ℝ) ≃L[ℝ] κ → Fin 2 → ℝ :=
    (LinearEquiv.funCongrLeft ℝ (Fin 2 → ℝ) e.symm).toContinuousLinearEquiv
  refine ⟨ℓ', axisInvertible_iff_of_diffeomorph hC rfl rfl (g := g) (h := g.symm) g.contDiff
    g.symm.contDiff (fun z hz i => hz _) (fun z hz i => hz _) (fun z _ => g.symm_apply_apply z)
    (fun z _ => g.apply_symm_apply z) one_ne_zero fun v u hv hu hv' hu' => ?_⟩
  refine congrArg (ℓ.total (toCircles hv.1 ∘ e.symm)) (?_ : lieSpeed (g v.1, 1 * v.2)
    (fderiv ℝ g v.1 u.1, 1 * u.2) = r (lieSpeed v u))
  rw [g.fderiv, one_mul, one_mul]
  rfl

end FurtherTheorems.TorusFrames
