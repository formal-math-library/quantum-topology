/-
Powers of a group in the category of Moore and Tachikawa.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Category.PowerMaps
import Canon.Lemmas.Bordism.PowerFunctor
import Canon.FurtherTheorems.MooreTachikawa.Monoidal

/-!
# Powers of a group in the category of Moore and Tachikawa

## Main definitions

* `FurtherTheorems.MooreTachikawa.HS.powers G`: the powers of a group, as a symmetric monoidal functor
  of the finite set of factors.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace FurtherTheorems.MooreTachikawa.HS

/-- The powers of a group in the category `HS`. -/
def powers (G : HS) : PowerFunctor HS where
  obj ι := ⟨power G.group ι, isReductive_power G.isReductive⟩
  congr σ := ofIso (powerCongr G.group σ)
  sum e := ofIso (powerSum G.group e)
  empty ι := ofIso (powerEmpty G.group ι)
  congr_refl := (congrArg ofHom powerCongr_refl).trans (ofHom_id _)
  congr_comp σ σ' := (ofHom_comp _ _).trans (congrArg ofHom (powerCongr_comp σ σ'))
  sum_comp_congr e σ := (ofHom_comp _ _).trans (congrArg ofHom (powerCongr_comp_powerSum e σ))
  tensorHom_comp_sum σ σ' e := (congrArg (· ≫ _) (ofHom_tensorHom _ _)).trans
    ((ofHom_comp _ _).trans (congrArg ofHom (powerSum_comp_prodMap σ σ' e)))
  sum_assoc e₁ e₂ e₃ e₄ h := by
    rw [← tensorHom_id, ← id_tensorHom, ← ofHom_id, ← ofHom_id]
    refine (congrArg (· ≫ _) (ofHom_tensorHom _ _)).trans ?_
    refine Eq.trans ?_ (congrArg (_ ≫ · ≫ _) (ofHom_tensorHom _ _)).symm
    exact (ofHom_comp _ _).trans ((congrArg ofHom (powerSum_assoc e₁ e₂ e₃ e₄ h)).trans
      ((congrArg _ (ofHom_comp _ _)).trans (ofHom_comp _ _)).symm)
  braiding_comp_sum e := (ofHom_comp _ _).trans (congrArg ofHom (powerSum_comp_prodComm e))
  whiskerLeft_empty_comp_sum e := by
    rw [← id_tensorHom, ← ofHom_id]
    exact (congrArg (· ≫ _) (ofHom_tensorHom _ _)).trans
      ((ofHom_comp _ _).trans ((congrArg ofHom (powerSum_comp_powerEmpty e)).trans
        (ofHom_comp _ _).symm))

end FurtherTheorems.MooreTachikawa.HS
