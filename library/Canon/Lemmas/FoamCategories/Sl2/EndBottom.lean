/-
The endomorphisms of a trivial ladder are combinations of products of dots and parameters.
-/
import Canon.Lemmas.FoamCategories.Sl2.EndIdentity
import Canon.Lemmas.FoamCategories.Sl2.SkewHoweValues

/-!
# Endomorphisms of a trivial ladder

The images of the generators of categorified quantum `sl_m` satisfy the hypotheses of the
translation argument, so every endomorphism of a trivial ladder is a decoration at the bottom.

* `FoamCat.Sl2.bottom_of_mem_foamCells`: the statement, at all labels and at the zero object.
-/

noncomputable section

open PresentedBicategory

namespace FoamCat.Sl2

variable {m : ℕ} [FoamRelations m]

/-- **Every foam from a trivial ladder to itself is a combination of products of dots and
parameters.** -/
theorem bottom_of_mem_foamCells {x : Option (Labels m)} {f : Cell m}
    (hf : f ∈ foamCells x [] []) : Bottom x f := by
  obtain ⟨lam, hlam⟩ : ∃ lam, IsOver x lam := by
    rcases x with _ | ℓ
    · exact ⟨0, fun ℓ e => by simp at e⟩
    · exact ⟨fun i => (upStep i).gap ℓ, fun ℓ' e i => by rw [Option.some.inj e]⟩
  refine bottom_of_translation (h := slCoroot m) (α := slRoot m) (Q := slQ ℤ m) (c := slBubble ℤ m)
    uGenImage (C := fun lam y => IsOver y lam) (fun l lam y h => h.wordAct [l])
    (fun g y _ => uGenImage_mem_cells g) (fun lam y u v ρ hy hρ hc => ?_)
    (fun i lam y _ => exists_uGenImage_dot i lam)
    (fun i j lam y _ => exists_uGenImage_cross i j lam)
    (fun i lam y _ => exists_uGenImage_unit i lam) (fun i lam y _ => exists_uGenImage_counit i lam)
    (fun i lam y hy => exists_uGenImage_lunit i hy)
    (fun i lam y hy => exists_uGenImage_lcounit i hy)
    (QuantumGroup.glCartan m) (fun _ _ => rfl) (fun i => by simp [slQ]) slQ_isWeightedHomogeneous
    slQ_symm (fun i j hij => ?_) hlam hf
  · rw [cellTranslate_uGenImage]
    exact uFoamImage_mem_foamIdeal hy (mem_ideal_of_mem hρ hc)
  · rw [coeff_slQ hij]
    exact (slScalar ℤ m i j).isUnit

end FoamCat.Sl2
