import Canon.Lemmas.LieSuper.Ladder.OrthosymplecticData
import Canon.Published2.SuperForm.Orthosymplectic

/-!
# The standard form of `osp(m|2n)`

The proofs record a form on a super vector space by the degrees of the vectors of a basis, the
partner of each of them and the value of the form on a vector and its partner.  For the
orthosymplectic Lie superalgebra these data belong to the official standard form on `K^(m|2n)`.

## Main results

* `Published2.Links.SuperForm.standardForm_single`: the values of the form on the basis.
* `Published2.Links.SuperForm.eq_ospFormData_iff`: the data are determined by the official form.
-/

namespace Published2.Links.SuperForm

open Published2.SuperForm LieSuper

variable {K : Type*} [Field K] {m n : ℕ}

/-- The values of the official standard form on the standard basis are those of the data. -/
theorem standardForm_single (a b : Fin m ⊕ (Fin n ⊕ Fin n)) :
    standardForm K m n (Pi.single a 1) (Pi.single b 1) = (ospFormData K m n).G a b := by
  rw [standardForm, Matrix.toBilin'_single, ospForm_apply]

/-- **The data of the standard form**: `LieSuper.ospFormData` are the only data with `m` even and
`2n` odd vectors, in this order, that have the values of the official standard form. -/
theorem eq_ospFormData_iff (F : FormData K (Fin m ⊕ (Fin n ⊕ Fin n))) :
    F = ospFormData K m n ↔ F.ε = LieSuperalgebraB.blockParity (Fin m) (Fin n ⊕ Fin n) ∧
      ∀ a b, F.G a b = standardForm K m n (Pi.single a 1) (Pi.single b 1) := by
  simp only [standardForm_single]
  refine ⟨by rintro rfl; exact ⟨rfl, fun _ _ => rfl⟩, fun ⟨hε, hG⟩ => ?_⟩
  have hne : ∀ (F : FormData K (Fin m ⊕ (Fin n ⊕ Fin n))) a, F.γ a ≠ 0 := fun F a h => by
    simpa [h] using F.γ_mul_self a
  have hbar : F.bar = (ospFormData K m n).bar := funext fun a => by
    by_contra h
    have := hG a (F.bar a)
    rw [FormData.G, if_pos rfl, FormData.G, if_neg h] at this
    exact hne F a this
  have hγ : F.γ = (ospFormData K m n).γ := funext fun a => by
    have := hG a (F.bar a)
    rwa [FormData.G, if_pos rfl, FormData.G, if_pos (congrFun hbar a)] at this
  cases F
  cases hε
  cases hbar
  cases hγ
  rfl

end Published2.Links.SuperForm
