/-
The kernel of a class along a stable letter, and bases with some letters inverted.
-/
import Canon.Lemmas.TwistedAlexander.Detection.Splitting
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# The kernel of a class along a stable letter

If a group is an HNN extension along the whole base, a class that kills the base and is `±1` on
the stable letter has the base as kernel, so a finitely generated kernel.  Letters of a basis
replaced by some of their inverses are a basis, so what is conjugate to a basis up to inverses
is conjugate to a basis.

## Main results

* `HNNExtension.fg_ker_of_top`
* `FreeGroup.exists_equiv_conj_of_signs`
-/

namespace HNNExtension

/-- A class that kills the base and is `±1` on the stable letter has finitely generated kernel
when both associated subgroups are the whole, finitely generated, base. -/
theorem fg_ker_of_top {G Γ : Type} [Group G] [Group Γ] [Group.FG Γ] {A B : Subgroup Γ} {φ : A ≃* B}
    {ι : Γ →* G} {t : G} {hconj : ∀ a : A, t * ι a = ι (φ a : Γ) * t}
    (hlift : Function.Bijective (HNNExtension.lift ι t hconj)) (hA : A = ⊤) (hB : B = ⊤)
    {χ : G →* Multiplicative ℤ} (hι : ∀ u, χ (ι u) = 1)
    (ht : χ t = Multiplicative.ofAdd 1 ∨ χ t = Multiplicative.ofAdd (-1)) : χ.ker.FG := by
  let Θ := MulEquiv.ofBijective _ hlift
  have hof : ∀ u, Θ.symm (ι u) = of u := fun u => Θ.symm_apply_eq.2 (by simp [Θ])
  have hΘt : Θ.symm t = HNNExtension.t := Θ.symm_apply_eq.2 (by simp [Θ])
  have key : ∀ ψ : G →* Multiplicative ℤ, (∀ u, ψ (ι u) = 1) → ψ t = Multiplicative.ofAdd 1 →
      TwistedAlexanderB.Detection.IsSplitting ψ A.subtype (B.subtype.comp φ.toMonoidHom) ι t :=
    fun ψ hψι hψt =>
      { map_t := hψt
        map_base := hψι
        conj := fun a => by simp [hconj]
        lift := fun {H} _ β h hh => by
          let F := HNNExtension.lift β h fun a => by
            have := hh a
            simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, MulEquiv.coe_toMonoidHom,
              mul_inv_eq_iff_eq_mul] at this
            exact this
          refine ⟨F.comp Θ.symm.toMonoidHom, ⟨MonoidHom.ext fun u => ?_, ?_⟩, fun Ψ hΨ => ?_⟩
          · simp [F, hof]
          · simp [F, hΘt]
          · have hF : Ψ.comp Θ.toMonoidHom = F := HNNExtension.hom_ext
              (MonoidHom.ext fun u => by simpa [F, Θ] using DFunLike.congr_fun hΨ.1 u)
              (by simpa [F, Θ] using hΨ.2)
            ext y
            simp [← hF] }
  have hsub : Function.Surjective A.subtype ∧ Function.Surjective (B.subtype.comp φ.toMonoidHom) :=
    ⟨fun u => ⟨⟨u, hA ▸ Subgroup.mem_top u⟩, rfl⟩,
      fun u => ⟨φ.symm ⟨u, hB ▸ Subgroup.mem_top u⟩, by simp⟩⟩
  rcases ht with ht | ht
  · exact (key χ hι ht).fg_ker hsub.1 hsub.2
  · have h := (key χ⁻¹ (fun u => by simp [hι]) (by simp [ht])).fg_ker hsub.1 hsub.2
    rwa [show (χ⁻¹).ker = χ.ker by ext; simp [MonoidHom.mem_ker]] at h

end HNNExtension

namespace FreeGroup

/-- What is conjugate to the letters of a basis up to inverses is conjugate to a basis. -/
theorem exists_equiv_conj_of_signs {α β Γ : Type*} [Group Γ] (θ : β ≃ α) (h : FreeGroup α ≃* Γ)
    (x : β → Γ) (hx : ∀ j, IsConj (h (of (θ j))) (x j) ∨ IsConj (h (of (θ j)))⁻¹ (x j)) :
    ∃ e : FreeGroup β ≃* Γ, ∀ j, IsConj (e (of j)) (x j) := by
  classical
  let δ : β → ℤˣ := fun j => if IsConj (h (of (θ j))) (x j) then 1 else -1
  let f : FreeGroup β →* FreeGroup α := lift fun j => of (θ j) ^ (δ j : ℤ)
  let g : FreeGroup α →* FreeGroup β := lift fun a => of (θ.symm a) ^ (δ (θ.symm a) : ℤ)
  refine ⟨(MonoidHom.toMulEquiv f g (ext_hom _ _ fun j => ?_) (ext_hom _ _ fun a => ?_)).trans h,
    fun j => ?_⟩
  · rcases Int.units_eq_one_or (δ j) with hu | hu <;> simp [f, g, hu]
  · rcases Int.units_eq_one_or (δ (θ.symm a)) with hu | hu <;> simp [f, g, hu]
  · show IsConj (h (f (of j))) (x j)
    rw [show f (of j) = of (θ j) ^ (δ j : ℤ) from lift_apply_of, map_zpow]
    by_cases hj : IsConj (h (of (θ j))) (x j)
    · rw [show δ j = 1 from if_pos hj, Units.val_one, zpow_one]
      exact hj
    · rw [show δ j = -1 from if_neg hj, Units.val_neg, Units.val_one, zpow_neg, zpow_one]
      exact (hx j).resolve_left hj

end FreeGroup
