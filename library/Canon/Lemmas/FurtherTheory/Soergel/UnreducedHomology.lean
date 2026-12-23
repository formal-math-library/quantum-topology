import Canon.Lemmas.FurtherTheory.Soergel.ReducedTensor
import Canon.Lemmas.Soergel.Yified.Lefschetz.Values

/-!
# The triply graded homology in one tridegree from reduced homology

The triply graded homology `HHH` of a braid word is its reduced homology times `k[x, θ]`, with `x`
of tridegree `(2, 0, 0)` and `θ` of tridegree `(-2, 1, 0)`. So in one tridegree it consists of the
polynomials in `x` whose coefficients are in reduced homology, of the degrees that this forces, and
of the multiples of such polynomials by `θ`.

## Main results

* `FurtherTheory.nonempty_HHH_equiv_reducedHomology`.
-/

noncomputable section

namespace FurtherTheory

open Soergel BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {M : BimoduleComplex k n}

/-- A part of the triply graded homology is a part of the homology of Hochschild cohomology. -/
theorem nonempty_HHH_equiv_homologyPiece (a j b : ℤ) :
    Nonempty (HHH M a j b ≃ₗ[k] ↥(homologyPiece M Finset.univ a j b)) := by
  obtain ⟨e⟩ := M.nonempty_HHH_equiv_piece a j b
  let d := M.hochschildDifferential Finset.univ
  let P := M.hochschildPiece Finset.univ
  let K : Submodule k (M.HochschildTotal Finset.univ) := LinearMap.ker d ⊓ P a j b
  let g : ↥K →ₗ[k] OperatorHomology d := ((LinearMap.range d).submoduleOf (LinearMap.ker d)).mkQ ∘ₗ
    Submodule.inclusion inf_le_left
  have hr : LinearMap.range g = OperatorHomology.piece d P a j b := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨v, rfl⟩
      exact ⟨⟨v.1, v.2.1⟩, v.2.2, rfl⟩
    · rintro _ ⟨v, hv, rfl⟩
      exact ⟨⟨v.1, v.2, hv⟩, rfl⟩
  have hk : LinearMap.ker g = ((P a j (b - 1)).map d).submoduleOf K := by
    have hb := Internal.range_inf_eq_map _ (M.isInternal_hochschildPiece Finset.univ)
      (f := d) (Equiv.prodCongr (Equiv.refl ℤ)
        (Equiv.prodCongr (Equiv.refl ℤ) (Equiv.addRight (1 : ℤ))))
      (fun _ _ hv => M.hochschildDifferential_mem_hochschildPiece Finset.univ hv) (a, j, b - 1)
    simp only [Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, Equiv.coe_addRight,
      sub_add_cancel] at hb
    ext v
    exact (Submodule.Quotient.mk_eq_zero _).trans ⟨fun h => hb.le ⟨h, v.2.2⟩, fun h => (hb.ge h).1⟩
  exact ⟨e.trans ((Submodule.quotEquivOfEq _ _ hk.symm).trans
    (g.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hr)))⟩

/-- In one tridegree the homology of Hochschild cohomology consists of the polynomials in the
variable of the base point with coefficients of the right degrees in the homology at the base
point. -/
theorem nonempty_homologyPiece_equiv (t : TranslationPowers M) {c : ℤ}
    (hc : ∀ a b, a < c → M.piece a b = ⊥) (S : Finset (Fin n)) (r : Fin n) (a j b : ℤ) :
    Nonempty (↥(homologyPiece M S a j b) ≃ₗ[k]
      ↥(Finsupp.submodule fun m : ℕ => M.basepointPiece S r (a - 2 * m) j b)) := by
  obtain ⟨e, -, he⟩ := exists_equiv_finsupp t hc S r
  have hint : DirectSum.IsInternal fun p : ℤ × ℤ × ℤ => homologyPiece M S p.1 p.2.1 p.2.2 :=
    Internal.isInternal_operatorHomology _ (M.isInternal_hochschildPiece S) _
      (Equiv.prodCongr (Equiv.refl ℤ) (Equiv.prodCongr (Equiv.refl ℤ) (Equiv.addRight (1 : ℤ))))
      fun _ _ hv => M.hochschildDifferential_mem_hochschildPiece S hv
  have hP := M.isInternal_basepointPiece S r
  have hproj : ∀ (u : ℕ →₀ M.BasepointHomology S r) (m : ℕ),
      e (Internal.proj _ hint (a, j, b) (e.symm u)) m =
        Internal.proj _ hP (a - 2 * m, j, b) (u m) := by
    intro u m
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add u u' hu hu' => simp only [map_add, Finsupp.add_apply, hu, hu']
    | single l z =>
      have h := proj_map_apply hP hint (f := e.symm.toLinearMap ∘ₗ Finsupp.lsingle l)
        (Equiv.prodCongr (Equiv.addRight (2 * (l : ℤ))) (Equiv.refl _))
        (fun p v hv => he p.1 p.2.1 p.2.2 l v hv) (a - 2 * l, j, b) z
      simp only [Equiv.prodCongr_apply, Prod.map, Equiv.coe_addRight, sub_add_cancel,
        Equiv.refl_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lsingle_apply] at h
      rw [h, e.apply_symm_apply]
      rcases eq_or_ne l m with rfl | hlm
      · rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
      · rw [Finsupp.single_eq_of_ne hlm.symm, Finsupp.single_eq_of_ne hlm.symm, map_zero]
  have hmap : (Finsupp.submodule fun m : ℕ => M.basepointPiece S r (a - 2 * m) j b).map
      e.symm.toLinearMap = homologyPiece M S a j b := by
    refine le_antisymm ?_ fun v hv => ⟨e v, fun m => ?_, e.symm_apply_apply v⟩
    · rintro _ ⟨f, hf, rfl⟩
      rw [← f.sum_single, LinearEquiv.coe_coe, map_finsuppSum]
      refine sum_mem fun m _ => ?_
      have h := he _ j b m _ (hf m)
      rwa [sub_add_cancel] at h
    · have h := hproj (e v) m
      rw [e.symm_apply_apply, Internal.proj_of_mem _ hint (i := (a, j, b)) hv] at h
      exact h ▸ Internal.proj_mem _ hP (a - 2 * m, j, b) _
  exact ⟨((e.symm.submoduleMap _).trans (LinearEquiv.ofEq _ _ hmap)).symm⟩

/-- **In one tridegree the triply graded homology of a word is its reduced homology times
`k[x, θ]`**: the first factor holds the coefficients of the powers `x ^ m`, the second those of
`θ x ^ m`. -/
theorem nonempty_HHH_equiv_reducedHomology (k : Type) [CommRing k] (n : ℕ)
    (w : List (Fin (n - 1) × Bool)) (r : Fin n) (a j b : ℤ) :
    let P := (rouquierEH k n w).basepointPiece (Finset.univ.erase r) r
    Nonempty (HHH (rouquierEH k n w) a j b ≃ₗ[k]
      ↥(Finsupp.submodule fun m : ℕ => P (a - 2 * m) j b) ×
        ↥(Finsupp.submodule fun m : ℕ => P (a + 2 - 2 * m) (j - 1) b)) := by
  obtain ⟨t⟩ := nonempty_translationPowers_rouquierEH k n w
  obtain ⟨c, hc⟩ := exists_rouquierEH_piece_eq_bot (k := k) w
  obtain ⟨H, -, -, hH⟩ := exists_equiv_prod
    ((rouquierEH k n w).sum_theta_eq_zero (rouquierAction k n w).lact_eq_ract) r
  obtain ⟨h⟩ := nonempty_HHH_equiv_homologyPiece (M := rouquierEH k n w) a j b
  obtain ⟨e⟩ := nonempty_homologyPiece_equiv t hc (Finset.univ.erase r) r a j b
  obtain ⟨e'⟩ := nonempty_homologyPiece_equiv t hc (Finset.univ.erase r) r (a + 2) (j - 1) b
  exact ⟨((h.trans ((H.submoduleMap _).trans (LinearEquiv.ofEq _ _ (hH a j b)))).trans
    { toFun := fun v => (⟨v.1.1, v.2.1⟩, ⟨v.1.2, v.2.2⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun v => ⟨(v.1.1, v.2.1), v.1.2, v.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }).trans (e.prodCongr e')⟩

end FurtherTheory
