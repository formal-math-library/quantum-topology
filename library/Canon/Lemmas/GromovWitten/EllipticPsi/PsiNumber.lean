/-
The integral of the cotangent class over the space of tori with one mark.
-/
import Canon.Lemmas.GromovWitten.EllipticPsi.SelfIntersection

/-!
# The number `∫ ψ₁ = 1/24`

On Deligne–Mumford data the cotangent class at the mark of a torus is minus the restriction of the
class of the section attaching a sphere at the mark, so its integral is `1/24`.

Route: quadratic forms.  The triangle of positive binary quadratic forms covers the space of tori
with one mark three times; half sums of the vectors of a form move it off the section.

## Main results

* `GromovWitten.integral_psiClass_of_isDeligneMumford`.
-/

open StableMappingClass.Moduli ModuliIntersectionData AlgebraicTopology

noncomputable section

namespace GromovWitten

/-- **`∫ ψ₁ = 1/24`** on Deligne–Mumford data. -/
theorem integral_psiClass_of_isDeligneMumford {M : ModuliIntersectionData.{1}}
    (hM : M.IsDeligneMumford) : M.integral 1 1 (M.psiClass (0 : Fin 1)) = 1 / 24 := by
  have := t2Space 1 1
  have := t2Space 1 2
  have := compactSpace_moduli 1 1
  have := compactSpace_moduli 1 2
  obtain ⟨B, -⟩ := exists_threePointedSphere
  obtain ⟨e, -, hsep, -, -, hcount⟩ := exists_moduliHomeomorph hM
  obtain ⟨pt, -, -, ⟨D, hD, hψ⟩, -⟩ := exists_sections_comm hM
  have hatlas : ∀ n, 1 ≤ n → ∃ (weight : StableNodalCurve.Moduli 1 n → ℕ)
      (chart : StableNodalCurve.Moduli 1 n →
        OrbifoldChart (3 * 1 + n - 3) (StableNodalCurve.Moduli 1 n)),
      IsOrbifoldAtlas weight chart ∧
      (∀ C : StableNodalCurve 1 n, C.nodes = 0 → weight (.mk C) = C.automorphismCount) ∧
      ∀ x, LiftsFamilies (chart x) ∧ HasNodalHyperplanes (chart x) := fun n hn =>
    exists_isOrbifoldAtlas_of fun C => exists_orbifoldChart (by omega) C
  obtain ⟨wX, cX, hX, hwX, hlX⟩ := hatlas 1 le_rfl
  obtain ⟨wY, cY, hY, hwY, hlY⟩ := hatlas 2 (by norm_num)
  have hIX := integral_comp_pullback_eq hM (g := 1) (n := 1) (by norm_num) (by norm_num) (e 1 1)
    (hcount 1 1 (by norm_num)) hX hwX fun x => (hlX x).1
  have hIY := integral_comp_pullback_eq hM (g := 1) (n := 2) (by norm_num) (by norm_num) (e 1 2)
    (hcount 1 2 (by norm_num)) hY hwY fun x => (hlY x).1
  set s : C(M.space 1 1, M.space 1 2) :=
    (M.glueSep (g₁ := 1) (n₁ := 0) (g₂ := 0) (n₂ := 2) (Nat.add_zero 1) rfl).hom.comp
      ((ContinuousMap.id _).prodMk (ContinuousMap.const _ pt))
  have hs : ∀ x, e 1 2 (s x) = sectionFst B (e 1 1 x) := fun x =>
    (hsep _ _ _ _ _ _ _ _ _ _).trans (congrArg _ (Prod.ext rfl
      (@Subsingleton.elim _ subsingleton_moduli_zero_three _ _)))
  obtain ⟨c, hc⟩ := hX.exists_isPushforward hY (sectionFst B) (k := 2) rfl two_ne_zero
  have hD' : ComplexCohomology.pullback ⟨(e 1 2).symm, (e 1 2).symm.continuous⟩ D =
      ComplexCohomology.of 2 c :=
    StableMappingClass.IsPushforward.unique (fun _ => hY.eq_zero_of_forall_integral_mul two_ne_zero)
      (hIX ▸ hIY ▸ StableMappingClass.IsPushforward.map_homeomorph (e 1 1) (e 1 2) hs hD) hc
  have h := integral_pullback_sectionFst hX hwX (fun x => (hlX x).1) hY hwY (fun y => (hlY y).1) hc
  have hψX : ComplexCohomology.pullback ⟨(e 1 1).symm, (e 1 1).symm.continuous⟩
      (M.psiClass (0 : Fin 1)) =
        -ComplexCohomology.pullback (sectionFst B) (ComplexCohomology.of 2 c) := by
    rw [hψ, map_neg, ← hD', singularCohomologyRingMap_map, singularCohomologyRingMap_map]
    refine congrArg (fun f => -singularCohomologyRingMap ℂ f D) (ContinuousMap.ext fun x => ?_)
    refine (e 1 2).injective ((hs _).trans ?_)
    simp
  have hI : hX.integral (ComplexCohomology.pullback ⟨(e 1 1).symm, (e 1 1).symm.continuous⟩
      (M.psiClass (0 : Fin 1))) = M.integral 1 1 (M.psiClass (0 : Fin 1)) := by
    rw [← hIX, LinearMap.comp_apply, AlgHom.toLinearMap_apply, singularCohomologyRingMap_map,
      show (⟨(e 1 1).symm, (e 1 1).symm.continuous⟩ : C(StableNodalCurve.Moduli 1 1,
        M.space 1 1)).comp ⟨e 1 1, (e 1 1).continuous⟩ = .id _ from
          ContinuousMap.ext (e 1 1).symm_apply_apply, singularCohomologyRingMap_id]
    rfl
  rw [hψX, map_neg] at hI
  rw [← hI]
  linear_combination (-1 / 24) * h

end GromovWitten
