/-
Classes with the linking matrix of the product are homology cylinders.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Cylinder
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.Brackets
import Canon.Lemmas.FiniteTypeFoundations.Topology.LinkingLagrangian

/-!
# Homology cylinders from their linking matrix

In a cobordism from `F_g` to itself with the linking matrix `(0 1; 1 0)` of the product the loops
`αᵢ` and `βᵢ` of the top are homologous to those of the bottom, and their classes are a basis.  So
the cobordism is a homology cylinder.

## Main results

* `FurtherTheory.CylinderValues.isHomologyCylinder_of_isLinkingMatrix`.
* `FurtherTheory.CylinderValues.exists_cylinder_of_hasLinking`.
-/

open Matrix AlgebraicTopology

noncomputable section

namespace FurtherTheory.CylinderValues

open FiniteTypeFoundations Windings HandleTwist

variable {g f : ℕ}

/-- Every class of `F_g` is a combination of the loops `αᵢ` and `βᵢ`. -/
theorem exists_eq_sum_loops (x : firstHomology (standardSurface g)) :
    ∃ a b : Fin g → ℤ, x = ∑ i, a i • loopClassInt (alphaLoop i) +
      ∑ i, b i • loopClassInt (betaLoop i) :=
  ⟨_, fun i => -winding (alongMap i) x, by
    rw [← eq_sum_alphaLoop_of_mem (add_sum_betaLoop_mem x)]
    simp only [neg_zsmul, Finset.sum_neg_distrib, add_neg_cancel_right]⟩

/-- The classes standing for the meridians span the first homology of a cobordism that has a
linking matrix. -/
theorem exists_eq_sum_meridianClass {M : Cobordism g f} {L : Matrix (ArcIndex g f) _ ℤ}
    (h : M.IsLinkingMatrix L) (y : firstHomology M.carrier) :
    ∃ n : ArcIndex g f → ℤ, y = ∑ a, n a • M.meridianClass a := by
  obtain ⟨T, hT, hTM, -⟩ := h
  obtain ⟨J, hJ, -⟩ := hTM.exists_map
  obtain ⟨n, hn⟩ := T.exists_sum_meridians
    (BottomTopTangle.subsingleton_of_isHomologyCube hT one_ne_zero)
    (firstHomologyMap (J : C(M.carrier, T.exterior)) y)
  refine ⟨n, Function.LeftInverse.injective
    (g := firstHomologyMap (J.symm : C(T.exterior, M.carrier)))
    (fun z => firstHomologyMap_leftInverse (u := (J : C(M.carrier, T.exterior)))
      J.symm_apply_apply z) ?_⟩
  rw [hn, map_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [map_zsmul, (hJ a).2]

/-- **A cobordism with the linking matrix of the product is a homology cylinder.** -/
theorem isHomologyCylinder_of_isLinkingMatrix {M : Cobordism g g}
    (h : M.IsLinkingMatrix (fromBlocks 0 1 1 0)) : M.IsHomologyCylinder := by
  obtain ⟨T, hT, hTM, hL⟩ := id h
  have hcol : ∀ b : ArcIndex g g, M.longitudeClass b = M.meridianClass b.swap := fun b => by
    rw [hL.classes hTM b, Finset.sum_eq_single b.swap]
    · rcases b with i | i <;> simp only [Sum.swap_inl, Sum.swap_inr, fromBlocks_apply₂₁,
        fromBlocks_apply₁₂, one_apply_eq, one_zsmul]
    · intro a _ ha
      have h0 : (fromBlocks 0 1 1 0 : Matrix (ArcIndex g g) (ArcIndex g g) ℤ) a b = 0 := by
        rcases a with j | j <;> rcases b with i | i <;> first | rfl |
          exact one_apply_ne fun e => ha (by rw [e]; rfl)
      rw [h0, zero_zsmul]
    · exact fun hb => absurd (Finset.mem_univ _) hb
  have hα : ∀ i, firstHomologyMap M.top (loopClassInt (alphaLoop i)) =
      firstHomologyMap M.bottom (loopClassInt (alphaLoop i)) := fun i => hcol (.inl i)
  have hβ : ∀ i, firstHomologyMap M.top (loopClassInt (betaLoop i)) =
      firstHomologyMap M.bottom (loopClassInt (betaLoop i)) := fun i => (hcol (.inr i)).symm
  have he : firstHomologyMap M.top = firstHomologyMap M.bottom := LinearMap.ext fun x => by
    obtain ⟨a, b, rfl⟩ := exists_eq_sum_loops x
    simp only [map_add, map_sum, map_zsmul, hα, hβ]
  have hsum : ∀ a b : Fin g → ℤ, firstHomologyMap M.top (∑ i, a i • loopClassInt (alphaLoop i) +
      ∑ i, b i • loopClassInt (betaLoop i)) = ∑ c, Sum.elim b a c • M.meridianClass c :=
    fun a b => by
      rw [map_add, map_sum, map_sum, Fintype.sum_sum_type, add_comm]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => map_zsmul _ _ _)
        (Finset.sum_congr rfl fun i _ => ?_)
      rw [map_zsmul, hα]
      rfl
  have ht : Function.Bijective (firstHomologyMap M.top) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
    · obtain ⟨a, b, rfl⟩ := exists_eq_sum_loops x
      have h0 := hTM.meridianClass_independent hT (Sum.elim b a) ((hsum a b).symm.trans hx)
      have ha : ∀ i, a i = 0 := fun i => h0 (.inr i)
      have hb : ∀ i, b i = 0 := fun i => h0 (.inl i)
      simp only [ha, hb, zero_zsmul, Finset.sum_const_zero, add_zero]
    · obtain ⟨n, rfl⟩ := exists_eq_sum_meridianClass h y
      exact ⟨_, (hsum (n ∘ .inr) (n ∘ .inl)).trans (Finset.sum_congr rfl fun c _ => by
        rcases c with i | i <;> rfl)⟩
  exact ⟨ht, he ▸ ht, he⟩

/-- **A Lagrangian class with the linking matrix of the product is that of a cylinder.** -/
theorem exists_cylinder_of_hasLinking {c : LagrangianClass g g}
    (h : c.HasLinking (fromBlocks 0 1 1 0)) : ∃ x : CylinderLie.Cylinder g, x.1 = c.1 :=
  let ⟨M, hM, hL⟩ := h
  ⟨⟨c.1, M, hM, isHomologyCylinder_of_isLinkingMatrix hL⟩, rfl⟩

end FurtherTheory.CylinderValues

end
