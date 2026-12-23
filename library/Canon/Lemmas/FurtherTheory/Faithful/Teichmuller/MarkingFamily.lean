/-
Connected families of representations of the surface group lift to matrices of determinant one.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Teichmuller.MarkingHom
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Surface

/-!
# Connected families of representations

A continuous family of matrices of determinant one whose classes satisfy the surface relation
satisfies it up to a sign.  The sign is constant along a connected family, so the family consists
of representations of the surface group when one member is one.

## Main statements

* `FurtherTheory.Faithful.exists_extensionHom_of_central`
* `FurtherTheory.Faithful.exists_relatorHom_of_connected`
-/

open FurtherTheory.Faithful.Marking FlatConnection LowDimensionalTopology.TwistedHodge QuantumRep.SUn
open scoped MatrixGroups

namespace FurtherTheory.Faithful

variable {g : ℕ}

/-- Elements whose surface relator is central are the values at the generators of a homomorphism of
the central extension of the surface group. -/
theorem exists_extensionHom_of_central {G : Type*} [Group G] {v : Fin g × Fin 2 → G}
    (hv : FreeGroup.lift v (FreeGroup.mk (surfaceWord g)) ∈ Subgroup.center G) :
    ∃ h : SurfaceGroupExtension g →* G,
      h (SurfaceGroupExtension.centre g) = FreeGroup.lift v (FreeGroup.mk (surfaceWord g)) ∧
        ∀ x, h (PresentedGroup.of (some x)) = v x := by
  set c := FreeGroup.lift v (FreeGroup.mk (surfaceWord g)) with hc
  have hrels : ∀ r ∈ surfaceExtensionRels g,
      FreeGroup.lift (fun o : Option (Fin g × Fin 2) => o.elim c v) r = 1 := by
    rintro r (rfl | ⟨x, rfl⟩)
    · have e : (FreeGroup.lift fun o : Option (Fin g × Fin 2) => o.elim c v).comp
          (FreeGroup.map some) = FreeGroup.lift v :=
        FreeGroup.ext_hom _ _ fun x => by simp
      rw [map_mul, ← MonoidHom.comp_apply, e, map_inv, FreeGroup.lift_apply_of, Option.elim_none,
        ← hc, mul_inv_cancel]
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, Option.elim_none, Option.elim_some]
      rw [← Subgroup.mem_center_iff.1 hv (v x), mul_inv_cancel_right, mul_inv_cancel]
  exact ⟨PresentedGroup.toGroup hrels, PresentedGroup.toGroup.of hrels,
    fun x => PresentedGroup.toGroup.of hrels⟩

variable {X : Type*} [TopologicalSpace X]

/-- The value of a word at continuous elements is continuous. -/
theorem continuous_freeGroup_lift {G κ : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {A : κ → X → G} (hA : ∀ x, Continuous (A x)) (w : FreeGroup κ) :
    Continuous fun y => FreeGroup.lift (fun x => A x y) w := by
  induction w using FreeGroup.induction_on with
  | C1 => simp only [map_one, continuous_const]
  | of x => simpa only [FreeGroup.lift_apply_of] using hA x
  | inv_of x h =>
    simp only [map_inv]
    exact h.inv
  | mul v w hv hw =>
    simp only [map_mul]
    exact hv.mul hw

/-- **Matrices of determinant one over a connected family of projective representations are the
values of representations when they are so at one point.** -/
theorem exists_relatorHom_of_connected [PreconnectedSpace X] {A : Fin g × Fin 2 → X → SL(2, ℝ)}
    (hA : ∀ x, Continuous (A x)) {τ : X → RelatorGroup g →* PSL(2, ℝ)}
    (hτ : ∀ y x, τ y (PresentedGroup.of x) = (A x y : PSL(2, ℝ))) {ι₀ : RelatorGroup g →* SL(2, ℝ)}
    {y₀ : X} (h₀ : projectivise ι₀ = τ y₀) :
    ∃ f : X → RelatorGroup g →* SL(2, ℝ), ∀ y x, f y (PresentedGroup.of x) = A x y := by
  set W : X → SL(2, ℝ) := fun y =>
    FreeGroup.lift (fun x => A x y) (FreeGroup.mk (surfaceWord g)) with hWdef
  have hW : Continuous W := continuous_freeGroup_lift hA _
  have hW1 : ∀ y, W y = 1 ∨ W y = -1 := fun y => by
    have e : (QuotientGroup.mk' (Subgroup.center SL(2, ℝ))).comp (FreeGroup.lift fun x => A x y) =
        (τ y).comp (PresentedGroup.mk _) := FreeGroup.ext_hom _ _ fun x => by
      rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
      exact (hτ y x).symm
    refine GarsideBaxter.HigherTeichmuller.eq_or_eq_neg_of_coe_eq
      (Eq.symm ((DFunLike.congr_fun e (FreeGroup.mk (surfaceWord g))).trans ?_))
    rw [MonoidHom.comp_apply, PresentedGroup.one_of_mem (Set.mem_singleton _), map_one]
    rfl
  have hcen : ∀ y, W y ∈ Subgroup.center SL(2, ℝ) := fun y => by
    rcases hW1 y with h | h <;> rw [h]
    · exact one_mem _
    · exact Subgroup.mem_center_iff.2 fun a => by rw [mul_neg, neg_mul, mul_one, one_mul]
  choose σ hσc hσ using fun y => exists_extensionHom_of_central (hcen y)
  have hW₀ : W y₀ = 1 := by
    refine (hσc y₀).symm.trans (apply_centre_eq_one (a := 1) (inflate_centre ι₀) fun x => ?_)
    obtain ⟨z, hz, e⟩ := (QuotientGroup.mk'_eq_mk' _).1
      ((DFunLike.congr_fun h₀ (PresentedGroup.of x)).trans (hτ y₀ x))
    exact ⟨z, hz, by rw [one_mul, inv_one, mul_one, markedGenerator_inflate, e]; exact hσ y₀ x⟩
  have hc : ∀ y, σ y (SurfaceGroupExtension.centre g) = 1 := fun y => by
    have hne : (-1 : SL(2, ℝ)) ≠ 1 := fun h => by
      have := congrArg (fun a : SL(2, ℝ) => a.1 0 0) h
      norm_num at this
    have h1 : IsClopen {y | W y = 1} := by
      refine ⟨isClosed_eq hW continuous_const, ?_⟩
      rw [show {y | W y = 1} = {y | W y = -1}ᶜ from Set.ext fun y => ?_]
      · exact (isClosed_eq hW continuous_const).isOpen_compl
      · rcases hW1 y with h | h <;> simp [h, hne, hne.symm]
    rw [hσc]
    exact (h1.eq_univ ⟨y₀, hW₀⟩ ▸ Set.mem_univ y : y ∈ {y | W y = 1})
  choose f hf using fun y => exists_inflate_eq (hc y)
  refine ⟨f, fun y x => ?_⟩
  rw [← markedGenerator_inflate, hf]
  exact hσ y x

end FurtherTheory.Faithful
