import Canon.Lemmas.Links3.CharacterVariety.CommutingPair
import Canon.Lemmas.Links3.CharacterVariety.GenericRepresentation
import Canon.Lemmas.Links3.Proofs.CharacterVariety.RepresentationRing
import Canon.Other.Proofs.Lemmas.CharacterVariety.CharacterRigidity.GenericPoint

/-!
# Generic points of the representation variety: two versions that agree

A representation of a group in `SL₂(Ω)` is generic over `k` in the official sense when it is a
generic point of an irreducible component of the representation variety. For a surface group some
proofs in the library take a representation in `SL₂(ℂ)` that comes from the universal one by an
injective homomorphism of rings. This homomorphism embeds `ℂ` in `ℂ`, as a field over which the
representation is generic.

The universal representation ring of the fundamental group of a closed orientable surface has no
zero divisors, so the representation variety of such a group has only one component.

## Main results

* `Published3.Links.GenericPoint.isDomain_repRing_surfaceGroup`: the universal representation ring
  of a surface group has no zero divisors.
* `Published3.Links.GenericPoint.isGenericPoint_iff`: the two versions agree.
-/

open scoped MatrixGroups commutatorElement

namespace Published3.Links.GenericPoint

open _root_.CharacterVariety Canon.CharacterVariety.CharacterRigidity

/-- The universal representation ring of the fundamental group of a closed orientable surface has no
zero divisors. -/
theorem isDomain_repRing_surfaceGroup : ∀ g : ℕ, IsDomain (RepRing ℂ (SurfaceGroup g))
  | 0 => by
    have h1 : Subgroup.closure (∅ : Set (SurfaceGroup 0)) = ⊤ := by
      rw [← PresentedGroup.closure_range_of, Set.range_eq_empty]
    have h2 := CommutingPair.eq_top_of_univMatrix_mem h1 (⊥ : Subalgebra ℂ (RepRing ℂ _)) (by simp)
    have h3 : Function.Injective (RepRing.liftHom (k := ℂ) (1 : SurfaceGroup 0 →* SL(2, ℂ))) := by
      refine (injective_iff_map_eq_zero _).2 fun r hr => ?_
      obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 (h2 ▸ Algebra.mem_top : r ∈ _)
      rw [AlgHom.commutes] at hr
      rw [show c = 0 from hr, map_zero]
    exact h3.isDomain (RepRing.liftHom (k := ℂ) (1 : SurfaceGroup 0 →* SL(2, ℂ))).toRingHom
  | 1 => by
    have h1 : Canon.SurfaceWord.orientableWord 1 =
        ⁅FreeGroup.of ((0, 0) : Fin 1 × Fin 2), FreeGroup.of (0, 1)⁆ := by
      simp [Canon.SurfaceWord.orientableWord]
    refine CommutingPair.isDomain_repRing two_ne_zero (g := fun i => PresentedGroup.of (0, i))
      ?_ ?_ fun L _ M hM => ⟨PresentedGroup.toGroup (f := fun x => M x.2) ?_, fun i => ?_⟩
    · rw [← PresentedGroup.closure_range_of]
      have h2 : Function.Surjective fun i : Fin 2 => ((0, i) : Fin 1 × Fin 2) :=
        fun x => ⟨x.2, Prod.ext (Subsingleton.elim _ _) rfl⟩
      exact congrArg Subgroup.closure (h2.range_comp (PresentedGroup.of (rels := _)))
    · rw [← commutatorElement_eq_one_iff_mul_comm]
      exact (map_commutatorElement _ _ _).symm.trans (h1 ▸ PresentedGroup.one_of_mem rfl)
    · rintro _ rfl
      rw [h1, map_commutatorElement, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
      exact commutatorElement_eq_one_iff_mul_comm.2 hM
    · exact PresentedGroup.toGroup.of _
  | g + 2 => by
    have := Canon.CharacterVariety.Relator.isDomain_representationRing_orientableWord
      (g := g + 2) (by omega)
    exact (repRingEquiv (SurfaceGroup (g + 2))).toMulEquiv.isDomain _

/-- Let the representation variety of a group over `Ω` be irreducible and reduced. A representation
over a field `Ω` into which `ι₀` maps `ℂ` is generic over `ℂ` exactly when it comes from the
universal representation by an injective homomorphism of rings that extends `ι₀`. -/
theorem isGenericRepresentation_iff_exists {Ω Γ : Type*} [Field Ω] [Group Γ]
    [IsDomain (RepRing Ω Γ)] (ι₀ : ℂ →+* Ω) (ρ : Γ →* SL(2, Ω)) :
    @IsGenericRepresentation ℂ Ω _ _ _ ι₀.toAlgebra _ ρ ↔
      ∃ ι : Canon.CharacterVariety.representationRing Γ →+* Ω, ι.comp (algebraMap ℂ _) = ι₀ ∧
        Function.Injective ι ∧ ∀ w, ρ w = Matrix.SpecialLinearGroup.map ι
          (Canon.CharacterVariety.universalRepresentation Γ w) := by
  let : Algebra ℂ Ω := ι₀.toAlgebra
  have h : RepRing.liftHom (k := ℂ) ρ =
      Canon.CharacterVariety.evalRepresentation ρ ∘ (repRingEquiv Γ).toEquiv :=
    funext fun x => (RepresentationRing.evalRepresentation_repRingEquiv ρ x).symm
  rw [Published3.CharacterVariety.isGenericRepresentation_iff_injective, h,
    (repRingEquiv Γ).toEquiv.injective_comp]
  refine ⟨fun hρ => ⟨(Canon.CharacterVariety.evalRepresentation ρ).toRingHom,
    (Canon.CharacterVariety.evalRepresentation ρ).comp_algebraMap, hρ,
    fun w => (Canon.CharacterVariety.map_evalRepresentation ρ w).symm⟩, ?_⟩
  rintro ⟨ι, hι₀, hι, hρ⟩
  have hev : Canon.CharacterVariety.evalRepresentation ρ =
      { ι with commutes' := fun c => RingHom.congr_fun hι₀ c } :=
    Canon.CharacterVariety.representationRing_algHom_ext fun w i j => by
      rw [Canon.CharacterVariety.evalRepresentation_universalMatrix, hρ]
      rfl
  rw [hev]
  exact hι

/-- **Generic points.** A representation of a surface group is generic in the sense of the proofs
exactly when, for some embedding of `ℂ` in `ℂ`, it is generic over the embedded field. -/
theorem isGenericPoint_iff {g : ℕ} (ρ : SurfaceGroup g →* SL(2, ℂ)) :
    Canon.CharacterVariety.CharacterRigidity.IsGenericPoint ρ ↔
      ∃ ι₀ : ℂ →+* ℂ, @IsGenericRepresentation ℂ ℂ _ _ _ ι₀.toAlgebra _ ρ := by
  have := isDomain_repRing_surfaceGroup g
  simp only [isGenericRepresentation_iff_exists]
  exact ⟨fun ⟨ι, hι, h⟩ => ⟨_, ι, rfl, hι, h⟩, fun ⟨_, ι, _, hι, h⟩ => ⟨ι, hι, h⟩⟩

end Published3.Links.GenericPoint
