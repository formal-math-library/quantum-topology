/-
The representation spaces of a Heegaard splitting in the proofs and in the official definitions.
-/
import Canon.Bridge.Proofs.Casson.Heegaard.IndependenceFoxSum
import Canon.Bridge.Proofs.Casson.Heegaard.LocusQuotient
import Canon.Published2.Casson.Representations

/-!
# The representation spaces of a Heegaard splitting

The proofs record a representation of a surface group of genus `g` in `SU(2)` by one family of
`2 g` matrices, indexed by the pairs of a number below `g` and a letter, the official definitions by
two families of `g` matrices.

## Main definition

* `Published2.Links.CassonRepresentations.splitPairs`: the correspondence between the families, a
  homeomorphism.

## Main results

* `Published2.Links.CassonRepresentations.image_surfaceRepresentations`: the spaces of irreducible
  representations of the surface agree.
* `Published2.Links.CassonRepresentations.image_handlebodyImage`: the images of the irreducible
  representations of a handlebody agree.
-/

open Matrix

noncomputable section

namespace Published2.Links.CassonRepresentations

variable {g : ℕ}

/-- A family of elements indexed by the `2 g` standard generators, as the pair of the families of
the values on the generators of either kind. -/
def splitPairs (g : ℕ) (G : Type*) [TopologicalSpace G] :
    (Fin g × Fin 2 → G) ≃ₜ (Fin g → G) × (Fin g → G) where
  toFun x := (fun i => x (i, 0), fun i => x (i, 1))
  invFun u j := ![u.1 j.1, u.2 j.1] j.2
  left_inv x := by
    funext ⟨i, s⟩
    fin_cases s <;> rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by
    refine continuous_pi fun ⟨i, s⟩ => ?_
    fin_cases s
    · exact (continuous_apply i).comp continuous_fst
    · exact (continuous_apply i).comp continuous_snd

/-- The tuples of the proofs without an invariant line are those whose representation of the free
group on the letters is irreducible in the official sense. -/
theorem isIrreducible_lift_iff (x : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ) :
    SU2Rep.IsIrreducible (FreeGroup.lift (Sum.elim (fun i => x (i, 0)) fun i => x (i, 1))) ↔
      Canon.CassonHeegaard.IsIrreducibleTuple x := by
  let c : Fin g × Fin 2 → FreeGroup (Fin g ⊕ Fin g) := fun j =>
    ![FreeGroup.of (Sum.inl j.1), FreeGroup.of (Sum.inr j.1)] j.2
  refine Casson.HeegaardLocus.isIrreducible_iff_isIrreducibleTuple (c := c) (fun w => ?_) ?_
  · refine ⟨FreeGroup.lift (Sum.elim (fun i => FreeGroup.of (i, 0)) fun i => FreeGroup.of (i, 1)) w,
      DFunLike.congr_fun (FreeGroup.ext_hom ((FreeGroup.lift c).comp _) (MonoidHom.id _) ?_) w⟩
    rintro (i | i) <;> simp [c]
  · rintro ⟨i, s⟩
    fin_cases s <;> simp [c]

/-- The space of irreducible representations of the surface group in the proofs is the official
one. -/
theorem image_surfaceRepresentations (g : ℕ) :
    splitPairs g _ '' Canon.CassonHeegaard.surfaceRepresentations g =
      Published2.Casson.surfaceRepresentations g := by
  ext u
  obtain ⟨x, rfl⟩ := (splitPairs g _).surjective u
  rw [(splitPairs g _).injective.mem_set_image]
  exact and_congr (by rw [Canon.CassonHeegaard.relatorValue, Bridge.lift_orientableWord]; rfl)
    (isIrreducible_lift_iff x).symm

/-- The image of the irreducible representations of a handlebody in the proofs is the official one,
for the free group as the group of the handlebody. -/
theorem image_handlebodyImage (w : Fin g × Fin 2 → FreeGroup (Fin g)) :
    splitPairs g _ '' Canon.CassonHeegaard.handlebodyImage w =
      Published2.Casson.handlebodyImage (fun i => w (i, 0)) fun i => w (i, 1) := by
  have hirr : ∀ ρ : FreeGroup (Fin g) →* specialUnitaryGroup (Fin 2) ℂ,
      SU2Rep.IsIrreducible ρ ↔ Canon.CassonHeegaard.IsIrreducibleTuple fun i => ρ (.of i) :=
    fun ρ => Casson.HeegaardLocus.isIrreducible_iff_isIrreducibleTuple (c := FreeGroup.of)
      (fun w => ⟨w, FreeGroup.lift_of_apply w⟩) fun _ => rfl
  ext u
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨FreeGroup.lift v, (hirr _).2 (by simpa using hv), rfl⟩
  · rintro ⟨ρ, hρ, rfl⟩
    have h : FreeGroup.lift (fun i => ρ (.of i)) = ρ := FreeGroup.ext_hom _ _ fun _ => by simp
    have h' : Canon.CassonHeegaard.restriction w (fun i => ρ (.of i)) = fun j => ρ (w j) :=
      funext fun j => DFunLike.congr_fun h (w j)
    exact ⟨_, ⟨_, (hirr ρ).1 hρ, rfl⟩, congrArg (splitPairs g _) h'⟩

end Published2.Links.CassonRepresentations
