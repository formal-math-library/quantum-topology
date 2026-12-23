/-
The first Chern class of a line bundle.
-/
import Canon.Lemmas.FurtherNotions.ChernClass.HyperplaneClass
import Canon.Lemmas.FurtherNotions.ChernClass.InfinityProduct
import Canon.Lemmas.RelativeCohomology.Forget
import Canon.Lemmas.StableMappingClass.Recon.Pushforward.Vanishing

/-!
# The first Chern class of a line bundle

The lines in the fibres of a line bundle `V` are the points of the base.  Near the divisor at
infinity the class of this divisor is the pull-back of the Euler class of the line bundle dual to
`V`, which is therefore minus the first Chern class of `V`.

## Main results

* `FurtherNotions.ChernClass.sub_mul_hyperplaneClass`: the relation on the projective completion.
* `FurtherNotions.ChernClass.isChernClasses_line_iff`.
-/

open Set AlgebraicTopology StableMappingClass.Recon OpenCochains GromovWitten

noncomputable section

namespace FurtherNotions.ChernClass

variable {V B : Type} [MulAction ℂ V] [TopologicalSpace V] [ContinuousSMul ℂ V] [TopologicalSpace B]
  {p : C(V, B)} {z : C(B, V)} {π : C(ProjectiveCompletion V, B)}
  (F : CharacterFrame (CompletionCone V) ⊤ scalarCharacter)
  (F' : CharacterFrame (NonzeroVector V) ⊤ scalarCharacter) (hV : IsOpen {x : V | (0 : ℂ) • x ≠ x})
  (hp : ∀ (a : ℂ) x, p (a • x) = p x)

include F' hV in
/-- The relation on the projective completion of a line bundle. -/
theorem sub_mul_hyperplaneClass (hπ : ∀ x t h, π (.mk x t h) = p x)
    {e : singularCohomologyB ℂ B ℂ 2}
    (he : singularCohomologyB.map ℂ ℂ 2 (orbitProj hp) e = F'.euler ℂ) :
    (ComplexCohomology.of 2 (hyperplaneClass F) - ComplexCohomology.pullback π
      (ComplexCohomology.of 2 e)) * ComplexCohomology.of 2 (hyperplaneClass F) = 0 := by
  have hf : ∀ (k : (⊤ : Subgroup (Unit → ℂˣ))) (x : NonzeroVector V),
      (0 : C(NonzeroVector V, ℂ)) (k • x) = (scalarCharacter k : ℂ) * 0 :=
    fun _ _ => (mul_zero _).symm
  have hz : singularCohomologyB.map ℂ ℂ 2 (infinityBundleMap V)
      (hyperplaneClass F - singularCohomologyB.map ℂ ℂ 2 π e) = 0 := by
    rw [← map_map_characterSection F' hf (singularCohomologyB.map ℂ ℂ 2 (infinityBundleMap V) _)]
    refine (congrArg _ ?_).trans (map_zero _)
    rw [map_sub, map_sub, singularCohomologyB.map_map, singularCohomologyB.map_map,
      singularCohomologyB.map_map, sub_eq_zero]
    refine (map_hyperplaneClass F F' ((NonzeroVector.pair V).comp ⟨fun x => (x, 0), by fun_prop⟩)
      (fun t x => Subtype.ext (Prod.ext rfl (mul_zero _).symm)) fun _ => rfl).trans
        (he.symm.trans (congrArg (fun k => singularCohomologyB.map ℂ ℂ 2 k e) ?_))
    ext x
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective x
    exact (hπ _ _ _).symm
  have hι := isOpenEmbedding_infinityBundleMap hV
  have hP : ComplexCohomology.of 2 (hyperplaneClass F) - ComplexCohomology.pullback π
      (ComplexCohomology.of 2 e) = ComplexCohomology.of 2 (hyperplaneClass F -
        singularCohomologyB.map ℂ ℂ 2 π e) := by
    rw [map_sub]
    exact congrArg _ (singularCohomologyRingMap_of _ _ _ _)
  rw [hP]
  refine StableMappingClass.ComplexCohomology.mul_eq_zero_of_cover hι.isOpen_range
    (CompletionCone.isOpen_finitePart V) (eq_univ_of_forall (mem_range_infinityBundleMap_or V)) ?_
      ?_
  · refine (singularCohomologyRingMap_of _ _ _ _).trans ?_
    have h : (ContinuousMap.id _).restrict (range (infinityBundleMap V)) =
        (infinityBundleMap V).comp (hι.isEmbedding.toHomeomorph.symm : C(_, _)) :=
      ContinuousMap.ext fun x => (congrArg Subtype.val
        (hι.isEmbedding.toHomeomorph.apply_symm_apply x)).symm
    rw [h, ← singularCohomologyB.map_map, hz, map_zero, map_zero]
  · refine (singularCohomologyRingMap_of _ _ _ _).trans ?_
    rw [← forget_completionSection F (f := ⟨fun q => q.1.2, (continuous_coneVal V).snd⟩)
      (fun _ _ => rfl) fun q => CompletionCone.toCompletion_mem_finitePart_iff.1,
      relativeCohomology.map_restrict_forget, map_zero]

include F hV in
/-- **The first Chern class of a line bundle** `V` is minus the class of degree two that pulls back
to the Euler class over the space of lines in the fibres. -/
theorem isChernClasses_line_iff (hp1 : IsComplexOrbibundle p 1) (hz : ∀ x, z (p x) = (0 : ℂ) • x)
    {s : C(B, OrbitSpace (⊤ : Subgroup (Unit → ℂˣ)) (NonzeroVector V))}
    (hs : (orbitProj hp).comp s = ContinuousMap.id B) {e : singularCohomologyB ℂ B ℂ 2}
    (he : singularCohomologyB.map ℂ ℂ 2 (orbitProj hp) e = F'.euler ℂ)
    {c : ℕ → ComplexCohomology B} : IsChernClasses p 1 c ↔
      c 0 = 1 ∧ c 1 = -ComplexCohomology.of 2 e ∧ ∀ j, 1 < j → c j = 0 := by
  constructor
  · rintro ⟨-, h0, h1, -, π, ζ, hπ, hζ, h⟩
    refine ⟨h0, eq_neg_of_add_eq_zero_left (eq_zero_of_pullback_mul F' hp hz hπ hs hζ ?_), h1⟩
    have hr := sub_mul_hyperplaneClass F F' hV hp hπ he
    rw [isInfinityClass_unique hV F' (isInfinityClass_hyperplaneClass F) hζ, sub_mul,
      sub_eq_zero] at hr
    rw [Finset.sum_range_succ, Finset.sum_range_one, h0, map_one, one_mul, pow_one, pow_two, hr,
      add_comm, ← add_mul, ← map_add] at h
    exact h
  · rintro ⟨h0, h1, h2⟩
    obtain ⟨π, hπ⟩ := exists_completionProj hp
    refine ⟨hp1, h0, h2, fun j => ?_, π, _, hπ, isInfinityClass_hyperplaneClass F, ?_⟩
    · match j with
      | 0 => exact ⟨_, h0⟩
      | 1 => exact ⟨-e, h1.trans (map_neg _ e).symm⟩
      | j + 2 => exact ⟨0, (h2 _ (by omega)).trans (map_zero _).symm⟩
    rw [Finset.sum_range_succ, Finset.sum_range_one, h0, h1, map_one, one_mul, pow_one, pow_two,
      ← add_mul, map_neg, ← sub_eq_add_neg]
    exact sub_mul_hyperplaneClass F F' hV hp hπ he

end FurtherNotions.ChernClass
