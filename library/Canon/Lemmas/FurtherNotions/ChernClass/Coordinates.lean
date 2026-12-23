/-
The Chern classes of a bundle with coordinates.
-/
import Canon.Lemmas.FurtherNotions.ChernClass.CoverProduct
import Canon.Lemmas.FurtherNotions.ChernClass.HyperplaneClass
import Canon.Lemmas.FurtherNotions.ChernClass.Orbibundle

/-!
# The Chern classes of a bundle with coordinates

A bundle of rank `r` with `r` linear coordinates on the fibres is trivial.  The fibres of its
projective completion then have `r + 1` homogeneous coordinates without a common zero, so that the
power `r + 1` of the class of the divisor at infinity is zero.

## Main definitions

* `FurtherNotions.ChernClass.vectorFrame`, `FurtherNotions.ChernClass.coneFrame`: linear coordinates as
  homogeneous functions.

## Main results

* `FurtherNotions.ChernClass.hyperplaneClass_pow_eq_zero`.
* `FurtherNotions.ChernClass.isChernClasses_of_coordinates`.
-/

open Set AlgebraicTopology StableMappingClass.Recon OpenCochains GromovWitten

noncomputable section

namespace FurtherNotions.ChernClass

variable {V : Type} [MulAction ℂ V] [TopologicalSpace V]

section NonzeroLines

variable {f : C(CompletionCone V, ℂ)} (hf : IsHomogeneous f)

/-- The lines on which a homogeneous function is not zero. -/
def nonzeroLines (f : C(CompletionCone V, ℂ)) : Set (ProjectiveCompletion V) :=
  CompletionCone.toCompletion V '' {q | f q ≠ 0}

include hf

/-- A line belongs to them when the function is not zero at a pair on it. -/
theorem toCompletion_mem_nonzeroLines_iff {q : CompletionCone V} :
    CompletionCone.toCompletion V q ∈ nonzeroLines f ↔ f q ≠ 0 := by
  refine ⟨?_, fun h => ⟨q, h, rfl⟩⟩
  rintro ⟨q', h, hq⟩
  obtain ⟨t, rfl⟩ := CompletionCone.toCompletion_eq_iff.1 hq
  refine fun h0 => h ?_
  have h1 := hf ⟨t, Subgroup.mem_top t⟩ q'
  exact (mul_eq_zero.1 (h1.symm.trans h0)).resolve_left (Units.ne_zero _)

/-- They form an open set. -/
theorem isOpen_nonzeroLines : IsOpen (nonzeroLines f) := by
  rw [← (CompletionCone.isQuotientMap_toCompletion V).isOpen_preimage,
    show CompletionCone.toCompletion V ⁻¹' nonzeroLines f = {q | f q ≠ 0} from
      Set.ext fun q => toCompletion_mem_nonzeroLines_iff hf]
  exact isOpen_ne_fun f.continuous continuous_const

end NonzeroLines

/-- **A power of the class of the hyperplanes is zero** when as many homogeneous functions have no
common zero. -/
theorem hyperplaneClass_pow_eq_zero [ContinuousSMul ℂ V]
    (F : CharacterFrame (CompletionCone V) ⊤ scalarCharacter) {m : ℕ}
    {f : Fin m → C(CompletionCone V, ℂ)} (hf : ∀ i, IsHomogeneous (f i))
    (h : ∀ x, ∃ i, f i x ≠ 0) : ComplexCohomology.of 2 (hyperplaneClass F) ^ m = 0 := by
  refine pow_eq_zero_of_iUnion_eq_univ (S := fun i => nonzeroLines (f i))
    (fun i => isOpen_nonzeroLines (hf i)) (eq_univ_of_forall fun p => ?_) fun i =>
      ⟨_, forget_completionSection F (hf i) fun q => (toCompletion_mem_nonzeroLines_iff (hf i)).1⟩
  obtain ⟨q, rfl⟩ := (CompletionCone.isQuotientMap_toCompletion V).surjective p
  obtain ⟨i, hi⟩ := h q
  exact mem_iUnion.2 ⟨i, q, hi, rfl⟩

section Coordinates

variable {r : ℕ} {f : Fin r → C(V, ℂ)} (hf : ∀ i (a : ℂ) x, f i (a • x) = a * f i x)
  (h : ∀ x, (∀ i, f i x = 0) → (0 : ℂ) • x = x)

/-- The linear coordinates of a bundle, on the vectors other than zero. -/
def vectorFrame : CharacterFrame (NonzeroVector V) ⊤ scalarCharacter :=
  frame (f := fun i => (f i).comp ⟨fun x : NonzeroVector V => x.1, continuous_subtype_val⟩)
    (fun i _ _ => hf i _ _) fun x => not_forall.1 fun h' => x.2 (h _ h')

variable (f) in
/-- The homogeneous coordinates of the pairs of a vector and a number. -/
def coneCoordinate : Fin (r + 1) → C(CompletionCone V, ℂ) :=
  Fin.cons ⟨fun q => q.1.2, (continuous_coneVal V).snd⟩ fun i =>
    (f i).comp ⟨fun q => q.1.1, (continuous_coneVal V).fst⟩

include hf in
/-- They are homogeneous. -/
theorem isHomogeneous_coneCoordinate : ∀ i, IsHomogeneous (coneCoordinate f i) :=
  Fin.cases (fun _ _ => rfl) fun i _ _ => hf i _ _

include h in
/-- They have no common zero. -/
theorem exists_coneCoordinate_ne_zero (q : CompletionCone V) : ∃ i, coneCoordinate f i q ≠ 0 := by
  rcases q.2 with hq | hq
  · obtain ⟨i, hi⟩ := not_forall.1 fun h' => hq (h _ h')
    exact ⟨i.succ, hi⟩
  · exact ⟨0, hq⟩

/-- The linear coordinates of a bundle, on the pairs of a vector and a number. -/
def coneFrame : CharacterFrame (CompletionCone V) ⊤ scalarCharacter :=
  frame (isHomogeneous_coneCoordinate hf) (exists_coneCoordinate_ne_zero h)

end Coordinates

/-- **The Chern classes of a bundle with coordinates**: if `r` continuous functions are linear on
the fibres of a bundle of rank `r` and have common zeros in the zero vectors alone, then the Chern
classes of positive degree are zero. -/
theorem isChernClasses_of_coordinates [ContinuousSMul ℂ V] {B : Type} [TopologicalSpace B]
    {p : C(V, B)} {r : ℕ} (hV : IsComplexOrbibundle p r) {f : Fin r → C(V, ℂ)}
    (hf : ∀ i (a : ℂ) x, f i (a • x) = a * f i x)
    (h : ∀ x, (∀ i, f i x = 0) → (0 : ℂ) • x = x) {c : ℕ → ComplexCohomology B} (hc0 : c 0 = 1)
    (hc : ∀ j, j ≠ 0 → c j = 0) : IsChernClasses p r c := by
  obtain ⟨π, hπ⟩ := exists_completionProj hV.proj_smul
  refine ⟨hV, hc0, fun j hj => hc j (Nat.ne_zero_of_lt hj), fun j => ?_, π, _, hπ,
    isInfinityClass_hyperplaneClass (coneFrame hf h), ?_⟩
  · rcases eq_or_ne j 0 with rfl | hj
    · exact ⟨_, hc0⟩
    · exact ⟨0, (hc j hj).trans (map_zero _).symm⟩
  rw [Finset.sum_eq_single 0 (fun j _ hj => by rw [hc j hj, map_zero, zero_mul])
    fun h => absurd (Finset.mem_range.2 (Nat.succ_pos r)) h, hc0, map_one, one_mul]
  exact hyperplaneClass_pow_eq_zero _ (isHomogeneous_coneCoordinate hf)
    (exists_coneCoordinate_ne_zero h)

end FurtherNotions.ChernClass
