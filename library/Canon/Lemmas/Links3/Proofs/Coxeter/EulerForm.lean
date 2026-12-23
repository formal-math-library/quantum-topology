import Canon.Lemmas.GarsideBaxter.Artin.PositiveRoot
import Canon.Lemmas.Links3.Coxeter.RootReflection
import Canon.Published3.Coxeter.EulerForm
import Canon.Published3.Coxeter.PositiveRoot
import Canon.Published3.Coxeter.ReflectionFactorization

/-!
# The Euler form and the reflections of a Coxeter group

The proofs about the intervals below a Coxeter element use the transpose of the official Euler form,
the official positive roots and the official reduced reflection factorisations.

## Main results

* `Published3.Links.EulerForm.eulerMatrix_eq`, `Published3.Links.EulerForm.eulerForm_eq`,
  `Published3.Links.EulerForm.projectiveRoot_eq`
* `Published3.Links.EulerForm.isReducedFactorization_iff`,
  `Published3.Links.EulerForm.isReflectionBelow_iff`
* `Published3.Links.EulerForm.positiveRoot_eq`
-/

namespace Published3.Links.EulerForm

section Form

variable {B : Type*} [DecidableEq B] (M : CoxeterMatrix B) (l : List B)

/-- The matrix of the form in the proofs is the transpose of that of the official Euler form. -/
theorem eulerMatrix_eq : GarsideBaxter.eulerMatrix M l = (Coxeter.eulerMatrix M l).transpose := by
  ext s t
  simp [GarsideBaxter.eulerMatrix, Coxeter.eulerMatrix, eq_comm, M.geometricCartanMatrix_comm t s]

variable [Fintype B]

/-- The form in the proofs is the official Euler form with its arguments exchanged. -/
theorem eulerForm_eq : GarsideBaxter.eulerForm M l = (Coxeter.eulerForm M l).flip := by
  refine LinearMap.BilinForm.ext_basis (Pi.basisFun ℝ B) fun s t => ?_
  rw [LinearMap.BilinForm.flip_apply, GarsideBaxter.eulerForm, eulerMatrix_eq, Coxeter.eulerForm]
  simp

/-- The two roots at a letter of a word are equal. -/
theorem projectiveRoot_eq (s : B) :
    GarsideBaxter.projectiveRoot M l s = Coxeter.projectiveRoot M l s :=
  rfl

/-- The two positive roots of a reflection are equal. -/
theorem positiveRoot_eq (t : M.Group) :
    GarsideBaxter.positiveRoot M t = Coxeter.positiveRoot M t := by
  by_cases h : ∃ f ∈ Coxeter.positiveRoots M, Coxeter.reflection M f = t
  · rw [Coxeter.positiveRoot, dif_pos h]
    obtain ⟨hf, ht⟩ := h.choose_spec
    rw [← Coxeter.reflectionOf_eq_reflection] at ht
    rw [Coxeter.mem_positiveRoots_iff] at hf
    conv_lhs => rw [← ht]
    exact GarsideBaxter.positiveRoot_reflectionOf hf.1 hf.2
  · rw [Coxeter.positiveRoot, dif_neg h]
    refine dif_neg fun ⟨f, hf, hp, ht⟩ => h ⟨f, Coxeter.mem_positiveRoots_iff.2 ⟨hf, hp⟩, ?_⟩
    rw [← Coxeter.reflectionOf_eq_reflection, ht]

end Form

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The reduced reflection factorisations are the official ones. -/
theorem isReducedFactorization_iff (u : W) (l : List W) :
    GarsideBaxter.IsReducedFactorization cs u l ↔ Coxeter.IsReducedFactorization cs u l :=
  ⟨fun ⟨h, h', h''⟩ => ⟨h, h', h''⟩, fun ⟨h, h', h''⟩ => ⟨h, h', h''⟩⟩

/-- The reflections below an element are the official ones. -/
theorem isReflectionBelow_iff (u t : W) :
    GarsideBaxter.IsReflectionBelow cs u t ↔ Coxeter.IsReflectionBelow cs u t := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    rw [GarsideBaxter.mem_reflectionInterval, GarsideBaxter.reflectionLength_of_isReflection h.1,
      h.1.inv, add_comm]
    exact h.2
  · rintro ⟨h, h'⟩
    refine ⟨h, ?_⟩
    rwa [GarsideBaxter.mem_reflectionInterval, GarsideBaxter.reflectionLength_of_isReflection h,
      h.inv, add_comm] at h'

end Published3.Links.EulerForm
