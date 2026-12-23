/-
The positive systems and the Euler form of a word of the proofs about non-crossing partitions.
-/
import Canon.Lemmas.GarsideBaxter.Artin.FiniteType
import Canon.Lemmas.GarsideBaxter.NonCrossing.Meet
import Canon.Lemmas.Links3.Proofs.Coxeter.EulerForm
import Canon.Published3.Coxeter.PositiveRoots

/-!
# Positive systems and the Euler form of a word

The proofs about non-crossing partitions start from a positive definite matrix, a set of vectors
with the properties of the positive roots, and the form that a word in the simple reflections cuts
out of the matrix. For the matrix of a Coxeter group these are the positive roots of the group and
the Euler form of a Coxeter element.

## Main results

* `Published3.Links.PositiveSystem.wordForm_eq`
* `Published3.Links.PositiveSystem.isPositiveSystem_iff`
-/

open GarsideBaxter GarsideBaxter.NonCrossing

namespace Published3.Links.PositiveSystem

variable {B : Type*} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} {R R' : Set (B → ℝ)}

/-- **The form of a word is the Euler form** with its arguments exchanged, if the word contains
every letter once. -/
theorem wordForm_eq {l : List B} (hl : l.Nodup) (hmem : ∀ b, b ∈ l) (x y : B → ℝ) :
    wordForm M.geometricCartanMatrix l x y = Coxeter.eulerForm M l y x := by
  rw [NonCrossing.wordForm_eq hl hmem, EulerForm.eulerForm_eq, LinearMap.BilinForm.flip_apply]

/-- Of two positive systems for the same matrix the first is contained in the second. -/
private theorem subset_of_isPositiveSystem (h : IsPositiveSystem M.geometricCartanMatrix R)
    (h' : IsPositiveSystem M.geometricCartanMatrix R') : R ⊆ R' := by
  intro b hb
  have hu : IsPositiveSystem M.geometricCartanMatrix (R ∪ R') :=
    { posDef := h.posDef
      nonneg := fun c hc => hc.elim (h.nonneg c) (h'.nonneg c)
      norm := fun c hc => hc.elim (h.norm c) (h'.norm c)
      single_mem := fun j => .inl (h.single_mem j)
      refl_mem := fun j c hc hne => hc.imp (h.refl_mem j c · hne) (h'.refl_mem j c · hne) }
  have hl : (Finset.univ.toList : List B).Nodup := Finset.nodup_toList _
  have hmem : ∀ s : B, s ∈ (Finset.univ.toList : List B) := fun s =>
    Finset.mem_toList.2 (Finset.mem_univ s)
  have hsupp : IsSupported (Finset.univ.toList : List B) b := fun s hs => absurd (hmem s) hs
  obtain ⟨L, -, -, ⟨f, hf⟩, -⟩ := h'.hasUniqueDecomposition hl hsupp (h.nonneg b hb)
  obtain ⟨L', -, -, -, hL'⟩ := hu.hasUniqueDecomposition hl hsupp (h.nonneg b hb)
  have hself : wordForm M.geometricCartanMatrix Finset.univ.toList b b = 1 := by
    have h1 := eulerForm_add_flip M hmem b b
    have h2 : cartanForm M b b = 2 := (cartanForm_eq_dotProduct M b b).trans (h.norm b hb)
    rw [NonCrossing.wordForm_eq hl hmem]
    linarith
  have h1 := hL' L.toFinset f ⟨fun c hc => .inr (hf.mem c hc), hf.supported, hf.compatible, hf.pos,
    hf.sum_eq⟩
  have h2 := hL' {b} (fun _ => 1) ⟨by simpa using .inl hb, by simpa using hsupp,
    by simp [hself], by simp, by simp⟩
  exact hf.mem b (h1.trans h2.symm ▸ Finset.mem_singleton_self b)

/-- **The positive system of a Coxeter group is the set of its positive roots.** There is one if
and only if the matrix is positive definite, that is for a finite group. -/
theorem isPositiveSystem_iff :
    IsPositiveSystem M.geometricCartanMatrix R ↔
      M.geometricCartanMatrix.PosDef ∧ R = Coxeter.positiveRoots M := by
  have key : M.geometricCartanMatrix.PosDef →
      IsPositiveSystem M.geometricCartanMatrix (Coxeter.positiveRoots M) := fun hM => by
    have := finite_group_of_posDef M hM
    convert isPositiveSystem_roots (M := M) using 1
    ext α
    refine and_congr_left' (exists_congr fun w => exists_congr fun s => ?_)
    unfold Coxeter.root
    congr!
  refine ⟨fun h => ⟨h.posDef, ?_⟩, ?_⟩
  · exact (subset_of_isPositiveSystem h (key h.posDef)).antisymm
      (subset_of_isPositiveSystem (key h.posDef) h)
  · rintro ⟨hM, rfl⟩
    exact key hM

end Published3.Links.PositiveSystem
