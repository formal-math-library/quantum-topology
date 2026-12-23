/-
The parameters of the symmetries whose velocities orient the discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.SignDirections
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.SignedDisc

/-!
# Parameters of the symmetries

The velocities of the symmetries that orient the linearised equation of a disc are those of a basis
of the parameters of the symmetries.

## Main definition

* `KnotContact.symmetryParameter`: the parameters of the velocities `FramedTarget.symmetries`.

## Main results

* `KnotContact.isSymmetryBasis_three`, `KnotContact.isSymmetryBasis_two`: they are a basis.
* `KnotContact.IsDisc.exists_symmetries_eq`: the velocities on the open half plane.

Role: lemma.
-/

open Filter Topology UpperHalfPlane

noncomputable section

namespace KnotContact

/-- The parameters of the symmetries in their order: if there are three, those of translation, of
scaling and of the scaling of covectors; if not, those of scaling and of translation. -/
def symmetryParameter (n : ℕ) (i : Fin n) : ℝ × ℝ × ℝ :=
  if n = 3 then ![(0, 1, 0), (1, 0, 0), (0, 0, 1)] (Fin.ofNat 3 i)
  else ![(1, 0, 0), (0, 1, 0)] (Fin.ofNat 2 i)

/-- With scalings there are three parameters. -/
theorem isSymmetryBasis_three : IsSymmetryBasis (Units.posSubgroup ℝ) (symmetryParameter 3) := by
  have h (w : Fin 3 → ℝ) : ∑ i, w i • symmetryParameter 3 i = (w 1, w 0, w 2) := by
    simp [Fin.sum_univ_three, symmetryParameter, Fin.ofNat]
  refine ⟨Fintype.linearIndependent_iff.2 fun w hw => ?_, fun q => iff_of_true (fun h0 => ?_)
    ⟨![q.2.1, q.1, q.2.2], (h _).trans rfl⟩⟩
  · rw [h, Prod.mk_eq_zero, Prod.mk_eq_zero] at hw
    intro i
    fin_cases i
    exacts [hw.2.1, hw.1, hw.2.2]
  · have h1 : (⟨2, 2⁻¹, by simp, by simp⟩ : ℝˣ) ∈ Units.posSubgroup ℝ := two_pos (α := ℝ)
    rw [h0, Subgroup.mem_bot] at h1
    exact absurd (congrArg Units.val h1) (by simp)

/-- Without scalings there are two. -/
theorem isSymmetryBasis_two : IsSymmetryBasis ⊥ (symmetryParameter 2) := by
  have h (w : Fin 2 → ℝ) : ∑ i, w i • symmetryParameter 2 i = (w 0, w 1, 0) := by
    simp [Fin.sum_univ_two, symmetryParameter, Fin.ofNat]
  refine ⟨Fintype.linearIndependent_iff.2 fun w hw => ?_, fun q => ⟨fun h0 =>
    ⟨![q.1, q.2.1], (h _).trans (Prod.ext rfl (Prod.ext rfl (h0 rfl).symm))⟩, ?_⟩⟩
  · rw [h, Prod.mk_eq_zero, Prod.mk_eq_zero] at hw
    intro i
    fin_cases i
    exacts [hw.1, hw.2.1]
  · rintro ⟨w, rfl⟩ -
    rw [h]

variable {L : Set Phase} {T : FramedTarget} {k : ℕ} {x : Fin k → ℝ} {u c : ℂ → Phase}
  {e : Fin k → ℂ → Phase}

/-- The derivatives of a disc at points of the open half plane. -/
theorem IsDisc.fderivWithin_coe {J : Phase → Phase →L[ℝ] Phase} (hu : IsDisc L J x u c e) (z : ℍ) :
    fderivWithin ℝ u upperHalf z = fderiv ℝ hu.halfMap.toComplex z := by
  have hz : {w : ℂ | 0 < w.im} ∈ 𝓝 (z : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds z.im_pos
  have h1 : upperHalf ∈ 𝓝 (z : ℂ) := mem_of_superset hz fun w (hw : 0 < w.im) => hw.le
  rw [fderivWithin_of_mem_nhds h1]
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [hz] with w (hw : 0 < w.im)
  exact (congrArg u (UpperHalfPlane.ofComplex_apply_of_im_pos hw ▸ rfl : (w : ℂ) = ofComplex w))

/-- **The velocities of the symmetries** on the open half plane. -/
theorem IsDisc.exists_symmetries_eq (hu : IsDisc L T.acs x u c e) (n : ℕ) (i : Fin n) :
    ∃ V : ℂ → Phase, (∀ z : ℍ, V z = hu.halfMap.symmetryMap (symmetryParameter n i) z) ∧
      T.symmetries x u n i = T.field x u V := by
  have h (z : ℍ) (a b d : ℝ) : hu.halfMap.symmetryMap (a, b, d) z =
      fderivWithin ℝ u upperHalf z (a * z + b) + (0, d • (u z).2) := by
    rw [hu.fderivWithin_coe]
    rfl
  have h1 : ∃ V : ℂ → Phase, (∀ z : ℍ, V z = hu.halfMap.symmetryMap (1, 0, 0) z) ∧
      T.scalingField x u = T.field x u V :=
    ⟨fun z => fderivWithin ℝ u upperHalf z z, fun z => by simp [h], rfl⟩
  have h2 : ∃ V : ℂ → Phase, (∀ z : ℍ, V z = hu.halfMap.symmetryMap (0, 1, 0) z) ∧
      T.translationField x u = T.field x u V :=
    ⟨fun z => fderivWithin ℝ u upperHalf z 1, fun z => by simp [h], rfl⟩
  have h3 : ∃ V : ℂ → Phase, (∀ z : ℍ, V z = hu.halfMap.symmetryMap (0, 0, 1) z) ∧
      T.radialField x u = T.field x u V :=
    ⟨fun z => (0, (u z).2), fun z => by simp [h], rfl⟩
  rw [FramedTarget.symmetries, symmetryParameter]
  split_ifs
  · generalize Fin.ofNat 3 (i : ℕ) = j
    fin_cases j
    exacts [h2, h1, h3]
  · generalize Fin.ofNat 2 (i : ℕ) = j
    fin_cases j
    exacts [h1, h2]

end KnotContact

end
