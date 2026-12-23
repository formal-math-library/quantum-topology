/-
Vanishing of Khovanov homology groups in bidegrees that carry no enhanced state.
-/
import Canon.Khovanov.Homology
import Canon.Khovanov.Reduced
import Canon.Lemmas.Khovanov.Subquotient

/-!
# Bidegrees without enhanced states

The Khovanov complex of a diagram and its reduced complex are free on enhanced states, each of
which has a height and a degree.  In a bidegree that no enhanced state has, the chain group is
zero and so is the homology.  These criteria turn the vanishing of a homology group into a finite
check on the enhanced states of a diagram.  The height of an enhanced state lies between zero
and the number of crossings, so the homology of the bracket vanishes outside this range of
heights, and the homology of an oriented diagram with `N` crossings outside the homological
degrees from `-N` to `N`.

The last two lemmas are about abelian groups: a trivial group is not infinite cyclic, and neither
is a rational vector space.
-/

namespace KhovanovB

open Diagram

universe u

/-- The homology of the Khovanov bracket of a diagram vanishes in height `i` and degree `j` when
no enhanced state of the diagram has height `i` and degree `j`. -/
theorem subsingleton_bracketHomology_of_degrees (R : Type u) [CommRing R] (D : PD) (i j : ℤ)
    (h : ∀ x : EnhancedState D, ¬ (x.height = i ∧ x.qDegree = j)) :
    Subsingleton (bracketHomology R D i j) :=
  subsingleton_subquotient_of_degrees (differential R D) (fun x => x.height) (fun x => x.qDegree)
    i j (bracketPiece R D (i - 1) j) (bracketPiece R D i j) (fun _ => Iff.rfl) h

/-- The homology of the reduced Khovanov complex of a diagram marked at `p` vanishes in height
`i` and degree `j` when no enhanced state with marked circle labelled `1` has height `i` and
degree `j` in the reduced complex, that is, degree `j + 1` in the Khovanov complex. -/
theorem subsingleton_reducedBracketHomology_of_degrees (R : Type u) [CommRing R] (D : PD)
    (p : D.Edge) (i j : ℤ)
    (h : ∀ x : ReducedState D p, ¬ (x.1.height = i ∧ x.1.qDegree - 1 = j)) :
    Subsingleton (reducedBracketHomology R D p i j) :=
  subsingleton_subquotient_of_degrees (reducedDifferential R D p) (fun x => x.1.height)
    (fun x => x.1.qDegree - 1) i j (reducedPiece R D p (i - 1) j) (reducedPiece R D p i j)
    (fun _ => Iff.rfl) h

/-- The height of an enhanced state is not negative. -/
theorem EnhancedState.height_nonneg {D : PD} (x : EnhancedState D) : 0 ≤ x.height :=
  Int.natCast_nonneg _

/-- The height of an enhanced state is at most the number of crossings. -/
theorem EnhancedState.height_le {D : PD} (x : EnhancedState D) :
    x.height ≤ (D.numCrossings : ℤ) := by
  have h := Finset.card_filter_le (Finset.univ : Finset D.Crossing) fun c => x.state c = true
  rw [Finset.card_univ] at h
  have h' : Fintype.card D.Crossing = D.numCrossings := Fintype.card_fin _
  unfold EnhancedState.height
  omega

/-- The homology of the Khovanov bracket vanishes in negative heights. -/
theorem subsingleton_bracketHomology_of_neg (R : Type u) [CommRing R] (D : PD) {i : ℤ} (j : ℤ)
    (h : i < 0) : Subsingleton (bracketHomology R D i j) :=
  subsingleton_bracketHomology_of_degrees R D i j fun x hx => by
    have := x.height_nonneg
    omega

/-- The homology of the Khovanov bracket vanishes in heights above the number of crossings. -/
theorem subsingleton_bracketHomology_of_gt (R : Type u) [CommRing R] (D : PD) {i : ℤ} (j : ℤ)
    (h : (D.numCrossings : ℤ) < i) : Subsingleton (bracketHomology R D i j) :=
  subsingleton_bracketHomology_of_degrees R D i j fun x hx => by
    have := x.height_le
    omega

/-- The Khovanov homology of an oriented diagram with `N` crossings vanishes in the homological
degrees below `-N`. -/
theorem subsingleton_homology_of_lt (R : Type u) [CommRing R] (D : PD) (o : D.Orientation)
    {i : ℤ} (j : ℤ) (h : i < -(D.numCrossings : ℤ)) : Subsingleton (homology R D o i j) := by
  have hc := Finset.card_filter_le (Finset.univ : Finset (Fin D.numCrossings))
    fun c => D.sign o c = -1
  rw [Finset.card_univ, Fintype.card_fin] at hc
  exact subsingleton_bracketHomology_of_neg R D _ (by omega)

/-- The Khovanov homology of an oriented diagram with `N` crossings vanishes in the homological
degrees above `N`. -/
theorem subsingleton_homology_of_gt (R : Type u) [CommRing R] (D : PD) (o : D.Orientation)
    {i : ℤ} (j : ℤ) (h : (D.numCrossings : ℤ) < i) : Subsingleton (homology R D o i j) :=
  subsingleton_bracketHomology_of_gt R D _ (by omega)

/-- A trivial abelian group is not infinite cyclic. -/
theorem not_nonempty_addEquiv_int_of_subsingleton {M : Type*} [AddCommGroup M] [Subsingleton M] :
    ¬ Nonempty (M ≃+ ℤ) := by
  rintro ⟨e⟩
  have h : e.symm 1 = e.symm 0 := Subsingleton.elim _ _
  exact one_ne_zero (e.symm.injective h)

/-- The additive group of a rational vector space is not infinite cyclic: every element of it is
divisible by two. -/
theorem not_nonempty_addEquiv_int_of_module_rat {M : Type*} [AddCommGroup M] [Module ℚ M] :
    ¬ Nonempty (M ≃+ ℤ) := by
  rintro ⟨e⟩
  have h : e ((2⁻¹ : ℚ) • e.symm 1) + e ((2⁻¹ : ℚ) • e.symm 1) = 1 := by
    rw [← map_add, ← add_smul]
    norm_num
  omega

end KhovanovB
