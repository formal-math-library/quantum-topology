import Canon.Bridge.Proofs.Braid.Pure
import Canon.Lemmas.Braid.Vassiliev
import Canon.Other.Proofs.Lemmas.FiniteType.SingularKnot.BraidWord

/-!
# Singular braids and words for them

A word of `Canon.SingularWord m` stands for a singular braid on `m` strands, an element of
`Braid.SingularBraidMonoid m`. Every singular braid is given by a word, and the number of double
points, the permutation and the resolution in the group algebra that are read off the word are
those of the singular braid. So the two versions of Vassiliev invariants of braids agree.

## Main results

* `Published2.Links.Braid.singularBraid_surjective`: every singular braid is given by a word.
* `Published2.Links.Braid.doublePoints_singularBraid`: the numbers of double points agree.
* `Published2.Links.Braid.toPerm_singularBraid`: the permutations agree.
* `Published2.Links.Braid.domCongr_desingularize_singularBraid`: the resolutions agree.
* `Published2.Links.Braid.isVassilievBraidInvariant_iff`: Vassiliev invariants of order at most `k`
  of the braids with a given permutation agree.
-/

noncomputable section

namespace Published2.Links.Braid

open _root_.Braid (SingularBraidMonoid)
open _root_.Braid.SingularBraidMonoid (ofBraid τ desingularize)

variable {m : ℕ}

/-- The singular braid that one letter stands for: a crossing, its inverse or a double point. -/
def singularLetter : Fin (m - 1) × Option Bool → SingularBraidMonoid m
  | (i, some true) => ofBraid m (_root_.Braid.BraidGroup.σ i)
  | (i, some false) => ofBraid m (_root_.Braid.BraidGroup.σ i)⁻¹
  | (i, none) => τ i

/-- The singular braid that a word stands for: the product of its letters. -/
def singularBraid (w : Canon.SingularWord m) : SingularBraidMonoid m :=
  (w.map singularLetter).prod

/-- The empty word stands for the trivial braid. -/
@[simp] theorem singularBraid_nil : singularBraid ([] : Canon.SingularWord m) = 1 := rfl

/-- The singular braid of a word that begins with a given letter. -/
@[simp] theorem singularBraid_cons (l : Fin (m - 1) × Option Bool) (w : Canon.SingularWord m) :
    singularBraid (l :: w) = singularLetter l * singularBraid w := by
  simp [singularBraid]

/-- Words that are put one after the other stand for the product of the singular braids. -/
theorem singularBraid_append (u w : Canon.SingularWord m) :
    singularBraid (u ++ w) = singularBraid u * singularBraid w := by
  simp [singularBraid]

/-- **Every singular braid is given by a word.** -/
theorem singularBraid_surjective (m : ℕ) :
    Function.Surjective (singularBraid : Canon.SingularWord m → SingularBraidMonoid m) := by
  have hbraid : ∀ w : FreeGroup (Fin (m - 1)), ∃ u, singularBraid u =
      ofBraid m (_root_.Braid.BraidGroup.mk m w) := by
    intro w
    induction w using FreeGroup.induction_on with
    | C1 => exact ⟨[], by simp⟩
    | of i => exact ⟨[(i, some true)], by simp [singularLetter]⟩
    | inv_of i _ => exact ⟨[(i, some false)], by simp [singularLetter]⟩
    | mul x y hx hy =>
      obtain ⟨u, hu⟩ := hx
      obtain ⟨v, hv⟩ := hy
      exact ⟨u ++ v, by rw [singularBraid_append, hu, hv, map_mul, map_mul]⟩
  intro x
  induction x using SingularBraidMonoid.induction_on with
  | one => exact ⟨[], rfl⟩
  | braid b x ih =>
    obtain ⟨c, rfl⟩ := _root_.Braid.BraidGroup.mk_surjective m b
    obtain ⟨u, hu⟩ := hbraid c
    obtain ⟨v, rfl⟩ := ih
    exact ⟨u ++ v, by rw [singularBraid_append, hu]⟩
  | tau i x ih =>
    obtain ⟨v, rfl⟩ := ih
    exact ⟨(i, none) :: v, singularBraid_cons _ _⟩

/-- **The numbers of double points agree**: the letters of a word that are double points are as
many as the double points of the singular braid. -/
theorem doublePoints_singularBraid (w : Canon.SingularWord m) :
    (singularBraid w).doublePoints = w.doublePoints := by
  induction w with
  | nil => simp [Canon.SingularWord.doublePoints]
  | cons l w ih =>
    rw [singularBraid_cons, SingularBraidMonoid.doublePoints_mul, ih]
    obtain ⟨i, _ | _ | _⟩ := l <;>
      simp [singularLetter, Canon.SingularWord.doublePoints, add_comm]

/-- **The permutations agree** for a word and the singular braid that it stands for. -/
theorem toPerm_singularBraid (w : Canon.SingularWord m) :
    SingularBraidMonoid.toPerm m (singularBraid w) = w.permutation := by
  induction w with
  | nil => simp [Canon.SingularWord.permutation]
  | cons l w ih =>
    rw [singularBraid_cons, map_mul, ih]
    obtain ⟨i, _ | _ | _⟩ := l <;>
      simp [singularLetter, Canon.SingularWord.permutation] <;> rfl

/-- **The resolutions agree.** The isomorphism of the group algebras of the two braid groups carries
the desingularization of the singular braid of a word to the resolution of the word. -/
theorem domCongr_desingularize_singularBraid (R : Type*) [CommRing R] (w : Canon.SingularWord m) :
    MonoidAlgebra.domCongr R R (Bridge.Braid.groupEquiv m) (desingularize R m (singularBraid w)) =
      w.resolution R := by
  induction w with
  | nil => simp [Canon.SingularWord.resolution]
  | cons l w ih =>
    rw [singularBraid_cons, map_mul, map_mul, ih, Canon.SingularWord.resolution_cons]
    obtain ⟨i, _ | _ | _⟩ := l <;>
      simp [singularLetter, Canon.SingularWord.letterResolution,
        SingularBraidMonoid.desingularize_τ]

variable {π : Equiv.Perm (Fin m)} {A : Type*} [AddCommGroup A]

/-- **The extensions to singular braids agree.** Let the function `V` on the braid group take the
values of `v` on the braids with permutation `π`. Then the extension of `v` by the skein relation
takes, on a word with permutation `π`, the value of the extension of `V` on its singular braid. -/
theorem linearCombination_resolution (v : Canon.BraidClass π → A)
    (V : _root_.Braid.BraidGroup m → A)
    (h : ∀ β : Canon.BraidClass π, V ((Bridge.Braid.groupEquiv m).symm β.1) = v β)
    (w : Canon.SingularWord m) (hw : w.permutation = π) :
    Finsupp.linearCombination ℤ v ((w.resolution ℤ).coeff.subtypeDomain _) =
      _root_.Braid.skeinExtension V (singularBraid w) := by
  obtain rfl : v = fun β => V ((Bridge.Braid.groupEquiv m).symm β.1) := funext fun β => (h β).symm
  have hsupp : ∀ β ∈ (w.resolution ℤ).coeff.support, Canon.BraidGroup.toPerm β = π := by
    intro β hβ
    rw [← domCongr_desingularize_singularBraid, MonoidAlgebra.domCongr_support,
      Finset.mem_map_equiv] at hβ
    have := SingularBraidMonoid.toPerm_eq_of_mem_support_desingularize _ hβ
    rw [toPerm_singularBraid, hw, ← _root_.Braid.toPerm_groupEquiv] at this
    rw [← this]
    exact congrArg _ ((Bridge.Braid.groupEquiv m).apply_symm_apply β).symm
  refine (Finsupp.linearCombination_apply ℤ _).trans ?_
  refine (Finsupp.sum_subtypeDomain_index
    (h := fun β r => r • V ((Bridge.Braid.groupEquiv m).symm β)) hsupp).trans ?_
  rw [← domCongr_desingularize_singularBraid, _root_.Braid.skeinExtension,
    Finsupp.linearCombination_apply]
  refine (congrArg (fun x : Canon.BraidGroup m →₀ ℤ =>
    x.sum fun β r => r • V ((Bridge.Braid.groupEquiv m).symm β))
      (MonoidAlgebra.coeff_mapDomainRingEquiv _ _)).trans ?_
  rw [Finsupp.sum_equivMapDomain]
  simp

/-- **Vassiliev invariants of braids agree.** Let `v` be a function on the braids with permutation
`π`, and let the function `V` on the whole braid group take the values of `v` on these braids. Then
`v` has order at most `k` in the sense of `Canon.IsVassilievBraidInvariant` exactly when `V` has
order at most `k` on the permutation `π` in the sense of `Braid.IsVassilievOn`. -/
theorem isVassilievBraidInvariant_iff (k : ℕ) (v : Canon.BraidClass π → A)
    (V : _root_.Braid.BraidGroup m → A)
    (h : ∀ β : Canon.BraidClass π, V ((Bridge.Braid.groupEquiv m).symm β.1) = v β) :
    Canon.IsVassilievBraidInvariant k v ↔ _root_.Braid.IsVassilievOn π k V := by
  constructor
  · intro hv x hx hk
    obtain ⟨w, rfl⟩ := singularBraid_surjective m x
    rw [toPerm_singularBraid] at hx
    rw [doublePoints_singularBraid] at hk
    rw [← linearCombination_resolution v V h w hx]
    exact hv w hx hk
  · intro hV w hw hk
    rw [linearCombination_resolution v V h w hw]
    exact hV _ ((toPerm_singularBraid w).trans hw) (by rwa [doublePoints_singularBraid])

end Published2.Links.Braid
