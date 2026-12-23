import Canon.Lemmas.HigherCat.WeakEquivalence
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.Data.Finset.Piecewise

/-!
# Products of weak homotopy equivalences

A finite product of weak homotopy equivalences between Kan complexes is a weak homotopy
equivalence.

## Main results

* `HigherCat.homotopyPiMapUpdate`: a homotopy in one factor gives a homotopy between products
  of maps.
* `HigherCat.HomotopyClass.mk_pi_map_congr`: the homotopy class of a finite product of maps
  depends only on the homotopy classes of the factors.
* `HigherCat.isWeakEquivalence_pi_map`: a finite product of weak homotopy equivalences between
  Kan complexes is a weak homotopy equivalence.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits

namespace HigherCat

variable {ι : Type} {X Y : ι → SSet.{u}}

/-- A homotopy between two maps `h h' : X j ⟶ Y j` gives a homotopy between the products of a
family of maps in which the `j`-th map is replaced by `h` and by `h'`. -/
noncomputable def homotopyPiMapUpdate [DecidableEq ι] (f : ∀ i, X i ⟶ Y i) (j : ι)
    {h h' : X j ⟶ Y j} (H : SSet.Homotopy h h') :
    SSet.Homotopy (Limits.Pi.map (Function.update f j h))
      (Limits.Pi.map (Function.update f j h')) where
  h := Pi.lift (Function.update (fun i => fst _ _ ≫ Pi.π X i ≫ f i) j (Pi.π X j ▷ _ ≫ H.h))
  h₀ := by
    refine Limits.Pi.hom_ext _ _ fun i => ?_
    obtain rfl | hi := eq_or_ne i j
    · simp
    · simp [Function.update_of_ne hi]
  h₁ := by
    refine Limits.Pi.hom_ext _ _ fun i => ?_
    obtain rfl | hi := eq_or_ne i j
    · simp
    · simp [Function.update_of_ne hi]
  rel := by
    ext _ _ ⟨⟨_, hx⟩, _⟩
    simp at hx

/-- Replacing one factor of a product of maps by a map with the same homotopy class does not
change the homotopy class of the product. -/
theorem HomotopyClass.mk_pi_map_update [DecidableEq ι] (f : ∀ i, X i ⟶ Y i) (j : ι)
    {h h' : X j ⟶ Y j} (hh : HomotopyClass.mk h = HomotopyClass.mk h') :
    HomotopyClass.mk (Limits.Pi.map (Function.update f j h)) =
      HomotopyClass.mk (Limits.Pi.map (Function.update f j h')) := by
  induction HomotopyClass.mk_eq_mk_iff.1 hh with
  | rel _ _ H => exact HomotopyClass.mk_eq_of_homotopy (homotopyPiMapUpdate f j H.some)
  | refl _ => rfl
  | symm _ _ _ ih => exact (ih (HomotopyClass.mk_eq_mk_iff.2 ‹_›)).symm
  | trans _ _ _ _ _ ih₁ ih₂ =>
    exact (ih₁ (HomotopyClass.mk_eq_mk_iff.2 ‹_›)).trans (ih₂ (HomotopyClass.mk_eq_mk_iff.2 ‹_›))

/-- The homotopy class of a finite product of maps depends only on the homotopy classes of the
factors. -/
theorem HomotopyClass.mk_pi_map_congr [Finite ι] {f g : ∀ i, X i ⟶ Y i}
    (h : ∀ i, HomotopyClass.mk (f i) = HomotopyClass.mk (g i)) :
    HomotopyClass.mk (Limits.Pi.map f) = HomotopyClass.mk (Limits.Pi.map g) := by
  classical
  have := Fintype.ofFinite ι
  have key : ∀ s : Finset ι, HomotopyClass.mk (Limits.Pi.map f) =
      HomotopyClass.mk (Limits.Pi.map (s.piecewise g f)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [ih, Finset.piecewise_insert]
      have e : s.piecewise g f = Function.update (s.piecewise g f) a (f a) := by
        rw [eq_comm, Function.update_eq_self_iff]
        simp [ha]
      rw [e, Function.update_idem]
      exact HomotopyClass.mk_pi_map_update _ a (h a)
  simpa using key Finset.univ

/-- A finite product of weak homotopy equivalences between Kan complexes is a weak homotopy
equivalence. -/
theorem isWeakEquivalence_pi_map [Finite ι] [∀ i, SSet.KanComplex (X i)]
    [∀ i, SSet.KanComplex (Y i)] {f : ∀ i, X i ⟶ Y i} (hf : ∀ i, IsWeakEquivalence (f i)) :
    IsWeakEquivalence (Limits.Pi.map f) := by
  choose g hfg hgf using fun i => (hf i).exists_homotopyInverse
  refine isWeakEquivalence_of_homotopyInverse _ (Limits.Pi.map g) ?_ ?_
  · rw [Limits.Pi.map_comp_map, ← Limits.Pi.map_id]
    exact HomotopyClass.mk_pi_map_congr hfg
  · rw [Limits.Pi.map_comp_map, ← Limits.Pi.map_id]
    exact HomotopyClass.mk_pi_map_congr hgf

end HigherCat
