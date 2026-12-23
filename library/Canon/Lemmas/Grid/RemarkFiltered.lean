/-
Re-marking a grid diagram: the filtered quasi-isomorphism type of the grid complex does not
depend on the marked columns.
-/
import Canon.Lemmas.Grid.FilteredEquiv
import Canon.Lemmas.Grid.FilteredPath
import Canon.Lemmas.Grid.RectThroughHomotopy

/-!
# Re-marking and the filtered grid complex

The variables of two columns of one component of the link act on the grid complex by maps that
are homotopic through a homotopy counting the empty rectangles through the `X`s between the two
columns; this homotopy is linear over the polynomial ring, lowers the Maslov grading by one and
the level of the Alexander filtration by the basis vector of the component
(`Grid.Diagram.exists_differential_homotopy_of_isSignFunction`).  By the roof of
`Grid.FilteredQuasiIsomorphicAlong.of_homotopy_update`, a validly marked diagram and the same diagram
with one marked column replaced by another column of its component have quasi-isomorphic
filtered grid complexes (`Grid.Diagram.filteredEquiv_update`); changing the marked columns one
at a time, two valid markings of one diagram give quasi-isomorphic filtered grid complexes
(`Grid.Diagram.filteredEquiv_of_comp_eq`).
-/

namespace Grid

namespace Diagram

variable {n l : ℕ} {k : Type*} [CommRing k]

/-- **Changing one marked column.**  A validly marked diagram and the same diagram with the
marked column of one component replaced by another column of that component have
quasi-isomorphic grid complexes. -/
theorem filteredEquiv_update (G : Diagram n) (u : Fin l → Fin n) (e : G.Component ≃ Fin l)
    (hue : ∀ i, e (G.comp (u i)) = i) (i₀ : Fin l) (b : Fin n) (hb : e (G.comp b) = i₀)
    {S : EmptyRectB n → ℤˣ} (hS : IsSignFunction k S) :
    G.FilteredEquiv k G u (Function.update u i₀ b) e e S S := by
  have hcomp : G.comp (u i₀) = G.comp b := e.injective (by rw [hb, hue])
  obtain ⟨Φ, hΦ, hΦM, hΦA⟩ := G.exists_differential_homotopy_of_isSignFunction hS hcomp
  refine FilteredQuasiIsomorphicAlong.of_homotopy_update (G.isFilteredComplex_labelled e hS) u i₀ b
    (fun i => by rw [hue]) (by rw [hb]) Φ hΦ (fun d a ha => hΦM d a ha) (fun s a ha => ?_)
  have h1 := hΦA _ a ha
  have h2 : ((fun c => s (e c)) - Pi.single (G.comp (u i₀)) (1 : ℚ)) =
      fun c => (s - Pi.single i₀ (1 : ℚ) : Fin l → ℚ) (e c) := by
    funext c
    by_cases hc : c = G.comp (u i₀)
    · subst hc
      simp [hue]
    · have hc' : e c ≠ i₀ := fun h' => hc (e.injective (by rw [h', hue]))
      simp [Pi.single_eq_of_ne hc, Pi.single_eq_of_ne hc']
  rw [h2] at h1
  exact h1

/-- **Re-marking.**  Two valid markings of a diagram give quasi-isomorphic grid complexes: the
variables of two columns of one component act by filtered homotopic maps. -/
theorem filteredEquiv_of_comp_eq (G : Diagram n) {m m₂ : Fin l → Fin n}
    (e : G.Component ≃ Fin l) (hme : ∀ i, e (G.comp (m i)) = i)
    (hme₂ : ∀ i, e (G.comp (m₂ i)) = i) {S : EmptyRectB n → ℤˣ} (hS : IsSignFunction k S) :
    G.FilteredEquiv k G m m₂ e e S S := by
  have hpw : ∀ (T : Finset (Fin l)) (i : Fin l), e (G.comp (T.piecewise m₂ m i)) = i :=
    fun T i => by
      by_cases hi : i ∈ T
      · rw [Finset.piecewise_eq_of_mem _ _ _ hi, hme₂]
      · rw [Finset.piecewise_eq_of_notMem _ _ _ hi, hme]
  have key : ∀ T : Finset (Fin l), G.FilteredEquiv k G m (T.piecewise m₂ m) e e S S := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      rw [Finset.piecewise_empty]
      exact FilteredEquiv.refl k G m e hme hS
    | insert i₀ T _ ih =>
      rw [Finset.piecewise_insert]
      exact ih.trans (G.filteredEquiv_update _ e (hpw T) i₀ (m₂ i₀) (hme₂ i₀) hS) (hpw T) hS
  have h := key Finset.univ
  rwa [Finset.piecewise_univ] at h

end Diagram

end Grid
