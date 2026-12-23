/-
Equations of links.
-/
import Canon.Lemmas.Knot.CoreGeneralPosition
import Canon.Lemmas.Knot.TubeExistenceCompact
import Canon.Lemmas.Manifold.EquationSystem

/-!
# Equations of links

A link in a closed oriented 3-manifold has a tube.  The disc coordinate of the tube is an equation
of the link.

## Main result

* `Knot.Link.exists_isEquationSystem`
-/

open Function Manifold Set Topology
open scoped ContDiff

namespace Knot.Link

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {n : ℕ}

/-- **The equation of a link** in a closed oriented 3-manifold. -/
theorem exists_isEquationSystem (L : Link (𝓡 3) M n) (o : Manifold.Orientation (𝓡 3) M) :
    ∃ (O : Set M) (g : M → ℂ), L.carrier ⊆ O ∧
      IsEquationSystem (𝓡 3) L.carrier (fun _ : Unit => O) fun _ => g := by
  obtain ⟨T⟩ := L.nonempty_tube_of_compactSpace o
  have h1 (x : M) : ∃ w : ℂ, ∀ i p, T i p = x → p.2 = w := by
    by_cases hx : ∃ i p, T i p = x
    · obtain ⟨i, p, rfl⟩ := hx
      exact ⟨p.2, fun j q hq => (T.injective hq).2.1⟩
    · exact ⟨0, fun i p hp => (hx ⟨i, p, hp⟩).elim⟩
  choose g hg using h1
  have hgT (i p) : g (T i p) = p.2 := (hg _ i p rfl).symm
  have hgs (i p) : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ g (T i p) := by
    have h1 := T.isLocalDiffeomorphAt_self i p
    refine (contDiff_snd.contMDiff.contMDiffAt.comp _
      h1.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [h1.localInverse.open_source.mem_nhds h1.localInverse_mem_source] with y hy
    rw [← h1.localInverse_right_inv hy, hgT, h1.localInverse_right_inv hy]
    rfl
  have hK (x) : x ∈ L.carrier ↔ ∃ i t, T i (t, 0) = x := by
    simp only [T.core]
    exact mem_carrier
  refine ⟨⋃ i, range (T i), g, fun x hx => ?_,
    { isOpen := fun _ => isOpen_iUnion fun i => (T.isOpenMap i).isOpen_range
      contMDiffOn := fun _ x hx => ?_
      eq_zero_iff := fun {_ x} hx => ?_
      surjective := fun {_ x} hx _ => ?_
      isConformalAt := fun _ _ => .refl g _ }⟩
  · obtain ⟨i, t, ht⟩ := (hK x).1 hx
    exact mem_iUnion.2 ⟨i, _, ht⟩
  all_goals
    obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hx
  · exact (hgs i p).contMDiffWithinAt
  · rw [hgT, hK]
    exact ⟨fun h => ⟨i, p.1, congrArg (T i) (Prod.ext rfl h.symm)⟩,
      fun ⟨j, t, h⟩ => (T.injective h).2.1.symm⟩
  · have h1 := mfderiv_comp p ((hgs i p).mdifferentiableAt (by simp))
      ((T.isLocalDiffeomorphAt_self i p).contMDiffAt.mdifferentiableAt (by simp))
    have h2 : g ∘ T i = Prod.snd := funext (hgT i)
    rw [h2, mfderiv_eq_fderiv, fderiv_snd] at h1
    exact fun w => ⟨_, (DFunLike.congr_fun h1 ((0 : ℝ), (w : ℂ))).symm⟩

end Knot.Link
