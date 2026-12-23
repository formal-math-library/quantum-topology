/-
Slice terms which tell the critical connections over any orbifold apart.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.WideFull
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.Orbits
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Exists
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Terms

/-!
# Clocks over orbifolds

Over a closed three-orbifold, whose singular points have codimension two, there are slice terms
which are zero near one class of critical connections and one near all others.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.exists_eval_isNear`: cylinder functions.
* `FurtherProofs.Orbifold.SliceDatum.exists_isClock`: slice terms.
-/

open scoped Manifold
open Set TopologicalSpace
open InstantonFloer.Closed (CylinderData OrientedFrame)

namespace FurtherProofs.Orbifold

open OrbifoldSpace QuaternionBundle.Trivialization

variable {N : SliceDatum (𝓡 3)} [ConnectedSpace N.Slice]

/-- **Cylinder functions** which are zero near one class of critical connections and one near all
others. -/
theorem SliceDatum.exists_eval_isNear (hN : N.term.IsRegular)
    {U : Opens (RegularPart (𝓡 3) N.Slice)} {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o}
    {V : N.bundle.Trivialization e} (hV : V.IsWide) (s : N.CriticalClass) :
    ∃ D : CylinderData U, ∃ δ > 0, ∀ A, N.bundle.IsConnection A →
      (N.IsNear δ A s → D.eval e (V.connection A) = 0) ∧
        ∀ t ≠ s, N.IsNear δ A t → D.eval e (V.connection A) = 1 := by
  have := N.term.finite_criticalClass hN
  obtain ⟨D, ε, hε, hD⟩ := hV.exists_eval_separating s.out.2.1
    (fun f hf hr h1 => hN.eq_zero_of_covForm s.out.2 ⟨hf, .of_compactSpace _, hr⟩ h1)
    (Γ := (fun t : N.CriticalClass => t.out.1) '' {s}ᶜ) (toFinite _) (by
      rintro _ ⟨t, ht, rfl⟩
      refine ⟨t.out.2.1, fun h1 => ht ?_⟩
      rw [mem_singleton_iff, ← Quotient.out_eq s, ← Quotient.out_eq t]
      exact (Quotient.sound h1).symm)
  obtain ⟨S, -, hSD⟩ := V.exists_sliceTerm D
  refine ⟨D, ε, hε, fun A hA => ⟨fun h1 => ?_, fun t ht h1 => ?_⟩⟩ <;>
    obtain ⟨u, hu, h2⟩ := h1.exists_gaugeTransform (Quotient.out_eq _) <;>
    rw [← hSD _ hA, ← S.function_gaugeTransform hA hu, hSD _ (hA.gaugeTransform hu)]
  · exact (hD _ (hA.gaugeTransform hu)).1 h2
  · exact (hD _ (hA.gaugeTransform hu)).2 _ ⟨t, ht, rfl⟩ h2

/-- **Clocks exist** for regular perturbations. -/
theorem SliceDatum.exists_isClock (hX : IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) N.Slice))ᶜ)
    (hN : N.term.IsRegular) (s : N.CriticalClass) :
    ∃ S : SliceTerm N.bundle, S.IsSmoothTerm ∧ N.IsClock S s := by
  obtain ⟨U, o, e, hU, hV⟩ := exists_trivialization hX fun _ : Unit => N.bundle
  obtain ⟨V⟩ := hV ()
  obtain ⟨D, δ, hδ, hD⟩ := exists_eval_isNear hN (V.isWide hU) s
  obtain ⟨S, ⟨hS, -⟩, hSD⟩ := V.exists_sliceTerm D
  exact ⟨S, hS, δ, hδ, fun A hA => hSD A hA ▸ hD A hA⟩

end FurtherProofs.Orbifold
