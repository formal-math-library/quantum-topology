/-
Regular data over closed three-orbifolds by perturbations with functions of one sign.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.WideClocks
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.WideFull
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.WideInstantons
import Canon.Lemmas.FurtherProofs.Orbifold.Good.SignedSeries
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Orbits
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Detects
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.RegularCylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Exists

/-!
# Regular data by perturbations with functions of one sign

Let the critical connections of a perturbation over a closed three-orbifold be non-degenerate.  Then
there is a further perturbation which makes the trajectories regular, does not change the critical
connections, and has a function of any given sign.  So it changes the energies of solutions over
four-orbifolds with this end in one direction only.

## Main result

* `FurtherProofs.Orbifold.SliceDatum.exists_isRegularModTwo_add`
-/

open scoped Manifold Quaternion
open Set

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- **A perturbation with a function of one sign** makes the trajectories regular and vanishes at
the critical connections. -/
theorem SliceDatum.exists_isRegularModTwo_add {N : SliceDatum (𝓡 3)} [ConnectedSpace N.Slice]
    (hX : IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) N.Slice))ᶜ) (hN : N.term.IsSmoothTerm)
    (hr : N.term.IsRegular) {ε : ℝ} (hε : |ε| = 1) :
    ∃ V : SliceTerm N.bundle, let N' : SliceDatum (𝓡 3) := { N with term := N.term + V }
      V.IsSmoothTerm ∧ (∀ a, N.bundle.IsConnection a → ε * V.function a ≤ 0) ∧
        (∀ a, N.term.IsCritical a → V.function a = 0 ∧ V.toFun a = 0 ∧
          ∀ b, N.bundle.IsConnection b → V.deriv a b = 0) ∧
        (∀ a, N'.term.IsCritical a ↔ N.term.IsCritical a) ∧ N'.IsRegularModTwo ∧
          N'.cylinder.IsRegularUpTo N'.perturbation 2 := by
  have : SecondCountableTopology N.Slice := secondCountableTopology_quotient (𝓡 3) N.Slice
  obtain ⟨U, o, e, hU, hV⟩ := exists_trivialization hX fun _ : Unit => N.bundle
  obtain ⟨D, R, hR, hD⟩ := ((hV ()).some.isWide hU).exists_isRegularWith_range hr
  obtain ⟨c, V, hc, hV, hVc, h1, h2, h3⟩ :=
    hr.exists_isSeries_mul_nonpos hN (fun i => (hR i).1.toIsDirection) hε
  let N' : SliceDatum (𝓡 3) := { N with term := N.term + V }
  have : ConnectedSpace N'.Slice := ‹ConnectedSpace N.Slice›
  have hS : (N.term + V).IsSmoothTerm := SliceTerm.isSmoothTerm_ofField (hN.add hV)
  have hr' : N'.term.IsRegular := h1
  have key := isRegularTo (N := N') (k := 2) (by simp) hr' fun h hb hb' _ hC' hk =>
    h.isInstanton.surjective_sliceDeriv hr' hb' hC' (h3 _ h.isInstanton
      (hD _ hS h1 h2 _ h.isInstanton))
  refine ⟨V, hV, fun a ha => ?_, fun a ha => ⟨?_, hVc.toFun_eq_zero ha.1 fun i => ?_,
    fun b hb => funext fun x => ?_⟩, h2, ⟨this, hS, hr', fun x z hz L hL hF hk =>
      key x z hz L hL hF (hk.trans one_le_two), ?_, exists_isClock (N := N') hX hr'⟩,
    isRegularUpTo hr' zero_le_two key⟩
  · refine hasSum_le (fun i => ?_) ((hVc.hasSum_function ha).mul_left ε) hasSum_zero
    rw [← mul_assoc]
    exact mul_nonpos_of_nonpos_of_nonneg (hc i) ((hR i).1.function_nonneg ha)
  · exact (hVc.hasSum_function ha.1).unique
      (by simp [(hR _).1.function_eq_zero ha, hasSum_zero])
  · obtain ⟨r, hr, h⟩ := (hR i).1.exists_toFun_eq_zero
    exact h a a ha ha.1 fun x => by simpa using hr.le
  · exact (hVc.hasSum_deriv x ha.1 hb).unique
      (by simp [(hR _).1.toIsDirection.deriv_eq_zero ha hb, hasSum_zero])
  · exact (N'.exists_keeps_detectsAt hX (Γ := Empty) (u := fun g => g.elim) (c := fun g => g.elim)
      (fun g => g.elim) fun g => g.elim).imp fun _ h => ⟨h.1, fun S hS => (h.2.1 S hS).1,
        fun b hb h0 => h.2.2 b hb h0 fun g => g.elim⟩

end FurtherProofs.Orbifold
