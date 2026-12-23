/-
The generators of the instanton homology of an admissible bundle as connections on this bundle.
-/
import Canon.InstantonFloer.Admissible.FloerData
import Canon.Lemmas.GaugeAnalysis.WebNondegenerateClasses
import Canon.Lemmas.InstantonFloer.Webs.Marking.Determined
import Canon.Lemmas.FurtherProofs.Orbifold.Official.TurnIso

/-!
# The generators on one bundle

For the instanton homology of a 3-manifold with a line bundle Kronheimer and Mrowka fix an `SO(3)`
bundle `P` whose `w₂` is dual to a closed curve `w`.  The critical points of the perturbed
Chern–Simons functional on the space of connections in `P`, up to the gauge transformations of
determinant one, are the critical classes of the library, in which the bundle varies with the
connection.

## Main results

* `InstantonFloer.Admissible.FloerData.exists_equiv_criticalForms`: the bijection.
-/

open scoped Manifold ContDiff
open Set Module InstantonWeb InstantonWeb.BundleMarking GaugeAnalysis GaugeAnalysis.BifoldConnection
open GaugeAnalysis.Marking FurtherProofs.Orbifold.Official

noncomputable section

namespace InstantonFloer.Admissible

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {w : Set M}

/-- **The generators are the critical connections on one bundle.**  Let `P` be an `SO(3)` bundle
that has a lift `L` to `SU(2)` off `w` with monodromy `-1` around `w`.  The connections in `P` which
are critical for the perturbed Chern–Simons functional, up to the automorphisms of `P` that lift to
sections of the associated bundle with fibre `SU(2)`, are the generators. -/
theorem FloerData.exists_equiv_criticalForms (a : FloerData o w) {P : BifoldBundle a.atlas}
    {L : SpinLift P (univ \ (∅ ∪ w))} (hL : L.IsMarking univ w) :
    ∃ e : (Quot fun B B' : criticalForms a.metric a.perturbation L =>
        ∃ τ, (P.IsBundleIso P τ ∧ Carries τ B.1 B'.1) ∧ ∃ g, IsSpinSection P univ τ g) ≃
          a.CriticalClass,
      ∀ B, e (Quot.mk _ B) = Quot.mk _ ⟨⟨P, B.1, B.2.1, L, hL⟩, B.2⟩ := by
  have := a.t2Space
  have := a.compactSpace
  let F : criticalForms a.metric a.perturbation L → a.toWebData.CriticalPoint := fun B =>
    ⟨⟨P, B.1, B.2.1, L, hL⟩, B.2⟩
  have key : ∀ B B' : criticalForms a.metric a.perturbation L,
      (∃ τ, (F B).1.IsIso (F B').1 τ) ↔
        ∃ τ, (P.IsBundleIso P τ ∧ Carries τ B.1 B'.1) ∧ ∃ g, IsSpinSection P univ τ g := by
    refine fun B B' => exists_congr fun τ => ?_
    rw [and_assoc]
    refine and_congr_right fun hτ => and_congr_right fun _ => ?_
    have h1 : IsIsoOver P P (univ \ ∅) fun _ _ => 1 := .of_isBundleIso (isBundleIso_refl P)
    have h2 := (isIso_refl (F B).1).2.2
    have h := isCompatible_iff_of_carried hL h1 h1 (.of_isBundleIso hτ) h2 h2
    simp only [mul_one, star_one, one_mul, sdiff_empty] at h
    exact h
  refine ⟨Equiv.ofBijective (Quot.map F fun B B' h => (key B B').2 h) ⟨?_, ?_⟩, fun B => rfl⟩
  · rintro ⟨B⟩ ⟨B'⟩ h
    exact Quot.sound ((key B B').1
      ((MarkedExamples.equivalence_isIso.comap Subtype.val).eqvGen_iff.1 (Quot.eqvGen_exact h)))
  · rintro ⟨c, hc⟩
    have hw : ∀ m ∈ w, IsCodimTwoAt 3 (univ \ ∅) w m := fun m hm =>
      (hL.2 m ⟨⟨hm, trivial⟩, notMem_empty m⟩).1
    obtain ⟨τ, hτ, hLc⟩ := Supplements.exists_isBundleIso_of_isMarking (F := Coord 1)
      (.inl (by simp)) ⟨by
        have h := MarkedExamples.isOpen_range L
        rwa [empty_union, ← compl_eq_univ_sdiff] at h⟩ (fun m hm => by
        obtain ⟨k, hk, -⟩ := (hw m hm).2
        exact isLocallyStraight_of_isCodimTwoAt (fun m hm => ⟨_, hw m hm⟩) (by simp) m hm)
      hL c.isMarking
    obtain ⟨B, hB, hBc⟩ := exists_isConnection_carries hτ c.isConnection
    have hi : MarkedConnection.IsIso ⟨P, B, hB, L, hL⟩ c τ := ⟨hτ, hBc, hLc⟩
    exact ⟨Quot.mk _ ⟨B, (mem_criticalSet_iff_of_isIso _ _ hi).1 hc⟩, Quot.sound ⟨τ, hi⟩⟩

end InstantonFloer.Admissible
