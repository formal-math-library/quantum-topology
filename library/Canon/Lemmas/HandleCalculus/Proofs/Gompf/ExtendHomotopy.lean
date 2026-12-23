/-
Homotopies of a map to a closed four-manifold, given on a compact set, extended to the whole space.
-/
import Canon.Lemmas.Manifold.SmoothRetraction
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Bordism.ClosedBordisms
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.TietzeExtension
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Topology.UrysohnsLemma

/-!
# Extension of homotopies

A homotopy of a map to a closed manifold, given on a compact set, extends to a homotopy of the map
which is constant off a neighbourhood of this set.  The extension satisfies every open condition
which the given homotopy satisfies.

## Main results

* `HandleCalculus.Gompf.exists_retract`: a closed four-manifold is a neighbourhood retract.
* `HandleCalculus.Gompf.exists_extend_homotopy`: the extension.
-/

open Set Topology Function
open scoped Manifold ContDiff unitInterval
open HandleCalculus.Wall (ClosedFour)

noncomputable section

namespace HandleCalculus.Gompf

/-- A closed four-manifold is a retract of an open set of a Euclidean space. -/
theorem exists_retract (N : ClosedFour) [Nonempty N.carrier] :
    ∃ (m : ℕ) (ι : N.carrier → EuclideanSpace ℝ (Fin m)) (W : Set (EuclideanSpace ℝ (Fin m)))
      (r : EuclideanSpace ℝ (Fin m) → N.carrier), Continuous ι ∧ IsOpen W ∧ ContinuousOn r W ∧
        (∀ y, ι y ∈ W) ∧ ∀ y, r (ι y) = y := by
  let d := (FurtherTheorems.StableTheory.overEuclideanDiffeomorph N).toHomeomorph
  have : Nonempty (FurtherTheorems.StableTheory.overEuclidean N).carrier := d.nonempty_congr.1 ‹_›
  obtain ⟨m, ι, W, r, hι, hW, hr, hmem, hinv⟩ := Manifold.exists_smooth_retraction (n := 4)
    (M := (FurtherTheorems.StableTheory.overEuclidean N).carrier)
  exact ⟨m, ι ∘ d, W, d.symm ∘ r, hι.continuous.comp d.continuous, hW,
    d.symm.continuous.comp_continuousOn hr.continuousOn, fun y => hmem (d y), fun y => by
      simp only [comp_apply, hinv, Homeomorph.symm_apply_apply]⟩

/-- **Extension of a homotopy** from a compact set, with control by an open set of the product. -/
theorem exists_extend_homotopy {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {N : ClosedFour} (f : C(X, N.carrier)) {A : Set X} (hA : IsClosed A) {H : I × X → N.carrier}
    (hH : ContinuousOn H (univ ×ˢ A)) (hH0 : ∀ a ∈ A, H (0, a) = f a)
    {P : Set (X × N.carrier)} (hP : IsOpen P) (hHP : ∀ t, ∀ a ∈ A, (a, H (t, a)) ∈ P) :
    ∃ (g : C(X, N.carrier)) (F : f.Homotopy g), (∀ t, ∀ a ∈ A, F (t, a) = H (t, a)) ∧
      ∀ t x, F (t, x) = f x ∨ (x, F (t, x)) ∈ P := by
  rcases isEmpty_or_nonempty N.carrier with hN | hN
  · exact ⟨f, .refl f, fun _ a => hN.elim (f a), fun _ a => hN.elim (f a)⟩
  obtain ⟨m, ι, W, r, hι, hW, hr, hmem, hinv⟩ := exists_retract N
  obtain ⟨e, he⟩ := ContinuousMap.exists_restrict_eq (isClosed_univ.prod hA)
    ⟨_, (hι.comp_continuousOn hH).domRestrict⟩
  have he' : ∀ t, ∀ a ∈ A, e (t, a) = ι (H (t, a)) := fun t a ha =>
    DFunLike.congr_fun he ⟨(t, a), trivial, ha⟩
  let E : I × X → EuclideanSpace ℝ (Fin m) := fun p => e p - e (0, p.2) + ι (f p.2)
  have hE : Continuous E := by fun_prop
  have hE0 : ∀ x, E (0, x) = ι (f x) := fun x => by simp [E]
  have hEA : ∀ t, ∀ a ∈ A, E (t, a) = ι (H (t, a)) := fun t a ha => by
    simp [E, he' _ a ha, hH0 a ha]
  -- the extension is good near the compact set
  have hG : IsOpen ({p | E p ∈ W} ∩ {p | (p.2, r (E p)) ∈ P}) :=
    (continuous_snd.continuousOn.prodMk (hr.comp hE.continuousOn fun p hp => hp)
      ).isOpen_inter_preimage (hW.preimage hE) hP
  obtain ⟨u, v, -, hv, hu, hAv, huv⟩ := generalized_tube_lemma (isCompact_univ (X := I))
    hA.isCompact hG fun p hp => by
      have h1 := hEA p.1 p.2 hp.2
      refine ⟨?_, ?_⟩
      · show E p ∈ W
        exact h1 ▸ hmem _
      · show (p.2, r (E p)) ∈ P
        rw [show E p = _ from h1, hinv]
        exact hHP p.1 p.2 hp.2
  obtain ⟨lam, hlam0, hlam1, hlam⟩ := exists_continuous_zero_one_of_isClosed hv.isClosed_compl hA
    (disjoint_compl_left_iff_subset.2 hAv)
  let c : I × X → I := fun p => p.1 * ⟨lam p.2, hlam p.2⟩
  have hc : Continuous c := by fun_prop
  have hc0 : ∀ t, ∀ x ∉ v, c (t, x) = 0 := fun t x hx => Subtype.ext (by simp [c, hlam0 hx])
  have hcv : ∀ p : I × X, E (c p, p.2) ∈ W ∧ (E (c p, p.2) = ι (f p.2) ∨
      (p.2, r (E (c p, p.2))) ∈ P) := fun p => by
    by_cases hp : p.2 ∈ v
    · have h1 := @huv (c p, p.2) ⟨hu trivial, hp⟩
      exact ⟨h1.1, .inr h1.2⟩
    · have h1 : E (c p, p.2) = ι (f p.2) := by rw [hc0 p.1 p.2 hp, hE0]
      exact ⟨h1 ▸ hmem _, .inl h1⟩
  have hF : Continuous fun p : I × X => r (E (c p, p.2)) :=
    hr.comp_continuous (hE.comp (hc.prodMk continuous_snd)) fun p => (hcv p).1
  refine ⟨⟨fun x => r (E (c (1, x), x)), hF.comp (by fun_prop)⟩,
    ⟨⟨_, hF⟩, fun x => ?_, fun x => rfl⟩, fun t a ha => ?_, fun t x => ?_⟩
  · show r (E (c (0, x), x)) = f x
    rw [show c (0, x) = 0 from zero_mul _, hE0, hinv]
  · show r (E (c (t, a), a)) = H (t, a)
    rw [show c (t, a) = t from Subtype.ext (by simp [c, hlam1 ha]), hEA t a ha, hinv]
  · exact (hcv (t, x)).2.imp_left fun h => (congrArg r h).trans (hinv _)

end HandleCalculus.Gompf
