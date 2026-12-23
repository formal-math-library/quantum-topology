/-
The class modulo two dual to a link counts its crossings with closed surfaces.
-/
import Canon.Lemmas.InstantonFloer.Admissible.DualClass
import Canon.Lemmas.InstantonFloer.Admissible.PointClasses
import Canon.Lemmas.Manifold.BallChart
import Canon.Lemmas.Manifold.IntersectionInterior
import Canon.Lemmas.Manifold.TubeIntersection.Count
import Canon.Lemmas.RelativeCohomology.BundlePullback

/-!
# Crossings of a link with a closed surface

A class modulo two that is dual to a link pulls back to a class that is not zero along a map of a
closed connected surface transverse to the link exactly when the number of crossing points is odd.

## Main results

* `RefinedNotions.map_ne_zero_iff_odd_ncard`
-/

open scoped Manifold ContDiff
open AlgebraicTopology Metric Set Topology

noncomputable section

namespace RefinedNotions

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [CompactSpace F] [T2Space F]

/-- A closed connected surface has only one class of degree two, modulo two, that is not zero. -/
theorem eq_of_ne_zero [ConnectedSpace F] {d e : singularCohomologyB (ZMod 2) F (ZMod 2) 2}
    (hd : d ≠ 0) (he : e ≠ 0) : d = e :=
  ((Nat.card_eq_two_iff' 0).1 natCard_singularCohomologyB_surface).unique hd he

variable [IsManifold (𝓡 2) ∞ F]

omit [CompactSpace F] [T2Space F] in
/-- A point of a finite subset of a surface is the centre of a smoothly embedded plane that contains
no other point of the subset. -/
theorem exists_plane_of_finite {P : Set F} (hP : P.Finite) {p : F} (hp : p ∈ P) :
    ∃ e : C(Fin 2 → ℝ, F), IsLocalDiffeomorph 𝓘(ℝ, Fin 2 → ℝ) (𝓡 2) ∞ e ∧ IsOpenEmbedding e ∧
      e 0 = p ∧ MapsTo e {0}ᶜ Pᶜ := by
  obtain ⟨i, hi, hinj, rfl⟩ := Manifold.exists_ballChart (E := EuclideanSpace ℝ (Fin 2)) p
  have hfin : (i ⁻¹' P \ {0}).Finite := (hP.preimage hinj.injOn).sdiff
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hfin.isClosed.isOpen_compl 0 fun h => h.2 rfl
  let T := (EuclideanSpace.equiv (Fin 2) ℝ).symm
  let φ := OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 2)) r
  have he : IsLocalDiffeomorph 𝓘(ℝ, Fin 2 → ℝ) (𝓡 2) ∞ fun x => i (φ (T x)) := fun x => by
    have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, Fin 2 → ℝ) (𝓡 2) ∞ T x :=
      T.toDiffeomorph.isLocalDiffeomorph x
    have h2 : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ φ (T x) :=
      (Manifold.partialDiffeomorphUnivBall _ hr).isLocalDiffeomorphAt _ _ ∞
        (by simp [Manifold.partialDiffeomorphUnivBall])
    exact (h1.comp _ _ h2).comp _ _ (hi _)
  have hi' : Function.Injective fun x => i (φ (T x)) := fun x y h =>
    T.injective (φ.injOn (by simp [φ]) (by simp [φ]) (hinj h))
  refine ⟨⟨_, he.contMDiff.continuous⟩, he,
    .of_continuous_injective_isOpenMap he.contMDiff.continuous hi' he.isOpenMap, ?_,
    fun x hx h => ?_⟩
  · change i (φ (T 0)) = i 0
    rw [map_zero, OpenPartialHomeomorph.univBall_apply_zero]
  · have h1 : φ (T x) ∈ ball 0 r := by
      have := φ.map_source (x := T x) (by simp [φ])
      rwa [OpenPartialHomeomorph.univBall_target _ hr] at this
    refine hball h1 ⟨h, fun h0 => hx (T.map_eq_zero_iff.1 (φ.injOn (by simp [φ]) (by simp [φ]) ?_))⟩
    rw [OpenPartialHomeomorph.univBall_apply_zero]
    exact h0

/-- **A dual class counts crossings.**  Let `c` be the class modulo two dual to a link and `g` a
smooth map of a closed connected surface transverse to the link.  The pull-back of `c` is not zero
exactly when the number of points that `g` sends to the link is odd. -/
theorem map_ne_zero_iff_odd_ncard [ConnectedSpace F] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} {Y : Type} [TopologicalSpace Y]
    [ChartedSpace H Y] {n : ℕ} {L : Knot.Link I Y n} {c : singularCohomologyB (ZMod 2) Y (ZMod 2) 2}
    (hc : IsDualModTwo L c) (g : C(F, Y)) (hg : ContMDiff (𝓡 2) I ∞ g)
    (ht : ∀ k, Manifold.Transverse (𝓡 2) 𝓘(ℝ, ℝ) I g (L k)) :
    singularCohomologyB.map (ZMod 2) (ZMod 2) 2 g c ≠ 0 ↔ Odd (g ⁻¹' L.carrier).ncard := by
  obtain ⟨u, rfl, hu⟩ := hc
  have := L.t2Space
  have hP : (g ⁻¹' L.carrier).Finite := by
    have h (k) := ((ht k).finite_inter_of_isCompact (hg.of_le (by simp))
      ((L.contMDiff k).of_le (by simp)) (by simp)
      (isCompact_univ.prod (isCompact_Icc (a := 0) (b := 2 * Real.pi)))).image Prod.fst
    refine (finite_iUnion h).subset fun x hx => ?_
    obtain ⟨k, t, hxt⟩ := mem_iUnion.1 hx
    obtain ⟨s, hs, hst⟩ := (L.periodic k).exists_mem_Ico₀ Real.two_pi_pos t
    exact mem_iUnion.2 ⟨k, (x, s), ⟨⟨mem_univ _, Ico_subset_Icc_self hs⟩,
      hxt.symm.trans hst⟩, rfl⟩
  have hm : MapsTo g (g ⁻¹' L.carrier)ᶜ L.carrierᶜ := fun _ h => h
  rw [← relativeCohomology.forget_map (ZMod 2) (ZMod 2) 2 g hm,
    forget_ne_zero_iff_odd_ncard hP]
  intro p hp
  obtain ⟨e, hel, heo, rfl, he⟩ := exists_plane_of_finite hP hp
  refine ⟨e, he, heo, rfl, ?_⟩
  rw [map_map_of_forall_eq hm he (h := g.comp e) (hm.comp he) fun _ => rfl,
    hu (g.comp e) _ hp (hg.comp hel.contMDiff) fun k => ?_]
  · exact relativeCohomology.euclideanGenerator_ne_zero (ZMod 2) 2
  · exact (ht k).comp_comp (χ := id) (hel.contMDiff.mdifferentiable (by simp)) mdifferentiable_id
      (hg.mdifferentiable (by simp)) ((L.contMDiff k).mdifferentiable (by simp))
      (fun x => (hel.mfderivToContinuousLinearEquiv (by simp) x).surjective)
      fun x => by rw [mfderiv_id]; exact Function.surjective_id

end RefinedNotions

end
