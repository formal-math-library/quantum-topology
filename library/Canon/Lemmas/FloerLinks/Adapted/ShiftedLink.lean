/-
A link moved parallel to the plane by a smooth regular homeomorphism of the plane.
-/
import Canon.FoamCategories.Lasagna.DrawnLink
import Canon.Lemmas.Diagram.PlaneIsotopyLink
import Canon.Lemmas.FloerLinks.Picture.Drawable
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Links moved parallel to the plane

A smooth homeomorphism of the plane with injective differentials takes the regular projection of a
link to that of the link moved parallel to the plane, each point keeping its height.

## Main results

* `FloerLinks.Adapted.exists_shiftedLink`: the moved link and its projection.
-/

open Set FoamCat Function
open Diagram (PlaneDiagram vertProj liftPlane)
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.Adapted

/-- A link with regular projection moved parallel to the plane has one again. -/
theorem exists_shiftedLink {n : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {P : PlaneDiagram n} (hP : P.IsProjectionOf L) {T : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hT : ContDiff ℝ ∞ T) (hreg : ∀ z, Injective (fderiv ℝ T z)) :
    ∃ (L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (P' : PlaneDiagram n), P'.IsProjectionOf L' ∧
      ∀ i t, planeProj (L' i t) = T (planeProj (L i t)) ∧ L' i t 2 = L i t 2 := by
  obtain ⟨e, he⟩ : ∃ e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ,
      ∀ x, e (vertProj x) = planeProj x :=
    ⟨(LinearEquiv.ofBijective Picture.toPlane ⟨Picture.toPlane_injective,
      fun p => ⟨!₂[p.1, p.2], Prod.ext rfl rfl⟩⟩).toContinuousLinearEquiv, fun x => by
      show Picture.toPlane (vertProj x) = _
      refine Prod.ext ?_ ?_ <;> rfl⟩
  obtain ⟨G, hG, hGd, hGi, hGT⟩ : ∃ G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      ContDiff ℝ ∞ G ∧ (∀ w, Injective (fderiv ℝ G w)) ∧ Injective G ∧
      ∀ w, e (G w) = T (e w) := by
    refine ⟨fun w => e.symm (T (e w)), e.symm.contDiff.comp (hT.comp e.contDiff), fun w => ?_,
      e.symm.injective.comp (T.injective.comp e.injective), fun w => e.apply_symm_apply _⟩
    have h : HasFDerivAt (fun w => e.symm (T (e w))) ((e.symm : (ℝ × ℝ) →L[ℝ] _).comp
        ((fderiv ℝ T (e w)).comp (e : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ))) w :=
      e.symm.hasFDerivAt.comp w
        ((hT.differentiable (by simp) _).hasFDerivAt.comp w e.hasFDerivAt)
    rw [h.fderiv]
    exact e.symm.injective.comp ((hreg _).comp e.injective)
  have hd : ∀ i t, deriv (fun u => G (P i u)) t = fderiv ℝ G (P i t) (deriv (P i) t) := fun i t =>
    ((hG.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      ((P.contDiff i).differentiable (by simp) t).hasDerivAt).deriv
  let P' : PlaneDiagram n :=
    { toFun := fun i t => G (P i t)
      contDiff' := fun i => hG.comp (P.contDiff i)
      periodic' := fun i t => congrArg G (P.periodic i t)
      deriv_ne_zero' := fun i t => by
        rw [hd]
        exact (map_ne_zero_iff _ (hGd _)).2 (P.deriv_ne_zero i t)
      transversal' := fun i j s t h hne => by
        have h' : P i s = P j t := hGi h
        rw [hd, hd, ← h']
        refine LinearIndependent.pair_iff.2 fun a b hab => ?_
        refine LinearIndependent.pair_iff.1 (P.transversal h' hne) a b (hGd (P i s) ?_)
        rw [map_zero, map_add, map_smul, map_smul]
        exact hab
      no_triple' := fun i j k s t u h h' => P.no_triple (hGi h) (hGi h')
      IsOver := P.IsOver
      isOver_periodic' := P.isOver_periodic
      isOver_crossing' := fun i s h => by
        obtain ⟨j, t, hjt, hne⟩ := P.isOver_crossing h
        exact ⟨j, t, congrArg G hjt, hne⟩
      isOver_xor' := fun i j s t h hne => P.isOver_xor (hGi h) hne }
  let L' := Knot.Link.ofContDiff (fun i t => liftPlane G (L i t))
    (fun i => (Diagram.contDiff_liftPlane_family (ψ := fun _ => G) (hG.comp contDiff_snd)
      (L.contDiff i)).comp (contDiff_const (c := (0 : ℝ)).prodMk contDiff_id))
    (fun i t => congrArg (liftPlane G) (L.periodic i t))
    (fun i t => Diagram.deriv_liftPlane_comp_ne_zero hG hGd (L.contDiff i) t (L.deriv_ne_zero i t))
    fun i j s t h => L.injective <| Diagram.eq_of_vertProj_eq_of_height_eq
      (hGi (by rw [← Diagram.vertProj_liftPlane G, h, Diagram.vertProj_liftPlane]))
      (by rw [← Diagram.liftPlane_apply_two G, h, Diagram.liftPlane_apply_two])
  refine ⟨L', P', ⟨fun i t => ?_, fun i j s t h hne => ?_⟩, fun i t => ⟨?_, ?_⟩⟩
  · show G (P i t) = vertProj (liftPlane G (L i t))
    rw [Diagram.vertProj_liftPlane, ← hP.1]
  · show P.IsOver i s ↔ liftPlane G (L j t) 2 < liftPlane G (L i s) 2
    rw [Diagram.liftPlane_apply_two, Diagram.liftPlane_apply_two]
    exact hP.2 i j s t (hGi h) hne
  · rw [← he, ← he]
    show e (vertProj (liftPlane G (L i t))) = _
    rw [Diagram.vertProj_liftPlane, hGT]
  · exact Diagram.liftPlane_apply_two G _

end FloerLinks.Adapted

end
