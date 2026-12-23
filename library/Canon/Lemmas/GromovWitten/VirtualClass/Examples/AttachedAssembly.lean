/-
The assembled maps with one contracted curve.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.AssemblyNodes
import Canon.Lemmas.GromovWitten.VirtualClass.Examples.AttachedCurve
import Canon.Lemmas.GromovWitten.VirtualClass.Examples.LineGraphs

/-!
# Assembled maps of degree one

A fixed map of degree one is put together from a sphere and from the curves at its ends.  If there
is only one such curve, the map is the sphere with this curve attached.

## Main results

* `GromovWitten.FixedMaps.IsAssembly.isAttached`
-/

open Function Set Topology GromovWitten.TorusKnotBrane StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold OnePoint ContDiff

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

variable {g : ℕ} {Γ : FixedGraph g 1 0 1 1 1} {N : Fin 1 ⊕ Fin 1 → ℕ}
  {C : ∀ v, StableNodalCurve (Γ.genus v) (N v)} {f : StableMap g 0 1}
  {i : ∀ v, (C v).carrier → f.curve.carrier} {j : Fin 1 → OnePoint ℂ → f.curve.carrier}

/-- **An assembled map of degree one with one contracted curve** is the sphere with this curve
attached. -/
theorem IsAssembly.isAttached (hA : IsAssembly (n := 0) Γ ![] C f i j) {v : Fin 1 ⊕ Fin 1}
    (hv : ¬ IsPoint Γ (![] : Fin 0 → _) v) (hw : ∀ w ≠ v, IsPoint Γ (![] : Fin 0 → _) w)
    {E : StableNodalCurve g 1} {φ : RiemannSurface.Biholomorph E.carrier (C v).carrier}
    (hφ : Sym2.map φ.toEquiv '' E.nodePairs = (C v).nodePairs)
    (hm : ∀ x, (C v).mark x = φ.toEquiv (E.mark 0)) :
    StableMap.IsAttached f E (endPoint v.isRight) := by
  obtain ⟨hi, hie, hif⟩ := hA.curve v hv
  obtain ⟨hj, hje, hjf⟩ := hA.cover 0
  have hs : slotVertex Γ (![] : Fin 0 → _) (.inl (0, v.isRight)) = v := by
    rcases v with v | v <;> rw [Subsingleton.elim v 0]
    exacts [congrArg Sum.inl (Subsingleton.elim _ _), congrArg Sum.inr (Subsingleton.elim _ _)]
  have hbij : Bijective (Sum.elim (i v ∘ φ.toEquiv) (j 0)) := by
    refine ⟨Injective.sumElim (hie.injective.comp φ.toEquiv.injective) hje.injective fun x z =>
      hA.curve_ne_cover hv _ _ _, fun y => ?_⟩
    obtain ⟨⟨w, x⟩ | ⟨k, z⟩, rfl⟩ := hA.bijective.2 y
    · obtain ⟨w, hwp⟩ := w
      obtain rfl : w = v := by_contra fun h => hwp (hw w h)
      obtain ⟨x, rfl⟩ := φ.toEquiv.surjective x
      exact ⟨.inl x, rfl⟩
    · exact ⟨.inr z, congrArg (j · z) (Subsingleton.elim _ _)⟩
  obtain ⟨e, he⟩ := exists_biholomorph_of_bijective
    (mdifferentiable_sumElim (hi.comp φ.mdifferentiable_toFun) hj)
    (hie.comp (biholHomeomorph φ).isOpenEmbedding |>.sumElim hje hbij.1) hbij
  refine ⟨e, ?_, fun y => ?_⟩
  · have hend {s t : Fin 1 × Bool}
        (h : slotVertex Γ (![] : Fin 0 → _) (.inl s) = slotVertex Γ (![] : Fin 0 → _) (.inl t)) :
        s = t := by
      have h2 := congrArg Sum.isRight h
      rw [isRight_slotVertex, isRight_slotVertex] at h2
      exact Prod.ext (Subsingleton.elim _ _) h2
    have himage : Sym2.map e.toEquiv '' StableMap.attachedPairs E (endPoint v.isRight) =
        Sym2.map (i v) '' (C v).nodePairs ∪
          {s(i v (φ.toEquiv (E.mark 0)), j 0 (endPoint v.isRight))} := by
      rw [StableMap.attachedPairs, image_union, image_singleton, ← hφ, ← image_comp, ← image_comp,
        he]
      simp [comp_def, Sym2.map_map]
    ext z
    rw [hA.mem_nodePairs, himage]
    constructor
    · rintro (hz | rfl)
      · exact .inl ⟨v, hv, hz⟩
      · obtain ⟨x, hx, h⟩ := exists_getElem?_slots (Γ := Γ) (m := (![] : Fin 0 → _))
          (.inl (0, v.isRight))
        rw [hs] at hx h
        exact .inr (.inl ⟨v, ⟨x, hx.trans_eq (hA.length_slots v hv)⟩, (0, v.isRight), hv, h, by
          rw [hm]⟩)
    · rintro (⟨w, hwp, hz⟩ | ⟨w, x, s, hwp, hx, rfl⟩ | ⟨s, t, hst, h, -⟩)
      · obtain rfl : w = v := by_contra fun h => hwp (hw w h)
        exact .inl hz
      · obtain rfl : w = v := by_contra fun h => hwp (hw w h)
        obtain rfl : s = (0, w.isRight) := hend ((slotVertex_of_getElem? hx).trans hs.symm)
        exact .inr (by rw [hm]; rfl)
      · exact (hst (hend h)).elim
  · rw [he]
    rcases y with y | z
    · exact hif _
    · have hd : (Γ.degree 0 : ℕ) = 1 := (Fin.sum_univ_one _).symm.trans Γ.degree_sum
      refine (hjf z).trans ?_
      simp only [hd, pow_one]
      exact congrFun OnePoint.map_id z

end GromovWitten.FixedMaps
