/-
Maps of Floer homology between a diagram and its twists.
-/
import Canon.Lemmas.FloerTheory.MovingStructure.Deformation
import Canon.Lemmas.FloerAnalysis.Naturality.InducedOnHomology
import Canon.Lemmas.SymmetricProduct.Basic

/-!
# Maps between a diagram and its twists

A twist fixes the circles and the basepoint, so the twisted record has the same generators in each
`Spin^c` structure.  Between complexes without differential the matching of the generators by a
bijection induces a bijection of homology.

## Main results

* `FloerTheory.MovingStructure.spinGenerators_twisted`: the generators of a twisted record.
* `FloerTheory.MovingStructure.exists_bijective_inducesOnHomology`: the induced bijection.
-/

open scoped Manifold ContDiff Polynomial
open HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.MovingStructure

/-- The twisted record has the generators of the diagram in each `Spin^c` structure. -/
theorem spinGenerators_twisted {X : BasedThreeManifold} (D : AnalyticDiagram X.orientation)
    (f : D.Surface → D.Surface) (hf : IsTwist D f)
    (s : Manifold.VectorFieldClass (𝓡 3) X.carrier) :
    (twistedDiagram D f hf).spinGenerators s = D.spinGenerators s := by
  have hl : (fun i => (D.inclusion ∘ f) ∘ D.lower i) = fun i => D.inclusion ∘ D.lower i :=
    funext fun i => congrArg (D.inclusion ∘ ·) (hf.lower i)
  have hu : (fun i => (D.inclusion ∘ f) ∘ D.upper i) = fun i => D.inclusion ∘ D.upper i :=
    funext fun i => congrArg (D.inclusion ∘ ·) (hf.upper i)
  have hb : (D.inclusion ∘ f) D.basepoint = D.inclusion D.basepoint :=
    congrArg D.inclusion hf.basepoint
  refine Set.ext fun x => exists_congr fun p => and_congr_right fun hp => ?_
  have hfix : f ∘ p = p := funext fun k => by
    obtain ⟨q, hq, hqp⟩ := x.2.1
    obtain ⟨j, hj⟩ := SymmetricProductSpace.mem_points_mk.1
      ((hqp.trans hp.symm).symm ▸ SymmetricProductSpace.mem_points_mk.2 ⟨k, rfl⟩ :
        p k ∈ SymmetricProductSpace.points (SymmetricProductSpace.mk q))
    obtain ⟨c, hc⟩ := hq j
    rw [Function.comp_apply, ← hj, ← hc]
    exact congrFun (hf.lower _) c
  show IsGeneratorSpinClass D.lowerBody D.upperBody (fun i => (D.inclusion ∘ f) ∘ D.lower i)
      (fun i => (D.inclusion ∘ f) ∘ D.upper i) ((D.inclusion ∘ f) D.basepoint)
      ((D.inclusion ∘ f) ∘ p) s ↔ _
  rw [hl, hu, hb, Function.comp_assoc, hfix]

/-- Between complexes with differential zero, the map that matches generators by a bijection at
multiplicity zero induces a bijection. -/
theorem exists_bijective_inducesOnHomology {G G' : Type} (e : G ≃ G') (L : Set ℤ)
    {cG : G → G → ℤ → ZMod 2} {cG' : G' → G' → ℤ → ZMod 2} (h : ∀ x y n, cG x y n = 0)
    (h' : ∀ x y n, cG' x y n = 0) {c : G → G' → ℤ → ZMod 2}
    (hc : c = pointCoefficient fun x y => y = e x) :
    ∃ m : levelHomology cG L →ₗ[(ZMod 2)[X]] levelHomology cG' L,
      InducesOnHomology (levelMap c L) m ∧ Function.Bijective m := by
  have h0 : ∀ {H : Type} {d : H → H → ℤ → ZMod 2}, (∀ x y n, d x y n = 0) →
      levelDifferential d L = 0 := fun {H d} hd =>
    Finsupp.lhom_ext fun p r => by simp [levelDifferential, hd]
  have key : ∀ {H H' : Type} {d : H → H → ℤ → ZMod 2} {d' : H' → H' → ℤ → ZMod 2}
      (u : H ≃ H'), (∀ x y n, d x y n = 0) → (∀ x y n, d' x y n = 0) →
      ∃ m, InducesOnHomology (cG := d) (cG' := d')
        (Finsupp.lmapDomain (ZMod 2) (ZMod 2) (Prod.map u id : H × L → H' × L)) m := by
    intro H H' d d' u hd hd'
    refine exists_inducesOnHomology (by rw [h0 hd, h0 hd', LinearMap.comp_zero,
      LinearMap.zero_comp]) ?_
    refine Finsupp.lhom_ext fun p r => ?_
    simp only [LinearMap.comp_apply, lowerLevel, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, Finsupp.linearCombination_single, map_smul, Prod.map_snd, id_eq,
      Prod.map_fst]
    split_ifs with hl <;> simp
  have hid : ∀ {H H' : Type} (u : H ≃ H'),
      Finsupp.lmapDomain (ZMod 2) (ZMod 2) (Prod.map u.symm id : H' × L → H × L) ∘ₗ
        Finsupp.lmapDomain (ZMod 2) (ZMod 2) (Prod.map u id : H × L → H' × L) = LinearMap.id :=
    fun {H H'} u => by
    rw [← Finsupp.lmapDomain_comp, Prod.map_comp_map, Equiv.symm_comp_self, Function.comp_id,
      Prod.map_id, Finsupp.lmapDomain_id]
  obtain ⟨m, hm⟩ := key e h h'
  obtain ⟨m', hm'⟩ := key e.symm h' h
  have h₁ := hm'.comp hm
  rw [hid e] at h₁
  have h₂ := hm.comp hm'
  have he := hid e.symm
  rw [Equiv.symm_symm] at he
  rw [he] at h₂
  refine ⟨m, ?_, Function.bijective_iff_has_inverse.2 ⟨m', fun x => LinearMap.congr_fun
    (h₁.unique InducesOnHomology.id) x, fun x => LinearMap.congr_fun
    (h₂.unique InducesOnHomology.id) x⟩⟩
  rw [hc, levelMap_pointCoefficient_equiv e (fun _ _ => Iff.rfl)]
  exact hm

end FloerTheory.MovingStructure
