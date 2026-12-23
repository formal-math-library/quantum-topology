import Canon.FactorizationHomology.GluedManifold
import Canon.Lemmas.FurtherTheory.FactorizationHomology.SphereGluing

/-!
# The circle is glued from disks

A homeomorphism carries a collar-gluing to a collar-gluing.  The circle is glued from two open arcs,
and it is no disjoint union of lines.

## Main results

* `FurtherTheory.GluedManifold.isCollarGluing_comp_homeomorph`: collar-gluings along homeomorphisms.
* `FurtherTheory.GluedManifold.isGluedManifold_of_homeomorph_circle`: the circle is a finitary
  manifold of dimension one.
-/

universe u

open FactorizationHomology Set Topology Metric

namespace FurtherTheory.GluedManifold

/-- A collar-gluing carried along a homeomorphism. -/
theorem isCollarGluing_comp_homeomorph {n : ℕ} {M N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] {f : C(M, ℝ)} (hf : IsCollarGluing n f) (e : N ≃ₜ M) :
    IsCollarGluing n (f.comp ⟨e, e.continuous⟩) := by
  have hm {d : ℕ} {X Y : Type _} [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y)
      (hY : IsCollarGluing.IsManifold d Y) : IsCollarGluing.IsManifold d X := by
    obtain ⟨_, _, ⟨_⟩⟩ := hY
    exact ⟨h.symm.t2Space, h.secondCountableTopology, ⟨h.symm.chartedSpace⟩⟩
  let e₀ : ((f.comp ⟨e, e.continuous⟩ : C(N, ℝ)) ⁻¹' {(0 : ℝ)}) ≃ₜ (f ⁻¹' {(0 : ℝ)}) :=
    e.subtype fun _ => Iff.rfl
  let e₁ : ((f.comp ⟨e, e.continuous⟩ : C(N, ℝ)) ⁻¹' Ioo (-1 : ℝ) 1) ≃ₜ (f ⁻¹' Ioo (-1 : ℝ) 1) :=
    e.subtype fun _ => Iff.rfl
  refine ⟨hm e hf.1, fun x => hf.2.1 (e x), hm e₀ hf.2.2.1, fun t => ?_⟩
  obtain ⟨T, ht⟩ := hf.2.2.2 t
  exact ⟨(T.compHomeomorph e₁).transFiberHomeomorph e₀.symm, ht⟩

/-- The circle is a finitary manifold of dimension one: the first coordinate is a collar-gluing of
two open arcs along two points. -/
theorem isGluedManifold_of_homeomorph_circle {M : Type u} [TopologicalSpace M]
    (e : M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : IsGluedManifold 1 M := by
  obtain ⟨hf, ⟨e₀⟩⟩ := isCollarGluing_sphereHeight 0
  obtain ⟨⟨p, hp⟩, q, hq⟩ := exists_sphereHeight_preimage_eq 0
  have res (S : Set ℝ) :
      (((sphereHeight 0).comp ⟨e, e.continuous⟩ : C(M, ℝ)) ⁻¹' S) ≃ₜ (sphereHeight 0 ⁻¹' S) :=
    e.subtype fun _ => Iff.rfl
  have arc (S : Set ℝ) (x) (h : sphereHeight 0 ⁻¹' S = {x}ᶜ) :
      IsGluedManifold 1 (((sphereHeight 0).comp ⟨e, e.continuous⟩ : C(M, ℝ)) ⁻¹' S) :=
    .disks 1 ((res S).trans ((Homeomorph.setCongr h).trans
      ((nonempty_homeomorph_sphere_compl_singleton 1 x).some.trans
        (Homeomorph.uniqueProd (Fin 1) _).symm)))
  have hd : DiscreteTopology (sphereHeight 0 ⁻¹' {(0 : ℝ)}) :=
    hf.2.2.1.2.2.elim fun _ => ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin 0)) _
  have := e₀.symm.compactSpace
  have := finite_of_compact_of_discrete (X := sphereHeight 0 ⁻¹' {(0 : ℝ)})
  obtain ⟨k, ⟨e₁⟩⟩ := Finite.exists_equiv_fin (sphereHeight 0 ⁻¹' {(0 : ℝ)})
  exact .glue _ (isCollarGluing_comp_homeomorph hf e) (arc _ p hp) (arc _ q hq)
    (.disks k (((res _).trans e₁.toHomeomorphOfDiscrete).prodCongr
      ((Homeomorph.funUnique (Fin 1) ℝ).symm.trans (EuclideanSpace.equiv _ ℝ).symm.toHomeomorph)))

end FurtherTheory.GluedManifold
