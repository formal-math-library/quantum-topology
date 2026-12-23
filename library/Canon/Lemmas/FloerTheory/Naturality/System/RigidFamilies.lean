/-
Families of the Floer module that rigid values give, and the tower on the three-sphere.
-/
import Canon.FloerAnalysis.Naturality.System
import Canon.Lemmas.FloerAnalysis.Naturality.SphereVertices
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Rigid families of the Floer module

A module with no automorphism but the identity determines a family of the Floer module for each of
its elements: at the vertices whose groups are isomorphic to it the element, elsewhere zero.  For
the minus flavour on the three-sphere the group at genus zero is `F₂[U]`, whose one unit is one.
So, with no hypothesis on the composites, the Floer module of the sphere contains a copy of
`F₂[U]` that maps isomorphically onto the group of the vertex of genus zero.

## Main results

* `FloerTheory.NaturalitySystem.exists_family_of_rigid`: the families.
* `FloerTheory.NaturalitySystem.eq_refl_of_linearEquiv_polynomial`: `F₂[U]` is rigid.
* `FloerTheory.NaturalitySystem.nonempty_linearEquiv_genusZero`: the group at genus zero.
* `FloerTheory.NaturalitySystem.exists_section_sphere`: the value on the sphere.
* `FloerTheory.NaturalitySystem.exists_notMem_floerModule`: edges of one genus do not determine the
  module.
-/

open scoped Manifold ContDiff Polynomial
open HeegaardFloer FloerAnalysis
open StabilisationExample (baseSphere)
open SphereVertices (frameClass)

noncomputable section

namespace FloerTheory.NaturalitySystem

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}

/-- A rigid module maps to the Floer module, as isomorphisms keep its elements. -/
theorem exists_family_of_rigid (M : Type*) [AddCommGroup M] [Module (ZMod 2)[X] M]
    (hM : ∀ e : M ≃ₗ[(ZMod 2)[X]] M, e = LinearEquiv.refl _ _) :
    ∃ σ : M →ₗ[(ZMod 2)[X]] floerModule f s,
      ∀ (n : FloerVertex X f s) (e : n.floerGroup ≃ₗ[(ZMod 2)[X]] M) (v : M),
        (σ v).1 n = e.symm v := by
  classical
  let τ : ∀ n : FloerVertex X f s, M →ₗ[(ZMod 2)[X]] n.floerGroup := fun n =>
    if h : Nonempty (n.floerGroup ≃ₗ[(ZMod 2)[X]] M) then h.some.symm.toLinearMap else 0
  have hτ : ∀ (n : FloerVertex X f s) (e : n.floerGroup ≃ₗ[(ZMod 2)[X]] M) (v : M),
      τ n v = e.symm v := fun n e v => by
    have he := LinearEquiv.congr_fun (hM (e.symm.trans (Nonempty.intro e).some)) v
    simp only [LinearEquiv.trans_apply, LinearEquiv.refl_apply] at he
    simp only [τ, dif_pos (Nonempty.intro e), LinearEquiv.coe_coe]
    exact (LinearEquiv.symm_apply_eq _).2 he.symm
  refine ⟨(LinearMap.pi τ).codRestrict _ fun v n n' m _ => ?_, fun n e v => hτ n e v⟩
  show m (τ n v) = τ n' v
  by_cases h : Nonempty (n.floerGroup ≃ₗ[(ZMod 2)[X]] M)
  · obtain ⟨e⟩ := h
    rw [hτ n e, hτ n' (m.symm.trans e)]
    rfl
  · have h' : ¬ Nonempty (n'.floerGroup ≃ₗ[(ZMod 2)[X]] M) :=
      fun ⟨e'⟩ => h ⟨m.trans e'⟩
    simp only [τ, dif_neg h, dif_neg h', LinearMap.zero_apply, map_zero]

/-- The module `F₂[U]` has no automorphism but the identity. -/
theorem eq_refl_of_linearEquiv_polynomial (e : (ZMod 2)[X] ≃ₗ[(ZMod 2)[X]] (ZMod 2)[X]) :
    e = LinearEquiv.refl _ _ := by
  have hu : IsUnit (e 1) := IsUnit.of_mul_eq_one (e.symm 1) <| by
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one, e.apply_symm_apply]
  obtain ⟨r, hr, he⟩ := Polynomial.isUnit_iff.1 hu
  have h1 : r = 1 := by
    have : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    exact this r hr.ne_zero
  refine LinearEquiv.ext fun p => ?_
  have h2 : e 1 = 1 := by rw [← he, h1, map_one]
  show e p = p
  conv_lhs => rw [← mul_one p, ← smul_eq_mul, map_smul, h2, smul_eq_mul, mul_one]

/-- The group `HF⁻` of the diagram of genus zero of the sphere is `F₂[U]`, at each path. -/
theorem nonempty_linearEquiv_genusZero (J : SphereDiagram.analyticDiagram.StructurePath) :
    Nonempty (SphereDiagram.analyticDiagram.homology J .minus
      (SphereDiagram.analyticDiagram.spinGenerators frameClass) ≃ₗ[(ZMod 2)[X]] (ZMod 2)[X]) := by
  have hsub := SphereDiagram.subsingleton_symmetricProduct (OnePoint ℂ)
  let _ : Unique ↥(SphereDiagram.analyticDiagram.spinGenerators frameClass) :=
    { default := ⟨_, SphereDiagram.spinGenerators_nonempty.some_mem⟩
      uniq := fun x => Subtype.ext (Subtype.ext (hsub.elim _ _)) }
  have key : ∀ (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
      [Nonempty S] (a b : Fin 0 → Set S) (u v : SymmetricProductSpace S 0)
      (φ : WhitneyClass (torus a) (torus b) u v),
      ¬ HasClassMaslovIndex SymmetricProductSpace.mk a b φ 1 :=
    fun S _ _ _ _ a b u v φ h => by
      have := SphereDiagram.subsingleton_symmetricProduct S
      exact one_ne_zero ((PointModel.hasClassMaslovIndex_iff _ a b φ 1).mp h)
  exact FlavourValues.exists_linearEquiv_minus
      (G := ↥(SphereDiagram.analyticDiagram.spinGenerators frameClass)) fun x y k => by
    unfold levelCount
    split_ifs
    · rfl
    · exact finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun h =>
        key SphereDiagram.analyticDiagram.Surface _ _ _ _ φ h.1

/-- **The Floer module of the sphere for the minus flavour is not zero**: it holds a copy of
`F₂[U]` that the projection at the vertex of genus zero carries isomorphically onto the group of
that vertex. -/
theorem exists_section_sphere :
    ∃ (n : FloerVertex baseSphere Flavour.minus frameClass)
      (σ : (ZMod 2)[X] →ₗ[(ZMod 2)[X]] floerModule Flavour.minus frameClass),
      n.diagram.genus = 0 ∧ Function.Bijective fun v => (σ v).1 n := by
  obtain ⟨J, hJ⟩ := GenericPaths.nonempty_of_genus_eq_zero SphereDiagram.analyticDiagram rfl
  have : PreconnectedSpace SphereDiagram.analyticDiagram.Surface :=
    inferInstanceAs (PreconnectedSpace (OnePoint ℂ))
  let n : FloerVertex baseSphere Flavour.minus frameClass :=
    ⟨SphereDiagram.analyticDiagram, J, rfl,
      SphereVertices.isAdmissibleFor_of_genus_eq_zero _ rfl _ _, hJ⟩
  obtain ⟨e⟩ := nonempty_linearEquiv_genusZero J
  obtain ⟨σ, hσ⟩ := exists_family_of_rigid (X := baseSphere) (f := Flavour.minus) (s := frameClass)
    (ZMod 2)[X] eq_refl_of_linearEquiv_polynomial
  refine ⟨n, σ, rfl, ?_⟩
  rw [show (fun v => (σ v).1 n) = e.symm from funext (hσ n e)]
  exact e.symm.bijective

/-- **Edges that keep the genus do not determine the Floer module**: a composite that changes the
genus, out of a vertex with a rigid group that is not zero, excludes a family that all
isomorphisms between groups at equal genus respect. -/
theorem exists_notMem_floerModule (M : Type*) [AddCommGroup M] [Module (ZMod 2)[X] M]
    [Nontrivial M] (hM : ∀ e : M ≃ₗ[(ZMod 2)[X]] M, e = LinearEquiv.refl _ _)
    {n n' : FloerVertex X f s} {m : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup}
    (hc : IsMoveComposite n n' m) (hg : n.diagram.genus ≠ n'.diagram.genus)
    (e : n.floerGroup ≃ₗ[(ZMod 2)[X]] M) :
    ∃ x : ∀ a : FloerVertex X f s, a.floerGroup,
      (∀ a b (g : a.floerGroup ≃ₗ[(ZMod 2)[X]] b.floerGroup),
        a.diagram.genus = b.diagram.genus → g (x a) = x b) ∧ x ∉ floerModule f s := by
  classical
  obtain ⟨v, hv⟩ := exists_ne (0 : M)
  let x : ∀ a : FloerVertex X f s, a.floerGroup := fun a =>
    if h : a.diagram.genus = n.diagram.genus ∧ Nonempty (a.floerGroup ≃ₗ[(ZMod 2)[X]] M) then
      h.2.some.symm v else 0
  refine ⟨x, fun a b g hab => ?_, fun hx => hv ?_⟩
  · simp only [x]
    by_cases h : a.diagram.genus = n.diagram.genus ∧ Nonempty (a.floerGroup ≃ₗ[(ZMod 2)[X]] M)
    · have h' : b.diagram.genus = n.diagram.genus ∧ Nonempty (b.floerGroup ≃ₗ[(ZMod 2)[X]] M) :=
        ⟨hab ▸ h.1, h.2.map fun e => g.symm.trans e⟩
      rw [dif_pos h, dif_pos h']
      have hr := LinearEquiv.congr_fun (hM ((h.2.some.symm.trans g).trans h'.2.some)) v
      exact h'.2.some.injective (hr.trans (h'.2.some.apply_symm_apply v).symm)
    · have h' : ¬(b.diagram.genus = n.diagram.genus ∧
          Nonempty (b.floerGroup ≃ₗ[(ZMod 2)[X]] M)) :=
        fun h' => h ⟨hab.trans h'.1, h'.2.map fun e => g.trans e⟩
      rw [dif_neg h, dif_neg h', map_zero]
  · have h := hx n n' m hc
    rw [show x n' = 0 from dif_neg fun h' => hg h'.1.symm,
      show x n = _ from dif_pos ⟨rfl, ⟨e⟩⟩, LinearEquiv.map_eq_zero_iff,
      LinearEquiv.map_eq_zero_iff] at h
    exact h

end FloerTheory.NaturalitySystem

end
