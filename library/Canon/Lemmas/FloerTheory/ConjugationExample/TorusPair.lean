/-
A conjugate pair of vertices of genus one of the three-sphere.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.StabilisedVertex
import Canon.Lemmas.FloerAnalysis.SpinClass.SphereVectorField
import Canon.Lemmas.HeegaardFloer.Conjugation.Eta
import Canon.Lemmas.HeegaardFloer.Conjugation.Exists
import Canon.Lemmas.HeegaardFloer.Conjugation.Vertices

/-!
# A conjugate pair on the torus

The diagram of genus one of the based three-sphere, with the path at the complex structure, is a
vertex in every flavour and structure.  Its conjugate is a vertex too, on the same torus in the
sphere with the two solid tori exchanged, and the map `η` between the two is an isomorphism of
complexes whose inverse is `η` back.

A conjugate path is determined on `[0, 1]`, so a pair of conjugate vertices is no longer one when
the sign of the second path is changed.

## Main results

* `FloerTheory.ConjugationExample.torusVertex`: the vertex.
* `FloerTheory.ConjugationExample.exists_conjugate_pair`: it has a conjugate, other than itself.
* `FloerTheory.ConjugationExample.exists_vertex_not_isConjugate`: a pair of vertices that is none.
* `FloerTheory.ConjugationExample.conjugationIso_single_eq`: the value of `η` at conjugate vertices.
* `FloerTheory.ConjugationExample.conjugationIso_ne_zero`: it is not zero where a generator is.
* `FloerTheory.ConjugationExample.path_eq_of_isConjugatePath`: the conjugate path is unique.
* `FloerTheory.ConjugationExample.not_isConjugatePath_neg`: with the other sign it is none.
-/

open scoped Manifold ContDiff
open Set Metric HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.ConjugationExample

open StabilisationExample (baseSphere stabilisedBase)

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The vertex of genus one: the stabilised diagram with the path at the complex structure. -/
def torusVertex (f : Flavour) (s : Manifold.VectorFieldClass (𝓡 3) baseSphere.carrier) :
    FloerVertex baseSphere f s where
  diagram := stabilisedBase
  path := StabilisedVertex.path
  inclusion_basepoint := by
    show StabilisationExample.straightening
      (StabilisationExample.torusEmbed (AngleTorus.mk 1 1)) = SphereDiagram.embed ((0 : ℂ) : OnePoint ℂ)
    rw [← StabilisationExample.straightening_torusEmbed (ζ := 0) (by simp),
      StabilisationExample.torusCoordinate_symm]
    simp
  isAdmissible := StabilisedVertex.isAdmissibleFor f s
  mem_generic := StabilisedVertex.mem_genericPaths

/-- Each structure of the sphere is its own conjugate. -/
theorem conj_eq (s : Manifold.VectorFieldClass (𝓡 3) baseSphere.carrier) :
    SmoothEulerStructure.conj s = s :=
  SphereVectorField.subsingleton_vectorFieldClass.elim _ _

/-- The two solid tori of the vertex are different. -/
theorem lowerBody_ne_upperBody : stabilisedBase.lowerBody ≠ stabilisedBase.upperBody := by
  intro h
  have h' := StabilisationExample.straightening.injective.image_injective h
  let q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hq : q ∈ ConjugateTorus.upperTorus := by simp [q, ConjugateTorus.upperTorus]
  have hq' : q ∈ ConjugateTorus.lowerTorus := by
    show q ∈ StabilisationExample.cliffordBase.lowerBody
    rw [h']
    exact hq
  simp [q, ConjugateTorus.lowerTorus] at hq'
  norm_num at hq'

/-- **The vertex of genus one has a conjugate pair**, with the solid tori exchanged, and `η`
between the two is an isomorphism of complexes with `η` back as inverse on both sides. -/
theorem exists_conjugate_pair (f : Flavour)
    (s : Manifold.VectorFieldClass (𝓡 3) baseSphere.carrier) :
    ∃ (n' : FloerVertex baseSphere f s)
      (h : (torusVertex f s).diagram.Surface ≃ₜ n'.diagram.Surface),
      (torusVertex f s).IsConjugate n' h ∧ n'.IsConjugate (torusVertex f s) h.symm ∧
        n'.diagram.genus = 1 ∧ n'.diagram.lowerBody ≠ (torusVertex f s).diagram.lowerBody ∧
        IsEquivariantChainMap (torusVertex f s).chainU (torusVertex f s).chainDifferential
          n'.chainU n'.chainDifferential ((torusVertex f s).conjugationIso n' h) ∧
        n'.conjugationIso (torusVertex f s) h.symm ∘ₗ (torusVertex f s).conjugationIso n' h =
          LinearMap.id ∧
        (torusVertex f s).conjugationIso n' h ∘ₗ n'.conjugationIso (torusVertex f s) h.symm =
          LinearMap.id := by
  obtain ⟨n', h, hc⟩ := (torusVertex f s).exists_isConjugate_of_conj_eq (conj_eq s)
  refine ⟨n', h, hc, hc.symm, hc.1.1, ?_,
    hc.isEquivariantChainMap_conjugationIso (conj_eq s) (conj_eq s),
    hc.conjugationIso_comp (conj_eq s) (conj_eq s), ?_⟩
  · rw [hc.1.2.1]
    exact fun e => lowerBody_ne_upperBody e.symm
  · have e := hc.symm.conjugationIso_comp (conj_eq s) (conj_eq s)
    rwa [Homeomorph.symm_symm] at e

/-- Non-example: the conjugate of the conjugate of the torus vertex has the torus vertex's
solid tori again, so the torus vertex and it are no conjugate pair, whatever map is tried. -/
theorem exists_vertex_not_isConjugate (f : Flavour)
    (s : Manifold.VectorFieldClass (𝓡 3) baseSphere.carrier) :
    ∃ n'' : FloerVertex baseSphere f s,
      n''.diagram.lowerBody = (torusVertex f s).diagram.lowerBody ∧
        ∀ k, ¬ (torusVertex f s).IsConjugate n'' k := by
  obtain ⟨n', h, hc, -⟩ := exists_conjugate_pair f s
  obtain ⟨n'', k, hk⟩ := n'.exists_isConjugate_of_conj_eq (conj_eq s)
  have e : n''.diagram.lowerBody = (torusVertex f s).diagram.lowerBody :=
    hk.1.2.1.trans hc.1.2.2.1
  exact ⟨n'', e, fun _ hc' => lowerBody_ne_upperBody (e.symm.trans hc'.1.2.1)⟩

variable {X : BasedThreeManifold} {f : Flavour} {s s' : Manifold.VectorFieldClass (𝓡 3) X.carrier}

/-- **The value of `η` at conjugate vertices**: each generator goes, on its level, to the one
generator that `h` carries it to, the same tuple of points of the manifold. -/
theorem conjugationIso_single_eq {n : FloerVertex X f s} {n' : FloerVertex X f s'}
    {h : n.diagram.Surface ≃ₜ n'.diagram.Surface} (hc : n.IsConjugate n' h)
    (hs : SmoothEulerStructure.conj s = s') (hs' : SmoothEulerStructure.conj s' = s)
    (x : n.diagram.spinGenerators s) (i : f.levels) :
    ∃ y : n'.diagram.spinGenerators s', Carries h x.1.1 y.1.1 ∧
      n.conjugationIso n' h (Finsupp.single (x, i) 1) = Finsupp.single (y, i) 1 := by
  obtain ⟨e, he, hη⟩ := hc.exists_equiv hs hs'
  refine ⟨e x, (he x (e x)).2 rfl, ?_⟩
  rw [hη]
  exact Finsupp.mapDomain_single

/-- At conjugate vertices with a generator `η` is not zero, on any level.  On the torus the
crossing is such a generator in each structure of the sphere. -/
theorem conjugationIso_ne_zero {n : FloerVertex X f s} {n' : FloerVertex X f s'}
    {h : n.diagram.Surface ≃ₜ n'.diagram.Surface} (hc : n.IsConjugate n' h)
    (hs : SmoothEulerStructure.conj s = s') (hs' : SmoothEulerStructure.conj s' = s)
    (x : n.diagram.spinGenerators s) (i : f.levels) : n.conjugationIso n' h ≠ 0 := fun h0 => by
  obtain ⟨y, -, hv⟩ := conjugationIso_single_eq hc hs hs' x i
  rw [h0] at hv
  exact one_ne_zero (Finsupp.single_eq_zero.1 hv.symm)

/-- **The conjugate path is determined**: a second path that is conjugate to that of `n` over
`h` agrees on `[0, 1]` with that of the conjugate vertex. -/
theorem path_eq_of_isConjugatePath {n : FloerVertex X f s} {n' : FloerVertex X f s'}
    {h : n.diagram.Surface ≃ₜ n'.diagram.Surface} (hc : n.IsConjugate n' h)
    {J : n'.diagram.StructurePath} (hJ : IsConjugatePath h n.path J) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) (y : n'.diagram.SymProduct) : J r y = n'.path r y := by
  obtain ⟨F, hF, hFJ⟩ := hc.exists_diffeomorph
  obtain ⟨G, hG, hGJ⟩ := hJ
  obtain rfl : G = F := eq_of_forall_carries hG hF
  have hr' : 1 - r ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hr.2], by linarith [hr.1]⟩
  obtain ⟨x, rfl⟩ := F.surjective y
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨w, rfl⟩ : ∃ w, mfderiv 𝓘(ℝ, Fin (n.diagram.genus + 1 - 1) → ℂ)
      𝓘(ℝ, Fin (n'.diagram.genus + 1 - 1) → ℂ) F x w = v :=
    (F.mfderivToContinuousLinearEquiv (by simp) x).surjective v
  have e := (hGJ (1 - r) hr' x w).symm.trans (hFJ (1 - r) hr' x w)
  simp only [sub_sub_cancel] at e
  exact neg_injective e

/-- Non-example: with the sign of its path changed the conjugate vertex of a diagram with
circles has no conjugate path. -/
theorem not_isConjugatePath_neg {n : FloerVertex X f s} {n' : FloerVertex X f s'}
    {h : n.diagram.Surface ≃ₜ n'.diagram.Surface} (hc : n.IsConjugate n' h)
    (hg : n.diagram.genus ≠ 0) : ¬ IsConjugatePath h n.path fun r y => -n'.path r y := by
  intro hJ
  obtain ⟨x⟩ : Nonempty n'.diagram.SymProduct :=
    ⟨SymmetricProductSpace.mk fun _ => n'.diagram.basepoint⟩
  have hd : 0 < n'.diagram.genus + 1 - 1 := by rw [hc.1.1]; omega
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  let v : Fin (n'.diagram.genus + 1 - 1) → ℂ := fun _ => 1
  have hv : v ≠ 0 := fun e => one_ne_zero (congrFun e ⟨0, hd⟩)
  have e : n'.path 0 x v = 0 := by
    have := congrArg (fun L => L v) (path_eq_of_isConjugatePath hc hJ h0 x)
    exact funext fun k => CharZero.neg_eq_self_iff.1
      (show -((show Fin _ → ℂ from n'.path 0 x v) k) = _ from congrFun this k)
  have hsq := n'.mem_generic.1.1.1 0 h0 x v
  rw [e, map_zero] at hsq
  exact hv (neg_eq_zero.1 hsq.symm)

end FloerTheory.ConjugationExample
