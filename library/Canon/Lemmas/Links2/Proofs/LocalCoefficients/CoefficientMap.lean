import Canon.Lemmas.Links2.Proofs.LocalCoefficients.Cycles
import Canon.Lemmas.Links2.Proofs.LocalCoefficients.SingularTransport
import Canon.Published2.LocalCoefficients.SimplicialMap

/-!
# Changes of coefficients of simplicial chains

In the proof that the one-loop torsion is invariant, additive maps `φ x : V → V'`, one for each
point of `X`, change the coefficients of simplicial chains. When they commute with the transports of
two local systems, over possibly different rings, they are a map of systems of abelian groups, and
the change of coefficients is the official map of simplicial chains.
-/

noncomputable section

open CategoryTheory SingularSubdivision

universe u v v' w

namespace Published2.Links.LocalCoefficients

open Published2.LocalCoefficients SpineCalculus.Singular

variable {X : Type u} [TopologicalSpace X] {R : Type v} [CommRing R] {V : Type w} [AddCommGroup V]
  [Module R V] {R' : Type v'} [CommRing R'] {V' : Type w} [AddCommGroup V'] [Module R' V']
  (ℒ : SpineCalculus.Singular.LocalSystem R V X) (ℒ' : SpineCalculus.Singular.LocalSystem R' V' X)

/-- The local system of abelian groups that underlies a local system of modules. -/
def underlying : SpineCalculus.Singular.LocalSystem ℤ V X where
  val σ := (ℒ.val σ).toAddEquiv.toIntLinearEquiv
  val_triangle σ := by
    rw [ℒ.val_triangle σ]
    rfl

/-- Additive maps at the points that commute with the transports, as a map of systems of abelian
groups. -/
def systemHom {φ : X → V →+ V'} (hφ : ∀ (σ : C(Splx 1, X)) u,
    φ (σ (vertices 1 1)) (ℒ.val σ u) = ℒ'.val σ (φ (σ (vertices 1 0)) u)) :
    system (underlying ℒ) ⟶ system (underlying ℒ') where
  app x := ModuleCat.ofHom (φ x.as).toIntLinearMap
  naturality x y q := by
    induction q using _root_.Quotient.inductionOn with | _ p => ?_
    have h := hφ (pathEdge p)
    rw [pathEdge_vertex_zero, pathEdge_vertex_one] at h
    exact ModuleCat.hom_ext (LinearMap.ext h)

/-- **Changes of coefficients.**  The map `coeffMap` of simplicial chains given by additive maps
`φ x` that commute with the transports is the official map of simplicial chains. -/
theorem simplicialMap_systemHom {φ : X → V →+ V'} (hφ : ∀ (σ : C(Splx 1, X)) u,
    φ (σ (vertices 1 1)) (ℒ.val σ u) = ℒ'.val σ (φ (σ (vertices 1 0)) u)) (T : TriangulationB X)
    (k : ℕ) (c : T.Simplex k →₀ V) :
    simplicialMap (systemHom ℒ ℒ' hφ) T k (simplicialChainEquiv (underlying ℒ) T k c) =
      simplicialChainEquiv (underlying ℒ') T k (coeffMap φ T k c) := by
  refine DFinsupp.ext fun s => ?_
  refine Eq.trans ?_ (coeffMap_apply φ T c s).symm
  exact congrArg (fun x => φ x (c s)) (TriangulatedSpace.toSingular_vertex s 0).symm

end Published2.Links.LocalCoefficients
