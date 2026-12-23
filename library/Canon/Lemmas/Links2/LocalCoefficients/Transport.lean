import Canon.Published2.LocalCoefficients.LocalSystem
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.LinearAlgebra.DFinsupp

/-!
# Transport of local coefficients inside a singular simplex

A singular simplex `σ` of a space `X` carries the fibre of a system of local coefficients over
one of its points to the fibre over another, along the image of the straight path between the two
points of the standard simplex.  Since the standard simplex is simply connected, every other path
in it gives the same isomorphism.

## Main definitions

* `Published2.LocalCoefficients.simplexMap f`: the affine map of standard simplices given by a map
  `f` of their vertices.
* `Published2.LocalCoefficients.segment p q`: the straight path between two points of the
  standard simplex.
* `Published2.LocalCoefficients.transport L σ p q`: the isomorphism from the fibre over `σ p` to
  the fibre over `σ q`.
* `Published2.LocalCoefficients.along L α`: for a continuous map `α` between standard simplices,
  the operator which sends the coefficient `a` on the simplex `σ` to its transport on `σ ∘ α`.
-/

universe u v w

open CategoryTheory

noncomputable section

namespace Published2.LocalCoefficients

/-- The map of standard simplices which sends the vertex `i` to the vertex `f i` and is affine. -/
def simplexMap {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) :
    C(stdSimplex ℝ (Fin (m + 1)), stdSimplex ℝ (Fin (n + 1))) :=
  ⟨stdSimplex.map f, stdSimplex.continuous_map f⟩

/-- The identity of the vertices gives the identity of the standard simplex. -/
theorem simplexMap_id (n : ℕ) : simplexMap (id : Fin (n + 1) → Fin (n + 1)) = .id _ :=
  ContinuousMap.ext stdSimplex.map_id_apply

/-- The maps of standard simplices compose like the maps of their vertices. -/
theorem simplexMap_comp {k m n : ℕ} (f : Fin (m + 1) → Fin (n + 1))
    (g : Fin (k + 1) → Fin (m + 1)) :
    simplexMap (f ∘ g) = (simplexMap f).comp (simplexMap g) :=
  ContinuousMap.ext fun x => (stdSimplex.map_comp_apply g f x).symm

/-- The straight path from `p` to `q` in the standard simplex, `t ↦ (1 - t) p + t q`. -/
def segment {n : ℕ} (p q : stdSimplex ℝ (Fin (n + 1))) : Path p q where
  toFun t := ⟨(1 - (t : ℝ)) • (p : Fin (n + 1) → ℝ) + (t : ℝ) • (q : Fin (n + 1) → ℝ),
    convex_stdSimplex ℝ (Fin (n + 1)) p.2 q.2 (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _)⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext (by simp; rfl)
  target' := Subtype.ext (by simp; rfl)

/-- The standard simplex is simply connected. -/
theorem simplyConnectedSpace_stdSimplex (n : ℕ) :
    SimplyConnectedSpace (stdSimplex ℝ (Fin (n + 1))) :=
  have : ContractibleSpace (stdSimplex ℝ (Fin (n + 1))) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace
      ⟨_, (stdSimplex.vertex (S := ℝ) (0 : Fin (n + 1))).2⟩
  inferInstance

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X] (L : LocalSystem.{u, v, w} R X)

/-- The **transport** of the fibre of `L` over `σ p` to the fibre over `σ q`, for two points `p`
and `q` of the standard simplex and a singular simplex `σ`: the action of the image under `σ` of
the straight path from `p` to `q`. -/
def transport {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) (p q : stdSimplex ℝ (Fin (n + 1))) :
    L.obj ⟨σ p⟩ →ₗ[R] L.obj ⟨σ q⟩ :=
  (L.map (FundamentalGroupoid.fromPath (.mk ((segment p q).map σ.continuous)))).hom

variable {L} in
/-- Every path in the standard simplex gives the transport between its end points. -/
theorem map_eq_transport {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), X))
    {p q : stdSimplex ℝ (Fin (n + 1))} (γ : Path p q) :
    (L.map (FundamentalGroupoid.fromPath (.mk (γ.map σ.continuous)))).hom = transport L σ p q := by
  have := simplyConnectedSpace_stdSimplex n
  obtain ⟨h⟩ := SimplyConnectedSpace.paths_homotopic γ (segment p q)
  rw [transport, show Path.Homotopic.Quotient.mk (γ.map σ.continuous) = .mk
    ((segment p q).map σ.continuous) from Quotient.sound ⟨h.map σ⟩]

/-- The transport from a point to itself is the identity. -/
theorem transport_self {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), X))
    (p : stdSimplex ℝ (Fin (n + 1))) : transport L σ p p = LinearMap.id := by
  rw [← map_eq_transport σ (Path.refl p)]
  exact congrArg ModuleCat.Hom.hom (L.map_id ⟨σ p⟩)

/-- Transport from `p` to `q` and then from `q` to `r` is transport from `p` to `r`. -/
theorem transport_transport {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), X))
    (p q r : stdSimplex ℝ (Fin (n + 1))) (a : L.obj ⟨σ p⟩) :
    transport L σ q r (transport L σ p q a) = transport L σ p r a := by
  rw [← map_eq_transport σ ((segment p q).trans (segment q r)), Path.map_trans]
  exact (ConcreteCategory.congr_hom (L.map_comp (FundamentalGroupoid.fromPath
    (.mk ((segment p q).map σ.continuous))) (FundamentalGroupoid.fromPath
    (.mk ((segment q r).map σ.continuous)))) a).symm

/-- Transport in the composite `σ ∘ α` is transport in `σ` between the images of the points. -/
theorem transport_comp {m n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), X))
    (α : C(stdSimplex ℝ (Fin (m + 1)), stdSimplex ℝ (Fin (n + 1))))
    (p q : stdSimplex ℝ (Fin (m + 1))) :
    transport L (σ.comp α) p q = transport L σ (α p) (α q) :=
  map_eq_transport σ ((segment p q).map α.continuous)

open scoped Classical in
/-- The operator **along** a continuous map `α : Δᵐ → Δⁿ` of standard simplices, from the formal
sums of singular `n`-simplices of `X` with local coefficients to those of `m`-simplices.  It
replaces the simplex `σ` by `σ ∘ α`, and its coefficient `a`, an element of the fibre over the
vertex `0` of `σ`, by the transport of `a` to the vertex `0` of `σ ∘ α`. -/
def along {m n : ℕ} (α : C(stdSimplex ℝ (Fin (m + 1)), stdSimplex ℝ (Fin (n + 1)))) :
    (Π₀ σ : C(stdSimplex ℝ (Fin (n + 1)), X), L.obj ⟨σ (stdSimplex.vertex 0)⟩) →ₗ[R]
      Π₀ σ : C(stdSimplex ℝ (Fin (m + 1)), X), L.obj ⟨σ (stdSimplex.vertex 0)⟩ :=
  DFinsupp.lsum R fun σ => DFinsupp.lsingle (σ.comp α) ∘ₗ
    transport L σ (stdSimplex.vertex 0) (α (stdSimplex.vertex 0))

open scoped Classical in
/-- The value of the operator along `α` on the simplex `σ` with coefficient `a`. -/
theorem along_single {m n : ℕ}
    (α : C(stdSimplex ℝ (Fin (m + 1)), stdSimplex ℝ (Fin (n + 1))))
    (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) (a : L.obj ⟨σ (stdSimplex.vertex 0)⟩) :
    along L α (DFinsupp.single σ a) = DFinsupp.single (σ.comp α)
      (transport L σ (stdSimplex.vertex 0) (α (stdSimplex.vertex 0)) a) := by
  rw [along, DFinsupp.lsum_single]
  rfl

/-- The operator along the identity is the identity. -/
theorem along_id (n : ℕ) : along L (ContinuousMap.id (stdSimplex ℝ (Fin (n + 1)))) =
    LinearMap.id := by
  classical
  refine DFinsupp.lhom_ext fun σ a => (along_single L _ σ a).trans ?_
  exact congrArg (DFinsupp.single σ)
    (LinearMap.congr_fun (transport_self L σ (stdSimplex.vertex 0)) a)

/-- The operator along `α ∘ β` is the operator along `α` followed by the one along `β`. -/
theorem along_comp {k m n : ℕ}
    (α : C(stdSimplex ℝ (Fin (m + 1)), stdSimplex ℝ (Fin (n + 1))))
    (β : C(stdSimplex ℝ (Fin (k + 1)), stdSimplex ℝ (Fin (m + 1)))) :
    along L (α.comp β) = along L β ∘ₗ along L α := by
  classical
  refine DFinsupp.lhom_ext fun σ a => ?_
  rw [LinearMap.comp_apply, along_single, along_single, along_single, transport_comp,
    transport_transport]
  rfl

end Published2.LocalCoefficients
