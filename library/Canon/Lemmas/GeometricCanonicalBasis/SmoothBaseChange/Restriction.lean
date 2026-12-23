/-
Values of restrictions of scalars, and homomorphisms that are surjective on torsion classes.
-/
import Canon.Lemmas.StatementNotions.EtaleCohomology.RestrictScalars

/-!
# Surjectivity on torsion classes

Let `J` be a complex of functors on `k`-algebras that computes étale cohomology. A homomorphism
`f : R → S` is surjective on torsion classes of degree `n` if every cocycle of `J(S)` of degree `n`
that is killed by `N` comes from `J(R)`, up to the differential of an element killed by `N`.

## Main definitions

* `EtaleCohomology.UnitsResolution.valueEquiv`: the values of a restriction of scalars.
* `EtaleCohomology.FlasqueComplex.IsTorsionSurjective`: surjectivity on torsion classes.
-/

universe u v

namespace StatementNotions.EtaleCohomology

variable {k : Type u} [CommRing k] (T : Type u) [CommRing T] [Algebra k T] {R S R' : Type u}
  [CommRing R] [CommRing S] [CommRing R'] [Algebra k R] [Algebra k S] [Algebra k R']

namespace FlasqueComplex

variable (J : FlasqueComplex.{u, v} k) (N n : ℕ)

/-- Every torsion class of degree `n` of the target comes from the source. -/
def IsTorsionSurjective (f : R →ₐ[k] S) : Prop :=
  ∀ y : J.obj n S, N • y = 0 → J.d n S y = 0 →
    ∃ x : J.obj n R, N • x = 0 ∧ J.d n R x = 0 ∧ J.IsTorsionBoundary N n (y - J.map n f x)

variable {J N n}

/-- A map with a section reaches every torsion class of its target. -/
theorem isTorsionSurjective_of_comp_eq_id {f : R →ₐ[k] S} {g : S →ₐ[k] R}
    (h : f.comp g = AlgHom.id k S) : J.IsTorsionSurjective N n f := fun y hNy hy =>
  ⟨J.map n g y, by rw [← map_nsmul, hNy, map_zero], by rw [J.d_map, hy, map_zero], by
    rw [← J.map_comp, h, J.map_id, sub_self]
    exact .zero⟩

/-- If two maps reach every torsion class of their targets, so does their composite. -/
theorem IsTorsionSurjective.comp {f : R →ₐ[k] S} {g : S →ₐ[k] R'}
    (hg : J.IsTorsionSurjective N n g) (hf : J.IsTorsionSurjective N n f) :
    J.IsTorsionSurjective N n (g.comp f) := fun z hNz hz => by
  obtain ⟨y, hNy, hy, h⟩ := hg z hNz hz
  obtain ⟨x, hNx, hx, h'⟩ := hf y hNy hy
  refine ⟨x, hNx, hx, ?_⟩
  have h'' := h.add (h'.map g)
  rwa [map_sub, sub_add_sub_cancel, ← J.map_comp] at h''

/-- If the torsion classes of the source vanish, so do those of the target. -/
theorem IsTorsionSurjective.isTorsionBoundary {f : R →ₐ[k] S} (hf : J.IsTorsionSurjective N n f)
    (h : ∀ x : J.obj n R, N • x = 0 → J.d n R x = 0 → J.IsTorsionBoundary N n x) {y : J.obj n S}
    (hNy : N • y = 0) (hy : J.d n S y = 0) : J.IsTorsionBoundary N n y := by
  obtain ⟨x, hNx, hx, hxy⟩ := hf y hNy hy
  simpa using hxy.add ((h x hNx hx).map f)

end FlasqueComplex

namespace UnitsResolution

variable (J : UnitsResolution.{u, v} k) (R) [Algebra T R] [Algebra T S] [IsScalarTower k T R]
  [IsScalarTower k T S] (n : ℕ)

/-- The values of the restriction of scalars of a resolution of units. -/
noncomputable def valueEquiv : (J.restrictScalars T).obj n R ≃+ J.obj n R :=
  J.restrictScalarsEquiv T R n

variable {J T R n}

/-- The identification with the values of the restriction of scalars commutes with the
differentials. -/
@[simp]
theorem valueEquiv_d (x : (J.restrictScalars T).obj n R) :
    J.valueEquiv T R (n + 1) ((J.restrictScalars T).d n R x) = J.d n R (J.valueEquiv T R n x) :=
  J.restrictScalarsEquiv_d x

/-- The identification with the values of the restriction of scalars is natural. -/
@[simp]
theorem valueEquiv_map (f : R →ₐ[T] S) (x : (J.restrictScalars T).obj n R) :
    J.valueEquiv T S n ((J.restrictScalars T).map n f x) =
      J.map n (f.restrictScalars k) (J.valueEquiv T R n x) :=
  J.restrictScalarsEquiv_map f x

/-- The restriction of scalars keeps the boundaries of torsion classes. -/
theorem isTorsionBoundary_valueEquiv {N : ℕ} {x : (J.restrictScalars T).obj n R}
    (hx : (J.restrictScalars T).IsTorsionBoundary N n x) :
    J.IsTorsionBoundary N n (J.valueEquiv T R n x) :=
  FlasqueComplex.IsTorsionBoundary.restrictScalarsEquiv hx

/-- A map that reaches every torsion class after restriction of scalars does so before it. -/
theorem isTorsionSurjective_restrictScalars {N : ℕ} {f : R →ₐ[T] S}
    (hf : (J.restrictScalars T).IsTorsionSurjective N n f) :
    J.IsTorsionSurjective N n (f.restrictScalars k) := fun y hNy hy => by
  obtain ⟨x, hNx, hx, h⟩ := hf ((J.valueEquiv T S n).symm y) (by rw [← map_nsmul, hNy, map_zero])
    ((J.valueEquiv T S (n + 1)).injective (by simp [hy]))
  refine ⟨J.valueEquiv T R n x, by rw [← map_nsmul, hNx, map_zero],
    by rw [← J.valueEquiv_d, hx, map_zero], ?_⟩
  have h' := J.isTorsionBoundary_valueEquiv h
  rwa [map_sub, J.valueEquiv_map, AddEquiv.apply_symm_apply] at h'

end UnitsResolution

end StatementNotions.EtaleCohomology
