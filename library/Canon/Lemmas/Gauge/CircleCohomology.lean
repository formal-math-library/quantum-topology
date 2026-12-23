/-
Bases of the cohomology of the trivial connection on the circle.
-/
import Canon.Lemmas.Gauge.TorusCohomology
import Canon.Lemmas.Gauge.Stabilizer

/-!
# Bases of the cohomology of the trivial connection on the circle

For a group `G` and the trivial connection on the circle `Manifold.FlatTorus 1`, the cohomology
of the covariant derivative complex is the span of the Lie algebra in the degrees zero and one
and vanishes above.  This file gives the bases: if `u` is a basis of the span of the Lie algebra
and `a` an invertible matrix, the classes of the constant functions `∑ i, a i j • u i` are a
basis in degree zero, and the classes of the forms `(∑ i, a i j • u i) dt` are a basis in degree
one.

## Main definitions

* `Gauge.constClass G I M`: the cohomology class of degree zero, for the trivial connection, of
  the constant function with a given value in the span of the Lie algebra.
* `Gauge.constClassEquiv G I M`: on a connected manifold, the linear isomorphism from the span
  of the Lie algebra to the cohomology of degree zero of the trivial connection.

## Main results

* `Gauge.exists_basis_span_lieAlgebra`: the vectors `∑ i, a i j • u i` are a basis of the span of
  the Lie algebra.
* `Gauge.exists_basis_twistedCohomology_zero_circle`,
  `Gauge.exists_basis_twistedCohomology_one_circle`: the bases of the cohomology of the circle.
* `Gauge.subsingleton_twistedCohomology_circle`: the cohomology of the circle vanishes above the
  degree one.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

open Manifold

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} {r : ℕ}

/-- If the family `u` is linearly independent and spans the span of the Lie algebra, and `a` is
an invertible matrix, the vectors `∑ i, a i j • u i` are a basis of the span of the Lie
algebra. -/
theorem exists_basis_span_lieAlgebra {u : Fin r → 𝔸} (hli : LinearIndependent ℝ u)
    (hspan : Submodule.span ℝ (Set.range u) = Submodule.span ℝ (lieAlgebra G))
    (a : Matrix (Fin r) (Fin r) ℝ) (ha : a.det ≠ 0) :
    ∃ w : Module.Basis (Fin r) ℝ (Submodule.span ℝ (lieAlgebra G)),
      ∀ j, (w j : 𝔸) = ∑ i, a i j • u i := by
  set b : Module.Basis (Fin r) ℝ (Submodule.span ℝ (lieAlgebra G)) :=
    (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hspan) with hb
  have hbu : ∀ i, (b i : 𝔸) = u i := fun i => by
    rw [hb, Module.Basis.map_apply]
    exact congrArg Subtype.val (Module.Basis.span_apply hli i)
  have hdet : IsUnit (LinearMap.toMatrix b b (Matrix.toLin b b a)).det := by
    rw [LinearMap.toMatrix_toLin]
    exact isUnit_iff_ne_zero.mpr ha
  refine ⟨b.map (LinearEquiv.ofIsUnitDet hdet), fun j => ?_⟩
  rw [Module.Basis.map_apply, LinearEquiv.ofIsUnitDet_apply, Matrix.toLin_self,
    Submodule.coe_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Submodule.coe_smul, hbu]

section Zero

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (G)

/-- The constant function with value `X` in the span of the Lie algebra, a closed form of degree
zero of the covariant derivative complex of the trivial connection, as a linear map of `X`. -/
def constClosedForm : Submodule.span ℝ (lieAlgebra G) →ₗ[ℝ]
    LinearMap.ker ((Connection.trivial I M G).covariantExtDerivLinear 0) where
  toFun X := ⟨⟨fun x : M => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x)
      (Fin 0) (X : 𝔸), Manifold.isSmoothForm_constOfIsEmpty_const (X : 𝔸), fun _ _ => X.2⟩, by
    rw [LinearMap.mem_ker]
    change (Connection.trivial I M G).covariantExtDeriv _ = 0
    rw [Connection.covariantExtDeriv_trivial, Manifold.extDeriv_constOfIsEmpty_const]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The cohomology class of degree zero, for the trivial connection, of the constant function
with value `X` in the span of the Lie algebra, as a linear map of `X`. -/
def constClass : Submodule.span ℝ (lieAlgebra G) →ₗ[ℝ]
    (Connection.trivial I M G).twistedCohomology 0 :=
  (Submodule.mkQ _).comp (constClosedForm G I M)

/-- On a nonempty manifold a constant function is zero in the cohomology of degree zero only if
its value is zero. -/
theorem constClass_injective [Nonempty M] : Function.Injective (constClass G I M) := by
  obtain ⟨x₀⟩ : Nonempty M := inferInstance
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro X hX
  have h1 : constClosedForm G I M X ∈ ((Connection.trivial I M G).coboundaries 0).comap
      ((lieAlgebraForms I M G 0).subtype ∘ₗ
        (LinearMap.ker ((Connection.trivial I M G).covariantExtDerivLinear 0)).subtype) :=
    (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp hX)
  have h0 : (constClosedForm G I M X).1.1 = 0 := (Submodule.mem_bot ℝ).mp h1
  exact (Submodule.mem_bot ℝ).mpr (Subtype.ext
    (congrArg (fun η : (x : M) → TangentSpace I x [⋀^Fin 0]→L[ℝ] 𝔸 => η x₀ ![]) h0))

/-- On a connected manifold every closed function of the covariant derivative complex of the
trivial connection is constant. -/
theorem constClass_surjective [ConnectedSpace M] : Function.Surjective (constClass G I M) := by
  obtain ⟨x₀⟩ : Nonempty M := inferInstance
  intro c
  obtain ⟨η, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  have hclosed : Manifold.extDeriv I η.1.1 = 0 := by
    have h := LinearMap.mem_ker.mp η.2
    change (Connection.trivial I M G).covariantExtDeriv η.1.1 = 0 at h
    rwa [Connection.covariantExtDeriv_trivial] at h
  refine ⟨⟨η.1.1 x₀ ![], η.1.2.2 x₀ ![]⟩, ?_⟩
  change (Submodule.Quotient.mk _ : (Connection.trivial I M G).twistedCohomology 0) = _
  congr 1
  refine Subtype.ext (Subtype.ext (Eq.trans ?_ (Manifold.eq_constOfIsEmpty η.1.1).symm))
  funext x
  exact congrArg (ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0))
    (Manifold.eq_of_extDeriv_eq_zero η.1.2.1 hclosed x₀ x)

/-- On a connected manifold, the cohomology of degree zero of the trivial connection is the span
of the Lie algebra: `X` is sent to the class of the constant function with value `X`. -/
def constClassEquiv [ConnectedSpace M] : Submodule.span ℝ (lieAlgebra G) ≃ₗ[ℝ]
    (Connection.trivial I M G).twistedCohomology 0 :=
  LinearEquiv.ofBijective (constClass G I M)
    ⟨constClass_injective G I M, constClass_surjective G I M⟩

end Zero

/-- **The cohomology of degree zero of the trivial connection on the circle.**  If `u` is a basis
of the span of the Lie algebra and `a` an invertible matrix, the classes of the constant
functions `∑ i, a i j • u i` are a basis of the cohomology of degree zero. -/
theorem exists_basis_twistedCohomology_zero_circle {u : Fin r → 𝔸} (hli : LinearIndependent ℝ u)
    (hspan : Submodule.span ℝ (Set.range u) = Submodule.span ℝ (lieAlgebra G))
    (a : Matrix (Fin r) (Fin r) ℝ) (ha : a.det ≠ 0) :
    ∃ h : Module.Basis (Fin r) ℝ
        ((Connection.trivial (𝓡 1) (FlatTorus 1) G).twistedCohomology 0),
      ∀ j, ∃ η : LinearMap.ker
          ((Connection.trivial (𝓡 1) (FlatTorus 1) G).covariantExtDerivLinear 0),
        (Submodule.Quotient.mk η :
            (Connection.trivial (𝓡 1) (FlatTorus 1) G).twistedCohomology 0) = h j ∧
          ∀ x, η.1.1 x 0 = ∑ i, a i j • u i := by
  have : ConnectedSpace (FlatTorus 1) := inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 1)))
  obtain ⟨w, hw⟩ := exists_basis_span_lieAlgebra hli hspan a ha
  refine ⟨w.map (constClassEquiv G (𝓡 1) (FlatTorus 1)), fun j =>
    ⟨constClosedForm G (𝓡 1) (FlatTorus 1) (w j), ?_, fun _ => hw j⟩⟩
  rw [Module.Basis.map_apply]
  rfl

/-- **The cohomology of degree one of the trivial connection on the circle.**  If `u` is a basis
of the span of the Lie algebra and `b` an invertible matrix, the classes of the forms
`(∑ i, b i j • u i) dt` are a basis of the cohomology of degree one. -/
theorem exists_basis_twistedCohomology_one_circle [FiniteDimensional ℝ 𝔸] {u : Fin r → 𝔸}
    (hli : LinearIndependent ℝ u)
    (hspan : Submodule.span ℝ (Set.range u) = Submodule.span ℝ (lieAlgebra G))
    (b : Matrix (Fin r) (Fin r) ℝ) (hb : b.det ≠ 0) :
    ∃ h : Module.Basis (Fin r) ℝ
        ((Connection.trivial (𝓡 1) (FlatTorus 1) G).twistedCohomology 1),
      ∀ j, ∃ η : LinearMap.ker
          ((Connection.trivial (𝓡 1) (FlatTorus 1) G).covariantExtDerivLinear 1),
        (Submodule.Quotient.mk η :
            (Connection.trivial (𝓡 1) (FlatTorus 1) G).twistedCohomology 1) = h j ∧
          η.1.1 = FlatTorus.constForm (fun _ : Fin 1 => ∑ i, b i j • u i) := by
  obtain ⟨w, hw⟩ := exists_basis_span_lieAlgebra hli hspan b hb
  refine ⟨w.map ((LinearEquiv.funUnique (Fin 1) ℝ
      (Submodule.span ℝ (lieAlgebra G))).symm.trans (torusClassEquiv 1 G)), fun j =>
    ⟨torusConstForm 1 G fun _ => w j, ?_, ?_⟩⟩
  · rw [Module.Basis.map_apply]
    rfl
  · change FlatTorus.constForm (fun _ : Fin 1 => (w j : 𝔸)) = _
    rw [hw j]

/-- The cohomology of the circle vanishes in the degrees above one. -/
theorem subsingleton_twistedCohomology_circle (A : Connection (𝓡 1) (FlatTorus 1) G) (q : ℕ) :
    Subsingleton (A.twistedCohomology (q + 2)) := by
  have hk : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) < q + 2 := by
    rw [finrank_euclideanSpace_fin]
    omega
  have hs : Subsingleton (LinearMap.ker (A.covariantExtDerivLinear (q + 2))) :=
    ⟨fun η η' => Subtype.ext (Subtype.ext ((Manifold.eq_zero_of_finrank_lt hk η.1.1).trans
      (Manifold.eq_zero_of_finrank_lt hk η'.1.1).symm))⟩
  exact (Submodule.Quotient.mk_surjective _).subsingleton

end Gauge

end
