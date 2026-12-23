/-
The operators of surfaces and of a point on instanton homology are given by integrals.
-/
import Canon.Lemmas.InstantonFloer.Admissible.OperatorLaws
import Canon.Lemmas.InstantonFloer.Closed.Proofs.FrameExists
import Canon.Lemmas.FurtherNotions.InstantonFloer.TrajectorySigns

/-!
# The cap product with the classes of surfaces and of a point

On the instanton homology of a closed connected three-manifold the operators `μ(R)` of a surface
and `μ(y)` of a point are given by the integrals of their classes over the moduli spaces of
trajectories: the integrals exist, and their matrix takes cycles to cycles and boundaries to
boundaries.

## Main results

* `InstantonFloer.Admissible.OrientationData.exists_integrals_mu`: **surfaces**.
* `InstantonFloer.Admissible.OrientationData.exists_integrals_muPoint`: **points**.
-/

open scoped Manifold ContDiff
open Module InstantonWeb

noncomputable section

namespace InstantonFloer.Admissible

/-- The operator of a matrix, on finitely many generators. -/
private theorem operatorOfMatrix_apply_apply {R α : Type*} [CommRing R] [Finite α] (n : α → α → R)
    (z : α →₀ R) (y : α) : operatorOfMatrix n z y = z.sum fun x c => c * n x y := by
  have := Fintype.ofFinite α
  rw [operatorOfMatrix, Finsupp.linearCombination_apply, Finsupp.sum_apply]
  refine Finsupp.sum_congr fun x _ => ?_
  rw [Finsupp.smul_apply, smul_eq_mul, finsum_eq_sum_of_fintype, Finsupp.finsetSum_apply]
  classical
  simp [Finsupp.single_apply]

/-- The operator that a chain map induces, on the classes of cycles. -/
private theorem inducedEndomorphism_mk {V : Type*} [AddCommGroup V] [Module ℂ V] {D T : V →ₗ[ℂ] V}
    (h : D ∘ₗ T = T ∘ₗ D) (z : LinearMap.ker D) :
    ∃ hz : T z ∈ LinearMap.ker D, inducedEndomorphism D T (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨T z, hz⟩ := by
  have hT : ∀ z ∈ LinearMap.ker D, T z ∈ LinearMap.ker D := fun z hz =>
    (LinearMap.congr_fun h z).trans ((congrArg T hz).trans (map_zero T))
  have h' : ∃ hT : ∀ z ∈ LinearMap.ker D, T z ∈ LinearMap.ker D,
      boundariesIn D ≤ (boundariesIn D).comap (T.restrict hT) := by
    refine ⟨hT, ?_⟩
    rintro ⟨_, hz⟩ ⟨v, rfl⟩
    exact ⟨T v, LinearMap.congr_fun h v⟩
  refine ⟨hT z z.2, ?_⟩
  rw [inducedEndomorphism, dif_pos h']
  rfl

namespace OrientationData

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {w : Set M} {a : FloerData o w}
  (d : OrientationData a)

/-- The operator of a class whose integrals exist. -/
private theorem exists_integrals {k : ℕ}
    {V : a.CriticalClass → FrameOneForm a.atlas → (Fin k → FrameOneForm a.atlas) → ℝ → Prop}
    (hV : ∀ x y, ∃! r, d.IsClassIntegral x y (V x) r)
    (h : d.differential ∘ₗ d.capOperator V = d.capOperator V ∘ₗ d.differential) :
    ∃ n : a.CriticalClass → a.CriticalClass → ℝ,
      (∀ x y r, d.IsClassIntegral x y (V x) r ↔ r = n x y) ∧
      ∀ z : LinearMap.ker d.differential, ∃ z' : LinearMap.ker d.differential,
        (∀ y, z'.1 y = z.1.sum fun x c => c * n x y) ∧
        d.inducedMap (d.capOperator V) (Submodule.Quotient.mk z) = Submodule.Quotient.mk z' := by
  have := a.finite_criticalClass
  choose n hn hn' using hV
  refine ⟨n, fun x y r => ⟨fun hr => hn' x y r hr, fun hr => hr ▸ hn x y⟩, fun z => ?_⟩
  obtain ⟨hz, hz'⟩ := inducedEndomorphism_mk h z
  refine ⟨_, fun y => ?_, hz'⟩
  refine (operatorOfMatrix_apply_apply _ _ _).trans (Finsupp.sum_congr fun x _ => ?_)
  have h1 : ∃ r, d.IsClassIntegral x y (V x) r := ⟨_, hn x y⟩
  rw [dif_pos h1, hn' x y _ h1.choose_spec]

variable [T2Space M] [CompactSpace M]

/-- **The operator of a surface is the cap product with its class.**  Let `n x y` be the integral of
the class `μ(R)` over the moduli space of trajectories of index two from `x` to `y`, which exists and
is unique.  The operator takes the class of the cycle `∑ x, z x • x` to the class of the cycle
`∑ y, (∑ x, z x * n x y) • y`. -/
theorem exists_integrals_mu (R : FibreSurface (𝓡 3) M) :
    ∃ n : a.CriticalClass → a.CriticalClass → ℝ,
      (∀ x y r, d.IsClassIntegral x y (IsSurfaceClassValue a.metric (d.rep x).bundle o R) r ↔
        r = n x y) ∧
      ∀ z : LinearMap.ker d.differential, ∃ z' : LinearMap.ker d.differential,
        (∀ y, z'.1 y = z.1.sum fun x c => c * n x y) ∧
        d.mu R (Submodule.Quotient.mk z) = Submodule.Quotient.mk z' :=
  have e := Closed.nonempty_orientedFrame_of_compactSpace o
  d.exists_integrals (fun x y => d.existsUnique_surfaceIntegral e x y R) (d.comp_surfaceOperator e R)

/-- **The operator of a point is the cap product with its class.**  Let `n x y` be the integral of
the class `μ(point)` over the moduli space of trajectories of index four from `x` to `y`, which
exists and is unique.  The operator takes the class of the cycle `∑ x, z x • x` to the class of the
cycle `∑ y, (∑ x, z x * n x y) • y`. -/
theorem exists_integrals_muPoint :
    ∃ n : a.CriticalClass → a.CriticalClass → ℝ,
      (∀ x y r, d.IsClassIntegral x y (IsPointClassValue a.metric (d.rep x).bundle o) r ↔
        r = n x y) ∧
      ∀ z : LinearMap.ker d.differential, ∃ z' : LinearMap.ker d.differential,
        (∀ y, z'.1 y = z.1.sum fun x c => c * n x y) ∧
        d.muPoint (Submodule.Quotient.mk z) = Submodule.Quotient.mk z' :=
  have e := Closed.nonempty_orientedFrame_of_compactSpace o
  d.exists_integrals (fun x y => d.existsUnique_pointIntegral e x y) (d.comp_pointOperator e)

end OrientationData

end InstantonFloer.Admissible

end
