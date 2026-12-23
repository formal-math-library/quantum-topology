/-
Models of the symmetric product of dimension zero that are one-point spaces: Whitney disks,
their Maslov index and their multiplicities; the symmetric product `Sym^0(S)` is one of them.
-/
import Canon.HeegaardFloer.Holomorphic.LinkComplex
import Mathlib.Tactic
import Mathlib.Topology.Separation.Lemmas

/-!
# Holomorphic disks in a one-point model of the zero-fold symmetric product

A Heegaard diagram of genus zero has no circles, and its symmetric product is the zero-fold one,
a one-point space.  Let `X` be any one-point space with charts in `ℂ^0` and `q` the map from the
set of the empty tuples of points of a surface `S` to `X`.  Then everything about Whitney disks
in `X` is explicit: each of the two tori is the whole space; there is one generator; there is
one disk, the constant one, it is a Whitney disk, and its class is the only class; it has Maslov
index zero and no other, and multiplicity zero at every point of the surface and no other; and
every family of endomorphisms of the tangent spaces is a smooth path of almost complex
structures.  The symmetric product `Sym^0(S)` of a Riemann surface is such a space, with its
quotient map.

These facts are those of `Canon.Lemmas.HeegaardFloer.GenusZero`, which has them for the model
`ℂ^0`, for every one-point model.

## Main results

* `HeegaardFloer.PointModel.hasClassMaslovIndex_iff`: a class has Maslov index `μ` exactly when
  `μ = 0`.
* `HeegaardFloer.PointModel.hasClassMultiplicity_iff`: a class has multiplicity `n` at a point
  exactly when `n = 0`.
* `HeegaardFloer.PointModel.isAlmostComplexPath`: every family of endomorphisms is a smooth path
  of almost complex structures.
* `HeegaardFloer.PointModel.instSubsingletonSymmetricProductSpaceZero`: the symmetric product
  `Sym^0(S)` has one point.
* `HeegaardFloer.PointModel.nonempty_unique_torus_inter`: with no curves, the complex of
  `Sym^0(S)` has one generator.
-/

open scoped Manifold ContDiff

namespace HeegaardFloer

namespace PointModel

variable {S : Type*} {X : Type*} [Subsingleton X] (q : (Fin 0 → S) → X)

/-- With no curves, each of the two tori is the whole one-point space. -/
theorem torus_model (a : Fin 0 → Set S) : torus.model q a = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro x
  exact ⟨fun k => k.elim0, fun k => k.elim0, Subsingleton.elim _ _⟩

/-- There is exactly one generator. -/
theorem nonempty_unique_generator (a b : Fin 0 → Set S) :
    Nonempty (Unique ↥(torus.model q a ∩ torus.model q b)) := by
  refine ⟨⟨⟨⟨q fun k => k.elim0, ?_⟩⟩, fun x => Subtype.ext (Subsingleton.elim _ _)⟩⟩
  rw [torus_model, torus_model]
  exact ⟨trivial, trivial⟩

variable [TopologicalSpace X]

/-- The constant disk. -/
noncomputable def disk : C(Metric.closedBall (0 : ℂ) 1, X) :=
  ContinuousMap.const _ (q fun k => k.elim0)

/-- There is only one disk in a one-point space. -/
theorem disk_eq (u : C(Metric.closedBall (0 : ℂ) 1, X)) : u = disk q :=
  ContinuousMap.ext fun _ => Subsingleton.elim _ _

/-- The constant disk is a Whitney disk between any two points. -/
theorem isWhitneyDisk_disk (a b : Fin 0 → Set S) (x y : X) :
    IsWhitneyDisk (torus.model q a) (torus.model q b) x y (disk q) := by
  rw [torus_model, torus_model]
  exact ⟨fun _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _,
    fun _ _ _ => Set.mem_univ _, fun _ _ _ => Set.mem_univ _⟩

/-- There is only one class of Whitney disks. -/
theorem whitneyClass_eq (a b : Fin 0 → Set S) (x y : X)
    (φ ψ : WhitneyClass (torus.model q a) (torus.model q b) x y) : φ = ψ := by
  induction φ using Quot.ind with
  | _ u =>
    induction ψ using Quot.ind with
    | _ v => exact congrArg _ (Subtype.ext ((disk_eq q u.1).trans (disk_eq q v.1).symm))

variable [TopologicalSpace S] [ChartedSpace ℂ S] [ChartedSpace (Fin 0 → ℂ) X]

omit [Subsingleton X] in
/-- Along a boundary arc, the angle of rotation of the tangent spaces of a torus of dimension
zero does not change. -/
theorem boundaryAngle_eq {c : Fin 0 → Set S} {u : C(Metric.closedBall (0 : ℂ) 1, X)}
    {Ψ : ℂ → (Fin 0 → ℂ) →L[ℂ] (Fin 0 → ℂ)} {t₀ t₁ : ℝ} {ϑ : ℝ → ℝ} (ht : t₀ ≤ t₁)
    (h : IsBoundaryAngle q c u Ψ t₀ t₁ ϑ) : ϑ t₁ = ϑ t₀ := by
  obtain ⟨hcont, P, τ, D, hD⟩ := h
  have hval : ∀ t ∈ Set.Icc t₀ t₁, ϑ t ∈ Set.range (fun n : ℤ => (n : ℝ) * (2 * Real.pi)) := by
    intro t ht
    obtain ⟨-, -, hdet, -, hsq⟩ := hD t ht
    rw [Matrix.det_fin_zero] at hdet
    rw [hdet] at hsq
    have h1 : Complex.exp (ϑ t * Complex.I) = 1 := by simpa using hsq.symm
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
    refine ⟨n, ?_⟩
    have h2 := congrArg Complex.im hn
    simp at h2
    linarith
  have hpre : IsPreconnected (ϑ '' Set.Icc t₀ t₁) := isPreconnected_Icc.image _ hcont
  have hsub' : ϑ '' Set.Icc t₀ t₁ ⊆ Set.range (fun n : ℤ => (n : ℝ) * (2 * Real.pi)) := by
    rintro _ ⟨t, ht, rfl⟩
    exact hval t ht
  have hsub : (ϑ '' Set.Icc t₀ t₁).Subsingleton :=
    Set.Countable.isTotallyDisconnected ((Set.countable_range _).mono hsub') _ subset_rfl hpre
  exact hsub ⟨t₁, Set.right_mem_Icc.mpr ht, rfl⟩ ⟨t₀, Set.left_mem_Icc.mpr ht, rfl⟩

/-- In a one-point model of the symmetric product of dimension zero every disk has Maslov index
zero, and no other Maslov index. -/
theorem hasMaslovIndex_iff (a b : Fin 0 → Set S) (x y : X)
    (u : C(Metric.closedBall (0 : ℂ) 1, X)) (μ : ℤ) :
    HasMaslovIndex q a b x y u μ ↔ μ = 0 := by
  constructor
  · rintro ⟨Ψ, ϑα, ϑβ, Θx, Θy, -, hα, hβ, hx, hy, h⟩
    have h1 := boundaryAngle_eq q (by linarith [Real.pi_pos]) hα
    have h2 := boundaryAngle_eq q (by linarith [Real.pi_pos]) hβ
    obtain ⟨px, tax, tbx, -, -, rfl⟩ := hx
    obtain ⟨py, tay, tby, -, -, rfl⟩ := hy
    rw [h1, h2] at h
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_self, add_zero, mul_zero] at h
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    exact_mod_cast (mul_eq_zero.mp h).resolve_left hpi
  · rintro rfl
    refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, 0, 0, ?_, ?_, ?_, ?_, ?_, by simp⟩
    · intro z₀ _
      refine ⟨⟨0, ContinuousLinearMap.ext fun v => Subsingleton.elim (α := Fin 0 → ℂ) _ _⟩, ?_⟩
      exact (continuous_of_const fun z z' => ContinuousLinearMap.ext fun v =>
        Subsingleton.elim (α := Fin 0 → ℂ) _ _).continuousWithinAt
    · refine ⟨continuousOn_const, fun _ k => k.elim0, fun _ k => k.elim0, fun _ => 1,
        fun t _ => ⟨Subsingleton.elim _ _, fun k => k.elim0, ?_, one_ne_zero, by simp⟩⟩
      rw [Matrix.det_fin_zero]
    · refine ⟨continuousOn_const, fun _ k => k.elim0, fun _ k => k.elim0, fun _ => 1,
        fun t _ => ⟨Subsingleton.elim _ _, fun k => k.elim0, ?_, one_ne_zero, by simp⟩⟩
      rw [Matrix.det_fin_zero]
    · exact ⟨fun k => k.elim0, fun k => k.elim0, fun k => k.elim0, Subsingleton.elim _ _,
        fun k => k.elim0, by simp⟩
    · exact ⟨fun k => k.elim0, fun k => k.elim0, fun k => k.elim0, Subsingleton.elim _ _,
        fun k => k.elim0, by simp⟩

omit [Subsingleton X] [ChartedSpace (Fin 0 → ℂ) X] in
/-- In a model of the symmetric product of dimension zero the divisor of a point of the surface
is empty, so every disk has multiplicity zero there, and no other multiplicity. -/
theorem hasMultiplicity_iff (p : S) (u : C(Metric.closedBall (0 : ℂ) 1, X)) (n : ℤ) :
    HasMultiplicity q p u n ↔ n = 0 := by
  constructor
  · rintro ⟨Z, ε, hZ, hcross, rfl⟩
    have hempty : Z = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z₀ hz₀
      have hmem : z₀ ∈ Metric.closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff]
        exact (hcross z₀ hz₀).1.le
      obtain ⟨-, -, k, -⟩ := (hZ z₀ hmem).mpr hz₀
      exact k.elim0
    rw [hempty, Finset.sum_empty]
  · rintro rfl
    refine ⟨∅, fun _ => 0, fun z _ => ?_, by simp, by simp⟩
    simp only [Finset.notMem_empty, iff_false, not_exists, not_and]
    exact fun _ _ k => k.elim0

variable (a b : Fin 0 → Set S)

/-- Every class of Whitney disks has Maslov index zero, and no other Maslov index. -/
theorem hasClassMaslovIndex_iff {x y : X}
    (φ : WhitneyClass (torus.model q a) (torus.model q b) x y) (μ : ℤ) :
    HasClassMaslovIndex q a b φ μ ↔ μ = 0 := by
  constructor
  · rintro ⟨u, h, -, hμ⟩
    exact (hasMaslovIndex_iff q a b x y u μ).mp hμ
  · rintro rfl
    induction φ using Quot.ind with
    | _ uh => exact ⟨uh.1, uh.2, rfl, (hasMaslovIndex_iff q a b x y uh.1 0).mpr rfl⟩

omit [Subsingleton X] [ChartedSpace (Fin 0 → ℂ) X] in
/-- Every class of Whitney disks has multiplicity zero at every point of the surface, and no
other multiplicity. -/
theorem hasClassMultiplicity_iff {x y : X} (p : S)
    (φ : WhitneyClass (torus.model q a) (torus.model q b) x y) (n : ℤ) :
    HasClassMultiplicity q a b p φ n ↔ n = 0 := by
  constructor
  · rintro ⟨u, h, -, hn⟩
    exact (hasMultiplicity_iff q p u n).mp hn
  · rintro rfl
    induction φ using Quot.ind with
    | _ uh => exact ⟨uh.1, uh.2, rfl, (hasMultiplicity_iff q p uh.1 0).mpr rfl⟩

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- On a one-point space with charts in `ℂ^0` every family of endomorphisms of the tangent
spaces is a smooth path of almost complex structures: the tangent spaces are zero. -/
theorem isAlmostComplexPath [IsManifold 𝓘(ℝ, Fin 0 → ℂ) ∞ X]
    (J : ℝ → ∀ x : X,
      TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x) :
    IsAlmostComplexPath 𝓘(ℝ, Fin 0 → ℂ) J := by
  have : Subsingleton (TangentBundle 𝓘(ℝ, Fin 0 → ℂ) X) :=
    ⟨fun v w => by
      obtain ⟨p, v⟩ := v
      obtain ⟨p', w⟩ := w
      obtain rfl : p = p' := Subsingleton.elim _ _
      exact congrArg _ (Subsingleton.elim (α := Fin 0 → ℂ) v w)⟩
  exact ⟨fun s _ p v => Subsingleton.elim (α := Fin 0 → ℂ) _ _, contMDiffOn_of_subsingleton⟩

end PointModel

end HeegaardFloer

/-- The zero-fold symmetric product has one point, the empty unordered tuple. -/
instance HeegaardFloer.PointModel.instSubsingletonSymmetricProductSpaceZero {S : Type*}
    [TopologicalSpace S] : Subsingleton (SymmetricProductSpace S 0) :=
  inferInstanceAs (Subsingleton (Sym S 0))

/-- With no curves, the complex of the symmetric product `Sym^0(S)` has exactly one generator,
the empty unordered tuple. -/
theorem HeegaardFloer.PointModel.nonempty_unique_torus_inter {S : Type*} [TopologicalSpace S]
    (a b : Fin 0 → Set S) : Nonempty (Unique ↥(HeegaardFloer.torus a ∩ HeegaardFloer.torus b)) :=
  HeegaardFloer.PointModel.nonempty_unique_generator SymmetricProductSpace.mk a b
