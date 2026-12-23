/-
The symmetric product of dimension zero: Whitney disks, their Maslov index, their multiplicities
and their moduli spaces.
-/
import Canon.HeegaardFloer.Holomorphic.LinkComplex
import Mathlib.Tactic
import Mathlib.Topology.Separation.Lemmas

/-!
# Holomorphic disks in the symmetric product of dimension zero

A pointed Heegaard diagram of genus zero with one basepoint has no circles, and its symmetric
product is the zero-fold one: the one-point space `ℂ^0`.  There everything about Whitney disks
is explicit.  There is one disk, the constant one; it is a Whitney disk between the only two
points; its class is the only class; it has Maslov index zero and no other, multiplicity zero at
every point of the surface and no other; it is holomorphic for every family of endomorphisms,
and it is alone in its unparametrised moduli space.

These facts are those of the tests of `Canon.HeegaardFloer.Holomorphic.LinkComplex`, collected
here without reference to that file.

## Main results

* `HeegaardFloer.GenusZero.hasClassMaslovIndex_iff`: a class has Maslov index `μ` exactly when
  `μ = 0`.
* `HeegaardFloer.GenusZero.hasClassMultiplicity_iff`: a class has multiplicity `n` at a point
  exactly when `n = 0`.
* `HeegaardFloer.GenusZero.ncard_unparametrizedModuli`: the unparametrised moduli space of the
  only class has one element.
-/

open scoped Manifold ContDiff

namespace HeegaardFloer

namespace GenusZero

variable {S : Type*}

/-- The zero-fold symmetric product of a surface `S`: the one-point space `ℂ^0`, with the only
map from the set of the empty tuples of points of `S`. -/
def q₀ (S : Type*) : (Fin 0 → S) → (Fin 0 → ℂ) := fun _ => 0

/-- With no curves, each of the two tori is the whole one-point symmetric product. -/
theorem torus_q₀ (a : Fin 0 → Set S) : torus.model (q₀ S) a = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro x
  exact ⟨fun k => k.elim0, fun k => k.elim0, Subsingleton.elim _ _⟩

/-- There is exactly one generator. -/
theorem nonempty_unique_generator (a b : Fin 0 → Set S) :
    Nonempty (Unique ↥(torus.model (q₀ S) a ∩ torus.model (q₀ S) b)) := by
  refine ⟨⟨⟨⟨0, ?_⟩⟩, fun x => Subtype.ext (Subsingleton.elim _ _)⟩⟩
  rw [torus_q₀, torus_q₀]
  exact ⟨trivial, trivial⟩

/-- The constant disk. -/
noncomputable def disk₀ : C(Metric.closedBall (0 : ℂ) 1, Fin 0 → ℂ) := ContinuousMap.const _ 0

/-- There is only one disk in the one-point space. -/
theorem disk_eq (u : C(Metric.closedBall (0 : ℂ) 1, Fin 0 → ℂ)) : u = disk₀ :=
  ContinuousMap.ext fun _ => Subsingleton.elim _ _

/-- The constant disk is a Whitney disk between any two points. -/
theorem isWhitneyDisk_disk₀ (a b : Fin 0 → Set S) (x y : Fin 0 → ℂ) :
    IsWhitneyDisk (torus.model (q₀ S) a) (torus.model (q₀ S) b) x y disk₀ := by
  rw [torus_q₀, torus_q₀]
  exact ⟨fun _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _,
    fun _ _ _ => Set.mem_univ _, fun _ _ _ => Set.mem_univ _⟩

/-- There is only one class of Whitney disks. -/
theorem whitneyClass_eq (a b : Fin 0 → Set S) (x y : Fin 0 → ℂ)
    (φ ψ : WhitneyClass (torus.model (q₀ S) a) (torus.model (q₀ S) b) x y) : φ = ψ := by
  induction φ using Quot.ind with
  | _ u =>
    induction ψ using Quot.ind with
    | _ v => exact congrArg _ (Subtype.ext ((disk_eq u.1).trans (disk_eq v.1).symm))

/-- The classes of Whitney disks between two points form a one-point set. -/
theorem nonempty_unique_whitneyClass (a b : Fin 0 → Set S) (x y : Fin 0 → ℂ) :
    Nonempty (Unique (WhitneyClass (torus.model (q₀ S) a) (torus.model (q₀ S) b) x y)) :=
  ⟨⟨⟨Quot.mk _ ⟨disk₀, isWhitneyDisk_disk₀ a b x y⟩⟩, fun _ => whitneyClass_eq a b x y _ _⟩⟩

variable [TopologicalSpace S] [ChartedSpace ℂ S]

/-- Along a boundary arc, the angle of rotation of the tangent spaces of a torus of dimension
zero does not change. -/
theorem boundaryAngle_eq {c : Fin 0 → Set S} {u : C(Metric.closedBall (0 : ℂ) 1, Fin 0 → ℂ)}
    {Ψ : ℂ → (Fin 0 → ℂ) →L[ℂ] (Fin 0 → ℂ)} {t₀ t₁ : ℝ} {ϑ : ℝ → ℝ} (ht : t₀ ≤ t₁)
    (h : IsBoundaryAngle (q₀ S) c u Ψ t₀ t₁ ϑ) : ϑ t₁ = ϑ t₀ := by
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

/-- In the symmetric product of dimension zero every disk has Maslov index zero, and no other
Maslov index. -/
theorem hasMaslovIndex_iff (a b : Fin 0 → Set S) (x y : Fin 0 → ℂ)
    (u : C(Metric.closedBall (0 : ℂ) 1, Fin 0 → ℂ)) (μ : ℤ) :
    HasMaslovIndex (q₀ S) a b x y u μ ↔ μ = 0 := by
  constructor
  · rintro ⟨Ψ, ϑα, ϑβ, Θx, Θy, -, hα, hβ, hx, hy, h⟩
    have h1 := boundaryAngle_eq (by linarith [Real.pi_pos]) hα
    have h2 := boundaryAngle_eq (by linarith [Real.pi_pos]) hβ
    obtain ⟨px, tax, tbx, -, -, rfl⟩ := hx
    obtain ⟨py, tay, tby, -, -, rfl⟩ := hy
    rw [h1, h2] at h
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_self, add_zero, mul_zero] at h
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    exact_mod_cast (mul_eq_zero.mp h).resolve_left hpi
  · rintro rfl
    refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, 0, 0, ?_, ?_, ?_, ?_, ?_, by simp⟩
    · intro z₀ _
      exact ⟨⟨0, Subsingleton.elim _ _⟩, continuousWithinAt_const⟩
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

/-- In the symmetric product of dimension zero the divisor of a point of the surface is empty,
so every disk has multiplicity zero there, and no other multiplicity. -/
theorem hasMultiplicity_iff (p : S) (u : C(Metric.closedBall (0 : ℂ) 1, Fin 0 → ℂ)) (n : ℤ) :
    HasMultiplicity (q₀ S) p u n ↔ n = 0 := by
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
theorem hasClassMaslovIndex_iff {x y : Fin 0 → ℂ}
    (φ : WhitneyClass (torus.model (q₀ S) a) (torus.model (q₀ S) b) x y) (μ : ℤ) :
    HasClassMaslovIndex (q₀ S) a b φ μ ↔ μ = 0 := by
  constructor
  · rintro ⟨u, h, -, hμ⟩
    exact (hasMaslovIndex_iff a b x y u μ).mp hμ
  · rintro rfl
    induction φ using Quot.ind with
    | _ uh => exact ⟨uh.1, uh.2, rfl, (hasMaslovIndex_iff a b x y uh.1 0).mpr rfl⟩

/-- Every class of Whitney disks has multiplicity zero at every point of the surface, and no
other multiplicity. -/
theorem hasClassMultiplicity_iff {x y : Fin 0 → ℂ} (p : S)
    (φ : WhitneyClass (torus.model (q₀ S) a) (torus.model (q₀ S) b) x y) (n : ℤ) :
    HasClassMultiplicity (q₀ S) a b p φ n ↔ n = 0 := by
  constructor
  · rintro ⟨u, h, -, hn⟩
    exact (hasMultiplicity_iff p u n).mp hn
  · rintro rfl
    induction φ using Quot.ind with
    | _ uh => exact ⟨uh.1, uh.2, rfl, (hasMultiplicity_iff p uh.1 0).mpr rfl⟩

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- On the one-point space every family of endomorphisms of the tangent spaces is a smooth path
of almost complex structures: the tangent spaces are zero. -/
theorem isAlmostComplexPath_point
    (J : ℝ → ∀ x : Fin 0 → ℂ,
      TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x) :
    IsAlmostComplexPath 𝓘(ℝ, Fin 0 → ℂ) J := by
  have h : J = fun _ _ => (0 : (Fin 0 → ℂ) →L[ℝ] (Fin 0 → ℂ)) := by
    funext s p
    exact ContinuousLinearMap.ext fun v => Subsingleton.elim (α := Fin 0 → ℂ) _ _
  rw [h]
  refine ⟨fun s _ p v => Subsingleton.elim (α := Fin 0 → ℂ) _ _, ContMDiff.contMDiffOn fun a => ?_⟩
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 0 → ℂ).tangent) 𝓘(ℝ, Fin 0 → ℂ) ∞
      (fun a : ℝ × TangentBundle 𝓘(ℝ, Fin 0 → ℂ) (Fin 0 → ℂ) => a.2.proj) :=
    (Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, Fin 0 → ℂ))).comp contMDiff_snd
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨h1.contMDiffAt, ?_⟩
  simp only [trivializationAt_model_space_apply]
  exact contMDiffAt_const

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- The unparametrised moduli space of the only class has one point, the orbit of the constant
disk, whatever the family of endomorphisms of the tangent spaces. -/
theorem ncard_unparametrizedModuli (x y : Fin 0 → ℂ)
    (J : ℝ → ∀ x : Fin 0 → ℂ,
      TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x)
    (φ : WhitneyClass (torus.model (q₀ S) a) (torus.model (q₀ S) b) x y) :
    (unparametrizedModuli 𝓘(ℝ, Fin 0 → ℂ) J (torus.model (q₀ S) a) (torus.model (q₀ S) b) x y
      φ).ncard = 1 := by
  have h : unparametrizedModuli 𝓘(ℝ, Fin 0 → ℂ) J (torus.model (q₀ S) a)
      (torus.model (q₀ S) b) x y φ = {{v | IsTranslate disk₀ v}} := by
    ext O
    constructor
    · rintro ⟨u, -, rfl⟩
      rw [disk_eq u]
      rfl
    · rintro rfl
      refine ⟨disk₀, ⟨isAlmostComplexPath_point J, isWhitneyDisk_disk₀ a b x y,
        whitneyClass_eq a b x y _ _, ?_, ?_⟩, rfl⟩
      · have : diskExtension disk₀ = fun _ => (0 : Fin 0 → ℂ) :=
          funext fun _ => Subsingleton.elim _ _
        rw [this]
        exact contMDiffOn_const
      · intro z _
        exact Subsingleton.elim (α := Fin 0 → ℂ) _ _
  rw [h, Set.ncard_singleton]

end GenusZero

end HeegaardFloer
