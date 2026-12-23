/-
Groups of automorphisms of slices which keep all classes of critical connections or none.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Static

/-!
# Uniform groups of automorphisms

An automorphism of the bundle over a slice may keep the classes of critical connections without
being a gauge transformation.  In a uniform group the elements which keep one class keep all of
them.  These elements are a subgroup.

## Main definitions

* `FurtherProofs.Orbifold.SliceDatum.IsUniformGroup N G`: uniform groups.
* `FurtherProofs.Orbifold.SliceDatum.IsStabilizer N G Z`: the subgroup of the elements which keep
  the classes.
* `FurtherProofs.Orbifold.SliceTerm.IsKeptBy S Z`: automorphisms which keep a slice term.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.IsSymmetryGroup.isUniformGroup`: groups which act freely.
* `FurtherProofs.Orbifold.SliceDatum.IsSymmetryGroup.isStabilizer`,
  `FurtherProofs.Orbifold.SliceDatum.IsUniformGroup.exists_isStabilizer`: the subgroups.
-/

open scoped Manifold Quaternion

noncomputable section

namespace FurtherProofs.Orbifold

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M]

/-- Automorphisms which are gauge transformations. -/
theorem QuaternionBundle.IsTurn.isInner_iff {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
    {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {h : F.IsTurn F U b} :
    h.IsInner ↔ U ∈ F.innerAutomorphisms := by
  refine exists_congr fun v => and_congr_right fun hv => forall_congr' fun x => ?_
  have h0 := ne_zero_of_mem_gaugeGroup hv x
  refine ⟨fun h q => ((U x).symm_apply_eq.1 ((h _).trans ?_)).symm,
    fun h q => (U x).symm_apply_eq.2 ?_⟩
  · simp [mul_assoc, h0]
  · rw [h]
    simp [mul_assoc, h0]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 3} {F : QuaternionBundle T} (S : SliceTerm F)

/-- The automorphisms in `Z` keep the function of the slice term `S`. -/
def SliceTerm.IsKeptBy (Z : Subgroup (M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])) : Prop :=
  ∀ u ∈ Z, ∀ c, ∀ h : F.IsTurn F u c, ∀ A, F.IsConnection A → S.function (h.carry A) = S.function A

/-- Gauge transformations keep the function of a slice term. -/
theorem SliceTerm.isKeptBy_innerAutomorphisms [T2Space M] : S.IsKeptBy F.innerAutomorphisms :=
  fun _ hu _ h A hA => by
    have h1 : h.IsInner := QuaternionBundle.IsTurn.isInner_iff.2 hu
    obtain ⟨v, hv, h2⟩ := h1.isGaugeEquivalent hA
    rw [← h2, S.function_gaugeTransform hA hv]

end

namespace SliceDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] (N : SliceDatum J) (G Z : Subgroup (N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]))

/-- The automorphisms in `G` commute with the term of the slice `N`.  Those which keep the class of
one critical connection keep all these classes, and modulo gauge transformations they are finitely
many. -/
structure IsUniformGroup : Prop where
  le_automorphisms : G ≤ N.bundle.automorphisms
  innerAutomorphisms_le : N.bundle.innerAutomorphisms ≤ G
  keeps {u : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {c : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (h : N.bundle.IsTurn N.bundle u c) : u ∈ G → h.Keeps N.term.toFun
  isGaugeEquivalent_carry {u : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {c A B : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h : N.bundle.IsTurn N.bundle u c) :
    u ∈ G → N.term.IsCritical A → N.term.IsCritical B →
      N.bundle.IsGaugeEquivalent (h.carry A) A → N.bundle.IsGaugeEquivalent (h.carry B) B
  exists_finite : ∃ S : Set (N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), S.Finite ∧ ∀ u ∈ G, ∀ c,
    ∀ h : N.bundle.IsTurn N.bundle u c, ∀ A, N.term.IsCritical A →
      N.bundle.IsGaugeEquivalent (h.carry A) A → ∃ v ∈ S, u * v⁻¹ ∈ N.bundle.innerAutomorphisms

/-- The elements of `G` which keep the classes of critical connections are those of `Z`. -/
structure IsStabilizer : Prop where
  innerAutomorphisms_le : N.bundle.innerAutomorphisms ≤ Z
  le : Z ≤ G
  mem {u : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {c A : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (h : N.bundle.IsTurn N.bundle u c) : u ∈ G → N.term.IsCritical A →
      N.bundle.IsGaugeEquivalent (h.carry A) A → u ∈ Z
  isGaugeEquivalent_carry {u : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {c A : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h : N.bundle.IsTurn N.bundle u c) :
    u ∈ Z → N.term.IsCritical A → N.bundle.IsGaugeEquivalent (h.carry A) A

variable {N G}

/-- **In a group which acts freely** only the gauge transformations keep classes. -/
theorem IsSymmetryGroup.isStabilizer (hG : N.IsSymmetryGroup G) :
    N.IsStabilizer G N.bundle.innerAutomorphisms where
  innerAutomorphisms_le := le_rfl
  le := hG.innerAutomorphisms_le
  mem h hu hA he := QuaternionBundle.IsTurn.isInner_iff.1 ((hG.isFreeSymmetry h hu).isInner hA he)
  isGaugeEquivalent_carry h hu hA :=
    ((QuaternionBundle.IsTurn.isInner_iff (h := h)).2 hu).isGaugeEquivalent hA.1 |>.symm

/-- **Groups which act freely** are uniform. -/
theorem IsSymmetryGroup.isUniformGroup (hG : N.IsSymmetryGroup G) : N.IsUniformGroup G where
  le_automorphisms := hG.le_automorphisms
  innerAutomorphisms_le := hG.innerAutomorphisms_le
  keeps h hu := (hG.isFreeSymmetry h hu).keeps
  isGaugeEquivalent_carry h hu hA hB he :=
    hG.isStabilizer.isGaugeEquivalent_carry h (hG.isStabilizer.mem h hu hA he) hB
  exists_finite := ⟨{1}, Set.finite_singleton 1, fun u hu c h A hA he => ⟨1, rfl, by
    rw [inv_one, mul_one]
    exact hG.isStabilizer.mem h hu hA he⟩⟩

/-- **In a uniform group** the elements which keep the classes are a subgroup. -/
theorem IsUniformGroup.exists_isStabilizer (hG : N.IsUniformGroup G) : ∃ Z, N.IsStabilizer G Z := by
  have h1 {v : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hv : v ∈ N.bundle.innerAutomorphisms) {c}
      (h : N.bundle.IsTurn N.bundle v c) {A} (hA : N.term.IsCritical A) :
      N.bundle.IsGaugeEquivalent (h.carry A) A :=
    ((QuaternionBundle.IsTurn.isInner_iff (h := h)).2 hv).isGaugeEquivalent hA.1 |>.symm
  refine ⟨{
    carrier := {u | u ∈ G ∧ ∀ c, ∀ h : N.bundle.IsTurn N.bundle u c, ∀ A, N.term.IsCritical A →
      N.bundle.IsGaugeEquivalent (h.carry A) A}
    one_mem' := ⟨one_mem _, fun c h A hA => h1 (one_mem _) h hA⟩
    mul_mem' := fun {u v} ⟨hu, hu'⟩ ⟨hv, hv'⟩ => ⟨mul_mem hu hv, fun c h A hA => ?_⟩
    inv_mem' := fun {u} ⟨hu, hu'⟩ => ⟨inv_mem hu, fun c h A hA => ?_⟩ },
    fun v hv => ⟨hG.innerAutomorphisms_le hv, fun c h A hA => h1 hv h hA⟩, fun u hu => hu.1,
    fun h hu hA he => ⟨hu, fun c h' B hB => hG.isGaugeEquivalent_carry h' hu hA hB
      (h'.carry_eq h hA.1 ▸ he)⟩, fun h hu hA => hu.2 _ h _ hA⟩
  · obtain ⟨b, hb⟩ := N.bundle.exists_isTurn (hG.le_automorphisms hu)
    obtain ⟨d, hd⟩ := N.bundle.exists_isTurn (hG.le_automorphisms hv)
    exact (hb.isGaugeEquivalent_carry_carry hd h (one_mem _) (fun x q => by simp) hA.1).trans
      ((hd.isGaugeEquivalent_carry.2 (hu' b hb A hA)).trans (hv' d hd A hA))
  · obtain ⟨b, hb⟩ := N.bundle.exists_isTurn (hG.le_automorphisms hu)
    obtain ⟨d, hd⟩ := N.bundle.exists_isTurn (one_mem N.bundle.automorphisms)
    exact hb.isGaugeEquivalent_carry.1 ((h.isGaugeEquivalent_carry_carry hb hd (one_mem _)
      (fun x q => by simp) hA.1).symm.trans ((h1 (one_mem _) hd hA).trans (hu' b hb A hA).symm))

end SliceDatum

end FurtherProofs.Orbifold
