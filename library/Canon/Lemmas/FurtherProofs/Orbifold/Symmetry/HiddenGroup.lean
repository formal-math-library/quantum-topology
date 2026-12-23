/-
The group of all automorphisms over an orbifold with ends which move no limits.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Hidden

/-!
# The group of hidden automorphisms

Let the automorphisms in the groups `Z` keep the classes of critical connections over the slices of
an orbifold with ends.  The automorphisms of the whole bundle which are in `Z` far out are a group.
Modulo the gauge transformations it is a group of hidden automorphisms.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.HiddenGroup W Z`: the group.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.conj_mem_innerAutomorphisms`: conjugations with gauge
  transformations are a normal subgroup of the automorphisms.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.areHidden_one`: the trivial group.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_areHidden`: **hidden automorphisms**.
-/

open scoped Manifold Quaternion
open Set
open FurtherProofs.InstantonKnot (formMap formMap_one_apply)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M]

section

variable {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T} {U V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- **Conjugations with gauge transformations** are a normal subgroup. -/
theorem conj_mem_innerAutomorphisms (hU : U ∈ F.automorphisms) (hV : V ∈ F.innerAutomorphisms) :
    U * V * U⁻¹ ∈ F.innerAutomorphisms := by
  obtain ⟨v, hv, hV⟩ := hV
  obtain ⟨b, hb⟩ := inv_mem hU
  obtain ⟨c, hc⟩ := hU
  have h0 (x : M) : U x (v x) ≠ 0 := by simp [ne_zero_of_mem_gaugeGroup hv x]
  refine ⟨fun x => U x (v x), ⟨MetricBundle.isSmooth_iff.2 fun x =>
    hb.isSmoothAt_comp (x := x) trivial (hv.1.isSmoothAt x), fun x => ?_⟩, fun x q => ?_⟩
  · exact ((U x).norm_map _).trans (hv.2 x)
  · refine (eq_mul_inv_iff_mul_eq₀ (h0 x)).2 ?_
    show U x (V x ((U x).symm q)) * U x (v x) = _
    rw [← hc.map_mul, hV, inv_mul_cancel_right₀ (ne_zero_of_mem_gaugeGroup hv x), hc.map_mul,
      LinearIsometryEquiv.apply_symm_apply]

end

variable {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- The identity of a bundle is an automorphism. -/
theorem isTurn_one : F.IsTurn F 1 0 := by
  have h1 := isBundleMap_of_mem_gaugeGroup (F := F) (one_mem _) (U := 1)
    fun x q => by simp [LinearIsometryEquiv.symm_apply_eq]
  rw [gaugeTransform_one] at h1
  exact ⟨h1, 0, fun x => norm_zero.le⟩

/-- The identity keeps all terms. -/
theorem keeps_one (τ : (M → FormSpace) → M → FormSpace) : (isTurn_one (F := F)).Keeps τ :=
  fun A _ x => by
    have h1 (a : FormSpace) :
        formMap 1 ((.refl ℝ ℍ[ℝ] : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) a = a :=
      PiLp.ext fun i => formMap_one_apply _ _ i
    have h2 : (isTurn_one (F := F)).carry A = A := funext fun x => by
      rw [IsTurn.carry_apply]
      exact (add_zero _).trans (h1 _)
    rw [h2]
    exact (h1 _).symm

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  (W : F.Ends N ε) (Z : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]))

namespace Ends

/-- The trivial group. -/
theorem areHidden_one : W.AreHidden Z fun _ : Unit => isTurn_one (F := F) where
  mem_staticSymmetries _ := one_mem _
  exists_carries _ k := by
    rw [map_one]
    obtain ⟨c, h⟩ := (N k).bundle.exists_isTurn (one_mem _)
    exact ⟨c, h, SliceDatum.carries_self (IsTurn.isInner_iff.2 (one_mem _))⟩
  exists_mul _ _ := ⟨1, one_mem _, fun x q => by simp⟩
  eq_one _ := rfl

instance : (F.innerAutomorphisms.subgroupOf (W.symmetries Z)).Normal :=
  ⟨fun _ hV U => conj_mem_innerAutomorphisms U.2.1 hV⟩

/-- The automorphisms whose slices far out are in the groups `Z`, modulo the gauge transformations
of the whole bundle. -/
def HiddenGroup : Type _ := ↥(W.symmetries Z) ⧸ F.innerAutomorphisms.subgroupOf (W.symmetries Z)

instance : Group (W.HiddenGroup Z) := inferInstanceAs (Group (_ ⧸ _))

omit [J.Boundaryless] in
theorem natCard_hiddenGroup :
    Nat.card (W.HiddenGroup Z) = F.innerAutomorphisms.relIndex (W.symmetries Z) := rfl

variable {W Z}

/-- Up to gauge transformations the automorphisms do not depend on the time far out. -/
theorem exists_div_mem (hZ : ∀ k, (N k).bundle.innerAutomorphisms ≤ Z k)
    {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hU : U ∈ W.symmetries Z) :
    ∃ V ∈ W.staticSymmetries Z, V / U ∈ F.innerAutomorphisms := by
  obtain ⟨v, hv, V, hV, hUV⟩ := exists_mem_staticSymmetries hZ hU
  refine ⟨V, hV, _, inv_mem_gaugeGroup hv, fun x q => ?_⟩
  have h1 := hUV x ((U x).symm q)
  rw [LinearIsometryEquiv.apply_symm_apply] at h1
  refine Eq.trans ?_ (congrArg (fun p => (v x)⁻¹ * p * ((v x)⁻¹)⁻¹) h1.symm)
  show V x ((U x).symm q) = _
  simp [mul_assoc, ne_zero_of_mem_gaugeGroup hv x]

/-- **Hidden automorphisms**, one for each element of the group. -/
theorem exists_areHidden {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
    (hG : ∀ k, G k ≤ (N k).bundle.automorphisms) (hZ : ∀ k, (N k).IsStabilizer (G k) (Z k)) :
    ∃ (U : W.HiddenGroup Z → M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (b : W.HiddenGroup Z → M → FormSpace)
      (h : ∀ g, F.IsTurn F (U g) (b g)), W.AreHidden Z h := by
  choose V hV hVU using fun g : W.HiddenGroup Z =>
    exists_div_mem (fun k => (hZ k).innerAutomorphisms_le) (Quotient.out g).2
  choose b h using fun g => exists_isTurn (hV g)
  have h1 (g : W.HiddenGroup Z) : (QuotientGroup.mk ⟨V g, (hV g).1⟩ : W.HiddenGroup Z) = g :=
    ((QuotientGroup.eq_iff_div_mem (y := Quotient.out g)).2 (hVU g)).trans (QuotientGroup.out_eq' g)
  refine ⟨V, b, h, hV, fun g k => ?_, fun g g' => ?_, fun {g} ⟨v, hv, hg⟩ => ?_⟩
  · have h2 := sliceHom_mem (hV g) k
    obtain ⟨c, h'⟩ := (N k).bundle.exists_isTurn (hG k ((hZ k).le h2))
    exact ⟨c, h', SliceDatum.carries_self_of_isGaugeEquivalent fun A =>
      (hZ k).isGaugeEquivalent_carry h' h2⟩
  · have h2 : (QuotientGroup.mk (⟨V g, (hV g).1⟩ * ⟨V g', (hV g').1⟩) : W.HiddenGroup Z) =
        QuotientGroup.mk ⟨V (g * g'), (hV (g * g')).1⟩ :=
      (congrArg₂ (· * ·) (h1 g) (h1 g')).trans (h1 (g * g')).symm
    obtain ⟨v, hv, h3⟩ := QuotientGroup.eq_iff_div_mem.1 h2
    refine ⟨v, hv, fun x q => (Eq.trans ?_ (h3 x (V (g * g') x q)))⟩
    show V g x (V g' x q) = V g x (V g' x ((V (g * g') x).symm (V (g * g') x q)))
    rw [LinearIsometryEquiv.symm_apply_apply]
  · rw [← h1 g]
    refine (QuotientGroup.eq_one_iff _).2 ⟨v, hv, fun x q => ?_⟩
    have h0 := ne_zero_of_mem_gaugeGroup hv x
    refine (V g x).eq_symm_apply.1 ?_
    rw [hg]
    simp [mul_assoc, h0]

end Ends

end FurtherProofs.Orbifold.QuaternionBundle
