/-
Automorphisms of bundles over orbifolds with ends which do not depend on the time.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Composites
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Orbits
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.StaticEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.StaticTurns

/-!
# Static automorphisms

A group of automorphisms of a bundle over an orbifold with ends may be given by groups of
automorphisms of the slices.  Up to gauge transformations its members do not depend on the time on
the ends.  So their slices at all late times are in the groups of the slices.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.staticSymmetries W G`: the static automorphisms.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.sliceHom W k`: slices of automorphisms.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.keeps_of_conj`: automorphisms which differ by a
  gauge transformation.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_mem_staticSymmetries`: **static
  automorphisms** up to gauge transformations.
-/

open scoped Manifold Quaternion
open Set
open FurtherProofs.InstantonKnot (formMap_one_apply)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M]

section

variable {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T} {U V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- Automorphisms over compact orbifolds move the reference connection by a bounded one-form. -/
theorem exists_isTurn [CompactSpace M] (hU : U ∈ F.automorphisms) : ∃ b, F.IsTurn F U b := by
  obtain ⟨b, hb⟩ := hU
  have h1 : F.forms.IsSmooth b :=
    MetricBundle.isSmooth_iff.2 fun x => hb.isSmoothAt_shift (mem_univ x)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn h1.continuous_norm.continuousOn
  exact ⟨b, hb, C, fun x => (norm_norm (b x)).symm.trans_le (hC x trivial)⟩

/-- Equivariant maps of one-forms which commute with an automorphism commute with those which differ
from it by a gauge transformation. -/
theorem IsTurn.keeps_of_conj [T2Space M] {b c : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (h : F.IsTurn F U b) (h' : F.IsTurn F V c) {v : M → ℍ[ℝ]} (hv : v ∈ F.gaugeGroup)
    (hUV : ∀ x q, U x q = v x * V x q * (v x)⁻¹)
    {τ : (M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (hτ : ∀ A, F.IsConnection A → ∀ x i, τ (F.gaugeTransform v A) x i = (v x)⁻¹ * τ A x i * v x)
    (hV : h'.Keeps τ) : h.Keeps τ := fun A hA x => by
  rw [← h.carry_gaugeTransform h' hv hUV hA, hV _ (hA.gaugeTransform hv)]
  refine PiLp.ext fun i => ?_
  rw [formMap_one_apply, formMap_one_apply, hτ A hA]
  refine (U x).injective ((hUV x _).trans ?_)
  simp [mul_assoc, ne_zero_of_mem_gaugeGroup hv x]

end

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}

namespace Ends

variable (W : F.Ends N ε) (G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]))

/-- The automorphisms with slices in `G` which do not depend on the time after the time one. -/
def staticSymmetries : Subgroup (M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) where
  carrier := {V | V ∈ W.symmetries G ∧ ∀ k s t y, 1 ≤ ε k * s → 1 ≤ ε k * t →
    V ((W.endAt k).map (s, y)) = V ((W.endAt k).map (t, y))}
  one_mem' := ⟨one_mem _, fun _ _ _ _ _ _ => rfl⟩
  mul_mem' := fun ⟨hU, h⟩ ⟨hV, h'⟩ => ⟨mul_mem hU hV, fun k s t y hs ht =>
    congrArg₂ (· * ·) (h k s t y hs ht) (h' k s t y hs ht)⟩
  inv_mem' := fun ⟨hU, h⟩ => ⟨inv_mem hU, fun k s t y hs ht => congrArg (·⁻¹) (h k s t y hs ht)⟩

/-- The slices of automorphisms on the end `k` at the time one. -/
def sliceHom (k : κ) : (M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) →* ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) :=
  MonoidHom.pi fun y => Pi.evalMonoidHom _ ((W.endAt k).map (ε k, y))

variable {W G} {U V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- Static automorphisms move the reference connection by a bounded one-form. -/
theorem exists_isTurn (hV : V ∈ W.staticSymmetries G) : ∃ b, F.IsTurn F V b := by
  obtain ⟨b, hb⟩ := hV.1.1
  exact ⟨b, W.isTurn hb (R := 1) fun k y =>
    ⟨_, fun t ht => hV.2 k t (ε k) y ht.le (W.sign_mul_self k).ge⟩⟩

omit [J.Boundaryless] in
/-- The slices of static automorphisms. -/
theorem sliceHom_mem (hV : V ∈ W.staticSymmetries G) (k : κ) : W.sliceHom k V ∈ G k := by
  obtain ⟨R, hR⟩ := hV.1.2
  have h1 : ε k * (ε k * (max R 0 + 1)) = max R 0 + 1 := by
    rw [← mul_assoc, W.sign_mul_self, one_mul]
  convert hR k (ε k * (max R 0 + 1)) (by linarith [le_max_left R 0]) using 1
  exact funext fun y => hV.2 k _ _ y (W.sign_mul_self k).ge (by linarith [le_max_right R 0])

omit [J.Boundaryless] in
/-- Far out static automorphisms are given by their slices. -/
theorem apply_eq_sliceHom (hV : V ∈ W.staticSymmetries G) {k : κ} {p : ℝ × (N k).Slice}
    (hp : 1 < ε k * p.1) : V ((W.endAt k).map p) = W.sliceHom k V p.2 :=
  hV.2 k p.1 (ε k) p.2 hp.le (W.sign_mul_self k).ge

/-- **The automorphisms are static on the ends**, up to gauge transformations. -/
theorem exists_mem_staticSymmetries (hG : ∀ k, (N k).bundle.innerAutomorphisms ≤ G k)
    (hU : U ∈ W.symmetries G) : ∃ v ∈ F.gaugeGroup, ∃ V ∈ W.staticSymmetries G,
      ∀ x q, U x q = v x * V x q * (v x)⁻¹ := by
  obtain ⟨v, hv, V, hV, hUV, hs⟩ := W.exists_static hU.1
  obtain ⟨K, -, hK⟩ := F.exists_mem_innerAutomorphisms hv
  have h1 : U = K * V := funext fun x => LinearIsometryEquiv.ext fun q =>
    (hUV x q).trans (hK x _).symm
  obtain ⟨R, hR⟩ := hU.2
  refine ⟨v, hv, V, ⟨⟨hV, max R 0, fun k t ht => ?_⟩,
    fun k s t y hs' ht => hs k s t y (by linarith) (by linarith)⟩, hUV⟩
  have h2 : (fun y => K ((W.endAt k).map (t, y))) ∈ (N k).bundle.innerAutomorphisms :=
    ⟨_, (W.toEnd k).slice_mem_gaugeGroup hv ((le_max_right R 0).trans_lt ht), fun y => hK _⟩
  rw [← inv_mul_cancel_left K V, ← h1]
  exact mul_mem (inv_mem (hG k h2)) (hR k t ((le_max_left R 0).trans_lt ht))

end Ends

end FurtherProofs.Orbifold.QuaternionBundle
