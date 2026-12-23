/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.FockRosly.Datum
import Canon.Bridge.Proofs.FockRosly.Limits
import Canon.Lemmas.Lie.ReductiveForm
import Canon.Lemmas.LinearAlgebraicGroup.ReductiveLie

/-!
# Weight representations are classified by their classical limits

The weight representations of the `h`-adic quantum group of a connected reductive group `G` are the
deformations of the rational representations of `G`: each has a classical limit, every rational
representation of finite dimension is one, and isomorphic limits come from isomorphic weight
representations.

## Main results

* `QuantumGroup.HadicWeightRep.IsGroupData.exists_classicalLimit`: limits exist.
* `QuantumGroup.HadicWeightRep.IsGroupData.exists_deformation`: rational representations are limits.
* `QuantumGroup.HadicWeightRep.nonempty_iso_iff_classicalLimit`: isomorphisms.
-/

noncomputable section

open PowerSeries CategoryTheory LinearAlgebraicGroup Bridge.FockRosly
open Canon.SerreAlgebra (genE genF genH)

namespace QuantumGroup.HadicWeightRep

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : Type} [Fintype n] [DecidableEq n] {G T : Subgroup (GL n ℂ)} {ι : Type}
  [Fintype ι] [DecidableEq ι] {B : LinearMap.BilinForm ℂ (Module.Dual ℂ (lieSubalgebra G T))}
  {α : ι → Module.Dual ℂ (lieSubalgebra G T)} {e f : ι → lieAlgebra G}

/-- The data of the quantum group of a group come from a root datum. -/
theorem IsGroupData.exists_isGroupMatch (h : IsGroupData G T B α e f) :
    ∃ (κ : LinearMap.BilinForm ℂ (lieAlgebra G)) (D : Canon.CartanDatum ι)
      (R : Canon.RootDatum D (characterLattice G T))
      (B₀ : characterLattice G T →ₗ[ℤ] characterLattice G T →ₗ[ℤ] ℂ)
      (Ψ : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra G),
      Bridge.FormalRep.IsGroupMatch G T κ R B₀ (characterLattice G T).subtype Ψ ∧
        (∀ i, (R.root i : Module.Dual ℂ (lieSubalgebra G T)) = α i) ∧
        (∀ i, Ψ (genE ℂ (Matrix.of D.a) i) = e i ∧ Ψ (genF ℂ (Matrix.of D.a) i) = f i) ∧
        ∀ i (μ : characterLattice G T), 2 * B (α i) μ.1 = B (α i) (α i) * (R.coroot i μ : ℂ) := by
  obtain ⟨hG, -, hT, hef, hB⟩ := h
  obtain ⟨κ, hs, hn, hi⟩ := LieAlgebra.exists_nondegenerate_invariantForm hG.radical_eq_center
  obtain ⟨-, -, D, R, B₀, Ψ, h, hroot, hgen, -⟩ := exists_setup hG hT hn hs hi hef.1 hef
  refine ⟨κ, D, R, B₀, Ψ, h, hroot, hgen, fun i μ => ?_⟩
  rw [hB i ⟨_, h.genH_mem i⟩ ?_ μ.1]
  · exact congrArg _ (h.apply_genH i μ)
  · rw [← (hgen i).1, ← (hgen i).2, ← LieHom.map_lie,
      (Canon.SerreAlgebra.isSerreFamily_gen (k := ℂ) (A := Matrix.of D.a)).lie_E_F_self i]

variable [IsCartanForm B α] [Fact (∀ i, α i ∈ characterLattice G T)]

/-- **Every weight representation has a classical limit.** -/
theorem IsGroupData.exists_classicalLimit (h : IsGroupData G T B α e f)
    (W : HadicWeightRep (characterLattice G T) B α) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (R : Representation ℂ G V)
      (π : W.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V), W.IsClassicalLimit G T e f R π := by
  obtain ⟨κ, D, R, B₀, Ψ, h', hroot, hgen, hB⟩ := h.exists_isGroupMatch
  obtain ⟨V, i, j, R, π, -, hR⟩ :=
    exists_isClassicalLimit h' hroot hB hgen h.1 h.2.1 h.2.2.1 h.2.2.2.1 W
  exact ⟨V, i, j, R, π, hR⟩

/-- **Every rational representation of the group is a classical limit.** -/
theorem IsGroupData.exists_deformation (h : IsGroupData G T B α e f) {V : Type} [AddCommGroup V]
    [Module ℂ V] [Module.Finite ℂ V] {R : Representation ℂ G V} (hR : IsRational G R) :
    ∃ (W : HadicWeightRep (characterLattice G T) B α)
      (π : W.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V), W.IsClassicalLimit G T e f R π := by
  obtain ⟨κ, D, S, B₀, Ψ, h', hroot, hgen, hB⟩ := h.exists_isGroupMatch
  exact exists_isClassicalLimit_of_isRational h' hroot hB hgen h.1 h.2.1 h.2.2.1 h.2.2.2.1 R hR

variable {W W' : HadicWeightRep (characterLattice G T) B α} {V V' : Type} [AddCommGroup V]
  [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] {R : Representation ℂ G V}
  {R' : Representation ℂ G V'} {π : W.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V}
  {π' : W'.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V'}

/-- **Weight representations are isomorphic exactly when their classical limits are.** -/
theorem nonempty_iso_iff_classicalLimit (h : W.IsClassicalLimit G T e f R π)
    (h' : W'.IsClassicalLimit G T e f R' π') :
    Nonempty (W ≅ W') ↔ ∃ Φ : V ≃ₗ[ℂ] V', ∀ g v, Φ (R g v) = R' g (Φ v) := by
  obtain ⟨κ, D, S, B₀, Ψ, hm, hroot, hgen, hB⟩ := h.1.exists_isGroupMatch
  constructor
  · rintro ⟨φ⟩
    obtain ⟨a, ha⟩ := exists_descend h.2.1 h.2.2.1 (π'.comp φ.hom.hom)
    obtain ⟨b, hb⟩ := exists_descend h'.2.1 h'.2.2.1 (π.comp φ.inv.hom)
    have hR : ∀ g v, a (R g v) = R' g (a v) := fun g v => by
      obtain ⟨w, rfl⟩ := h.2.1 v
      obtain ⟨w', hw'⟩ := h.2.1 (R g (π w))
      rw [← hw', ha, ha]
      exact (classicalLimit_hom_equivariant hm hgen h.1.1 h.1.2.1 h h' φ.hom g w w' hw'.symm).symm
    refine ⟨.ofLinearMap a b (LinearMap.ext fun v => ?_) (LinearMap.ext fun v => ?_), hR⟩
    · obtain ⟨w, rfl⟩ := h'.2.1 v
      rw [LinearMap.comp_apply, hb, LinearMap.comp_apply, ha]
      exact congrArg π' (LinearMap.congr_fun (congrArg Hom.hom φ.inv_hom_id) w)
    · obtain ⟨w, rfl⟩ := h.2.1 v
      rw [LinearMap.comp_apply, ha, LinearMap.comp_apply, hb]
      exact congrArg π (LinearMap.congr_fun (congrArg Hom.hom φ.hom_inv_id) w)
  · rintro ⟨Φ, hΦ⟩
    obtain ⟨a, ha⟩ := exists_hom_of_intertwining hm hroot hB h.1.1 h h' Φ.toLinearMap
      fun g => LinearMap.ext (hΦ g)
    obtain ⟨b, hb⟩ := exists_hom_of_intertwining hm hroot hB h.1.1 h' h Φ.symm.toLinearMap
      fun g => LinearMap.ext fun v => Φ.injective (by simp [hΦ])
    have := bijective_of_inverse_mod_X a.hom b.hom
      (fun v => by
        obtain ⟨w, hw⟩ := h.2.2.1 (b.hom (a.hom v) - v) (by simp [hb, ha])
        exact ⟨w, by rw [← hw, add_sub_cancel]⟩)
      fun v => by
        obtain ⟨w, hw⟩ := h'.2.2.1 (a.hom (b.hom v) - v) (by simp [hb, ha])
        exact ⟨w, by rw [← hw, add_sub_cancel]⟩
    exact ⟨isoOfLinearEquiv (.ofBijective a.hom this) a.comm_H a.comm_E a.comm_F⟩

end QuantumGroup.HadicWeightRep
