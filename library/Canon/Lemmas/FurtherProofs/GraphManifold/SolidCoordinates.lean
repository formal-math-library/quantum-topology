/-
Changes of the coordinates of a solid torus.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.Code

/-!
# The coordinates of the boundary torus of a solid torus

The coordinates of the boundary torus of a solid torus, the meridian and the core, may be changed by
any invertible integer matrix that keeps the meridian up to its direction.

## Main results

* `GraphManifold.Code.Realises.solid_comp`: the change of coordinates.
* `GraphManifold.Code.Realises.node_solid`: the gluing of a solid torus may be changed accordingly.
-/

open Topology Manifold3 Metric

noncomputable section

universe u

namespace FurtherProofs.GraphManifold

/-- The map of a twist of the solid torus. -/
def solidTwistMap (k : ℤ) : C(closedBall (0 : ℂ) 1 × Circle, closedBall (0 : ℂ) 1 × Circle) where
  toFun p := (⟨p.2 ^ k • (p.1 : ℂ), by
    rw [mem_closedBall_zero_iff, Circle.norm_smul]
    exact mem_closedBall_zero_iff.1 p.1.2⟩, p.2)
  continuous_toFun := (((continuous_snd.zpow k).smul
    (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk continuous_snd

theorem solidTwistMap_neg_apply (k : ℤ) (p : closedBall (0 : ℂ) 1 × Circle) :
    solidTwistMap (-k) (solidTwistMap k p) = p := by
  refine Prod.ext (Subtype.ext ?_) rfl
  change p.2 ^ (-k) • p.2 ^ k • (p.1 : ℂ) = p.1
  rw [zpow_neg, inv_smul_smul]

/-- The twist of the solid torus along a meridian disc. -/
def solidTwist (k : ℤ) : closedBall (0 : ℂ) 1 × Circle ≃ₜ closedBall (0 : ℂ) 1 × Circle where
  toFun := solidTwistMap k
  invFun := solidTwistMap (-k)
  left_inv := solidTwistMap_neg_apply k
  right_inv p := by simpa using solidTwistMap_neg_apply (-k) p
  continuous_toFun := map_continuous _
  continuous_invFun := map_continuous _

/-- The reflection of the solid torus in its meridian discs. -/
def discConj : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 where
  toFun y := ⟨starRingEnd ℂ y, by simpa using mem_closedBall_zero_iff.1 y.2⟩
  invFun y := ⟨starRingEnd ℂ y, by simpa using mem_closedBall_zero_iff.1 y.2⟩
  left_inv y := Subtype.ext (Complex.conj_conj _)
  right_inv y := Subtype.ext (Complex.conj_conj _)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- **The coordinates of a solid torus may be changed** by matrices that keep the meridian. -/
theorem Code.Realises.solid_comp {M : Type u} [TopologicalSpace M] {φ : Circle × Circle → M}
    (h : Code.solid.Realises M φ) {P : Matrix (Fin 2) (Fin 2) ℤ} (hP : P 1 0 = 0)
    (hd : IsUnit P.det) : Code.solid.Realises M (φ ∘ Torus.monomialMap P) := by
  obtain ⟨e, he⟩ := h
  rw [Matrix.det_fin_two, hP, mul_zero, sub_zero, IsUnit.mul_iff, Int.isUnit_iff,
    Int.isUnit_iff] at hd
  have h0 : ∃ d : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1, ∀ z : Circle,
      (d ⟨z, by simp [z.norm_coe]⟩ : ℂ) = (z ^ P 0 0 : Circle) := by
    rcases hd.1 with h | h
    · exact ⟨Homeomorph.refl _, fun z => by simp [h]⟩
    · exact ⟨discConj, fun z => by rw [h, zpow_neg_one, Circle.coe_inv_eq_conj]; rfl⟩
  have h1 : ∃ d : Circle ≃ₜ Circle, ∀ w, d w = w ^ P 1 1 := by
    rcases hd.2 with h | h
    · exact ⟨Homeomorph.refl _, fun z => by simp [h]⟩
    · exact ⟨Homeomorph.inv _, fun z => by simp [h]⟩
  obtain ⟨d₀, h0⟩ := h0
  obtain ⟨d₁, h1⟩ := h1
  refine ⟨((d₀.prodCongr (Homeomorph.refl _)).trans ((solidTwist (P 0 1)).trans
    ((Homeomorph.refl _).prodCongr d₁))).trans e, fun z w => ?_⟩
  refine (he _ _).trans (congrArg e (Prod.ext (Subtype.ext ?_) ?_))
  · change ((z ^ P 0 0 * w ^ P 0 1 : Circle) : ℂ) = w ^ P 0 1 • (d₀ _ : ℂ)
    rw [h0, Circle.smul_def, smul_eq_mul, mul_comm, Circle.coe_mul]
  · change z ^ P 1 0 * w ^ P 1 1 = d₁ w
    rw [hP, zpow_zero, one_mul, h1]

/-- The coordinates of the boundary torus of an attached part may be changed with the gluing. -/
theorem IsAttached.comp_monomialMap {M : Type u} [TopologicalSpace M]
    {j : holedAnnulus 1 × Circle → M} {i : Fin 3} {B B' : Gluing} {L : Set M}
    {g : Circle × Circle → L} (h : IsAttached j i B L g) {P : Matrix (Fin 2) (Fin 2) ℤ}
    (hB : B'.1 = B.1 * P) : IsAttached j i B' L (g ∘ Torus.monomialMap P) where
  isClosed := h.isClosed
  range_inter_eq := h.range_inter_eq
  apply_eq x := by
    rw [hB, Torus.monomialMap_mul]
    exact h.apply_eq _

/-- The gluing of a solid torus matters only through the meridian. -/
theorem Code.Realises.node_solid {A B B' : Gluing} {s : Code} {M : Type u} [TopologicalSpace M]
    {φ : Circle × Circle → M} (h : (Code.node A s B .solid).Realises M φ)
    {P : Matrix (Fin 2) (Fin 2) ℤ} (hP : P 1 0 = 0) (hB : B'.1 = B.1 * P) :
    (Code.node A s B' .solid).Realises M φ := by
  obtain ⟨j, K, L, f, g, hj, hK, hs, hL, ht, h⟩ := h
  have hd : P.det = 1 := by
    have := B'.2
    rw [hB, Matrix.det_mul, B.2] at this
    linarith
  exact ⟨j, K, L, f, _, hj, hK, hs, hL.comp_monomialMap hB, ht.solid_comp hP (by simp [hd]), h⟩

end FurtherProofs.GraphManifold
