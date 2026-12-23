/-
The Gordon–Litherland form of a spanning surface that need not be connected.
-/
import Canon.Lemmas.GordonLitherland.HomologyForm
import Canon.Lemmas.FurtherTheorems.GordonLitherland.Proofs.LoopBasis
import Canon.Lemmas.FurtherTheorems.GordonLitherland.WindingSpanning
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# The Gordon–Litherland form of a spanning surface

The transfer linking numbers of the loops of a spanning surface, connected or not, are additive in
either loop, so they are the values of one bilinear form on the first homology.

## Main results

* `FurtherTheorems.GordonLitherland.exists_isGordonLitherlandForm`,
  `FurtherTheorems.GordonLitherland.isGordonLitherlandForm_unique`.
* `FurtherTheorems.GordonLitherland.isTransferMatrix_toMatrix`: its matrix.
-/

open scoped Manifold ContDiff
open Set Knot Knot.GordonLitherland AlgebraicTopology SingularHomology
open Knot.IsGordonLitherlandForm (curveClass)

noncomputable section

namespace FurtherTheorems.GordonLitherland

variable {n : ℕ} {L : Link (𝓡 3) E3 n} {F : Set E3}

local instance : Fact ((0 : ℝ) < 4 * Real.pi) := ⟨by positivity⟩

/-- Two smooth closed curves of a spanning surface have a transfer linking number. -/
theorem exists_isTransferLinkingNumber_circleMap (hF : L.IsSpanningSurface F) {a b : C(Circle, F)}
    (ha : ContDiff ℝ ∞ fun t : ℝ => (a (Circle.exp t) : E3))
    (hb : ContDiff ℝ ∞ fun t : ℝ => (b (Circle.exp t) : E3)) :
    ∃ m, IsTransferLinkingNumber F (fun t => (a (Circle.exp t) : E3))
      (fun t => (b (Circle.exp t) : E3)) m :=
  exists_isTransferLinkingNumber hF.1 hF.2.2.1 hF.2.2.2 ha (isLoopIn_circleMap ha).periodic
    (fun _ => (a _).2) hb (isLoopIn_circleMap hb).periodic fun _ => (b _).2

/-- The transfer linking numbers are additive in the second loop. -/
theorem exists_hom_right (hF : L.IsSpanningSurface F) {a : C(Circle, F)}
    (ha : ContDiff ℝ ∞ fun t : ℝ => (a (Circle.exp t) : E3)) :
    ∃ W : integralH1 F →ₗ[ℤ] ℤ, ∀ (b : C(Circle, F)) (m : ℤ),
      ContDiff ℝ ∞ (fun t : ℝ => (b (Circle.exp t) : E3)) →
      IsTransferLinkingNumber F (fun t => (a (Circle.exp t) : E3))
        (fun t => (b (Circle.exp t) : E3)) m → W (curveClass b) = m := by
  obtain ⟨Φ, hΦ, h⟩ :=
    exists_continuousOn_transfer_left hF.2.2.1 hF.2.2.2 hF.1 (isLoopIn_circleMap ha)
  obtain ⟨W, hW⟩ :=
    exists_windingHom (⟨F.domRestrict Φ, hΦ.domRestrict⟩ : C(F, AddCircle (4 * Real.pi)))
  refine ⟨W, fun b m hb hm => ?_⟩
  have h1 := (hW b).symm.trans (h _ m (isLoopIn_circleMap hb) hm)
  rw [mul_comm] at h1
  exact_mod_cast mul_left_cancel₀ (by positivity) h1

/-- The transfer linking numbers are additive in the first loop. -/
theorem exists_hom_left (hF : L.IsSpanningSurface F) {b : C(Circle, F)}
    (hb : ContDiff ℝ ∞ fun t : ℝ => (b (Circle.exp t) : E3)) :
    ∃ W : integralH1 F →ₗ[ℤ] ℤ, ∀ (a : C(Circle, F)) (m : ℤ),
      ContDiff ℝ ∞ (fun t : ℝ => (a (Circle.exp t) : E3)) →
      IsTransferLinkingNumber F (fun t => (a (Circle.exp t) : E3))
        (fun t => (b (Circle.exp t) : E3)) m → W (curveClass a) = 2 * m := by
  obtain ⟨Φ, hΦ, h⟩ :=
    exists_continuousOn_transfer_right hF.2.2.1 hF.2.2.2 hF.1 (isLoopIn_circleMap hb)
  obtain ⟨W, hW⟩ :=
    exists_windingHom (⟨F.domRestrict Φ, hΦ.domRestrict⟩ : C(F, AddCircle (4 * Real.pi)))
  refine ⟨W, fun a m ha hm => ?_⟩
  have h1 := (hW a).symm.trans (h _ m (isLoopIn_circleMap ha) hm)
  have h2 : (4 * Real.pi) * (W (curveClass a) : ℝ) = (4 * Real.pi) * (2 * m : ℤ) := by
    push_cast
    linarith
  exact_mod_cast mul_left_cancel₀ (by positivity) h2

/-- **The Gordon–Litherland form exists** on the first homology of every spanning surface. -/
theorem exists_isGordonLitherlandForm (hF : L.IsSpanningSurface F) :
    ∃ G, IsGordonLitherlandForm F G := by
  obtain ⟨r, v, a, ha, -, hv⟩ := exists_loop_basis hF
  choose M hM using fun i j => exists_isTransferLinkingNumber_circleMap hF (ha i) (ha j)
  refine ⟨Matrix.toBilin v (Matrix.of M), ⟨n, L, hF⟩, fun b c hb hc => ?_⟩
  obtain ⟨k, hk⟩ := exists_isTransferLinkingNumber_circleMap hF hb hc
  convert hk
  obtain ⟨W, hW⟩ := exists_hom_right hF hb
  choose U hU using fun j => exists_hom_left hF (ha j)
  choose N hN using fun j => exists_isTransferLinkingNumber_circleMap hF hb (ha j)
  have h1 : ∀ j, N j = ∑ i, v.repr (curveClass b) i * M i j := fun j => by
    have h := hU j b _ hb (hN j)
    rw [← v.sum_repr (curveClass b)] at h
    simp only [map_sum, map_smul, hv, hU j _ _ (ha _) (hM _ j), smul_eq_mul] at h
    have h' : 2 * N j = 2 * ∑ i, v.repr (curveClass b) i * M i j := by
      rw [← h, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    linarith
  rw [← hW c k hc hk, Matrix.toBilin_apply]
  conv_rhs => rw [← v.sum_repr (curveClass c)]
  simp only [map_sum, map_smul, hv, hW _ _ (ha _) (hN _), smul_eq_mul, h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Matrix.of_apply]; ring

/-- A spanning surface has at most one Gordon–Litherland form. -/
theorem isGordonLitherlandForm_unique (hF : L.IsSpanningSurface F)
    {G G' : LinearMap.BilinForm ℤ (integralH1 F)} (hG : IsGordonLitherlandForm F G)
    (hG' : IsGordonLitherlandForm F G') : G' = G := by
  obtain ⟨r, v, a, ha, -, hv⟩ := exists_loop_basis hF
  refine LinearMap.BilinForm.ext_basis v fun i j => ?_
  rw [hv, hv]
  exact (hG.2 _ _ (ha i) (ha j)).unique hF.2.2.1 hF.2.2.2 (fun _ => (a j _).2)
    (hG'.2 _ _ (ha i) (ha j))

/-- The matrix of the Gordon–Litherland form in a basis carried by loops consists of their transfer
linking numbers. -/
theorem isTransferMatrix_toMatrix {G : LinearMap.BilinForm ℤ (integralH1 F)}
    (hG : IsGordonLitherlandForm F G) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : Module.Basis ι ℤ (integralH1 F)} {a : ι → C(Circle, F)}
    (ha : ∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : E3))
    (hv : ∀ i, v i = curveClass (a i)) :
    IsTransferMatrix F (fun i (t : ℝ) => (a i (Circle.exp t) : E3))
      (LinearMap.BilinForm.toMatrix v G) := fun i j => by
  rw [LinearMap.BilinForm.toMatrix_apply, hv, hv]
  exact hG.2 _ _ (ha i) (ha j)

end FurtherTheorems.GordonLitherland
