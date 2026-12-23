/-
A model tetrahedron lies in the region over which a branched developing map lifts.
-/
import Canon.Lemmas.Hyperbolic.Branched.PieceRegion
import Canon.Lemmas.Hyperbolic.Turnover.Neighbour

/-!
# The model tetrahedron around a centre of ends

If an isometry `Φ` carries the holonomies of six ends with a centre `x₀`, or their inverses, to
the rotations about the edges of a truncated tetrahedron `T` near the regular ideal octahedron,
then the coefficients of the ends fit the angles, and `T` corresponds to a part of the lift region
around `x₀`.

## Main results

* `Hyperbolic.Branched.IsEndSystem.four_mul_eq`.
* `Hyperbolic.Branched.IsEndSystem.mapsTo_body_liftRegion`.
-/

open Real Set Metric HypConvex
open UpperHalfSpace UpperHalfSpace.TruncatedTetrahedron
open scoped MatrixGroups

noncomputable section

namespace Hyperbolic

open Hyperbolic.UpperHalfSpace Hyperbolic.Turnover

/-- Isometries conjugate a real trace to itself up to sign. -/
theorem sq_trace_eq_of_conj {g g' : SL(2, ℂ)} {Φ : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (h : Φ * moebius g * Φ⁻¹ = moebius g') {a b : ℝ}
    (hg : (g : Matrix (Fin 2) (Fin 2) ℂ).trace = a)
    (hg' : (g' : Matrix (Fin 2) (Fin 2) ℂ).trace = b) : a ^ 2 = b ^ 2 := by
  have key : ∃ g₁ : SL(2, ℂ), (g₁ : Matrix (Fin 2) (Fin 2) ℂ).trace = a ∧
      ∃ A : SL(2, ℂ), moebius g' = moebius A * moebius g₁ * (moebius A)⁻¹ := by
    obtain ⟨A, rfl | rfl⟩ := exists_moebius_eq_or_eq_mul_reflection Φ
    · exact ⟨g, hg, A, h.symm⟩
    · refine ⟨Matrix.SpecialLinearGroup.map (starRingEnd ℂ) g, ?_, A, ?_⟩
      · have := congrArg (starRingEnd ℂ) hg
        rw [Matrix.trace_fin_two, map_add, Complex.conj_ofReal] at this
        rw [Matrix.trace_fin_two]
        exact this
      · rw [← h, _root_.mul_inv_rev,
          show reflection⁻¹ = reflection from inv_eq_of_mul_eq_one_right reflection_mul_reflection,
          ← reflection_mul_moebius_mul_reflection]
        simp only [mul_assoc]
  obtain ⟨g₁, hg₁, A, hA⟩ := key
  rcases trace_eq_or_of_moebius_eq_conj hA with e | e <;> rw [hg', hg₁] at e
  · rw [show b = a by exact_mod_cast e]
  · rw [show b = -a by exact_mod_cast e, neg_sq]

end Hyperbolic

namespace Hyperbolic.Branched

open Hyperbolic.UpperHalfSpace Hyperbolic.Turnover

variable {X ι : Type*} [MetricSpace X] [CompleteSpace X] {D : X → UpperHalfSpace} {Sing : Set X}
  {E : ι → EndData X} {t₁ : ℝ} (hS : IsEndSystem D Sing E t₁)
  (hX : ∀ (x : X) (r : ℝ), 0 < r → IsHypBall x r)
  {T : _root_.UpperHalfSpace.TruncatedTetrahedron} (hV : IsNearRegular T.vertexGram)
  (hcos : ∀ k l, k ≠ l → 0 ≤ minkowskiPairing (T.unitNormal k) (T.unitNormal l))
  {e : Fin 4 → Fin 4 → ι} {Φ : UpperHalfSpace ≃ᵢ UpperHalfSpace}
  (hΦ : ∀ a b, a ≠ b → Φ * moebius (E (e a b)).hol * Φ⁻¹ = moebius (T.edgeRotation a b) ∨
    Φ * moebius (E (e a b)).hol * Φ⁻¹ = (moebius (T.edgeRotation a b))⁻¹)
include hΦ

omit [CompleteSpace X] in
/-- The displacements of conjugate holonomies. -/
theorem sinh_hol_eq {a b : Fin 4} (hab : a ≠ b) (u : UpperHalfSpace) :
    sinh (dist u ((E (e a b)).hol • u) / 2) =
      √(pairLevel (T.unitNormal (faceThird a b)) (T.unitNormal (faceFourth a b))
        (sheetVector (Φ u))) := by
  rw [← T.sinh_half_dist_normalRotation a b (Φ u), ← moebius_apply (T.edgeRotation a b)]
  rcases hΦ a b hab with h | h
  · rw [← h]
    simp [Φ.dist_eq, moebius_apply]
  · conv_rhs => rw [← (moebius (T.edgeRotation a b))⁻¹.dist_eq, IsometryEquiv.inv_apply_self,
      dist_comm, ← h]
    simp [Φ.dist_eq, moebius_apply]

include hS

/-- The image of the end of an edge in the model. -/
theorem IsEndSystem.image_model_eq {a b : Fin 4} (hab : a ≠ b) :
    Φ '' (D '' (E (e a b)).carrier) = {v | √(pairLevel (T.unitNormal (faceThird a b))
      (T.unitNormal (faceFourth a b)) (sheetVector v)) ≤
        (E (e a b)).outer - (E (e a b)).inner} := by
  ext v
  obtain ⟨u, rfl⟩ := Φ.surjective v
  rw [Φ.injective.mem_set_image, (hS.isEnd _).image_eq, mem_ofPred_eq, mem_ofPred_eq,
    sinh_hol_eq hΦ hab]

omit [CompleteSpace X] in
/-- The coefficients of the ends fit the angles. -/
theorem IsEndSystem.four_mul_eq {a b : Fin 4} (hab : a ≠ b) :
    4 * (E (e a b)).outer * (E (e a b)).inner = 1 - normalCos T.unitNormal a b ^ 2 := by
  set A := (E (e a b)).outer
  set B := (E (e a b)).inner
  have hE := hS.isEnd (e a b)
  obtain ⟨R, hR, hRt⟩ : ∃ R, Φ * moebius (E (e a b)).hol * Φ⁻¹ = moebius R ∧
      (R : Matrix (Fin 2) (Fin 2) ℂ).trace = ((2 * normalCos T.unitNormal a b : ℝ) : ℂ) := by
    have ht := (edgeRotation_trace T.minkowskiPairing_unitNormal_self a b).1
    rcases hΦ a b hab with h | h
    · exact ⟨_, h, by rw [ht]; push_cast; rfl⟩
    · refine ⟨(T.edgeRotation a b)⁻¹, by rw [h, map_inv], ?_⟩
      rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.trace_fin_two]
      rw [Matrix.trace_fin_two] at ht
      simp [← ht, add_comm]
  have h := sq_trace_eq_of_conj hR hE.hol_trace hRt
  have hle : 4 * A * B ≤ 1 := by
    have h1 := hS.outer_le_forty (e a b)
    nlinarith [hE.inner_nonneg, hE.inner_le, hE.outer_pos]
  rw [mul_pow, mul_pow, sq_sqrt (by linarith)] at h
  linarith

include hX hV hcos

variable {x₀ : X} (hne : e 0 1 ≠ e 0 2)
include hne

/-- **The model in the lift region.** -/
theorem IsEndSystem.mapsTo_body_liftRegion {t : Finset ι} (ht : ∀ a b, a ≠ b → e a b ∈ t)
    (hx₀t : ∀ i ∈ t, infDist x₀ (E i).carrier ≤ (E i).radius (1 / 20) + 140) :
    MapsTo (⇑Φ⁻¹) T.body (liftRegion D E (D x₀) t) := by
  obtain ⟨o, s, hs0, hs, -, ho, hlev⟩ := T.exists_centre hV
  have hmoved : ∀ {a b : Fin 4}, a ≠ b →
      sinh (dist (Φ⁻¹ o) ((E (e a b)).hol • Φ⁻¹ o) / 2) ≤ 2 := fun {a b} hab => by
    rw [sinh_hol_eq hΦ hab, IsometryEquiv.apply_inv_self]
    exact (hlev _ _ (faceThird_ne_faceFourth hab)).2
  choose! ea eb hab hfa hfb using fun (k l : Fin 4) (h : k ≠ l) => exists_edge_of_faces h
  intro v hv
  refine hS.mem_liftRegion hX hx₀t (i := e 0 1) (j := e 0 2) (ht _ _ (by decide))
    (ht _ _ (by decide)) hne (hmoved (by decide)) (hmoved (by decide)) ?_
  have hd : ∀ w, dist (Φ⁻¹ o) (Φ⁻¹ w) = dist o w := fun w => (Φ⁻¹).dist_eq o w
  rw [hd]
  rcases T.exists_radial_of_mem_body hV hs0 hs ho (A := fun k l => (E (e (ea k l) (eb k l))).outer)
    (B := fun k l => (E (e (ea k l) (eb k l))).inner) (fun k l hkl => by
      have hE := hS.isEnd (e (ea k l) (eb k l))
      refine ⟨hE.outer_pos, hE.inner_nonneg, hE.inner_le, by linarith [hcos k l hkl], ?_⟩
      rw [hS.four_mul_eq hΦ (hab k l hkl), normalCos, hfa k l hkl, hfb k l hkl]) hv with
    h | ⟨k, l, hkl, -, h⟩
  · exact Or.inl h
  set i := e (ea k l) (eb k l) with hi
  refine Or.inr ⟨i, ht _ _ (hab k l hkl), ?_⟩
  have hlevel : ∀ u, sinh (dist u ((E i).hol • u) / 2) =
      √(pairLevel (T.unitNormal k) (T.unitNormal l) (sheetVector (Φ u))) := fun u => by
    rw [hi, sinh_hol_eq hΦ (hab k l hkl), hfa k l hkl, hfb k l hkl]
  rcases h with h | ⟨z, w, -, hw, hv', hw', hsum, how⟩
  · left
    rwa [hlevel, IsometryEquiv.apply_inv_self]
  · have himage := hS.image_model_eq hΦ (hab k l hkl)
    rw [hfa k l hkl, hfb k l hkl, ← hi, (hS.isEnd i).image_eq] at himage
    refine Or.inr ⟨Φ⁻¹ z, Φ⁻¹ w, by rw [hlevel, IsometryEquiv.apply_inv_self, hw], ?_, ?_, ?_, ?_⟩
    · rw [(Φ⁻¹).dist_eq, ← infDist_image Φ.isometry, himage, IsometryEquiv.apply_inv_self, hv']
    · rw [(Φ⁻¹).dist_eq, ← infDist_image Φ.isometry, himage, IsometryEquiv.apply_inv_self, hw']
    · rw [(Φ⁻¹).dist_eq, (Φ⁻¹).dist_eq, (Φ⁻¹).dist_eq, hsum]
    · rwa [hd]

end Hyperbolic.Branched
