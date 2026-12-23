/-
The fillings of trees of pieces, read on the lines of their curves.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.FloerProperty
import Canon.Lemmas.FurtherProofs.GraphManifold.GluingSlopes
import Canon.Lemmas.FurtherProofs.GraphManifold.Proofs.CurveSlopes
import Canon.Lemmas.FurtherProofs.GraphManifold.Proofs.SolidCurves

/-!
# Fillings and lines

A rooted tree of pieces is filled with a solid torus, whose curve is one straight line in the
direction of the meridian.  So the filled tree is no L-space exactly if the lines of the curves of
the tree do not pass over this straight line with one sign.

## Main results

* `Code.HasCurves.noLSpace_solid_iff`: the fillings that are no L-spaces.
* `Code.HasCurves.mixedSlopes_eq`: their slopes.
-/

open Set
open scoped OnePoint MatrixGroups

noncomputable section

namespace FurtherProofs.GraphManifold

namespace Words

variable {S T : Set (ℤ → ZMod 4)} {a b : ℤ → ZMod 4} {v : Fin 2 → ℤ} {σ : ℤ}

/-- The class of a straight line. -/
theorem IsStraight.isLine (h : IsStraight v a) : IsLine v a := by
  obtain ⟨hv, m, hm⟩ := h
  obtain ⟨hr, N, hN, hp, h0, h1⟩ := isLine_ray (ne_zero_of_isCoprime hv)
  have key : ∀ f : ZMod 4 → ℤ,
      primitive (fun n => f (a n)) N = primitive (fun n => f (ray v n)) N := fun f => by
    simp only [hm]
    rw [primitive_shift fun n => f (ray v n), add_comm, primitive_add_period hp,
      add_sub_cancel_left]
  refine ⟨fun n => ?_, N, hN, fun n => ?_, (key _).trans h0, (key _).trans h1⟩
  · rw [hm, hm, add_right_comm]
    exact hr _
  · rw [hm, hm, add_right_comm, hp]

/-- The mirror may be held in front of the other family. -/
theorem exists_isOneWay_reflect :
    (∃ ε, IsOneWay ε (reflect '' S) T) ↔ ∃ ε, IsOneWay ε S (reflect '' T) := by
  have key : ∀ ε, IsOneWay ε (reflect '' S) T ↔ IsOneWay (-ε) S (reflect '' T) := fun ε => by
    rw [← isOneWay_image_iff fun a b σ _ => passes_reflect, image_image]
    simp only [reflect_reflect, image_id']
  exact ⟨fun ⟨ε, h⟩ => ⟨_, (key ε).1 h⟩, fun ⟨ε, h⟩ => ⟨-ε, (key _).2 (by rwa [neg_neg])⟩⟩

end Words

open Words

/-- The functional that vanishes on the meridian of a solid torus. -/
theorem Gluing.meridian_ne_zero (B : Gluing) : (![-B.1 1 0, B.1 0 0] : Fin 2 → ℤ) ≠ 0 := fun h => by
  have hd := B.det_eq
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp at h0 h1
  simp [h0, h1] at hd

/-- The slope of the meridian of a solid torus. -/
theorem Gluing.smul_eq_zero_iff {B : Gluing} {x : OnePoint ℝ} :
    B.toGL • x = ((0 : ℝ) : OnePoint ℝ) ↔ x = slope ![-B.1 1 0, B.1 0 0] := by
  have hd := B.det_eq
  have h1 : B.1.transpose.mulVec ![-B.1 1 0, B.1 0 0] = ![0, -1] := by
    ext i
    fin_cases i <;> simp [Matrix.mulVec_fin_two]
    · ring
    · linear_combination hd
  have h2 : slope ![0, -1] = ((0 : ℝ) : OnePoint ℝ) := by simp [slope]
  rw [← smul_left_cancel_iff B.toGL (y := slope _), B.smul_slope B.meridian_ne_zero, h1, h2]

section

variable {c s t : Code} {g g' : SL(2, ℤ)} {W W' : SignedCurves} {A : Gluing}

/-- The line of the solid torus, with its direction. -/
theorem Code.HasCurves.exists_lines_eq (h : Code.solid.HasCurves g W) : ∃ (ε : ℤˣ) (a : ℤ → ZMod 4),
    W.lines = {a} ∧ Words.IsStraight ((ε : ℤ) • ![-g.1 1 0, g.1 1 1]) a := by
  obtain ⟨c₀, hc, hr, hm, hs⟩ := h.exists_isStraight
  obtain ⟨ε, hε⟩ : ∃ ε : ℤˣ,
      Words.IsStraight ((ε : ℤ) • ![-g.1 1 0, g.1 1 1]) (line (W.word c₀)) := by
    rcases hs with hs | hs
    · exact ⟨1, by simpa using hs⟩
    · exact ⟨-1, by simpa using hs⟩
  obtain ⟨δ, hδ⟩ := Int.isUnit_iff_abs_eq.2 hm
  have hl : W.lines = {turned δ (line (W.word c₀))} := by
    ext a
    rw [mem_singleton_iff]
    constructor
    · rintro ⟨c, δ', h, rfl⟩
      obtain rfl := hc c
      have key : ∀ δ δ' : ℤˣ, (δ : ℤ) ≠ -δ' → δ' = δ := by decide
      rw [key δ δ' (by simpa [hr, ← hδ] using h)]
    · rintro rfl
      have key : ∀ δ : ℤˣ, (δ : ℤ) ≠ -δ := by decide
      exact ⟨c₀, δ, by simpa [hr, ← hδ] using key δ, rfl⟩
  rcases Int.units_eq_one_or δ with rfl | rfl
  · exact ⟨ε, _, hl, by simpa [turned] using hε⟩
  · exact ⟨-ε, _, hl, by simpa [turned, show (-1 : ℤˣ) ≠ 1 by decide] using hε.backwards⟩

/-- The filling of a rooted tree is no L-space if its lines do not pass with one sign over the
straight lines in the direction of the meridian. -/
theorem Code.HasCurves.noLSpace_solid_iff (h : c.HasCurves g W) {G : Gluing}
    (hG : G.1 = g.1 * !![-1, 0; 0, 1]) (B : Gluing) : (⟨c, B, .solid⟩ : ClosedCode).NoLSpace ↔
      G.toGL • slope ![-B.1 1 0, B.1 0 0] ∈ mixedSlopes ray W.lines := by
  obtain ⟨g', hg'⟩ : ∃ g' : SL(2, ℤ), B.1 * g'.1 = g.1 * !![0, 1; 1, 0] := by
    refine ⟨⟨-B.1.adjugate * (g.1 * !![0, 1; 1, 0]), ?_⟩, ?_⟩
    · rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_neg, Matrix.det_adjugate, B.2, g.2]
      simp
    · show B.1 * (-B.1.adjugate * _) = _
      rw [← mul_assoc, mul_neg, Matrix.mul_adjugate, B.2, neg_smul, one_smul, neg_neg, one_mul]
  obtain ⟨W', hW'⟩ := Code.exists_hasCurves .solid g'
  obtain ⟨ε, a, hl, ha⟩ := hW'.exists_lines_eq
  have hd := B.det_eq
  have h0 := fun i => congrFun (congrFun hg' i) 0
  have h1 := fun i => congrFun (congrFun hg' i) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h0 h1
  have e0 : g'.1 1 0 = B.1 1 0 * g.1 0 1 - B.1 0 0 * g.1 1 1 := by
    linear_combination g'.1 1 0 * hd + B.1 1 0 * h0.1 - B.1 0 0 * h0.2
  have e1 : g'.1 1 1 = B.1 1 0 * g.1 0 0 - B.1 0 0 * g.1 1 0 := by
    linear_combination g'.1 1 1 * hd + B.1 1 0 * h1.1 - B.1 0 0 * h1.2
  have hG' : G.1.transpose.mulVec ![-B.1 1 0, B.1 0 0] = ![g'.1 1 1, -g'.1 1 0] := by
    rw [hG, e0, e1]
    ext i
    fin_cases i <;> simp [Matrix.mulVec_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hw := ha.reflect
  have hs : slope ![-((ε : ℤ) • ![-g'.1 1 0, g'.1 1 1]) 1, -((ε : ℤ) • ![-g'.1 1 0, g'.1 1 1]) 0] =
      G.toGL • slope ![-B.1 1 0, B.1 0 0] := by
    rw [G.smul_slope B.meridian_ne_zero, hG',
      slope_eq_slope_iff (ne_zero_of_isCoprime hw.1) fun h0 => ?_, cross]
    · simp
      ring
    · have h1 := congrFun h0 0
      have h2 := congrFun h0 1
      have h3 := hw.1
      simp at h1 h2
      simp only [h1, h2] at h3
      exact not_isCoprime_zero_zero (R := ℤ) (by simpa using h3)
  rw [h.noLSpace_iff_isOneWay hW' hg' (by
      rw [hl]
      rintro _ rfl
      exact ⟨_, ne_zero_of_isCoprime ha.1, ha.isLine⟩), exists_isOneWay_reflect, hl,
    image_singleton, ← hs, ← not_iff_not, not_not, ← isGeometry.exists_isOneWay_iff_of_isBundle
      (isBundle_singleton hw (hw.isLine.not_isTurning (ne_zero_of_isCoprime hw.1)))]
  exact ⟨fun ⟨_, h⟩ => ⟨_, h.symm isGeometry⟩, fun ⟨_, h⟩ => ⟨_, h.symm isGeometry⟩⟩

/-- The slopes with which a rooted tree has to be filled are those of the straight lines over which
its lines pass with both signs. -/
theorem Code.HasCurves.mixedSlopes_eq (h : c.HasCurves g W) {G : Gluing}
    (hG : G.1 = g.1 * !![-1, 0; 0, 1]) :
    mixedSlopes ray W.lines = (fun x => G.toGL • x) '' fillingSlopes ClosedCode.NoLSpace c := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl, hx⟩
    obtain ⟨a, b, hab⟩ := id hv
    have hd := G.det_eq
    let B : Gluing := ⟨!![G.1 0 1 * v 0 - G.1 0 0 * v 1, -(a * G.1 0 0 + b * G.1 0 1);
      G.1 1 1 * v 0 - G.1 1 0 * v 1, -(a * G.1 1 0 + b * G.1 1 1)], by
        rw [Matrix.det_fin_two_of]
        linear_combination (a * v 0 + b * v 1) * hd - hab⟩
    have h1 : G.toGL • slope ![-B.1 1 0, B.1 0 0] = slope v := by
      rw [G.smul_slope B.meridian_ne_zero]
      congr 1
      ext i
      fin_cases i <;> simp [Matrix.mulVec_fin_two, B]
      · linear_combination -v 0 * hd
      · linear_combination -v 1 * hd
    refine ⟨_, ⟨B, Gluing.smul_eq_zero_iff.2 rfl, (h.noLSpace_solid_iff hG B).2 ?_⟩, h1⟩
    rw [h1]
    exact ⟨v, hv, rfl, hx⟩
  · rintro ⟨x, ⟨B, hB, hx⟩, rfl⟩
    rw [Gluing.smul_eq_zero_iff.1 hB]
    exact (h.noLSpace_solid_iff hG B).1 hx

end

end FurtherProofs.GraphManifold
