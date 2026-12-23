/-
The change of a domain across the meridian of the torus.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Plus.AuxSectors

/-!
# The jump across the meridian

Next to the crossing of the meridian and the longitude the lower circles are absent.  The change
of a function across the meridian there is the first label when the function is constant on the
regions of the three upper families.  So it extends the label of the triangles at the tops to
every class of the quadruple.

## Main definitions

* `FloerTheory.RectangleSigns.meridianPoint`: the two points beside the meridian.
* `FloerTheory.RectangleSigns.meridianJump`: the change across the meridian.

## Main results

* `FloerTheory.RectangleSigns.meridianJump_eq_label_fst`: for the upper families it is the label.
-/

open Set Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.Surgery FloerAnalysis.Surgery.TriangleFrame
open scoped Manifold Real

noncomputable section

namespace FloerTheory.RectangleSigns

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} (F : TriangleFrame S t)
  {ε : ℝ}

/-- The point on one side of the meridian, a little way along it from the longitude. -/
def meridianPoint (ε : ℝ) (right : Bool) : S :=
  F.squeezedTorus ε (if right then 1 / 20 else -(1 / 20), 3 / 20)

/-- The change across the meridian. -/
def meridianJump (ε : ℝ) (f : S → ℤ) : ℤ :=
  f (meridianPoint F ε true) - f (meridianPoint F ε false)

/-- A short segment across the meridian misses the lower circles. -/
theorem squeezedTorus_notMem_lower (hε : 0 < ε) (hr : ε ≤ F.radius) {u : ℝ}
    (hu : |u| ≤ 1 / 20) : F.squeezedTorus ε (u, 3 / 20) ∉ circleSet F.lower := by
  have hsq : ∀ s : ℝ, |s| < 3 / 8 → |squeeze (1 / 8) ε s| ≤ F.radius := fun s hs => by
    rw [squeeze_eighth_of_abs_lt (m := 0) (by simpa using hs), Int.cast_zero, zero_add, sub_zero,
      abs_mul, abs_of_pos hε]
    nlinarith [mul_le_mul_of_nonneg_left (hs.le.trans (by norm_num : (3 / 8 : ℝ) ≤ 1)) hε.le]
  exact F.lower_avoids _ (hsq u (hu.trans_lt (by norm_num))) (hsq (3 / 20) (by norm_num [abs_lt]))

/-- The two points are off the lower circles and the four auxiliary families. -/
theorem meridianPoint_notMem (hε : 0 < ε) (hε' : ε ≤ 1) (hε2 : ε < 1 / 2) (hr : ε ≤ F.radius)
    (right : Bool) : meridianPoint F ε right ∉ circleSet F.lower ∧
      ∀ a, meridianPoint F ε right ∉ circleSet (F.auxFamilies hε hε' a) := by
  refine ⟨squeezedTorus_notMem_lower F hε hr (by cases right <;> norm_num [abs_le]),
    fun a ha => F.squeezedTorus_notMem_of_lines hε hε' hε2 hr (A := {a})
      (p := (if right then 1 / 20 else -(1 / 20), 3 / 20))
      (mem_bands_of_coord (Or.inr rfl)) (fun b hb => ?_) (mem_iUnion₂.2 ⟨a, rfl, ha⟩)⟩
  rw [mem_singleton_iff.1 hb]
  cases right <;> fin_cases a <;> simp only [Bool.false_eq_true, if_false, if_true] <;> first
    | (refine ne_add_intCast_of_mem_Ioo 0 ⟨?_, ?_⟩ <;>
        norm_num [auxAlong, auxAcross, auxOffset] <;> done)
    | (refine ne_add_intCast_of_mem_Ioo (-1) ⟨?_, ?_⟩ <;>
        norm_num [auxAlong, auxAcross, auxOffset])

variable {C : Set S} {f : S → ℤ}
  (hf : ∀ u ∈ Cᶜ, ∀ u' ∈ connectedComponentIn Cᶜ u, f u' = f u)
include hf

/-- **For the upper families the change is the first label.** -/
theorem meridianJump_eq_label_fst (hε : 0 < ε) (hε' : ε ≤ 1) (hε2 : ε < 1 / 2) (hr : ε ≤ F.radius)
    (hC : C ⊆ ⋃ a ∈ ({0}ᶜ : Set (Fin 4)), circleSet (F.auxFamilies hε hε' a)) :
    meridianJump F ε f = (F.label ε f).1 := by
  obtain ⟨h₀, h₁⟩ := F.eq_labelPoint_horizontal hf hε hε' hε2 hr hC
  have hseg : ∀ u₀ u₁ : ℝ, u₀ ≤ u₁ →
      (1 / 20 ≤ u₀ ∧ u₁ ≤ 7 / 50 ∨ 4 / 25 ≤ u₀ ∧ u₁ ≤ 19 / 20) →
      f (F.squeezedTorus ε (u₀, 3 / 20)) = f (F.squeezedTorus ε (u₁, 3 / 20)) := by
    intro u₀ u₁ h01 hu
    refine F.eq_of_lines hf hε hε' hε2 hr hC (T := Icc u₀ u₁ ×ˢ {(3 / 20 : ℝ)})
      (isPreconnected_Icc.prod isPreconnected_singleton)
      (fun z hz => mem_bands_of_coord (Or.inr hz.2)) ?_ ⟨left_mem_Icc.2 h01, rfl⟩
      ⟨right_mem_Icc.2 h01, rfl⟩
    rintro ⟨v, w⟩ ⟨⟨hv0, hv1⟩, rfl⟩ a ha
    fin_cases a
    · exact absurd rfl ha
    · refine ne_add_intCast_of_mem_Ioo 0 ⟨?_, ?_⟩ <;>
        norm_num [auxAlong, auxAcross, auxOffset] <;> rcases hu with ⟨a0, a1⟩ | ⟨a0, a1⟩ <;>
        linarith
    · rcases hu with ⟨a0, a1⟩ | ⟨a0, a1⟩
      · refine ne_add_intCast_of_mem_Ioo (-1) ⟨?_, ?_⟩ <;>
          norm_num [auxAlong, auxAcross, auxOffset] <;> linarith
      · refine ne_add_intCast_of_mem_Ioo 0 ⟨?_, ?_⟩ <;>
          norm_num [auxAlong, auxAcross, auxOffset] <;> linarith
    · exact ne_add_intCast_of_mem_Ioo 0 (by norm_num [auxAlong, auxAcross, auxOffset])
  rw [(F.label_fst_snd f).1, h₀, h₁, meridianJump, meridianPoint, meridianPoint, if_pos rfl,
    if_neg Bool.false_ne_true, hseg (1 / 20) (7 / 50) (by norm_num) (Or.inl ⟨le_rfl, le_rfl⟩),
    ← F.squeezedTorus_periodic (ε := ε) (-(1 / 20), 3 / 20) 1 0,
    hseg (4 / 25) (19 / 20) (by norm_num) (Or.inr ⟨le_rfl, le_rfl⟩)]
  norm_num

omit hf in
/-- A domain of the three upper families changes across the meridian by its first label. -/
theorem meridianJump_of_triangle_upper [RiemannSurface S] [Nonempty S]
    {x y v : SymmetricProductSpace S (t + 1)} (hε : 0 < ε) (hε' : ε ≤ 1) (hε2 : ε < 1 / 2)
    (hr : ε ≤ F.radius)
    (h : HS.IsTriangleDomain F.meridianSystem (F.middleSystem hε hε') (F.longitudeSystem ε)
      x y v f) : meridianJump F ε f = (F.label ε f).1 :=
  meridianJump_eq_label_fst F (Plus.constant_of_isTriangleDomain h) hε hε' hε2 hr
    (F.union_subset_biUnion hε hε' (a := 1) (b := 2) (c := 3) (by simp) (by simp) (by simp))

end FloerTheory.RectangleSigns

end
