/-
Sections of the tangent bundle of a toric threefold along an invariant curve.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.LineCohomology
import Canon.Lemmas.GromovWitten.ToricMaps.TangentPoles
import Canon.Lemmas.GromovWitten.ToricSpace.FixedPoints
import Canon.Lemmas.GromovWitten.ToricSpace.LineCharts
import Canon.Lemmas.GromovWitten.ToricSpace.LineTangent

/-!
# Sections of the tangent bundle along an invariant curve

The tangent bundle of the toric threefold of a triangulation is the sum of three line bundles along
the compact invariant curve of an interior side.  A map `φ` of a nodal curve to the sphere is a map
to the invariant curve.  The sections of the pulled back tangent bundle are given by sections of
the three pulled back line bundles.

## Main definitions

* `GromovWitten.ToricTriangulation.InteriorSide.lineParts`: the coefficients of the summands.
* `GromovWitten.ToricTriangulation.InteriorSide.sectionParts`: the sections of the summands.
-/

open Function Set
open scoped Manifold OnePoint

noncomputable section

namespace GromovWitten.ToricTriangulation.InteriorSide

open FixedMaps (framePole lineSections)

variable {X : ToricTriangulation} (e : X.InteriorSide) {x : OnePoint ℂ} {σ τ : Fin X.numTriangles}
  {b : Bool} {s : Fin 3}

/-- The chart of a triangle of a side contains all points of the invariant curve but one. -/
theorem line_mem_sideEnd_iff : e.line x ∈ (chart (sideEnd e b).1).source ↔ x ≠ framePole b := by
  cases b
  exacts [e.line_mem_source_iff, e.line_mem_target_iff]

theorem exists_fst_sideEnd_eq (h : e.line x ∈ (chart σ).source) : ∃ b, (sideEnd e b).1 = σ :=
  (e.eq_source_or_eq_target h).elim (fun h => ⟨false, h.symm⟩) fun h => ⟨true, h.symm⟩

theorem injective_fst_sideEnd : Injective fun b => (sideEnd e b).1 := by
  rintro (_ | _) (_ | _) h
  exacts [rfl, (e.source_ne_target h).elim, (e.source_ne_target h.symm).elim, rfl]

/-- At a point of the curve two frames at most are to be compared. -/
theorem frames_induction {P : Fin X.numTriangles → Fin X.numTriangles → Prop} (h0 : ∀ σ, P σ σ)
    (h : ∀ z : ℂ, z ≠ 0 → x = z → P e.source.1 e.target.1 ∧ P e.target.1 e.source.1)
    (hσ : e.line x ∈ (chart σ).source) (hτ : e.line x ∈ (chart τ).source) : P σ τ := by
  obtain ⟨b, rfl⟩ := e.exists_fst_sideEnd_eq hσ
  obtain ⟨c, rfl⟩ := e.exists_fst_sideEnd_eq hτ
  rw [line_mem_sideEnd_iff] at hσ hτ
  have hx (hx : ∀ b, x ≠ framePole b) : P e.source.1 e.target.1 ∧ P e.target.1 e.source.1 := by
    obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 (hx false)
    exact h z (fun hz => hx true (congrArg _ hz)) rfl
  cases b <;> cases c
  exacts [h0 _, (hx (Bool.forall_bool.2 ⟨hσ, hτ⟩)).1, (hx (Bool.forall_bool.2 ⟨hτ, hσ⟩)).2, h0 _]

/-- The coordinate of a summand of the tangent bundle in the chart at an end of the curve. -/
def tangentAxis (b : Bool) : Fin 3 ≃ Fin 3 :=
  cond b (.subLeft (e.target.2 + 2)) (.addLeft (e.source.2 + 2))

theorem frame_cases (σ : Fin X.numTriangles) (i : Fin 3) :
    (∀ b, (sideEnd e b).1 ≠ σ) ∨ ∃ b s, (sideEnd e b).1 = σ ∧ e.tangentAxis b s = i := by
  refine or_iff_not_imp_left.2 fun h => ?_
  rw [not_forall_not] at h
  exact h.imp fun b hb => ⟨(e.tangentAxis b).symm i, hb, (e.tangentAxis b).apply_symm_apply i⟩

/-- The sign of the frame of a summand of the tangent bundle at an end of the curve. -/
def tangentSign (b : Bool) (s : Fin 3) : ℂ :=
  if b ∧ s = 0 then -1 else 1

theorem tangentSign_mul_self : tangentSign b s * tangentSign b s = 1 := by
  rw [tangentSign]
  split_ifs <;> norm_num

/-- The change of frames between the two ends of the curve. -/
theorem eq_changeOfFrame_iff {z : ℂ} (hz : z ≠ 0) {w w' : Fin 3 → ℂ} :
    w' = changeOfFrame e.source.1 e.target.1 (e.line z) w ↔ ∀ s, w (e.tangentAxis false s) =
      z ^ e.tangentDegree s * (tangentSign true s * w' (e.tangentAxis true s)) := by
  have h (s : Fin 3) : w (e.tangentAxis false s) = z ^ e.tangentDegree s * (tangentSign true s *
      changeOfFrame e.source.1 e.target.1 (e.line z) w (e.tangentAxis true s)) := by
    have h1 : (if s = 0 then (-1 : ℂ) else 1) = tangentSign true s := by simp [tangentSign]
    have h2 := e.changeOfFrame_line hz w s
    rw [h1] at h2
    change w (e.source.2 + 2 + s) = _ * (_ * changeOfFrame _ _ _ _ (e.target.2 + 2 - s))
    rw [h2, ← mul_assoc (tangentSign true s), ← mul_assoc (tangentSign true s),
      tangentSign_mul_self, one_mul, ← mul_assoc, ← zpow_add₀ hz, add_neg_cancel, zpow_zero,
      one_mul]
  refine ⟨fun h' => h' ▸ h, fun h' => funext fun i => ?_⟩
  obtain ⟨s, rfl⟩ := (e.tangentAxis true).surjective i
  have h1 := mul_left_cancel₀ (zpow_ne_zero _ hz) ((h' s).symm.trans (h s))
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one tangentSign_mul_self) h1

section Coefficients

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- The **coefficients of the summands** of the tangent bundle at the two ends of the curve. -/
def lineParts (v : Fin X.numTriangles → Fin 3 → M) (s : Fin 3) (b : Bool) : M :=
  tangentSign b s • v (sideEnd e b).1 (e.tangentAxis b s)

open scoped Classical in
/-- The coefficients in the frames of the triangles that have given parts. -/
def ofLineParts (u : Fin 3 → Bool → M) (σ : Fin X.numTriangles) (i : Fin 3) : M :=
  ∑ b, if (sideEnd e b).1 = σ then
    tangentSign b ((e.tangentAxis b).symm i) • u ((e.tangentAxis b).symm i) b else 0

variable {v : Fin X.numTriangles → Fin 3 → M} {u : Fin 3 → Bool → M}

theorem apply_sideEnd (v : Fin X.numTriangles → Fin 3 → M) (b : Bool) (s : Fin 3) :
    v (sideEnd e b).1 (e.tangentAxis b s) = tangentSign b s • e.lineParts v s b := by
  rw [lineParts, smul_smul, tangentSign_mul_self, one_smul]

theorem lineParts_ofLineParts : e.lineParts (e.ofLineParts u) = u := by
  funext s b
  rw [lineParts, ofLineParts, Finset.sum_eq_single b (fun b' _ h => if_neg fun h' =>
    h (e.injective_fst_sideEnd h')) fun h => (h (Finset.mem_univ b)).elim, if_pos rfl,
    Equiv.symm_apply_apply, smul_smul, tangentSign_mul_self, one_smul]

theorem ofLineParts_eq_zero (h : ∀ b, (sideEnd e b).1 ≠ σ) : e.ofLineParts u σ = 0 :=
  funext fun _ => Finset.sum_eq_zero fun b _ => if_neg (h b)

theorem ofLineParts_lineParts (h : ∀ σ, (∀ b, (sideEnd e b).1 ≠ σ) → v σ = 0) :
    e.ofLineParts (e.lineParts v) = v := by
  funext σ i
  obtain hσ | ⟨b, s, rfl, rfl⟩ := e.frame_cases σ i
  · rw [ofLineParts_eq_zero _ hσ, h σ hσ]
  · rw [e.apply_sideEnd (e.ofLineParts _), lineParts_ofLineParts, ← e.apply_sideEnd v]

end Coefficients

variable {Y κ : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {node : κ → Y × Y}
  {φ : Y → OnePoint ℂ} {v : Fin X.numTriangles → Fin 3 → Y → ℂ}

/-- The sections of the pulled back tangent bundle, in terms of their parts. -/
theorem mem_tangentSections_iff : v ∈ tangentSections node (e.line ∘ φ) ↔
    (∀ s, e.lineParts v s ∈ lineSections node φ (e.tangentDegree s)) ∧
      ∀ σ, (∀ b, (sideEnd e b).1 ≠ σ) → v σ = 0 := by
  have h0 (z : ℂ) (hz : z ≠ 0) (b : Bool) : e.line z ∈ (chart (sideEnd e b).1).source :=
    e.line_mem_sideEnd_iff.2 (by cases b <;> simp [framePole, hz])
  have h1 (z : ℂ) (hz : z ≠ 0) (y : Y) : (v e.target.1 · y) =
      changeOfFrame e.source.1 e.target.1 (e.line z) (v e.source.1 · y) ↔
        ∀ s, e.lineParts v s false y = z ^ e.tangentDegree s * e.lineParts v s true y := by
    rw [e.eq_changeOfFrame_iff hz]
    refine forall_congr' fun s => ?_
    simp [lineParts, tangentSign, sideEnd]
  refine ⟨fun hv => ⟨fun s => ⟨fun b y => ⟨fun h => ?_, fun h => ?_⟩, fun y z hz h => ?_,
    fun b k => ?_⟩, fun σ hσ => funext₂ fun i y => ?_⟩, fun hv => ⟨fun σ i y => ?_,
      fun σ τ y => e.frames_induction (x := φ y) (P := fun σ τ => (v τ · y) =
        changeOfFrame σ τ (e.line (φ y)) (v σ · y)) (fun σ => ?_) fun z hz h => ?_,
      fun σ i k => ?_⟩⟩
  · exact ((hv.1 _ _ y).1 (e.line_mem_sideEnd_iff.2 h)).const_smul _
  · exact mul_eq_zero_of_right _ ((hv.1 _ _ y).2 fun h' => e.line_mem_sideEnd_iff.1 h' h)
  · have h2 := hv.2.1 e.source.1 e.target.1 y
    rw [comp_apply, h] at h2
    exact (h1 z hz y).1 (h2 (h0 z hz false) (h0 z hz true)) s
  · exact congrArg (_ * ·) (hv.2.2 _ _ _)
  · exact (hv.1 σ i y).2 fun h => (e.exists_fst_sideEnd_eq h).elim hσ
  · obtain hσ | ⟨b, s, rfl, rfl⟩ := e.frame_cases σ i
    · exact ⟨fun h => ((e.exists_fst_sideEnd_eq h).elim hσ).elim, fun _ => by rw [hv.2 σ hσ]; rfl⟩
    · rw [e.apply_sideEnd v, comp_apply, line_mem_sideEnd_iff, not_not]
      exact ⟨fun h => (((hv.1 s).1 b y).1 h).const_smul _,
        fun h => mul_eq_zero_of_right _ (((hv.1 s).1 b y).2 h)⟩
  · rw [changeOfFrame_self]
    rfl
  · have h2 := (h1 z hz y).2 fun s => (hv.1 s).2.1 y z hz h
    rw [h]
    refine ⟨h2, ?_⟩
    rw [h2]
    refine Eq.trans ?_
      (changeOfFrame_changeOfFrame (h0 z hz false) (h0 z hz true) (h0 z hz false) _).symm
    rw [changeOfFrame_self]
    rfl
  · obtain hσ | ⟨b, s, rfl, rfl⟩ := e.frame_cases σ i
    · rw [hv.2 σ hσ]
      rfl
    · rw [e.apply_sideEnd v]
      exact congrArg (_ * ·) ((hv.1 s).2.2 b k)

/-- **The sections of the tangent bundle** along the invariant curve of a side are given by sections
of three line bundles. -/
def sectionParts (node : κ → Y × Y) (φ : Y → OnePoint ℂ) :
    tangentSections node (e.line ∘ φ) ≃ₗ[ℂ] ∀ s, lineSections node φ (e.tangentDegree s) where
  toFun v s := ⟨e.lineParts v.1 s, (e.mem_tangentSections_iff.1 v.2).1 s⟩
  map_add' v w := funext fun s => Subtype.ext (funext fun b => smul_add _ _ _)
  map_smul' c v := funext fun s => Subtype.ext (funext fun b => smul_comm (tangentSign b s) c _)
  invFun u := ⟨e.ofLineParts fun s => (u s).1, e.mem_tangentSections_iff.2
    ⟨fun s => by rw [lineParts_ofLineParts]; exact (u s).2, fun _ => e.ofLineParts_eq_zero⟩⟩
  left_inv v := Subtype.ext (e.ofLineParts_lineParts (e.mem_tangentSections_iff.1 v.2).2)
  right_inv u := funext fun s =>
    Subtype.ext (congrFun (e.lineParts_ofLineParts (u := fun s => (u s).1)) s)

end GromovWitten.ToricTriangulation.InteriorSide
