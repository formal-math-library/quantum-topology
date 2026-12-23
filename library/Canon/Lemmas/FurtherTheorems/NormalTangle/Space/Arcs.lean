/-
The classes of planar framed tangles.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.Space.Box
import Canon.Lemmas.Tangle.Ribbon.Classes

/-!
# The classes of planar framed tangles

A framed tangle in the cube that consists of the arcs of a planar framed tangle in the box has its
class. The first example are vertical strands.

## Main results

* `FurtherTheorems.FramedCurves.hasClass_of_arcs`: the class of planar arcs.
* `FurtherTheorems.FramedCurves.hasClass_of_isUpright`: the class of vertical strands.
-/

open Set TangleB
open scoped RealInnerProductSpace

noncomputable section

namespace FurtherTheorems.FramedCurves

open HigherFusion.Ribbon (toBox)

variable {a b : List Bool} {M : FramedCurves 1 a b} {g : FramedHom a b} {m : ℕ}
  {T : FramedTangleB m 0}

theorem toCube_symm_of_planar {p : ℝ × ℝ × ℝ} (hp : p.2.1 = 0) :
    toCube (toBox.symm p) = place p.1 p.2.2 := by
  refine ext_coords ?_ ?_ fun j => ?_
  · rw [toCube_height, place_height]
    rfl
  · rw [toCube_row, place_row]
    rfl
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [toCube_depth, place_depth]
    change (1 - p.2.1) / 2 = _
    rw [hp, sub_zero]

theorem toCube_injective : Function.Injective toCube := fun x y h => by
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin (1 + 2)) => x (depth 0)) h
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin (1 + 2)) => x row) h
  have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin (1 + 2)) => x height) h
  simp only [toCube_depth, toCube_row, toCube_height] at h0 h1 h2
  ext i
  fin_cases i
  · exact h1
  · change x 1 = y 1
    linarith
  · exact h2

/-- The fields of a planar arc with the velocity `d`. -/
theorem box_of_planar
    {f : EuclideanSpace ℝ (Fin (1 + 2)) × ℝ → Fin (1 + 1) → EuclideanSpace ℝ (Fin (1 + 2))}
    {y : Space × ℝ} {d : ℝ × ℝ × ℝ} (hd : d.2.1 = 0)
    (h : f (toCube y.1, y.2) = ![EuclideanSpace.single (depth 0) 1, d.1 • up 1 - d.2.2 • along 1]) :
    boxTangent f y = toBox.symm d ∧ boxFraming f y = toBox.symm (0, -1, 0) := by
  have d0 : (depth 0 : Fin (1 + 2)) = 0 := rfl
  have d1 : (row : Fin (1 + 2)) = 1 := rfl
  have d2 : (height : Fin (1 + 2)) = 2 := rfl
  have e0 : boxFrame f y 0 = !₂[0, -1 / 2, 0] := by
    rw [boxFrame, h]
    ext j
    fin_cases j <;> simp [boxVec, d0]
  have e1 : boxFrame f y 1 = !₂[-d.2.2, 0, d.1] := by
    rw [boxFrame, h]
    ext j
    fin_cases j <;> simp [boxVec, up, along, d1, d2]
  constructor
  · rw [boxTangent, e0, e1, cross]
    ext j
    fin_cases j
    · change _ = d.1
      simp [cross_apply]
      ring
    · change _ = d.2.1
      simp [cross_apply, hd]
    · change _ = d.2.2
      simp [cross_apply]
      ring
  · rw [boxFraming, e0]
    ext j
    fin_cases j
    · change _ = (0 : ℝ)
      simp
    · change _ = (-1 : ℝ)
      norm_num
    · change _ = (0 : ℝ)
      simp

theorem hasClass_of_arcs_of_width_eq (hg : g.IsClassOf T) (hW : T.width = 1) (hH : T.height = 1)
    (hT : ∀ i t, T.arcFrame i t = (0, -1, 0) ∧ (T.arc i t).2.1 = 0)
    (hM : ∀ x, x height ∈ Icc (0 : ℝ) 1 → (x ∈ M.carrier ↔
      ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, x = place (T.arc i t).1 (T.arc i t).2.2))
    (hf : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, M.frameAt (place (T.arc i t).1 (T.arc i t).2.2) =
      ![EuclideanSpace.single (depth 0) 1,
        (deriv (T.arc i) t).1 • up 1 - (deriv (T.arc i) t).2.2 • along 1]) :
    M.HasClass g := by
  have hd : ∀ i t, (deriv (T.arc i) t).2.1 = 0 := fun i t => by
    have h1 : HasDerivAt (fun t => (T.arc i t).2.1) (deriv (T.arc i) t).2.1 t :=
      ((T.arc_contDiff i).differentiable (by simp) t).hasDerivAt.snd.fst
    have h2 : (fun t => (T.arc i t).2.1) = fun _ => 0 := funext fun t => (hT i t).2
    exact h1.unique (h2 ▸ hasDerivAt_const t (0 : ℝ))
  have key := fun i t ht => box_of_planar (f := fun y => M.frameAt y.1)
    (y := (toBox.symm (T.arc i t), 0)) (hd i t)
    ((congrArg M.frameAt (toCube_symm_of_planar (hT i t).2)).trans (hf i t ht))
  refine ⟨m, 0, T, ⟨hW, hH, ?_, fun i t ht => ?_, fun j => j.elim0, fun i t ht u hu r => ?_,
    fun j => j.elim0⟩, hg⟩
  · ext p
    simp only [TangleB.carrier, mem_union, mem_iUnion, IsEmpty.exists_iff, or_false]
    constructor
    · rintro ⟨i, t, ht, rfl⟩
      have h1 : (T.arc i t).2.2 ∈ Icc (0 : ℝ) 1 := hH ▸ (T.arc_mem_closedBox i ht).2.2
      refine ⟨toBox.symm (T.arc i t), ⟨⟨?_, ?_⟩, h1⟩, toBox.apply_symm_apply _⟩
      · change toCube (toBox.symm (T.arc i t)) ∈ M.carrier
        rw [toCube_symm_of_planar (hT i t).2]
        exact (hM _ (by rwa [place_height])).2 ⟨i, t, ht, rfl⟩
      · exact ⟨(by norm_num : (-1 : ℝ) < 0).trans_le h1.1, h1.2.trans_lt one_lt_two⟩
    · rintro ⟨x, ⟨⟨hx, -⟩, hx'⟩, rfl⟩
      obtain ⟨i, t, ht, e⟩ := (hM (toCube x) hx').1 hx
      refine ⟨i, t, ht, toBox.symm.injective ?_⟩
      rw [toBox.symm_apply_apply]
      exact toCube_injective ((toCube_symm_of_planar (hT i t).2).trans e.symm)
  · rw [(key i t ht).1, real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.2 fun h => T.arc_deriv_ne_zero i t ht
      (toBox.symm.injective (h.trans (map_zero _).symm)))
  · rw [(key i t ht).2, toBox.apply_symm_apply, (hT i t).1, segment_same, mem_singleton_iff] at hu
    rintro rfl
    have h1 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hu
    simp [hd] at h1

/-- **The class of planar arcs.** -/
theorem hasClass_of_arcs (hg : g.IsClassOf T) (hH : T.height = 1)
    (hT : ∀ i t, T.arcFrame i t = (0, -1, 0) ∧ (T.arc i t).2.1 = 0)
    (hM : ∀ x, x height ∈ Icc (0 : ℝ) 1 → (x ∈ M.carrier ↔
      ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, x = place (T.width⁻¹ * (T.arc i t).1) (T.arc i t).2.2))
    (hf : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      M.frameAt (place (T.width⁻¹ * (T.arc i t).1) (T.arc i t).2.2) =
        ![EuclideanSpace.single (depth 0) 1, (T.width⁻¹ * (deriv (T.arc i) t).1) • up 1 -
          (deriv (T.arc i) t).2.2 • along 1]) :
    M.HasClass g := by
  have hr := FramedTangleB.isRescaling_rescale T
    (FramedTangleB.isIncrDiffeo_const_mul (inv_pos.2 T.width_pos)) isIncrDiffeo_id (mul_zero _) rfl
  refine hasClass_of_arcs_of_width_eq (hg.of_freeEndIsotopic hr.isotopic.freeEndIsotopic)
    (inv_mul_cancel₀ T.width_pos.ne') hH (fun i t => ⟨?_, (hT i t).2⟩) hM fun i t ht => ?_
  · change (_ * (T.arcFrame i t).1, (T.arcFrame i t).2.1, _ * (T.arcFrame i t).2.2) = _
    rw [(hT i t).1, mul_zero, mul_zero]
  · have h1 := ((T.arc_contDiff i).differentiable (by simp) t).hasDerivAt
    have h2 : HasDerivAt (fun t => (T.arc i t).1) (deriv (T.arc i) t).1 t := h1.fst
    have h3 : deriv (fun t => (T.width⁻¹ * (T.arc i t).1, (T.arc i t).2)) t =
        (T.width⁻¹ * (deriv (T.arc i) t).1, (deriv (T.arc i) t).2) :=
      ((h2.const_mul T.width⁻¹).prodMk h1.snd).deriv
    refine (hf i t ht).trans ?_
    change _ = ![_, (deriv (fun t => (T.width⁻¹ * (T.arc i t).1, (T.arc i t).2)) t).1 • _ -
      (deriv (fun t => (T.width⁻¹ * (T.arc i t).1, (T.arc i t).2)) t).2.2 • _]
    rw [h3]

/-- **Vertical strands.** -/
theorem hasClass_of_isUpright {M : FramedCurves 1 a a} (h : M.framing.IsUpright univ) :
    M.HasClass (FramedHom.strands a) := by
  set W := (FramedTangleB.strands a).width
  have hW : 0 < W := (FramedTangleB.strands a).width_pos
  have hp : StrictMono fun i : Fin a.length => W⁻¹ * (1 / 2 + (i : ℕ)) := fun i j hij => by
    have h1 : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast hij
    exact mul_lt_mul_of_pos_left (by linarith) (inv_pos.2 hW)
  obtain ⟨U, hU⟩ := exists_runs_univ (k := 1) hp fun i => by
    have h1 := Curve.offset_mem (c := 1 / 2) (by norm_num) (by norm_num) i
    exact ⟨mul_pos (inv_pos.2 hW) h1.1, by rw [inv_mul_lt_iff₀ hW, mul_one]; exact h1.2⟩
  refine HasClass.of_isIsotopic (M := U) ?_
    (isIsotopic_of_isUpright ((hU.isStandard hp).isUpright fun x hx => U.frameAt_eq hx) h)
  have hA : ∀ i, (FramedTangleB.strands a).arc i = Curve.strand (1 / 2 + (i : ℕ)) 1 (a.get i) :=
    fun _ => rfl
  refine hasClass_of_arcs (T := FramedTangleB.strands a) ⟨_, rfl⟩ rfl (fun _ _ => ⟨rfl, rfl⟩)
    (fun x hx => (hU x trivial).1.trans (exists_congr fun i => ?_)) fun i t ht => ?_
  · rw [hA]
    constructor
    · intro e
      refine ⟨if a.get i then 1 - x height else x height, ?_, e.trans ?_⟩
      · cases a.get i
        · exact hx
        · exact ⟨sub_nonneg.2 hx.2, sub_le_self _ hx.1⟩
      · change _ = place (W⁻¹ * (1 / 2 + (i : ℕ))) _
        congr 1
        cases a.get i <;> simp [Curve.strand]
    · rintro ⟨t, -, rfl⟩
      rw [place_height]
      rfl
  · rw [hA, Curve.deriv_strand]
    refine ((hU _ trivial).2 i ?_).trans (funext fun j => ?_)
    · rw [place_height]
      rfl
    · induction j using Fin.lastCases with
      | last =>
        rw [signFrame_row]
        change _ = (W⁻¹ * 0) • up 1 - (if a.get i then (-1 : ℝ) else 1) • along 1
        cases a.get i <;> simp [along]
      | cast j =>
        obtain rfl : j = 0 := Subsingleton.elim _ _
        exact signFrame_depth _ 0

end FurtherTheorems.FramedCurves
