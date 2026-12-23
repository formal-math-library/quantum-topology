/-
Changes of the framing of a tangle.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Units

/-!
# Changing the framing of a tangle

## Main statements

* `FurtherTheorems.FramedCurves.isIsotopic_of_frames`: two framings of the same curves are isotopic if
  the straight segments between them consist of framings.
-/

open Set Filter Topology HigherBord
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherTheorems.FramedCurves

variable {k : ℕ} {a b : List Bool} {M : FramedCurves k a b}
  {T : Set (EuclideanSpace ℝ (Fin (k + 2)) × ℝ)}
  {f : EuclideanSpace ℝ (Fin (k + 2)) × ℝ → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))}

theorem signFrame_eq_of_linearIndependent {s t : Bool}
    (h : LinearIndependent ℝ fun j : Fin (k + 1) =>
    (1 - 1 / 2 : ℝ) • (signFrame s j : EuclideanSpace ℝ (Fin (k + 2))) + (1 / 2 : ℝ) • signFrame t
    j) :
    s = t := by
  by_contra hst
  refine h.ne_zero (Fin.last k) ?_
  rw [signFrame_row, signFrame_row, smul_smul, smul_smul, ← add_smul]
  refine smul_eq_zero_of_left ?_ _
  cases s <;> cases t <;> first | exact absurd rfl hst | norm_num

/-- **Changing the bases.**  Two framings that are joined by straight segments of framings are
isotopic. -/
theorem isIsotopic_of_frames (hT : IsFamily a b T f) {u : ℝ} (hS : ∀ x, (x, u) ∈ T ↔ x ∈ M.carrier)
    (h : ∀ x ∈ M.carrier, ∀ s ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ fun j => (1 - s) • M.frameAt x j + s • f (x, u) j) :
    M.IsIsotopic (hT.curves u) := by
  set σ := Real.smoothTransition
  have hσ : Continuous σ := Real.smoothTransition.continuous
  have hσm : ∀ v, σ v ∈ Icc (0 : ℝ) 1 := fun v =>
    ⟨Real.smoothTransition.nonneg v, Real.smoothTransition.le_one v⟩
  have hM := M.isFamily_still
  have hK := hT.comp_time (σ := fun _ => u) contDiff_const
  have hKM : {y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ | (y.1, u) ∈ T} = M.still := by
    ext y
    exact hS y.1
  rw [hKM] at hK
  let F : EuclideanSpace ℝ (Fin (k + 2)) × ℝ → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2)) :=
    fun y j =>
    (1 - σ y.2) • M.frameAt y.1 j + σ y.2 • f (y.1, u) j
  have hends : ∀ {s : Set ℝ} {w : List Bool} (v : ℝ),
      IsStandard {x | (x, v) ∈ M.still} (fun x => M.frameAt x) s w →
      IsStandard {x | (x, v) ∈ M.still} (fun x => f (x, u)) s w →
      IsStandard {x | (x, v) ∈ M.still} (fun x => F (x, v)) s w := fun {s w} v h1 h2 => by
    refine h1.congr fun x hx => ⟨Iff.rfl, fun hxM => ?_⟩
    obtain ⟨i, hi⟩ := ((h1.sameRow (y := x) (fun _ => rfl) hx hx).2 hxM).2
    obtain ⟨j, hj⟩ := ((h2.sameRow (y := x) (fun _ => rfl) hx hx).2 hxM).2
    have h3 := h x hxM (1 / 2) (by norm_num)
    rw [hi, hj] at h3
    obtain rfl := signFrame_eq_of_linearIndependent h3
    funext j'
    simp only [F, hi, hj, ← add_smul, sub_add_cancel, one_smul]
  have hF : IsFamily a b M.still F := by
    refine ⟨hM.isClosed, hM.mem_Ioo, fun y hy => ⟨(hM.framed y hy).submersive, ?_,
      h y.1 hy _ (hσm _), fun j e he => ?_⟩, fun v => hends v (hM.bottom v) (hK.bottom v),
      fun v => hends v (hM.top v) (hK.top v)⟩
    · have h1 := continuousWithinAt_pi.1 (hM.framed y hy).continuousWithinAt
      have h2 := continuousWithinAt_pi.1 (hK.framed y hy).continuousWithinAt
      have h3 :
        ContinuousWithinAt (fun y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ => σ y.2) M.still y :=
        (hσ.comp continuous_snd).continuousWithinAt
      exact continuousWithinAt_pi.2 fun j =>
        ((continuousWithinAt_const.sub h3).smul (h1 j)).add (h3.smul (h2 j))
    · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        (hM.framed y hy).inner_eq_zero j he, (hK.framed y hy).inner_eq_zero j he, mul_zero,
        mul_zero,
        add_zero]
  refine hF.isIsotopic ⟨fun x => Iff.rfl, fun x hx => ?_⟩ ⟨fun x => (hS x).symm, fun x hx => ?_⟩
  · rw [← M.frameAt_eq hx]
    funext j
    simp [F, σ]
  · change F (x, 1) = f (x, u)
    funext j
    simp [F, σ]

end FurtherTheorems.FramedCurves
