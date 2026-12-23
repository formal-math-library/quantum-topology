/-
A simple loop of a curve diagram run backwards.
-/
import Canon.Lemmas.FurtherNotions.Bracelet.TautLoop

/-!
# Loops run backwards

* `FurtherNotions.Bracelet.exists_reversed`: a simple loop run backwards is a simple loop with the same
  points.
-/

open Set
open Manifold (velocity)
open scoped Manifold ContDiff

namespace FurtherNotions.Bracelet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] {P : Finset S} {L R : CurveDiagram I S P} {i : Fin L.nL}

/-- Two times differ by whole turns if and only if the opposite times do. -/
theorem fract_neg_eq_fract_neg_iff {a b : ℝ} :
    Int.fract (-a) = Int.fract (-b) ↔ Int.fract a = Int.fract b := by
  have h : ∀ {a b : ℝ}, Int.fract a = Int.fract b → Int.fract (-a) = Int.fract (-b) :=
    fun {a b} h => by
      obtain ⟨m, hm⟩ := Int.fract_eq_fract.1 h
      exact Int.fract_eq_fract.2 ⟨-m, by push_cast; linarith⟩
  exact ⟨fun h1 => by simpa using h h1, h⟩

omit [Fact (Module.finrank ℝ E = 2)] in
/-- A loop run backwards is a loop. -/
theorem isLoopCurve_neg {c : ℝ → S} (hc : IsLoopCurve I P c) :
    IsLoopCurve I P fun r => c (-r) := by
  have hv : ∀ r, velocity I (fun r => c (-r)) r = -velocity I c (-r) := fun r => by
    have h := velocity_comp_mul_add (I := I) (a := -1) (b := 0) (x := r)
      (hc.contMDiff.mdifferentiable (by simp) _)
    simpa using h
  refine ⟨hc.contMDiff.comp contDiff_neg.contMDiff, fun r => ?_, fun r => ?_, fun r => hc.mem _,
    fun a b d hab had => ?_, fun a b hne hab => ?_⟩
  · rw [hv]
    exact neg_ne_zero.2 (hc.velocity_ne_zero _)
  · rw [← hc.periodic (-(r + 1))]
    congr 1
    ring
  · simpa only [fract_neg_eq_fract_neg_iff] using hc.simple _ _ _ hab had
  · rw [hv, hv]
    have h := hc.transverse _ _ (mt fract_neg_eq_fract_neg_iff.1 hne) hab
    rw [LinearIndependent.pair_iff] at h ⊢
    intro s t hst
    obtain ⟨h1, h2⟩ := h (-s) (-t) (by simpa using hst)
    exact ⟨neg_eq_zero.1 h1, neg_eq_zero.1 h2⟩

/-- A loop is trivial if the reversed loop is. -/
theorem isTrivialComponent_of_reversed {i' : Fin R.nL}
    (h : ∀ r, R.path (.inr i') r = L.path (.inr i) (-r)) (hR : R.IsTrivialComponent (.inr i')) :
    L.IsTrivialComponent (.inr i) := by
  obtain ⟨F, x, hF, hF', ⟨hP, hx⟩, hper⟩ := hR
  refine ⟨fun p => F (p.1, -p.2), x, hF.comp (by fun_prop) fun p hp => ⟨hp.1, trivial⟩,
    fun s _ => ⟨?_, (hF' _ trivial).2⟩, ⟨fun t ht s _ => ?_, fun _ => hx rfl⟩, fun t s => ?_⟩
  · exact (hF' _ trivial).1.trans ((h _).trans (congrArg _ (neg_neg s)))
  · have h1 : F (t, Int.fract (-s)) = F (t, -s) := by
      rw [← Int.self_sub_floor, ← mul_one ((⌊-s⌋ : ℤ) : ℝ)]
      exact (hper t).sub_int_mul_eq _
    have h2 := hP t ht _ ⟨Int.fract_nonneg (-s), Int.fract_lt_one _⟩
    rwa [h1] at h2
  · change F (t, -(s + 1)) = F (t, -s)
    have h1 : F (t, -(s + 1) + 1) = F (t, -(s + 1)) := hper t _
    rw [← h1]
    congr 2
    ring

/-- **A simple loop run backwards** is a simple loop with the same points. -/
theorem exists_reversed (hL : L.IsLoop) (h : L.IsSimple) (i : Fin L.nL) :
    ∃ R : CurveDiagram I S P, R.IsLoop ∧ R.IsSimple ∧ R.support = L.support ∧
      ∀ i' r, R.path (.inr i') r = L.path (.inr i) (-r) := by
  obtain ⟨hc, hcr⟩ := isLoopCurve_path hL i
  have h0 : doublePoints (fun r => L.path (.inr i) (-r)) = ∅ := by
    rw [← subset_empty_iff, ← h.1, hcr]
    rintro x ⟨a, b, hab, ha, hb⟩
    exact ⟨-a, -b, mt fract_neg_eq_fract_neg_iff.1 hab, ha, hb⟩
  obtain ⟨R, hR, hRp⟩ := (isLoopCurve_neg hc).exists_diagram (h0 ▸ finite_empty)
  let i' : Fin R.nL := ⟨0, by rw [hR.2]; exact one_pos⟩
  refine ⟨R, hR, ⟨?_, ?_⟩, ?_, fun i' r => congrFun (hRp i') r⟩
  · rw [(isLoopCurve_path hR i').2, hRp, h0]
  · rintro (j | j) hj
    · exact absurd j.2 (by simp [hR.1])
    · exact h.2 _ (isTrivialComponent_of_reversed (fun r => congrFun (hRp j) r) hj)
  · rw [support_eq_range hR i', support_eq_range hL i, hRp]
    exact (Equiv.neg ℝ).surjective.range_comp (L.path (.inr i))

end FurtherNotions.Bracelet
