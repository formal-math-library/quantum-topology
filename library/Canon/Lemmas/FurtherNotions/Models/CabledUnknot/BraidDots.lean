/-
Dots pass through all braid cobordisms.
-/
import Canon.Lemmas.FurtherNotions.Models.Shapes.DotsThrough
import Canon.Lemmas.Lasagna.CableBraid.Reduction.BraidStack
import Canon.Lemmas.Lasagna.CableBraid.Reduction.BraidFrames

/-!
# Dots pass through braids

A dot on a strand before a braid cobordism of a cable is the dot on the image of the strand after
it.  A braid may be made flat at its ends, where it continues by identity layers.

## Main results

* `Lasagna.Theory.totalMap_comp_strandDot_of_isBraid`: dots and braid cobordisms.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {T : Knot.Tube L}
  {R : Type} [CommRing R] {N : ℕ} {k : (Fin m → ℕ) × (Fin m → ℕ)} {p : ℤ × ℤ}

open Shape in
/-- Dots pass through the diagram of a flat braid. -/
theorem Theory.exists_flatBraid_strandDot (A : Theory.{0} R N) (T : Knot.Tube L) {σ : CablePerm k}
    {γ : Strand k → ℝ → ℂ} (hflat : IsFlatBraid σ γ) :
    ∃ B : Diagram (fun _ : Unit => cable T k) (cable T k),
      (∀ x, (B.ball ()).toFun x = (1 / 2 : ℝ) • x) ∧
      B.surface.HasShape T (strands k γ (Icc (1 / 2) 1)) ∧
      ∀ (a : Strand k) {p : ℤ × ℤ}, Even p.1 → ∀ x : A.space roundUnknot p,
        A.totalMap B ∘ₗ A.strandDot T a x = A.strandDot T (σ.onStrands a) x ∘ₗ A.totalMap B := by
  obtain ⟨hlow, hhigh, hinj⟩ := flatBraid_rest hflat
  have hkeep : ∀ a, (σ.onStrands a).1 = a.1 ∧ (σ.onStrands a).direction = a.direction :=
    fun a => ⟨(BraidShell.onStrands_fst σ a).1, CablePerm.direction_onStrands σ a⟩
  let w₂ : Strand k → ℝ → ℂ := fun a ρ => γ a (ρ / (1 / 2))
  have hγ := hflat.1.1
  have hw₂ : ∀ a, ContDiff ℝ ∞ (w₂ a) := fun a => (hγ a).comp (contDiff_id.div_const _)
  have hw₂v : ∀ a ρ, ρ ≤ 1 / 4 → w₂ a ρ = a.point := fun a ρ h =>
    (hlow a _ (by rw [div_le_iff₀ (by norm_num)]; linarith)).1
  have hw₂d : ∀ a ρ, deriv (w₂ a) ρ = (2 : ℝ) • deriv (γ a) (ρ / (1 / 2)) := fun a ρ => by
    have h := ((hγ a).differentiable (by simp) (ρ / (1 / 2))).hasDerivAt.scomp ρ
      ((hasDerivAt_id ρ).div_const (1 / 2 : ℝ))
    show deriv (γ a ∘ fun x => id x / (1 / 2)) ρ = _
    rw [h.deriv]
    norm_num
  have hw₂1 : ∀ a, w₂ a 1 = (σ.onStrands a).point := fun a => (hhigh a _ (by norm_num)).1
  obtain ⟨B, hB, sB⟩ := exists_strandDiagram T (r := 1 / 2) ⟨by norm_num, by norm_num⟩ γ hγ
    σ.onStrands hkeep (fun a => (hlow a _ le_rfl).1)
    (fun a => (hhigh a _ le_rfl).1) fun a c ρ _ => hinj a c ρ
  obtain ⟨B₁, hB₁, sB₁⟩ := exists_strandDiagram T (r := 1 / 4) ⟨by norm_num, by norm_num⟩ γ hγ
    σ.onStrands hkeep (fun a => (hlow a _ (by norm_num)).1)
    (fun a => (hhigh a _ le_rfl).1) fun a c ρ _ => hinj a c ρ
  obtain ⟨B₂, hB₂, sB₂⟩ := exists_strandDiagram T (r := 1 / 4) ⟨by norm_num, by norm_num⟩ w₂ hw₂
    σ.onStrands hkeep (fun a => hw₂v a _ le_rfl) hw₂1
    fun a c ρ _ => hinj a c _
  obtain ⟨Y, hY, sY⟩ := exists_strandDiagram T (r := 1 / 8) ⟨by norm_num, by norm_num⟩ w₂ hw₂
    σ.onStrands hkeep (fun a => hw₂v a _ (by norm_num)) hw₂1
    fun a c ρ _ => hinj a c _
  have h12 : scale (1 / 2) (strands k γ (Icc (1 / 2) 1)) =
      strands k w₂ (Icc (1 / 4) (1 / 2)) := by
    rw [scale_strands (by norm_num) _ _ fun a => (hγ a).differentiable (by simp),
      image_mul_left_Icc' (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num
    rfl
  have hout : strands k w₂ (Icc (1 / 2) 1) = strands k (constPath k) (Icc (1 / 2) 1) :=
    strands_eq_const_of_rest σ.onStrands hkeep fun a ρ hρ => by
      obtain ⟨h1, h2⟩ := hhigh a (ρ / (1 / 2))
        (by rw [le_div_iff₀ (by norm_num)]; linarith [hρ.1])
      exact ⟨h1, by rw [hw₂d, h2, smul_zero]⟩
  refine ⟨B, hB, sB, fun a p hp x => ?_⟩
  refine A.totalMap_comp_strandDot hB sB hB₁ ?_ hB₂ ?_ hY ?_ (hkeep a).1
    (hγ a).continuous.continuousOn (hlow a _ le_rfl).1 (hhigh a _ le_rfl).1
    (fun ρ hρ => ⟨_, a, ρ, hρ, 1, one_pos, rfl⟩) hp x
  · convert sB₁ using 1
    rw [scale_strands_const k (by norm_num), ← strands_eq_const_of_rest (Equiv.refl _)
      (fun _ => ⟨rfl, rfl⟩) (w := γ) fun c ρ hρ =>
        hlow c ρ (by linarith [hρ.2]), union_comm]
    norm_num
    rw [strands_Icc_union k (by norm_num) (by norm_num)]
  · convert sB₂ using 1
    rw [h12, ← hout, union_comm, strands_Icc_union k (by norm_num) (by norm_num)]
  · convert sY using 1
    rw [h12, scale_strands_const k (by norm_num), ← hout, ← strands_eq_const_of_rest (Equiv.refl _)
      (fun _ => ⟨rfl, rfl⟩) (w := w₂) fun c ρ hρ => ⟨hw₂v c ρ (by linarith [hρ.2]), by
        rw [hw₂d, (hlow c _ (by rw [div_le_iff₀ (by norm_num)]; linarith [hρ.2])).2, smul_zero]⟩]
    norm_num
    rw [union_comm (strands k w₂ (Icc (1 / 4) (1 / 2))), strands_Icc_union k (by norm_num)
      (by norm_num), union_comm, strands_Icc_union k (by norm_num) (by norm_num)]

/-- Braid cobordisms of paths with equal values have equal maps. -/
theorem Theory.totalMap_eq_of_sameBraidValue {A : Theory.{0} R N} {b b' : CableBraid k}
    (h : A.SameBraidValue T b.path b'.path)
    {E E' : Diagram (fun _ : Unit => cable T k) (cable T k)} (hE : E.IsBraid T b)
    (hE' : E'.IsBraid T b') : A.totalMap E = A.totalMap E' := by
  refine DirectSum.linearMap_ext R fun d => LinearMap.ext fun v => ?_
  have e := congrFun (congrFun (h E E' hE.isBraidDiagram hE'.isBraidDiagram) d) v
  rw [LinearMap.comp_apply, LinearMap.comp_apply, DirectSum.lof_eq_of, A.totalMap_of, A.totalMap_of]
  exact e

/-- **A dot before a braid cobordism** is the dot on the image strand after it. -/
theorem Theory.totalMap_comp_strandDot_of_isBraid (A : Theory.{0} R N) {b : CableBraid k}
    {E : Diagram (fun _ : Unit => cable T k) (cable T k)} (hE : E.IsBraid T b) (a : Strand k)
    (hp : Even p.1) (x : A.space roundUnknot p) :
    A.totalMap E ∘ₗ A.strandDot T a x =
      A.strandDot T (b.perm.onStrands a) x ∘ₗ A.totalMap E := by
  have hflat := b.isBraidPath.isFlatBraid_flattenPath
  obtain ⟨B, hB, sB, h⟩ := A.exists_flatBraid_strandDot T hflat
  rw [Theory.totalMap_eq_of_sameBraidValue (b' := ⟨b.perm, flattenPath b.path, hflat.1⟩)
    (Theory.sameBraidValue_flattenPath b.isBraidPath) hE (Shape.isBraid_of_hasShape T _ hB sB)]
  exact h a hp x

end Lasagna

end
