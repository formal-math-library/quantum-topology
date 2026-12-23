/-
Diagrams with one ball cut at a centred sphere.
-/
import Canon.Models.StatementNotions.Shapes.Compose
import Canon.Lemmas.Lasagna.Cutting.Diagram
import Canon.Lemmas.Lasagna.EmptyFilling
import Canon.Lemmas.Lasagna.Twist.Basic

/-!
# Cutting shells at a centred sphere

A diagram with one centred ball whose surface crosses a larger centred sphere along a framed link
is the composite of the part inside and the part outside.  If one of the parts is a cylinder and
the algebra ignores the framings, the map is that of the other part.

## Main results

* `Lasagna.Theory.totalMap_eq_comp_of_isInsertion`: insertions compose.
* `Lasagna.Diagram.exists_cut`: the two parts and the composite.
* `Lasagna.Theory.IgnoresFraming.totalMap_eq_id`: a cylinder gives the identity.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set Function

noncomputable section

namespace Lasagna

universe v w

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {R : Type w} [CommRing R] {N : ℕ} {K K' M : SphereLink}

/-- **Insertions compose.** -/
theorem Theory.totalMap_eq_comp_of_isInsertion (A : Theory.{v} R N)
    (D₁ : Diagram (fun _ : Unit => K) M) (D₂ : Diagram (fun _ : Unit => M) K')
    (D : Diagram (fun _ : Unit => K) K')
    (hins : IsInsertion D₁ D₂.asOption.ball D₂.asOption.surface D.asSum.ball D.asSum.surface) :
    A.totalMap D = A.totalMap D₂ ∘ₗ A.totalMap D₁ := by
  refine DirectSum.linearMap_ext R fun d => LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, totalMap_of]
  have key := A.evaluate_comp' D₁ D₂.asOption D.asSum hins (fun _ => d)
    (fun e : Empty => e.elim) (fun _ => x) fun e => e.elim
  let _ := sumOrder Unit Empty
  let _ := optionOrder Empty
  have : Subsingleton (Unit ⊕ Empty) := (Equiv.sumEmpty Unit Empty).subsingleton
  have : Subsingleton (Option Empty) := (Equiv.ofUnique (Option Empty) Unit).subsingleton
  rw [A.of_evaluate_eq_of_same D D.asSum (Equiv.sumEmpty Unit Empty).symm
      (fun i => match i with | .inl () => rfl) rfl rfl d x rfl HEq.rfl,
    A.of_evaluate_eq_of_same D₂ D₂.asOption (Equiv.ofUnique Unit (Option Empty))
      (fun i => match i with | none => rfl) rfl rfl (D₁.surface.degree N fun _ => d)
      (A.evaluate D₁ (fun _ => d) fun _ => x) rfl HEq.rfl] at key
  exact key

/-- **A cylinder gives the identity** when the framing of its link is ignored. -/
theorem Theory.IgnoresFraming.totalMap_eq_id {A : Theory.{v} R N} (h : A.IgnoresFraming K)
    {E : Diagram (fun _ : Unit => K) K} (hE : E.IsCylinder) : A.totalMap E = LinearMap.id := by
  refine DirectSum.linearMap_ext R fun d => LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, LinearMap.id_apply, totalMap_of]
  exact h E hE d x

/-- **A diagram cut at a centred sphere**: the part inside, scaled to the unit ball, and the part
outside. -/
theorem Diagram.exists_cut (A : Theory.{v} R N) (E : Diagram (fun _ : Unit => K) K') {r ρ : ℝ}
    (hr : 0 < r) (hrρ : r < ρ) (hρ : ρ < 1)
    (hb : ∀ p ∈ closedBall (0 : E4) 1, (E.ball ()).toFun p = r • p)
    (hM : E.surface.Crosses (Ball.affine 0 ρ (hr.trans hrρ)) M) :
    ∃ (D₁ : Diagram (fun _ : Unit => K) M) (D₂ : Diagram (fun _ : Unit => M) K'),
      A.totalMap E = A.totalMap D₂ ∘ₗ A.totalMap D₁ ∧
      (∀ p ∈ closedBall (0 : E4) 1, (D₁.ball ()).toFun p = (r / ρ) • p) ∧
      (∀ p, (D₂.ball ()).toFun p = ρ • p) ∧
      (fun x : E4 => ρ • x) '' D₁.surface.carrier = {x | x ∈ E.surface.carrier ∧ ‖x‖ ≤ ρ} ∧
      Prod.map (tangentMap (𝓡 4) (𝓡 4) fun x : E4 => ρ • x)
          (tangentMap (𝓡 4) (𝓡 4) fun x : E4 => ρ • x) '' D₁.surface.frames =
        {q | q ∈ E.surface.frames ∧ ‖q.1.proj‖ ≤ ρ} ∧
      tangentMap (𝓡 4) (𝓡 4) (fun x : E4 => ρ • x) '' D₁.surface.normal =
        {v | v ∈ E.surface.normal ∧ ‖v.proj‖ ≤ ρ} ∧
      D₂.surface.carrier = {x | x ∈ E.surface.carrier ∧ ρ ≤ ‖x‖} ∧
      D₂.surface.frames = {q | q ∈ E.surface.frames ∧ ρ ≤ ‖q.1.proj‖} ∧
      D₂.surface.normal = {v | v ∈ E.surface.normal ∧ ρ ≤ ‖v.proj‖} := by
  have hρ0 : 0 < ρ := hr.trans hrρ
  set b := Ball.affine 0 ρ hρ0 with hbdef
  have hbf : b.toFun = fun x : E4 => ρ • x := funext fun x => by simp [b, Ball.affine]
  have himg : ∀ x : E4, x ∈ b.image ↔ ‖x‖ ≤ ρ := fun x => by
    rw [Ball.image, hbf]
    refine ⟨?_, fun h => ⟨ρ⁻¹ • x, ?_, smul_inv_smul₀ hρ0.ne' x⟩⟩
    · rintro ⟨y, hy, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg hρ0.le]
      exact mul_le_of_le_one_right hρ0.le (mem_closedBall_zero_iff.1 hy)
    · rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hρ0.le]
      exact (inv_mul_le_iff₀ hρ0).2 (by simpa using h)
  have hopen : ∀ x : E4, x ∉ b.toFun '' Metric.ball 0 1 ↔ ρ ≤ ‖x‖ := fun x => by
    rw [hbf, ← not_lt, not_iff_not]
    refine ⟨?_, fun h => ⟨ρ⁻¹ • x, ?_, smul_inv_smul₀ hρ0.ne' x⟩⟩
    · rintro ⟨y, hy, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg hρ0.le]
      exact mul_lt_of_lt_one_right hρ0 (mem_ball_zero_iff.1 hy)
    · rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hρ0.le]
      exact (inv_mul_lt_iff₀ hρ0).2 (by simpa using h)
  have hin : ∀ x ∈ (E.ball ()).image, x ∈ b.toFun '' Metric.ball 0 1 := fun x hx => by
    obtain ⟨p, hp, rfl⟩ := hx
    by_contra hn
    rw [hopen, hb p hp, norm_smul, Real.norm_of_nonneg hr.le] at hn
    linarith [mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 hp)]
  obtain ⟨D₁, D₂, ⟨hins₁, -, hins₂⟩, hb₂, -, hc₂, hf₂, hn₂, hc₁, hf₁, hn₁⟩ :=
    E.asSum.exists_insertion_of_crosses b M
      (fun x hx => mem_ball_zero_iff.2 (((himg x).1 hx).trans_lt hρ)) (fun _ x hx => hin x hx)
      (fun e => e.elim) hM
  let D₂' : Diagram (fun _ : Unit => M) K' :=
    { ball := fun _ => D₂.ball none
      surface := D₂.surface
      disjoint' := fun i j h => absurd (Subsingleton.elim i j) h
      inter_image' := fun _ => D₂.inter_image' none
      crosses' := fun _ => D₂.crosses' none
      image_subset' := fun _ => D₂.image_subset' none
      carrier_subset' := D₂.carrier_subset'
      crosses_standard' := D₂.crosses_standard'
      boundary_eq' := by
        rw [D₂.boundary_eq']
        refine congrArg (fun s : Set E4 => Ball.standard.sphereMap '' K'.carrier ∪ s) ?_
        ext x
        simp only [mem_iUnion]
        exact ⟨fun ⟨i, h⟩ => match i, h with | none, h => ⟨(), h⟩, fun ⟨_, h⟩ => ⟨none, h⟩⟩ }
  refine ⟨D₁, D₂', A.totalMap_eq_comp_of_isInsertion D₁ D₂' E ⟨hins₁, fun e => e.elim, hins₂⟩,
    fun p hp => ?_, fun p => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := hins₁ () p hp
    rw [hb₂, hbf] at h
    have h' : r • p = ρ • (D₁.ball ()).toFun p := (hb p hp).symm.trans h
    rw [div_eq_inv_mul, ← smul_smul, h', inv_smul_smul₀ hρ0.ne']
  · show (D₂.ball none).toFun p = ρ • p
    rw [hb₂, hbf]
  · rw [← hbf, hc₁]
    exact Set.ext fun x => and_congr_right fun _ => himg x
  · rw [← hbf, hf₁]
    exact Set.ext fun x => and_congr_right fun _ => himg _
  · rw [← hbf, hn₁]
    exact Set.ext fun x => and_congr_right fun _ => himg _
  · exact hc₂.trans (Set.ext fun x => and_congr_right fun _ => hopen x)
  · exact hf₂.trans (Set.ext fun x => and_congr_right fun _ => hopen _)
  · exact hn₂.trans (Set.ext fun x => and_congr_right fun _ => hopen _)

end Lasagna

end
