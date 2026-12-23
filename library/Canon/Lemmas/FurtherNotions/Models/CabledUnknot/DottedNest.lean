/-
Nested round spheres with one dot each.
-/
import Canon.Lemmas.FurtherNotions.Models.CabledUnknot.RoundSpheres
import Canon.Lemmas.FurtherNotions.Models.Twist.Neck.Composite
import Canon.Lemmas.FurtherNotions.Models.Twist.Neck.SphereValue
import Canon.Lemmas.Lasagna.TwoHandle.Neck.ChartBalls

/-!
# Nested spheres with dots

In `KhR₂` a closed diagram that consists of nested round spheres with one dot each has the value of
the empty diagram: the innermost sphere may be taken out.

## Main results

* `FurtherNotions.evaluate_dottedNest`: the value.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set
open Lasagna Lasagna.TubeNeck

noncomputable section

namespace FurtherNotions

variable {k : Type} [Field k] {A : Theory.{0} k 2}
  {x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)}

/-- **Nested spheres with one dot each** have the value of the empty diagram. -/
theorem evaluate_dottedNest (hx : A.IsDot x) {ι : Type} [Fintype ι] [LinearOrder ι]
    (D : Diagram (fun _ : ι => roundUnknot) emptySphereLink) {r : ι → ℝ}
    (hr : ∀ i, r i ∈ Ioo (0 : ℝ) (1 / 2)) (hsep : ∀ i j, r i ≤ r j → i = j ∨ 3 * r i ≤ r j)
    (hb : ∀ i, ∀ y ∈ (D.ball i).image, 2 / 3 * r i < ‖y‖ ∧ ‖y‖ < 2 * r i)
    (hinter : ∀ i, (D.ball i).image ∩ roundSphere (r i) = (D.ball i).toFun '' flatDisc)
    (hc : D.surface.carrier =
      (⋃ i, roundSphere (r i)) \ ⋃ i, (D.ball i).toFun '' Metric.ball 0 1) :
    DirectSum.of (fun q => A.space emptySphereLink q)
        (D.surface.degree 2 fun _ => (0, ((2 : ℕ) : ℤ) - 1))
        (A.evaluate D (fun _ => (0, ((2 : ℕ) : ℤ) - 1)) fun _ => x) = A.unitClass := by
  induction hn : Fintype.card ι generalizing ι with
  | zero =>
    have := Fintype.card_eq_zero_iff.1 hn
    obtain ⟨Z, -, hZ⟩ := D.exists_rename (L' := fun e : Empty => (e.elim : SphereLink))
      (Equiv.equivOfIsEmpty Empty ι) (fun e => e.elim)
    rw [← A.of_evaluate_noBalls Z (by rw [hZ, hc]; simp)]
    exact (A.of_evaluate_eq_of_subsingleton (Equiv.equivOfIsEmpty ι Empty) (fun i => isEmptyElim i)
      hZ (fun i => isEmptyElim i) (fun i => isEmptyElim i) fun i => isEmptyElim i).symm
  | succ n ih =>
    have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨i₀, hi₀⟩ := Finite.exists_min r
    have hr₀ : (0 : ℝ) < 2 * r i₀ := by linarith [(hr i₀).1]
    let e := Equiv.sumCompl fun i => i = i₀
    obtain ⟨D', hD'b, hD'S⟩ := D.exists_rename (L' := Sum.elim (fun _ => roundUnknot)
      fun _ => roundUnknot) e (by rintro (_ | _) <;> rfl)
    let β := Ball.affine 0 (2 * r i₀) hr₀
    have hβ : β.image = closedBall 0 (2 * r i₀) := Ball.image_affine _ _
    have hβy : ∀ y, β.toFun y = (2 * r i₀) • y := fun y => zero_add _
    have hβo : β.toFun '' Metric.ball 0 1 = Metric.ball 0 (2 * r i₀) := by
      rw [← smul_unitBall_of_pos hr₀]
      exact image_congr fun y _ => hβy y
    have hout : ∀ i, i ≠ i₀ → 3 * r i₀ ≤ r i := fun i hi =>
      (hsep i₀ i (hi₀ i)).resolve_left (Ne.symm hi)
    obtain ⟨D₁, D₃, hb₁, hc₁, hb₃, hc₃, hval⟩ := A.exists_split_off D' β
      (by
        rw [hβ]
        exact closedBall_subset_ball (by linarith [(hr i₀).2]))
      (fun j => by
        rw [hD'b, hβo]
        intro y hy
        rw [show e (.inl j) = i₀ from j.2] at hy
        exact mem_ball_zero_iff.2 (hb i₀ y hy).2)
      (fun j => by
        rw [hD'b, hβ, disjoint_left]
        intro y hy hy'
        have h1 := (hb _ y hy).1
        have h2 := hout _ j.2
        have h3 := mem_closedBall_zero_iff.1 hy'
        change 2 / 3 * r j.1 < _ at h1
        linarith)
      fun p hp => by
        rw [hD'S, hc] at hp
        obtain ⟨i, hi, -⟩ := mem_iUnion.1 hp.1
        rw [show β.sphereMap p = (2 * r i₀) • (p : Space) from hβy p, norm_smul,
          norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hr₀.le] at hi
        rcases hsep i₀ i (hi₀ i) with rfl | h <;> linarith
    -- the innermost sphere
    obtain ⟨E, hEb, hES⟩ := D₁.exists_rename (L' := fun _ : Unit => roundUnknot)
      (Equiv.ofUnique Unit {i // i = i₀}) fun _ => rfl
    have hβi : Function.Injective β.toFun := fun y z h => by
      rw [hβy, hβy] at h
      exact smul_right_injective Space hr₀.ne' h
    have hβs : β.toFun '' {y | ‖y‖ = 1 / 2 ∧ y 3 = 0} = roundSphere (r i₀) := by
      ext y
      constructor
      · rintro ⟨z, ⟨hz, hz3⟩, rfl⟩
        refine ⟨?_, ?_⟩ <;> rw [hβy]
        · rw [norm_smul, hz, Real.norm_of_nonneg hr₀.le]
          ring
        · rw [PiLp.smul_apply, hz3, smul_zero]
      · rintro ⟨hy, hy3⟩
        refine ⟨(2 * r i₀)⁻¹ • y, ⟨?_, ?_⟩, by rw [hβy, smul_inv_smul₀ hr₀.ne']⟩
        · rw [norm_smul, hy, norm_inv, Real.norm_of_nonneg hr₀.le]
          field_simp [(hr i₀).1.ne']
        · rw [PiLp.smul_apply, hy3, smul_zero]
    have himage : ∀ s ⊆ closedBall (0 : Space) 1,
        β.toFun '' ((E.ball ()).toFun '' s) = (D.ball i₀).toFun '' s := fun s hs => by
      rw [hEb, image_image]
      exact image_congr fun y hy => (hb₁ ⟨i₀, rfl⟩ y (hs hy)).symm.trans (by rw [hD'b]; rfl)
    have hE : E.IsCap := by
      constructor <;> apply hβi.image_injective
      · rw [image_inter hβi, hβs, himage _ subset_rfl,
          himage _ fun q hq => mem_closedBall_zero_iff.2 hq.1]
        exact hinter i₀
      · rw [image_sdiff hβi, hβs, himage _ ball_subset_closedBall, hES, hc₁, hD'S, hc, hβ]
        ext y
        constructor
        · rintro ⟨⟨hy, hyb⟩, hyr⟩
          obtain ⟨i, hi⟩ := mem_iUnion.1 hy
          rw [mem_closedBall_zero_iff, hi.1] at hyr
          obtain rfl : i₀ = i := (hsep i₀ i (hi₀ i)).resolve_right fun h => by
            linarith [(hr i₀).1]
          exact ⟨hi, fun h => hyb (mem_iUnion.2 ⟨i₀, h⟩)⟩
        · rintro ⟨hy, hyb⟩
          refine ⟨⟨mem_iUnion.2 ⟨i₀, hy⟩, fun h => ?_⟩, mem_closedBall_zero_iff.2 ?_⟩
          · obtain ⟨i, hi⟩ := mem_iUnion.1 h
            have hi' := (hb i y (image_mono ball_subset_closedBall hi)).1
            rw [hy.1] at hi'
            rcases hsep i₀ i (hi₀ i) with rfl | h
            · exact hyb hi
            · linarith [(hr i₀).1]
          · rw [hy.1]
            linarith
    -- the other ones
    have h₃ := ih (ι := {i // ¬i = i₀}) D₃ (r := fun i => r i) (fun i => hr i)
      (fun i j h => (hsep i j h).imp_left Subtype.ext) (fun i => by rw [hb₃, hD'b]; exact hb i)
      (fun i => by rw [hb₃, hD'b]; exact hinter i) (by
        rw [hc₃, hD'S, hc, hβo]
        ext y
        constructor
        · rintro ⟨⟨hy, hyb⟩, hyr⟩
          obtain ⟨i, hi⟩ := mem_iUnion.1 hy
          refine ⟨mem_iUnion.2 ⟨⟨i, fun h => hyr ?_⟩, hi⟩, fun h => hyb ?_⟩
          · rw [mem_ball_zero_iff, hi.1, h]
            linarith
          · obtain ⟨j, hj⟩ := mem_iUnion.1 h
            rw [hb₃, hD'b] at hj
            exact mem_iUnion.2 ⟨j, hj⟩
        · rintro ⟨hy, hyb⟩
          obtain ⟨i, hi⟩ := mem_iUnion.1 hy
          have h3 := hout i i.2
          refine ⟨⟨mem_iUnion.2 ⟨i, hi⟩, fun h => hyb ?_⟩, fun h => ?_⟩
          · obtain ⟨j, hj⟩ := mem_iUnion.1 h
            refine mem_iUnion.2 ⟨⟨j, ?_⟩, by rw [hb₃, hD'b]; exact hj⟩
            rintro rfl
            have := (hb j y (image_mono ball_subset_closedBall hj)).2
            rw [hi.1] at this
            linarith
          · rw [mem_ball_zero_iff, hi.1] at h
            linarith) (by
        have := Fintype.card_subtype_compl fun i => i = i₀
        rw [Fintype.card_subtype_eq, hn] at this
        simpa using this)
    have h₁ : DirectSum.of (fun q => A.space emptySphereLink q)
        (D₁.surface.degree 2 fun _ => (0, ((2 : ℕ) : ℤ) - 1))
        (A.evaluate D₁ (fun _ => (0, ((2 : ℕ) : ℤ) - 1)) fun _ => x) = (1 : k) • A.unitClass := by
      rw [one_smul, ← A.evaluate_cap_of_isDot hx hE]
      exact A.of_evaluate_eq_of_subsingleton (Equiv.ofUnique Unit {i // i = i₀})
        (fun i => by rw [hEb]) hES.symm (fun _ => rfl) (fun _ => rfl) fun _ => HEq.rfl
    let := sumOrder {i // i = i₀} {i // ¬i = i₀}
    let w : ∀ i, A.space (Sum.elim (fun _ : {i // i = i₀} => roundUnknot)
        (fun _ : {i // ¬i = i₀} => roundUnknot) i) (Sum.elim (fun _ => (0, ((2 : ℕ) : ℤ) - 1))
        (fun _ => (0, ((2 : ℕ) : ℤ) - 1)) i) := fun i => match i with
      | .inl _ => x
      | .inr _ => x
    rw [A.of_evaluate_eq_of_renamed D' D e (fun i y _ => by rw [hD'b]) ⟨by rw [hD'S], by rw [hD'S],
      by rw [hD'S]⟩ (by rintro (_ | _) <;> rfl) (by rintro (_ | _) <;> rfl) (v := w)
      (by rintro (_ | _) <;> exact HEq.rfl), koszulSign_eq_one (by
        rintro (_ | _) (_ | _) - - <;> exact Even.mul_left Even.zero _), hval _ _ w 1 h₁, h₃]
    simp

end FurtherNotions

end
