/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.UnitInterval

/-!
# Two copies of the plane as two half planes

Two copies of the plane are embedded as the two half planes of one plane.  Each of these embeddings
is joined to the identity by open embeddings.

## Main results

* `KTheory.HalfPlanes.isOpenEmbedding_halfPlanes`: two copies of the plane as two half planes.
* `KTheory.HalfPlanes.isOpenEmbedding_slide`: the isotopy from the identity.
-/

noncomputable section

open Set Topology Filter unitInterval

namespace KTheory.HalfPlanes

/-- Strictly increasing functions that depend continuously on a parameter give an open embedding. -/
theorem isOpenEmbedding_of_strictMono {S : Type*} [TopologicalSpace S] {g : S → ℝ → ℝ}
    (hg : Continuous fun p : S × ℝ => g p.1 p.2) (hm : ∀ s, StrictMono (g s)) :
    IsOpenEmbedding fun p : ℝ × S => (g p.2 p.1, p.2) := by
  refine .of_continuous_injective_isOpenMap ((hg.comp continuous_swap).prodMk continuous_snd)
    (fun p q h => ?_) (isOpenMap_iff_nhds_le.2 fun ⟨x, s⟩ U hU => ?_)
  · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    exact Prod.ext ((hm p.2).injective (h₁.trans (congrArg (g · q.1) h₂.symm))) h₂
  · obtain ⟨A, hA, V, hV, hAV⟩ := mem_nhds_prod_iff.1 (mem_map.1 hU)
    obtain ⟨ε, hε, hA⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hA
    rw [Real.closedBall_eq_Icc] at hA
    have hc (y : ℝ) : Continuous fun s => g s y := hg.comp (continuous_id.prodMk continuous_const)
    have h₁ : ∀ᶠ q : ℝ × S in 𝓝 (g s x, s), g q.2 (x - ε) < q.1 :=
      ((hc _).comp continuous_snd).continuousAt.eventually_lt continuous_fst.continuousAt
        (hm s (sub_lt_self x hε))
    have h₂ : ∀ᶠ q : ℝ × S in 𝓝 (g s x, s), q.1 < g q.2 (x + ε) :=
      continuous_fst.continuousAt.eventually_lt ((hc _).comp continuous_snd).continuousAt
        (hm s (lt_add_of_pos_right x hε))
    filter_upwards [h₁, h₂, continuous_snd.continuousAt.eventually_mem hV] with q h₁ h₂ h₃
    obtain ⟨y, hy, hq⟩ := intermediate_value_Icc (by linarith) (f := g q.2)
      (hg.comp (continuous_const.prodMk continuous_id)).continuousOn ⟨h₁.le, h₂.le⟩
    have h : (g q.2 y, q.2) ∈ U := hAV (mk_mem_prod (hA hy) h₃)
    rwa [hq] at h

/-- Increasing functions onto the positive and onto the negative real numbers. -/
def halfLine (k : Bool) (x : ℝ) : ℝ :=
  cond k (Real.exp x) (-Real.exp (-x))

/-- They are strictly increasing. -/
theorem strictMono_halfLine : ∀ k, StrictMono (halfLine k)
  | true => Real.exp_strictMono
  | false => fun _ _ h => neg_lt_neg (Real.exp_strictMono (neg_lt_neg h))

/-- They are continuous. -/
theorem continuous_halfLine : Continuous fun p : Bool × ℝ => halfLine p.1 p.2 := by
  refine continuous_prod_of_discrete_left.2 fun k => ?_
  cases k
  · exact (Real.continuous_exp.comp continuous_neg).neg
  · exact Real.continuous_exp

/-- Their images are disjoint. -/
theorem eq_of_halfLine_eq {k l : Bool} {x y : ℝ} (h : halfLine k x = halfLine l y) : k = l := by
  have h₁ := Real.exp_pos
  cases k <;> cases l <;> simp only [halfLine, cond_true, cond_false] at h
  · rfl
  · linarith [h₁ (-x), h₁ y]
  · linarith [h₁ x, h₁ (-y)]
  · rfl

/-- The identity of the line is joined to these functions through increasing ones. -/
def slide (k : Bool) (t : I) (x : ℝ) : ℝ :=
  (1 - t) * x + t * halfLine k x

/-- The first is the identity. -/
theorem slide_zero (k : Bool) (x : ℝ) : slide k 0 x = x := by
  simp [slide]

/-- The last is the function. -/
theorem slide_one (k : Bool) (x : ℝ) : slide k 1 x = halfLine k x := by
  simp [slide]

/-- They are strictly increasing. -/
theorem strictMono_slide (k : Bool) (t : I) : StrictMono (slide k t) := by
  intro x y h
  have h' := strictMono_halfLine k h
  have h₀ := t.2.1
  have h₁ := t.2.2
  unfold slide
  rcases h₀.eq_or_lt with h₂ | h₂
  · rw [← h₂]
    linarith
  · nlinarith [mul_pos h₂ (sub_pos.2 h'), mul_nonneg (sub_nonneg.2 h₁) (sub_pos.2 h).le]

/-- They depend continuously on the parameter. -/
theorem continuous_slide (k : Bool) : Continuous fun p : I × ℝ => slide k p.1 p.2 := by
  have h : Continuous (halfLine k) :=
    continuous_halfLine.comp (continuous_const.prodMk continuous_id)
  unfold slide
  fun_prop

/-- A complex number depends continuously on its real and imaginary part. -/
theorem continuous_complex {Z : Type*} [TopologicalSpace Z] {f g : Z → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun z => (⟨f z, g z⟩ : ℂ) :=
  Complex.equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)

variable (A B : Type*) [TopologicalSpace A] [TopologicalSpace B]

/-- The open embeddings of the plane that join the identity to an embedding as half plane. -/
theorem isOpenEmbedding_slide (k : Bool) {t : B → I} (ht : Continuous t) :
    IsOpenEmbedding fun q : (A × ℂ) × B =>
      ((q.1.1, (⟨slide k (t q.2) q.1.2.re, q.1.2.im⟩ : ℂ)), q.2) := by
  let e : (A × ℂ) × B ≃ₜ ℝ × ((A × ℝ) × B) :=
    { toFun := fun q => (q.1.2.re, ((q.1.1, q.1.2.im), q.2))
      invFun := fun p => ((p.2.1.1, ⟨p.1, p.2.1.2⟩), p.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := (continuous_snd.fst.fst.prodMk
        (continuous_complex continuous_fst continuous_snd.fst.snd)).prodMk continuous_snd.snd }
  exact e.symm.isOpenEmbedding.comp ((isOpenEmbedding_of_strictMono
    (g := fun s : (A × ℝ) × B => slide k (t s.2))
    ((continuous_slide k).comp ((ht.comp continuous_fst.snd).prodMk continuous_snd))
    fun s => strictMono_slide k (t s.2)).comp e.isOpenEmbedding)

/-- Two copies of the plane as two half planes. -/
theorem isOpenEmbedding_halfPlanes : IsOpenEmbedding fun w : ((A × Bool) × B) × ℂ =>
    ((w.1.1.1, w.1.2), (⟨halfLine w.1.1.2 w.2.re, w.2.im⟩ : ℂ)) := by
  let e : ((A × Bool) × B) × ℂ ≃ₜ ℝ × (Bool × ((A × B) × ℝ)) :=
    { toFun := fun w => (w.2.re, (w.1.1.2, ((w.1.1.1, w.1.2), w.2.im)))
      invFun := fun p => (((p.2.2.1.1, p.2.1), p.2.2.1.2), ⟨p.1, p.2.2.2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := (((continuous_snd.snd.fst.fst.prodMk continuous_snd.fst).prodMk
        continuous_snd.snd.fst.snd)).prodMk
          (continuous_complex continuous_fst continuous_snd.snd.snd) }
  let e' : ℝ × ((A × B) × ℝ) ≃ₜ (A × B) × ℂ :=
    { toFun := fun p => (p.2.1, ⟨p.1, p.2.2⟩)
      invFun := fun w => (w.2.re, (w.1, w.2.im))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_snd.fst.prodMk
        (continuous_complex continuous_fst continuous_snd.snd)
      continuous_invFun := by fun_prop }
  have h := isOpenEmbedding_of_strictMono (g := fun s : Bool × ((A × B) × ℝ) => halfLine s.1)
    (continuous_halfLine.comp (continuous_fst.fst.prodMk continuous_snd))
    fun s => strictMono_halfLine s.1
  have ho : IsOpenMap fun p : ℝ × (Bool × ((A × B) × ℝ)) => (p.1, p.2.2) :=
    IsOpenMap.id.prodMap isOpenMap_snd
  refine .of_continuous_injective_isOpenMap ?_ ?_
    (e'.isOpenMap.comp (ho.comp (h.isOpenMap.comp e.isOpenMap)))
  · exact e'.continuous.comp ((continuous_fst.prodMk continuous_snd.snd).comp
      (h.continuous.comp e.continuous))
  · rintro ⟨⟨⟨x, k⟩, y⟩, z⟩ ⟨⟨⟨x', l⟩, y'⟩, z'⟩ hw
    simp only [Prod.mk.injEq, Complex.mk.injEq] at hw
    obtain ⟨⟨rfl, rfl⟩, hr, hi⟩ := hw
    obtain rfl := eq_of_halfLine_eq hr
    exact Prod.ext rfl (Complex.ext ((strictMono_halfLine k).injective hr) hi)

end KTheory.HalfPlanes
