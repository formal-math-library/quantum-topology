/-
Convex combinations of functions which separate the ends.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Ends.EndFunctions

/-!
# Convex combinations

The functions which separate the ends of a bordism form a convex set: at an end such a function
increases into the bordism, so no combination of two of them is critical there.

## Main results

* `Manifold.differential_convexComb_pos`, `Manifold.differential_postcomp_pos`: where functions
  increase, so do their combinations and their increasing changes of the value;
* `BordismB.IsEndFunction.convexComb`: convexity.
-/

noncomputable section

open Set Filter Function Canon
open scoped Manifold ContDiff Topology

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {f g : M → ℝ} {x : M} {v : E}

/-- Where two functions increase, so do their convex combinations. -/
theorem differential_convexComb_pos (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x)
    (hg : MDifferentiableAt I 𝓘(ℝ, ℝ) g x) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h₁ : 0 < differential I 𝓘(ℝ, ℝ) f x v) (h₂ : 0 < differential I 𝓘(ℝ, ℝ) g x v) :
    0 < differential I 𝓘(ℝ, ℝ) (fun y => (1 - t) * f y + t * g y) x v := by
  refine lt_of_lt_of_eq ?_ (DFunLike.congr_fun
    ((hf.hasMFDerivAt.const_smul (1 - t)).add (hg.hasMFDerivAt.const_smul t)).mfderiv v).symm
  show (0 : ℝ) < (1 - t) * differential I 𝓘(ℝ, ℝ) f x v + t * differential I 𝓘(ℝ, ℝ) g x v
  rcases ht.2.eq_or_lt with rfl | h
  · simpa using h₂
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h) h₁) (mul_nonneg ht.1 h₂.le)

/-- Where a function increases, so does an increasing change of its value. -/
theorem differential_postcomp_pos {φ : ℝ → ℝ} (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x)
    (hd : 0 < deriv φ (f x)) (h : 0 < differential I 𝓘(ℝ, ℝ) f x v) :
    0 < differential I 𝓘(ℝ, ℝ) (φ ∘ f) x v := by
  refine lt_of_lt_of_eq ?_ (DFunLike.congr_fun
    (mfderiv_postcomp hf (differentiableAt_of_deriv_ne_zero hd.ne')) v).symm
  show (0 : ℝ) < deriv φ (f x) * differential I 𝓘(ℝ, ℝ) f x v
  exact mul_pos hd h

end Manifold

namespace BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m} {W : BordismB M N}

/-- A combination of two non-negative numbers which vanish together. -/
theorem convexComb_eq_zero_iff {a b t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a = 0 ↔ b = 0) : (1 - t) * a + t * b = 0 ↔ a = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, hab.1 h]; ring⟩
  obtain ⟨h₁, h₂⟩ := (add_eq_zero_iff_of_nonneg (mul_nonneg (sub_nonneg.2 ht.2) ha)
    (mul_nonneg ht.1 hb)).1 h
  rcases mul_eq_zero.1 h₁ with h' | h'
  · rw [show t = 1 by linarith, one_mul] at h₂
    exact hab.2 h₂
  · exact h'

/-- The functions which separate the ends form a convex set. -/
theorem IsEndFunction.convexComb {g g' : W.carrier → ℝ} (hg : IsEndFunction W g)
    (hg' : IsEndFunction W g') {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsEndFunction W fun x => (1 - t) * g x + t * g' x := by
  set φ : W.carrier → ℝ := fun x => (1 - t) * g x + t * g' x with hφ
  have hs : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ φ :=
    (contMDiff_const.mul hg.contMDiff).add (contMDiff_const.mul hg'.contMDiff)
  have hbd : ∀ {h : W.carrier → ℝ}, IsEndFunction W h → ∀ {x},
      x ∈ range W.inEnd ∪ range W.outEnd → ¬Manifold.IsCriticalPoint (𝓡∂ (m + 1)) h x :=
    fun {h} hh {x} hx hc => ((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint x).1
      (hh.isInteriorPoint x hc)
      (show x ∈ (𝓡∂ (m + 1)).boundary W.carrier from W.boundary_eq_union_ends ▸ hx)
  have key : ∀ {L : Type} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin m)) L]
      [IsManifold (𝓡 m) ∞ L] {c : EuclideanHalfSpace 1 × L → W.carrier} {h h' : W.carrier → ℝ},
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c →
      ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ h → ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ h' →
      (∀ x, 0 ≤ h x) → (∀ x, 0 ≤ h' x) → ∀ {y},
      (∀ y, h (c (Manifold.halfLineMk 0, y)) = 0) →
      (∀ y, h' (c (Manifold.halfLineMk 0, y)) = 0) →
      ¬Manifold.IsCriticalPoint (𝓡∂ (m + 1)) h (c (Manifold.halfLineMk 0, y)) →
      ¬Manifold.IsCriticalPoint (𝓡∂ (m + 1)) h' (c (Manifold.halfLineMk 0, y)) →
      ¬Manifold.IsCriticalPoint (𝓡∂ (m + 1)) (fun x => (1 - t) * h x + t * h' x)
        (c (Manifold.halfLineMk 0, y)) := by
    intro L _ _ _ c h h' hc hh hh' hnn hnn' y h0 h0' hn hn' hcrit
    set q : EuclideanHalfSpace 1 × L := (Manifold.halfLineMk 0, y)
    have hd : ∀ {f : W.carrier → ℝ}, ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f →
        MDifferentiableAt ((𝓡∂ 1).prod (𝓡 m)) 𝓘(ℝ, ℝ) (f ∘ c) q :=
      fun hf => ((hf.comp hc.contMDiff) q).mdifferentiableAt (by simp)
    have hpos : ∀ {f : W.carrier → ℝ}, ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f → (∀ x, 0 ≤ f x) →
        (∀ y, f (c (Manifold.halfLineMk 0, y)) = 0) →
        ¬Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f (c q) → 0 < halfLineDeriv (𝓡 m) (f ∘ c) q :=
      fun {f} hf hf0 hf00 hne => halfLineDeriv_pos (hf.comp hc.contMDiff) (fun p => hf0 _) hf00
        fun hz => hne ⟨(hf _).mdifferentiableAt (by simp), by
          refine ContinuousLinearMap.ext fun w => ?_
          obtain ⟨w', rfl⟩ := ((hc q).mfderivToContinuousLinearEquiv (by simp)).surjective w
          have h2 := DFunLike.congr_fun hz w'
          rw [mfderiv_comp _ ((hf _).mdifferentiableAt (by simp))
            ((hc _).mdifferentiableAt (by simp))] at h2
          exact h2⟩
    have h1 := Manifold.differential_convexComb_pos (hd hh) (hd hh') ht
      (v := (EuclideanSpace.single 0 1, 0)) (hpos hh hnn h0 hn) (hpos hh' hnn' h0' hn')
    have hzero : mfderiv ((𝓡∂ 1).prod (𝓡 m)) 𝓘(ℝ, ℝ)
        ((fun x => (1 - t) * h x + t * h' x) ∘ c) q = 0 := by
      rw [mfderiv_comp _ hcrit.1 ((hc _).mdifferentiableAt (by simp)), hcrit.2]
      exact ContinuousLinearMap.zero_comp _
    exact h1.ne' (DFunLike.congr_fun hzero _)
  refine ⟨hs, fun x => ⟨add_nonneg (mul_nonneg (sub_nonneg.2 ht.2) (hg.mem_Icc x).1)
      (mul_nonneg ht.1 (hg'.mem_Icc x).1), ?_⟩, fun x => ?_, fun x => ?_, fun x hx => ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left (hg.mem_Icc x).2 (sub_nonneg.2 ht.2),
      mul_le_mul_of_nonneg_left (hg'.mem_Icc x).2 ht.1]
  · exact (convexComb_eq_zero_iff ht (hg.mem_Icc x).1 (hg'.mem_Icc x).1
      ((hg.eq_zero_iff x).trans (hg'.eq_zero_iff x).symm)).trans (hg.eq_zero_iff x)
  · rw [← hg.eq_one_iff x, ← sub_eq_zero (a := g x), ← neg_eq_zero, neg_sub,
      ← convexComb_eq_zero_iff ht (sub_nonneg.2 (hg.mem_Icc x).2)
        (sub_nonneg.2 (hg'.mem_Icc x).2) (b := 1 - g' x) (by
          rw [sub_eq_zero, sub_eq_zero, eq_comm, hg.eq_one_iff, eq_comm, hg'.eq_one_iff])]
    constructor <;> intro h <;> linarith [show φ x = (1 - t) * g x + t * g' x from rfl]
  · by_contra hi
    have hb : x ∈ range W.inEnd ∪ range W.outEnd := W.boundary_eq_union_ends ▸
      (show x ∈ (𝓡∂ (m + 1)).boundary W.carrier from
        ((𝓡∂ (m + 1)).isInteriorPoint_or_isBoundaryPoint x).resolve_left hi)
    rcases hb with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact key W.isLocalDiffeomorph_inCollar hg.contMDiff hg'.contMDiff
        (fun x => (hg.mem_Icc x).1) (fun x => (hg'.mem_Icc x).1)
        (fun z => (hg.eq_zero_iff _).2 ⟨z, rfl⟩) (fun z => (hg'.eq_zero_iff _).2 ⟨z, rfl⟩)
        (hbd hg (.inl ⟨y, rfl⟩)) (hbd hg' (.inl ⟨y, rfl⟩)) hx
    · -- at the outgoing end the differences from one increase
      have hflip : ∀ {f : W.carrier → ℝ}, ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f →
          (Manifold.IsCriticalPoint (𝓡∂ (m + 1)) (fun x => 1 - f x) (W.outEnd y) ↔
            Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f (W.outEnd y)) := fun hf =>
        Manifold.isCriticalPoint_postcomp_iff (g := fun z : ℝ => 1 - z)
          ((hf _).mdifferentiableAt (by simp)) (differentiableAt_id.const_sub 1) (by simp)
      have h1 : ∀ {f : W.carrier → ℝ}, IsEndFunction W f → ∀ z,
          1 - f (W.outCollar (Manifold.halfLineMk 0, z)) = 0 := fun hf z =>
        sub_eq_zero.2 ((hf.eq_one_iff _).2 ⟨z, rfl⟩).symm
      refine key (y := y) W.isLocalDiffeomorph_outCollar (contMDiff_const.sub hg.contMDiff)
        (contMDiff_const.sub hg'.contMDiff) (fun x => sub_nonneg.2 (hg.mem_Icc x).2)
        (fun x => sub_nonneg.2 (hg'.mem_Icc x).2) (h1 hg) (h1 hg')
        (fun h => hbd hg (.inr ⟨y, rfl⟩) ((hflip hg.contMDiff).1 h))
        (fun h => hbd hg' (.inr ⟨y, rfl⟩) ((hflip hg'.contMDiff).1 h)) ?_
      rw [show (fun x => (1 - t) * (1 - g x) + t * (1 - g' x)) = fun x => 1 - φ x from
        funext fun x => by rw [hφ]; ring]
      exact (hflip hs).2 hx

end BordismB

end
