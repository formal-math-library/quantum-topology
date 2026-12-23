/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Cylinder
import Canon.Lemmas.FurtherTheory.GraphHQFT.IsoGroupoid
import Canon.Lemmas.Manifold.FiniteJets
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Identity.Slide

/-!
# Straight product structures of cylinders

The framing of the arcs in a cylinder projects to the directions of the marked points.  A slide
along the interval makes it horizontal.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.WeakCylinder.exists_straight`
-/

open Set Filter Topology CategoryTheory MonoidalCategory TensorCat HQFT
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

/-- The derivative of a smooth function along the framing is smooth along a stratum. -/
theorem IsThick.contDiffOn_deriv {W : HQFT.Cobordism.{0} 2} {F : Set Bool} {T : ℝ × ℝ × ℝ → W.W}
    (h : IsThick W F T) {g : W.W → ℝ} (hg : ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) ∞ g) :
    ContDiffOn ℝ ∞ (fun t => deriv (fun z => g (T (1 / 2, t, z))) 0) (Icc 0 1) := by
  have hb : ∀ t ∈ Icc (0 : ℝ) 1, ((1 / 2, t, 0) : ℝ × ℝ × ℝ) ∈ box :=
    fun t ht => ⟨by norm_num, ht, by norm_num⟩
  have hT : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffWithinAt ℝ ∞ (g ∘ T) (within F) (1 / 2, t, 0) :=
    fun t ht => ((hg _).comp_contMDiffWithinAt _ (h.contMDiffWithinAt (hb t ht))).contDiffWithinAt
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, deriv (fun z => g (T (1 / 2, t, z))) 0 =
      fderivWithin ℝ (g ∘ T) (within F) (1 / 2, t, 0) (0, 0, 1) := fun t ht => by
    have hl : HasDerivAt (fun z : ℝ => ((1 / 2, t, z) : ℝ × ℝ × ℝ)) (0, 0, 1) 0 :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
    have h₁ := ((hT t ht).differentiableWithinAt (by simp)).hasFDerivWithinAt
    have h₂ : ∀ z : ℝ, ((1 / 2, t, z) : ℝ × ℝ × ℝ) ∈ within F :=
      fun _ => ⟨fun _ => ht.1, fun _ => ht.2⟩
    exact (h₁.comp_hasDerivAt (0 : ℝ) hl (.of_forall h₂)).deriv
  intro t ht
  have h₁ := (hT t ht).fderivWithin_right (m := ∞) (uniqueDiffOn_within F) le_rfl
    (box_subset_within F (hb t ht))
  have h₂ := (h₁.comp (s := Icc (0 : ℝ) 1) (f := fun t : ℝ => ((1 / 2, t, 0) : ℝ × ℝ × ℝ)) t
    (by fun_prop) fun t ht => box_subset_within F (hb t ht)).clm_apply
      (contDiffWithinAt_const (c := ((0, 0, 1) : ℝ × ℝ × ℝ)))
  exact h₂.congr hd (hd t ht)

/-- A curve in the interval is at rest where its derivative vanishes. -/
theorem hasMFDerivAt_zero {s : ℝ → I} (h : HasDerivAt (fun z => (s z : ℝ)) 0 0) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 1) s 0 0 := by
  have h₁ := ((contMDiffOn_projIcc (n := 1) (x := (0 : ℝ)) (y := 1)).mdifferentiableOn one_ne_zero
    (s 0) (s 0).2).hasMFDerivWithinAt
  have h₀ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun z => (s z : ℝ)) 0 0 := by
    have h₀ := h.hasFDerivAt
    rw [ContinuousLinearMap.toSpanSingleton_zero] at h₀
    exact h₀.hasMFDerivAt
  have h₂ := HasMFDerivWithinAt.comp (s := univ) (u := Icc (0 : ℝ) 1) (0 : ℝ) h₁
    h₀.hasMFDerivWithinAt fun z _ => (s z).2
  rw [hasMFDerivWithinAt_univ, ContinuousLinearMap.comp_zero] at h₂
  exact h₂.congr_of_eventuallyEq (.of_forall fun z => (projIcc_val _ (s z)).symm)

variable {X : Type v'} [TopologicalSpace X] {x : X}

open scoped Classical in
/-- Small functions that grow at one marked point each, in its direction. -/
theorem MarkedSurface.exists_functions (M : MarkedSurface X x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u : M.marks → M.M → ℝ, (∀ a, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (u a)) ∧ (∀ a m, |u a m| < δ) ∧
      ∀ a b : M.marks, u a b = 0 ∧ mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (u a) (b : M.M)
        (M.direction b).someVector = if b = a then (1 : ℝ) else 0 := by
  have hv (b : M.marks) : ∃ ξ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
      ξ (M.direction b).someVector = 1 :=
    SeparatingDual.exists_eq_one (M.direction b).someVector_ne_zero
  choose ξ hξ using hv
  let α (a : M.marks) (m : M.M) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := if m = a then ξ a else 0
  choose u hu hu' hu'' using fun a =>
    Manifold.exists_contMDiff_mfderiv_eq_of_finite M.finite_marks (α a) hδ
  refine ⟨u, hu, hu', fun a b => ⟨(hu'' a b b.2).1, ?_⟩⟩
  refine (congrArg (fun D : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => D (M.direction b).someVector)
    (hu'' a b b.2).2).trans ?_
  rcases eq_or_ne b a with rfl | h
  · simp [α, hξ]
  · simp only [α, h, Subtype.coe_ne_coe.2 h, if_false]
    rfl

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

namespace ColouredCobordism.WeakCylinder

variable {M : ColouredSurface S φ} {W : ColouredCobordism M M} (K : W.WeakCylinder)

/-- The framing of an arc in a cylinder, seen by functions on the surface. -/
theorem exists_hasDerivAt (a : M.marks) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ∃ c > (0 : ℝ),
    ∀ {u : M.M → ℝ} {d : ℝ}, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ u →
      mfderiv (𝓡 2) 𝓘(ℝ, ℝ) u (a : M.M) (M.direction a).someVector = d → HasDerivAt (fun z =>
        u (K.toDiffeomorph.symm (W.graph.rise (.inl (K.arc a)) (1 / 2, t) z)).1) (c * d) 0 := by
  obtain ⟨c, hc, h⟩ := K.framing_eq a t ht
  refine ⟨c, hc, fun {u d} hu hd => ?_⟩
  let m (z : ℝ) : M.M := (K.toDiffeomorph.symm (W.graph.rise (.inl (K.arc a)) (1 / 2, t) z)).1
  have hm₀ : m 0 = a := congrArg Prod.fst ((congrArg K.toDiffeomorph.symm
    (K.arc_eq a ⟨t, ht⟩)).trans (K.toDiffeomorph.symm_apply_apply _))
  have hm : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) m 0 := by
    have h₁ := W.graph.mdifferentiableAt_rise (.inl (K.arc a)) (a := (1 / 2, t)) ⟨rfl, ht⟩
    have h₂ := (K.toDiffeomorph.symm.mdifferentiable (by simp)
      (W.graph.rise (.inl (K.arc a)) (1 / 2, t) 0)).comp (0 : ℝ) h₁
    exact (mdifferentiable_fst _).comp (0 : ℝ) h₂
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := mfderiv (𝓡 2) 𝓘(ℝ, ℝ) u (a : M.M)
  let V : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) m 0
  have hD : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℝ) u (m 0) D := by
    rw [hm₀]
    exact (hu.mdifferentiable (by simp) (a : M.M)).hasMFDerivAt
  have h₁ : HasFDerivAt (u ∘ m) (D.comp V) 0 :=
    (HasMFDerivAt.comp (0 : ℝ) hD hm.hasMFDerivAt).hasFDerivAt
  refine h₁.hasDerivAt.congr_deriv ((congrArg D h).trans ((map_smul D c _).trans ?_))
  exact congrArg (c * ·) hd

/-- A slide makes the framing horizontal. -/
theorem exists_level : ∃ F : (M.M × I) ≃ₘ⟮(𝓡 2).prod (𝓡∂ 1), 𝓡∂ (2 + 1)⟯ W.space.W,
    (∀ w, (F.symm w).1 = (K.toDiffeomorph.symm w).1) ∧
    (∀ m, F (m, 0) = K.toDiffeomorph (m, 0)) ∧ (∀ m, F (m, 1) = K.toDiffeomorph (m, 1)) ∧
    (∀ (a : M.marks) t, F (a, t) = K.toDiffeomorph (a, t)) ∧
    ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt
      (fun z => ((F.symm (W.graph.rise (.inl (K.arc a)) (1 / 2, t) z)).2 : ℝ)) 0 0 := by
  classical
  have := M.finite_marks.fintype
  let y (a : M.marks) (t z : ℝ) : M.M × I :=
    K.toDiffeomorph.symm (W.graph.rise (.inl (K.arc a)) (1 / 2, t) z)
  let ι (a : M.marks) (t : I) : I := if M.sign a then t else σ t
  have hι (a : M.marks) (t : I) : ι a (ι a t) = t := by
    simp only [ι]
    split_ifs
    exacts [rfl, unitInterval.symm_symm t]
  have hy (a : M.marks) (t : I) : y a t 0 = ((a : M.M), ι a t) :=
    (congrArg K.toDiffeomorph.symm (K.arc_eq a t)).trans (K.toDiffeomorph.symm_apply_apply _)
  obtain ⟨v, hv, -, hv'⟩ := M.exists_functions one_pos
  let c (a : M.marks) (t : ℝ) : ℝ := deriv (fun z => v a (y a t z).1) 0
  let l (a : M.marks) (t : ℝ) : ℝ := deriv (fun z => ((y a t z).2 : ℝ)) 0
  let τ (a : M.marks) (t : ℝ) : ℝ := if M.sign a then t else 1 - t
  have hτ (a : M.marks) : MapsTo (τ a) (Icc 0 1) (Icc 0 1) := fun t ht => by
    simp only [τ]
    split_ifs
    exacts [ht, ⟨by linarith [ht.2], by linarith [ht.1]⟩]
  have hc (a : M.marks) : ContDiffOn ℝ ∞ (c a) (Icc 0 1) :=
    (W.graph.isThick_arc (K.arc a)).contDiffOn_deriv
      ((hv a).comp (contMDiff_fst.comp K.toDiffeomorph.symm.contMDiff))
  have hl (a : M.marks) : ContDiffOn ℝ ∞ (l a) (Icc 0 1) :=
    (W.graph.isThick_arc (K.arc a)).contDiffOn_deriv
      (contMDiff_subtypeVal_Icc.comp (contMDiff_snd.comp K.toDiffeomorph.symm.contMDiff))
  have hc₀ (a : M.marks) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : c a t ≠ 0 := by
    obtain ⟨d, hd, H⟩ := K.exists_hasDerivAt a ht
    have h := (H (hv a) (hv' a a).2).deriv
    rw [if_pos rfl, mul_one] at h
    exact (h.trans_gt hd).ne'
  let κ (a : M.marks) (t : ℝ) : ℝ := -(l a (τ a t) / c a (τ a t))
  have hκ (a : M.marks) : ContDiffOn ℝ ∞ (κ a) (Icc 0 1) := by
    have h : ContDiff ℝ ∞ (τ a) := by
      simp only [τ]
      split_ifs <;> fun_prop
    exact (((hl a).div (hc a) (hc₀ a)).comp h.contDiffOn (hτ a)).neg
  -- the framing does not change the level at the ends
  have hl₀ (a : M.marks) (t : I) (ht : (y a t 0).2 = 0 ∨ (y a t 0).2 = 1) : l a t = 0 := by
    rcases ht with h | h
    · refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun z => ?_)
      exact (congrArg Subtype.val h).trans_le (y a t z).2.2.1
    · refine IsLocalMax.deriv_eq_zero (Eventually.of_forall fun z => ?_)
      exact (y a t z).2.2.2.trans_eq (congrArg Subtype.val h).symm
  have hτι (a : M.marks) (t : I) : τ a t = ι a t := by
    simp only [τ, ι]
    split_ifs <;> rfl
  have hκ₀ (a : M.marks) (t : I) (ht : t = 0 ∨ t = 1) : κ a t = 0 := by
    have h := hl₀ a (ι a t) (by rwa [hy, hι])
    simp only [κ, hτι, h, zero_div, neg_zero]
  let s (t : ℝ) : (M.marks → ℝ) →L[ℝ] ℝ := ∑ a, κ a t • ContinuousLinearMap.proj a
  have hs : ContDiffOn ℝ ∞ s (Icc 0 1) := ContDiffOn.sum fun a _ => (hκ a).smul contDiffOn_const
  have hs₀ (t : I) (ht : t = 0 ∨ t = 1) : s t = 0 :=
    Finset.sum_eq_zero fun a _ => by rw [hκ₀ a t ht, zero_smul]
  obtain ⟨δ, hδ, H⟩ := exists_diffeomorph_slide (J := 𝓡 2) (M := M.M) hs (hs₀ 0 (.inl rfl))
    (hs₀ 1 (.inr rfl))
  obtain ⟨u, hu, hu₁, hu₂⟩ := M.exists_functions hδ
  obtain ⟨D, hD⟩ := H (u := fun m a => u a m) (contMDiff_pi_space.2 hu)
    fun m => (pi_norm_lt_iff hδ).2 fun a => hu₁ a m
  have hsu (t : ℝ) (m : M.M) : s t (fun a => u a m) = ∑ a, κ a t * u a m := by
    simp [s]
  have hD₀ (m : M.M) (t : I) (h : s t (fun a => u a m) = 0) :
      K.toDiffeomorph (D.symm (m, t)) = K.toDiffeomorph (m, t) :=
    congrArg _ (D.symm_apply_eq.2 (Prod.ext (hD m t).1 (Subtype.ext ((hD m t).2.trans (by
      rw [h, add_zero])))).symm)
  refine ⟨D.symm.trans K.toDiffeomorph, fun w => (hD _ _).1, fun m => hD₀ m 0 ?_,
    fun m => hD₀ m 1 ?_, fun a t => hD₀ a t ?_, fun a t ht => ?_⟩
  · rw [hs₀ 0 (.inl rfl), zero_apply]
  · rw [hs₀ 1 (.inr rfl), zero_apply]
  · rw [hsu]
    exact Finset.sum_eq_zero fun b _ => by rw [(hu₂ b a).1, mul_zero]
  · have h₁ : HasDerivAt (fun z => ((y a t z).2 : ℝ)) (l a t) 0 := by
      have h := ((contMDiff_subtypeVal_Icc.comp (contMDiff_snd.comp
        K.toDiffeomorph.symm.contMDiff)).mdifferentiable (by simp) _).comp (0 : ℝ)
          (W.graph.mdifferentiableAt_rise (.inl (K.arc a)) (a := (1 / 2, t)) ⟨rfl, ht⟩)
      exact h.differentiableAt.hasDerivAt
    obtain ⟨d, hd, H⟩ := K.exists_hasDerivAt a ht
    have h₂ (b : M.marks) := H (hu b) (hu₂ b a).2
    have h₃ (b : M.marks) : DifferentiableAt ℝ (fun z => κ b (y a t z).2) 0 := by
      have h := ((hκ b).differentiableOn (by simp) _ (y a t 0).2.2).hasFDerivWithinAt
      exact (h.comp_hasDerivAt (0 : ℝ) h₁ (.of_forall fun z => (y a t z).2.2)).differentiableAt
    have h₄ := h₁.add (HasDerivAt.fun_sum (u := Finset.univ)
      fun b _ => (h₃ b).hasDerivAt.mul (h₂ b))
    refine (h₄.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun z =>
      (hD _ _).2.trans (congrArg _ (hsu _ _)))
    have h₅ : c a t = d := by
      have h := (H (hv a) (hv' a a).2).deriv
      rwa [if_pos rfl, mul_one] at h
    have h₆ (b : M.marks) : u b (K.toDiffeomorph.symm
        (W.graph.rise (.inl (K.arc a)) (1 / 2, t) 0)).1 = 0 :=
      (congrArg (fun p => u b p.1) (hy a ⟨t, ht⟩)).trans (hu₂ b a).1
    have h₇ : κ a (y a t 0).2 = -(l a t / d) := by
      have h : (y a t 0).2 = ι a ⟨t, ht⟩ := congrArg Prod.snd (hy a ⟨t, ht⟩)
      simp only [κ, h, hτι, hι, h₅]
    simp only [h₆, mul_zero, zero_add, mul_ite, mul_one, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, h₇]
    field_simp
    ring

/-- **The framing can be made horizontal.**  A cylinder has a product structure, with the same
projection to the surface and the same ends and arcs, in which the framing of the arcs does not
change the level. -/
theorem exists_straight : ∃ F : (M.M × I) ≃ₘ⟮(𝓡 2).prod (𝓡∂ 1), 𝓡∂ (2 + 1)⟯ W.space.W,
    (∀ w, (F.symm w).1 = (K.toDiffeomorph.symm w).1) ∧
    (∀ m, F (m, 0) = K.toDiffeomorph (m, 0)) ∧ (∀ m, F (m, 1) = K.toDiffeomorph (m, 1)) ∧
    (∀ (a : M.marks) t, F (a, t) = K.toDiffeomorph (a, t)) ∧
    ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, ∃ c > (0 : ℝ), (mfderiv 𝓘(ℝ, ℝ) ((𝓡 2).prod (𝓡∂ 1))
      (fun z => F.symm (W.graph.rise (.inl (K.arc a)) (1 / 2, t) z)) 0 1 :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
          (c • (M.direction a).someVector, 0) := by
  obtain ⟨F, h₁, h₂, h₃, h₄, h⟩ := K.exists_level
  refine ⟨F, h₁, h₂, h₃, h₄, fun a t ht => ?_⟩
  obtain ⟨c, hc, hm⟩ := K.framing_eq a t ht
  refine ⟨c, hc, ?_⟩
  have h₅ := ((mdifferentiable_fst _).comp _ (F.symm.mdifferentiable (by simp) _)).comp (0 : ℝ)
    (W.graph.mdifferentiableAt_rise (.inl (K.arc a)) (a := (1 / 2, t)) ⟨rfl, ht⟩)
  have h₆ := (h₅.hasMFDerivAt.prodMk (hasMFDerivAt_zero (h a t ht))).mfderiv
  refine (congrArg (fun D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) => D 1)
    h₆).trans (Prod.ext ?_ rfl)
  exact (congrArg (fun f : ℝ → M.M => (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) f 0 1 : EuclideanSpace ℝ (Fin 2)))
    (funext fun z => h₁ _)).trans hm

end ColouredCobordism.WeakCylinder

end FurtherTheory.GraphHQFT
