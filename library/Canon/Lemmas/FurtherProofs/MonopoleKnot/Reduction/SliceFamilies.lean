/-
Data of all spin-c structures of a three-manifold with a given value on a surface.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Excision.DualSurfaces
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Degrees
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Values
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Reduction.TopFamilies
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trace.Basic

/-!
# Data of all spin-c structures with one value on a surface

Two closed three-manifolds are cut along a surface each and glued crosswise.  Data of the spin-c
structures of the two manifolds, with the top value on the surfaces, make up data of the sum of the
manifolds.  Data of the new manifold are determined by the value on one of the new copies of the
surface, as both copies are homologous.

## Main definition

* `FurtherProofs.MonopoleKnot.IsSliceFamily o η c F`: data of all spin-c structures with the value
  `2 c` on the surface dual to `η`.

## Main results

* `FurtherProofs.MonopoleKnot.isDivision_sum`: the sum of two slices.
* `FurtherProofs.MonopoleKnot.IsSliceFamily.prod`: data of the sum.
* `FurtherProofs.MonopoleKnot.IsSliceFamily.isTopFamily`: data of the new manifold.
-/

open scoped Manifold ContDiff
open Set Manifold SeibergWitten Topology
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot InstantonKnot.Join

variable {S : Type} {M M₁ M₂ : FramedSlice} {o : Manifold.Orientation (𝓡 3) M.Slice}
  {o₁ : Manifold.Orientation (𝓡 3) M₁.Slice} {o₂ : Manifold.Orientation (𝓡 3) M₂.Slice}

/-- The data `F x` are those of the spin-c structures whose first Chern class has the value `2 c` on
the surface dual to `η`, each of them once. -/
structure IsSliceFamily (o : Manifold.Orientation (𝓡 3) M.Slice) (η : M.Slice → ℂ) (c : ℝ)
    {A : Type} (F : A → M.FloerData) : Prop where
  eq_of_homologous (x y : A) :
    SmoothEulerStructure.Homologous (𝓡 3) (F x).field (F y).field → x = y
  degree_eq (x : A) : IsTuraevClass.degree o M.isLocalFrameOn η (F x).field = c
  exists_homologous (w : (y : M.Slice) → TangentSpace (𝓡 3) y)
    (hw : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      fun y => (⟨y, w y⟩ : TangentBundle (𝓡 3) M.Slice)) (h0 : ∀ y, w y ≠ 0) :
    IsTuraevClass.degree o M.isLocalFrameOn η w = c →
      ∃ x, SmoothEulerStructure.Homologous (𝓡 3) w (F x).field

/-- The slices of the sum of two slices. -/
abbrev sumMap (M₁ M₂ : FramedSlice) :
    ∀ i, (Fin.cons (α := fun _ => FramedSlice) M₁ (fun _ : Fin 1 => M₂) i).Slice →
      M₁.Slice ⊕ M₂.Slice :=
  Fin.cons (α := fun i => (Fin.cons (α := fun _ => FramedSlice) M₁ (fun _ : Fin 1 => M₂) i).Slice →
    M₁.Slice ⊕ M₂.Slice) Sum.inl fun _ => Sum.inr

/-- The orientations of two slices. -/
abbrev pairOrientation (o₁ : Manifold.Orientation (𝓡 3) M₁.Slice)
    (o₂ : Manifold.Orientation (𝓡 3) M₂.Slice) :
    ∀ i, Manifold.Orientation (𝓡 3)
      (Fin.cons (α := fun _ => FramedSlice) M₁ (fun _ : Fin 1 => M₂) i).Slice :=
  Fin.cons (α := fun i => Manifold.Orientation (𝓡 3)
    (Fin.cons (α := fun _ => FramedSlice) M₁ (fun _ : Fin 1 => M₂) i).Slice) o₁ fun _ => o₂

/-- **The sum of two slices** consists of them. -/
theorem isDivision_sum (h₁ : M₁.metric.IsOriented o₁) (h₂ : M₂.metric.IsOriented o₂) :
    IsDivision (o₁.sum o₂) (sumMap M₁ M₂) where
  isLocalDiffeomorph := Fin.cases (fun y => isLocalDiffeomorphAt_inl y) fun _ y =>
    isLocalDiffeomorphAt_inr y
  exists_isOriented := Fin.cases ⟨o₁, h₁, Orientation.preserves_inl o₁ o₂⟩ fun _ =>
    ⟨o₂, h₂, Orientation.preserves_inr o₁ o₂⟩
  bijective := by
    refine ⟨?_, ?_⟩
    · rintro ⟨i, y⟩ ⟨j, z⟩ h
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact congrArg (Sigma.mk _) (Sum.inl_injective h)
        | succ j => exact (Sum.inl_ne_inr h).elim
      | succ i =>
        induction j using Fin.cases with
        | zero => exact (Sum.inr_ne_inl h).elim
        | succ j =>
          obtain rfl := Subsingleton.elim i j
          exact congrArg (Sigma.mk _) (Sum.inr_injective h)
    · rintro (y | y)
      exacts [⟨⟨0, y⟩, rfl⟩, ⟨⟨1, y⟩, rfl⟩]

/-- A slice consists of itself. -/
theorem isDivision_single (h : M.metric.IsOriented o) :
    IsDivision o fun (_ : Fin 1) (y : M.Slice) => y where
  isLocalDiffeomorph _ := (Diffeomorph.refl (𝓡 3) M.Slice ∞).isLocalDiffeomorph
  exists_isOriented _ := ⟨o, h, o.preservesAt_id⟩
  bijective := ⟨fun ⟨i, y⟩ ⟨j, z⟩ h => by
    obtain rfl := Subsingleton.elim i j
    exact congrArg (Sigma.mk _) h, fun y => ⟨⟨0, y⟩, rfl⟩⟩

/-- The degree of a constant map is zero. -/
private theorem degree_const (h : M.metric.IsOriented o) {w : (y : M.Slice) → TangentSpace (𝓡 3) y}
    (hw : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      fun y => (⟨y, w y⟩ : TangentBundle (𝓡 3) M.Slice)) (h0 : ∀ y, w y ≠ 0) :
    IsTuraevClass.degree o M.isLocalFrameOn (fun _ => -1) w = 0 := by
  have h1 := degree_exp_eq_zero o M.isLocalFrameOn (FramedSlice.orientation_toBasisAt h)
    (g := fun _ => 2⁻¹) contMDiff_const contMDiff_const hw h0
  have h2 : Complex.exp (2 * Real.pi * (2⁻¹ : ℝ) * Complex.I) = -1 := by
    rw [← Complex.exp_pi_mul_I]
    congr 1
    push_cast
    ring
  simpa only [h2] using h1

namespace IsSliceFamily

variable {A B : Type} {η₁ : M₁.Slice → ℂ} {η₂ : M₂.Slice → ℂ} {η : M.Slice → ℂ} {c : ℝ}
  {F₁ : A → M₁.FloerData} {F₂ : B → M₂.FloerData} {F : A → M.FloerData}

/-- **Data of the sum** of two manifolds. -/
theorem prod (hF₁ : IsSliceFamily o₁ η₁ c F₁) (hF₂ : IsSliceFamily o₂ η₂ c F₂)
    (h₁ : M₁.metric.IsOriented o₁) (h₂ : M₂.metric.IsOriented o₂) {u₁ : S × ℝ → M₁.Slice}
    {u₂ : S × ℝ → M₂.Slice} (hη₁ : IsCircleMap η₁) (hη₂ : IsCircleMap η₂) (hu₁ : IsDual η₁ u₁)
    (hu₂ : IsDual η₂ u₂) :
    IsTopFamily (sumMap M₁ M₂) (pairOrientation o₁ o₂)
      (fun q : (S ⊕ S) × ℝ => Sum.map (fun p => u₁ (p, q.2)) (fun p => u₂ (p, q.2)) q.1) c
      fun x : A × B => consData (F₁ x.1) fun _ : Fin 1 => F₂ x.2 := by
  have hn : ‖(-1 : ℂ)‖ = 1 := by simp
  have hl : IsCircleMap (Sum.elim η₁ fun _ => -1 : M₁.Slice ⊕ M₂.Slice → ℂ) :=
    ⟨hη₁.contMDiff.sumElim contMDiff_const, Sum.rec hη₁.norm_eq_one fun _ => hn⟩
  have hr : IsCircleMap (Sum.elim (fun _ => -1) η₂ : M₁.Slice ⊕ M₂.Slice → ℂ) :=
    ⟨contMDiff_const.sumElim hη₂.contMDiff, Sum.rec (fun _ => hn) hη₂.norm_eq_one⟩
  have hl' : IsDual (Sum.elim η₁ fun _ => -1 : M₁.Slice ⊕ M₂.Slice → ℂ)
      fun p : S × ℝ => .inl (u₁ p) :=
    ⟨hl.contMDiff.continuous, hl.norm_eq_one, Sum.rec (fun y => (hu₁.eq_one_iff y).trans (by simp))
      fun y => iff_of_false (by norm_num) fun ⟨_, h⟩ => Sum.inl_ne_inr h, hu₁.im_pos, hu₁.im_neg⟩
  have hr' : IsDual (Sum.elim (fun _ => -1) η₂ : M₁.Slice ⊕ M₂.Slice → ℂ)
      fun p : S × ℝ => .inr (u₂ p) :=
    ⟨hr.contMDiff.continuous, hr.norm_eq_one,
      Sum.rec (fun y => iff_of_false (by norm_num) fun ⟨_, h⟩ => Sum.inr_ne_inl h) fun y =>
        (hu₂.eq_one_iff y).trans (by simp), hu₂.im_pos, hu₂.im_neg⟩
  refine ⟨fun x y h => Prod.ext (hF₁.eq_of_homologous _ _ (h 0)) (hF₂.eq_of_homologous _ _ (h 1)),
    fun x b => ?_, fun w hw h0 h => ?_⟩
  · cases b
    · refine ⟨_, hr, hr', ?_⟩
      rw [Fin.sum_univ_two]
      exact (congrArg₂ (· + ·) (degree_const h₁ (F₁ x.1).contMDiff_field (F₁ x.1).field_ne_zero)
        (hF₂.degree_eq x.2)).trans (zero_add c)
    · refine ⟨_, hl, hl', ?_⟩
      rw [Fin.sum_univ_two]
      exact (congrArg₂ (· + ·) (hF₁.degree_eq x.1)
        (degree_const h₂ (F₂ x.2).contMDiff_field (F₂ x.2).field_ne_zero)).trans (add_zero c)
  · have h3 := h true _ hl hl'
    have h4 := h false _ hr hr'
    rw [Fin.sum_univ_two] at h3 h4
    obtain ⟨x, hx⟩ := hF₁.exists_homologous (w 0) (hw 0) (h0 0)
      ((add_zero _).symm.trans ((congrArg (_ + ·) (degree_const h₂ (hw 1) (h0 1)).symm).trans h3))
    obtain ⟨y, hy⟩ := hF₂.exists_homologous (w 1) (hw 1) (h0 1)
      ((zero_add _).symm.trans ((congrArg (· + _) (degree_const h₁ (hw 0) (h0 0)).symm).trans h4))
    exact ⟨(x, y), Fin.cases hx fun i => by
      obtain rfl := Subsingleton.elim i 0
      exact hy⟩

/-- **Data of the new manifold.**  The first Chern class has one value on both copies of the
surface. -/
theorem isTopFamily [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [CompactSpace S] (hF : IsSliceFamily o η c F) (h : M.metric.IsOriented o)
    {u₁ : S × ℝ → M₁.Slice} {u₂ : S × ℝ → M₂.Slice} {v₁ v₂ : S × ℝ → M.Slice}
    {Ψ : M₁.Slice ⊕ M₂.Slice ≃ M.Slice} (hΨ : IsCrossGluing o₁ o₂ o u₁ u₂ v₁ v₂ Ψ)
    (hη : IsCircleMap η) (hv : IsDual η v₁) :
    IsTopFamily (fun (_ : Fin 1) (y : M.Slice) => y) (fun _ => o)
      (fun q : (S ⊕ S) × ℝ => Sum.elim (fun p => v₁ (p, q.2)) (fun p => v₂ (p, q.2)) q.1) c
      fun x (_ : Fin 1) => F x := by
  refine ⟨fun x y h => hF.eq_of_homologous x y (h 0), fun x b => ?_, fun w hw h0 h1 => ?_⟩
  · cases b
    · obtain ⟨D, hD, hD', -⟩ := exists_isDual (u := v₂)
        (hΨ.isReglued.isOpenEmbedding_target.comp (IsOpenEmbedding.inr.prodMap .id))
        hΨ.isLocalDiffeomorph_snd one_pos
      refine ⟨D, hD', hD, (Fin.sum_univ_one _).trans (.trans ?_ (hF.degree_eq x))⟩
      exact (FramedSlice.degree_congr h (F x).contMDiff_field (F x).field_ne_zero hη hD'
        (hΨ.sameClassOn_dual hv hD)).symm
    · exact ⟨η, hη, hv, (Fin.sum_univ_one _).trans (hF.degree_eq x)⟩
  · obtain ⟨x, hx⟩ := hF.exists_homologous (w 0) (hw 0) (h0 0)
      ((Fin.sum_univ_one _).symm.trans (h1 true η hη hv))
    exact ⟨x, fun i => by
      obtain rfl := Subsingleton.elim i 0
      exact hx⟩

end IsSliceFamily

end FurtherProofs.MonopoleKnot
