/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FloerLinks.Ball.CoordChange.CompactSupport
import Canon.Lemmas.Knot.Cobordism.Symm
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Oriented surfaces that agree over an open set

A surface in a normed space is here a set of points together with a field of pairs of linear forms,
which orients it (`Knot.IsPositiveChart`).  Two surfaces agree over an open set when they have the
same points and the same positive parametrizations there.  This relation is local, it is carried
along by diffeomorphisms, and surfaces that agree over the intersection of two open sets can be
glued.

## Main definitions

* `FurtherTheorems.TangleCobordism.AgreeOn U A B`: the surfaces `A` and `B` agree over `U`.
* `FurtherTheorems.TangleCobordism.push Ψ A`: the image of the surface `A` under `Ψ`.

## Main results

* `FurtherTheorems.TangleCobordism.AgreeOn.of_forall_exists`: the relation is local.
* `FurtherTheorems.TangleCobordism.exists_glue`: surfaces that agree over an intersection are glued.
-/

open Set
open scoped ContDiff Manifold Topology

namespace FurtherTheorems.TangleCobordism

open Knot (IsPositiveChart wedge)
open FloerLinks.Ball (isPositiveChart_congr)

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E']

/-- A set with a field of pairs of linear forms that orients the surfaces in it. -/
abbrev Surface (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Type _ :=
  Set E × (E → (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ))

/-- Over the set `U` the surfaces `A` and `B` have the same points and the same positive
parametrizations. -/
structure AgreeOn (U : Set E) (A B : Surface E) : Prop where
  mem_iff : ∀ p ∈ U, p ∈ A.1 ↔ p ∈ B.1
  chart_iff : ∀ (V : Set (ℝ × ℝ)) (φ : ℝ × ℝ → E), MapsTo φ V U →
    (IsPositiveChart A.1 A.2 V φ ↔ IsPositiveChart B.1 B.2 V φ)

variable {U U' : Set E} {A B C : Surface E} {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → E}

namespace AgreeOn

theorem refl (U : Set E) (A : Surface E) : AgreeOn U A A :=
  ⟨fun _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩

theorem symm (h : AgreeOn U A B) : AgreeOn U B A :=
  ⟨fun p hp => (h.mem_iff p hp).symm, fun V φ hφ => (h.chart_iff V φ hφ).symm⟩

theorem trans (h : AgreeOn U A B) (h' : AgreeOn U B C) : AgreeOn U A C :=
  ⟨fun p hp => (h.mem_iff p hp).trans (h'.mem_iff p hp),
    fun V φ hφ => (h.chart_iff V φ hφ).trans (h'.chart_iff V φ hφ)⟩

theorem mono (h : AgreeOn U A B) (hU : U' ⊆ U) : AgreeOn U' A B :=
  ⟨fun p hp => h.mem_iff p (hU hp), fun V φ hφ => h.chart_iff V φ fun _ hq => hU (hφ hq)⟩

end AgreeOn

/-- A positive parametrization of `A` is one of every surface with the same points that is oriented
alike at the points of the parametrization. -/
theorem isPositiveChart_of_wedge_pos (hU : IsOpen U) (hm : ∀ p ∈ U, p ∈ A.1 ↔ p ∈ B.1)
    (hφU : MapsTo φ V U) (hφ : IsPositiveChart A.1 A.2 V φ)
    (hpos : ∀ q ∈ V, 0 < wedge (B.2 (φ q)) (fderiv ℝ φ q (1, 0)) (fderiv ℝ φ q (0, 1))) :
    IsPositiveChart B.1 B.2 V φ := by
  have h := hφ.of_inter_eq (S' := B.1) hU
    (Set.ext fun p => and_congr_left fun hp => hm p hp) hφU fun _ _ => rfl
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hpos⟩

/-- The part of a positive parametrization over an open set. -/
theorem isPositiveChart_inter_preimage (hφ : IsPositiveChart A.1 A.2 V φ) (hU : IsOpen U) :
    IsPositiveChart A.1 A.2 (V ∩ φ ⁻¹' U) φ :=
  hφ.mono inter_subset_left
    (hφ.contDiffOn.continuousOn.isOpen_inter_preimage hφ.isOpen hU)

/-- Surfaces that agree near every point of an open set agree over this set. -/
theorem AgreeOn.of_forall_exists (hU : IsOpen U)
    (h : ∀ p ∈ U, ∃ W, IsOpen W ∧ p ∈ W ∧ AgreeOn W A B) : AgreeOn U A B := by
  have hm : ∀ p ∈ U, p ∈ A.1 ↔ p ∈ B.1 := fun p hp => by
    obtain ⟨W, -, hpW, hW⟩ := h p hp
    exact hW.mem_iff p hpW
  have key : ∀ {A B : Surface E}, (∀ p ∈ U, p ∈ A.1 ↔ p ∈ B.1) →
      (∀ p ∈ U, ∃ W, IsOpen W ∧ p ∈ W ∧ AgreeOn W A B) → ∀ {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → E},
      MapsTo φ V U → IsPositiveChart A.1 A.2 V φ → IsPositiveChart B.1 B.2 V φ :=
    fun hm h V φ hφU hφ => isPositiveChart_of_wedge_pos hU hm hφU hφ fun q hq => by
      obtain ⟨W, hW, hqW, hAB⟩ := h (φ q) (hφU hq)
      exact ((hAB.chart_iff _ φ fun _ h => h.2).1
        (isPositiveChart_inter_preimage hφ hW)).wedge_pos ⟨hq, hqW⟩
  exact ⟨hm, fun V φ hφU => ⟨key hm h hφU, key (fun p hp => (hm p hp).symm)
    (fun p hp => (h p hp).imp fun W hW => ⟨hW.1, hW.2.1, hW.2.2.symm⟩) hφU⟩⟩

/-- Surfaces with the same points agree if there is a common positive parametrization through every
point. -/
theorem AgreeOn.of_forall_exists_chart (hU : IsOpen U) (hm : ∀ p ∈ U, p ∈ A.1 ↔ p ∈ B.1)
    (h : ∀ p ∈ U, p ∈ A.1 → ∃ V φ, IsPositiveChart A.1 A.2 V φ ∧ IsPositiveChart B.1 B.2 V φ ∧
      p ∈ φ '' V) : AgreeOn U A B := by
  have key : ∀ {A B : Surface E}, (∀ p ∈ U, p ∈ A.1 ↔ p ∈ B.1) →
      (∀ p ∈ U, p ∈ A.1 → ∃ V φ, IsPositiveChart A.1 A.2 V φ ∧ IsPositiveChart B.1 B.2 V φ ∧
        p ∈ φ '' V) → ∀ {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → E},
      MapsTo φ V U → IsPositiveChart A.1 A.2 V φ → IsPositiveChart B.1 B.2 V φ :=
    fun hm h V φ hφU hφ => isPositiveChart_of_wedge_pos hU hm hφU hφ fun q hq => by
      obtain ⟨W, ξ, hA, hB, r, hr, hrq⟩ := h (φ q) (hφU hq) (hφ.mapsTo hq)
      obtain ⟨a, b, c, d, hdet, h1, h2⟩ := hφ.exists_fderiv_eq hA hq hr hrq.symm
      have hw := hB.wedge_pos hr
      rw [h1, h2, ← hrq]
      simp only [wedge, map_add, map_smul, smul_eq_mul] at hw ⊢
      nlinarith [mul_pos hdet hw]
  exact ⟨hm, fun V φ hφU => ⟨key hm h hφU, key (fun p hp => (hm p hp).symm)
    (fun p hp hpB => by
      obtain ⟨V, φ, h1, h2, h3⟩ := h p hp ((hm p hp).2 hpB)
      exact ⟨V, φ, h2, h1, h3⟩) hφU⟩⟩

/-- Surfaces that agree over the intersection of two open sets are glued to one surface, which has
the linear forms of the first one over the first set. -/
theorem exists_glue (hU : IsOpen U) (hU' : IsOpen U') (h : AgreeOn (U ∩ U') A B) :
    ∃ C, AgreeOn U C A ∧ AgreeOn U' C B ∧ (∀ p ∈ U, C.2 p = A.2 p) ∧ ∀ p ∉ U, C.2 p = B.2 p := by
  classical
  let C : Surface E :=
    ({p | if p ∈ U then p ∈ A.1 else p ∈ B.1}, fun p => if p ∈ U then A.2 p else B.2 p)
  have hmA : ∀ p ∈ U, p ∈ C.1 ↔ p ∈ A.1 := fun p hp => by simp [C, hp]
  have hA : AgreeOn U C A := ⟨hmA, fun V φ hφU =>
    ⟨fun hφ => isPositiveChart_of_wedge_pos hU hmA hφU hφ fun q hq => by
        simpa [C, hφU hq] using hφ.wedge_pos hq,
      fun hφ => isPositiveChart_of_wedge_pos hU (fun p hp => (hmA p hp).symm) hφU hφ fun q hq => by
        simpa [C, hφU hq] using hφ.wedge_pos hq⟩⟩
  refine ⟨C, hA, ?_, fun p hp => if_pos hp, fun p hp => if_neg hp⟩
  have hmB : ∀ p ∈ U', p ∈ C.1 ↔ p ∈ B.1 := fun p hp => by
    by_cases hpU : p ∈ U
    · exact (hmA p hpU).trans (h.mem_iff p ⟨hpU, hp⟩)
    · simp [C, hpU]
  have hCB := (hA.mono inter_subset_left).trans h
  refine ⟨hmB, fun V φ hφU => ⟨fun hφ => isPositiveChart_of_wedge_pos hU' hmB hφU hφ fun q hq => ?_,
    fun hφ => isPositiveChart_of_wedge_pos hU' (fun p hp => (hmB p hp).symm) hφU hφ
      fun q hq => ?_⟩⟩
  · by_cases hq' : φ q ∈ U
    · exact ((hCB.chart_iff _ φ fun r hr => ⟨hr.2, hφU hr.1⟩).1
        (isPositiveChart_inter_preimage hφ hU)).wedge_pos ⟨hq, hq'⟩
    · simpa [C, hq'] using hφ.wedge_pos hq
  · by_cases hq' : φ q ∈ U
    · exact ((hCB.chart_iff _ φ fun r hr => ⟨hr.2, hφU hr.1⟩).2
        (isPositiveChart_inter_preimage hφ hU)).wedge_pos ⟨hq, hq'⟩
    · simpa [C, hq'] using hφ.wedge_pos hq

/-- A surface has a positive parametrization at a point where another one with which it agrees has
one. -/
theorem AgreeOn.exists_chart (h : AgreeOn U A B) (hU : IsOpen U) {p : E} (hp : p ∈ U)
    (hB : ∃ V φ, IsPositiveChart B.1 B.2 V φ ∧ p ∈ φ '' V) :
    ∃ V φ, IsPositiveChart A.1 A.2 V φ ∧ p ∈ φ '' V := by
  obtain ⟨V, φ, hφ, q, hq, rfl⟩ := hB
  exact ⟨_, φ, (h.chart_iff _ φ fun _ h => h.2).2 (isPositiveChart_inter_preimage hφ hU), q,
    ⟨hq, hp⟩, rfl⟩

section Push

/-- The image of a surface under a diffeomorphism, with the image of its orientation. -/
noncomputable def push (Ψ : E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E')⟯ E') (A : Surface E) : Surface E' :=
  (Ψ '' A.1, fun y => ((A.2 (Ψ.symm y)).1.comp (fderiv ℝ Ψ.symm y),
    (A.2 (Ψ.symm y)).2.comp (fderiv ℝ Ψ.symm y)))

variable (Ψ : E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E')⟯ E')

theorem fderiv_symm_comp_fderiv (p : E) :
    (fderiv ℝ Ψ.symm (Ψ p)).comp (fderiv ℝ Ψ p) = ContinuousLinearMap.id ℝ E := by
  rw [← fderiv_comp p (Ψ.symm.contMDiff.contDiff.differentiable (by simp) _)
    (Ψ.contMDiff.contDiff.differentiable (by simp) p),
    show (Ψ.symm ∘ Ψ : _ → _) = id from funext Ψ.symm_apply_apply, fderiv_id]

theorem wedge_push (A : Surface E) (p v w : E) :
    wedge ((push Ψ A).2 (Ψ p)) (fderiv ℝ Ψ p v) (fderiv ℝ Ψ p w) = wedge (A.2 p) v w := by
  have h : ∀ v, fderiv ℝ Ψ.symm (Ψ p) (fderiv ℝ Ψ p v) = v := fun v =>
    DFunLike.congr_fun (fderiv_symm_comp_fderiv Ψ p) v
  simp only [push, wedge, ContinuousLinearMap.comp_apply, Diffeomorph.symm_apply_apply, h]

/-- The image of the image under the inverse map is the surface itself. -/
theorem push_symm_push (A : Surface E) : push Ψ.symm (push Ψ A) = A := by
  refine Prod.ext ?_ (funext fun p => ?_)
  · show Ψ.symm '' (Ψ '' A.1) = A.1
    rw [image_image]
    simp
  · have h : ∀ a : E →L[ℝ] ℝ,
        (a.comp (fderiv ℝ Ψ.symm (Ψ p))).comp (fderiv ℝ Ψ p) = a := fun a => by
      rw [ContinuousLinearMap.comp_assoc, fderiv_symm_comp_fderiv, ContinuousLinearMap.comp_id]
    show ((((A.2 (Ψ.symm (Ψ p))).1).comp (fderiv ℝ Ψ.symm (Ψ p))).comp (fderiv ℝ Ψ p),
      (((A.2 (Ψ.symm (Ψ p))).2).comp (fderiv ℝ Ψ.symm (Ψ p))).comp (fderiv ℝ Ψ p)) = A.2 p
    rw [h, h, Ψ.symm_apply_apply]

theorem push_refl (A : Surface E) : push (Diffeomorph.refl 𝓘(ℝ, E) E ∞) A = A := by
  refine Prod.ext (image_id _) (funext fun p => ?_)
  have h (a : E →L[ℝ] ℝ) : a.comp (fderiv ℝ (Diffeomorph.refl 𝓘(ℝ, E) E ∞).symm p) = a := by
    rw [show ⇑(Diffeomorph.refl 𝓘(ℝ, E) E ∞).symm = id from rfl, fderiv_id,
      ContinuousLinearMap.comp_id]
  exact Prod.ext (h _) (h _)

theorem isPositiveChart_push (h : IsPositiveChart A.1 A.2 V φ) :
    IsPositiveChart (push Ψ A).1 (push Ψ A).2 V (Ψ ∘ φ) :=
  h.comp_homeomorph Ψ.toHomeomorph Ψ.contMDiff.contDiff fun q hq => by
    have h1 := wedge_push Ψ A (φ q) (fderiv ℝ φ q (1, 0)) (fderiv ℝ φ q (0, 1))
    exact h1.symm ▸ h.wedge_pos hq

/-- The positive parametrizations of the image of a surface. -/
theorem isPositiveChart_push_iff {φ : ℝ × ℝ → E'} :
    IsPositiveChart (push Ψ A).1 (push Ψ A).2 V φ ↔ IsPositiveChart A.1 A.2 V (Ψ.symm ∘ φ) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := isPositiveChart_push Ψ.symm h
    rwa [push_symm_push] at h1
  · have h1 := isPositiveChart_push Ψ h
    rwa [← Function.comp_assoc, show (Ψ ∘ Ψ.symm : _ → _) = id from funext Ψ.apply_symm_apply,
      Function.id_comp] at h1

/-- The points of the image of a surface. -/
theorem mem_push_iff {p : E'} : p ∈ (push Ψ A).1 ↔ Ψ.symm p ∈ A.1 :=
  ⟨fun ⟨q, hq, e⟩ => by rwa [← e, Ψ.symm_apply_apply], fun hq => ⟨_, hq, Ψ.apply_symm_apply p⟩⟩

/-- The image of a smooth oriented surface is one. -/
theorem exists_chart_push (hA : ∀ p ∈ A.1, ∃ V φ, IsPositiveChart A.1 A.2 V φ ∧ p ∈ φ '' V) {p : E'}
    (hp : p ∈ (push Ψ A).1) :
    ∃ V φ, IsPositiveChart (push Ψ A).1 (push Ψ A).2 V φ ∧ p ∈ φ '' V := by
  obtain ⟨V, φ, hφ, q, hq, e⟩ := hA _ ((mem_push_iff Ψ).1 hp)
  exact ⟨V, _, isPositiveChart_push Ψ hφ, q, hq, by rw [Function.comp, e, Ψ.apply_symm_apply]⟩

variable {Ψ}

/-- The images of two surfaces that agree over `U` agree over the image of `U`. -/
theorem AgreeOn.push (h : AgreeOn U A B) :
    AgreeOn (Ψ.symm ⁻¹' U) (push Ψ A) (push Ψ B) where
  mem_iff p hp := by
    rw [mem_push_iff, mem_push_iff]
    exact h.mem_iff _ hp
  chart_iff V φ hφ := by
    rw [isPositiveChart_push_iff, isPositiveChart_push_iff]
    exact h.chart_iff V _ hφ

/-- Let `B` be the image of `A` under `Ψ` over `U`.  If `Φ` after `Ψ` is `Φ'` there, the image of
`B` under `Φ` is that of `A` under `Φ'`. -/
theorem AgreeOn.push_of_eqOn {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    {U : Set E'} {B : Surface E'} (h : AgreeOn U (TangleCobordism.push Ψ A) B)
    {Φ : E' ≃ₘ⟮𝓘(ℝ, E'), 𝓘(ℝ, E'')⟯ E''} {Φ' : E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E'')⟯ E''}
    (he : ∀ p, Ψ p ∈ U → Φ (Ψ p) = Φ' p) :
    AgreeOn (Φ.symm ⁻¹' U) (TangleCobordism.push Φ B) (TangleCobordism.push Φ' A) := by
  have e : ∀ p, Φ.symm p ∈ U → Φ'.symm p = Ψ.symm (Φ.symm p) := fun p hp => by
    have h1 := he (Ψ.symm (Φ.symm p)) (by rwa [Ψ.apply_symm_apply])
    rw [Ψ.apply_symm_apply, Φ.apply_symm_apply] at h1
    conv_lhs => rw [h1, Φ'.symm_apply_apply]
  refine ⟨fun p hp => ?_, fun V φ hφ => ?_⟩
  · rw [mem_push_iff, mem_push_iff, e p hp]
    exact (h.mem_iff _ hp).symm.trans (mem_push_iff Ψ)
  · rw [isPositiveChart_push_iff, isPositiveChart_push_iff]
    refine ((h.chart_iff V _ hφ).symm.trans (isPositiveChart_push_iff Ψ)).trans ?_
    have e' : EqOn (Φ'.symm ∘ φ) (Ψ.symm ∘ Φ.symm ∘ φ) V := fun q hq => e _ (hφ hq)
    exact ⟨fun h => isPositiveChart_congr h e', fun h => isPositiveChart_congr h e'.symm⟩

end Push

end FurtherTheorems.TangleCobordism
