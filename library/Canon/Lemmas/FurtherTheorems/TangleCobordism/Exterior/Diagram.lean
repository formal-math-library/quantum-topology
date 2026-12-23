/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Exterior.Close
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Gluing.Diagram

/-!
# The plane diagram of a closed tangle

If the tangles `T` and `T₀` are in generic position, so is the link that `T` and the mirror image of
`T₀` form.  Its crossings are those of `T` and the mirror images of those of `T₀`.

## Main definitions

* `FurtherTheorems.TangleCobordism.closeDiagram`: the plane diagram of the link.
* `FurtherTheorems.TangleCobordism.crossings_closeDiagram`: its crossings.
-/

open Set
open scoped ContDiff Topology Manifold

namespace FurtherTheorems.TangleCobordism

open TangleB (proj det2 toDiagramSpace toDiagramSpaceL planeEquiv)

section Rays

variable {k l : ℕ} {T : TangleB k l}

/-- The projected velocity of a tangle in generic position vanishes nowhere, also on the
half-lines. -/
theorem HasRays.proj_deriv_ne_zero (hT : HasRays T) (hg : T.HasGenericProjection)
    (x : Fin k ⊕ Fin l) (s : ℝ) : proj (deriv (T.curve x) s) ≠ 0 := by
  rcases x with i | j
  · by_cases hs : s ∈ Icc (0 : ℝ) 1
    · exact hg.1 _ (TangleB.curve_mem_jets T (Sum.inl i) fun _ _ => hs)
    · show proj (deriv (T.arc i) s) ≠ 0
      rcases lt_or_ge s 0 with h | h
      · rw [hT.deriv_of_neg i h]
        simp [proj, inward_ne_zero]
      · rw [hT.deriv_of_one_lt i (not_le.1 fun h1 => hs ⟨h, h1⟩)]
        simp [proj, inward_ne_zero]
  · exact hg.1 _ (TangleB.curve_mem_jets T (Sum.inr j) (t := s) fun _ h => by simp at h)

/-- Two points of a tangle with the same projection lie in the box. -/
theorem HasRays.mem_Icc_of_proj_eq (hT : HasRays T) {x y : Fin k ⊕ Fin l} {s t : ℝ}
    (he : proj (T.curve x s) = proj (T.curve y t)) (hne : T.curve x s ≠ T.curve y t) :
    ∀ i, x = Sum.inl i → s ∈ Icc (0 : ℝ) 1 := by
  rintro i rfl
  by_contra hs
  exact hne (hT.eq_of_proj_eq hs y t he)

/-- The double points of the projection are transversal. -/
theorem HasRays.det2_ne_zero (hT : HasRays T) (hg : T.HasGenericProjection) {x y : Fin k ⊕ Fin l}
    {s t : ℝ} (he : proj (T.curve x s) = proj (T.curve y t)) (hne : T.curve x s ≠ T.curve y t) :
    det2 (proj (deriv (T.curve x) s)) (proj (deriv (T.curve y) t)) ≠ 0 :=
  hg.2.1 _ (TangleB.curve_mem_jets T x (hT.mem_Icc_of_proj_eq he hne)) _
    (TangleB.curve_mem_jets T y (hT.mem_Icc_of_proj_eq he.symm hne.symm)) hne he

/-- The projection has no triple points. -/
theorem HasRays.no_triple (hT : HasRays T) (hg : T.HasGenericProjection) {x y z : Fin k ⊕ Fin l}
    {s t u : ℝ} (h1 : proj (T.curve x s) = proj (T.curve y t))
    (h2 : proj (T.curve y t) = proj (T.curve z u)) : T.curve x s = T.curve y t ∨
      T.curve y t = T.curve z u ∨ T.curve x s = T.curve z u := by
  by_contra hc
  obtain ⟨h3, h4, h5⟩ := not_or.1 hc |>.imp_right not_or.1
  have hm : ∀ (x : Fin k ⊕ Fin l) {s : ℝ}, (∀ i, x = Sum.inl i → s ∈ Icc (0 : ℝ) 1) →
      T.curve x s ∈ T.carrier := fun x s hs => TangleB.curve_mem_carrier T x hs
  rcases hg.2.2 _ (hm x (hT.mem_Icc_of_proj_eq h1 h3)) _ (hm y (hT.mem_Icc_of_proj_eq h2 h4)) _
    (hm z (hT.mem_Icc_of_proj_eq h2.symm (Ne.symm h4))) h1 h2 with h | h | h
  exacts [h3 h, h4 h, h5 h]

end Rays

variable {k l k₀ l₀ : ℕ} {T₀ : TangleB k₀ l₀} {T : TangleB k l} {a b : Fin k ≃ Fin k₀}

/-- The projection of a piece of the closed tangle. -/
theorem vertProj_closePiece (T₀ : TangleB k₀ l₀) (T : TangleB k l)
    (x : (Fin k ⊕ Fin l) ⊕ (Fin k₀ ⊕ Fin l₀)) (u : ℝ) :
    Diagram.vertProj (closePiece T₀ T x u) = planeEquiv (proj (boxPiece T₀ T x u)) :=
  TangleB.vertProj_toDiagramSpace _

/-- The projected velocity of a piece of the closed tangle. -/
theorem vertProj_deriv_closePiece (T₀ : TangleB k₀ l₀) (T : TangleB k l)
    (x : (Fin k ⊕ Fin l) ⊕ (Fin k₀ ⊕ Fin l₀)) (u : ℝ) :
    Diagram.vertProj (deriv (closePiece T₀ T x) u) =
      planeEquiv (proj (deriv (boxPiece T₀ T x) u)) := by
  have h1 : HasDerivAt (closePiece T₀ T x) (toDiagramSpaceL (deriv (boxPiece T₀ T x) u)) u :=
    toDiagramSpaceL.hasFDerivAt.comp_hasDerivAt u
      ((contDiff_boxPiece T₀ T x).differentiable (by simp)).differentiableAt.hasDerivAt
  rw [h1.deriv]
  exact TangleB.vertProj_toDiagramSpace _

/-- Points of the mirror image with the same projection come from such points of the tangle. -/
theorem proj_curve_eq_of_boxPiece_inr (h₀ : HasRays T₀) {x y : Fin k₀ ⊕ Fin l₀} {u v : ℝ}
    (hu : u ∈ Ico (0 : ℝ) 1) (hv : v ∈ Ico (0 : ℝ) 1)
    (e : proj (boxPiece T₀ T (Sum.inr x) u) = proj (boxPiece T₀ T (Sum.inr y) v)) :
    proj (T₀.curve x (curvePar x u)) = proj (T₀.curve y (curvePar y v)) := by
  rw [boxPiece_inr, boxPiece_inr] at e
  exact injOn_outer T₀.height_pos (curve_mem_outerStrip h₀ x hu) (curve_mem_outerStrip h₀ y hv) e

/-- Two tangles in generic position form a link in general position. -/
theorem isGenericWeave_closePiece (h₀ : HasRays T₀) (h : HasRays T) (he : EndsAgree T₀ T a b)
    (hg₀ : T₀.HasGenericProjection) (hg : T.HasGenericProjection) :
    IsGenericWeave (closePiece T₀ T) where
  immersed x s hs := by
    rw [vertProj_deriv_closePiece]
    refine planeEquiv.map_ne_zero_iff.2 ?_
    rcases x with x | x
    · rw [deriv_boxPiece_inl T₀ h]
      exact smul_ne_zero (deriv_innerPar_pos x s).ne' (h.proj_deriv_ne_zero hg x _)
    · rw [proj_deriv_boxPiece_inr h₀]
      exact smul_ne_zero (deriv_curvePar_neg x s).ne fun h1 => h₀.proj_deriv_ne_zero hg₀ x _
        (eq_zero_of_fderiv_outer_eq_zero T₀.height_pos (curve_mem_strip h₀ x hs).1 h1)
  transversal x y s hs t ht e hne := by
    rw [vertProj_closePiece, vertProj_closePiece, planeEquiv.injective.eq_iff] at e
    rw [vertProj_deriv_closePiece, vertProj_deriv_closePiece, TangleB.planeDet_planeEquiv]
    have hne : boxPiece T₀ T x s ≠ boxPiece T₀ T y t := fun h => hne (congrArg toDiagramSpace h)
    have hsmul : ∀ (r r' : ℝ) (v w : ℝ × ℝ), det2 (r • v) (r' • w) = r * r' * det2 v w :=
      fun r r' v w => by
        simp only [det2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
    rcases x with x | x <;> rcases y with y | y
    · rw [deriv_boxPiece_inl T₀ h, deriv_boxPiece_inl T₀ h]
      rw [boxPiece_inl, boxPiece_inl] at e hne
      exact (hsmul _ _ _ _).trans_ne (mul_ne_zero (mul_pos (deriv_innerPar_pos x s)
        (deriv_innerPar_pos y t)).ne' (h.det2_ne_zero hg e hne))
    · exact absurd e (proj_boxPiece_inl_ne_inr h₀ h he x y hs ht)
    · exact absurd e.symm (proj_boxPiece_inl_ne_inr h₀ h he y x ht hs)
    · rw [proj_deriv_boxPiece_inr h₀, proj_deriv_boxPiece_inr h₀, hsmul]
      have e' := proj_curve_eq_of_boxPiece_inr h₀ hs ht e
      rw [← e', det2_map]
      refine mul_ne_zero (mul_pos_of_neg_of_neg (deriv_curvePar_neg x s)
        (deriv_curvePar_neg y t)).ne' (mul_ne_zero (det2_fderiv_outer_neg T₀.height_pos
          (curve_mem_strip h₀ x hs).1).ne (h₀.det2_ne_zero hg₀ e' fun h1 => hne ?_))
      rw [boxPiece_inr, boxPiece_inr, h1]
  no_triple x y z s hs t ht u hu e e' := by
    rw [vertProj_closePiece, vertProj_closePiece, planeEquiv.injective.eq_iff] at e e'
    have hc : ∀ {x y s t}, boxPiece T₀ T x s = boxPiece T₀ T y t →
      closePiece T₀ T x s = closePiece T₀ T y t := fun h => congrArg toDiagramSpace h
    rcases x with x | x <;> rcases y with y | y
    · rcases z with z | z
      · rw [boxPiece_inl, boxPiece_inl] at e e'
        refine (h.no_triple hg e e').imp (fun h1 => hc ?_) (Or.imp (fun h1 => hc ?_)
          fun h1 => hc ?_) <;> rwa [boxPiece_inl, boxPiece_inl]
      · exact absurd e' (proj_boxPiece_inl_ne_inr h₀ h he y z ht hu)
    · exact absurd e (proj_boxPiece_inl_ne_inr h₀ h he x y hs ht)
    · exact absurd e.symm (proj_boxPiece_inl_ne_inr h₀ h he y x ht hs)
    · rcases z with z | z
      · exact absurd e'.symm (proj_boxPiece_inl_ne_inr h₀ h he z y hu ht)
      · refine (h₀.no_triple hg₀ (proj_curve_eq_of_boxPiece_inr h₀ hs ht e)
          (proj_curve_eq_of_boxPiece_inr h₀ ht hu e')).imp (fun h1 => hc ?_) (Or.imp
            (fun h1 => hc ?_) fun h1 => hc ?_) <;> rw [boxPiece_inr, boxPiece_inr, h1]

/-- The plane diagram of the link that two tangles in generic position form. -/
noncomputable def closeDiagram (h₀ : HasRays T₀) (h : HasRays T) (he : EndsAgree T₀ T a b)
    (hg₀ : T₀.HasGenericProjection) (hg : T.HasGenericProjection) :
    Diagram.PlaneDiagram (numCyc (closePerm l l₀ a b)) :=
  glueDiagram (isWeave_closePiece h₀ h he) (isGenericWeave_closePiece h₀ h he hg₀ hg)

/-- The diagram is the projection of the link. -/
theorem isProjectionOf_closeDiagram (h₀ : HasRays T₀) (h : HasRays T) (he : EndsAgree T₀ T a b)
    (hg₀ : T₀.HasGenericProjection) (hg : T.HasGenericProjection) :
    (closeDiagram h₀ h he hg₀ hg).IsProjectionOf (closeLink h₀ h he) :=
  isProjectionOf_glueDiagram _ _

/-- The crossings of the closed tangle are those of `T` and the mirror images of those of `T₀`. -/
theorem crossings_closeDiagram (h₀ : HasRays T₀) (h : HasRays T) (he : EndsAgree T₀ T a b)
    (hg₀ : T₀.HasGenericProjection) (hg : T.HasGenericProjection) :
    (closeDiagram h₀ h he hg₀ hg).crossings =
      planeEquiv '' (T.crossings ∪ outer T₀.height '' T₀.crossings) := by
  have hc : ∀ {x y s t}, closePiece T₀ T x s ≠ closePiece T₀ T y t →
      boxPiece T₀ T x s ≠ boxPiece T₀ T y t := fun h1 h2 => h1 (congrArg toDiagramSpace h2)
  ext q
  rw [closeDiagram, mem_crossings_glueDiagram]
  constructor
  · rintro ⟨x, s, hs, y, t, ht, rfl, e, hne⟩
    rw [vertProj_closePiece, vertProj_closePiece, planeEquiv.injective.eq_iff] at e
    rw [vertProj_closePiece]
    refine mem_image_of_mem _ ?_
    have hne := hc hne
    rcases x with x | x <;> rcases y with y | y
    · rw [boxPiece_inl, boxPiece_inl] at e hne
      rw [boxPiece_inl]
      exact Or.inl ⟨_, TangleB.curve_mem_carrier T x (h.mem_Icc_of_proj_eq e.symm hne), _,
        TangleB.curve_mem_carrier T y (h.mem_Icc_of_proj_eq e hne.symm), hne, rfl, e⟩
    · exact absurd e.symm (proj_boxPiece_inl_ne_inr h₀ h he x y hs ht)
    · exact absurd e (proj_boxPiece_inl_ne_inr h₀ h he y x ht hs)
    · have e' := proj_curve_eq_of_boxPiece_inr h₀ ht hs e
      rw [boxPiece_inr, boxPiece_inr] at hne
      rw [boxPiece_inr]
      have hne' : T₀.curve x (curvePar x s) ≠ T₀.curve y (curvePar y t) := fun h1 =>
        hne (congrArg _ h1)
      exact Or.inr ⟨_, ⟨_, TangleB.curve_mem_carrier T₀ x (h₀.mem_Icc_of_proj_eq e'.symm hne'), _,
        TangleB.curve_mem_carrier T₀ y (h₀.mem_Icc_of_proj_eq e' hne'.symm), hne', rfl, e'⟩, rfl⟩
  · rintro ⟨_, ⟨p, hp, q, hq, hne, rfl, e⟩ | ⟨_, ⟨p, hp, q, hq, hne, rfl, e⟩, rfl⟩, rfl⟩
    · obtain ⟨x, s, hs, rfl⟩ := exists_boxPiece_inl T₀ hp
      obtain ⟨y, t, ht, rfl⟩ := exists_boxPiece_inl T₀ hq
      exact ⟨_, s, hs, _, t, ht, vertProj_closePiece _ _ _ _, (vertProj_closePiece _ _ _ _).trans
        (congrArg _ e), fun h1 => hne (TangleB.toDiagramSpace_injective h1)⟩
    · obtain ⟨x, s, hs, rfl⟩ := exists_curve_curvePar_eq hp
      obtain ⟨y, t, ht, rfl⟩ := exists_curve_curvePar_eq hq
      refine ⟨Sum.inr x, s, hs, Sum.inr y, t, ht, ?_, ?_, fun h1 => hne ?_⟩
      · rw [vertProj_closePiece, boxPiece_inr]
        rfl
      · rw [vertProj_closePiece, boxPiece_inr, proj_outerSpace, e]
      · have h2 := TangleB.toDiagramSpace_injective h1
        rw [boxPiece_inr, boxPiece_inr] at h2
        exact eq_of_outerSpace_eq T₀.height_pos (curve_mem_outerStrip h₀ x hs)
          (curve_mem_outerStrip h₀ y ht) h2

end FurtherTheorems.TangleCobordism
