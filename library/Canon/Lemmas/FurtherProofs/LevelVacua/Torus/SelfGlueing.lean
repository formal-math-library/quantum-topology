/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.GlueingUnion
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.PairAssociativity

/-!
# A surface glued with itself and to another one

A surface is glued with itself and to a second surface, in either order.  The components along the
two glueings commute.

## Main results

* `FarTopology.ConformalBlocks.IsPairLabelling.cut`: the labels correspond.
* `FarTopology.ConformalBlocks.pairComponent_glueIso`: the components commute.
* `FarTopology.ConformalBlocks.glueIso_pairEmbedding`: **components of embedded tensors.**
-/

noncomputable section

open CategoryTheory BordismB BordismB.MarkedSurface
open ModularFunctor (LabelSet)
open scoped TensorProduct DirectSum Manifold ContDiff

namespace FarTopology.ConformalBlocks

variable {Λ : Type} [LabelSet Λ] {A K Z : Labeled Λ} {S T : MarkedSurface}
  {p q r₀ : S.points} {p' q' : T.points} {r : A.toMarkedSurface.points}
  {k : K.toMarkedSurface.points}
  {c : _} {G : S.Glueing p q c A.toMarkedSurface}
  {c' : _} {G' : T.Glueing p' q' c' Z.toMarkedSurface}
  {d : _} {H : (A.toMarkedSurface.union K.toMarkedSurface).Glueing
    (sumInl _ _ r) (sumInr _ _ k) d Z.toMarkedSurface}
  {d' : _} {H' : (S.union K.toMarkedSurface).Glueing (sumInl _ _ r₀) (sumInr _ _ k) d' T}

omit [LabelSet Λ] in
/-- The glueing of a surface with itself beside another surface commutes with that to the other
surface. -/
theorem exists_glueing_beside
    (hcomm : ∀ y ∉ Set.range H.seam, H.collapse y ∉ Sum.inl '' Set.range G.seam →
      Sum.map G.collapse id (H.collapse y) = H'.collapse (G'.collapse y)) :
    ∃ (c₁ : _) (G₁ : (S.union K.toMarkedSurface).Glueing (sumInl _ _ p) (sumInl _ _ q) c₁
        (A.toMarkedSurface.union K.toMarkedSurface)),
      (∀ y, G₁.collapse y = Sum.map G.collapse id y) ∧
      ∀ y ∉ Set.range H.seam, H.collapse y ∉ Set.range G₁.seam →
        G₁.collapse (H.collapse y) = H'.collapse (G'.collapse y) := by
  obtain ⟨c₁, G₁, hG₁⟩ := exists_glueing_union G K.toMarkedSurface
  refine ⟨c₁, G₁, hG₁, fun y hy hy' => (hG₁ _).trans (hcomm y hy fun ⟨w, hw, e⟩ => hy' ?_)⟩
  refine (G₁.mem_range_seam_iff _).2 ((hG₁ _).trans ?_)
  rw [← e]
  exact congrArg Sum.inl ((G.mem_range_seam_iff w).1 hw)

/-- Two commuting glueings, one of a surface with itself and one of two surfaces: the labels of the
second correspond on the surface which is cut by the first. -/
theorem IsPairLabelling.cut (h : IsPairLabelling H) (hr : G.collapse r = r₀)
    (hp : H'.collapse p' = Sum.inl p.1) (hq : H'.collapse q' = Sum.inl q.1)
    (hcomm : ∀ y ∉ Set.range H.seam, H.collapse y ∉ Sum.inl '' Set.range G.seam →
      Sum.map G.collapse id (H.collapse y) = H'.collapse (G'.collapse y)) (μ : Λ) :
    IsPairLabelling (A := Labeled.mk S (G.label A.label μ)) (a := r₀)
      (Z := Labeled.mk T (G'.label Z.label μ)) H' := by
  obtain ⟨c₁, G₁, hG₁, hG⟩ := exists_glueing_beside hcomm
  have hν : (Labeled.mk S (G.label A.label μ)).label r₀ = A.label r := G.label_collapse _ μ r r₀ hr
  intro x
  rw [hν]
  refine (label_label_eq_of_doubleCut G₁ H H' G' ((hG₁ _).trans (congrArg Sum.inl hr)) (hG₁ _) hp hq
    hG Z.label μ (A.label r) x).symm.trans ?_
  rw [show H.label Z.label (A.label r) = (A.sum K).label from funext h]
  exact label_union_left hG₁ (fun _ => rfl) x

variable [Finite Λ] (V : BordismB.ModularFunctor Λ)

/-- **The components along two commuting glueings commute.** -/
theorem pairComponent_glueIso (h : IsPairLabelling H) (hr : G.collapse r = r₀)
    (hp : H'.collapse p' = Sum.inl p.1) (hq : H'.collapse q' = Sum.inl q.1)
    (hcomm : ∀ y ∉ Set.range H.seam, H.collapse y ∉ Sum.inl '' Set.range G.seam →
      Sum.map G.collapse id (H.collapse y) = H'.collapse (G'.collapse y)) (μ : Λ)
    (x : V.obj Z) :
    pairComponent V (h.cut hr hp hq hcomm μ) (V.glueIso G' Z.label x μ) =
      TensorProduct.map
        (DirectSum.component ℂ Λ (fun μ => V.obj (Labeled.mk S (G.label A.label μ))) μ ∘ₗ
          (V.glueIso G A.label).toLinearMap) LinearMap.id (pairComponent V h x) := by
  obtain ⟨c₁, G₁, hG₁, hG⟩ := exists_glueing_beside hcomm
  have hν : (Labeled.mk S (G.label A.label μ)).label r₀ = A.label r := G.label_collapse _ μ r r₀ hr
  have ha : G₁.collapse (sumInl _ _ r).1 = (sumInl _ _ r₀).1 := (hG₁ _).trans (congrArg Sum.inl hr)
  have hb : G₁.collapse (sumInr _ _ k).1 = (sumInr _ _ k).1 := hG₁ _
  have hlab := label_label_eq_of_doubleCut G₁ H H' G' ha hb hp hq hG Z.label
  set ν := A.label r
  let ι : ∀ μ ν, Labeled.mk _ (G₁.label (H.label Z.label ν) μ) ⟶
      Labeled.mk _ (H'.label (G'.label Z.label μ) ν) := fun μ ν => idHom (funext (hlab μ ν))
  have hc : V.map (ι μ ν) (V.glueIso G₁ (H.label Z.label ν) (V.glueIso H Z.label x ν) μ) =
      V.glueIso H' (G'.label Z.label μ) (V.glueIso G' Z.label x μ) ν :=
    V.glueIso_comm G₁ H H' G' Z.label ι (fun _ _ => rfl) ha hb hp hq hG x μ ν
  let j : Labeled.mk _ (H'.label (G'.label Z.label μ) ν) ⟶
      (Labeled.mk S (G.label A.label μ)).sum K :=
    idHom (funext fun y => hν ▸ h.cut hr hp hq hcomm μ y)
  let ι' : ∀ μ, Labeled.mk _ (G₁.label ((Labeled.mk A.toMarkedSurface A.label).sum
      (Labeled.mk K.toMarkedSurface K.label)).label μ) ⟶
      (Labeled.mk S (G.label A.label μ)).sum (Labeled.mk K.toMarkedSurface K.label) := fun μ =>
    idHom (funext fun w => label_union_left hG₁ (fun _ => rfl) w)
  obtain ⟨j', hj', e'⟩ := glueIso_map_idHom (V := V) G₁ (pairHom h) rfl μ (V.glueIso H Z.label x ν)
  refine (pairComponent_eq_of_eq (h.cut hr hp hq hcomm μ) hν j rfl _).trans ?_
  refine Eq.trans ?_ (V.glueIso_sum_left G G₁ A.label K.label ι' (fun _ => rfl) hG₁
    (V.map (pairHom h) (V.glueIso H Z.label x ν)) μ)
  refine congrArg (V.unionIso (Labeled.mk S (G.label A.label μ)) K) ?_
  refine (congrArg (fun w => V.map j w) hc.symm).trans ((map_comp_apply V _ _ _).symm.trans ?_)
  refine Eq.trans ?_ ((congrArg (fun w => V.map (ι' μ) w) e').trans
    (map_comp_apply V _ _ _).symm).symm
  refine map_congr_toMorphism ?_ _
  show (Morphism.id _).comp (Morphism.id _) = (Morphism.id _).comp j'.toMorphism
  rw [hj']
  rfl

/-- An embedded tensor has one summand. -/
theorem glueIso_pairEmbedding_of_ne (h : IsPairLabelling H) (y : V.obj A ⊗[ℂ] V.obj K) {κ : Λ}
    (hκ : κ ≠ A.label r) : V.glueIso H Z.label (pairEmbedding V h y) κ = 0 := by
  classical
  refine (congrArg (fun w => w κ) ((V.glueIso H Z.label).apply_symm_apply _)).trans ?_
  rw [LinearMap.comp_apply, DirectSum.lof_eq_of]
  exact DirectSum.of_eq_of_ne _ _ _ hκ

/-- **The component of an embedded tensor is the embedded component.** -/
theorem glueIso_pairEmbedding (h : IsPairLabelling H) (hr : G.collapse r = r₀)
    (hp : H'.collapse p' = Sum.inl p.1) (hq : H'.collapse q' = Sum.inl q.1)
    (hcomm : ∀ y ∉ Set.range H.seam, H.collapse y ∉ Sum.inl '' Set.range G.seam →
      Sum.map G.collapse id (H.collapse y) = H'.collapse (G'.collapse y)) (μ : Λ)
    (y : V.obj A) (t : V.obj K) :
    V.glueIso G' Z.label (pairEmbedding V h (y ⊗ₜ[ℂ] t)) μ =
      pairEmbedding V (h.cut hr hp hq hcomm μ) (V.glueIso G A.label y μ ⊗ₜ[ℂ] t) := by
  set x := pairEmbedding V h (y ⊗ₜ[ℂ] t)
  set k' := h.cut hr hp hq hcomm μ
  have hν : (Labeled.mk S (G.label A.label μ)).label r₀ = A.label r := G.label_collapse _ μ r r₀ hr
  refine (V.glueIso H' (G'.label Z.label μ)).injective (DFinsupp.ext fun κ => ?_)
  by_cases hκ : κ = (Labeled.mk S (G.label A.label μ)).label r₀
  · subst hκ
    refine (bijective_map V (pairHom k')).injective ((V.unionIso _ K).injective ?_)
    refine (pairComponent_apply V k' _).symm.trans (Eq.trans ?_ (pairComponent_apply V k' _))
    refine Eq.trans ?_ (pairComponent_pairEmbedding k' _).symm
    refine (pairComponent_glueIso V h hr hp hq hcomm μ x).trans ?_
    rw [pairComponent_pairEmbedding]
    rfl
  · refine Eq.trans ?_ (glueIso_pairEmbedding_of_ne V k' _ hκ).symm
    obtain ⟨c₁, G₁, hG₁, hG⟩ := exists_glueing_beside hcomm
    have ha : G₁.collapse (sumInl _ _ r).1 = (sumInl _ _ r₀).1 :=
      (hG₁ _).trans (congrArg Sum.inl hr)
    have hb : G₁.collapse (sumInr _ _ k).1 = (sumInr _ _ k).1 := hG₁ _
    have hlab := label_label_eq_of_doubleCut G₁ H H' G' ha hb hp hq hG Z.label
    refine (V.glueIso_comm G₁ H H' G' Z.label (fun μ ν => idHom (funext (hlab μ ν)))
      (fun _ _ => rfl) ha hb hp hq hG x μ κ).symm.trans ?_
    rw [glueIso_pairEmbedding_of_ne V h _ (hν ▸ hκ), map_zero]
    exact map_zero _

end FarTopology.ConformalBlocks
