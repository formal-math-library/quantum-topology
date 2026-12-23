/-
Composition of unoriented bordisms: the composite of the proofs and the official gluing.
-/
import Canon.Bordism.Unoriented.Forget
import Canon.Bridge.Proofs.Bordism.Unoriented.Gluing
import Canon.Lemmas.Links2.Proofs.Bordism.Structure

/-!
# Composition of unoriented bordisms

A bordism of the proofs, `Canon.UnorientedBordism X Y`, and an official bordism without orientation,
`Unoriented.BordismB M N`, are the same notion: a compact manifold with collars of its two ends.
They differ in the order of the factors of a collar, hence in the model space of the charts.  The
composite `Canon.UnorientedBordism.comp` and the official gluing are the same operation, in every
dimension; for oriented bordisms the official gluing is `BordismB.glue`, of which the composite of
the proofs keeps everything but the orientation.

## Main definitions

* `Published2.Links.UnorientedBordism.officialEquiv`: the bijection between the two types of
  bordisms, which keeps the space and the collars.

## Main results

* `Published2.Links.UnorientedBordism.official_equiv_iff`: two bordisms are equivalent in the proofs
  exactly when the official bordisms are.
* `Published2.Links.UnorientedBordism.isGluing_official_comp`: the composite is an official gluing
  of the two bordisms, by the inclusions of the two pieces.
* `Published2.Links.UnorientedBordism.official_comp_equiv_glue`: it is equivalent to the official
  glue.
* `Published2.Links.UnorientedBordism.comp_isEquivalent_forget_glue`: for two oriented bordisms it
  is equivalent to `BordismB.glue` without its orientation.
-/

open scoped Manifold ContDiff Topology
open Set Function
open Unoriented.BordismB (collarCoords collarCoords_inr_zero collarHomeomorph)
open Unoriented.BordismB.ClosedManifold (ofOther)
open Published2.Links.Bordism (chartedSpace_modelChange_symm)

noncomputable section

namespace Published2.Links.UnorientedBordism

variable {m : ℕ} {X Y Z : Canon.ClosedManifold m}

/-! ### The bijection of the two types of bordisms -/

/-- A bordism of the proofs as an official bordism: the same space, charted over the half-space, and
the same collars, with the half line as the first factor. -/
@[reducible]
def official (W : Canon.UnorientedBordism X Y) : Unoriented.BordismB (ofOther X) (ofOther Y) :=
  Unoriented.BordismB.ofOther (M := ofOther X) (N := ofOther Y) W

/-- An official bordism as a bordism of the proofs: the same space, charted over `ℝᵐ × [0, ∞)`, and
the same collars, with the half line as the second factor. -/
@[reducible]
def ofOfficial (W : Unoriented.BordismB (ofOther X) (ofOther Y)) : Canon.UnorientedBordism X Y :=
  W.toOther

/-- Two bordisms of the proofs with the same data are equal. -/
theorem unorientedBordism_ext {W V : Canon.UnorientedBordism X Y} (hA : W.carrier = V.carrier)
    (ht : W.topologicalSpace ≍ V.topologicalSpace) (hc : W.chartedSpace ≍ V.chartedSpace)
    (hi : W.inCollar ≍ V.inCollar) (hj : W.outCollar ≍ V.outCollar) : W = V := by
  cases W
  cases V
  rw [Canon.UnorientedBordism.mk.injEq]
  exact ⟨hA, ht, hc, hi, hj⟩

/-- Two official bordisms with the same data are equal. -/
theorem bordismB_ext {M N : Unoriented.BordismB.ClosedManifold m} {W V : Unoriented.BordismB M N}
    (hA : W.carrier = V.carrier) (ht : W.topologicalSpace ≍ V.topologicalSpace)
    (hc : W.chartedSpace ≍ V.chartedSpace) (hi : W.inCollar ≍ V.inCollar)
    (hj : W.outCollar ≍ V.outCollar) : W = V := by
  cases W
  cases V
  rw [Unoriented.BordismB.mk.injEq]
  exact ⟨hA, ht, hc, hi, hj⟩

/-- Reading a bordism of the proofs officially and back changes nothing. -/
theorem ofOfficial_official (W : Canon.UnorientedBordism X Y) : ofOfficial (official W) = W :=
  unorientedBordism_ext (W := ofOfficial (official W)) (V := W) rfl HEq.rfl
    (heq_of_eq (chartedSpace_modelChange_symm (P := W.carrier) (collarHomeomorph m)
      (fun _ => mem_univ _) (fun _ => mem_univ _))) HEq.rfl HEq.rfl

/-- Reading an official bordism in the proofs and back changes nothing. -/
theorem official_ofOfficial (W : Unoriented.BordismB (ofOther X) (ofOther Y)) :
    official (ofOfficial W) = W :=
  bordismB_ext (W := official (ofOfficial W)) (V := W) rfl HEq.rfl
    (heq_of_eq (chartedSpace_modelChange_symm (P := W.carrier) (collarHomeomorph m).symm
      (fun _ => mem_univ _) (fun _ => mem_univ _))) HEq.rfl HEq.rfl

/-- **Unoriented bordisms.**  The bordisms of the proofs from `X` to `Y` are in bijection with the
official bordisms from `X` to `Y`.  The bijection keeps the space and the collars; the half line
moves to the first place. -/
@[simps] def officialEquiv :
    Canon.UnorientedBordism X Y ≃ Unoriented.BordismB (ofOther X) (ofOther Y) where
  toFun := official
  invFun := ofOfficial
  left_inv := ofOfficial_official
  right_inv := official_ofOfficial

/-! ### Points and equivalence -/

/-- The identity from a bordism of the proofs to the official bordism, as a diffeomorphism. -/
def officialDiffeomorph (W : Canon.UnorientedBordism X Y) :
    W.carrier ≃ₘ^∞⟮Canon.collarModel m, 𝓡∂ (m + 1)⟯ (official W).carrier :=
  Manifold.EuclideanProdOverHalfSpace.diffeomorph (collarCoords m) (collarCoords_inr_zero m)
    W.carrier ∞

/-- A point of a bordism of the proofs as a point of the official bordism. -/
def officialPoint (W : Canon.UnorientedBordism X Y) : W.carrier ≃ (official W).carrier :=
  (officialDiffeomorph W).toEquiv

/-- The incoming collar of the official bordism is that of the bordism, with the factors
exchanged. -/
theorem official_inCollar (W : Canon.UnorientedBordism X Y) (p : EuclideanHalfSpace 1 × X.carrier) :
    (official W).inCollar p = officialPoint W (W.inCollar p.swap) :=
  rfl

/-- The outgoing collar of the official bordism is that of the bordism, with the factors
exchanged. -/
theorem official_outCollar (W : Canon.UnorientedBordism X Y)
    (p : EuclideanHalfSpace 1 × Y.carrier) :
    (official W).outCollar p = officialPoint W (W.outCollar p.swap) :=
  rfl

/-- Two bordisms of the proofs are equivalent exactly when the official bordisms are. -/
theorem official_equiv_iff {W V : Canon.UnorientedBordism X Y} :
    (official W).Equiv (official V) ↔ W.IsEquivalent V := by
  rw [← Unoriented.BordismB.isEquivalent_toOther_iff]
  exact iff_of_eq (congrArg₂ Canon.UnorientedBordism.IsEquivalent (ofOfficial_official W)
    (ofOfficial_official V))

/-- A map of bordisms that is a local diffeomorphism at a point is one between the official
bordisms. -/
theorem isLocalDiffeomorphAt_officialPoint {X' Y' : Canon.ClosedManifold m}
    {W : Canon.UnorientedBordism X Y} {V : Canon.UnorientedBordism X' Y'}
    {f : W.carrier → V.carrier} {w : W.carrier}
    (hf : IsLocalDiffeomorphAt (Canon.collarModel m) (Canon.collarModel m) ∞ f w) :
    IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞
      (officialPoint V ∘ f ∘ (officialPoint W).symm) (officialPoint W w) :=
  (((officialDiffeomorph W).symm.isLocalDiffeomorph (officialPoint W w)).comp _ _ (g := f) hf).comp
    _ _ ((officialDiffeomorph V).isLocalDiffeomorph _)

/-! ### Composition -/

/-- A point lies off the outgoing boundary exactly when it does so in the official bordism. -/
theorem notMem_outSeam_official_iff (W : Canon.UnorientedBordism X Y) (w : W.carrier) :
    officialPoint W w ∉ (official W).outCollar '' {p | p.1.1 0 = 0} ↔
      w ∉ range fun y => W.outCollar (y, 0) := by
  rw [Unoriented.BordismB.IsGluing.mem_outSeam_iff]
  simp only [mem_range, BordismB.halfLineMk_zero]
  exact not_congr (exists_congr fun _ =>
    ⟨fun h => ((officialPoint W).injective h).symm, fun h => congrArg (officialPoint W) h.symm⟩)

/-- A point lies off the incoming boundary exactly when it does so in the official bordism. -/
theorem notMem_inSeam_official_iff (W : Canon.UnorientedBordism X Y) (w : W.carrier) :
    officialPoint W w ∉ (official W).inCollar '' {p | p.1.1 0 = 0} ↔
      w ∉ range fun x => W.inCollar (x, 0) := by
  rw [Unoriented.BordismB.IsGluing.mem_inSeam_iff]
  simp only [mem_range, BordismB.halfLineMk_zero]
  exact not_congr (exists_congr fun _ =>
    ⟨fun h => ((officialPoint W).injective h).symm, fun h => congrArg (officialPoint W) h.symm⟩)

variable (W : Canon.UnorientedBordism X Y) (W' : Canon.UnorientedBordism Y Z)

/-- The inclusion of the first of two bordisms in their composite, between the official bordisms. -/
def officialInl : (official W).carrier → (official (W.comp W')).carrier :=
  officialPoint (W.comp W') ∘ (W.gluing W').inl ∘ (officialPoint W).symm

/-- The inclusion of the second of two bordisms in their composite, between the official
bordisms. -/
def officialInr : (official W').carrier → (official (W.comp W')).carrier :=
  officialPoint (W.comp W') ∘ (W.gluing W').inr ∘ (officialPoint W').symm

/-- The bicollar of the common boundary is the seam of the composite. -/
theorem bicollar_official_comp :
    Unoriented.BordismB.bicollar (official W) (official W') (officialInl W W') (officialInr W W') =
      officialPoint (W.comp W') ∘ (W.gluing W').seam ∘ Prod.swap := by
  funext q
  show _ = officialPoint (W.comp W') ((W.gluing W').seam q.swap)
  unfold Unoriented.BordismB.bicollar Canon.Manifold.CollarGluing.seam
  rw [BordismB.halfLineMk_eq, BordismB.halfLineMk_eq]
  by_cases hq : q.1 ≤ 0
  · rw [if_pos hq, if_pos (show q.swap.2 ≤ 0 from hq)]
    rfl
  · rw [if_neg hq, if_neg (show ¬q.swap.2 ≤ 0 from hq)]
    rfl

/-- **Composition of unoriented bordisms.**  The composite of two bordisms of the proofs is a gluing
of them in the official sense, by the inclusions of the two pieces. -/
theorem isGluing_official_comp :
    Unoriented.BordismB.IsGluing (official W) (official W') (official (W.comp W'))
      (officialInl W W') (officialInr W W') := by
  have hp {A B : Canon.ClosedManifold m} (V : Canon.UnorientedBordism A B) :
      Continuous (officialPoint V) := (officialDiffeomorph V).continuous
  have hs {A B : Canon.ClosedManifold m} (V : Canon.UnorientedBordism A B) :
      Continuous (officialPoint V).symm := (officialDiffeomorph V).symm.continuous
  refine Unoriented.BordismB.IsGluing.mk ((hp _).comp ((W.gluing W').continuous_inl.comp (hs W)))
    ((hp _).comp ((W.gluing W').continuous_inr.comp (hs W')))
    ((officialPoint _).injective.comp
      ((W.gluing W').inl_injective.comp (officialPoint W).symm.injective))
    ((officialPoint _).injective.comp
      ((W.gluing W').inr_injective.comp (officialPoint W').symm.injective))
    ?_ ?_ ?_ ?_ ?_ ⟨1, one_pos, fun p _ => rfl⟩ ⟨1, one_pos, fun p _ => rfl⟩
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨x, rfl⟩ := (officialPoint (W.comp W')).surjective x
    obtain ⟨w, rfl⟩ | ⟨w, rfl⟩ := (W.gluing W').exists_inl_or_inr x
    exacts [.inl ⟨officialPoint W w, rfl⟩, .inr ⟨officialPoint W' w, rfl⟩]
  · intro w₁ w₂
    obtain ⟨w₁, rfl⟩ := (officialPoint W).surjective w₁
    obtain ⟨w₂, rfl⟩ := (officialPoint W').surjective w₂
    refine (officialPoint (W.comp W')).injective.eq_iff.trans
      ((W.gluing W').inl_eq_inr_iff.trans (exists_congr fun y => ?_))
    rw [BordismB.halfLineMk_zero]
    exact and_congr ⟨fun h => congrArg (officialPoint W) h, fun h => (officialPoint W).injective h⟩
      ⟨fun h => congrArg (officialPoint W') h, fun h => (officialPoint W').injective h⟩
  · intro w hw
    obtain ⟨w, rfl⟩ := (officialPoint W).surjective w
    exact isLocalDiffeomorphAt_officialPoint (V := W.comp W')
      ((W.gluing W').isLocalDiffeomorphAt_inl ((notMem_outSeam_official_iff W w).1 hw))
  · intro w hw
    obtain ⟨w, rfl⟩ := (officialPoint W').surjective w
    exact isLocalDiffeomorphAt_officialPoint (V := W.comp W')
      ((W.gluing W').isLocalDiffeomorphAt_inr ((notMem_inSeam_official_iff W' w).1 hw))
  · intro y
    rw [bicollar_official_comp]
    exact (((Diffeomorph.prodComm 𝓘(ℝ) (𝓡 m) ℝ Y.carrier ∞).isLocalDiffeomorph _).comp _ _
      ((W.gluing W').isLocalDiffeomorph_seam _)).comp _ _
        ((officialDiffeomorph (W.comp W')).isLocalDiffeomorph _)

/-- The composite of two bordisms of the proofs is equivalent to the official glue of the two, for
bordisms of every dimension. -/
theorem official_comp_equiv_glue :
    (official (W.comp W')).Equiv ((official W).glue (official W')) :=
  (isGluing_official_comp W W').equiv (Unoriented.BordismB.isGluing_glue _ _)

/-- **Composition and the gluing of oriented bordisms.**  For two composable official oriented
bordisms, the composite of the proofs of the bordisms under them is equivalent to the bordism under
the official gluing `BordismB.glue`: the same manifold with the same collars, without the
orientation. -/
theorem comp_isEquivalent_forget_glue {M N P : BordismB.ClosedOrientedManifold m}
    (W₁ : BordismB M N) (W₂ : BordismB N P) :
    (W₁.forget.toOther.comp W₂.forget.toOther).IsEquivalent (W₁.glue W₂).forget.toOther :=
  (BordismB.isGluing_glue W₁ W₂).forget.isEquivalent_comp_toOther

end Published2.Links.UnorientedBordism

end
