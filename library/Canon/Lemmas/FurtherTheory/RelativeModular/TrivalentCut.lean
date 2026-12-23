/-
The cuts at the ends of one vertex of a trivalent graph.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.CutRow
import Canon.Lemmas.FurtherTheory.RelativeModular.TrivalentVertex
import Canon.Lemmas.ModifiedTrace.Pairwise.SphereInvariance

/-!
# The cuts at the ends of one vertex

A vertex with three ends, or a turning point of a strand, is joined to the rest of a graph, which
is a morphism as well. For a trivalent-ambidextrous pair the cuts of this graph at the ends of the
vertex give one number: when one of the three edges is bent, this is the law for the graphs with
two vertices. At a turning point the two cuts give the same scalar, as both parts are multiples of
the duality morphisms.

## Main results

* `IsTrivalentAmbidextrous.hasEqualCuts`: the three ends of a vertex.
* `GraphCut.hasEqualCuts_strand`: the two ends of a turning point.
-/

open CategoryTheory MonoidalCategory StringDiagram

universe w v u

namespace FurtherTheory

open PivotalCategoryB TensorCat ModifiedTrace GraphCut

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]

/-- The cuts at the ends of a row give one number for each endomorphism that passes through the
unit object. -/
def GraphCut.HasEqualCuts (k : Type w) [Field k] [Linear k C] (d : C → k) (c : List (C × Bool)) :
    Prop :=
  ∀ (u : rowOf c ⟶ 𝟙_ C) (v : 𝟙_ C ⟶ rowOf c), ∃ N : k, ∀ (b : List (C × Bool)) (e : C × Bool)
    (a : List (C × Bool)) (h : c = b ++ e :: a), d e.1 * endScalar k (cutRow b e a
      (eqToHom (congrArg rowOf h.symm) ≫ (u ≫ v) ≫ eqToHom (congrArg rowOf h))) = N

omit [PivotalCategoryB C] [Preadditive C] in
private theorem consIso_conj (x y : C × Bool) (a : List (C × Bool))
    (E : rowOf (x :: y :: a) ⟶ rowOf (x :: y :: a)) :
    (consIso x (y :: a)).inv ≫ E ≫ (consIso x (y :: a)).hom = E :=
  (Category.id_comp _).trans (Category.comp_id _)

omit [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] in
private theorem rightUnitor_conj {R : C} (r : R ≅ R ⊗ 𝟙_ C) (hr : r = (ρ_ R).symm) (E : R ⟶ R) :
    (ρ_ R).inv ≫ (r.inv ≫ E ≫ r.hom) ≫ (ρ_ R).hom = E := by
  subst hr
  simp

omit [Preadditive C] in
private theorem cutRow_last (z : C × Bool) (E : rowOf [z] ⟶ rowOf [z]) : cutRow [] z [] E = E :=
  (cutRow_nil z [] E).trans ((ptrRight_unit _).trans (rightUnitor_conj (consIso z []) rfl E))

omit [Preadditive C] in
/-- The cuts of a row of two strands. -/
theorem GraphCut.cutRow_two (x y : C × Bool) (E : rowOf [x, y] ⟶ rowOf [x, y]) :
    cutRow [] x [y] E = ptrRight (signedEnd id y) E ∧
      cutRow [x] y [] E = ptrLeft (signedEnd id x) E :=
  ⟨(cutRow_nil x [y] E).trans (congrArg (ptrRight (signedEnd id y)) (consIso_conj x y [] E)),
    (cutRow_cons x y [] [] E).trans ((cutRow_last y _).trans
      (congrArg (ptrLeft (signedEnd id x)) (consIso_conj x y [] E)))⟩

omit [Preadditive C] in
/-- The cuts of a row of three strands. -/
theorem GraphCut.cutRow_three (x y z : C × Bool) (E : rowOf [x, y, z] ⟶ rowOf [x, y, z]) :
    cutRow [] x [y, z] E = ptrRight (signedEnd id y ⊗ signedEnd id z) E ∧
      cutRow [x] y [z] E = ptrRight (signedEnd id z) (ptrLeft (signedEnd id x) E) ∧
      cutRow [x, y] z [] E = ptrLeft (signedEnd id y) (ptrLeft (signedEnd id x) E) := by
  have h := congrArg (ptrLeft (signedEnd id x)) (consIso_conj x y [z] E)
  exact ⟨(cutRow_nil x [y, z] E).trans (congrArg (ptrRight _) (consIso_conj x y [z] E)),
    (cutRow_cons x y [] [z] E).trans ((cutRow_two y z _).1.trans (congrArg (ptrRight _) h)),
    (cutRow_cons x z [y] [] E).trans ((cutRow_two y z _).2.trans (congrArg (ptrLeft _) h))⟩

attribute [local instance] leftDualPairing

section Strand

omit [RightRigidCategory C] [PivotalCategoryB C]

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- A morphism from `V ⊗ V'` to the unit object is a multiple of the evaluation when `V` is
simple. -/
theorem exists_eq_smul_evaluation {V : C} (hV : IsSimple k V) (V' : C) [ExactPairing V' V]
    (u : V ⊗ V' ⟶ 𝟙_ C) : ∃ c : k, u = c • ε_ V' V := by
  obtain ⟨c, hc⟩ := hV.2 (tensorRightHomEquiv V V' V (𝟙_ C) u ≫ (λ_ V).hom)
  refine ⟨c, ?_⟩
  have hf : tensorRightHomEquiv V V' V (𝟙_ C) u = c • (λ_ V).inv := by
    rw [← cancel_mono (λ_ V).hom, ← hc]
    simp
  rw [← (tensorRightHomEquiv V V' V (𝟙_ C)).symm_apply_apply u, hf]
  simp [tensorRightHomEquiv, unitors_inv_equal]

/-- A morphism from the unit object to `V ⊗ V'` is a multiple of the coevaluation when `V` is
simple. -/
theorem exists_eq_smul_coevaluation {V : C} (hV : IsSimple k V) (V' : C) [ExactPairing V V']
    (v : 𝟙_ C ⟶ V ⊗ V') : ∃ c : k, v = c • η_ V V' := by
  obtain ⟨c, hc⟩ := hV.2 ((λ_ V).inv ≫ (tensorRightHomEquiv (𝟙_ C) V V' V).symm v)
  refine ⟨c, ?_⟩
  have hf : (tensorRightHomEquiv (𝟙_ C) V V' V).symm v = c • (λ_ V).hom := by
    rw [← cancel_epi (λ_ V).inv, ← hc]
    simp
  rw [← (tensorRightHomEquiv (𝟙_ C) V V' V).apply_symm_apply v, hf]
  simp [tensorRightHomEquiv, unitors_equal]

/-- The two cuts of a closed strand give the same scalar. -/
theorem endScalar_rightPartialTrace_eq_leftPartialTrace {V V' : C} [ExactPairing V V']
    [ExactPairing V' V] (hV : IsSimple k V) (hV' : IsSimple k V') (u : V ⊗ V' ⟶ 𝟙_ C)
    (v : 𝟙_ C ⟶ V ⊗ V') :
    endScalar k (Pivotal.rightPartialTrace V' V (u ≫ v)) =
      endScalar k (Pivotal.leftPartialTrace V V' (u ≫ v)) := by
  obtain ⟨a, rfl⟩ := exists_eq_smul_evaluation hV V' u
  obtain ⟨b, rfl⟩ := exists_eq_smul_coevaluation hV V' v
  rw [Linear.smul_comp, Linear.comp_smul, Pivotal.rightPartialTrace_smul,
    Pivotal.rightPartialTrace_smul, Pivotal.rightPartialTrace_evaluation_comp_coevaluation,
    Pivotal.leftPartialTrace_smul, Pivotal.leftPartialTrace_smul,
    Pivotal.leftPartialTrace_evaluation_comp_coevaluation, smul_smul, smul_smul,
    hV.endScalar_eq rfl, hV'.endScalar_eq rfl]

end Strand

variable [MonoidalPreadditive C] [MonoidalLinear k C] {A : ObjectProperty C} {d : C → k}

private theorem endScalar_strand {x : C} (s : Bool) (hx : IsSimple k x)
    (hx' : IsSimple k (xᘁ : C)) (u : rowOf [(x, s), (x, !s)] ⟶ 𝟙_ C)
    (v : 𝟙_ C ⟶ rowOf [(x, s), (x, !s)]) :
    endScalar k (ptrRight (signedEnd id (x, !s)) (u ≫ v)) =
      endScalar k (ptrLeft (signedEnd id (x, s)) (u ≫ v)) := by
  cases s
  · refine (endScalar_rightPartialTrace_eq_leftPartialTrace (V := (xᘁ : C)) (V' := x) hx' hx
      u v).trans (congrArg (endScalar k) ?_)
    exact Pivotal.leftPartialTrace_eq_of_matesAgree (xᘁ : C) x _ (matesAgree_id_rightDual x) _
  · refine Eq.trans (congrArg (endScalar k) ?_) (endScalar_rightPartialTrace_eq_leftPartialTrace
      (V := x) (V' := (xᘁ : C)) hx hx' u v)
    exact (Pivotal.rightPartialTrace_eq_of_matesAgree (xᘁ : C) x _
      (matesAgree_id_rightDual x) _).symm

/-- The cuts at the two ends of a turning point give the same number. -/
theorem GraphCut.hasEqualCuts_strand (d : C → k) {x : C} (s : Bool) (hx : IsSimple k x)
    (hx' : IsSimple k (xᘁ : C)) : HasEqualCuts k d [(x, s), (x, !s)] := by
  refine fun u v => ⟨d x * endScalar k (ptrRight (signedEnd id (x, !s)) (u ≫ v)),
    fun b e a h => ?_⟩
  obtain ⟨h₁, h₂⟩ := cutRow_two (x, s) (x, !s) (u ≫ v)
  rcases b with _ | ⟨_, _ | ⟨_, b⟩⟩
  · cases h
    refine congrArg (d x * endScalar k ·) (Eq.trans ?_ h₁)
    exact congrArg (cutRow [] _ _) ((Category.id_comp _).trans (Category.comp_id _))
  · cases h
    refine congrArg (d x * ·) (Eq.trans (congrArg (endScalar k) (Eq.trans ?_ h₂))
      (endScalar_strand s hx hx' u v).symm)
    exact congrArg (cutRow [_] _ _) ((Category.id_comp _).trans (Category.comp_id _))
  · simp at h

/-- The cuts of a graph with two vertices at two edges that meet both of them. -/
theorem IsTrivalentAmbidextrous.mul_endScalar_eq (h : IsTrivalentAmbidextrous k A d) {V W S : C}
    (hV : A V) (hW : A W) (hS : A S) (f : V ⊗ W ⟶ S) (g : S ⟶ V ⊗ W) :
    d V * endScalar k (ptrRight W (f ≫ g)) = d W * endScalar k (ptrLeft V (f ≫ g)) :=
  have h₁ := h.mul_endScalar_cut hV hW hS f g
  h₁.1.trans h₁.2.symm

/-- The cuts of a graph with the vertices `u` and `v` at its three edges. -/
theorem IsTrivalentAmbidextrous.mul_endScalar_eq_of_three (h : IsTrivalentAmbidextrous k A d)
    {X Y Z : C} (hX : A X) (hY : A Y) (hZ : A Z) (u : X ⊗ (Y ⊗ Z) ⟶ 𝟙_ C)
    (v : 𝟙_ C ⟶ X ⊗ (Y ⊗ Z)) :
    d X * endScalar k (ptrRight (Y ⊗ Z) (u ≫ v)) =
        d Y * endScalar k (ptrRight Z (ptrLeft X (u ≫ v))) ∧
      d Y * endScalar k (ptrRight Z (ptrLeft X (u ≫ v))) =
        d Z * endScalar k (ptrLeft Y (ptrLeft X (u ≫ v))) := by
  constructor
  · have e : ptrRight Z ((α_ X Y Z).hom ≫ (u ≫ v) ≫ (α_ X Y Z).inv) =
        (tensorRightHomEquiv (X ⊗ Y) Z (Zᘁ : C) (𝟙_ C) ((α_ X Y Z).hom ≫ u) ≫ (λ_ (Zᘁ : C)).hom) ≫
          (λ_ (Zᘁ : C)).inv ≫
          (tensorRightHomEquiv (𝟙_ C) (Zᘁ : C) Z (X ⊗ Y)).symm (v ≫ (α_ X Y Z).inv) := by
      simpa [ptrRight] using
        Pivotal.rightPartialTrace_comp_eq (Zᘁ : C) ((α_ X Y Z).hom ≫ u) (v ≫ (α_ X Y Z).inv)
    rw [ptrRight_tensor, ← ptrLeft_ptrRight, e]
    exact h.mul_endScalar_eq hX hY (h.rightDual_mem Z hZ) _ _
  · have e : ptrLeft X (u ≫ v) =
        (tensorLeftHomEquiv (Y ⊗ Z) (Xᘁ : C) X (𝟙_ C) u ≫ (ρ_ (Xᘁ : C)).hom) ≫
          (ρ_ (Xᘁ : C)).inv ≫ (tensorLeftHomEquiv (𝟙_ C) X (Xᘁ : C) (Y ⊗ Z)).symm v := by
      simpa [ptrLeft] using Pivotal.leftPartialTrace_comp_eq (Xᘁ : C) u v
    rw [e]
    exact h.mul_endScalar_eq hY hZ (h.rightDual_mem X hX) _ _

/-- The cuts at the three ends of a vertex give the same number. -/
theorem IsTrivalentAmbidextrous.hasEqualCuts (h : IsTrivalentAmbidextrous k A d) {x y z : C × Bool}
    (hx : A x.1) (hy : A y.1) (hz : A z.1) : HasEqualCuts k d [x, y, z] := by
  intro u v
  obtain ⟨hx', dx⟩ := h.signedEnd hx
  obtain ⟨hy', dy⟩ := h.signedEnd hy
  obtain ⟨hz', dz⟩ := h.signedEnd hz
  obtain ⟨h₁, h₂⟩ := h.mul_endScalar_eq_of_three hx' hy' hz' u v
  obtain ⟨c₁, c₂, c₃⟩ := cutRow_three x y z (u ≫ v)
  refine ⟨d x.1 * endScalar k (ptrRight
      (PivotalCategoryB.signedEnd id y ⊗ PivotalCategoryB.signedEnd id z) (u ≫ v)),
    fun b e a hc => ?_⟩
  rw [dx, dy] at h₁
  rw [dy, dz] at h₂
  rcases b with _ | ⟨_, _ | ⟨_, _ | ⟨_, b⟩⟩⟩
  · cases hc
    refine congrArg (d x.1 * endScalar k ·) (Eq.trans ?_ c₁)
    exact congrArg (cutRow [] _ _) ((Category.id_comp _).trans (Category.comp_id _))
  · cases hc
    refine Eq.trans (congrArg (d y.1 * endScalar k ·) (Eq.trans ?_ c₂)) h₁.symm
    exact congrArg (cutRow [_] _ _) ((Category.id_comp _).trans (Category.comp_id _))
  · cases hc
    refine Eq.trans (congrArg (d z.1 * endScalar k ·) (Eq.trans ?_ c₃)) (h₁.trans h₂).symm
    exact congrArg (cutRow [_, _] _ _) ((Category.id_comp _).trans (Category.comp_id _))
  · simp at hc

end FurtherTheory
