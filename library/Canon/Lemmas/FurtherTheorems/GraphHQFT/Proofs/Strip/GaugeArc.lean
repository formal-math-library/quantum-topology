/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.ArcStar
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.GaugeDress
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Standard

/-!
# An arc that passes behind a face

The element of the group at an arc changes from `a` to `a'`.  The colour in the middle of the arc is
then moved by `a * a'⁻¹`, and a strand along the arc, with its new colour, passes behind two faces
as the old one passes behind one of them after the colour has passed behind the other.  So the cone
on the triangles in front of the arc, whose new edges have labels of degree `a * a'⁻¹`, turns the
weight of the graph with the new colours into that with the old ones.

## Main results

* `FurtherTheory.GraphHQFT.GDress.pass_gauge_arc`
* `FurtherTheory.GraphHQFT.GDress.coneSum_gauge_arc`
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT.StateSum Function
open FieldTheoryResults.DeltaSurface (sideMiddlePoint)
open _root_.FurtherTheorems.GraphHQFT (Region coneSum isLinearMap_coneSum)

universe w w' v' v u

noncomputable section

/-- Two quotients of an isomorphism over a product. -/
theorem TensorCat.GroupAction.rightDivIso_refl_eq {G : Type w} [Group G] {C : Type u}
    [Category.{v} C] [MonoidalCategory C] (T : GroupAction G C) {a a' b b' c g : G} {X Z : C}
    (h : a * b = c) (h' : a' * b' = c) (hg : g * b' = b) (ha : a * g = a')
    (k : X ≅ (T.F c).obj Z) : T.rightDivIso h' k (Iso.refl ((T.F b').obj Z)) =
      T.compIso ha (T.rightDivIso h k (Iso.refl ((T.F b).obj Z))) (T.splitIso hg Z) :=
  T.compIso_left_inj h' (Iso.refl _) (by
    rw [compIso_rightDivIso, T.compIso_assoc _ _ _ ha h' hg h, compIso_splitIso,
      compIso_rightDivIso])

namespace FurtherTheory.GraphHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {S : BraidedGCrossed k G γ.GCentre} (hS : IsGCentreConstruction γ S)

/-- The degree of a label is that of its object. -/
theorem component_obj_iff {R : Reps k γ} {g : G} {j : R.Label} :
    γ.component g (R.obj j) ↔ j.1 = g := by
  refine ⟨fun h => γ.eq_of_mem_of_mem (fun h => ?_) (R.isLabelFamily.mem j) h, ?_⟩
  · exact (R.isLabelFamily.isSimpleObject j).id_ne_zero (h.eq_of_src _ _)
  · rintro rfl
    exact R.isLabelFamily.mem j

namespace GDress

variable [RightRigidCategory γ.GCentre] [PivotalCategoryB γ.GCentre] {W : HQFT.Cobordism.{0} 2}
  {Γ : RibbonGraph W} {ι : Type} {tip : ι → Fin Γ.arcs × Bool} (D : GDress S Γ tip)
  (a a' : Fin Γ.arcs → G) (v : Fin Γ.coupons → G)

omit [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]
  [PivotalCategoryB γ.GCentre] in
theorem degree_gauge_arc (h : Γ.Leg ⊕ ι) : (D.gauge (Sum.elim a v)).degree h *
    (a (endOf tip h).1 * (a' (endOf tip h).1)⁻¹) = (D.gauge (Sum.elim a' v)).degree h := by
  rcases h with l | m
  · change v l.1 * D.degree (.inl l) * (a l.tip.1)⁻¹ * (a l.tip.1 * (a' l.tip.1)⁻¹) =
      v l.1 * D.degree (.inl l) * (a' l.tip.1)⁻¹
    group
  · change D.degree (.inr m) * (a (tip m).1)⁻¹ * (a (tip m).1 * (a' (tip m).1)⁻¹) =
      D.degree (.inr m) * (a' (tip m).1)⁻¹
    group

omit [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]
  [PivotalCategoryB γ.GCentre] in
/-- The isomorphism of the colours of a strand, when the colour in the middle changes. -/
theorem iso_gauge_arc : ∀ h : Γ.Leg ⊕ ι, (D.gauge (Sum.elim a' v)).iso h =
    S.action.compIso (D.degree_gauge_arc a a' v h) ((D.gauge (Sum.elim a v)).iso h)
      (S.action.splitIso (inv_mul_cancel_right _ _) (D.mid (endOf tip h).1))
  | .inl _ => S.action.rightDivIso_refl_eq _ _ _ _ _
  | .inr _ => S.action.rightDivIso_refl_eq _ _ _ _ _

omit [PivotalCategoryB γ.GCentre] in
/-- **The way of a strand behind two faces**, when its colour in the middle changes behind one of
them. -/
theorem pass_gauge_arc (hγ : γ.IsGFusion k) (h : Γ.Leg ⊕ ι) {R : Reps k γ} {J A j : R.Label}
    (hJ : γ.component (a (endOf tip h).1 * (a' (endOf tip h).1)⁻¹) (R.obj J)) (hj : j.1 = A.1 * J.1)
    (b : R.obj j ⟶ R.obj A ⊗ R.obj J) :
    ((D.gauge (Sum.elim a' v)).toDress hS).pass h (R.obj j) ≫ _ ◁ b = b ▷ _ ≫ (α_ _ _ _).hom ≫
      R.obj A ◁ (behind hS hJ (signedIso (S.action.F _) (S.action.splitIso
        (inv_mul_cancel_right (a (endOf tip h).1) (a' (endOf tip h).1)) (D.mid (endOf tip h).1))
          (rfl : ((endOf tip h).2 != false) = _))).hom ≫ (α_ _ _ _).inv ≫
            ((D.gauge (Sum.elim a v)).toDress hS).pass h (R.obj A) ▷ R.obj J ≫ (α_ _ _ _).hom := by
  have hd := D.degree_gauge_arc a a' v h
  have hJ' := component_obj_iff.1 hJ
  by_cases hA : γ.component ((D.gauge (Sum.elim a v)).degree h) (R.obj A)
  · have hA' := component_obj_iff.1 hA
    have hj' : γ.component ((D.gauge (Sum.elim a' v)).degree h) (R.obj j) :=
      component_obj_iff.2 (by rw [hj, hA', hJ', hd])
    have hAJ : γ.component ((D.gauge (Sum.elim a' v)).degree h) (R.obj A ⊗ R.obj J) :=
      hd ▸ γ.tensor_mem hA hJ
    have h₁ : ((D.gauge (Sum.elim a' v)).toDress hS).pass h (R.obj j) = _ := dif_pos hj'
    have h₂ : ((D.gauge (Sum.elim a v)).toDress hS).pass h (R.obj A) = _ := dif_pos hA
    have h₃ := whiskerRight_behind hS hj' hAJ b (signedIso (S.action.F _)
      ((D.gauge (Sum.elim a' v)).iso h) (rfl : ((endOf tip h).2 != false) = _))
    have h₄ := behind_compIso hS hA hJ hγ hd hAJ (signedIso (S.action.F _)
      ((D.gauge (Sum.elim a v)).iso h) (rfl : ((endOf tip h).2 != false) = _))
      (signedIso (S.action.F _) (S.action.splitIso (inv_mul_cancel_right (a (endOf tip h).1)
        (a' (endOf tip h).1)) (D.mid (endOf tip h).1)) (rfl : ((endOf tip h).2 != false) = _))
    have h₅ := (congrArg (signedIso (S.action.F _) · (rfl : ((endOf tip h).2 != false) = _))
      (D.iso_gauge_arc a a' v h)).trans (signedIso_transIso (S.action.mulIso hd)
        ((D.gauge (Sum.elim a v)).iso h) (S.action.splitIso (inv_mul_cancel_right
          (a (endOf tip h).1) (a' (endOf tip h).1)) (D.mid (endOf tip h).1)) rfl rfl rfl)
    rw [h₁, h₂]
    refine h₃.symm.trans (congrArg (b ▷ _ ≫ ·) ?_)
    exact (congrArg (fun f => (behind hS hAJ f).hom) h₅).trans h₄
  · have hj' : ¬ γ.component ((D.gauge (Sum.elim a' v)).degree h) (R.obj j) := fun hj' =>
      hA (component_obj_iff.2 (mul_right_cancel ((hj.symm.trans (component_obj_iff.1 hj')).trans
        (hd.symm.trans (congrArg _ hJ'.symm)))))
    have key : ∀ {V V' U : C} {p : R.obj j ⊗ V' ⟶ U ⊗ R.obj j} {q : R.obj A ⊗ V ⟶ U ⊗ R.obj A}
        (_ : p = 0) (_ : q = 0) (t : R.obj J ⊗ V' ⟶ V ⊗ R.obj J), p ≫ U ◁ b = b ▷ V' ≫
          (α_ _ _ _).hom ≫ R.obj A ◁ t ≫ (α_ _ _ _).inv ≫ q ▷ R.obj J ≫ (α_ _ _ _).hom := by
      rintro V V' U _ _ rfl rfl t
      simp
    exact key (dif_neg hj') (dif_neg hA) _

section Star

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : Region X x} {Γ : RibbonGraph P.around}
  {tip : ι → Fin Γ.arcs × Bool} (D : GDress S Γ tip) {r₀ : Fin Γ.arcs} {a a' : Fin Γ.arcs → G}
  (v : Fin Γ.coupons → G) {hS} {R : Reps k γ} (hR : IsStandard hS R)

include hR in
/-- **The cone on the triangles in front of an arc**, which passes behind a face, does not change
the weight of the graph. -/
theorem coneSum_gauge_arc [Finite ι] (ht : Bijective (endOf tip)) (out : ι → Bool) (b : ι → ℕ)
    (hP : P.IsRegular) (A : Γ.StripMap) (ρ : Γ.Flank → Bool) {tri : Γ.Flank × Bool → P.Index}
    (htri : ∀ a, P.face (tri a) = A.face ρ a) (hinj : Injective tri) {w : P.around.W}
    (K : P.Star w 1 (Bool × Bool) Bool Bool)
    (hK : ∀ i, K.tri i = tri (((r₀, i.1), !i.2), false)) (hfst : ∀ i, K.fst i = i.1)
    (hsnd : ∀ i, K.snd i = (i.2 == i.1)) (hρ : ∀ e o, ρ ((r₀, e), o) = false)
    (ha : ∀ r ≠ r₀, a' r = a r) {m : G} (hD : γ.component m (D.mid r₀).1)
    (Φ : (P.around.W → R.Label) → (P.around.W → ℕ) → k) (χ : P.around.W → R.Label)
    (s : P.around.W → ℕ) (hΦ : ∀ μ r, Φ (extend K.mid μ χ) (extend K.centre r s) = Φ χ s) :
    coneSum R 1 false Prod.snd K.fst K.snd (a r₀ * (a' r₀)⁻¹)
        (fun i => χ (P.face (K.tri i) (sideMiddlePoint 1))) (fun a => χ (K.mid (.inl a)))
        (fun b => χ (K.mid (.inr b))) (fun i => s (K.centre i))
        (fun μ ν r => Φ (extend K.mid (Sum.elim μ ν) χ) (extend K.centre r s) *
          ((D.gauge (Sum.elim a' v)).toDress hS).weight ρ out b R (A.face ρ)
            (extend K.mid (Sum.elim μ ν) χ) (extend K.centre r s)) =
      Φ χ s * ((D.gauge (Sum.elim a v)).toDress hS).weight ρ out b R (A.face ρ) χ s := by
  obtain ⟨l, hl⟩ : ∃ l : Bool → Γ.Leg ⊕ ι, ∀ e, endOf tip (l e) = (r₀, e) :=
    ⟨fun e => (ht.surjective (r₀, e)).choose, fun e => (ht.surjective (r₀, e)).choose_spec⟩
  have hl' : ∀ h, (endOf tip h).1 = r₀ → h = l (endOf tip h).2 := fun h hr =>
    ht.injective ((Prod.ext hr rfl : _ = (r₀, (endOf tip h).2)).trans (hl _).symm)
  let lab (h : Γ.Leg ⊕ ι) near o i := χ (A.face ρ ((endOf tip h, !o), near) (sideMiddlePoint i))
  let st (h : Γ.Leg ⊕ ι) near o := s (A.face ρ ((endOf tip h, !o), near) stdSimplex.barycenter)
  have hon : ∀ e o, A.face ρ ((endOf tip (l e), !o), false) = P.face (K.tri (e, o)) := fun e o => by
    rw [hK, hl, htri]
  have hd : ∀ g : G, γ.component (g * m * g⁻¹) ((S.action.F g).obj (D.mid r₀)).1 := fun g =>
    (hS.2.1 _ _).1 (S.map_component g m _ ((hS.2.1 _ _).2 hD))
  have hJ : ∀ J ∈ R.labelsOfDegree (a r₀ * (a' r₀)⁻¹), ∀ x : Fin Γ.arcs × Bool, x.1 = r₀ →
      γ.component (a x.1 * (a' x.1)⁻¹) (R.obj J) := fun J hJ x hx =>
    component_obj_iff.2 ((R.mem_labelsOfDegree.1 hJ).trans (by rw [hx]))
  have key := ((D.gauge (Sum.elim a v)).toDress hS).coneSum_arc (k := k) ρ out b
    (st := st) hR.isGFusion ht.surjective hρ l hl hl' hR.B_eq hR.B'_eq hR.categoryDim_ne_zero
    (mid' := (D.gauge (Sum.elim a' v)).mid) (pass' := ((D.gauge (Sum.elim a' v)).toDress hS).pass)
    (fun r hr => congrArg (fun g => (S.action.F g).obj (D.mid r)) (ha r hr))
    ?_ (g := a r₀ * (a' r₀)⁻¹) (hd (a r₀)) (hd (a' r₀)) (by group)
    (fun J hJ' x hx => behind hS (hJ J hJ' x hx) (signedIso (S.action.F _) (S.action.splitIso
      (inv_mul_cancel_right (a x.1) (a' x.1)) (D.mid x.1)) rfl))
    (fun J hJ' => whiskerLeft_cup hS (hJ J hJ' (r₀, true) rfl) hR.isGFusion (hR.isPivotal_action _)
      (S.action.splitIso (inv_mul_cancel_right (a r₀) (a' r₀)) (D.mid r₀)))
    (fun h hr J hJ' A j hj b => D.pass_gauge_arc hS a a' v hR.isGFusion h (hJ J hJ' _ hr)
      (R.mem_labelsOfDegree.1 hj) b)
    lab (A := fun e => χ (K.mid (.inl e))) (N := fun e => χ (K.mid (.inr e)))
    ?_ ?_ ?_
  · refine Eq.trans ?_ ((congrArg (Φ χ s * ·) key).trans ?_)
    · have h₁ : (fun i => lab (l i.1) false i.2 1) =
          fun i => χ (P.face (K.tri i) (sideMiddlePoint 1)) :=
        funext fun i => congrArg (fun f => χ (f (sideMiddlePoint 1))) (hon i.1 i.2)
      have h₂ : (fun i => st (l i.1) false i.2) = fun i => s (K.centre i) :=
        funext fun i => congrArg (fun f => s (f stdSimplex.barycenter)) (hon i.1 i.2)
      rw [show K.fst = Prod.fst from funext hfst, show K.snd = fun i => i.2 == i.1 from funext hsnd,
        h₁, h₂]
      refine Eq.trans ?_ ((isLinearMap_coneSum R 1 false Prod.snd Prod.fst _ _ _ _ _ _).map_smul
        (Φ χ s) _)
      refine congrArg _ (funext₃ fun μ ν r => congrArg₂ (· * ·) (hΦ _ _) ?_)
      exact Dress.weight_extend R hP A ρ htri hinj K hK hfst hsnd _ out b χ s μ ν r
    · rfl
  · intro h hr
    have hp : ∀ a : Fin Γ.arcs → G, ((D.gauge (Sum.elim a v)).toDress hS).pass h ≍
        ((D.gauge (Sum.elim (fun _ => a (endOf tip h).1) v)).toDress hS).pass h := fun a => by
      rcases h with l | m
      exacts [HEq.rfl, HEq.rfl]
    refine (hp a').trans ?_
    rw [ha _ hr]
    exact (hp a).symm
  · exact isMatched R.obj χ A ρ
  · intro e o
    refine congrArg χ ((congrArg (fun f => f (sideMiddlePoint 0)) (hon e o)).trans ?_)
    exact (K.face_fst (e, o)).trans (congrArg (fun e => K.mid (.inl e)) (hfst _))
  · intro e o
    refine congrArg χ ((congrArg (fun f => f (sideMiddlePoint 2)) (hon e o)).trans ?_)
    exact (K.face_snd (e, o)).trans (congrArg (fun e => K.mid (.inr e)) (hsnd _))

end Star

end GDress

end FurtherTheory.GraphHQFT

end
