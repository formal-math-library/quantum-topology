/-
The product with a closed manifold as a pseudofunctor out of the bordisms of dimension zero.
-/
import Canon.Bordism.CobBicat
import Canon.Lemmas.HandleCalculus.Dualizable.ClosedFactor.Classes
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-!
# The pseudofunctor `- × S`

For a closed oriented manifold `S` of dimension `k`, the products with `S` of manifolds of
dimension zero, of bordisms between them and of classes of bordisms between those form a
pseudofunctor from the bordism bicategory of dimensions zero, one and two to that of dimensions
`k`, `k + 1` and `k + 2`.  Its constraints are the mapping cylinders of the identifications of
`([0, 1] × M) × S` with `[0, 1] × (M × S)` and of a gluing of products with the product of the
gluing.

## Main definitions

* `HandleCalculus.ClosedFactor.glueBordismDiffeo f g S`, `cylinderObjIso M S`.
* `HandleCalculus.ClosedFactor.pseudofunctor S`: the pseudofunctor.
-/

open scoped Manifold ContDiff Topology
open Set Function
open CategoryTheory Bicategory

noncomputable section

namespace HandleCalculus.ClosedFactor

open BordismB BordismB.TwoBordism

variable {k : ℕ} {M N P Q : ClosedOrientedManifold 0}

/-- The isomorphism from the product of a gluing with `S` onto the gluing of the products. -/
def glueBordismDiffeo (f : BordismB M N) (g : BordismB N P) (S : ClosedOrientedManifold k) :
    CollarDiffeo (bordism (glue f g) S) (glue (bordism f S) (bordism g S)) :=
  Classical.choose ((isGluing_bordism (isGluing_glueL_glueR f g) S).exists_collarDiffeo
    (isGluing_glueL_glueR (bordism f S) (bordism g S)) (CollarDiffeo.refl _)
    (CollarDiffeo.refl _))

/-- The comparison of a gluing times `S` with the gluing of the products, on the first piece. -/
theorem glueBordismDiffeo_left (f : BordismB M N) (g : BordismB N P)
    (S : ClosedOrientedManifold k) (w : (bordism f S).carrier) :
    glueBordismDiffeo f g S (bordismLift S (glueL f g) w) =
      glueL (bordism f S) (bordism g S) w :=
  (Classical.choose_spec ((isGluing_bordism (isGluing_glueL_glueR f g) S).exists_collarDiffeo
    (isGluing_glueL_glueR (bordism f S) (bordism g S)) (CollarDiffeo.refl _)
    (CollarDiffeo.refl _))).1 w

/-- The comparison of a gluing times `S` with the gluing of the products, on the second piece. -/
theorem glueBordismDiffeo_right (f : BordismB M N) (g : BordismB N P)
    (S : ClosedOrientedManifold k) (w : (bordism g S).carrier) :
    glueBordismDiffeo f g S (bordismLift S (glueR f g) w) =
      glueR (bordism f S) (bordism g S) w :=
  (Classical.choose_spec ((isGluing_bordism (isGluing_glueL_glueR f g) S).exists_collarDiffeo
    (isGluing_glueL_glueR (bordism f S) (bordism g S)) (CollarDiffeo.refl _)
    (CollarDiffeo.refl _))).2 w

/-- The cylinder over `M` times `S` is the cylinder over `M × S`. -/
def cylinderObjIso (M : ClosedOrientedManifold 0) (S : ClosedOrientedManifold k) :
    CollarDiffeo (bordism (cylinder M) S) (cylinder (obj M S)) :=
  ⟨(bordismDiffeo (cylinder M) S).trans (cylinderObjDiffeo M S).symm,
    (preserves_bordismDiffeo (cylinder M) S).diffeomorph_trans
      (preserves_cylinderObjDiffeo M S).diffeomorph_symm,
    ⟨1, one_pos, fun p _ => (cylinderObjDiffeo M S).injective
      (((cylinderObjDiffeo M S).apply_symm_apply _).trans
        (bordismDiffeo_inCollar (cylinder M) S p))⟩,
    ⟨1, one_pos, fun p _ => (cylinderObjDiffeo M S).injective
      (((cylinderObjDiffeo M S).apply_symm_apply _).trans
        (bordismDiffeo_outCollar (cylinder M) S p))⟩⟩

/-- The point of the segment and the point of `M × S` of a point of the product of the cylinder
with `S`. -/
theorem cylinderObjIso_apply (M : ClosedOrientedManifold 0)
    (S : ClosedOrientedManifold k) (c : (bordism (cylinder M) S).carrier) :
    cylinderDiffeomorph (obj M S) (cylinderObjIso M S c) =
      ((cylinderDiffeomorph M (bordismDiffeo (cylinder M) S c).1).1,
        (objDiffeo M S).symm
          ((cylinderDiffeomorph M (bordismDiffeo (cylinder M) S c).1).2,
            (bordismDiffeo (cylinder M) S c).2)) :=
  rfl

/-- A product with the identity of `S` of a composite is the composite of the products. -/
theorem bordismLift_bordismLift {M' N' M'' N'' : ClosedOrientedManifold 0}
    {f : BordismB M N} {g : BordismB M' N'} {h : BordismB M'' N''}
    (S : ClosedOrientedManifold k) (i : f.carrier → g.carrier) (j : g.carrier → h.carrier)
    (x : (bordism f S).carrier) :
    bordismLift S j (bordismLift S i x) = bordismLift S (j ∘ i) x :=
  lift_lift_eq (bordismDiffeo f S) (bordismDiffeo g S)
    (bordismDiffeo h S) (bordismDiffeo f S) rfl rfl

/-- The associativity isomorphism times `S` is that of the products, through the comparisons of
the gluings. -/
theorem assocDiffeo_collarDiffeo (f : BordismB M N) (g : BordismB N P) (h : BordismB P Q)
    (S : ClosedOrientedManifold k) :
    (collarDiffeo (assocDiffeo f g h) S).trans ((glueBordismDiffeo f (glue g h) S).trans
        (glueDiffeo (CollarDiffeo.refl _) (glueBordismDiffeo g h S))) =
      (glueBordismDiffeo (glue f g) h S).trans
        ((glueDiffeo (glueBordismDiffeo f g S) (CollarDiffeo.refl _)).trans
          (assocDiffeo (bordism f S) (bordism g S) (bordism h S))) := by
  refine (isGluing_bordism (isGluing_glueL_glueR (glue f g) h) S).collarDiffeo_ext (fun p => ?_)
    (fun w => ?_)
  · rcases (isGluing_bordism (isGluing_glueL_glueR f g) S).exists_eq p with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · simp only [CollarDiffeo.trans_apply, collarDiffeo_apply,
        bordismLift_bordismLift]
      rw [show (assocDiffeo f g h) ∘ glueL (glue f g) h ∘ glueL f g = glueL f (glue g h) from
          funext (assocDiffeo_left f g h), glueBordismDiffeo_left, glueDiffeo_glueL,
        CollarDiffeo.refl_apply, ← bordismLift_bordismLift,
        glueBordismDiffeo_left, glueDiffeo_glueL, glueBordismDiffeo_left,
        assocDiffeo_left]
    · simp only [CollarDiffeo.trans_apply, collarDiffeo_apply,
        bordismLift_bordismLift]
      rw [show (assocDiffeo f g h) ∘ glueL (glue f g) h ∘ glueR f g =
          glueR f (glue g h) ∘ glueL g h from funext (assocDiffeo_middle f g h),
        ← bordismLift_bordismLift,
        glueBordismDiffeo_right, glueDiffeo_glueR, glueBordismDiffeo_left,
        ← bordismLift_bordismLift, glueBordismDiffeo_left, glueDiffeo_glueL,
        glueBordismDiffeo_right, assocDiffeo_middle]
  · simp only [CollarDiffeo.trans_apply, collarDiffeo_apply,
      bordismLift_bordismLift]
    rw [show (assocDiffeo f g h) ∘ glueR (glue f g) h = glueR f (glue g h) ∘ glueR g h from
        funext (assocDiffeo_right f g h), ← bordismLift_bordismLift,
      glueBordismDiffeo_right, glueDiffeo_glueR, glueBordismDiffeo_right,
      glueBordismDiffeo_right, glueDiffeo_glueR, CollarDiffeo.refl_apply, assocDiffeo_right]

/-- The product of a horizontal composite with `S` is the horizontal composite of the products,
conjugated by the comparisons of the gluings. -/
theorem classMap_hglue {f f' : BordismB M N} {g g' : BordismB N P}
    (S : ClosedOrientedManifold k) (a : Class f f') (b : Class g g') :
    classMap S (Class.hglue a b) =
      Class.vcomp (Class.ofDiffeo (glueBordismDiffeo f g S))
        (Class.vcomp (Class.hglue (classMap S a) (classMap S b))
          (Class.ofDiffeo (glueBordismDiffeo f' g' S).symm)) := by
  have e := Class.hcomp_comm_ofDiffeo (isGluing_bordism (isGluing_glueL_glueR f g) S)
    (isGluing_bordism (isGluing_glueL_glueR f' g') S) (isGluing_glueL_glueR _ _)
    (isGluing_glueL_glueR _ _) (glueBordismDiffeo f g S)
    (glueBordismDiffeo_left f g S) (glueBordismDiffeo_right f g S)
    (glueBordismDiffeo f' g' S) (glueBordismDiffeo_left f' g' S)
    (glueBordismDiffeo_right f' g' S) (classMap S a) (classMap S b)
  unfold Class.hglue
  rw [classMap_hcomp, ← Class.vcomp_assoc, ← e, Class.vcomp_assoc, Class.vcomp_ofDiffeo_symm,
    Class.vcomp_id]

/-- The product of the left unit isomorphism with `S` has the class of the left unit isomorphism
of the product, through the comparisons. -/
theorem ofDiffeo_leftUnitDiffeo_collarDiffeo (f : BordismB M N) (S : ClosedOrientedManifold k) :
    Class.ofDiffeo (collarDiffeo (leftUnitDiffeo f 1 one_pos) S) =
      Class.ofDiffeo ((glueBordismDiffeo (BordismB.cylinder M) f S).trans
        ((glueDiffeo (cylinderObjIso M S) (CollarDiffeo.refl _)).trans
          (leftUnitDiffeo (bordism f S) 1 one_pos))) := by
  obtain ⟨σ, β, h₁, h₂, h₃⟩ := exists_leftUnitDiffeo_form f one_pos
  obtain ⟨σ', β', h₁', h₂', h₃'⟩ := exists_leftUnitDiffeo_form (bordism f S) one_pos
  refine (Class.ofDiffeo_eq_of_squeezeIn (K := bordism (BordismB.cylinder M) S)
    ((isGluing_bordism (isGluing_glueL_glueR (BordismB.cylinder M) f) S).range_union)
    (e := fun c => cylinderDiffeomorph (obj M S) (cylinderObjIso M S c))
    ((cylinderDiffeomorph (obj M S)).surjective.comp
      (cylinderObjIso M S).toDiffeomorph.surjective)
    _ _ (σ := σ) (σ' := σ') (β := β) (β' := β') (T := 1) (T' := 1) (fun c => ?_) (fun t x => ?_)
    (fun w hw => ?_) (fun c => ?_) (fun t x => ?_) fun w hw => ?_).symm
  · refine lift_lift_eq
      (bordismDiffeo (BordismB.cylinder M) S)
      (bordismDiffeo (glue (BordismB.cylinder M) f) S) (bordismDiffeo f S)
      (dom (𝓡∂ 1) (EuclideanHalfSpace 1)
        (objDiffeo M S)) ?_ ?_
    all_goals simp only [dom_apply, cylinderObjIso_apply,
      Diffeomorph.apply_symm_apply]
    exact h₁ _
  · refine (congrArg _ (bordismLift_collar S (glueR (BordismB.cylinder M) f) f.inCollar
        (glueR (BordismB.cylinder M) f ∘ f.inCollar) (t, x) (t, x) rfl rfl)).trans ?_
    exact bordismLift_collar S (leftUnitDiffeo f 1 one_pos)
      (glueR (BordismB.cylinder M) f ∘ f.inCollar) f.inCollar (t, x) (σ t, x) (h₂ t _) rfl
  · refine (lift_lift_eq (bordismDiffeo f S)
      (bordismDiffeo (glue (BordismB.cylinder M) f) S) (bordismDiffeo f S)
      (bordismDiffeo f S) (f' := _root_.id) (h₃ _ fun hm => hw
        ((mem_image_lift_iff (dom (𝓡∂ 1) (EuclideanHalfSpace 1)
          (objDiffeo M S)) (bordismDiffeo f S)
          (f := f.inCollar) (s := {q | q.1.1 0 < (1 : ℝ)})).2 hm)) rfl).trans
      ((bordismDiffeo f S).symm_apply_apply w)
  · simp only [CollarDiffeo.trans_apply, glueBordismDiffeo_left, glueDiffeo_glueL, h₁']
  · simp only [CollarDiffeo.trans_apply, glueBordismDiffeo_right, glueDiffeo_glueR,
      CollarDiffeo.refl_apply, h₂']
  · simp only [CollarDiffeo.trans_apply, glueBordismDiffeo_right, glueDiffeo_glueR,
      CollarDiffeo.refl_apply]
    exact h₃' w hw

/-- The product of the right unit isomorphism with `S` has the class of the right unit
isomorphism of the product, through the comparisons. -/
theorem ofDiffeo_rightUnitDiffeo_collarDiffeo (f : BordismB M N) (S : ClosedOrientedManifold k) :
    Class.ofDiffeo (collarDiffeo (rightUnitDiffeo f 1 one_pos) S) =
      Class.ofDiffeo ((glueBordismDiffeo f (BordismB.cylinder N) S).trans
        ((glueDiffeo (CollarDiffeo.refl _) (cylinderObjIso N S)).trans
          (rightUnitDiffeo (bordism f S) 1 one_pos))) := by
  obtain ⟨σ, β, h₁, h₂, h₃⟩ := exists_rightUnitDiffeo_form f one_pos
  obtain ⟨σ', β', h₁', h₂', h₃'⟩ := exists_rightUnitDiffeo_form (bordism f S) one_pos
  refine (Class.ofDiffeo_eq_of_squeezeOut (K := bordism (BordismB.cylinder N) S)
    ((isGluing_bordism (isGluing_glueL_glueR f (BordismB.cylinder N)) S).range_union)
    (e := fun c => cylinderDiffeomorph (obj N S) (cylinderObjIso N S c))
    ((cylinderDiffeomorph (obj N S)).surjective.comp
      (cylinderObjIso N S).toDiffeomorph.surjective)
    _ _ (σ := σ) (σ' := σ') (β := β) (β' := β') (T := 1) (T' := 1) (fun c => ?_) (fun t x => ?_)
    (fun w hw => ?_) (fun c => ?_) (fun t x => ?_) fun w hw => ?_).symm
  · refine lift_lift_eq
      (bordismDiffeo (BordismB.cylinder N) S)
      (bordismDiffeo (glue f (BordismB.cylinder N)) S) (bordismDiffeo f S)
      (dom (𝓡∂ 1) (EuclideanHalfSpace 1)
        (objDiffeo N S)) ?_ ?_
    all_goals simp only [dom_apply, cylinderObjIso_apply,
      Diffeomorph.apply_symm_apply]
    exact h₁ _
  · refine (congrArg _ (bordismLift_collar S (glueL f (BordismB.cylinder N))
        f.outCollar (glueL f (BordismB.cylinder N) ∘ f.outCollar) (t, x) (t, x) rfl rfl)).trans ?_
    exact bordismLift_collar S (rightUnitDiffeo f 1 one_pos)
      (glueL f (BordismB.cylinder N) ∘ f.outCollar) f.outCollar (t, x) (σ t, x) (h₂ t _) rfl
  · refine (lift_lift_eq (bordismDiffeo f S)
      (bordismDiffeo (glue f (BordismB.cylinder N)) S) (bordismDiffeo f S)
      (bordismDiffeo f S) (f' := _root_.id) (h₃ _ fun hm => hw
        ((mem_image_lift_iff (dom (𝓡∂ 1) (EuclideanHalfSpace 1)
          (objDiffeo N S)) (bordismDiffeo f S)
          (f := f.outCollar) (s := {q | q.1.1 0 < (1 : ℝ)})).2 hm)) rfl).trans
      ((bordismDiffeo f S).symm_apply_apply w)
  · simp only [CollarDiffeo.trans_apply, glueBordismDiffeo_right, glueDiffeo_glueR, h₁']
  · simp only [CollarDiffeo.trans_apply, glueBordismDiffeo_left, glueDiffeo_glueL,
      CollarDiffeo.refl_apply, h₂']
  · simp only [CollarDiffeo.trans_apply, glueBordismDiffeo_left, glueDiffeo_glueL,
      CollarDiffeo.refl_apply]
    exact h₃' w hw

open Oriented.CobBicat

variable {k : ℕ}

/-- **The product with a closed manifold**, as a pseudofunctor. -/
def pseudofunctor (S : ClosedOrientedManifold k) :
    Oriented.CobBicat 0 ⥤ᵖ Oriented.CobBicat k where
  obj X := of (obj X.as S)
  map {X Y} f := bordism (M := X.as) (N := Y.as) f S
  map₂ {X Y} {_ _} η := classMap (M := X.as) (N := Y.as) S η
  map₂_id {X Y} f := classMap_id S _
  map₂_comp {X Y} {_ _ _} η θ := classMap_vcomp S η θ
  mapId X := mapCyl (cylinderObjIso X.as S)
  mapComp {X Y Z} f g := mapCyl (glueBordismDiffeo (M := X.as) (N := Y.as) (P := Z.as) f g S)
  map₂_whisker_left {X Y Z} f {g h} η := by
    refine (classMap_hglue S (Class.id (M := X.as) (N := Y.as) f) η).trans ?_
    rw [classMap_id]
    rfl
  map₂_whisker_right {X Y Z} {f g} η h := by
    refine (classMap_hglue S η (Class.id (M := Y.as) (N := Z.as) h)).trans ?_
    rw [classMap_id]
    rfl
  map₂_associator {W X Y Z} f g h := by
    change classMap S (Class.ofDiffeo (assocDiffeo
        (M := W.as) (N := X.as) (P := Y.as) (Q := Z.as) f g h)) =
      Class.vcomp (Class.ofDiffeo (glueBordismDiffeo _ _ S))
        (Class.vcomp (Class.hglue (Class.ofDiffeo (glueBordismDiffeo _ _ S)) (Class.id _))
          (Class.vcomp (Class.ofDiffeo (assocDiffeo _ _ _))
            (Class.vcomp
              (Class.hglue (Class.id _) (Class.ofDiffeo (glueBordismDiffeo _ _ S).symm))
              (Class.ofDiffeo (glueBordismDiffeo _ _ S).symm))))
    simp only [← Class.ofDiffeo_refl, Class.hglue_ofDiffeo, Class.vcomp_ofDiffeo,
      classMap_ofDiffeo]
    refine congrArg Class.ofDiffeo (CollarDiffeo.ext fun x => ?_)
    have e := congrArg (fun p : CollarDiffeo _ _ => p x)
      (assocDiffeo_collarDiffeo (M := W.as) (N := X.as) (P := Y.as) (Q := Z.as) f g h S)
    simp only [CollarDiffeo.trans_apply] at e ⊢
    rw [← e]
    have hG : ∀ y, glueDiffeo
        (CollarDiffeo.refl (bordism (M := W.as) (N := X.as) f S))
        (glueBordismDiffeo (M := X.as) (N := Y.as) (P := Z.as) g h S).symm
        (glueDiffeo (CollarDiffeo.refl _) (glueBordismDiffeo g h S) y) = y := fun y => by
      rcases glue_cases _ _ y with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;>
        simp [glueDiffeo_glueL, glueDiffeo_glueR]
    rw [hG, CollarDiffeo.symm_apply_apply]
  map₂_left_unitor {X Y} f := by
    change classMap S
        (Class.ofDiffeo (leftUnitDiffeo (M := X.as) (N := Y.as) f 1 one_pos)) =
      Class.vcomp (Class.ofDiffeo (glueBordismDiffeo _ _ S))
        (Class.vcomp (Class.hglue (Class.ofDiffeo (cylinderObjIso X.as S)) (Class.id _))
          (Class.ofDiffeo (leftUnitDiffeo _ 1 one_pos)))
    simp only [← Class.ofDiffeo_refl, Class.hglue_ofDiffeo, Class.vcomp_ofDiffeo,
      classMap_ofDiffeo]
    exact ofDiffeo_leftUnitDiffeo_collarDiffeo _ S
  map₂_right_unitor {X Y} f := by
    change classMap S
        (Class.ofDiffeo (rightUnitDiffeo (M := X.as) (N := Y.as) f 1 one_pos)) =
      Class.vcomp (Class.ofDiffeo (glueBordismDiffeo _ _ S))
        (Class.vcomp (Class.hglue (Class.id _) (Class.ofDiffeo (cylinderObjIso Y.as S)))
          (Class.ofDiffeo (rightUnitDiffeo _ 1 one_pos)))
    simp only [← Class.ofDiffeo_refl, Class.hglue_ofDiffeo, Class.vcomp_ofDiffeo,
      classMap_ofDiffeo]
    exact ofDiffeo_rightUnitDiffeo_collarDiffeo _ S

end HandleCalculus.ClosedFactor
