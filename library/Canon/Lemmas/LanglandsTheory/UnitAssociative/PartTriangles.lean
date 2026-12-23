import Canon.InfinityCat.CorrespondenceFamily
import Canon.Lemmas.InfinityCat.BaseChange

/-!
# Edges and triangles of the points over the parts of a chain

An edge of the points over the parts of a chain is a map of parts with an edge of the space over
its operation.  Two such paths with the same total map are the short edges of two triangles with
one long edge in two cases: a map along which only the level moves, followed by a restriction, and
the restriction followed by the move of the level at the smaller part.

## Main definitions and results

* `LanglandsTheory.PartPoint`: a point of the space over the operation of a part;
* `LanglandsTheory.exists_edge`: the edge over a map of parts;
* `LanglandsTheory.nonempty_compStruct`: the triangle over two maps of parts;
* `LanglandsTheory.exists_levelSquare`: the square of a move of the level and a restriction.
-/

noncomputable section

universe w

open CategoryTheory Limits Simplicial Opposite InfinityCat

namespace LanglandsTheory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {W : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {n : ℕ} {σ : ComposableArrows O n}

section Arrows

variable {C : Type*} [Category* C] {a a' b b' : C}

theorem mk₁_comp_eqToHom (φ : a ⟶ b) (e : b = b') :
    ComposableArrows.mk₁ (φ ≫ eqToHom e) = ComposableArrows.mk₁ φ := by
  subst e
  simp

theorem mk₁_eqToHom_comp (e : a = a') (φ : a' ⟶ b) :
    ComposableArrows.mk₁ (eqToHom e ≫ φ) = ComposableArrows.mk₁ φ := by
  subst e
  simp

theorem mk₁_eqToHom (e : a = a') :
    ComposableArrows.mk₁ (eqToHom e) = ComposableArrows.mk₁ (𝟙 a) := by
  subst e
  rfl

theorem σ₀_mk₁ (e : a = a') (φ : a' ⟶ b) :
    (nerve C).σ 0 (ComposableArrows.mk₁ φ) = ComposableArrows.mk₂ (eqToHom e) φ := by
  subst e
  exact ComposableArrows.ext₂ rfl rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    ((Category.id_comp _).trans (Category.comp_id _)).symm

theorem σ₁_mk₁ (φ : a ⟶ b) (e : b = b') :
    (nerve C).σ 1 (ComposableArrows.mk₁ φ) = ComposableArrows.mk₂ φ (eqToHom e) := by
  subst e
  exact ComposableArrows.ext₂ rfl rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    ((Category.id_comp _).trans (Category.comp_id _)).symm

end Arrows

/-- A point of the space over the operation of a part, as a point over the parts. -/
structure PartPoint (ω : W ⟶ nerve (Operation π)) (σ : ComposableArrows O n)
    (x : SubOperation π σ) where
  /-- The point over the parts. -/
  point : (partPoints ω σ) _⦋0⦌
  fst_point : (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ point =
    ComposableArrows.mk₀ x

variable {x y z : SubOperation π σ}

/-- The point of the space. -/
abbrev PartPoint.val (P : PartPoint ω σ x) : W _⦋0⦌ :=
  (pullback.snd (nerveMap (SubOperation.toOperation σ)) ω).app _ P.point

/-- The operation of a point is that of its part. -/
theorem PartPoint.ω_val (P : PartPoint ω σ x) :
    ω.app _ P.val = ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj x) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (pullback.condition (f := nerveMap (SubOperation.toOperation σ)) (g := ω)) (op ⦋0⦌)) P.point
  exact h.symm.trans ((congrArg ((nerveMap (SubOperation.toOperation σ)).app (op ⦋0⦌))
    P.fst_point).trans (ComposableArrows.ext₀ rfl))

/-- Points over one part with the same point of the space are equal. -/
theorem PartPoint.ext' {P Q : PartPoint ω σ x} (h : P.val = Q.val) : P.point = Q.point :=
  app_ext_of_isPullback (IsPullback.of_hasPullback _ _) (P.fst_point.trans Q.fst_point.symm) h

/-- A point of the space over the operation of a part is a point over the parts. -/
theorem exists_partPoint (x : SubOperation π σ) (a : W _⦋0⦌)
    (h : ω.app _ a = ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj x)) :
    ∃ P : PartPoint ω σ x, P.val = a := by
  obtain ⟨p, h₁, h₂⟩ := exists_app_of_isPullback
    (IsPullback.of_hasPullback (nerveMap (SubOperation.toOperation σ)) ω)
    (Δ := op ⦋0⦌) (ComposableArrows.mk₀ x) a (Eq.trans (ComposableArrows.ext₀ rfl :
      (ComposableArrows.mk₀ x ⋙ SubOperation.toOperation σ : ComposableArrows _ 0) =
        ComposableArrows.mk₀ _) h.symm)
  exact ⟨⟨p, h₁⟩, h₂⟩

/-- An edge of the space over the operation map of a map of parts gives an edge over the parts. -/
theorem exists_edge (f : x ⟶ y) (r : W _⦋1⦌)
    (hr : ω.app _ r = ComposableArrows.mk₁ ((SubOperation.toOperation σ).map f))
    (P : PartPoint ω σ x) (Q : PartPoint ω σ y) (hP : W.δ 1 r = P.val) (hQ : W.δ 0 r = Q.val) :
    ∃ e : SSet.Edge P.point Q.point,
      (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ e.edge =
          ComposableArrows.mk₁ f ∧
        (pullback.snd (nerveMap (SubOperation.toOperation σ)) ω).app _ e.edge = r := by
  obtain ⟨p, h₁, h₂⟩ := exists_app_of_isPullback
    (IsPullback.of_hasPullback (nerveMap (SubOperation.toOperation σ)) ω)
    (Δ := op ⦋1⦌) (ComposableArrows.mk₁ f) r (Eq.trans (ComposableArrows.ext₁ rfl rfl
      (((Category.id_comp _).trans (Category.comp_id _)).symm) :
      (ComposableArrows.mk₁ f ⋙ SubOperation.toOperation σ : ComposableArrows _ 1) =
        ComposableArrows.mk₁ _) hr.symm)
  refine ⟨SSet.Edge.mk p ?_ ?_, h₁, h₂⟩
  · refine app_ext_of_isPullback (IsPullback.of_hasPullback _ _) ?_ ?_
    · rw [SSet.δ_naturality_apply, h₁, P.fst_point]
      exact ComposableArrows.ext₀ rfl
    · rw [SSet.δ_naturality_apply, h₂, hP]
  · refine app_ext_of_isPullback (IsPullback.of_hasPullback _ _) ?_ ?_
    · rw [SSet.δ_naturality_apply, h₁, Q.fst_point]
      exact ComposableArrows.ext₀ rfl
    · rw [SSet.δ_naturality_apply, h₂, hQ]

/-- A triangle of the space over the operation maps of two maps of parts gives a triangle over
the parts. -/
theorem nonempty_compStruct (f : x ⟶ y) (g : y ⟶ z) (t : W _⦋2⦌)
    (ht : ω.app _ t = ComposableArrows.mk₂ ((SubOperation.toOperation σ).map f)
      ((SubOperation.toOperation σ).map g))
    {P : PartPoint ω σ x} {Q : PartPoint ω σ y} {R : PartPoint ω σ z}
    {ef : SSet.Edge P.point Q.point} {eg : SSet.Edge Q.point R.point}
    {eh : SSet.Edge P.point R.point}
    (hef : (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ ef.edge =
      ComposableArrows.mk₁ f)
    (heg : (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ eg.edge =
      ComposableArrows.mk₁ g)
    (heh : (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ eh.edge =
      ComposableArrows.mk₁ (f ≫ g))
    (h₂ : W.δ 2 t = (pullback.snd (nerveMap (SubOperation.toOperation σ)) ω).app _ ef.edge)
    (h₀ : W.δ 0 t = (pullback.snd (nerveMap (SubOperation.toOperation σ)) ω).app _ eg.edge)
    (h₁ : W.δ 1 t = (pullback.snd (nerveMap (SubOperation.toOperation σ)) ω).app _ eh.edge) :
    Nonempty (SSet.Edge.CompStruct ef eg eh) := by
  obtain ⟨p, hp₁, hp₂⟩ := exists_app_of_isPullback
    (IsPullback.of_hasPullback (nerveMap (SubOperation.toOperation σ)) ω)
    (Δ := op ⦋2⦌) (ComposableArrows.mk₂ f g) t
    (Eq.trans (ComposableArrows.ext₂ rfl rfl rfl (((Category.id_comp _).trans (Category.comp_id _)).symm)
      (((Category.id_comp _).trans (Category.comp_id _)).symm) :
      (ComposableArrows.mk₂ f g ⋙ SubOperation.toOperation σ : ComposableArrows _ 2) =
        ComposableArrows.mk₂ _ _) ht.symm)
  refine ⟨⟨p, ?_, ?_, ?_⟩⟩ <;> refine app_ext_of_isPullback (IsPullback.of_hasPullback _ _) ?_ ?_
  · change (pullback.fst _ ω).app _ ((partPoints ω σ).δ 2 p) = _
    refine (SSet.δ_naturality_apply _ 2 p).trans ((congrArg _ hp₁).trans (Eq.trans ?_ hef.symm))
    exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim (α := SubOperation.Hom _ _) _ _)
  · change (pullback.snd _ ω).app _ ((partPoints ω σ).δ 2 p) = _
    exact (SSet.δ_naturality_apply _ 2 p).trans ((congrArg _ hp₂).trans h₂)
  · change (pullback.fst _ ω).app _ ((partPoints ω σ).δ 0 p) = _
    refine (SSet.δ_naturality_apply _ 0 p).trans ((congrArg _ hp₁).trans (Eq.trans ?_ heg.symm))
    exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim (α := SubOperation.Hom _ _) _ _)
  · change (pullback.snd _ ω).app _ ((partPoints ω σ).δ 0 p) = _
    exact (SSet.δ_naturality_apply _ 0 p).trans ((congrArg _ hp₂).trans h₀)
  · change (pullback.fst _ ω).app _ ((partPoints ω σ).δ 1 p) = _
    refine (SSet.δ_naturality_apply _ 1 p).trans ((congrArg _ hp₁).trans (Eq.trans ?_ heh.symm))
    exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim (α := SubOperation.Hom _ _) _ _)
  · change (pullback.snd _ ω).app _ ((partPoints ω σ).δ 1 p) = _
    exact (SSet.δ_naturality_apply _ 1 p).trans ((congrArg _ hp₂).trans h₁)

/-- The image of a degenerate edge in the operations. -/
theorem ω_σ₀ (a : W _⦋0⦌) {A : Operation π} (ha : ω.app _ a = ComposableArrows.mk₀ A) :
    ω.app _ (W.σ 0 a) = ComposableArrows.mk₁ (𝟙 A) := by
  rw [SSet.σ_naturality_apply, ha]
  exact nerve.σ₀_mk₀_eq A

/-- **The square of a move of the level and a restriction.**  If the maps `f` and `f'` only move
the level, so lie over identities of operations, and `r` restricts the points along `g`, with
`g'` over the same operation map, then the paths `f` then `g'` and `g` then `f'` have one long
edge. -/
theorem exists_levelSquare {x x' y y' : SubOperation π σ} (f : x ⟶ x') (g : x ⟶ y) (g' : x' ⟶ y')
    (f' : y ⟶ y') (r : W _⦋1⦌)
    (hxx : (SubOperation.toOperation σ).obj x' = (SubOperation.toOperation σ).obj x)
    (hf : (SubOperation.toOperation σ).map f = eqToHom hxx.symm)
    (hyy : (SubOperation.toOperation σ).obj y' = (SubOperation.toOperation σ).obj y)
    (hf' : (SubOperation.toOperation σ).map f' = eqToHom hyy.symm)
    (hr : ω.app _ r = ComposableArrows.mk₁ ((SubOperation.toOperation σ).map g))
    (P : PartPoint ω σ x) (P' : PartPoint ω σ x') (Q : PartPoint ω σ y) (Q' : PartPoint ω σ y')
    (hP : W.δ 1 r = P.val) (hP' : W.δ 1 r = P'.val) (hQ : W.δ 0 r = Q.val)
    (hQ' : W.δ 0 r = Q'.val) :
    ∃ (ef : SSet.Edge P.point P'.point) (eg' : SSet.Edge P'.point Q'.point)
      (eg : SSet.Edge P.point Q.point) (ef' : SSet.Edge Q.point Q'.point)
      (eh : SSet.Edge P.point Q'.point),
      (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ ef.edge =
          ComposableArrows.mk₁ f ∧
        (pullback.snd (nerveMap (SubOperation.toOperation σ)) ω).app _ ef.edge = W.σ 0 P.val ∧
        (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ eg.edge =
          ComposableArrows.mk₁ g ∧
        (pullback.snd (nerveMap (SubOperation.toOperation σ)) ω).app _ eg.edge = r ∧
        (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ eg'.edge =
          ComposableArrows.mk₁ g' ∧
        (pullback.snd (nerveMap (SubOperation.toOperation σ)) ω).app _ eg'.edge = r ∧
        (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ ef'.edge =
          ComposableArrows.mk₁ f' ∧
        (pullback.snd (nerveMap (SubOperation.toOperation σ)) ω).app _ ef'.edge = W.σ 0 Q.val ∧
        Nonempty (SSet.Edge.CompStruct ef eg' eh) ∧
        Nonempty (SSet.Edge.CompStruct eg ef' eh) := by
  let T := SubOperation.toOperation (π := π) σ
  have key : T.map g ≫ T.map f' = T.map f ≫ T.map g' := by
    rw [← T.map_comp, ← T.map_comp]
    exact congrArg T.map (Subsingleton.elim (α := SubOperation.Hom _ _) _ _)
  have hr' : ω.app _ r = ComposableArrows.mk₁ (T.map g') := by
    refine hr.trans ((mk₁_comp_eqToHom (T.map g) hyy.symm).symm.trans
      (Eq.trans (congrArg ComposableArrows.mk₁ ?_) (mk₁_eqToHom_comp hxx.symm (T.map g'))))
    exact ((congrArg (fun w => T.map g ≫ w) hf').symm.trans key).trans
      (congrArg (fun w => w ≫ T.map g') hf)
  have hrh : ω.app _ r = ComposableArrows.mk₁ (T.map (g ≫ f')) := by
    refine hr.trans ((mk₁_comp_eqToHom (T.map g) hyy.symm).symm.trans (congrArg _ ?_))
    exact ((T.map_comp g f').trans (congrArg (fun w => T.map g ≫ w) hf')).symm
  have hid : ∀ {a b : SubOperation π σ} (e : T.obj b = T.obj a) (u : a ⟶ b),
      T.map u = eqToHom e.symm → ∀ R : PartPoint ω σ a,
      ω.app _ (W.σ 0 R.val) = ComposableArrows.mk₁ (T.map u) := fun e u hu R =>
    (ω_σ₀ R.val R.ω_val).trans
      ((mk₁_eqToHom e.symm).symm.trans (congrArg ComposableArrows.mk₁ hu).symm)
  obtain ⟨ef, hef, hefr⟩ := exists_edge f (W.σ 0 P.val) (hid hxx f hf P) P P'
    (SSet.δ_comp_σ_succ_apply (S := W) (n := 0) 0 _)
    ((SSet.δ_comp_σ_self_apply (S := W) (n := 0) 0 _).trans (hP.symm.trans hP'))
  obtain ⟨eg, heg, hegr⟩ := exists_edge g r hr P Q hP hQ
  obtain ⟨eg', heg', hegr'⟩ := exists_edge g' r hr' P' Q' hP' hQ'
  obtain ⟨ef', hef', hefr'⟩ := exists_edge f' (W.σ 0 Q.val) (hid hyy f' hf' Q) Q Q'
    (SSet.δ_comp_σ_succ_apply (S := W) (n := 0) 0 _)
    ((SSet.δ_comp_σ_self_apply (S := W) (n := 0) 0 _).trans (hQ.symm.trans hQ'))
  obtain ⟨eh, heh, hehr⟩ := exists_edge (g ≫ f') r hrh P Q' hP hQ'
  refine ⟨ef, eg', eg, ef', eh, hef, hefr, heg, hegr, heg', hegr', hef', hefr', ?_, ?_⟩
  · refine nonempty_compStruct f g' (W.σ 0 r) ?_ hef heg' ?_ ?_ ?_ ?_
    · exact (SSet.σ_naturality_apply ω 0 r).trans ((congrArg _ hr').trans
        ((σ₀_mk₁ hxx.symm (T.map g')).trans
          (congrArg (fun w => ComposableArrows.mk₂ w (T.map g')) hf.symm)))
    · exact heh.trans (congrArg ComposableArrows.mk₁ (Subsingleton.elim (α := SubOperation.Hom _ _) _ _))
    · exact ((SSet.δ_comp_σ_of_gt_apply (S := W) (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) r).trans
        (congrArg _ hP)).trans hefr.symm
    · exact (SSet.δ_comp_σ_self_apply (S := W) (0 : Fin 2) r).trans hegr'.symm
    · exact (SSet.δ_comp_σ_succ_apply (S := W) (0 : Fin 2) r).trans hehr.symm
  · refine nonempty_compStruct g f' (W.σ 1 r) ?_ heg hef' heh ?_ ?_ ?_
    · exact (SSet.σ_naturality_apply ω 1 r).trans ((congrArg _ hr).trans
        ((σ₁_mk₁ (T.map g) hyy.symm).trans
          (congrArg (fun w => ComposableArrows.mk₂ (T.map g) w) hf'.symm)))
    · exact (SSet.δ_comp_σ_succ_apply (S := W) (1 : Fin 2) r).trans hegr.symm
    · exact ((SSet.δ_comp_σ_of_le_apply (S := W) (i := (0 : Fin 2)) (j := (0 : Fin 1)) (by decide) r).trans
        (congrArg _ hQ)).trans hefr'.symm
    · exact (SSet.δ_comp_σ_self_apply (S := W) (1 : Fin 2) r).trans hehr.symm

end LanglandsTheory

end
