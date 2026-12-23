/-
The coloured systems of glued triangulated bordisms, with any colours.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Sums.Proofs.ColouredSystem
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualGluing.Systems

/-!
# Gluing of coloured systems

Let a triangulated bordism be glued from two.  A coloured system on it restricts to coloured
systems on the two pieces, and coloured systems on the pieces that agree on the common end come
from one on the whole.  Its map in a theory is the composite of the maps of the pieces.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.IsGluedData h d₁ d₂ d`: the coloured system `d` is made of
  `d₁` and `d₂`.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_isGluedData_restrict`: restriction.
* `FurtherTheorems.GeneralisedOrbifolds.exists_isGluedData`: gluing.
* `FurtherTheorems.GeneralisedOrbifolds.IsGluedData.graphMap_eq_comp`: the composite.
-/

open Set Function CategoryTheory MonoidalCategory
open scoped Manifold ContDiff
open DGGPR DefectTQFT DefectTQFT.TetraSystem BordismB.IsGluing FieldTheoryResults.Orbifold

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

section Data

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {X Y Y' : BordismB.ClosedOrientedManifold 2} {W₁ : BordismB X Y} {W₂ : BordismB Y Y'}
  {W : BordismB X Y'} {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}
  {τ₃ : OrderedTriangulation Y'} {j₁ : W₁.carrier → W.carrier} {j₂ : W₂.carrier → W.carrier}
  {t₁ : BordismTriangulation W₁ τ₁ τ₂} {t₂ : BordismTriangulation W₂ τ₂ τ₃}
  {t : BordismTriangulation W τ₁ τ₃}
  {g₁ : Fin t₁.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}
  {g₂ : Fin t₂.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}
  (h : IsGluedTriangulation j₁ j₂ t₁ t₂ t g₁ g₂)

/-- The coloured system `d` of a glued triangulation is made of the systems `d₁`, `d₂` of the
pieces. -/
structure IsGluedData (d₁ : (orbifoldSystem t₁).DualData C) (d₂ : (orbifoldSystem t₂).DualData C)
    (d : (orbifoldSystem t).DualData C) : Prop where
  /-- The colours of the first piece. -/
  obj_left : ∀ a, d.obj (h.tetEquiv (.inl a.1), a.2) = d₁.obj a
  /-- The colours of the second piece. -/
  obj_right : ∀ a, d.obj (h.tetEquiv (.inr a.1), a.2) = d₂.obj a
  /-- The coupons of the first piece. -/
  coupon_left : ∀ a, Arrow.mk (d.coupon (h.tetEquiv (.inl a))) = Arrow.mk (d₁.coupon a)
  /-- The coupons of the second piece. -/
  coupon_right : ∀ a, Arrow.mk (d.coupon (h.tetEquiv (.inr a))) = Arrow.mk (d₂.coupon a)

/-- The faces of a simplex of the first piece. -/
theorem face_left {d : ℕ} (s : t₁.toTriangulation.Simplex (d + 1)) (j : Fin (d + 2)) :
    (h.left s).face j = h.left (s.face j) := by
  refine Subtype.ext ?_
  show (s.1.image g₁).erase ((h.left s).vertex j) = (s.1.erase (s.vertex j)).image g₁
  rw [Finset.image_erase h.isAmalgam.strictMono₀.injective, h.left_vertex]
  rfl

/-- The faces of a simplex of the second piece. -/
theorem face_right {d : ℕ} (s : t₂.toTriangulation.Simplex (d + 1)) (j : Fin (d + 2)) :
    (h.right s).face j = h.right (s.face j) := by
  refine Subtype.ext ?_
  show (s.1.image g₂).erase ((h.right s).vertex j) = (s.1.erase (s.vertex j)).image g₂
  rw [Finset.image_erase h.isAmalgam.strictMono₁.injective, h.right_vertex]
  rfl

/-- The faces at the bases of a coupon of the first piece. -/
theorem port_left (a : Fin (orbifoldSystem t₁).card) :
    (orbifoldSystem t).port (h.tetEquiv (.inl a)) = (orbifoldSystem t₁).port a := by
  funext top i
  refine Fin.rev_injective ?_
  rw [rev_port, rev_port, h.orbifoldTet_tetEquiv_inl,
    h.sign_left (orbifoldTet t₁ a) (h.left (orbifoldTet t₁ a)) rfl]

/-- The faces at the bases of a coupon of the second piece. -/
theorem port_right (a : Fin (orbifoldSystem t₂).card) :
    (orbifoldSystem t).port (h.tetEquiv (.inr a)) = (orbifoldSystem t₂).port a := by
  funext top i
  refine Fin.rev_injective ?_
  rw [rev_port, rev_port, h.orbifoldTet_tetEquiv_inr,
    h.sign_right (orbifoldTet t₂ a) (h.right (orbifoldTet t₂ a)) rfl]

/-- The simplices of the first piece are different in the whole. -/
theorem left_injective {d : ℕ} : Function.Injective (h.left (d := d)) := fun _ _ e =>
  Subtype.ext (Finset.image_injective h.isAmalgam.strictMono₀.injective (congrArg Subtype.val e))

/-- The simplices of the second piece are different in the whole. -/
theorem right_injective {d : ℕ} : Function.Injective (h.right (d := d)) := fun _ _ e =>
  Subtype.ext (Finset.image_injective h.isAmalgam.strictMono₁.injective (congrArg Subtype.val e))

/-- Faces of the first piece are glued when they are in the whole. -/
theorem mate_left (a b : Fin (orbifoldSystem t₁).card × Fin 4) :
    (orbifoldSystem t).mate (h.tetEquiv (.inl a.1), a.2) = some (h.tetEquiv (.inl b.1), b.2) ↔
      (orbifoldSystem t₁).mate a = some b := by
  rw [mate_orbifoldSystem, mate_orbifoldSystem, h.orbifoldTet_tetEquiv_inl,
    h.orbifoldTet_tetEquiv_inl, face_left, face_left, (left_injective h).eq_iff,
    (left_injective h).ne_iff]

/-- Faces of the second piece are glued when they are in the whole. -/
theorem mate_right (a b : Fin (orbifoldSystem t₂).card × Fin 4) :
    (orbifoldSystem t).mate (h.tetEquiv (.inr a.1), a.2) = some (h.tetEquiv (.inr b.1), b.2) ↔
      (orbifoldSystem t₂).mate a = some b := by
  rw [mate_orbifoldSystem, mate_orbifoldSystem, h.orbifoldTet_tetEquiv_inr,
    h.orbifoldTet_tetEquiv_inr, face_right, face_right, (right_injective h).eq_iff,
    (right_injective h).ne_iff]

/-- **A coloured system of a glued triangulation restricts to the two pieces.** -/
theorem exists_isGluedData_restrict (d : (orbifoldSystem t).DualData C) :
    ∃ d₁ d₂, IsGluedData h d₁ d₂ d := by
  have key : ∀ c p, (orbifoldSystem t).port c = p →
      ∃ g : d.obj (c, p false 0) ⊗ d.obj (c, p false 1) ⟶ d.obj (c, p true 0) ⊗ d.obj (c, p true 1),
        Arrow.mk (d.coupon c) = Arrow.mk g := by
    rintro c _ rfl
    exact ⟨_, rfl⟩
  choose c₁ h₁ using fun a => key _ _ (port_left h a)
  choose c₂ h₂ using fun a => key _ _ (port_right h a)
  exact ⟨⟨fun a => d.obj (h.tetEquiv (.inl a.1), a.2),
      fun a b e => d.obj_mate _ _ ((mate_left h a b).2 e), c₁⟩,
    ⟨fun a => d.obj (h.tetEquiv (.inr a.1), a.2),
      fun a b e => d.obj_mate _ _ ((mate_right h a b).2 e), c₂⟩,
    fun _ => rfl, fun _ => rfl, h₁, h₂⟩

/-- **Coloured systems of the pieces that agree on the common end glue.** -/
theorem exists_isGluedData {d₁ : (orbifoldSystem t₁).DualData C}
    {d₂ : (orbifoldSystem t₂).DualData C} {N : τ₂.toTriangulation.Simplex 2 → C}
    (h₁ : ∀ a r, ((orbifoldTet t₁ a.1).face a.2.rev).1 = r.1.image t₁.outVertex → d₁.obj a = N r)
    (h₂ : ∀ a r, ((orbifoldTet t₂ a.1).face a.2.rev).1 = r.1.image t₂.inVertex → d₂.obj a = N r) :
    ∃ d, IsGluedData h d₁ d₂ d := by
  have hr : ∀ a b, h.left ((orbifoldTet t₁ a.1).face a.2.rev) =
      h.right ((orbifoldTet t₂ b.1).face b.2.rev) → d₁.obj a = d₂.obj b := fun a b e => by
    obtain ⟨q, hq, hq'⟩ := h.image_eq_image_iff.1 (congrArg Subtype.val e)
    have hq₂ := h.isFull_left.outVertex_reflect q (hq ▸ Subtype.property _ |>.1)
    let r : τ₂.toTriangulation.Simplex 2 := ⟨q, hq₂, (Finset.card_image_of_injective q
      t₁.strictMono_outVertex.injective).symm.trans ((congrArg Finset.card hq).trans
        ((orbifoldTet t₁ a.1).face a.2.rev).2.2)⟩
    exact (h₁ a r hq.symm).trans (h₂ b r hq'.symm).symm
  let o : Fin (orbifoldSystem t).card × Fin 4 → C := fun c =>
    Sum.elim (fun a => d₁.obj (a, c.2)) (fun b => d₂.obj (b, c.2)) (h.tetEquiv.symm c.1)
  have o₁ : ∀ a, o (h.tetEquiv (.inl a.1), a.2) = d₁.obj a := fun a => by simp [o]
  have o₂ : ∀ a, o (h.tetEquiv (.inr a.1), a.2) = d₂.obj a := fun a => by simp [o]
  have ho : ∀ c c', (orbifoldSystem t).mate c = some c' → o c = o c' := by
    rintro ⟨x, i⟩ ⟨y, j⟩ e
    obtain ⟨a | a, rfl⟩ := h.tetEquiv.surjective x <;> obtain ⟨b | b, rfl⟩ := h.tetEquiv.surjective y
    · exact (o₁ (a, i)).trans ((d₁.obj_mate _ _ ((mate_left h (a, i) (b, j)).1 e)).trans
        (o₁ (b, j)).symm)
    · have e' := ((mate_orbifoldSystem t _ _).1 e).2
      rw [h.orbifoldTet_tetEquiv_inl, h.orbifoldTet_tetEquiv_inr, face_left, face_right] at e'
      exact (o₁ (a, i)).trans ((hr (a, i) (b, j) e'.symm).trans (o₂ (b, j)).symm)
    · have e' := ((mate_orbifoldSystem t _ _).1 e).2
      rw [h.orbifoldTet_tetEquiv_inl, h.orbifoldTet_tetEquiv_inr, face_left, face_right] at e'
      exact (o₂ (a, i)).trans ((hr (b, j) (a, i) e').symm.trans (o₁ (b, j)).symm)
    · exact (o₂ (a, i)).trans ((d₂.obj_mate _ _ ((mate_right h (a, i) (b, j)).1 e)).trans
        (o₂ (b, j)).symm)
  have hom : ∀ {P Q P' Q' : C} (f : P ⟶ Q), P = P' → Q = Q' →
      ∃ g : P' ⟶ Q', Arrow.mk g = Arrow.mk f := by
    rintro P Q _ _ f rfl rfl
    exact ⟨f, rfl⟩
  have key : ∀ c, ∃ m : o (c, (orbifoldSystem t).port c false 0) ⊗
        o (c, (orbifoldSystem t).port c false 1) ⟶
      o (c, (orbifoldSystem t).port c true 0) ⊗ o (c, (orbifoldSystem t).port c true 1),
      (∀ a, h.tetEquiv (.inl a) = c → Arrow.mk m = Arrow.mk (d₁.coupon a)) ∧
        ∀ a, h.tetEquiv (.inr a) = c → Arrow.mk m = Arrow.mk (d₂.coupon a) := by
    intro c
    obtain ⟨a | a, rfl⟩ := h.tetEquiv.surjective c
    · rw [port_left h a]
      obtain ⟨m, hm⟩ := hom (d₁.coupon a) (congrArg₂ (· ⊗ ·) (o₁ _).symm (o₁ _).symm)
        (congrArg₂ (· ⊗ ·) (o₁ _).symm (o₁ _).symm)
      exact ⟨m, fun b e => by rwa [Sum.inl_injective (h.tetEquiv.injective e)],
        fun b e => absurd (h.tetEquiv.injective e) (by simp)⟩
    · rw [port_right h a]
      obtain ⟨m, hm⟩ := hom (d₂.coupon a) (congrArg₂ (· ⊗ ·) (o₂ _).symm (o₂ _).symm)
        (congrArg₂ (· ⊗ ·) (o₂ _).symm (o₂ _).symm)
      exact ⟨m, fun b e => absurd (h.tetEquiv.injective e) (by simp),
        fun b e => by rwa [Sum.inr_injective (h.tetEquiv.injective e)]⟩
  choose m hm using key
  exact ⟨⟨o, ho, m⟩, o₁, o₂, fun a => (hm _).1 a rfl, fun a => (hm _).2 a rfl⟩

end Data

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}
  {Z : RTTheory k θ r} {R₁ R₂ R₃ : DecoratedSurface C}
  {W₁ : BordismB.ExtendedBordismB R₁.toExtendedSurface R₂.toExtendedSurface}
  {W₂ : BordismB.ExtendedBordismB R₂.toExtendedSurface R₃.toExtendedSurface}
  {W : BordismB.ExtendedBordismB R₁.toExtendedSurface R₃.toExtendedSurface}
  {τ₁ : OrderedTriangulation R₁.surface} {τ₂ : OrderedTriangulation R₂.surface}
  {τ₃ : OrderedTriangulation R₃.surface} {j₁ : W₁.toBordismB.carrier → W.toBordismB.carrier}
  {j₂ : W₂.toBordismB.carrier → W.toBordismB.carrier}
  {t₁ : BordismTriangulation W₁.toBordismB τ₁ τ₂} {t₂ : BordismTriangulation W₂.toBordismB τ₂ τ₃}
  {t : BordismTriangulation W.toBordismB τ₁ τ₃}
  {g₁ : Fin t₁.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}
  {g₂ : Fin t₂.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}
  {h : IsGluedTriangulation j₁ j₂ t₁ t₂ t g₁ g₂} {d₁ : (orbifoldSystem t₁).DualData C}
  {d₂ : (orbifoldSystem t₂).DualData C} {d : (orbifoldSystem t).DualData C}

/-- **The map of a glued coloured system is the composite of the maps of the pieces.** -/
theorem IsGluedData.graphMap_eq_comp (hG : BordismB.ExtendedBordismB.IsGluing W₁ W₂ W j₁ j₂)
    (hd : IsGluedData h d₁ d₂ d)
    (e₁ : HasSmoothEnds (S := R₁) (S' := R₂) (V := W₁.toBordismB) d₁)
    (e₂ : HasSmoothEnds (S := R₂) (S' := R₃) (V := W₂.toBordismB) d₂)
    {f₁ : Z.obj R₁ ⟶ Z.obj R₂} {f₂ : Z.obj R₂ ⟶ Z.obj R₃} {f : Z.obj R₁ ⟶ Z.obj R₃}
    (hf₁ : d₁.IsGraphMap (S := R₁) (S' := R₂) Z.map W₁.weight f₁)
    (hf₂ : d₂.IsGraphMap (S := R₂) (S' := R₃) Z.map W₂.weight f₂)
    (hf : d.IsGraphMap (S := R₁) (S' := R₃) Z.map W.weight f) :
    f = f₁ ≫ f₂ := by
  obtain ⟨hg, β, hβ, hweight⟩ := hG
  obtain ⟨hP, hσ⟩ := h.exists_canPaste hg
  have hin : ∀ m, j₁ (W₁.toBordismB.inEnd m) = W.toBordismB.inEnd m := fun m => by
    obtain ⟨ε, hε, he⟩ := hg.exists_inCollar
    exact he (Manifold.halfLineMk 0, m)
      (show (Manifold.halfLineMk 0).1 0 < ε by simpa [Manifold.halfLineMk] using hε)
  have hout : ∀ m, j₂ (W₂.toBordismB.outEnd m) = W.toBordismB.outEnd m := fun m => by
    obtain ⟨ε, hε, he⟩ := hg.exists_outCollar
    exact he (Manifold.halfLineMk 0, m)
      (show (Manifold.halfLineMk 0).1 0 < ε by simpa [Manifold.halfLineMk] using hε)
  have hp : ∀ R : DecoratedSurface C, R.surface.orientation.Preserves R.surface.orientation
      (Diffeomorph.refl (𝓡 2) R.surface.carrier ∞) := fun R => (SurfaceIso.refl R).preserves
  have hm : ∀ R : DecoratedSurface C,
      MarkedPoint.map (Diffeomorph.refl (𝓡 2) R.surface.carrier ∞) '' R.marks = R.marks :=
    fun R => (SurfaceIso.refl R).image_marks
  have hk := fun R : DecoratedSurface C => SurgeryHQFT.keepsLagrangian_refl R
  have hobj := DualData.obj_eq_of_isSeamPair (k₁ := ⟨j₁, hg.continuous_left⟩)
    (k₂ := ⟨j₂, hg.continuous_right⟩) hg d₁ d₂ e₁.marksMatch e₂.marksMatch
  have key := SurgeryHQFT.map_paste Z.isGraphTQFT.1
    (isOriented_orbifoldSystem t₁) e₁.1 e₁.marksMatch
    (isOriented_orbifoldSystem t₂) e₂.1 e₂.marksMatch
    (Diffeomorph.refl (𝓡 2) R₂.surface.carrier ∞) (hp R₂) (hm R₂) (Or.inr (hk R₂))
    (Diffeomorph.refl (𝓡 2) R₁.surface.carrier ∞) (hp R₁) (hm R₁) (Or.inr (hk R₁))
    (Diffeomorph.refl (𝓡 2) R₃.surface.carrier ∞) (hp R₃) (hm R₃) (Or.inr (hk R₃))
    hP (fun x y => hg.eq_iff x y) hin hout hσ hobj
    (fun c => by
      rcases CanPaste.left_or_right c with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · refine Eq.trans ?_ (DualData.obj_paste_left hP d₁ d₂ hobj a).symm
        refine Eq.trans ?_ (hd.obj_left a)
        exact congrArg (fun x => d.obj (h.tetEquiv x, a.2)) (finSumFinEquiv_symm_apply_castAdd a.1)
      · refine Eq.trans ?_ (DualData.obj_paste_right hP d₁ d₂ hobj b).symm
        refine Eq.trans ?_ (hd.obj_right b)
        exact congrArg (fun x => d.obj (h.tetEquiv x, b.2)) (finSumFinEquiv_symm_apply_natAdd b.1))
    (fun a => by
      induction a using Fin.addCases with
      | left a =>
        refine Eq.trans ?_ (DualData.coupon_paste_left hP _ _ _ a).symm
        refine Eq.trans ?_ (hd.coupon_left a)
        exact congrArg (fun x => Arrow.mk (d.coupon (h.tetEquiv x)))
          (finSumFinEquiv_symm_apply_castAdd a)
      | right a =>
        refine Eq.trans ?_ (DualData.coupon_paste_right hP _ _ _ a).symm
        refine Eq.trans ?_ (hd.coupon_right a)
        exact congrArg (fun x => Arrow.mk (d.coupon (h.tetEquiv x)))
          (finSumFinEquiv_symm_apply_natAdd a))
    (Or.inr ⟨β, hβ, ?_⟩) hf₁ hf₂ hf
  · have i : ∀ R : DecoratedSurface C, (SurgeryHQFT.diffeoTransport Z.isGraphTQFT.1
        (Diffeomorph.refl (𝓡 2) R.surface.carrier ∞) (SurfaceIso.refl R).preserves
        (SurfaceIso.refl R).image_marks (Or.inr (SurgeryHQFT.keepsLagrangian_refl R))).hom =
          𝟙 (Z.obj R) := fun R =>
      congrArg Iso.hom (SurgeryHQFT.diffeoTransport_refl _ (fun _ => rfl) _ _ _)
    rw [i, i, i] at key
    simpa using key
  · refine hweight.trans (congrArg (fun L => W₁.weight + W₂.weight - β.maslovIndexB
      (W₁.toBordismB.pushLagrangian R₁.lagrangian) R₂.lagrangian L) ?_)
    show _ = Submodule.map (AlgebraicTopology.singularCohomologyB.map ℝ ℝ 1
      (ContinuousMap.id R₂.surface.carrier)) _
    rw [AlgebraicTopology.singularCohomologyB.map_id]
    exact (Submodule.map_id _).symm

end FurtherTheorems.GeneralisedOrbifolds

end
