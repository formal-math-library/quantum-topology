/-
The coloured systems of disjoint unions of triangulated bordisms.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.PasteCover
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.GraphMapUnion
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Sums.Proofs.ColouredSystem
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.TriangulationPart

/-!
# Disjoint unions of coloured systems

A coloured system on a triangulated bordism restricts to its parts, and coloured systems on two
parts that make up the whole come from one on the whole.  Its map in a theory is the tensor product
of the maps of the parts.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.IsPartData hP d₁ d`: the coloured system `d` is `d₁` on a part.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_isPartData`: restriction to a part.
* `FurtherTheorems.GeneralisedOrbifolds.exists_isPartData_union`: systems on the parts are one.
* `FurtherTheorems.GeneralisedOrbifolds.graphMap_eq_tensor`: the tensor product.
-/

open Set Function CategoryTheory MonoidalCategory
open scoped Manifold ContDiff
open DGGPR DefectTQFT DefectTQFT.TetraSystem FieldTheoryResults.Orbifold

noncomputable section

universe w v u

namespace FurtherTheorems.GeneralisedOrbifolds

section Part

variable {X₁ Y₁ X Y : BordismB.ClosedOrientedManifold 2} {W₁ : BordismB X₁ Y₁} {W : BordismB X Y}
  {τ₁ : OrderedTriangulation X₁} {τ₁' : OrderedTriangulation Y₁} {τ : OrderedTriangulation X}
  {τ' : OrderedTriangulation Y} {t₁ : BordismTriangulation W₁ τ₁ τ₁'}
  {t : BordismTriangulation W τ τ'}
  {α : Fin t₁.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}
  {f : W₁.carrier → W.carrier} (hP : IsPart t₁ t α f)

/-- A tetrahedron of the system of a part, in the whole. -/
def partTet (a : Fin (orbifoldSystem t₁).card) : Fin (orbifoldSystem t).card :=
  (orbifoldTet t).symm (hP.mapSimplex (orbifoldTet t₁ a))

/-- It is the image of the tetrahedron of the part. -/
theorem orbifoldTet_partTet (a : Fin (orbifoldSystem t₁).card) :
    orbifoldTet t (partTet hP a) = hP.mapSimplex (orbifoldTet t₁ a) :=
  (orbifoldTet t).apply_symm_apply _

/-- The faces at the bases of a coupon of a part. -/
theorem port_partTet (a : Fin (orbifoldSystem t₁).card) :
    (orbifoldSystem t).port (partTet hP a) = (orbifoldSystem t₁).port a := by
  funext top i
  refine Fin.rev_injective ?_
  rw [rev_port, rev_port, orbifoldTet_partTet,
    hP.sign_eq (orbifoldTet t₁ a) (hP.mapSimplex (orbifoldTet t₁ a)) rfl]

/-- Faces of a part are glued when they are in the whole. -/
theorem mate_partTet (a b : Fin (orbifoldSystem t₁).card × Fin 4) :
    (orbifoldSystem t).mate (partTet hP a.1, a.2) = some (partTet hP b.1, b.2) ↔
      (orbifoldSystem t₁).mate a = some b := by
  rw [mate_orbifoldSystem, mate_orbifoldSystem, orbifoldTet_partTet, orbifoldTet_partTet,
    hP.face_mapSimplex, hP.face_mapSimplex, hP.mapSimplex_injective.eq_iff,
    hP.mapSimplex_injective.ne_iff]

/-- A tetrahedron of a part is that of the whole. -/
theorem cell_partTet {j : C(W₁.carrier, W.carrier)} (hP : IsPart t₁ t α j)
    (a : Fin (orbifoldSystem t₁).card) :
    (orbifoldSystem t).cell (partTet hP a) = j.comp ((orbifoldSystem t₁).cell a) :=
  ContinuousMap.ext fun y => by
    rw [orbifoldSystem_cell, orbifoldTet_partTet]
    exact (TriangulationB.toSingular_eq_comp hP.strictMono hP.apply (orbifoldTet t₁ a)
      (hP.mapSimplex (orbifoldTet t₁ a)) rfl _).trans (congrArg j (orbifoldSystem_cell t₁ a y).symm)

/-- A tetrahedron of a part has its sign in the whole. -/
theorem positive_partTet (a : Fin (orbifoldSystem t₁).card) :
    (orbifoldSystem t).positive (partTet hP a) = (orbifoldSystem t₁).positive a := by
  rw [orbifoldSystem_positive, orbifoldSystem_positive, orbifoldTet_partTet,
    hP.sign_eq (orbifoldTet t₁ a) (hP.mapSimplex (orbifoldTet t₁ a)) rfl]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The coloured system `d` of a triangulated bordism is `d₁` on a part. -/
structure IsPartData (d₁ : (orbifoldSystem t₁).DualData C) (d : (orbifoldSystem t).DualData C) :
    Prop where
  /-- The colours. -/
  obj_eq : ∀ a, d.obj (partTet hP a.1, a.2) = d₁.obj a
  /-- The coupons. -/
  coupon_eq : ∀ a, Arrow.mk (d.coupon (partTet hP a)) = Arrow.mk (d₁.coupon a)

/-- **A coloured system restricts to a part.** -/
theorem exists_isPartData (d : (orbifoldSystem t).DualData C) : ∃ d₁, IsPartData hP d₁ d := by
  have key : ∀ c p, (orbifoldSystem t).port c = p →
      ∃ g : d.obj (c, p false 0) ⊗ d.obj (c, p false 1) ⟶ d.obj (c, p true 0) ⊗ d.obj (c, p true 1),
        Arrow.mk (d.coupon c) = Arrow.mk g := by
    rintro c _ rfl
    exact ⟨_, rfl⟩
  choose c h using fun a => key _ _ (port_partTet hP a)
  exact ⟨⟨fun a => d.obj (partTet hP a.1, a.2),
    fun a b e => d.obj_mate _ _ ((mate_partTet hP a b).2 e), c⟩, fun _ => rfl, h⟩

end Part

section Union

variable {X₁ Y₁ X₂ Y₂ X Y : BordismB.ClosedOrientedManifold 2} {W₁ : BordismB X₁ Y₁}
  {W₂ : BordismB X₂ Y₂} {W : BordismB X Y}
  {τ₁ : OrderedTriangulation X₁} {τ₁' : OrderedTriangulation Y₁}
  {τ₂ : OrderedTriangulation X₂} {τ₂' : OrderedTriangulation Y₂}
  {τ : OrderedTriangulation X} {τ' : OrderedTriangulation Y}
  {t₁ : BordismTriangulation W₁ τ₁ τ₁'} {t₂ : BordismTriangulation W₂ τ₂ τ₂'}
  {t : BordismTriangulation W τ τ'}
  {α : Fin t₁.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}
  {β : Fin t₂.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}
  {f₁ : W₁.carrier → W.carrier} {f₂ : W₂.carrier → W.carrier}
  (hP₁ : IsPart t₁ t α f₁) (hP₂ : IsPart t₂ t β f₂) (hv : Bijective (Sum.elim α β))

include hv in
/-- **The simplices of a union of two triangulations** are those of the parts. -/
theorem bijective_mapSimplex (d : ℕ) :
    Bijective (Sum.elim (hP₁.mapSimplex (d := d)) (hP₂.mapSimplex (d := d))) := by
  refine ⟨Injective.sumElim hP₁.mapSimplex_injective hP₂.mapSimplex_injective fun s s' e => ?_,
    fun s => ?_⟩
  · have h := (hP₁.vertex_mapSimplex s 0).symm.trans
      ((congrArg (fun z : t.toTriangulation.Simplex d => z.vertex 0) e).trans
        (hP₂.vertex_mapSimplex s' 0))
    exact Sum.inl_ne_inr (hv.1 (a₁ := .inl (s.vertex 0)) (a₂ := .inr (s'.vertex 0)) h)
  · have h0 : s.vertex 0 ∈ s.1 := Finset.orderEmbOfFin_mem s.1 s.2.2 0
    obtain ⟨v | v, hw⟩ := hv.2 (s.vertex 0) <;> rw [← hw] at h0
    · obtain ⟨r, hr, e⟩ := hP₁.exists_of_mem s.1 s.2.1 v h0
      exact ⟨.inl ⟨r, hr, (Finset.card_image_of_injective _ hP₁.strictMono.injective).symm.trans
        ((congrArg Finset.card e).trans s.2.2)⟩, Subtype.ext e⟩
    · obtain ⟨r, hr, e⟩ := hP₂.exists_of_mem s.1 s.2.1 v h0
      exact ⟨.inr ⟨r, hr, (Finset.card_image_of_injective _ hP₂.strictMono.injective).symm.trans
        ((congrArg Finset.card e).trans s.2.2)⟩, Subtype.ext e⟩

/-- The tetrahedra of the systems of two parts that make up the whole. -/
def unionTet : Fin (orbifoldSystem t₁).card ⊕ Fin (orbifoldSystem t₂).card ≃
    Fin (orbifoldSystem t).card :=
  Equiv.ofBijective (Sum.elim (partTet hP₁) (partTet hP₂)) <| by
    have h := (orbifoldTet t).symm.bijective.comp ((bijective_mapSimplex hP₁ hP₂ hv 3).comp
      (Equiv.sumCongr (orbifoldTet t₁) (orbifoldTet t₂)).bijective)
    convert h using 1
    funext a
    rcases a with a | a <;> rfl

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

include hv in
/-- **Coloured systems on two parts are one on the whole.** -/
theorem exists_isPartData_union (d₁ : (orbifoldSystem t₁).DualData C)
    (d₂ : (orbifoldSystem t₂).DualData C) : ∃ d, IsPartData hP₁ d₁ d ∧ IsPartData hP₂ d₂ d := by
  let σ := unionTet hP₁ hP₂ hv
  let o : Fin (orbifoldSystem t).card × Fin 4 → C := fun c =>
    Sum.elim (fun a => d₁.obj (a, c.2)) (fun b => d₂.obj (b, c.2)) (σ.symm c.1)
  have o₁ : ∀ a, o (partTet hP₁ a.1, a.2) = d₁.obj a := fun a =>
    congrArg (Sum.elim (fun b => d₁.obj (b, a.2)) fun b => d₂.obj (b, a.2))
      (σ.symm_apply_apply (.inl a.1))
  have o₂ : ∀ a, o (partTet hP₂ a.1, a.2) = d₂.obj a := fun a =>
    congrArg (Sum.elim (fun b => d₁.obj (b, a.2)) fun b => d₂.obj (b, a.2))
      (σ.symm_apply_apply (.inr a.1))
  have hne : ∀ (s : t₁.toTriangulation.Simplex 2) (s' : t₂.toTriangulation.Simplex 2),
      hP₁.mapSimplex s ≠ hP₂.mapSimplex s' := fun s s' e =>
    Sum.inl_ne_inr ((bijective_mapSimplex hP₁ hP₂ hv 2).1 (a₁ := .inl s) (a₂ := .inr s') e)
  have ho : ∀ c c', (orbifoldSystem t).mate c = some c' → o c = o c' := by
    rintro ⟨x, i⟩ ⟨y, j⟩ e
    obtain ⟨a | a, rfl⟩ := σ.surjective x <;> obtain ⟨b | b, rfl⟩ := σ.surjective y
    · exact (o₁ (a, i)).trans ((d₁.obj_mate _ _ ((mate_partTet hP₁ (a, i) (b, j)).1 e)).trans
        (o₁ (b, j)).symm)
    · have e' := ((mate_orbifoldSystem t (partTet hP₁ a, i) (partTet hP₂ b, j)).1 e).2
      rw [orbifoldTet_partTet, orbifoldTet_partTet, hP₁.face_mapSimplex, hP₂.face_mapSimplex] at e'
      exact absurd e'.symm (hne _ _)
    · have e' := ((mate_orbifoldSystem t (partTet hP₂ a, i) (partTet hP₁ b, j)).1 e).2
      rw [orbifoldTet_partTet, orbifoldTet_partTet, hP₁.face_mapSimplex, hP₂.face_mapSimplex] at e'
      exact absurd e' (hne _ _)
    · exact (o₂ (a, i)).trans ((d₂.obj_mate _ _ ((mate_partTet hP₂ (a, i) (b, j)).1 e)).trans
        (o₂ (b, j)).symm)
  have hom : ∀ {P Q P' Q' : C} (f : P ⟶ Q), P = P' → Q = Q' →
      ∃ g : P' ⟶ Q', Arrow.mk g = Arrow.mk f := by
    rintro P Q _ _ f rfl rfl
    exact ⟨f, rfl⟩
  have key : ∀ c, ∃ m : o (c, (orbifoldSystem t).port c false 0) ⊗
        o (c, (orbifoldSystem t).port c false 1) ⟶
      o (c, (orbifoldSystem t).port c true 0) ⊗ o (c, (orbifoldSystem t).port c true 1),
      (∀ a, σ (.inl a) = c → Arrow.mk m = Arrow.mk (d₁.coupon a)) ∧
        ∀ a, σ (.inr a) = c → Arrow.mk m = Arrow.mk (d₂.coupon a) := by
    intro c
    obtain ⟨a | a, rfl⟩ := σ.surjective c
    · rw [show (orbifoldSystem t).port (σ (.inl a)) = _ from port_partTet hP₁ a]
      obtain ⟨m, hm⟩ := hom (d₁.coupon a) (congrArg₂ (· ⊗ ·) (o₁ _).symm (o₁ _).symm)
        (congrArg₂ (· ⊗ ·) (o₁ _).symm (o₁ _).symm)
      exact ⟨m, fun b e => by rwa [Sum.inl_injective (σ.injective e)],
        fun b e => absurd (σ.injective e) (by simp)⟩
    · rw [show (orbifoldSystem t).port (σ (.inr a)) = _ from port_partTet hP₂ a]
      obtain ⟨m, hm⟩ := hom (d₂.coupon a) (congrArg₂ (· ⊗ ·) (o₂ _).symm (o₂ _).symm)
        (congrArg₂ (· ⊗ ·) (o₂ _).symm (o₂ _).symm)
      exact ⟨m, fun b e => absurd (σ.injective e) (by simp),
        fun b e => by rwa [Sum.inr_injective (σ.injective e)]⟩
  choose m hm using key
  exact ⟨⟨o, ho, m⟩, ⟨o₁, fun a => (hm _).1 a rfl⟩, ⟨o₂, fun a => (hm _).2 a rfl⟩⟩

end Union

section Maps

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {obj : DecoratedSurface C → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty} (hZ : IsGraphFunctor obj map μ ε)
  {S₁ S₁' S₂ S₂' : DecoratedSurface C} {W₁ : BordismB S₁.surface S₁'.surface}
  {W₂ : BordismB S₂.surface S₂'.surface}
  {W : BordismB (S₁.sum S₂).surface (S₁'.sum S₂').surface}
  {ψ : (W₁.sum W₂).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.carrier}
  {τ₁ : OrderedTriangulation S₁.surface} {τ₁' : OrderedTriangulation S₁'.surface}
  {τ₂ : OrderedTriangulation S₂.surface} {τ₂' : OrderedTriangulation S₂'.surface}
  {τ : OrderedTriangulation (S₁.surface.sum S₂.surface)}
  {τ' : OrderedTriangulation (S₁'.surface.sum S₂'.surface)}
  {t₁ : BordismTriangulation W₁ τ₁ τ₁'} {t₂ : BordismTriangulation W₂ τ₂ τ₂'}
  {t : BordismTriangulation W τ τ'}
  {α : Fin t₁.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}
  {β : Fin t₂.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}

include hZ in
/-- **The map of a coloured system on a disjoint union** of triangulated bordisms is the tensor
product of the maps of the parts. -/
theorem graphMap_eq_tensor (hψ : CGP.IsBordismEquiv (W₁.sum W₂) W ψ)
    {hP₁ : IsPart t₁ t α (unionLeft ψ)} {hP₂ : IsPart t₂ t β (unionRight ψ)}
    (hv : Bijective (Sum.elim α β)) {d₁ : (orbifoldSystem t₁).DualData C}
    {d₂ : (orbifoldSystem t₂).DualData C} {d : (orbifoldSystem t).DualData C}
    (e₁ : HasSmoothEnds d₁) (e₂ : HasSmoothEnds d₂) (hd₁ : IsPartData hP₁ d₁ d)
    (hd₂ : IsPartData hP₂ d₂ d) {n₁ n₂ : ℤ} {g₁ : obj S₁ ⟶ obj S₁'} {g₂ : obj S₂ ⟶ obj S₂'}
    {g : obj (S₁.sum S₂) ⟶ obj (S₁'.sum S₂')} (hg₁ : d₁.IsGraphMap map n₁ g₁)
    (hg₂ : d₂.IsGraphMap map n₂ g₂)
    (hg : d.IsGraphMap (S := S₁.sum S₂) (S' := S₁'.sum S₂') map (n₁ + n₂) g) :
    (g₁ ⊗ₘ g₂) ≫ (μ S₁' S₂').hom = (μ S₁ S₂).hom ≫ g := by
  obtain ⟨hP, hσ⟩ := exists_canPaste_isReindex (T₁ := orbifoldSystem t₁) (T₂ := orbifoldSystem t₂)
    (T := orbifoldSystem t) (isClosed_boundary_bordism W) (ψ.injective.comp Sum.inl_injective)
    (ψ.injective.comp Sum.inr_injective)
    (fun x y e => absurd e (unionLeft_ne_unionRight ψ x y))
    (fun x hx => (unionLeft_mem_boundary_iff ψ x).1 hx)
    (fun x hx => (unionRight_mem_boundary_iff ψ x).1 hx) (unionTet hP₁ hP₂ hv)
    (cell_partTet hP₁) (cell_partTet hP₂) (positive_partTet hP₁) (positive_partTet hP₂)
  have hobj : ∀ a b, IsSeamPair (orbifoldSystem t₁) (orbifoldSystem t₂) (unionLeft ψ)
      (unionRight ψ) a b → d₁.obj a = d₂.obj b := fun a b h =>
    absurd h (not_isSeamPair_union ψ a b)
  have key := SurgeryHQFT.map_union hZ (S := S₁.sum S₂) (S' := S₁'.sum S₂') (V := W)
    (d₁ := d₁) (d₂ := d₂) (d := d)
    (isOriented_orbifoldSystem t₁) e₁.1 e₁.marksMatch
    (isOriented_orbifoldSystem t₂) e₂.1 e₂.marksMatch
    (Diffeomorph.refl (𝓡 2) (S₁.sum S₂).surface.carrier ∞)
    (SurfaceIso.refl (S₁.sum S₂)).preserves (SurfaceIso.refl (S₁.sum S₂)).image_marks
    (Or.inr (SurgeryHQFT.keepsLagrangian_refl (S₁.sum S₂)))
    (Diffeomorph.refl (𝓡 2) (S₁'.sum S₂').surface.carrier ∞)
    (SurfaceIso.refl (S₁'.sum S₂')).preserves (SurfaceIso.refl (S₁'.sum S₂')).image_marks
    (Or.inr (SurgeryHQFT.keepsLagrangian_refl (S₁'.sum S₂')))
    hP (unionLeft_ne_unionRight ψ) (fun m => hψ.apply_inEnd (Sum.inl m))
    (fun m => hψ.apply_inEnd (Sum.inr m)) (fun m => hψ.apply_outEnd (Sum.inl m))
    (fun m => hψ.apply_outEnd (Sum.inr m)) hσ hobj
    (fun c => by
      rcases CanPaste.left_or_right c with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact (congrArg (fun x => d.obj (unionTet hP₁ hP₂ hv x, a.2))
          (finSumFinEquiv_symm_apply_castAdd a.1)).trans
          ((hd₁.obj_eq a).trans (DualData.obj_paste_left hP d₁ d₂ hobj a).symm)
      · exact (congrArg (fun x => d.obj (unionTet hP₁ hP₂ hv x, b.2))
          (finSumFinEquiv_symm_apply_natAdd b.1)).trans
          ((hd₂.obj_eq b).trans (DualData.obj_paste_right hP d₁ d₂ hobj b).symm))
    (fun a => by
      induction a using Fin.addCases with
      | left a =>
        exact (congrArg (fun x => Arrow.mk (d.coupon (unionTet hP₁ hP₂ hv x)))
          (finSumFinEquiv_symm_apply_castAdd a)).trans
          ((hd₁.coupon_eq a).trans (DualData.coupon_paste_left hP d₁ d₂ hobj a).symm)
      | right a =>
        exact (congrArg (fun x => Arrow.mk (d.coupon (unionTet hP₁ hP₂ hv x)))
          (finSumFinEquiv_symm_apply_natAdd a)).trans
          ((hd₂.coupon_eq a).trans (DualData.coupon_paste_right hP d₁ d₂ hobj a).symm))
    (Or.inr rfl) hg₁ hg₂ hg
  have i : ∀ R : DecoratedSurface C, (SurgeryHQFT.diffeoTransport hZ
      (Diffeomorph.refl (𝓡 2) R.surface.carrier ∞) (SurfaceIso.refl R).preserves
      (SurfaceIso.refl R).image_marks (Or.inr (SurgeryHQFT.keepsLagrangian_refl R))).hom =
        𝟙 (obj R) := fun R =>
    congrArg Iso.hom (SurgeryHQFT.diffeoTransport_refl _ (fun _ => rfl) _ _ _)
  rw [i, i] at key
  simpa using key

end Maps

end FurtherTheorems.GeneralisedOrbifolds

end
