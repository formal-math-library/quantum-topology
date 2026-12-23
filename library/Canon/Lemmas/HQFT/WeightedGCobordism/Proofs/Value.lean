/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Span.Assoc
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Span.GluedCobordism
import Canon.Lemmas.DefectTQFT.HQFT.Extended.Elbows
import Canon.Lemmas.HQFT.WeightedGCobordism.Proofs.Relations

/-!
# The value of a theory with gluing anomaly on a weighted `G`-cobordism

A theory with gluing anomaly gives a linear map to every weighted `G`-cobordism between extended
X-surfaces.

## Main definitions and results

* `DefectTQFT.ExtendedHQFT.map H p`: the linear map of a weighted `G`-cobordism.
* `DefectTQFT.ExtendedHQFT.map_comp`, `DefectTQFT.ExtendedHQFT.map_ofIso`,
  `DefectTQFT.ExtendedHQFT.map_ofCobordism`, `DefectTQFT.ExtendedHQFT.tensor_map`: composites,
  isomorphisms, X-cobordisms and disjoint unions.
-/

open CategoryTheory MonoidalCategory AlgebraicTopology DefectTQFT HQFT HQFT.WeightedGCob
  ShortProofs.SurgeryHQFT
open FieldTheoryResults.HQFTUnique (sumCobordismUnion)

universe v w w'

noncomputable section

namespace DefectTQFT.ExtendedHQFT

variable {X : Type v} [TopologicalSpace X] {x : X} {G : Type w} [Group G]
  {k : Type w'} [CommRing k] (H : ExtendedHQFT X x k) {M N L M' N' L' : ExtendedXSurface X x}

/-- The isomorphism of the spaces of isomorphic surfaces. -/
def actIso (f : M.Iso N) : H.space M ≅ H.space N :=
  (H.act f).toModuleIso

/-- The morphism of a weighted X-cobordism. -/
def op (W : WeightedXCobordism X x) : H.space W.base₀ ⟶ H.space W.base₁ :=
  ModuleCat.ofHom (H.τ W)

/-- The identification of the tensor product with the space of a disjoint union. -/
def joinIso (D : M.DisjointUnion N L) : H.space M ⊗ H.space N ≅ H.space L :=
  (H.tensorIso D).symm.toModuleIso

/-- The morphism of a weighted X-cobordism with identifications of its ends. -/
def endMap (W : WeightedXCobordism X x) (a : M.Iso W.base₀) (b : N.Iso W.base₁) :
    H.space M ⟶ H.space N :=
  (H.actIso a).hom ≫ H.op W ≫ (H.actIso b).inv

/-- The morphism of a weighted X-cobordism with identifications of its ends, as a square. -/
theorem endMap_comp (W : WeightedXCobordism X x) (a : M.Iso W.base₀) (b : N.Iso W.base₁) :
    H.endMap W a b ≫ (H.actIso b).hom = (H.actIso a).hom ≫ H.op W := by
  simp [endMap]

/-- The isomorphism of a composite. -/
theorem actIso_trans {f : M.Iso N} {g : N.Iso L} {h : M.Iso L}
    (e : ∀ m, h.toXHomeomorph.toDiffeomorph m =
      g.toXHomeomorph.toDiffeomorph (f.toXHomeomorph.toDiffeomorph m)) :
    H.actIso h = H.actIso f ≪≫ H.actIso g :=
  congrArg LinearEquiv.toModuleIso (H.act_comp f g h e)

/-- The isomorphism of an identity. -/
theorem actIso_refl (M : ExtendedXSurface X x) : H.actIso (isoRefl M) = Iso.refl (H.space M) :=
  Iso.ext (ModuleCat.hom_ext (LinearMap.ext (act_eq_refl H (isoRefl M) fun _ => rfl)))

/-- The identification of a disjoint union is natural. -/
theorem joinIso_natural (D : M.DisjointUnion N L) (D' : M'.DisjointUnion N' L') (f : M.Iso M')
    (g : N.Iso N') (h : L.Iso L') (hi : ∀ m, h.toXHomeomorph.toDiffeomorph (D.toDisjointUnion.i m) =
      D'.toDisjointUnion.i (f.toXHomeomorph.toDiffeomorph m))
    (hj : ∀ m, h.toXHomeomorph.toDiffeomorph (D.toDisjointUnion.j m) =
      D'.toDisjointUnion.j (g.toXHomeomorph.toDiffeomorph m)) :
    ((H.actIso f).hom ⊗ₘ (H.actIso g).hom) ≫ (H.joinIso D').hom =
      (H.joinIso D).hom ≫ (H.actIso h).hom := by
  rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq]
  exact (congrArg ModuleCat.ofHom (H.tensorIso_natural D D' f g h hi hj)).symm

/-- The last factor of a composite respects the Lagrangian subspaces when the composite and the
first factor do. -/
theorem _root_.DefectTQFT.ExtendedXSurface.Iso.map_lagrangian_of_comp (a : M.Iso N) (c : M.Iso L)
    (e : N.toXManifold.XHomeomorph L.toXManifold) (h : ∀ m, c.toXHomeomorph.toDiffeomorph m =
      e.toDiffeomorph (a.toXHomeomorph.toDiffeomorph m)) :
    L.lagrangian.map (singularCohomologyB.map ℝ ℝ 1
      ⟨e.toDiffeomorph, e.toDiffeomorph.continuous⟩) = N.lagrangian := by
  refine Eq.trans (congrArg (fun f => L.lagrangian.map (singularCohomologyB.map ℝ ℝ 1 f))
    (ContinuousMap.ext fun m => ?_)) (isoTrans (isoSymm a) c).map_lagrangian
  exact ((h _).trans (congrArg e.toDiffeomorph
    (a.toXHomeomorph.toDiffeomorph.apply_symm_apply m))).symm

/-- Equivalent weighted X-cobordisms have the same morphism. -/
theorem endMap_eq (hX : IsEilenbergMacLaneOneB G X) {W W' : WeightedXCobordism X x}
    {a : M.Iso W.base₀} {b : N.Iso W.base₁} {a' : M.Iso W'.base₀} {b' : N.Iso W'.base₁}
    (h : (GCobordism.ofX W.toXCobordism a.toXHomeomorph.toHomotopy
      b.toXHomeomorph.toHomotopy).IsEquivalent (.ofX W'.toXCobordism
        a'.toXHomeomorph.toHomotopy b'.toXHomeomorph.toHomotopy)) (hw : W.weight = W'.weight) :
    H.endMap W a b = H.endMap W' a' b' := by
  obtain ⟨g, h₀, h₁, e₀, e₁, F, hg, he₀, he₁, ha, hb⟩ := h.exists_xHomeomorph hX
  let W₂ : WeightedXCobordism X x := .mk (.mk W.toXCobordism.toCobordism g h₀ h₁)
    W.lagrangian₀ W.isLagrangian₀ W.lagrangian₁ W.isLagrangian₁ W.weight
  let i₀ : W.base₀.Iso W₂.base₀ := ⟨e₀, (congrArg (fun f => W.lagrangian₀.map
    (singularCohomologyB.map ℝ ℝ 1 f)) (ContinuousMap.ext he₀)).trans
      (isoRefl W.base₀).map_lagrangian⟩
  let i₁ : W.base₁.Iso W₂.base₁ := ⟨e₁, (congrArg (fun f => W.lagrangian₁.map
    (singularCohomologyB.map ℝ ℝ 1 f)) (ContinuousMap.ext he₁)).trans
      (isoRefl W.base₁).map_lagrangian⟩
  let j₀ : W.base₀.Iso W'.base₀ := ⟨e₀.trans F.base₀, a.map_lagrangian_of_comp a' _ ha⟩
  let j₁ : W.base₁.Iso W'.base₁ := ⟨e₁.trans F.base₁, b.map_lagrangian_of_comp b' _ hb⟩
  let F' : W₂.Iso W' := ⟨F, i₀.map_lagrangian_of_comp j₀ _ fun _ => rfl,
    i₁.map_lagrangian_of_comp j₁ _ fun _ => rfl, hw⟩
  have h : (H.actIso i₀).hom ≫ H.op W₂ = H.op W ≫ (H.actIso i₁).hom :=
    congrArg ModuleCat.ofHom (H.τ_homotopy W _ _ _ hg i₀ i₁ he₀ he₁)
  have h' : (H.actIso F'.base₀).hom ≫ H.op W' = H.op W₂ ≫ (H.actIso F'.base₁).hom :=
    congrArg ModuleCat.ofHom (H.τ_natural F')
  rw [endMap, endMap, H.actIso_trans (f := a) (g := j₀) ha,
    H.actIso_trans (f := i₀) (g := F'.base₀) (h := j₀) fun _ => rfl,
    H.actIso_trans (f := b) (g := j₁) hb,
    H.actIso_trans (f := i₁) (g := F'.base₁) (h := j₁) fun _ => rfl]
  simp only [Iso.trans_hom, Iso.trans_inv, Category.assoc, reassoc_of% h', reassoc_of% h,
    Iso.hom_inv_id_assoc]

variable {E : PointedEilenbergMacLaneOne G X x}

/-- The morphism that a theory gives to a weighted `G`-cobordism. -/
def map (p : (of M : WeightedGCob E) ⟶ of N) : H.space M ⟶ H.space N :=
  H.endMap (exists_ofEnds p).choose (exists_ofEnds p).choose_spec.choose
    (exists_ofEnds p).choose_spec.choose_spec.choose

/-- The morphism of a weighted `G`-cobordism does not depend on its representative. -/
theorem map_eq {p : (of M : WeightedGCob E) ⟶ of N} {W : WeightedXCobordism X x}
    {a : M.Iso W.base₀} {b : N.Iso W.base₁}
    (h : p ≫ (ofIso b).hom = (ofIso a).hom ≫ ofCobordism W) : H.map p = H.endMap W a b := by
  have e := (exists_ofEnds p).choose_spec.choose_spec.choose_spec.trans
    ((cancel_mono _).1 (h.trans (ofEnds_comp_ofIso W a b).symm))
  exact H.endMap_eq E.isEilenbergMacLaneOne (GCob.hom_eq_hom_iff.1 (congrArg Hom.cobordism e))
    (congrArg Hom.weight e)

/-- The morphism of a composite. -/
theorem map_comp (p : (of M : WeightedGCob E) ⟶ of N) (q : (of N : WeightedGCob E) ⟶ of L) :
    H.map (p ≫ q) = H.map p ≫ H.map q := by
  obtain ⟨W₀, a, b, rfl⟩ := exists_ofEnds p
  obtain ⟨W₁, b', c, rfl⟩ := exists_ofEnds q
  let f := isoTrans (isoSymm b) b'
  have hf (m) : b'.toXHomeomorph.toDiffeomorph m =
      f.toXHomeomorph.toDiffeomorph (b.toXHomeomorph.toDiffeomorph m) :=
    congrArg b'.toXHomeomorph.toDiffeomorph (b.toXHomeomorph.toDiffeomorph.symm_apply_apply m).symm
  obtain ⟨W, g, e₀, e₁, h₀, h₁, hW⟩ := exists_weightedGluing W₀ W₁ f
  have h := ofIso_comp_gluing (E := E) h₀ h₁ hW
  have h' : (H.actIso e₀).hom ≫ H.op W =
      H.op W₀ ≫ (H.actIso f).hom ≫ H.op W₁ ≫ (H.actIso e₁).hom :=
    congrArg ModuleCat.ofHom (H.τ_gluing f g e₀ e₁ h₀ h₁ hW)
  rw [H.map_eq (ofEnds_comp_ofIso W₀ a b), H.map_eq (ofEnds_comp_ofIso W₁ b' c),
    H.map_eq (a := isoTrans a e₀) (b := isoTrans c e₁)]
  · rw [endMap, endMap, endMap, H.actIso_trans (f := a) (g := e₀) fun _ => rfl,
      H.actIso_trans (f := c) (g := e₁) fun _ => rfl, H.actIso_trans hf]
    simp only [Iso.trans_hom, Iso.trans_inv, Category.assoc, reassoc_of% h', Iso.hom_inv_id_assoc,
      Iso.inv_hom_id_assoc]
  · rw [ofIso_trans (f := a) (g := e₀) fun _ => rfl, ofIso_trans (f := c) (g := e₁) fun _ => rfl,
      Category.assoc, Category.assoc, h, ← reassoc_of% ofEnds_comp_ofIso W₀ a b,
      reassoc_of% ofEnds_comp_ofIso W₁ b' c, ofIso_trans hf, Category.assoc]

/-- The morphism of an isomorphism of extended X-surfaces. -/
theorem map_ofIso (f : M.Iso N) : H.map (ofIso (E := E) f).hom = (H.actIso f).hom := by
  let i₀ : N.Iso (cylW N 0).base₀ := isoRefl N
  let i₁ : N.Iso (cylW N 0).base₁ := isoRefl N
  have h := ofIso_comp_cylinder (E := E) (W := cylW N 0) N.toXManifold.cylinderData (e₀ := i₀)
    (e₁ := i₁) rfl rfl rfl
  have h' : (H.actIso i₀).hom ≫ H.op (cylW N 0) = (H.actIso i₁).hom :=
    congrArg ModuleCat.ofHom (H.τ_cylinder N.toXManifold.cylinderData i₀ i₁ rfl rfl rfl)
  rw [H.map_eq (W := cylW N 0) (a := isoTrans f i₀) (b := i₁), endMap,
    H.actIso_trans (f := f) (g := i₀) (h := isoTrans f i₀) fun _ => rfl, Iso.trans_hom,
    Category.assoc, reassoc_of% h', Iso.hom_inv_id, Category.comp_id]
  rw [ofIso_trans (f := f) (g := i₀) (h := isoTrans f i₀) fun _ => rfl, Category.assoc, h]

/-- The morphism of an identity. -/
theorem map_id : H.map (𝟙 (of M : WeightedGCob E)) = 𝟙 (H.space M) := by
  rw [← ofIso_refl, map_ofIso, actIso_refl, Iso.refl_hom]

/-- The morphism of a weighted X-cobordism. -/
theorem map_ofCobordism (W : WeightedXCobordism X x) :
    H.map (ofCobordism W : _ ⟶ of (E := E) _) = H.op W := by
  rw [H.map_eq (a := isoRefl _) (b := isoRefl _), endMap]
  · simp [actIso_refl]
  · simp [ofIso_refl]

/-- The morphism of a disjoint union. -/
theorem tensor_map (D : M.DisjointUnion N L) (D' : M'.DisjointUnion N' L')
    (p : (of M : WeightedGCob E) ⟶ of M') (q : (of N : WeightedGCob E) ⟶ of N') :
    (H.map p ⊗ₘ H.map q) ≫ (H.joinIso D').hom =
      (H.joinIso D).hom ≫ H.map ((join D).inv ≫ (p ⊗ₘ q) ≫ (join D').hom) := by
  obtain ⟨W, a, b, rfl⟩ := exists_ofEnds p
  obtain ⟨V, c, d, rfl⟩ := exists_ofEnds q
  obtain ⟨e, hi, hj⟩ := exists_iso_of_unions D (sumW₀ W V) a c
  obtain ⟨e', hi', hj'⟩ := exists_iso_of_unions D' (sumW₁ W V) b d
  have h := join_natural (E := E) D (sumW₀ W V) a c e hi hj
  have h' := join_natural (E := E) D' (sumW₁ W V) b d e' hi' hj'
  have k := tensor_ofCobordism (E := E) (sumCobordismUnion W.toXCobordism V.toXCobordism)
    (sumW₀ W V) (sumW₁ W V) rfl rfl rfl
  have l := H.joinIso_natural D (sumW₀ W V) a c e hi hj
  have l' := H.joinIso_natural D' (sumW₁ W V) b d e' hi' hj'
  have m : (H.op W ⊗ₘ H.op V) ≫ (H.joinIso (sumW₁ W V)).hom =
      (H.joinIso (sumW₀ W V)).hom ≫ H.op (sumW W V) := by
    rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq]
    exact (congrArg ModuleCat.ofHom (H.τ_disjointUnion (sumCobordismUnion W.toXCobordism
      V.toXCobordism) (sumW₀ W V) (sumW₁ W V) rfl rfl rfl)).symm
  rw [H.map_eq (ofEnds_comp_ofIso W a b), H.map_eq (ofEnds_comp_ofIso V c d),
    H.map_eq (W := sumW W V) (a := e) (b := e')]
  · rw [← cancel_mono (H.actIso e').hom, Category.assoc, Category.assoc, endMap_comp, ← l',
      tensorHom_comp_tensorHom_assoc, endMap_comp, endMap_comp, ← tensorHom_comp_tensorHom_assoc, m,
      reassoc_of% l]
  · rw [Category.assoc, Category.assoc, ← h', tensorHom_comp_tensorHom_assoc, ofEnds_comp_ofIso,
      ofEnds_comp_ofIso, ← tensorHom_comp_tensorHom_assoc, k, reassoc_of% h, Iso.inv_hom_id_assoc]

end DefectTQFT.ExtendedHQFT

end
