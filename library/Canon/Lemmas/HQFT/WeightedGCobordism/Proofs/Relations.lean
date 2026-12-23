/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.HQFT.Extended.Surfaces
import Canon.Lemmas.HQFT.GCobordism.Proofs.Theory
import Canon.Lemmas.HQFT.GCobordism.Proofs.Value
import Canon.Lemmas.HQFT.WeightedGCobordism.Proofs.Monoidal

/-!
# The axioms with gluing anomaly in the category of weighted `G`-cobordisms

The morphisms of weighted X-cobordisms and of isomorphisms of extended X-surfaces satisfy the
relations that the axioms of a theory with gluing anomaly prescribe.

## Main definitions and results

* `HQFT.WeightedGCob.of M`, `HQFT.WeightedGCob.ofIso f`, `HQFT.WeightedGCob.ofCobordism W`: extended
  X-surfaces, their isomorphisms and weighted X-cobordisms in the category.
* `HQFT.WeightedGCob.ofEnds W a b`: a weighted X-cobordism with identifications of its ends.
* `HQFT.WeightedGCob.join D`: the identification of a disjoint union with the tensor product.
* `HQFT.WeightedGCob.ofIso_comp_ofCobordism`, `HQFT.WeightedGCob.ofIso_comp_gluing`,
  `HQFT.WeightedGCob.ofIso_comp_cylinder`, `HQFT.WeightedGCob.ofIso_comp_homotopy`,
  `HQFT.WeightedGCob.tensor_ofCobordism`: the relations between cobordisms.
* `HQFT.WeightedGCob.join_natural`, `HQFT.WeightedGCob.join_swap`, `HQFT.WeightedGCob.join_join`,
  `HQFT.WeightedGCob.join_unit_right`, `HQFT.WeightedGCob.join_unit_left`: those between disjoint
  unions.
-/

open CategoryTheory MonoidalCategory Published2 AlgebraicTopology DefectTQFT ShortProofs.SurgeryHQFT

universe v w

noncomputable section

namespace HQFT.WeightedGCob

variable {X : Type v} [TopologicalSpace X] {x : X} {G : Type w} [Group G]
  {E : PointedEilenbergMacLaneOne G X x}

/-- An extended X-surface as an object of the category. -/
def of (M : ExtendedXSurface X x) : WeightedGCob E :=
  ⟨M.toXManifold.toHomotopy, M.lagrangian, M.isLagrangian⟩

/-- The morphism of a weighted X-cobordism between its ends. -/
def ofCobordism (W : WeightedXCobordism X x) : (of W.base₀ : WeightedGCob E) ⟶ of W.base₁ :=
  ⟨GCob.ofXCobordism W.toXCobordism, W.weight⟩

variable {M N L M' N' L' P MN NP : ExtendedXSurface X x}

/-- Isomorphisms of extended X-surfaces respect the Lagrangian subspaces. -/
theorem respects_iso (f : M.Iso N) : Respects (of M : WeightedGCob E) (of N)
    f.toXHomeomorph.toHomotopy := by
  refine (congrArg (Submodule.comap _) (f.map_lagrangian.symm.trans
    (map_diffeomorph_eq_comap f.toXHomeomorph.toDiffeomorph N.lagrangian))).trans ?_
  exact comap_comap_eq f.toXHomeomorph.toDiffeomorph.apply_symm_apply N.lagrangian

/-- The isomorphism of an isomorphism of extended X-surfaces. -/
def ofIso (f : M.Iso N) : (of M : WeightedGCob E) ≅ of N :=
  isoMk _ (respects_iso f)

/-- Isomorphisms of extended X-surfaces are strict. -/
theorem isStrict_ofIso (f : M.Iso N) : IsStrict (ofIso (E := E) f).hom :=
  (respects_iso f).isStrict

/-- The composite of two isomorphisms of extended X-surfaces. -/
theorem ofIso_trans {f : M.Iso N} {g : N.Iso L} {h : M.Iso L}
    (e : ∀ m, h.toXHomeomorph.toDiffeomorph m =
      g.toXHomeomorph.toDiffeomorph (f.toXHomeomorph.toDiffeomorph m)) :
    (ofIso (E := E) h).hom = (ofIso f).hom ≫ (ofIso g).hom :=
  (isStrict_ofIso h).ext ((isStrict_ofIso f).comp (isStrict_ofIso g))
    ((congrArg GCob.cyl (HomotopyXManifold.XHomeomorph.ext_apply e)).trans
      (GCob.cyl_comp_cyl _ _).symm)

/-- The isomorphism of an identity. -/
theorem ofIso_refl (M : ExtendedXSurface X x) :
    (ofIso (E := E) (isoRefl M)).hom = 𝟙 (of M) := by
  rw [← cancel_epi (ofIso (isoRefl M)).hom, Category.comp_id]
  exact (ofIso_trans fun _ => rfl).symm

/-- Isotopic isomorphisms give the same morphism. -/
theorem ofIso_eq_of_isotopic {f g : M.Iso N} (h : f.toXHomeomorph.Isotopic g.toXHomeomorph) :
    (ofIso (E := E) f).hom = (ofIso g).hom :=
  Hom.ext (GCob.cyl_eq_of_isotopic h) rfl

/-- A weighted X-cobordism with identifications of its ends as a weighted `G`-cobordism. -/
def ofEnds (W : WeightedXCobordism X x) (a : M.Iso W.base₀)
    (b : N.Iso W.base₁) : (of M : WeightedGCob E) ⟶ of N :=
  ⟨GCob.hom (.ofX W.toXCobordism a.toXHomeomorph.toHomotopy b.toXHomeomorph.toHomotopy), W.weight⟩

/-- Every weighted `G`-cobordism is one with identifications of its ends. -/
theorem exists_ofEnds (p : (of M : WeightedGCob E) ⟶ of N) :
    ∃ (W : WeightedXCobordism X x) (a : M.Iso W.base₀) (b : N.Iso W.base₁), ofEnds W a b = p := by
  obtain ⟨W, a, b, h⟩ := exists_hom_ofX (M := M.toXManifold) (N := N.toXManifold)
    (Hom.cobordism p)
  exact ⟨⟨W, _, isLagrangianB_comap_xHomeomorph a M.isLagrangian, _,
    isLagrangianB_comap_xHomeomorph b N.isLagrangian, Hom.weight p⟩, ⟨a,
      Submodule.map_comap_eq_of_surjective (surjective_map_diffeomorph a.toDiffeomorph) _⟩, ⟨b,
        Submodule.map_comap_eq_of_surjective (surjective_map_diffeomorph b.toDiffeomorph) _⟩,
          Hom.ext h rfl⟩

/-- A weighted X-cobordism with identifications of its ends as a composite. -/
theorem ofEnds_comp_ofIso (W : WeightedXCobordism X x) (a : M.Iso W.base₀) (b : N.Iso W.base₁) :
    ofEnds W a b ≫ (ofIso b).hom = (ofIso a).hom ≫ (ofCobordism W : _ ⟶ of (E := E) _) := by
  refine (isStrict_ofIso b).comp_eq_comp (isStrict_ofIso a) ?_ rfl
  refine (GCob.hom_comp_cyl _ _ _).trans (Eq.trans ?_ (GCob.cyl_comp_hom _ _ _).symm)
  exact congrArg (fun c => GCob.hom (.ofX W.toXCobordism a.toXHomeomorph.toHomotopy c))
    (HomotopyXManifold.XHomeomorph.ext_apply fun m =>
      b.toXHomeomorph.toDiffeomorph.apply_symm_apply m)

section Cobordism

variable {W W₀ W₁ W' : WeightedXCobordism X x}

/-- Isomorphisms of weighted X-cobordisms are natural. -/
theorem ofIso_comp_ofCobordism (F : W.Iso W') :
    (ofIso (E := E) F.base₀).hom ≫ ofCobordism W' = ofCobordism W ≫ (ofIso F.base₁).hom :=
  ((isStrict_ofIso F.base₁).comp_eq_comp (isStrict_ofIso F.base₀)
    (GCob.cyl_comp_ofXCobordism F.toXHomeomorph).symm F.weight_eq).symm

/-- Cylinders of weight zero are mapping cylinders. -/
theorem ofIso_comp_cylinder (C : M.toXManifold.Cylinder W.toXCobordism) {e₀ : M.Iso W.base₀}
    {e₁ : M.Iso W.base₁} (h₀ : e₀.toXHomeomorph = C.base₀) (h₁ : e₁.toXHomeomorph = C.base₁)
    (hw : W.weight = 0) : (ofIso (E := E) e₀).hom ≫ ofCobordism W = (ofIso e₁).hom := by
  refine Hom.ext (Eq.trans ?_ ((GCob.cyl_comp_cylinder C).trans ?_))
    (((isStrict_ofIso e₀).weight_comp _).trans hw)
  · exact congrArg (fun e => GCob.cyl (XManifold.XHomeomorph.toHomotopy e) ≫ _) h₀
  · exact congrArg (fun e => GCob.cyl (XManifold.XHomeomorph.toHomotopy e)) h₁.symm

open scoped Manifold in
/-- Homotopies relative to the boundary do not matter. -/
theorem ofIso_comp_homotopy {g : C(W.toXCobordism.W, X)}
    {h₀ : ∀ p ∈ W.toXCobordism.base₀.basepoints, g (W.toXCobordism.incl₀ p) = x}
    {h₁ : ∀ p ∈ W.toXCobordism.base₁.basepoints, g (W.toXCobordism.incl₁ p) = x}
    (hg : W.toXCobordism.charMap.HomotopicRel g ((𝓡∂ (2 + 1)).boundary W.toXCobordism.W))
    {e₀ : W.base₀.Iso (WeightedXCobordism.mk (XCobordism.mk W.toXCobordism.toCobordism g h₀ h₁)
      W.lagrangian₀ W.isLagrangian₀ W.lagrangian₁ W.isLagrangian₁ W.weight).base₀}
    {e₁ : W.base₁.Iso (WeightedXCobordism.mk (XCobordism.mk W.toXCobordism.toCobordism g h₀ h₁)
      W.lagrangian₀ W.isLagrangian₀ W.lagrangian₁ W.isLagrangian₁ W.weight).base₁}
    (he₀ : ∀ m, e₀.toXHomeomorph.toDiffeomorph m = m)
    (he₁ : ∀ m, e₁.toXHomeomorph.toDiffeomorph m = m) :
    (ofIso (E := E) e₀).hom ≫ ofCobordism (WeightedXCobordism.mk
        (XCobordism.mk W.toXCobordism.toCobordism g h₀ h₁)
        W.lagrangian₀ W.isLagrangian₀ W.lagrangian₁ W.isLagrangian₁ W.weight) =
      ofCobordism W ≫ (ofIso e₁).hom :=
  ((isStrict_ofIso e₁).comp_eq_comp (isStrict_ofIso e₀)
    (GCob.cyl_comp_homotopy hg he₀ he₁).symm rfl).symm

/-- The class of bordisms under an isomorphism followed by a weighted X-cobordism. -/
theorem toSurface_ofIso_comp_ofCobordism (f : M.Iso W.base₀) :
    Hom.toSurface ((ofIso (E := E) f).hom ≫ ofCobordism W) =
      ⟨BordismB.Hom.mk (GCobordism.ofX W.toXCobordism f.toXHomeomorph.toHomotopy
        (.refl _)).bordism, W.weight⟩ :=
  ExtendedSurface.Hom.ext (congrArg (GCob.forget E).map (GCob.cyl_comp_hom _ _ _))
    ((isStrict_ofIso f).weight_comp _)

/-- The subspace carried forwards through an X-cobordism. -/
theorem pushLagrangian_bordism (W : WeightedXCobordism X x) :
    (GCobordism.ofX W.toXCobordism (.refl _) (.refl _)).bordism.pushLagrangian W.lagrangian₀ =
      W.pushLagrangian :=
  congrArg₂ (fun (i : C(W.toXCobordism.xBase₀.M, W.toXCobordism.W))
      (j : C(W.toXCobordism.xBase₁.M, W.toXCobordism.W)) =>
    (W.lagrangian₀.comap (singularCohomologyB.map ℝ ℝ 1 i)).map (singularCohomologyB.map ℝ ℝ 1 j))
      (ContinuousMap.ext (GCobordism.bordism_inCollar _))
        (ContinuousMap.ext (GCobordism.bordism_outCollar _))

/-- The subspace carried back through an X-cobordism with an isomorphism at the source. -/
theorem pullLagrangian_bordism (f : M.Iso W.base₀) :
    (GCobordism.ofX W.toXCobordism f.toXHomeomorph.toHomotopy (.refl _)).bordism.pullLagrangian
        W.lagrangian₁ =
      W.pullLagrangian.map (singularCohomologyB.map ℝ ℝ 1
        ⟨f.toXHomeomorph.toDiffeomorph, f.toXHomeomorph.toDiffeomorph.continuous⟩) := by
  let B := GCobordism.ofX W.toXCobordism f.toXHomeomorph.toHomotopy (.refl _)
  have hi : B.bordism.inEnd = (⟨W.toXCobordism.incl₀,
      W.toXCobordism.isClosedEmbedding₀.continuous⟩ : C(W.toXCobordism.xBase₀.M,
        W.toXCobordism.W)).comp ⟨f.toXHomeomorph.toDiffeomorph,
          f.toXHomeomorph.toDiffeomorph.continuous⟩ :=
    ContinuousMap.ext B.bordism_inCollar
  have hj : B.bordism.outEnd = ⟨W.toXCobordism.incl₁,
      W.toXCobordism.isClosedEmbedding₁.continuous⟩ := ContinuousMap.ext B.bordism_outCollar
  change (W.lagrangian₁.comap (singularCohomologyB.map ℝ ℝ 1 B.bordism.outEnd)).map
    (singularCohomologyB.map ℝ ℝ 1 B.bordism.inEnd) = _
  rw [hi, hj]
  exact (congrArg (Submodule.map · _) (singularCohomologyB.map_comp ℝ ℝ 1 _ _)).trans
    (Submodule.map_comp _ _ _)

/-- **Gluings are composites**, with the corrected weight. -/
theorem ofIso_comp_gluing {f : W₀.base₁.Iso W₁.base₀}
    {g : XCobordism.Gluing W₀.toXCobordism W₁.toXCobordism W.toXCobordism f.toXHomeomorph}
    {e₀ : W₀.base₀.Iso W.base₀} {e₁ : W₁.base₁.Iso W.base₁} (h₀ : e₀.toXHomeomorph = g.base₀)
    (h₁ : e₁.toXHomeomorph = g.base₁) (h : WeightedXCobordism.IsGluing W₀ W₁ W f g) :
    (ofIso (E := E) e₀).hom ≫ ofCobordism W =
      ofCobordism W₀ ≫ (ofIso f).hom ≫ ofCobordism W₁ ≫ (ofIso e₁).hom := by
  obtain ⟨-, -, β, hβ, hw⟩ := h
  have hw' : Hom.weight (ofCobordism (E := E) W₀ ≫ (ofIso f).hom ≫ ofCobordism W₁) = W.weight := by
    refine (congrArg ExtendedSurface.Hom.weight (congrArg (ExtendedSurface.Hom.comp
      (Hom.toSurface (ofCobordism (E := E) W₀))) (toSurface_ofIso_comp_ofCobordism f))).trans ?_
    refine Eq.trans (congrArg (W₀.weight + W₁.weight - ·) ?_) hw.symm
    exact (congrArg (LinearMap.BilinForm.maslovIndexB · _ _ _)
      ((of W₀.base₁ : WeightedGCob E).surface.isIntersectionForm_intersectionForm.eq hβ)).trans
        (congrArg₂ (β.maslovIndexB · W₀.lagrangian₁ ·) (pushLagrangian_bordism W₀)
          (pullLagrangian_bordism f))
  refine Hom.ext (Eq.trans ?_ ((GCob.cyl_comp_gluing f.toXHomeomorph g).trans ?_))
    (((isStrict_ofIso e₀).weight_comp _).trans (hw'.symm.trans (Eq.trans
      ((isStrict_ofIso e₁).weight_comp' _).symm (congrArg Hom.weight (by simp)))))
  · exact congrArg (fun e => GCob.cyl (XManifold.XHomeomorph.toHomotopy e) ≫ _) h₀
  · exact congrArg (fun e => _ ≫ _ ≫ _ ≫ GCob.cyl (XManifold.XHomeomorph.toHomotopy e)) h₁.symm

end Cobordism

/-- The identification of a disjoint union respects the Lagrangian subspaces. -/
theorem respects_ofSum (D : M.DisjointUnion N L) :
    Respects ((of M : WeightedGCob E).sum (of N)) (of L) D.toDisjointUnion.ofSum :=
  (Submodule.comap_inf _ _ _).trans ((congrArg₂ (· ⊓ ·) (comap_comap_map _ _ _ (fun _ => rfl) _)
    (comap_comap_map _ _ _ (fun _ => rfl) _)).trans D.lagrangian_eq.symm)

/-- The identification of a disjoint union with the tensor product. -/
def join (D : M.DisjointUnion N L) : (of M : WeightedGCob E) ⊗ of N ≅ of L :=
  isoMk _ (respects_ofSum D)

/-- The identification of a disjoint union is strict. -/
theorem isStrict_join (D : M.DisjointUnion N L) : IsStrict (join (E := E) D).hom :=
  (respects_ofSum D).isStrict

/-- Isomorphisms of empty surfaces respect the Lagrangian subspaces. -/
theorem respects_empty (hM : IsEmpty M.toXManifold.M) : Respects (empty E) (of M)
    (.ofIsEmpty (inferInstanceAs (IsEmpty (HomotopyXManifold.empty X x 2).M)) hM) := by
  have : IsEmpty (of M : WeightedGCob E).toHomotopy.M := hM
  have := subsingleton_singularCohomology_of_subsingleton ℝ (of M : WeightedGCob E).toHomotopy.M ℝ
    one_ne_zero
  exact Subsingleton.elim _ _

/-- The identification of an empty X-surface with the unit. -/
def unitIso (M : ExtendedXSurface X x) (hM : IsEmpty M.toXManifold.M) :
    𝟙_ (WeightedGCob E) ≅ of M :=
  isoMk (M := empty E) _ (respects_empty hM)

/-- The identification of an empty X-surface with the unit is strict. -/
theorem isStrict_unitIso (hM : IsEmpty M.toXManifold.M) : IsStrict (unitIso (E := E) M hM).hom :=
  (respects_empty hM).isStrict

/-- The identification of a disjoint union is natural. -/
theorem join_natural (D : M.DisjointUnion N L) (D' : M'.DisjointUnion N' L') (f : M.Iso M')
    (g : N.Iso N') (h : L.Iso L') (hi : ∀ m, h.toXHomeomorph.toDiffeomorph (D.toDisjointUnion.i m) =
      D'.toDisjointUnion.i (f.toXHomeomorph.toDiffeomorph m))
    (hj : ∀ m, h.toXHomeomorph.toDiffeomorph (D.toDisjointUnion.j m) =
      D'.toDisjointUnion.j (g.toXHomeomorph.toDiffeomorph m)) :
    ((ofIso f).hom ⊗ₘ (ofIso g).hom) ≫ (join D').hom = (join (E := E) D).hom ≫ (ofIso h).hom :=
  (((isStrict_ofIso f).union (isStrict_ofIso g)).comp (isStrict_join D')).ext
    ((isStrict_join D).comp (isStrict_ofIso h))
      (GCob.join_natural D.toDisjointUnion D'.toDisjointUnion _ _ _ hi hj)

/-- The identification of a disjoint union is symmetric. -/
theorem join_swap (D : M.DisjointUnion N L) (D' : N.DisjointUnion M L)
    (hi : ∀ m, D'.toDisjointUnion.i m = D.toDisjointUnion.j m)
    (hj : ∀ m, D'.toDisjointUnion.j m = D.toDisjointUnion.i m) :
    (β_ _ _).hom ≫ (join D').hom = (join (E := E) D).hom :=
  ((respects_sumComm _ _).isStrict.comp (isStrict_join D')).ext (isStrict_join D)
    (GCob.join_swap D.toDisjointUnion D'.toDisjointUnion hi hj)

/-- The identification of a disjoint union is associative. -/
theorem join_join (D₁ : M.DisjointUnion N MN) (D₂ : MN.DisjointUnion P L)
    (E₁ : N.DisjointUnion P NP) (E₂ : M.DisjointUnion NP L)
    (h₁ : ∀ m, D₂.toDisjointUnion.i (D₁.toDisjointUnion.i m) = E₂.toDisjointUnion.i m)
    (h₂ : ∀ m, D₂.toDisjointUnion.i (D₁.toDisjointUnion.j m) =
      E₂.toDisjointUnion.j (E₁.toDisjointUnion.i m))
    (h₃ : ∀ m, D₂.toDisjointUnion.j m = E₂.toDisjointUnion.j (E₁.toDisjointUnion.j m)) :
    (join D₁).hom ▷ of P ≫ (join D₂).hom =
      (α_ _ _ _).hom ≫ of M ◁ (join E₁).hom ≫ (join (E := E) E₂).hom :=
  (((isStrict_join D₁).union (isStrict_id _)).comp (isStrict_join D₂)).ext
    ((respects_sumAssoc _ _ _).isStrict.comp (((isStrict_id _).union (isStrict_join E₁)).comp
      (isStrict_join E₂))) (GCob.join_join D₁.toDisjointUnion D₂.toDisjointUnion
        E₁.toDisjointUnion E₂.toDisjointUnion h₁ h₂ h₃)

/-- The identification of a disjoint union with an empty second piece. -/
theorem join_unit_right (D : M.DisjointUnion N L) (hN : IsEmpty N.toXManifold.M) (e : M.Iso L)
    (he : ∀ m, e.toXHomeomorph.toDiffeomorph m = D.toDisjointUnion.i m) :
    of M ◁ (unitIso N hN).hom ≫ (join D).hom =
      (ρ_ (of M : WeightedGCob E)).hom ≫ (ofIso e).hom :=
  (((isStrict_id _).union (isStrict_unitIso hN)).comp (isStrict_join D)).ext
    ((respects_sumEmpty _).isStrict.comp (isStrict_ofIso e))
      (GCob.join_unit_right D.toDisjointUnion hN e.toXHomeomorph he)

/-- The identification of a disjoint union with an empty first piece. -/
theorem join_unit_left (D : M.DisjointUnion N L) (hM : IsEmpty M.toXManifold.M) (e : N.Iso L)
    (he : ∀ m, e.toXHomeomorph.toDiffeomorph m = D.toDisjointUnion.j m) :
    (unitIso M hM).hom ▷ of N ≫ (join D).hom =
      (λ_ (of N : WeightedGCob E)).hom ≫ (ofIso e).hom :=
  (((isStrict_unitIso hM).union (isStrict_id _)).comp (isStrict_join D)).ext
    ((respects_emptySum _).isStrict.comp (isStrict_ofIso e))
      (GCob.join_unit_left D.toDisjointUnion hM e.toXHomeomorph he)

/-- Disjoint unions are tensor products. -/
theorem tensor_ofCobordism {W₀ W₁ W : WeightedXCobordism X x}
    (D : W₀.toXCobordism.DisjointUnion W₁.toXCobordism W.toXCobordism)
    (D₀ : W₀.base₀.DisjointUnion W₁.base₀ W.base₀) (D₁ : W₀.base₁.DisjointUnion W₁.base₁ W.base₁)
    (h₀ : D₀.toDisjointUnion = D.base₀) (h₁ : D₁.toDisjointUnion = D.base₁)
    (hw : W.weight = W₀.weight + W₁.weight) :
    (ofCobordism W₀ ⊗ₘ ofCobordism W₁) ≫ (join D₁).hom =
      (join (E := E) D₀).hom ≫ ofCobordism W := by
  refine (isStrict_join D₁).comp_eq_comp (isStrict_join D₀) ?_ hw.symm
  obtain ⟨D₀, _⟩ := D₀
  obtain ⟨D₁, _⟩ := D₁
  obtain rfl : D₀ = D.base₀ := h₀
  obtain rfl : D₁ = D.base₁ := h₁
  exact GCob.tensor_ofXCobordism D

end HQFT.WeightedGCob

end
