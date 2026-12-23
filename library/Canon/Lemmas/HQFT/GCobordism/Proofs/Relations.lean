/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.AsphericalCylinder
import Canon.Lemmas.HQFT.GCobordism.Proofs.Monoidal
import Canon.Lemmas.HQFT.StateSum.Cylinder.Compare

/-!
# Turaev's axioms in the category of `G`-cobordisms

The morphisms of X-cobordisms and the mapping cylinders of X-homeomorphisms satisfy the relations
that the axioms of a homotopy quantum field theory prescribe.

## Main definitions and results

* `HQFT.GCob.ofXCobordism W`: the morphism of an X-cobordism between its ends.
* `HQFT.GCob.join D`: the identification of a disjoint union of X-surfaces with the tensor product.
* `HQFT.GCob.cyl_comp_ofXCobordism`, `HQFT.GCob.cyl_comp_gluing`, `HQFT.GCob.cyl_comp_cylinder`,
  `HQFT.GCob.cyl_comp_homotopy`, `HQFT.GCob.tensor_ofXCobordism`: the relations between cobordisms.
* `HQFT.GCob.join_natural`, `HQFT.GCob.join_swap`, `HQFT.GCob.join_join`,
  `HQFT.GCob.join_unit_right`, `HQFT.GCob.join_unit_left`: those between disjoint unions.
-/

open Set CategoryTheory MonoidalCategory ComplementaryLemmas FieldTheoryResults.HQFTUnique

universe v w

noncomputable section

namespace HQFT

variable {X : Type v} [TopologicalSpace X] {x : X}

/-- The X-homeomorphism of the disjoint union of two X-manifolds with a manifold that is one. -/
def XManifold.DisjointUnion.toXHomeomorph {n : ℕ} {M N L : XManifold.{0} X x n}
    (D : M.DisjointUnion N L) : (DisjointSum.sum M N).XHomeomorph L where
  toDiffeomorph := IsLocalDiffeomorph.diffeomorphOfBijective
    (f := (Sum.elim D.i D.j : (DisjointSum.sum M N).M → L.M))
    (DisjointSum.isLocalDiffeomorph_sumElim D.isLocalDiffeomorph_i D.isLocalDiffeomorph_j)
    ⟨D.injective_i.sumElim D.injective_j fun a b h =>
      disjoint_left.1 (isCompl_iff.1 D.isCompl_range).1 ⟨a, rfl⟩ ⟨b, h.symm⟩, fun l => by
        obtain ⟨m, rfl⟩ | ⟨m, rfl⟩ :=
          (codisjoint_iff.1 (isCompl_iff.1 D.isCompl_range).2).ge (mem_univ l)
        exacts [⟨.inl m, rfl⟩, ⟨.inr m, rfl⟩]⟩
  isPreserving := isPreserving_sumElim
    (fun m => (DisjointSum.isLocalDiffeomorph_sumElim D.isLocalDiffeomorph_i
      D.isLocalDiffeomorph_j m).mdifferentiableAt (by decide)) D.isPreserving_i D.isPreserving_j
  image_basepoints := by
    change Sum.elim D.i D.j '' (Sum.inl '' M.basepoints ∪ Sum.inr '' N.basepoints) = _
    rw [image_union, image_image, image_image, D.basepoints]
    rfl
  charMap_comp := by
    rintro (m | m)
    exacts [D.charMap_i m, D.charMap_j m]

/-- The disjoint union of two X-manifolds is isomorphic to every manifold that is one. -/
def XManifold.DisjointUnion.ofSum {n : ℕ} {M N L : XManifold.{0} X x n} (D : M.DisjointUnion N L) :
    (M.toHomotopy.sum N.toHomotopy).XHomeomorph L.toHomotopy :=
  D.toXHomeomorph.toHomotopy

/-- Empty homotopy X-manifolds are isomorphic. -/
def HomotopyXManifold.XHomeomorph.ofIsEmpty {n : ℕ} {S T : HomotopyXManifold.{0} X x n}
    (hS : IsEmpty S.M) (hT : IsEmpty T.M) : S.XHomeomorph T where
  toDiffeomorph := ⟨.equivOfIsEmpty _ _, fun m => hS.elim m, fun m => hT.elim m⟩
  isPreserving m := hS.elim m
  image_basepoints := Set.ext fun m => hT.elim m
  charClass_comp := by
    obtain ⟨g, hg⟩ := Quotient.exists_rep S.charClass
    obtain ⟨g', hg'⟩ := Quotient.exists_rep T.charClass
    rw [← hg, ← hg']
    exact congrArg BasedMap.HomotopyClass.mk (Subtype.ext (ContinuousMap.ext fun m => hS.elim m))

variable {G : Type w} [Group G] {E : PointedEilenbergMacLaneOne G X x}

namespace GCob

/-- The morphism of an X-cobordism between its ends. -/
def ofXCobordism (W : XCobordism.{0} X x 2) :
    (of W.xBase₀.toHomotopy : GCob E) ⟶ of W.xBase₁.toHomotopy :=
  hom (.ofX W (.refl _) (.refl _))

variable {W W₀ W₁ W' : XCobordism.{0} X x 2}

/-- X-homeomorphisms are natural. -/
theorem cyl_comp_ofXCobordism (F : W.XHomeomorph W') :
    (cyl F.base₀.toHomotopy : (of W.xBase₀.toHomotopy : GCob E) ⟶ _) ≫ ofXCobordism W' =
      ofXCobordism W ≫ cyl F.base₁.toHomotopy := by
  refine (cyl_comp_hom _ _ _).trans (Eq.trans ?_ (hom_comp_cyl _ _ _).symm)
  refine (hom_eq_hom_iff (E := E)).2 (.symm (GCobordism.isEquivalent_ofX_iff.2
    ⟨F.toDiffeomorph, F.isPreserving, ?_, F.incl₀_comp, fun m => ?_⟩))
  · convert ContinuousMap.HomotopicRel.refl _
    exact ContinuousMap.ext F.charMap_comp
  · exact (F.incl₁_comp _).trans (congrArg W'.incl₁ (F.base₁.toDiffeomorph.apply_symm_apply m))

/-- Gluings are composites. -/
theorem cyl_comp_gluing (f : W₀.xBase₁.XHomeomorph W₁.xBase₀) (D : XCobordism.Gluing W₀ W₁ W f) :
    (cyl D.base₀.toHomotopy : (of W₀.xBase₀.toHomotopy : GCob E) ⟶ _) ≫ ofXCobordism W =
      ofXCobordism W₀ ≫ cyl f.toHomotopy ≫ ofXCobordism W₁ ≫ cyl D.base₁.toHomotopy := by
  have h : (ofXCobordism W₀ : (of W₀.xBase₀.toHomotopy : GCob E) ⟶ _) ≫
      hom (.ofX W₁ f.toHomotopy (.refl _)) =
        hom (.ofX W D.base₀.toHomotopy D.base₁.toHomotopy) :=
    hom_comp_hom (GCobordism.isGluing_ofX D (fun _ => rfl) (fun _ => rfl) fun _ => rfl)
  have h' : (cyl f.toHomotopy : (of W₀.xBase₁.toHomotopy : GCob E) ⟶ _) ≫ ofXCobordism W₁ =
      hom (.ofX W₁ f.toHomotopy (.refl _)) := cyl_comp_hom _ _ _
  rw [← Category.assoc (cyl f.toHomotopy), h', ← Category.assoc, h]
  refine (cyl_comp_hom _ _ _).trans (Eq.trans ?_ (hom_comp_cyl _ _ _).symm)
  exact congrArg (fun b => hom (.ofX W D.base₀.toHomotopy b))
    (HomotopyXManifold.XHomeomorph.ext_apply fun m =>
      (D.base₁.toDiffeomorph.apply_symm_apply m).symm)

/-- Cylinders are mapping cylinders. -/
theorem cyl_comp_cylinder {M : XManifold.{0} X x 2} (C : M.Cylinder W) :
    (cyl C.base₀.toHomotopy : (of M.toHomotopy : GCob E) ⟶ _) ≫ ofXCobordism W =
      cyl C.base₁.toHomotopy := by
  have h : (hom (.ofX M.cylinderCobordism (.refl _) C.base₁.toHomotopy.symm) :
      (of M.toHomotopy : GCob E) ⟶ of W.xBase₁.toHomotopy) = cyl C.base₁.toHomotopy :=
    hom_cylinder (M := M) fun m => C.base₁.toDiffeomorph.symm_apply_apply m
  refine (cyl_comp_hom _ _ _).trans (Eq.trans ?_ h)
  refine (hom_eq_hom_iff (E := E)).2 (.symm (GCobordism.isEquivalent_ofX_iff.2
    ⟨C.diffeomorphOfStandard, C.isPreserving_diffeomorphOfStandard, ?_, C.zero, fun m => ?_⟩))
  · obtain ⟨H⟩ := (FurtherTheory.GraphHQFT.homotopicRel_boundary_of_cylinder
      E.isEilenbergMacLaneOne C).symm.comp_mapsTo (S := M.cylinderCobordism.basepoints)
      (f := ⟨C.diffeomorphOfStandard, C.diffeomorphOfStandard.continuous⟩) (by
        rw [← W.range_union]
        rintro _ (⟨p, -, rfl⟩ | ⟨p, -, rfl⟩)
        exacts [.inl ⟨_, (C.zero p).symm⟩, .inr ⟨_, (C.one p).symm⟩])
    exact ⟨H.cast (ContinuousMap.ext fun w => congrArg (fun p : M.M × Icc (0 : ℝ) 1 =>
      M.charMap p.1) (C.toDiffeomorph.symm_apply_apply (M.cylinderData.toDiffeomorph.symm w)))
        rfl⟩
  · exact (C.one _).trans (congrArg W.incl₁ (C.base₁.toDiffeomorph.apply_symm_apply m))

open scoped Manifold in
/-- Homotopies relative to the boundary do not matter. -/
theorem cyl_comp_homotopy {g : C(W.W, X)} {h₀ : ∀ p ∈ W.base₀.basepoints, g (W.incl₀ p) = x}
    {h₁ : ∀ p ∈ W.base₁.basepoints, g (W.incl₁ p) = x}
    (hg : W.charMap.HomotopicRel g ((𝓡∂ (2 + 1)).boundary W.W))
    {e₀ : W.xBase₀.XHomeomorph (XCobordism.mk W.toCobordism g h₀ h₁).xBase₀}
    {e₁ : W.xBase₁.XHomeomorph (XCobordism.mk W.toCobordism g h₀ h₁).xBase₁}
    (he₀ : ∀ m, e₀.toDiffeomorph m = m) (he₁ : ∀ m, e₁.toDiffeomorph m = m) :
    (cyl e₀.toHomotopy : (of W.xBase₀.toHomotopy : GCob E) ⟶ _) ≫
        ofXCobordism (XCobordism.mk W.toCobordism g h₀ h₁) =
      ofXCobordism W ≫ cyl e₁.toHomotopy := by
  refine (cyl_comp_hom _ _ _).trans (Eq.trans ?_ (hom_comp_cyl _ _ _).symm)
  exact hom_eq_hom_iff.2 (GCobordism.isEquivalent_of_homotopicRel hg.symm he₀
    fun m => (e₁.toDiffeomorph.toEquiv.symm_apply_eq.2 (he₁ m).symm).symm)

section Union

variable {M N L M' N' L' P MN NP : XManifold.{0} X x 2}

/-- The identification of a disjoint union with the tensor product. -/
def join (D : M.DisjointUnion N L) :
    (of M.toHomotopy : GCob E) ⊗ of N.toHomotopy ≅ of L.toHomotopy :=
  isoMk D.ofSum

/-- The identification of an empty X-surface with the unit. -/
def unitIso (M : XManifold.{0} X x 2) (hM : IsEmpty M.M) : 𝟙_ (GCob E) ≅ of M.toHomotopy :=
  isoMk (.ofIsEmpty (inferInstanceAs (IsEmpty (HomotopyXManifold.empty X x 2).M)) hM)

/-- The identification of a disjoint union is natural. -/
theorem join_natural (D : M.DisjointUnion N L) (D' : M'.DisjointUnion N' L')
    (f : M.XHomeomorph M') (g : N.XHomeomorph N') (h : L.XHomeomorph L')
    (hi : ∀ m, h.toDiffeomorph (D.i m) = D'.i (f.toDiffeomorph m))
    (hj : ∀ m, h.toDiffeomorph (D.j m) = D'.j (g.toDiffeomorph m)) :
    (cyl f.toHomotopy ⊗ₘ cyl g.toHomotopy) ≫ (join D').hom =
      (join (E := E) D).hom ≫ cyl h.toHomotopy := by
  change union (cyl f.toHomotopy) (cyl g.toHomotopy) ≫ cyl D'.ofSum = cyl D.ofSum ≫ _
  rw [union_cyl, cyl_comp_cyl, cyl_comp_cyl]
  refine congrArg cyl (HomotopyXManifold.XHomeomorph.ext_apply ?_)
  rintro (m | m)
  exacts [(hi m).symm, (hj m).symm]

/-- The identification of a disjoint union is symmetric. -/
theorem join_swap (D : M.DisjointUnion N L) (D' : N.DisjointUnion M L) (hi : ∀ m, D'.i m = D.j m)
    (hj : ∀ m, D'.j m = D.i m) : (β_ _ _).hom ≫ (join D').hom = (join (E := E) D).hom := by
  change cyl (.sumComm M.toHomotopy N.toHomotopy) ≫ cyl D'.ofSum = cyl D.ofSum
  rw [cyl_comp_cyl]
  refine congrArg cyl (HomotopyXManifold.XHomeomorph.ext_apply ?_)
  rintro (m | m)
  exacts [hj m, hi m]

/-- The identification of a disjoint union is associative. -/
theorem join_join (D₁ : M.DisjointUnion N MN) (D₂ : MN.DisjointUnion P L)
    (E₁ : N.DisjointUnion P NP) (E₂ : M.DisjointUnion NP L)
    (h₁ : ∀ m, D₂.i (D₁.i m) = E₂.i m) (h₂ : ∀ m, D₂.i (D₁.j m) = E₂.j (E₁.i m))
    (h₃ : ∀ m, D₂.j m = E₂.j (E₁.j m)) :
    (join D₁).hom ▷ of P.toHomotopy ≫ (join D₂).hom =
      (α_ _ _ _).hom ≫ of M.toHomotopy ◁ (join E₁).hom ≫ (join (E := E) E₂).hom := by
  change union (cyl D₁.ofSum) (𝟙 (of P.toHomotopy)) ≫ cyl D₂.ofSum =
    cyl (.sumAssoc M.toHomotopy N.toHomotopy P.toHomotopy) ≫
      union (𝟙 (of M.toHomotopy)) (cyl E₁.ofSum) ≫ cyl E₂.ofSum
  simp only [union_cyl_id, union_id_cyl, cyl_comp_cyl]
  refine congrArg cyl (HomotopyXManifold.XHomeomorph.ext_apply ?_)
  rintro ((m | m) | m)
  exacts [h₁ m, h₂ m, h₃ m]

/-- The identification of a disjoint union with an empty second piece. -/
theorem join_unit_right (D : M.DisjointUnion N L) (hN : IsEmpty N.M) (e : M.XHomeomorph L)
    (he : ∀ m, e.toDiffeomorph m = D.i m) :
    of M.toHomotopy ◁ (unitIso N hN).hom ≫ (join D).hom =
      (ρ_ (of M.toHomotopy : GCob E)).hom ≫ cyl e.toHomotopy := by
  change union (𝟙 (of M.toHomotopy)) (cyl _) ≫ cyl D.ofSum =
    cyl (.sumEmpty M.toHomotopy) ≫ cyl e.toHomotopy
  simp only [union_id_cyl, cyl_comp_cyl]
  refine congrArg cyl (HomotopyXManifold.XHomeomorph.ext_apply ?_)
  rintro (m | m)
  exacts [(he m).symm, isEmptyElim (α := (HomotopyXManifold.empty X x 2).M) m]

/-- The identification of a disjoint union with an empty first piece. -/
theorem join_unit_left (D : M.DisjointUnion N L) (hM : IsEmpty M.M) (e : N.XHomeomorph L)
    (he : ∀ m, e.toDiffeomorph m = D.j m) :
    (unitIso M hM).hom ▷ of N.toHomotopy ≫ (join D).hom =
      (λ_ (of N.toHomotopy : GCob E)).hom ≫ cyl e.toHomotopy := by
  change union (cyl _) (𝟙 (of N.toHomotopy)) ≫ cyl D.ofSum =
    cyl (.emptySum N.toHomotopy) ≫ cyl e.toHomotopy
  simp only [union_cyl_id, cyl_comp_cyl]
  refine congrArg cyl (HomotopyXManifold.XHomeomorph.ext_apply ?_)
  rintro (m | m)
  exacts [isEmptyElim (α := (HomotopyXManifold.empty X x 2).M) m, (he m).symm]

end Union

/-- Disjoint unions are tensor products. -/
theorem tensor_ofXCobordism (D : W₀.DisjointUnion W₁ W) :
    (ofXCobordism W₀ ⊗ₘ ofXCobordism W₁) ≫ (join D.base₁).hom =
      (join (E := E) D.base₀).hom ≫ ofXCobordism W := by
  change union (hom (.ofX W₀ (.refl _) (.refl _))) (hom (.ofX W₁ (.refl _) (.refl _))) ≫
    cyl D.base₁.ofSum = cyl D.base₀.ofSum ≫ hom (.ofX W (.refl _) (.refl _))
  rw [union_ofX, hom_comp_cyl, cyl_comp_hom, hom_eq_hom_iff, GCobordism.isEquivalent_ofX_iff]
  have hl := DisjointSum.isLocalDiffeomorph_sumElim D.isLocalDiffeomorph_i D.isLocalDiffeomorph_j
  refine ⟨hl.diffeomorphOfBijective ⟨D.injective_i.sumElim D.injective_j fun a b h =>
    disjoint_left.1 (isCompl_iff.1 D.isCompl_range).1 ⟨a, rfl⟩ ⟨b, h.symm⟩, fun l => ?_⟩,
      isPreserving_sumElim (fun m => (hl m).mdifferentiableAt (by decide)) D.isPreserving_i
        D.isPreserving_j, ?_, ?_, fun m => ?_⟩
  · obtain ⟨m, rfl⟩ | ⟨m, rfl⟩ :=
      (codisjoint_iff.1 (isCompl_iff.1 D.isCompl_range).2).ge (mem_univ l)
    exacts [⟨.inl m, rfl⟩, ⟨.inr m, rfl⟩]
  · convert ContinuousMap.HomotopicRel.refl _
    refine ContinuousMap.ext ?_
    rintro (w | w)
    exacts [D.charMap_i w, D.charMap_j w]
  · rintro (m | m)
    exacts [D.incl₀_i m, D.incl₀_j m]
  · obtain ⟨m, rfl⟩ := D.base₁.ofSum.toDiffeomorph.surjective m
    refine (congrArg (fun z => Sum.elim D.i D.j (Sum.map W₀.incl₁ W₁.incl₁ (Sum.map id id z)))
      (D.base₁.ofSum.toDiffeomorph.symm_apply_apply m)).trans ?_
    obtain m | m := m
    exacts [D.incl₁_i m, D.incl₁_j m]

end GCob

end HQFT

end
