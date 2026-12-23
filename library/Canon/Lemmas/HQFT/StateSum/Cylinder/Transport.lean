/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.Cylinder.Orientation
import Canon.Lemmas.HQFT.StateSum.Transfer
import Canon.Lemmas.HQFT.StateSum.ValueCongr
import Canon.Lemmas.Triangulation.BoundarySigns

/-!
# Fillings carried along X-homeomorphisms of X-cobordisms

An orientation preserving diffeomorphism carries triangulations of class `C¹` to triangulations
of class `C¹` and keeps their signs.  So a filling of an X-cobordism is carried along an
X-homeomorphism to a filling of its target, with the same simplices, between any marks isomorphic
to those of the source over the homeomorphisms of the bases, and its value is the old one up to
the bijections of the colourings.

## Main definitions

* `HQFT.StateSum.Filling.map`: the filling carried along an X-homeomorphism.

## Main results

* `HQFT.StateSum.Filling.value_map`: its value.
* `HQFT.StateSum.Filling.exists_value_submatrix_of_sameHolonomy`: fillings follow a change of
  the map that keeps the holonomy relative to the boundary.
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex
open scoped Manifold ContDiff
open Set

universe u w w' v₁ u₁ v'

noncomputable section

namespace HQFT.StateSum

variable {X : Type v'} [TopologicalSpace X] {x : X} {W W' : XCobordism.{u} X x 2}
  {m₀ : Mark x W.xBase₀} {m₁ : Mark x W.xBase₁} {m₀' : Mark x W'.xBase₀} {m₁' : Mark x W'.xBase₁}

/-- Having the same holonomy relative to a set is symmetric. -/
theorem SameHolonomy.symm {M : Type*} [TopologicalSpace M] {A : Set M} {g g' : C(M, X)}
    (h : SameHolonomy A g g') : SameHolonomy A g' g := by
  obtain ⟨δ, hA, hδ⟩ := h
  refine ⟨fun m => (δ m).symm, fun m hm => ?_, fun a b p => Path.Homotopic.Quotient.eq.1 ?_⟩
  · obtain ⟨h, hp⟩ := hA m hm
    refine ⟨h.symm, ?_⟩
    have key : ∀ (y z : X) (q : Path y z) (e : z = y), (q.cast rfl e.symm).Homotopic (.refl y) →
        (q.symm.cast rfl e).Homotopic (.refl z) := by
      rintro y z q rfl hq
      exact (Path.Homotopic.symm₂ hq).trans (by rw [Path.refl_symm])
    exact key _ _ _ h hp
  have hp := Path.Homotopic.Quotient.eq.2 (hδ a b p)
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans] at hp ⊢
  rw [Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_symm]
  have h1 := congrArg (fun q => (Path.Homotopic.Quotient.mk (δ a)).symm.trans
    (q.trans (Path.Homotopic.Quotient.mk (δ b)).symm)) hp.symm
  simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl] at h1
  rw [← Path.Homotopic.Quotient.trans_assoc ((Path.Homotopic.Quotient.mk (δ a)).symm),
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans] at h1
  exact h1

namespace Mark.Iso

variable {M N : XManifold.{u} X x 2} {f : M.XHomeomorph N} {m : Mark x M} {m' : Mark x N}
  (i : Mark.Iso f m m')

/-- The inverse renaming keeps faces. -/
theorem image_symm_mem {s : Finset (Fin m'.T.numVertices)} (h : s ∈ m'.T.faces) :
    s.image i.e.symm ∈ m.T.faces :=
  (i.mem_iff _).1 (by rwa [Finset.image_image, Equiv.self_comp_symm, Finset.image_id])

/-- A point of the target triangulation is carried back along the inverse renaming. -/
theorem exists_comp_mem (y : m'.T.complex.stdRealization) :
    ∃ z : m.T.complex.stdRealization, ∀ v, (z : Fin m.T.numVertices → ℝ) v =
      (y : Fin m'.T.numVertices → ℝ) (i.e v) := by
  obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 y.2
  refine ⟨⟨fun v => (y : Fin m'.T.numVertices → ℝ) (i.e v),
    AbstractSimplicialComplex.closedFace_subset_realization _ (i.image_symm_mem hs)
      ⟨⟨fun v => hys.1.1 _, ?_⟩, fun v hv => hys.2 _ fun hv' => hv ?_⟩⟩, fun v => rfl⟩
  · rw [← hys.1.2]
    exact Fintype.sum_equiv i.e _ _ fun _ => rfl
  · exact Finset.mem_image.2 ⟨i.e v, hv', by simp⟩

end Mark.Iso

namespace Filling

/-- A filling carried along an X-homeomorphism, between isomorphic marks. -/
def map (F : Filling W m₀ m₁) (e : W.XHomeomorph W') (i₀ : Mark.Iso e.base₀ m₀ m₀')
    (i₁ : Mark.Iso e.base₁ m₁ m₁') : Filling W' m₀' m₁' where
  T := { F.T with toHomeomorph := F.T.toHomeomorph.trans e.toDiffeomorph.toHomeomorph }
  isOfClass := F.isOfClass.map_diffeomorph e.toDiffeomorph
  sign := F.sign
  isFundamentalCycle := by
    have hT := F.isOfClass.map_diffeomorph e.toDiffeomorph
    obtain ⟨ε, hε⟩ := hT.exists_signedChain_isFundamentalCycle W'.orientation.toOrientation
      finrank_euclideanSpace_fin
    rwa [show F.sign = ε from funext fun s => (F.isOfClass.sign_eq_of_injective hT
      F.isFundamentalCycle hε (e.toDiffeomorph.contMDiff.of_le (by simp))
      e.toDiffeomorph.injective
      (fun m _ => (W.orientation.isPreserving_iff_preservesAt W'.orientation).1 e.isPreserving m)
      (s := s) (s' := s) fun _ => rfl).symm]
  ι₀ := F.ι₀ ∘ i₀.e.symm
  ι₁ := F.ι₁ ∘ i₁.e.symm
  injective₀ := F.injective₀.comp i₀.e.symm.injective
  injective₁ := F.injective₁.comp i₁.e.symm.injective
  lt₀ u v huv h := F.lt₀ _ _ (i₀.symm.lt u v huv h) (by simpa using i₀.image_symm_mem h)
  lt₁ u v huv h := F.lt₁ _ _ (i₁.symm.lt u v huv h) (by simpa using i₁.image_symm_mem h)
  mem₀ s hs := by
    rw [← Finset.image_image]
    exact F.mem₀ _ (i₀.image_symm_mem hs)
  mem₁ s hs := by
    rw [← Finset.image_image]
    exact F.mem₁ _ (i₁.image_symm_mem hs)
  apply₀ y y' h := by
    obtain ⟨z, hz⟩ := i₀.exists_comp_mem y
    have h1 := F.apply₀ z y' fun v => by simpa [hz] using h (i₀.e v)
    rw [i₀.apply z y fun v => (hz v).symm]
    exact (congrArg e.toDiffeomorph h1).trans (e.incl₀_comp _)
  apply₁ y y' h := by
    obtain ⟨z, hz⟩ := i₁.exists_comp_mem y
    have h1 := F.apply₁ z y' fun v => by simpa [hz] using h (i₁.e v)
    rw [i₁.apply z y fun v => (hz v).symm]
    exact (congrArg e.toDiffeomorph h1).trans (e.incl₁_comp _)
  path v := (F.path v).cast (e.charMap_comp (F.T.vertex v)) rfl
  path₀ v := by
    obtain ⟨u, rfl⟩ := i₀.e.surjective v
    suffices H : ∀ u', u' = u → ∃ h : W'.xBase₀.charMap (m₀'.T.vertex (i₀.e u)) =
        W'.charMap (e.toDiffeomorph (F.T.vertex (F.ι₀ u'))),
        (((F.path (F.ι₀ u')).cast (e.charMap_comp _) rfl).cast h rfl).Homotopic
          (m₀'.path (i₀.e u)) from H _ (i₀.e.symm_apply_apply u)
    rintro _ rfl
    obtain ⟨h, hp⟩ := F.path₀ _
    obtain ⟨h', hp'⟩ := i₀.path _
    exact ⟨(h'.symm.trans h).trans (e.charMap_comp _).symm,
      (hp.trans hp'.symm).pathCast h'.symm rfl⟩
  path₁ v := by
    obtain ⟨u, rfl⟩ := i₁.e.surjective v
    suffices H : ∀ u', u' = u → ∃ h : W'.xBase₁.charMap (m₁'.T.vertex (i₁.e u)) =
        W'.charMap (e.toDiffeomorph (F.T.vertex (F.ι₁ u'))),
        (((F.path (F.ι₁ u')).cast (e.charMap_comp _) rfl).cast h rfl).Homotopic
          (m₁'.path (i₁.e u)) from H _ (i₁.e.symm_apply_apply u)
    rintro _ rfl
    obtain ⟨h, hp⟩ := F.path₁ _
    obtain ⟨h', hp'⟩ := i₁.path _
    exact ⟨(h'.symm.trans h).trans (e.charMap_comp _).symm,
      (hp.trans hp'.symm).pathCast h'.symm rfl⟩


variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  (φ : FundamentalGroup.Concat X x ≃* G) (R : Reps k γ)
  (F : Filling W m₀ m₁) (e : W.XHomeomorph W') (i₀ : Mark.Iso e.base₀ m₀ m₀')
  (i₁ : Mark.Iso e.base₁ m₁ m₁')

/-- The carried filling has the same degrees. -/
theorem deg_map (u v : Fin F.T.numVertices) : (F.map e i₀ i₁).deg φ u v = F.deg φ u v := by
  by_cases h : {u, v} ∈ F.T.complex.faces
  · refine edgeDegree_map φ (T := F.T) (T' := (F.map e i₀ i₁).T) (ι := id)
      (f := ⟨e.toDiffeomorph, e.toDiffeomorph.continuous⟩) Function.injective_id ?_ ?_ W'.charMap
      W.charMap (fun w => (e.charMap_comp w).symm) F.path (F.map e i₀ i₁).path
      (fun w => ⟨(e.charMap_comp _).symm, Path.Homotopic.refl _⟩) h
    · exact fun s hs => (Finset.image_id (s := s)).symm ▸ hs
    · exact fun y y' hy => congrArg e.toDiffeomorph (congrArg F.T.toHomeomorph
        (Subtype.ext (funext hy)))
  · exact (edgeDegree_of_notMem φ (F.map e i₀ i₁).T W'.charMap (F.map e i₀ i₁).path h).trans
      (edgeDegree_of_notMem φ F.T W.charMap F.path h).symm

/-- **The value of a carried filling** is the old value up to the bijections of the
colourings. -/
theorem value_map : (F.map e i₀ i₁).value φ R =
    (F.value φ R).submatrix (i₁.colEquiv φ R).symm (i₀.colEquiv φ R).symm :=
  value_eq_submatrix φ R i₀ i₁ rfl .rfl .rfl .rfl .rfl
    (heq_of_eq (funext₂ (F.deg_map φ e i₀ i₁)))

/-- Read through the bijections of the colourings, a carried filling has the old value. -/
theorem value_map_submatrix :
    ((F.map e i₀ i₁).value φ R).submatrix (i₁.colEquiv φ R) (i₀.colEquiv φ R) = F.value φ R := by
  rw [value_map, Matrix.submatrix_submatrix, Equiv.symm_comp_self, Equiv.symm_comp_self,
    Matrix.submatrix_id_id]

section Transfer

variable {g : C(W.W, X)} {h₀ : ∀ p ∈ W.base₀.basepoints, g (W.incl₀ p) = x}
  {h₁ : ∀ p ∈ W.base₁.basepoints, g (W.incl₁ p) = x}
  {e₀ : W.xBase₀.XHomeomorph (XCobordism.mk W.toCobordism g h₀ h₁).xBase₀}
  {e₁ : W.xBase₁.XHomeomorph (XCobordism.mk W.toCobordism g h₀ h₁).xBase₁}
  {a' : Mark x (XCobordism.mk W.toCobordism g h₀ h₁).xBase₀}
  {b' : Mark x (XCobordism.mk W.toCobordism g h₀ h₁).xBase₁}

omit e i₀ i₁ in
/-- **Maps with the same holonomy relative to the boundary have fillings of the same value.** -/
theorem exists_value_submatrix_of_sameHolonomy
    (hg : SameHolonomy ((𝓡∂ 3).boundary W.W) g W.charMap)
    (he₀ : ∀ m, e₀.toDiffeomorph m = m) (he₁ : ∀ m, e₁.toDiffeomorph m = m)
    (j₀ : Mark.Iso e₀ m₀ a') (j₁ : Mark.Iso e₁ m₁ b') :
    ∃ Z : Filling (XCobordism.mk W.toCobordism g h₀ h₁) a' b',
      (Z.value φ R).submatrix (j₁.colEquiv φ R) (j₀.colEquiv φ R) = F.value φ R := by
  obtain ⟨δ, hA, hδ⟩ := hg
  replace hA := fun w hw => hA w (W.range_union.subset hw)
  refine ⟨F.transfer δ hA he₀ he₁ j₀ j₁, ?_⟩
  rw [value_eq_submatrix φ R (F' := F.transfer δ hA he₀ he₁ j₀ j₁) j₀ j₁ rfl .rfl .rfl .rfl .rfl
      (heq_of_eq (F.deg_transfer φ δ hA hδ he₀ he₁ j₀ j₁)),
    Matrix.submatrix_submatrix, Equiv.symm_comp_self, Equiv.symm_comp_self,
    Matrix.submatrix_id_id]

end Transfer

end Filling

end HQFT.StateSum

end
