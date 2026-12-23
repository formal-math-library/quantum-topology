/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.Marks

/-!
# Fillings under maps with the same holonomy

If two maps of a cobordism have the same holonomy relative to its boundary, the paths between
their values carry a filling for one map to a filling for the other with the same triangulation,
signs and degrees, between isomorphic marks.
-/

universe u w' v'

noncomputable section

namespace HQFT.StateSum

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- A path that is trivial after a cast changes another one only by the cast. -/
theorem trans_homotopic_cast {a a' : X} (h : a' = a) (δ : Path a a')
    (hδ : (δ.cast rfl h.symm).Homotopic (Path.refl a)) (p : Path a' x) :
    (δ.trans p).Homotopic (p.cast h.symm rfl) := by
  subst h
  exact (hδ.hcomp (.refl p)).trans (Path.Homotopic.refl_trans p)

section Holonomy

variable {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G) {M : Type*}
  [TopologicalSpace M] {g g' : C(M, X)}

/-- Paths between the values of two maps that intertwine their effects on paths keep the
degrees. -/
theorem edgeDegree_trans_paths (δ : ∀ m, Path (g m) (g' m))
    (hδ : ∀ (a b : M) (p : Path a b),
      ((p.map g.continuous).trans (δ b)).Homotopic ((δ a).trans (p.map g'.continuous)))
    (T : TriangulationB M) (γ : ∀ v, Path (g' (T.vertex v)) x) (u v : Fin T.numVertices) :
    edgeDegree φ T g (fun w => (δ (T.vertex w)).trans (γ w)) u v = edgeDegree φ T g' γ u v := by
  by_cases h : {u, v} ∈ T.complex.faces
  · rw [edgeDegree_of_mem φ T g _ h, edgeDegree_of_mem φ T g' γ h]
    refine congrArg _ (congrArg φ (concatMk_congr (Path.Homotopic.Quotient.eq.1 ?_)))
    have hp := Path.Homotopic.Quotient.eq.2 (hδ _ _ (T.edgePath h))
    simp only [Path.trans_symm, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc] at hp ⊢
    rw [← Path.Homotopic.Quotient.trans_assoc
        (Path.Homotopic.Quotient.mk ((T.edgePath h).map g.continuous)), hp,
      Path.Homotopic.Quotient.trans_assoc,
      ← Path.Homotopic.Quotient.trans_assoc
        (Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk (δ (T.vertex u)))),
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
  · rw [edgeDegree_of_notMem φ T g _ h, edgeDegree_of_notMem φ T g' γ h]

end Holonomy

namespace Filling

variable {W : XCobordism.{u} X x 2} {g : C(W.W, X)}
  {h₀ : ∀ p ∈ W.base₀.basepoints, g (W.incl₀ p) = x}
  {h₁ : ∀ p ∈ W.base₁.basepoints, g (W.incl₁ p) = x}
  {e₀ : W.xBase₀.XHomeomorph (XCobordism.mk W.toCobordism g h₀ h₁).xBase₀}
  {e₁ : W.xBase₁.XHomeomorph (XCobordism.mk W.toCobordism g h₀ h₁).xBase₁}
  {a : Mark x W.xBase₀} {b : Mark x W.xBase₁}
  {a' : Mark x (XCobordism.mk W.toCobordism g h₀ h₁).xBase₀}
  {b' : Mark x (XCobordism.mk W.toCobordism g h₀ h₁).xBase₁}

/-- A filling for a map carried to a map of the same holonomy relative to the boundary, along
paths between their values. -/
def transfer (F : Filling W a b) (δ : ∀ w, Path (g w) (W.charMap w))
    (hA : ∀ w ∈ Set.range W.incl₀ ∪ Set.range W.incl₁,
      ∃ h : W.charMap w = g w, ((δ w).cast rfl h.symm).Homotopic (Path.refl (g w)))
    (he₀ : ∀ m, e₀.toDiffeomorph m = m) (he₁ : ∀ m, e₁.toDiffeomorph m = m)
    (i₀ : Mark.Iso e₀ a a') (i₁ : Mark.Iso e₁ b b') :
    Filling (XCobordism.mk W.toCobordism g h₀ h₁) a' b' where
  T := F.T
  isOfClass := F.isOfClass
  sign := F.sign
  isFundamentalCycle := F.isFundamentalCycle
  ι₀ := F.ι₀ ∘ i₀.e.symm
  ι₁ := F.ι₁ ∘ i₁.e.symm
  injective₀ := F.injective₀.comp i₀.e.symm.injective
  injective₁ := F.injective₁.comp i₁.e.symm.injective
  lt₀ u v huv h := F.lt₀ _ _ (i₀.symm.lt u v huv h) ((i₀.mem_iff _).1 (by simpa using h))
  lt₁ u v huv h := F.lt₁ _ _ (i₁.symm.lt u v huv h) ((i₁.mem_iff _).1 (by simpa using h))
  mem₀ s hs := by
    rw [← Finset.image_image]
    exact F.mem₀ _ ((i₀.mem_iff _).1 (by simpa [Finset.image_image] using hs))
  mem₁ s hs := by
    rw [← Finset.image_image]
    exact F.mem₁ _ ((i₁.mem_iff _).1 (by simpa [Finset.image_image] using hs))
  apply₀ y y' hy := by
    obtain ⟨z, hz⟩ := exists_extend_mem_stdRealization (ι := i₀.e.symm) i₀.e.symm.injective
      (fun s hs => (i₀.mem_iff _).1 (by simpa [Finset.image_image] using hs)) y
    have hzy : ∀ v, (z : Fin a.T.numVertices → ℝ) (i₀.e.symm v) =
        (y : Fin a'.T.numVertices → ℝ) v := fun v => by
      rw [hz, i₀.e.symm.injective.extend_apply]
    have happly := i₀.apply z y fun v => by rw [← hzy (i₀.e v), Equiv.symm_apply_apply]
    rw [he₀] at happly
    refine (F.apply₀ z y' fun v => ?_).trans (congrArg W.incl₀ happly.symm)
    have h := hy (i₀.e v)
    rw [← hzy (i₀.e v)] at h
    simpa using h
  apply₁ y y' hy := by
    obtain ⟨z, hz⟩ := exists_extend_mem_stdRealization (ι := i₁.e.symm) i₁.e.symm.injective
      (fun s hs => (i₁.mem_iff _).1 (by simpa [Finset.image_image] using hs)) y
    have hzy : ∀ v, (z : Fin b.T.numVertices → ℝ) (i₁.e.symm v) =
        (y : Fin b'.T.numVertices → ℝ) v := fun v => by
      rw [hz, i₁.e.symm.injective.extend_apply]
    have happly := i₁.apply z y fun v => by rw [← hzy (i₁.e v), Equiv.symm_apply_apply]
    rw [he₁] at happly
    refine (F.apply₁ z y' fun v => ?_).trans (congrArg W.incl₁ happly.symm)
    have h := hy (i₁.e v)
    rw [← hzy (i₁.e v)] at h
    simpa using h
  path v := (δ (F.T.vertex v)).trans (F.path v)
  path₀ v := by
    obtain ⟨u, rfl⟩ := i₀.e.surjective v
    have hv : F.T.vertex (F.ι₀ u) = W.incl₀ (a.T.vertex u) :=
      vertex_eq_apply (f := ⟨W.incl₀, W.isClosedEmbedding₀.continuous⟩) F.apply₀ F.injective₀ u
    obtain ⟨hE, hi⟩ := i₀.path u
    obtain ⟨hF, hp⟩ := F.path₀ u
    obtain ⟨hw, hδ⟩ := hA (F.T.vertex (F.ι₀ u)) (Or.inl ⟨_, hv.symm⟩)
    have hu : (F.ι₀ ∘ i₀.e.symm) (i₀.e u) = F.ι₀ u := by simp
    rw [hu]
    refine ⟨hE.symm.trans (hF.trans hw), ?_⟩
    have h := (trans_homotopic_cast hw (δ _) hδ (F.path (F.ι₀ u))).pathCast
      (hE.symm.trans (hF.trans hw)) rfl
    exact h.trans ((hp.trans hi.symm).pathCast hE.symm rfl)
  path₁ v := by
    obtain ⟨u, rfl⟩ := i₁.e.surjective v
    have hv : F.T.vertex (F.ι₁ u) = W.incl₁ (b.T.vertex u) :=
      vertex_eq_apply (f := ⟨W.incl₁, W.isClosedEmbedding₁.continuous⟩) F.apply₁ F.injective₁ u
    obtain ⟨hE, hi⟩ := i₁.path u
    obtain ⟨hF, hp⟩ := F.path₁ u
    obtain ⟨hw, hδ⟩ := hA (F.T.vertex (F.ι₁ u)) (Or.inr ⟨_, hv.symm⟩)
    have hu : (F.ι₁ ∘ i₁.e.symm) (i₁.e u) = F.ι₁ u := by simp
    rw [hu]
    refine ⟨hE.symm.trans (hF.trans hw), ?_⟩
    have h := (trans_homotopic_cast hw (δ _) hδ (F.path (F.ι₁ u))).pathCast
      (hE.symm.trans (hF.trans hw)) rfl
    exact h.trans ((hp.trans hi.symm).pathCast hE.symm rfl)

/-- The transferred filling has the degrees of the filling. -/
theorem deg_transfer {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)
    (F : Filling W a b) (δ : ∀ w, Path (g w) (W.charMap w))
    (hA : ∀ w ∈ Set.range W.incl₀ ∪ Set.range W.incl₁,
      ∃ h : W.charMap w = g w, ((δ w).cast rfl h.symm).Homotopic (Path.refl (g w)))
    (hδ : ∀ (p q : W.W) (c : Path p q),
      ((c.map g.continuous).trans (δ q)).Homotopic ((δ p).trans (c.map W.charMap.continuous)))
    (he₀ : ∀ m, e₀.toDiffeomorph m = m) (he₁ : ∀ m, e₁.toDiffeomorph m = m)
    (i₀ : Mark.Iso e₀ a a') (i₁ : Mark.Iso e₁ b b') :
    (F.transfer δ hA he₀ he₁ i₀ i₁).deg φ = F.deg φ :=
  funext₂ fun u v => edgeDegree_trans_paths φ δ hδ F.T F.path u v

end Filling

end HQFT.StateSum

end
