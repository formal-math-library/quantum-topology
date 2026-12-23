/-
Coloured systems of moved triangulations have the same maps.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Sums.Proofs.ColouredSystem
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Sums.Proofs.Equivalence
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.Along.Moved
import Canon.Lemmas.Triangulation.OrderedGluingSpace

/-!
# Coloured systems of moved triangulations

A triangulation of a bordism that is moved inside its tetrahedra has the same tetrahedra, and the
change of the bordism from one to the other fixes the ends.  So its coloured systems have the maps
of those of the triangulation.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.isGraphMap_of_moved`: the same maps.
-/

open AbstractSimplicialComplex CategoryTheory MonoidalCategory Set DGGPR DefectTQFT
open DefectTQFT.TetraSystem FurtherNotions.DualGraph FieldTheoryResults.Orbifold
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace FurtherTheorems.GeneralisedOrbifolds

/-- A simplicial injection of the vertices carries every point of a realisation. -/
theorem exists_apply_eq {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
    {S : TriangulationB A} {T : TriangulationB X} {f : Fin S.numVertices → Fin T.numVertices}
    (hf : Function.Injective f) (hmem : ∀ s ∈ S.faces, s.image f ∈ T.faces)
    (z : S.complex.stdRealization) : ∃ x : T.complex.stdRealization,
      ∀ v, (x : Fin T.numVertices → ℝ) (f v) = (z : Fin S.numVertices → ℝ) v := by
  obtain ⟨s, hs, hz⟩ := mem_iUnion₂.1 z.2
  let z' : stdSimplex ℝ (Fin S.numVertices) := ⟨z, hz.1⟩
  have h : (stdSimplex.map f z' : Fin T.numVertices → ℝ) ∈ closedFace (s.image f) := by
    refine ⟨(stdSimplex.map f z').2, fun i hi => ?_⟩
    by_contra h
    obtain ⟨v, hv, rfl⟩ := (stdSimplex.support_map f z').le h
    exact hi (Finset.mem_image_of_mem f (by_contra fun hn => hv (hz.2 v hn)))
  exact ⟨⟨_, mem_iUnion₂.2 ⟨_, hmem s hs, h⟩⟩, fun v =>
    stdSimplex.map_apply_of_injOn (z := z') hf.injOn (subset_univ _) (mem_univ v)⟩

variable {S S' : BordismB.ExtendedSurface} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
  {t : BordismTriangulation W τ τ'} {φ : t.toTriangulation.complex.stdRealization ≃ₜ W.carrier}

/-- A move keeps the points of the ends. -/
theorem apply_symm_end (hφ : IsMove t φ) :
    (∀ y, t.toTriangulation.toHomeomorph (φ.symm (W.inEnd y)) = W.inEnd y) ∧
      ∀ y, t.toTriangulation.toHomeomorph (φ.symm (W.outEnd y)) = W.outEnd y := by
  refine ⟨fun y => ?_, fun y => ?_⟩
  · obtain ⟨x, hx⟩ := exists_apply_eq t.strictMono_inVertex.injective t.inVertex_mem
      (τ.toTriangulation.toHomeomorph.symm y)
    have h1 := t.inVertex_apply _ x _ (Manifold.halfLineCoord_mk_of_nonneg le_rfl) hx
    have h2 := (moved t hφ).inVertex_apply _ x _ (Manifold.halfLineCoord_mk_of_nonneg le_rfl) hx
    rw [Homeomorph.apply_symm_apply] at h1 h2
    exact (congrArg _ ((φ.symm_apply_eq).2 h2.symm)).trans h1
  · obtain ⟨x, hx⟩ := exists_apply_eq t.strictMono_outVertex.injective t.outVertex_mem
      (τ'.toTriangulation.toHomeomorph.symm y)
    have h1 := t.outVertex_apply _ x _ (Manifold.halfLineCoord_mk_of_nonneg le_rfl) hx
    have h2 := (moved t hφ).outVertex_apply _ x _ (Manifold.halfLineCoord_mk_of_nonneg le_rfl) hx
    rw [Homeomorph.apply_symm_apply] at h1 h2
    exact (congrArg _ ((φ.symm_apply_eq).2 h2.symm)).trans h1

/-- The tetrahedra of a moved triangulation are those of the triangulation. -/
def movedTet (hφ : IsMove t φ) :
    Fin (orbifoldSystem (moved t hφ)).card ≃ Fin (orbifoldSystem t).card :=
  (orbifoldTet (moved t hφ)).trans (orbifoldTet t).symm

theorem orbifoldTet_movedTet (hφ : IsMove t φ) (a : Fin (orbifoldSystem (moved t hφ)).card) :
    orbifoldTet t (movedTet hφ a) = orbifoldTet (moved t hφ) a :=
  (orbifoldTet t).apply_symm_apply _

/-- **The change of the bordism that undoes a move** carries the moved system to the system. -/
theorem isReindex_movedTet (hφ : IsMove t φ)
    {hΦ : (φ.symm.trans t.toTriangulation.toHomeomorph) '' (𝓡∂ (2 + 1)).boundary W.carrier =
      (𝓡∂ (2 + 1)).boundary W.carrier} :
    IsReindex ((orbifoldSystem (moved t hφ)).map (φ.symm.trans t.toTriangulation.toHomeomorph) hΦ)
      (orbifoldSystem t) (movedTet hφ) := fun a => by
  refine ⟨ContinuousMap.ext fun y => ?_, ?_⟩
  · have h1 : t.toTriangulation.toHomeomorph (φ.symm ((orbifoldSystem (moved t hφ)).cell a y)) =
        TriangulationB.Simplex.toSingular (T := t.toTriangulation) (orbifoldTet (moved t hφ) a)
          (stdSimplex.map Fin.rev y) :=
      (congrArg (fun x => t.toTriangulation.toHomeomorph (φ.symm x))
        (orbifoldSystem_cell (moved t hφ) a y)).trans
          (congrArg t.toTriangulation.toHomeomorph (φ.symm_apply_apply _))
    exact ((orbifoldSystem_cell t (movedTet hφ a) y).trans (congrArg
      (fun s : t.toTriangulation.Simplex 3 => s.toSingular (stdSimplex.map Fin.rev y))
        (orbifoldTet_movedTet hφ a))).trans h1.symm
  · exact ((orbifoldSystem_positive t (movedTet hφ a)).trans
      (congrArg (fun s => t.sign s == -1) (orbifoldTet_movedTet hφ a))).trans
        (orbifoldSystem_positive (moved t hφ) a).symm

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {M : t.toTriangulation.Simplex 2 → C}

/-- The coupons of a coloured system on the tetrahedra of a moved triangulation. -/
theorem exists_movedCoupons (hφ : IsMove t φ) (c : Coupons t M) :
    ∃ c₁ : Coupons (moved t hφ) M, ∀ a, Arrow.mk (c₁ a) = Arrow.mk (c (movedTet hφ a)) := by
  have hM : ∀ a top i,
      M ((orbifoldTet t (movedTet hφ a)).face
        ((orbifoldSystem t).port (movedTet hφ a) top i).rev) =
      M (TriangulationB.Simplex.face (T := t.toTriangulation) (orbifoldTet (moved t hφ) a)
        ((orbifoldSystem (moved t hφ)).port a top i).rev) := fun a top i => by
    rw [rev_port, rev_port, orbifoldTet_movedTet]
    rfl
  exact ⟨fun a => eqToHom (congrArg₂ _ (hM a _ _) (hM a _ _)).symm ≫ c (movedTet hφ a) ≫
    eqToHom (congrArg₂ _ (hM a _ _) (hM a _ _)), fun a => (Arrow.mk_eq_mk_iff _ _).2
      ⟨(congrArg₂ _ (hM a _ _) (hM a _ _)).symm, (congrArg₂ _ (hM a _ _) (hM a _ _)).symm, rfl⟩⟩

variable [RightRigidCategory C] {k : Type w} [Field k] {obj : DecoratedSurface C → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}

/-- The change of the bordism that undoes a move keeps the boundary. -/
theorem image_boundary_move (hφ : IsMove t φ) :
    (φ.symm.trans t.toTriangulation.toHomeomorph) '' (𝓡∂ (2 + 1)).boundary W.carrier =
      (𝓡∂ (2 + 1)).boundary W.carrier := by
  refine (image_congr fun x hx => ?_).trans (image_id' _)
  rw [W.boundary_eq, W.image_inCollar_zero, W.image_outCollar_zero] at hx
  rcases hx with ⟨y, rfl⟩ | ⟨y, rfl⟩
  exacts [(apply_symm_end hφ).1 y, (apply_symm_end hφ).2 y]

/-- **A coloured system of a moved triangulation has the map of the same system of the
triangulation.** -/
theorem isGraphMap_of_moved (hZ : IsGraphFunctor obj map μ ε) (hφ : IsMove t φ)
    {M₀ : τ.toTriangulation.Simplex 2 → C} {M₁ : τ'.toTriangulation.Simplex 2 → C}
    (h₀ : ∀ f r, f.1 = r.1.image t.inVertex → M f = M₀ r)
    (h₁ : ∀ f r, f.1 = r.1.image t.outVertex → M f = M₁ r) {c : Coupons t M}
    {c₁ : Coupons (moved t hφ) M} (hc : ∀ a, Arrow.mk (c₁ a) = Arrow.mk (c (movedTet hφ a)))
    {n : ℤ} {f : obj (halfMarked S τ M₀) ⟶ obj (halfMarked S' τ' M₁)}
    (hf : (facesData (moved t hφ) M c₁).IsGraphMap (S := halfMarked S τ M₀)
      (S' := halfMarked S' τ' M₁) map n f) :
    (facesData t M c).IsGraphMap (S := halfMarked S τ M₀) (S' := halfMarked S' τ' M₁) map n f := by
  have ho : ∀ a : Fin (orbifoldSystem (moved t hφ)).card × Fin 4,
      (facesData t M c).obj (movedTet hφ a.1, a.2) = (facesData (moved t hφ) M c₁).obj a :=
    fun a => congrArg (fun s : t.toTriangulation.Simplex 3 => M (s.face a.2.rev))
      (orbifoldTet_movedTet hφ a.1)
  exact isGraphMap_of_isReindex (S := halfMarked S τ M₀) (S' := halfMarked S' τ' M₁) (V := W)
    (V' := W) (T := orbifoldSystem (moved t hφ)) (T' := orbifoldSystem t)
    (d := facesData (moved t hφ) M c₁) (d' := facesData t M c) (σ := movedTet hφ) hZ
    (φ.symm.trans t.toTriangulation.toHomeomorph) (image_boundary_move hφ)
    (apply_symm_end hφ).1 (apply_symm_end hφ).2 (isReindex_movedTet hφ) ho
    (fun a => (hc a).symm) (isOriented_orbifoldSystem t) (hasSmoothEnds_facesData t h₀ h₁ c) hf

end FurtherTheorems.GeneralisedOrbifolds

end
