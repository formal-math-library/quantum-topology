/-
Triangulations of a bordism moved inside their top simplices.
-/
import Canon.DefectTQFT.Orbifold.Triangulation
import Canon.Lemmas.Bordism.FundamentalCycleBoundary
import Canon.Lemmas.Manifold.OrientationAtlas
import Canon.Lemmas.Manifold.TorusCubeCycle
import Canon.Lemmas.Triangulation.FixedFacets

/-!
# Moved triangulations

A triangulation of a bordism is moved by another parametrisation of its simplices that agrees with
the first on all facets.  Then every top simplex keeps its place, and as a singular simplex it
changes by a boundary only.  So the signs of the top simplices still give a fundamental cycle, and
the moved triangulation is again one of the bordism, with the same triangulations of the ends.

## Main definitions and results

* `FurtherNotions.DualGraph.exists_boundary_eq_signedChain_sub`: the chain changes by a boundary.
* `FurtherNotions.DualGraph.IsMove t φ`: `φ` moves the triangulation `t` of a bordism.
* `FurtherNotions.DualGraph.moved t h`: the moved triangulation.
-/

open Set AbstractSimplicialComplex AlgebraicTopology TriangulationB
open scoped Manifold

noncomputable section

namespace FurtherNotions.DualGraph

variable {X : Type} [TopologicalSpace X] {T : TriangulationB X} {d : ℕ}

/-- **A simplex turned in itself.**  A singular simplex composed with a map of the standard simplex
that fixes its boundary differs from it by a boundary. -/
theorem exists_boundary_eq_single_comp_sub (σ : C(stdSimplex ℝ (Fin (d + 2)), X))
    {θ : C(stdSimplex ℝ (Fin (d + 2)), stdSimplex ℝ (Fin (d + 2)))}
    (hθ : ∀ i y, θ (stdSimplex.map (Fin.succAbove i) y) = stdSimplex.map (Fin.succAbove i) y) :
    ∃ b : singularChain X (d + 2), singularChainBoundary X (d + 2) b =
      Finsupp.single (SingularSimplex.ofMap (σ.comp θ)) 1 -
        Finsupp.single (SingularSimplex.ofMap σ) 1 := by
  let Δ := stdSimplex ℝ (Fin (d + 2))
  have : ContractibleSpace Δ := (convex_stdSimplex ℝ (Fin (d + 2))).contractibleSpace
    ⟨_, (stdSimplex.barycenter : Δ).2⟩
  obtain ⟨x, ⟨H⟩⟩ := id_nullhomotopic Δ
  let z : singularChain Δ (d + 1) := Finsupp.single (SingularSimplex.ofMap θ) 1 -
    Finsupp.single (SingularSimplex.ofMap (ContinuousMap.id Δ)) 1
  have hz : singularChainBoundary Δ (d + 1) z = 0 := by
    rw [map_sub, singularChainBoundary_single_succ, singularChainBoundary_single_succ, sub_eq_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [SingularSimplex.δ_ofMap, SingularSimplex.δ_ofMap]
    exact congrArg (fun m => (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (SingularSimplex.ofMap m) (1 : ℤ))
      (ContinuousMap.ext fun y => hθ i y)
  obtain ⟨w, hw⟩ := exists_boundary_eq_mapDomain_sub_of_homotopy H z hz
  change _ = singularChainPush (d + 1) (ContinuousMap.const Δ x) z -
    singularChainPush (d + 1) (ContinuousMap.id Δ) z at hw
  refine ⟨-singularChainPush (d + 2) σ w, ?_⟩
  rw [map_neg, singularChainBoundary_singularChainPush]
  show -singularChainPush (d + 1) σ (singularChainBoundary Δ (d + 2) w) = _
  rw [hw]
  simp only [z, map_sub, singularChainPush_single_ofMap, ContinuousMap.const_comp,
    ContinuousMap.id_comp, sub_self, zero_sub, neg_sub]
  rfl

/-- **The chain of a move.**  If all simplices lie in top simplices, a homeomorphism from the
realisation that agrees with the triangulation on all facets changes a chain of signs on the top
simplices by a boundary. -/
theorem exists_boundary_eq_signedChain_sub (hp : ∀ s ∈ T.faces, ∃ t : T.Simplex (d + 1), s ⊆ t.1)
    {φ : T.complex.stdRealization ≃ₜ X}
    (hφ : ∀ (F : T.Simplex d) (y : T.complex.stdRealization),
      (y : Fin T.numVertices → ℝ) ∈ closedFace F.1 → φ y = T.toHomeomorph y)
    (ε : T.Simplex (d + 1) → ℤˣ) : ∃ b : singularChain X (d + 2),
      singularChainBoundary X (d + 2) b =
        (ofHomeomorph T.complex φ).signedChain ε - T.signedChain ε := by
  have h : ∀ s : T.Simplex (d + 1), ∃ b : singularChain X (d + 2),
      singularChainBoundary X (d + 2) b =
        Finsupp.single (Simplex.toSSet (T := ofHomeomorph T.complex φ) s) 1 -
          Finsupp.single s.toSSet 1 := fun s => by
    have he := s.isEmbedding_toSingular
    choose θ hθ using apply_mem_range_toSingular hp hφ s
    have hc : Continuous θ := he.continuous_iff.2 (by
      rw [show s.toSingular ∘ θ = _ from funext hθ]
      exact ContinuousMap.continuous _)
    have hface : ∀ i y, θ (stdSimplex.map (Fin.succAbove i) y) =
        stdSimplex.map (Fin.succAbove i) y := fun i y => by
      refine he.injective ((hθ _).trans (hφ (s.face i) _ ?_))
      show (stdSimplex.map s.vertex (stdSimplex.map i.succAbove y) : Fin T.numVertices → ℝ) ∈ _
      rw [stdSimplex.map_comp_apply]
      exact map_mem_closedFace _ (fun j => Finset.mem_erase.2
        ⟨s.vertex.injective.ne (i.succAbove_ne j), Finset.orderEmbOfFin_mem _ _ _⟩) y
    obtain ⟨b, hb⟩ := exists_boundary_eq_single_comp_sub s.toSingular (θ := ⟨θ, hc⟩) hface
    refine ⟨b, hb.trans ?_⟩
    rw [show s.toSingular.comp ⟨θ, hc⟩ = Simplex.toSingular (T := ofHomeomorph T.complex φ) s from
      ContinuousMap.ext hθ]
    rfl
  choose b hb using h
  refine ⟨∑ s, ((ε s : ℤˣ) : ℤ) • b s, ?_⟩
  rw [map_sum, signedChain, signedChain, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, hb, smul_sub, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- A point whose coordinates are those of a point of another pure triangulation, on vertices that
span simplices, lies on a facet. -/
theorem exists_mem_closedFace_of_apply_eq {Y : Type*} [TopologicalSpace Y] {S : TriangulationB Y}
    (hS : ∀ s ∈ S.faces, ∃ t : S.Simplex d, s ⊆ t.1)
    {ι : Fin S.numVertices → Fin T.numVertices} (hι : Function.Injective ι)
    (hmem : ∀ s ∈ S.faces, s.image ι ∈ T.faces) {y : S.complex.stdRealization}
    {y' : T.complex.stdRealization}
    (h : ∀ v, (y' : Fin T.numVertices → ℝ) (ι v) = (y : Fin S.numVertices → ℝ) v) :
    ∃ F : T.Simplex d, (y' : Fin T.numVertices → ℝ) ∈ closedFace F.1 := by
  classical
  obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 y.2
  obtain ⟨s', -, hys'⟩ := mem_iUnion₂.1 y'.2
  obtain ⟨t, ht⟩ := hS s hs
  refine ⟨⟨t.1.image ι, hmem _ t.2.1, (Finset.card_image_of_injective _ hι).trans t.2.2⟩,
    hys'.1, fun i hi => ?_⟩
  by_cases hr : i ∈ range ι
  · obtain ⟨v, rfl⟩ := hr
    rw [h]
    exact hys.2 v fun hv => hi (Finset.mem_image_of_mem ι (ht hv))
  · have h1 : ∑ i ∈ Finset.univ.image ι, (y' : Fin T.numVertices → ℝ) i = 1 := by
      rw [Finset.sum_image hι.injOn, Finset.sum_congr rfl fun v _ => h v]
      exact hys.1.2
    have h2 := Finset.sum_add_sum_compl (Finset.univ.image ι) (y' : Fin T.numVertices → ℝ)
    rw [h1, hys'.1.2] at h2
    refine (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hys'.1.1 j).1 (by linarith) i
      (Finset.mem_compl.2 fun hi' => hr ?_)
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hi'
    exact mem_range_self v

variable {m : ℕ} {M N : BordismB.ClosedOrientedManifold m} {W : BordismB M N}
  {τ : DefectTQFT.OrderedTriangulation M} {τ' : DefectTQFT.OrderedTriangulation N}

/-- The parametrisation `φ` of the bordism is of class `C¹` on the simplices of `t` and agrees with
`t` on all facets. -/
def IsMove (t : DefectTQFT.BordismTriangulation W τ τ')
    (φ : t.toTriangulation.complex.stdRealization ≃ₜ W.carrier) : Prop :=
  (ofHomeomorph t.toTriangulation.complex φ).IsOfClass (𝓡∂ (m + 1)) 1 ∧
    ∀ (F : t.toTriangulation.Simplex m) (y : t.toTriangulation.complex.stdRealization),
      (y : Fin t.toTriangulation.numVertices → ℝ) ∈ closedFace F.1 →
        φ y = t.toTriangulation.toHomeomorph y

variable {t : DefectTQFT.BordismTriangulation W τ τ'}
  {φ : t.toTriangulation.complex.stdRealization ≃ₜ W.carrier}

/-- **The signs of a move.**  A move keeps the signs of the top simplices. -/
theorem IsMove.isFundamentalCycle (h : IsMove t φ) : Manifold.IsFundamentalCycle W.orientation
    ((ofHomeomorph t.toTriangulation.complex φ).signedChain t.sign) := by
  obtain ⟨b, hb⟩ := exists_boundary_eq_signedChain_sub
    (exists_simplex_containing t.isOfClass (finrank_euclideanSpace_fin)) h.2 t.sign
  have := t.isFundamentalCycle.add_singularChainBoundary b hb.symm
  rwa [add_sub_cancel] at this

/-- A triangulated bordism after a move. -/
def moved (t : DefectTQFT.BordismTriangulation W τ τ')
    {φ : t.toTriangulation.complex.stdRealization ≃ₜ W.carrier} (h : IsMove t φ) :
    DefectTQFT.BordismTriangulation W τ τ' where
  toTriangulation := ofHomeomorph t.toTriangulation.complex φ
  isOfClass := h.1
  sign := t.sign
  isFundamentalCycle := h.isFundamentalCycle
  inVertex := t.inVertex
  outVertex := t.outVertex
  strictMono_inVertex := t.strictMono_inVertex
  strictMono_outVertex := t.strictMono_outVertex
  inVertex_mem := t.inVertex_mem
  outVertex_mem := t.outVertex_mem
  inVertex_apply y y' r hr hy := by
    obtain ⟨F, hF⟩ := exists_mem_closedFace_of_apply_eq
      (exists_simplex_containing τ.isOfClass finrank_euclideanSpace_fin)
      t.strictMono_inVertex.injective t.inVertex_mem hy
    exact (h.2 F y' hF).trans (t.inVertex_apply y y' r hr hy)
  outVertex_apply y y' r hr hy := by
    obtain ⟨F, hF⟩ := exists_mem_closedFace_of_apply_eq
      (exists_simplex_containing τ'.isOfClass finrank_euclideanSpace_fin)
      t.strictMono_outVertex.injective t.outVertex_mem hy
    exact (h.2 F y' hF).trans (t.outVertex_apply y y' r hr hy)

end FurtherNotions.DualGraph

end
