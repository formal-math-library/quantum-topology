/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CassonGordon.Filling.OrbitSurface
import Canon.Lemmas.Covering.SimplyConnectedSubset
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.PatternMap
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.PatternTrack
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.SurfaceIsotopy
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Slide.Isotopy

/-!
# Isotopic triangles of regions

The triangles of a regular region are isotopic to others with the same gluing if their sides are
homotopic along the ways of their corners, and if the union of the triangles has no spheres.

## Main results

* `FurtherTheorems.GraphHQFT.Region.IsRegular.nonempty_rimIsotopy`
-/

open Function Set HQFT DefectTQFT
open scoped Manifold unitInterval

universe v'

noncomputable section

namespace FurtherTheorems.GraphHQFT.Region

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : Region X x}

/-- The union of the triangles of a regular region is a closed surface. -/
theorem IsRegular.exists_homeomorph (hP : P.IsRegular) :
    ∃ M : BordismB.ClosedOrientedManifold 2, Nonempty (M.carrier ≃ₜ P.rim) := by
  obtain ⟨D⟩ := hP.nonempty_model
  have : IsEmpty (toClosedSurface D.bare.xBase₁).carrier := D.isEmpty_out
  exact ⟨_, ⟨(Homeomorph.sumEmpty _ _).symm.trans D.endsHomeomorph⟩⟩

/-- Its components have a genus. -/
theorem IsRegular.exists_isOfType (hP : P.IsRegular) (q : P.rim) :
    ∃ g, Surface.IsOfType (connectedComponent q) g 0 0 := by
  obtain ⟨M, ⟨e⟩⟩ := hP.exists_homeomorph
  obtain ⟨g, hg⟩ := Knot.CassonGordon.exists_isOfType_connectedComponent M.orientation (e.symm q)
  have h := e.image_connectedComponentIn (mem_univ (e.symm q))
  rw [image_univ, e.range_coe, connectedComponentIn_univ, connectedComponentIn_univ,
    e.apply_symm_apply] at h
  exact ⟨g, hg.of_homeomorph ((e.image _).trans (Homeomorph.setCongr h))⟩

/-- **Triangles of a regular region that are glued where those of another one are** have a
homeomorphic union. -/
theorem IsRegular.exists_rimHomeomorph {X' : Type*} [TopologicalSpace X'] {x' : X'}
    {P' : Region X' x'} (hP : P.IsRegular) (hP' : P'.IsRegular) (ι : P.Index ≃ P'.Index)
    (h : ∀ i q i' q', P.face i q = P.face i' q' → P'.face (ι i) q = P'.face (ι i') q') :
    ∃ e : P.rim ≃ₜ P'.rim, ∀ i q, e (P.rimFace i q) = P'.rimFace (ι i) q := by
  obtain ⟨n, ν, positive, mate, H⟩ := hP.isClosedPattern
  obtain ⟨n', ν', positive', mate', H'⟩ := hP'.isClosedPattern
  have hf : ∀ i, P'.face (ι (ν (((ν'.trans ι.symm).trans ν.symm) i))) = P'.face (ν' i) :=
    fun i => by simp
  obtain ⟨e, he⟩ := (H.renumber ((ν'.trans ι.symm).trans ν.symm)).exists_homeomorph H'
    fun i q i' q' e => Subtype.ext ((DFunLike.congr_fun (hf i) q).symm.trans
      ((h _ _ _ _ (congrArg Subtype.val e)).trans (DFunLike.congr_fun (hf i') q')))
  refine ⟨e, fun i q => ?_⟩
  obtain ⟨j, rfl⟩ := (ν'.trans ι.symm).surjective i
  simpa using he j q

/-- A closed surface without genus has no loops. -/
theorem _root_.Surface.IsOfType.subsingleton_fundamentalGroup {S : Type*} [TopologicalSpace S]
    {q : S} (h : Surface.IsOfType (connectedComponent q) 0 0 0) :
    Subsingleton (FundamentalGroup S q) := by
  obtain ⟨e₁⟩ := h.nonempty_homeomorph_closedModel
  obtain ⟨e₂⟩ := (Surface.isOfType_of_homeomorph_standard
    (Homeomorph.setCongr Surface.standard_zero_eq_sphere.symm)).nonempty_homeomorph_closedModel
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have hs : IsSimplyConnected (connectedComponent q) :=
    (e₁.trans e₂.symm).toHomotopyEquiv.simplyConnectedSpace
  refine ⟨fun a b => ?_⟩
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective a
  obtain ⟨p', rfl⟩ := Path.Homotopic.Quotient.mk_surjective b
  have hp : ∀ (p : Path q q) t, p t ∈ connectedComponent q := fun p t =>
    (isPreconnected_range p.continuous).subset_connectedComponent ⟨0, p.source⟩ (mem_range_self t)
  exact Path.Homotopic.Quotient.eq.2
    (Path.Homotopic.of_forall_mem_of_isSimplyConnected hs p p' (hp p) (hp p'))

/-- **The triangles of a regular region without spheres are isotopic to others** with the same
gluing if their sides are homotopic along ways of the corners off the graph. -/
theorem IsRegular.nonempty_rimIsotopy (hP : P.IsRegular)
    (hπ : ∀ q : P.rim, Nontrivial (FundamentalGroup P.rim q))
    {f : P.Index → C(stdSimplex ℝ (Fin 3), P.around.W)} {η : ∀ q, Path (P.map q) x}
    (e : P.rim ≃ₜ P.rim) (he : ∀ i q, f i q = e (P.rimFace i q)) (τ : ∀ q, Path q (e q))
    (hτ : ∀ i l l',
      ∃ p : Path (P.rimFace i (stdSimplex.vertex l)) (P.rimFace i (stdSimplex.vertex l')),
      (∃ p₀ : Path (stdSimplex.vertex l : stdSimplex ℝ (Fin 3)) (stdSimplex.vertex l'),
        p = p₀.map (P.rimFace i).continuous) ∧
      (p.trans (τ _)).Homotopic ((τ _).trans (p.map e.continuous)))
    (hη : ∀ i l, ∃ (h : P.face i (stdSimplex.vertex l) ∉ P.graph)
      (h' : f i (stdSimplex.vertex l) ∉ P.graph) (p : Path (⟨_, h⟩ : ↥P.graphᶜ) ⟨_, h'⟩),
      (∀ t, (τ (P.rimFace i (stdSimplex.vertex l)) t : P.around.W) = p t) ∧
        (P.path ⟨_, h⟩).Homotopic ((p.map P.map.continuous).trans (η ⟨_, h'⟩))) :
    Nonempty (P.RimIsotopy f η) := by
  obtain ⟨M, ⟨k⟩⟩ := hP.exists_homeomorph
  obtain ⟨n, ν, positive, mate, H⟩ := hP.isClosedPattern
  have : LocallyConnectedSpace M.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  have : LocallyConnectedSpace P.rim := k.symm.isOpenEmbedding.locallyConnectedSpace
  obtain ⟨δ, hδ, hδ'⟩ := exists_isTrack (fun q => by
    obtain ⟨B, hB, hqB, -, hB'⟩ := ChartedSpace.exists_simplyConnectedSpace_subset
      (EuclideanSpace ℝ (Fin 2)) isOpen_univ (mem_univ (k.symm q))
    refine ⟨k '' B, k.isOpenMap _ hB, ⟨_, hqB, k.apply_symm_apply q⟩, ?_⟩
    have := hB'
    exact (k.image B).symm.toHomotopyEquiv.simplyConnectedSpace) H ⟨e, e.continuous⟩
      (fun q => .mk (τ q)) fun i l l' => by
      obtain ⟨p, hp, h⟩ := hτ (ν i) l l'
      exact ⟨p, hp, Path.Homotopic.Quotient.eq.2 h⟩
  obtain ⟨F, hF, hF'⟩ := exists_isotopy_of_isTrack (fun q => by
    obtain ⟨g, hg⟩ := hP.exists_isOfType q
    refine ⟨g, Nat.one_le_iff_ne_zero.2 ?_, hg⟩
    rintro rfl
    have := hg.subsingleton_fundamentalGroup
    exact not_subsingleton _ this) e.bijective hδ
  refine ⟨⟨F, F.apply_zero, hF, fun i q => ?_, fun i l => ?_⟩⟩
  · exact (he i q).trans (congrArg Subtype.val (F.apply_one _).symm)
  · obtain ⟨h, h', p, hp, hη⟩ := hη i l
    obtain ⟨i, rfl⟩ := ν.surjective i
    obtain ⟨K⟩ := Path.Homotopic.Quotient.eq.1 ((hF' _).trans (hδ' i l))
    exact ⟨h, h', p, K, K.apply_zero, fun t => (congrArg Subtype.val (K.apply_one t)).trans (hp t),
      fun s => ⟨(K.source s).trans (K.source 0).symm, (K.target s).trans (K.target 0).symm⟩, hη⟩

end FurtherTheorems.GraphHQFT.Region

end
