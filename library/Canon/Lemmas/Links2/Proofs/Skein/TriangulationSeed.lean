/-
Quantum seeds of triangulations of a marked surface, in the proofs and officially.
-/
import Canon.Bridge.Proofs.MullerSkein.Bracelet.Core
import Canon.Bridge.Proofs.MullerSkein.Main
import Canon.Lemmas.Links2.Proofs.Cluster.QuantumSeed
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.SeedModel

/-!
# Quantum seeds of triangulations

The proofs read a quantum seed of a triangulated marked surface through links drawn on the surface.
Officially the variables of the seed are classes of tangles in the thickened surface. The skein
algebras are isomorphic, the link on an edge going to the class of the edge, and the seeds agree.

## Main results

* `Published2.Links.Skein.exists_forall_isSeedModel_iff`
-/

noncomputable section

open scoped Manifold ContDiff

namespace Published2.Links.Skein

open Canon.MarkedSurface _root_.Skein _root_.Skein.MullerSkein Published2.Links.Cluster

variable {M : Canon.MarkedSurface} {F κ : Type*} [Fintype F] [Fintype κ] [DecidableEq κ]

/-- Along an isomorphism of the skein algebras that sends the links on the edges to the classes of
the edges, the seeds of a triangulation agree. -/
theorem isSeedModel_iff {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {U : TopologicalSpace.Opens S}
    (hM : M.BoundaryMarked) (T : Canon.IdealTriangulation M) (Δ : Surface.IdealTriangulation U F κ)
    (hΔ : IsTriangulation o Δ) (σ : Fin T.numEdges ≃ κ) (eF : Fin T.numFaces ≃ F)
    (hside : ∀ f k, σ (T.side f k) = Δ.side (eF f) k) {R : Type*} [CommRing R] {v : Rˣ}
    (ψ : MullerAlgebra M R v →ₐ[R] MullerSkein o ((U : Set S)ᶜ) R (v ^ 2))
    (hedge : ∀ i L x, T.IsEdgeLink i L →
      (IsEdgeClass o v Δ (σ i) x ↔ x = ψ (MullerAlgebra.mk R v L)))
    {K : Type*} [DivisionRing K] [Algebra R K]
    (φ : MullerSkein o ((U : Set S)ᶜ) R (v ^ 2) →ₐ[R] K) (hφ : IsSkewFieldOfFractions φ.toRingHom)
    {ex : Finset κ} (Q : Canon.QuantumSeed v K ex) :
    T.IsSeedModel (φ.comp ψ) σ Q ↔ IsTriangulationSeed o v Δ φ (officialSeed Q) := by
  choose L hL using fun i => T.exists_isEdgeLink hM i
  have hint (i) : i ∈ T.gluing.interiorEdges ↔ ¬ Δ.IsBoundaryEdge (σ i) :=
    T.gluing.mem_interiorEdges_iff σ eF hside i
  have hB (i j) : T.gluing.clusterExchangeMatrix i j =
      Δ.exchangeMatrix (σ i) ⟨σ j, (hint j).1 j.2⟩ := by
    show -T.gluing.skewAdjacency i j = Δ.skewAdjacency (σ i) (σ j)
    rw [T.gluing.skewAdjacency_eq_neg_of_labelling σ eF hside, neg_neg]
    rfl
  have hΛ (i j) : T.gluing.orientationMatrix i j = Δ.orientationMatrix (σ i) (σ j) := by
    rw [T.gluing.orientationMatrix_eq_of_labelling σ eF hside]
    rfl
  constructor
  · intro h
    refine ⟨hΔ, hφ, fun e => ?_, fun x hx => ⟨fun e => ?_, fun i j hj hj' => ?_, ?_, fun e => ?_⟩⟩
    · obtain ⟨i, rfl⟩ := σ.surjective e
      exact ⟨_, (hedge i (L i) _ (hL i)).2 rfl⟩
    · obtain ⟨i, rfl⟩ := σ.surjective e
      rw [h.mem_iff, hint]
    · obtain ⟨i, rfl⟩ := σ.surjective i
      obtain ⟨j, rfl⟩ := σ.surjective j
      exact (h.exchangeMatrix_eq i ⟨j, (h.mem_iff j).1 hj'⟩ hj').trans (hB i _)
    · ext a b
      obtain ⟨i, rfl⟩ := σ.surjective a
      obtain ⟨j, rfl⟩ := σ.surjective b
      exact (h.compatibilityMatrix_eq i j).trans (hΛ i j)
    · obtain ⟨i, rfl⟩ := σ.surjective e
      exact (h.variable_eq i (L i) (hL i)).trans
        (congrArg φ ((hedge i (L i) _ (hL i)).1 (hx (σ i))).symm)
  · rintro ⟨-, -, hex, hall⟩
    choose x hx using hex
    obtain ⟨h1, h2, h3, h4⟩ := hall x hx
    refine ⟨fun j => (h1 (σ j)).trans (hint j).symm, fun j l hl => ?_, fun j l => ?_,
      fun i L hL => ?_⟩
    · exact (h2 (σ j) (σ l) ((h1 _).1 hl) hl).trans (hB j l).symm
    · exact (congrFun (congrFun h3 (σ j)) (σ l)).trans (hΛ j l).symm
    · exact (h4 (σ i)).trans (congrArg φ ((hedge i L _ hL).1 (hx (σ i))))

/-- **The quantum seeds of a triangulation agree.** Let the marked points of a surface lie on its
boundary, and let `Δ` be an official triangulation of the marked surface. There are a triangulation
of the proofs with the same edges and an isomorphism of the skein algebra of links with the official
skein algebra, which sends the links on an edge to the class of the edge. In every skew field of
fractions a quantum seed models the triangulation in the sense of the proofs exactly when it is the
official quantum seed of `Δ`. -/
theorem exists_forall_isSeedModel_iff (hM : M.BoundaryMarked)
    (Δ : Surface.IdealTriangulation M.punctured F κ)
    (hΔ : IsTriangulation (Manifold.Orientation.ofOther M.orientation) Δ) {R : Type*} [CommRing R]
    (v : Rˣ) :
    ∃ (T : Canon.IdealTriangulation M) (σ : Fin T.numEdges ≃ κ)
      (ψ : MullerAlgebra M R v →ₐ[R] MullerSkein (Manifold.Orientation.ofOther M.orientation)
        ((M.punctured : Set M.carrier)ᶜ) R (v ^ 2)),
      (∀ i, (T.edge i).inner = Subtype.val '' Δ.edgeSet (σ i)) ∧ Function.Bijective ψ ∧
      (∀ i L x, T.IsEdgeLink i L →
        (IsEdgeClass (Manifold.Orientation.ofOther M.orientation) v Δ (σ i) x ↔
          x = ψ (MullerAlgebra.mk R v L))) ∧
      ∀ {K : Type*} [DivisionRing K] [Algebra R K]
        (φ : MullerSkein (Manifold.Orientation.ofOther M.orientation)
          ((M.punctured : Set M.carrier)ᶜ) R (v ^ 2) →ₐ[R] K),
        IsSkewFieldOfFractions φ.toRingHom →
        ∀ {ex : Finset κ} (Q : Canon.QuantumSeed v K ex), T.IsSeedModel (φ.comp ψ) σ Q ↔
          IsTriangulationSeed (Manifold.Orientation.ofOther M.orientation) v Δ φ
            (officialSeed Q) := by
  obtain ⟨o', ho, hs⟩ := hΔ.2.2.2.1
  obtain ⟨T, σ, eF, hside, hface, hinner⟩ := Δ.exists_other ho hs
  obtain ⟨ψ, hψ, hψL⟩ := T.exists_bijective_algHom_liftValue hM v
  obtain ⟨hj, hinv⟩ := exists_inclusion_marked M
  have hbij : Function.Bijective (map hj R (v ^ 2)) :=
    ⟨Function.LeftInverse.injective (map_leftInverse hj hinv (fun _ => rfl) _),
      Function.RightInverse.surjective (map_leftInverse hinv hj (fun _ => rfl) _)⟩
  have hedge (i) (L : Link M) (x) (hL : T.IsEdgeLink i L) :
      IsEdgeClass (Manifold.Orientation.ofOther M.orientation) v Δ (σ i) x ↔
        x = (map hj R (v ^ 2)).comp ψ (MullerAlgebra.mk R v L) := by
    have key (y) (hy : IsEdgeClass (Manifold.Orientation.ofOther M.orientation) v Δ (σ i) y) :
        y = (map hj R (v ^ 2)).comp ψ (MullerAlgebra.mk R v L) := by
      obtain ⟨L', hL', rfl⟩ := Δ.exists_isEdgeLink_of_isEdgeClass hM ho hs σ eF hside hface
        (hasLiftExchange hM v) hj (fun _ => rfl) hy
      rw [AlgHom.comp_apply, hL.mk_eq_mk hL' hM v, hψL]
    refine ⟨key x, fun hx => ?_⟩
    obtain ⟨y, hy⟩ := Δ.exists_isEdgeClass v hΔ (σ i)
    rwa [hx, ← key y hy]
  exact ⟨T, σ, (map hj R (v ^ 2)).comp ψ, hinner, hbij.comp hψ, hedge, fun φ hφ _ Q =>
    isSeedModel_iff hM T Δ hΔ σ eF hside _ hedge φ hφ Q⟩

end Published2.Links.Skein

end
