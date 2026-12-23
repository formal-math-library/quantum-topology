/-
Paths of a bordism read in the level of a node of its interior.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Ends.Arc
import Canon.Lemmas.HandleCalculus.Proofs.Ends.Interior
import Canon.Lemmas.Manifold.InteriorPush

/-!
# Paths of a bordism read in the level

A path of a manifold with boundary is pushed into the interior with two given interior points
fixed.  So a path of a bordism, between any two points joined by given paths to crossed points of
the interior, is homotopic with fixed ends to those paths with the orbits to the level and a path
in the level between them.

## Main results

* `HandleCalculus.exists_homotopic_map_of_range_eq_interior`: paths read in the interior;
* `BordismB.exists_homotopic_orbitPath_level`: paths of a bordism read in the level.
-/

noncomputable section

open Set Filter Function Topology Canon
open scoped Manifold ContDiff unitInterval

namespace HandleCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace H S] [IsManifold J 1 S]
  {U : Type*} [TopologicalSpace U] {ι : U → S}

/-- A path of a manifold with boundary is, after paths to two interior points, homotopic with fixed
ends to a path of the interior. -/
theorem exists_homotopic_map_of_range_eq_interior (he : IsEmbedding ι)
    (hr : range ι = J.interior S) {a b : S} {u v : U} (γ : Path a b) (c₀ : Path a (ι u))
    (c₁ : Path b (ι v)) :
    ∃ δ : Path u v, γ.Homotopic ((c₀.trans (δ.map he.continuous)).trans c₁.symm) := by
  set q : Path (ι u) (ι v) := (c₀.symm.trans γ).trans c₁
  obtain ⟨h, hc, h0, hL, -, -, hK⟩ := Manifold.exists_interiorPush_fixing
    (L := {ι u, ι v}) ((Set.finite_singleton _).insert _).isClosed
    (show {ι u, ι v} ⊆ J.interior S from
      insert_subset (hr ▸ mem_range_self u) (singleton_subset_iff.2 (hr ▸ mem_range_self v)))
    (isCompact_range q.continuous)
  have hint : ∀ t, h (1, q t) ∈ range ι := fun t => hr ▸ hK _ (mem_range_self t)
  choose δf hδf using hint
  have hu : ι u ∈ ({ι u, ι v} : Set S) := .inl rfl
  have hv : ι v ∈ ({ι u, ι v} : Set S) := .inr rfl
  let δ : Path u v :=
    { toFun := δf
      continuous_toFun := he.continuous_iff.2 (by
        rw [show ι ∘ δf = fun t => h (1, q t) from funext hδf]
        exact hc.comp (continuous_const.prodMk q.continuous))
      source' := he.injective (by rw [hδf, q.source, hL _ _ hu])
      target' := he.injective (by rw [hδf, q.target, hL _ _ hv]) }
  have hδ : q.Homotopic (δ.map he.continuous) := ⟨
    { toFun := fun p => h (p.1, q p.2)
      continuous_toFun := hc.comp (continuous_fst.prodMk (q.continuous.comp continuous_snd))
      map_zero_left := fun s => h0 _
      map_one_left := fun s => (hδf s).symm
      prop' := fun t s hs => by
        rcases hs with rfl | rfl
        · change h (t, q 0) = q 0
          rw [q.source, hL _ _ hu]
        · change h (t, q 1) = q 1
          rw [q.target, hL _ _ hv] }⟩
  refine ⟨δ, Path.Homotopic.Quotient.exact ?_⟩
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    ← Path.Homotopic.Quotient.eq.2 hδ, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.mk_symm]
  simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl]
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans]

end HandleCalculus

namespace BordismB

open HandleCalculus HandleCalculus.Cerf

variable {M N : ClosedOrientedManifold 3} {W : BordismB M N} {U : Type} [TopologicalSpace U]
  [T2Space U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U] [IsManifold (𝓡 4) ∞ U] {ι : U → W.carrier}
  {E : Ends 4 U} {f : U → ℝ} {X : U → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → U → U} {Nd : Node U}

/-- **Paths of a bordism read in the level.**  Given paths from two points of a bordism to crossed
points of the interior, every path between the two is homotopic with fixed ends to the given
paths with the orbits to the level and a path in the level between. -/
theorem exists_homotopic_orbitPath_level (he : IsOpenEmbedding ι)
    (hr : range ι = (𝓡∂ 4).interior W.carrier) (hX : E.IsGradient f X) (hf : E.IsMorse f)
    (hN : IsFieldNode X φ Nd) (hs : E.IsStdCut Nd.cut) {a b : W.carrier} {u v : U}
    (hu : u ∈ IsFlowCut.crossed φ Nd.cut) (hv : v ∈ IsFlowCut.crossed φ Nd.cut) (γ : Path a b)
    (c₀ : Path a (ι u)) (c₁ : Path b (ι v)) :
    ∃ δ : Path (crossPoint φ Nd.cut u) (crossPoint φ Nd.cut v), (∀ t, δ t ∈ Nd.level) ∧
      γ.Homotopic ((c₀.trans ((((Ends.orbitPath hN.isFlow Nd.cut u).trans δ).trans
        (Ends.orbitPath hN.isFlow Nd.cut v).symm).map he.continuous)).trans c₁.symm) := by
  obtain ⟨δ₀, h₀⟩ := exists_homotopic_map_of_range_eq_interior he.isEmbedding hr γ c₀ c₁
  obtain ⟨δ, hδ, h⟩ := hX.exists_homotopic_orbitPath_level hf hN hs δ₀ hu hv
  exact ⟨δ, hδ, h₀.trans (((Path.Homotopic.refl c₀).hcomp
    (h.map ⟨ι, he.continuous⟩)).hcomp (Path.Homotopic.refl c₁.symm))⟩

end BordismB

end
