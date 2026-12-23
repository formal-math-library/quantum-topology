/-
Stabilisations of smooth Heegaard splittings exist and raise the genus by one.
-/
import Canon.Bridge.Proofs.Heegaard.SmoothExistence
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.Heegaard.Stable.TubeBend
import Canon.Lemmas.FurtherProofs.RationalSurgery.Manifold3.SmoothHeegaard

/-!
# Stabilisations of smooth splittings

About a point of the surface a bicollar of the first piece of a smooth splitting gives a copy of
space in which the pieces are the two half-spaces, so the splitting can be stabilised. Every
stabilisation is, up to a diffeomorphism, the pair of sides of a node of the next genus, hence a
smooth splitting of that genus.

## Main results

* `Bridge.exists_isStabilisation`: every smooth splitting can be stabilised.
* `Bridge.isSmoothHeegaardSplitting_of_isStabilisation`: a stabilisation of a splitting of genus
  `g` is one of genus `g + 1`.
-/

open Set Metric Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.Bridge

open _root_.Bridge
open FurtherProofs.RationalSurgery
open Canon _root_.Manifold3

@[reducible] private def E2 := EuclideanSpace ℝ (Fin 2)

@[reducible] private def E3 := EuclideanSpace ℝ (Fin 3)

/-- Space as the product of the plane of the first two coordinates and the line of the third. -/
def planeTimesLine : E3 ≃ₘ⟮𝓡 3, (𝓡 2).prod 𝓘(ℝ)⟯ E2 × ℝ where
  toFun q := (!₂[q 0, q 1], q 2)
  invFun z := !₂[z.1 0, z.1 1, z.2]
  left_inv q := by
    ext i
    fin_cases i <;> simp
  right_inv z := by
    refine Prod.ext (PiLp.ext fun i => ?_) (by simp)
    fin_cases i <;> simp
  contMDiff_toFun := by
    refine ContMDiff.prodMk ?_ ?_ <;> refine ContDiff.contMDiff ?_
    · rw [contDiff_euclidean]
      intro i
      fin_cases i <;> simp <;> fun_prop
    · fun_prop
  contMDiff_invFun := by
    have h : ContDiff ℝ ∞ fun z : E2 × ℝ => (!₂[z.1 0, z.1 1, z.2] : E3) := by
      rw [contDiff_euclidean]
      intro i
      fin_cases i <;> simp <;> fun_prop
    exact h.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)

/-- A surface has a copy of the plane in it. -/
theorem exists_plane {S : Type*} [TopologicalSpace S] [ChartedSpace E2 S] [IsManifold (𝓡 2) ∞ S]
    (p : S) : ∃ a : E2 → S, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ a ∧ Injective a := by
  set c := chartAt E2 p
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 c.open_target (c p) (mem_chart_target E2 p)
  set b := OpenPartialHomeomorph.univBall (c p) r
  have hbs : b.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hbt : b.target = ball (c p) r := OpenPartialHomeomorph.univBall_target _ hr
  have hmem : ∀ v, b v ∈ c.target := fun v => hsub (hbt ▸ b.map_source (hbs ▸ mem_univ v))
  refine ⟨c.symm ∘ b, fun v => IsLocalDiffeomorphAt.comp (𝓡 2) S ?_
    (Manifold.isLocalDiffeomorphAt_chart_symm (IsManifold.chart_mem_maximalAtlas p) (hmem v)),
    fun v w hvw => b.injOn (hbs ▸ mem_univ v) (hbs ▸ mem_univ w)
      (c.symm.injOn (hmem v) (hmem w) hvw)⟩
  exact ⟨{ toPartialEquiv := b.toPartialEquiv
           open_source := b.open_source
           open_target := b.open_target
           contMDiffOn_toFun := OpenPartialHomeomorph.contDiff_univBall.contMDiff.contMDiffOn
           contMDiffOn_invFun := hbt ▸
             OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn },
    hbs ▸ mem_univ v, fun _ _ => rfl⟩

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  [ConnectedSpace M] {g : ℕ} {H₁ H₂ : Set M}

omit [ConnectedSpace M] in
/-- Every smooth Heegaard splitting can be stabilised, with any admissible profile. -/
theorem exists_isStabilisation (h : IsSmoothHeegaardSplitting g H₁ H₂) :
    ∃ K₁ K₂, IsStabilisation H₁ H₂ K₁ K₂ := by
  obtain ⟨u, hu⟩ := exists_isSideBicollar_of_isSmoothHandlebody h.isSmoothHandlebody_fst
  obtain ⟨p⟩ : Nonempty (defectFunction g).ZeroSet := by
    obtain ⟨x, hx⟩ := h.isHeegaardSplitting.isConnected_inter.nonempty
    rw [h.inter_eq_frontier_fst, hu.frontier_eq] at hx
    exact ⟨hx.choose⟩
  obtain ⟨a, ha, hai⟩ := exists_plane p
  set φ : E3 → M := fun q => u (Prod.map a id (planeTimesLine q))
  have hφ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ := fun q =>
    ((planeTimesLine.isLocalDiffeomorph q).comp _ _
      ((ha.prodMap (Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph) _)).comp _ _
      (hu.isLocalDiffeomorph _)
  have hinj : Injective φ :=
    hu.injective.comp ((hai.prodMap injective_id).comp planeTimesLine.injective)
  have h1 : ∀ q, φ q ∈ H₁ ↔ q 2 ≤ 0 := fun q => hu.mem_iff _ _
  have h12 : ∀ q, φ q ∈ H₁ ∩ H₂ ↔ q 2 = 0 := fun q => by
    rw [h.inter_eq_frontier_fst, hu.frontier_eq]
    refine ⟨fun ⟨s, hs⟩ => (congrArg Prod.snd (hu.injective hs)).symm,
      fun hq => ⟨a !₂[q 0, q 1], ?_⟩⟩
    show u (a !₂[q 0, q 1], 0) = u (a !₂[q 0, q 1], q 2)
    rw [hq]
  obtain ⟨hμ, hanti, hμ0, hμz⟩ := HeegaardStable.standardProfile_spec
  refine ⟨_, _, φ, _, hμ, hanti, hμ0, hμz, hφ, hinj, Set.ext h1, Set.ext fun q => ?_, rfl, rfl⟩
  rw [mem_preimage, mem_ofPred_eq]
  constructor
  · intro hq
    by_contra! hlt
    exact hlt.ne ((h12 q).1 ⟨(h1 q).2 hlt.le, hq⟩)
  · intro hq
    rcases hq.lt_or_eq with hlt | heq
    · exact (h.union_eq_univ.ge (mem_univ _)).resolve_left fun h' => ((h1 q).1 h').not_gt hlt
    · exact ((h12 q).2 heq.symm).2

/-- A stabilisation of a smooth Heegaard splitting of genus `g` of a closed orientable manifold is
one of genus `g + 1`. -/
theorem isSmoothHeegaardSplitting_of_isStabilisation [CompactSpace M]
    (o : Manifold.Orientation (𝓡 3) M) {K₁ K₂ : Set M}
    (h : IsSmoothHeegaardSplitting g H₁ H₂) (hs : IsStabilisation H₁ H₂ K₁ K₂) :
    IsSmoothHeegaardSplitting (g + 1) K₁ K₂ := by
  obtain ⟨P, ⟨Φ⟩⟩ := exists_closedOrientedManifold_diffeomorph o
  have : ConnectedSpace P.carrier :=
    Φ.toHomeomorph.symm.surjective.connectedSpace Φ.toHomeomorph.symm.continuous
  obtain ⟨N, d, hN, hd₁, hd₂⟩ :=
    Stable.exists_node_of_isStabilisation (h.image Φ.symm) (hs.image Φ.symm)
  have key := ((isSmoothHeegaardSplitting_node N).image d).image Φ
  rw [hN, hd₁, hd₂] at key
  simpa [image_image] using key

end FurtherProofs.RationalSurgery.Bridge

end
