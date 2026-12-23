/-
Charts of a marked surface at its marked points, and motions near these points.
-/
import Canon.Lemmas.Export.Skein.HoledSurface
import Canon.Lemmas.Links2.Proofs.ArcIsotopy.Homotopy
import Canon.Lemmas.Manifold.BallChart
import Canon.Lemmas.Manifold.ImplantDiffeotopy
import Canon.Lemmas.MixedLemmas.Skein.EndChartsExist

/-!
# Charts at the marked points

Every marked point of a marked surface is the origin of a plane, or of a half-plane, which is
embedded in the surface near the point and has no other marked points.  Families of diffeomorphisms
of the plane or half-plane with compact support that fix the origin give motions of the surface.

## Main definitions and results

* `Published2.Links.ArcIsotopy.IsEndChart`: the embedded planes and half-planes.
* `Published2.Links.ArcIsotopy.exists_isEndChart_plane`,
  `Published2.Links.ArcIsotopy.exists_isEndChart_halfPlane`: they exist.
* `Published2.Links.ArcIsotopy.IsEndChart.exists_isMotion`: the motions.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Published2.Links.ArcIsotopy

open Skein.RelFibred (halfPoint)

variable {S : Canon.MarkedSurface} {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]

variable (S J) in
/-- An **end chart**: an embedding `q` of a surface `N` in the set `U` of the marked surface for
which the point `o` is the only one at a marked point. -/
structure IsEndChart (q : N → S.carrier) (o : N) (U : Set S.carrier) : Prop where
  isLocalDiffeomorph : IsLocalDiffeomorph J (𝓡∂ 2) ∞ q
  injective : Injective q
  mem_marked_iff : ∀ z, q z ∈ S.marked ↔ z = o
  mem : ∀ z, q z ∈ U

/-- A neighbourhood of a marked point without other marked points. -/
private theorem exists_isOpen_marked {p : S.carrier} (hp : p ∈ S.marked) {U : Set S.carrier}
    (hU : IsOpen U) (hpU : p ∈ U) :
    ∃ V ⊆ U, IsOpen V ∧ p ∈ V ∧ ∀ x ∈ V, x ∈ S.marked ↔ x = p :=
  ⟨U \ (S.marked \ {p}), sdiff_subset,
    hU.sdiff (S.marked.finite_toSet.sdiff (t := {p})).isClosed, ⟨hpU, fun h => h.2 rfl⟩,
    fun _ hx => ⟨fun h => by_contra fun hne => hx.2 ⟨h, hne⟩, fun h => h ▸ hp⟩⟩

/-- Every inner marked point is the origin of an embedded plane. -/
theorem exists_isEndChart_plane {p : S.carrier} (hp : p ∈ S.marked)
    (hi : (𝓡∂ 2).IsInteriorPoint p) {U : Set S.carrier} (hU : IsOpen U) (hpU : p ∈ U) :
    ∃ q : ℂ → S.carrier, IsEndChart S 𝓘(ℝ, ℂ) q 0 U ∧ q 0 = p := by
  obtain ⟨V, hVU, hV, hpV, hVm⟩ := exists_isOpen_marked hp hU hpU
  obtain ⟨ψ, hψ, hψ0, hψd⟩ := Export.exists_planeEmbedding hi
  let L : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  have hc : Continuous fun z => ψ (L z) := hψ.continuous.comp L.continuous
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hV.preimage hc) 0
    (show ψ (L 0) ∈ V by rwa [map_zero, hψ0])
  let φ := OpenPartialHomeomorph.univBall (0 : ℂ) r
  have hφ : ∀ z, φ z ∈ Metric.ball (0 : ℂ) r := fun z => by
    rw [← OpenPartialHomeomorph.univBall_target (0 : ℂ) hr]
    exact φ.map_source (by simp [φ])
  have hφi : Injective φ := fun x y h => φ.injOn (by simp [φ]) (by simp [φ]) h
  have hinj : Injective fun z => ψ (L (φ z)) := hψ.injective.comp (L.injective.comp hφi)
  have h0 : ψ (L (φ 0)) = p := by
    rw [show φ 0 = 0 from OpenPartialHomeomorph.univBall_apply_zero 0 r, map_zero, hψ0]
  refine ⟨fun z => ψ (L (φ z)), ⟨fun z => ?_, hinj, fun z => ?_, fun z => hVU (hball (hφ z))⟩, h0⟩
  · have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ z :=
      (Manifold.partialDiffeomorphUnivBall 0 hr).isLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
        (by simp [Manifold.partialDiffeomorphUnivBall])
    have h2 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ L (φ z) :=
      L.toDiffeomorph.isLocalDiffeomorph (φ z)
    exact (h1.comp _ _ h2).comp _ _ (hψd _)
  · rw [hVm _ (hball (hφ z)), ← h0]
    exact hinj.eq_iff

/-- Every marked boundary point is the origin of an embedded half-plane. -/
theorem exists_isEndChart_halfPlane {p : S.carrier} (hp : p ∈ S.marked)
    (hb : (𝓡∂ 2).IsBoundaryPoint p) {U : Set S.carrier} (hU : IsOpen U) (hpU : p ∈ U) :
    ∃ q : EuclideanHalfSpace 2 → S.carrier,
      IsEndChart S (𝓡∂ 2) q (halfPoint 0 0) U ∧ q (halfPoint 0 0) = p := by
  obtain ⟨V, hVU, hV, hpV, hVm⟩ := exists_isOpen_marked hp hU hpU
  obtain ⟨κ, hκ, hκt, hκs, hκ0⟩ := MixedLemmas.Skein.exists_isSmoothChart_target_eq_univ hb hV hpV
  have hmem : ∀ z, z ∈ κ.symm.source := fun z => hκt.ge (mem_univ z)
  have hinj : Injective κ.symm := fun z w h => κ.symm.injOn (hmem z) (hmem w) h
  have hV' : ∀ z, κ.symm z ∈ V := fun z => (hκs (κ.map_target (hmem z))).2
  refine ⟨κ.symm, ⟨fun z => ⟨⟨κ.symm.toPartialEquiv, κ.symm.open_source, κ.symm.open_target, hκ.2,
    hκ.1⟩, hmem z, eqOn_refl _ _⟩, hinj, fun z => ?_, fun z => hVU (hV' z)⟩, hκ0⟩
  rw [hVm _ (hV' z), ← hκ0]
  exact hinj.eq_iff

/-- The inner points of an embedded half-plane. -/
theorem IsEndChart.isInteriorPoint_iff {q : EuclideanHalfSpace 2 → S.carrier} {o : _}
    {U : Set S.carrier} (hq : IsEndChart S (𝓡∂ 2) q o U) (z : EuclideanHalfSpace 2) :
    (𝓡∂ 2).IsInteriorPoint (q z) ↔ 0 < z.1 0 := by
  rw [← (hq.isLocalDiffeomorph z).isInteriorPoint_iff (by simp),
    ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint,
    Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero (mem_chart_source _ z)]
  exact ⟨fun h => lt_of_le_of_ne z.2 (Ne.symm h), fun h => h.ne'⟩

namespace IsEndChart

variable {q : N → S.carrier} {o : N} {U : Set S.carrier} (hq : IsEndChart S J q o U)
include hq

/-- End charts are open embeddings. -/
theorem isOpenEmbedding : IsOpenEmbedding q :=
  .of_continuous_injective_isOpenMap hq.isLocalDiffeomorph.contMDiff.continuous hq.injective
    hq.isLocalDiffeomorph.isOpenMap

/-- **Motions near a marked point** from families of diffeomorphisms of the plane or half-plane. -/
theorem exists_isMotion {C : Set N} (hC : IsCompact C) {k l : ℝ → N → N}
    (hk : ContMDiff (𝓘(ℝ, ℝ).prod J) J ∞ fun p : ℝ × N => k p.1 p.2)
    (hl : ContMDiff (𝓘(ℝ, ℝ).prod J) J ∞ fun p : ℝ × N => l p.1 p.2)
    (hkl : ∀ s z, k s (l s z) = z) (hlk : ∀ s z, l s (k s z) = z)
    (h0 : ∀ z, k 0 z = z) (hfix : ∀ s, ∀ z ∉ C, k s z = z) (ho : ∀ s, k s o = o) :
    ∃ Ξ : ℝ → S.carrier ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ S.carrier, IsMotion Ξ ∧
      (∀ s z, Ξ s (q z) = q (k s z)) ∧ ∀ s, ∀ x ∉ U, Ξ s x = x := by
  have : Nonempty N := ⟨o⟩
  obtain ⟨Ξ, h1, h2, h3, h4⟩ := Manifold.exists_diffeomorph_family_implant hq.injective
    hq.isLocalDiffeomorph hC hk hl hkl hlk h0 hfix
  refine ⟨Ξ, ⟨h1, h2, fun s x hx => ?_⟩, h3, fun s x hx => h4 s x ?_⟩
  · by_cases hxC : x ∈ q '' C
    · obtain ⟨z, -, rfl⟩ := hxC
      rw [h3, (hq.mem_marked_iff z).1 hx, ho]
    · exact h4 s x hxC
  · rintro ⟨z, -, rfl⟩
    exact hx (hq.mem z)

end IsEndChart

end Published2.Links.ArcIsotopy

end
