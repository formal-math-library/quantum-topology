/-
The three changes of a crossing in the quotient of the four-manifold of a triangle.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.ConeManifold
import Canon.Lemmas.FurtherProofs.SkeinTriangle.CutCircuit
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TripleProjection

/-!
# The three changes of a crossing in the quotient

The plane less a torus and one level is the double cover of the three changes of a crossing,
branched along the surface.  So the times and places of the changes, with the cone angle `π` along
the surface, are part of the quotient of the four-manifold of a triangle by complex conjugation.

## Main result

* `FurtherProofs.SkeinTriangle.IsTripleCover.exists_innerMap`
-/

open Kirby (ProjectivePlane)
open FurtherProofs.InstantonKnot FurtherProofs.InstantonKnot.Circuit
open FurtherProofs.Orbifold (ConeManifold ConeStructure SmoothInvolution)
open scoped Manifold ContDiff ComplexConjugate Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.SkeinTriangle

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [T2Space Y]
  [IsManifold (𝓡 3) ∞ Y] {σ : Circle × ℂ → Y} (hσ : IsTube σ)
  {ι : SmoothInvolution (𝓡 3) Y} (hι : ∀ z w, ι.toFun (σ (z, w)) = σ (z⁻¹, conj w))

/-- The plane less a torus and one level. -/
private def openPlane : TopologicalSpace.Opens ProjectivePlane := ⟨cutPlane, isOpen_cutPlane⟩

/-- The plane less a torus and one level in the four-manifold. -/
private def inner (p : openPlane) : CutCircuit hσ := ⟨plane hσ ⟨p, p.2.1⟩, p.2.2⟩

private theorem isLocalDiffeomorph_inner :
    IsLocalDiffeomorph (𝓡 4) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (inner hσ) := by
  have h1 : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ fun p : openPlane => (⟨p, p.2.1⟩ : planePart) :=
    isLocalDiffeomorph_codRestrict_opens (isLocalDiffeomorph_subtype_val openPlane) planePart
      fun p => p.2.1
  have h2 : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ fun p : openPlane =>
      (⟨plane hσ ⟨p, p.2.1⟩, p.2.2⟩ : offLevel hσ) :=
    isLocalDiffeomorph_codRestrict_opens (fun p => (h1 p).comp _ _
      (isLocalDiffeomorph_plane hσ _)) (offLevel hσ) fun p => p.2.2
  exact fun p => (h2 p).comp _ _
    ((Orbifold.Remodel.diffeomorph fourChange _).symm.isLocalDiffeomorph _)

private theorem cutInvolution_inner (p : openPlane) : (cutInvolution hσ hι).toFun (inner hσ p) =
    inner hσ ⟨conjugate p, conjugate_mem_cutPlane p.2⟩ := Subtype.ext
  ((isConjugation_cutInvolution hσ hι (χ := (Diffeomorph.refl (𝓡 3) Y ∞).toPartialDiffeomorph)
    fun _ => rfl).apply_plane (x := inner hσ p) rfl rfl)

/-- Orbits in the plane. -/
private theorem orbit_inner_eq_iff {p q : openPlane} :
    (cutInvolution hσ hι).orbit (inner hσ p) = (cutInvolution hσ hι).orbit (inner hσ q) ↔
      (p : ProjectivePlane) = q ∨ (p : ProjectivePlane) = conjugate q := by
  have h1 (p q : openPlane) : inner hσ p = inner hσ q ↔ (p : ProjectivePlane) = q :=
    Subtype.ext_iff.trans ((injective_plane hσ).eq_iff.trans Subtype.ext_iff)
  rw [eq_comm, SmoothInvolution.orbit_eq_iff, cutInvolution_inner, h1, h1]

variable {h : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} {τ : Fin 3 → ℝ}
  {c : PartialDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ℝ Circle ∞} {Θ : ProjectivePlane → ℝ × ProjectivePlane}
  {β : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × EuclideanSpace ℝ (Fin 3))}

open Orbifold.OrbifoldSpace in
/-- Near each point the plane is the manifold over the times and places of the changes. -/
private theorem exists_openPartialHomeomorph_cover
    (hD : ∀ p ∈ cutPlane, D.IsCoverAt (𝓡 4) (tripleProj c Θ) p) (p : openPlane) :
    ∃ φ : OpenPartialHomeomorph openPlane
        (Cover 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D)), p ∈ φ.source ∧
      φ p = lift (X := ConeManifold D) (tripleProj c Θ p) ∧
      ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) ∞ φ φ.source ∧
      ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓡 4) ∞ φ.symm φ.target ∧
      ∀ u ∈ φ.source, proj (X := ConeManifold D) (φ u) = tripleProj c Θ u :=
  ((hD p p.2).comp (isLocalDiffeomorph_subtype_val openPlane p)).exists_openPartialHomeomorph
    (ConeManifold.isCoverAt _) (proj_lift (X := ConeManifold D) _) (by simp) rfl

variable [SecondCountableTopology Y]

/-- **The three changes of a crossing** in the quotient. -/
theorem IsTripleCover.exists_innerMap (hΘ : IsTripleCover h τ c Θ β) (hc : IsClock τ c)
    (hh : IsSaddleRadius h) (hD : ∀ p ∈ cutPlane, D.IsCoverAt (𝓡 4) (tripleProj c Θ) p) :
    ∃ i : OpenPartialHomeomorph (ConeManifold D) (cutInvolution hσ hι).OrbitSpace,
      i.source = univ ∧
      (∀ (x : CutCircuit hσ) (q : planePart), x.1 = plane hσ q →
        i (tripleProj c Θ q) = (cutInvolution hσ hι).orbit x) ∧
      ∀ x, ∃ e, Orbifold.OrbifoldSpace.IsLift (I := 𝓘(ℝ, ℝ).prod (𝓡 3))
        (I' := 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))) i x e := by
  let T (p : openPlane) : ConeManifold D := tripleProj c Θ p
  have hTs : Surjective T := fun x => by
    obtain ⟨p, hp, hpx⟩ := hΘ.exists_tripleProj_eq hc hh x
    exact ⟨⟨p, hp⟩, hpx⟩
  have hTc : Continuous T := continuous_iff_continuousAt.2 fun p =>
    (hΘ.contMDiffAt_tripleProj hc p.2).continuousAt.comp continuousAt_subtype_val
  have hTo : IsOpenMap T := isOpenMap_iff_nhds_le.2 fun p => by
    obtain ⟨φ, h1, h2, -, -, h3⟩ := exists_openPartialHomeomorph_cover hD p
    have h4 : T =ᶠ[𝓝 p] (Orbifold.OrbifoldSpace.proj : _ → ConeManifold D) ∘ φ := by
      filter_upwards [φ.open_source.mem_nhds h1] with u hu using (h3 u hu).symm
    rw [Filter.map_congr h4, ← Filter.map_map, φ.map_nhds_eq h1,
      Orbifold.OrbifoldSpace.isOpenMap_proj.map_nhds_eq
        Orbifold.OrbifoldSpace.continuous_proj.continuousAt, h3 p h1]
  let i (x : ConeManifold D) : (cutInvolution hσ hι).OrbitSpace :=
    (cutInvolution hσ hι).orbit (inner hσ (surjInv hTs x))
  have hi (p : openPlane) : i (T p) = (cutInvolution hσ hι).orbit (inner hσ p) :=
    (orbit_inner_eq_iff hσ hι).2 ((hΘ.tripleProj_eq_iff hc (Subtype.property _) p.2).1
      (surjInv_eq hTs (T p)))
  let _ := (cutInvolution hσ hι).mulAction
  have hq := (cutInvolution hσ hι).isFiniteQuotient
  have hiT : i ∘ T = (cutInvolution hσ hι).orbit ∘ inner hσ := funext hi
  have hie : Topology.IsOpenEmbedding i := .of_continuous_injective_isOpenMap
    ((hTo.isQuotientMap hTc hTs).continuous_iff.2 (hiT ▸ hq.continuous.comp
      (isLocalDiffeomorph_inner hσ).contMDiff.continuous))
    (fun x y h => by
      obtain ⟨p, rfl⟩ := hTs x
      obtain ⟨q, rfl⟩ := hTs y
      rw [hi, hi, orbit_inner_eq_iff] at h
      exact (hΘ.tripleProj_eq_iff hc p.2 q.2).2 h)
    (.of_comp hTc hTs (hiT ▸ hq.isOpenMap.comp (isLocalDiffeomorph_inner hσ).isOpenMap))
  have : Nonempty (ConeManifold D) := ⟨(0 : ℝ × EuclideanSpace ℝ (Fin 3))⟩
  refine ⟨hie.toOpenPartialHomeomorph i, rfl, fun x q hx => ?_, fun x => ?_⟩
  · have hq' : (q : ProjectivePlane) ∈ cutPlane := ⟨q.2, fun h => x.2 (by rw [hx, height_plane, h])⟩
    exact (hi ⟨q, hq'⟩).trans (congrArg _ (Subtype.ext hx.symm))
  · let y : CutCircuit hσ := @Orbifold.OrbifoldSpace.lift _ _ _ inferInstance _ _
      (𝓘(ℝ, ℝ).prod (𝓡 3)) (cutInvolution hσ hι).OrbitSpace _ _ (i x)
    have hy : (cutInvolution hσ hι).orbit y = i x := @Orbifold.OrbifoldSpace.proj_lift _ _ _
      inferInstance _ _ (𝓘(ℝ, ℝ).prod (𝓡 3)) (cutInvolution hσ hι).OrbitSpace _ _ (i x)
    obtain ⟨p, hp, rfl⟩ : ∃ p, inner hσ p = y ∧ T p = x := by
      obtain ⟨p, rfl⟩ := hTs x
      rw [hi] at hy
      obtain h1 | h1 := SmoothInvolution.orbit_eq_iff.1 hy.symm
      · exact ⟨p, h1.symm, rfl⟩
      · rw [cutInvolution_inner] at h1
        exact ⟨_, h1.symm, (hΘ.tripleProj_eq_iff hc (conjugate_mem_cutPlane p.2) p.2).2 (.inr rfl)⟩
    obtain ⟨φ, h1, h2, h3, h4, h5⟩ := exists_openPartialHomeomorph_cover hD p
    obtain ⟨Φ, h6, h7⟩ := isLocalDiffeomorph_inner hσ p
    have hs : Orbifold.OrbifoldSpace.IsSharp 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) :=
      ConeManifold.isSharp
    refine ⟨φ.symm.trans Φ.toOpenPartialHomeomorph, hs.isLift (cutInvolution hσ hι).isSharp
      ?_ ?_ ?_ ?_ ?_⟩
    · exact Φ.contMDiffOn_toFun.comp' h4
    · exact h3.comp' Φ.contMDiffOn_invFun
    · exact ⟨h2 ▸ φ.map_source h1, by
        show φ.symm (Orbifold.OrbifoldSpace.lift (T p)) ∈ Φ.source
        rw [← h2, φ.left_inv h1]
        exact h6⟩
    · show Φ (φ.symm (Orbifold.OrbifoldSpace.lift (T p))) = y
      rw [← h2, φ.left_inv h1, ← hp]
      exact (h7 h6).symm
    · intro u hu
      refine ⟨mem_univ _, ?_⟩
      show (cutInvolution hσ hι).orbit (Φ (φ.symm u)) = i (Orbifold.OrbifoldSpace.proj u)
      rw [← φ.right_inv hu.1, h5 _ (φ.map_target hu.1), φ.right_inv hu.1]
      exact (congrArg _ (h7 hu.2).symm).trans (hi _).symm

end FurtherProofs.SkeinTriangle
