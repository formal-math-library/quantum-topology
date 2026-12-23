/-
Isotopies of three-manifolds inside the collar of a sphere.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Sphere
import Canon.Lemmas.HandleCalculus.Proofs.Isotopy.Extension
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Extension

/-!
# Moves along the collar of a sphere

Families of embeddings of a compact part of a collar inside the collar are followed by isotopies
of the manifold supported in the collar.  So a closed set off a sphere is pushed out of a wide
band, the parallel levels are isotopic, and a diffeomorphism which keeps the sphere is standard
near it after an isotopy.

## Main results

* `HandleCalculus.IsSphereChart.exists_isIsotopicToIdIn_family`
* `HandleCalculus.IsSphereChart.exists_isIsotopicToIdIn_stretch`
* `HandleCalculus.IsSphereChart.exists_isIsotopicToIdIn_level`
* `HandleCalculus.IsSphereChart.exists_isIsotopicToIdIn_shell`
-/

open Set Metric Filter Function Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

/-- The unit sphere of space. -/
private abbrev S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The reflection of the two-sphere in its last coordinate. -/
def flipSphere : S2 → S2 :=
  Canon.sphereIsometryMap (n := 2)
    (ℝ ∙ EuclideanSpace.single (2 : Fin 3) (1 : ℝ))ᗮ.reflection

/-- The reflection is smooth. -/
theorem contMDiff_flipSphere : ContMDiff (𝓡 2) (𝓡 2) ∞ flipSphere :=
  Canon.contMDiff_sphereIsometryMap _

/-- The reflection is an involution. -/
@[simp]
theorem flipSphere_flipSphere (v : S2) : flipSphere (flipSphere v) = v :=
  Subtype.ext ((ℝ ∙ EuclideanSpace.single (2 : Fin 3) (1 : ℝ))ᗮ.reflection_reflection v.1)

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] {c : S2 × ℝ → N}

namespace IsSphereChart

/-- A family of embeddings of a compact part of a collar in the collar is followed by an isotopy
of the manifold supported in the collar. -/
theorem exists_isIsotopicToIdIn_family (hc : IsSphereChart c) {G : ℝ × (S2 × ℝ) → S2 × ℝ}
    {O : Set (S2 × ℝ)} (hO : IsOpen O)
    (hG : ContMDiffOn (𝓘(ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ G
      (Icc (0 : ℝ) 1 ×ˢ O))
    {K : Set (S2 × ℝ)} (hK : IsCompact K) (hKO : K ⊆ O)
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (fun x => G (s, x)) K)
    (himm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ K,
      MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (fun y => G (s, y)) x ∧
        Injective (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (fun y => G (s, y)) x)) :
    ∃ h : N → N, Canon.IsIsotopicToIdIn (𝓡 3) (range c) h ∧
      ∀ x ∈ K, h (c (G (0, x))) = c (G (1, x)) := by
  refine Isotopy.exists_isIsotopicToIdIn_of_family (F := fun p => c (G p)) hO
    (hc.isLocalDiffeomorph.contMDiff.comp_contMDiffOn hG) hK hKO
    (fun s hs x hx y hy h => hinj s hs hx hy (hc.injective h)) (fun s hs x hx => ?_)
    hc.isOpenEmbedding.isOpen_range fun s _ x _ => mem_range_self _
  have hd := (hc.isLocalDiffeomorph (G (s, x))).contMDiffAt.mdifferentiableAt (n := ∞) (by simp)
  rw [show (fun y => c (G (s, y))) = c ∘ fun y => G (s, y) from rfl,
    mfderiv_comp x hd (himm s hs x hx).1]
  exact ((hc.isLocalDiffeomorph (G (s, x))).mfderivToContinuousLinearEquiv
    (by simp)).injective.comp (himm s hs x hx).2

/-- Stretching the parameter linearly is followed by an isotopy. -/
theorem exists_isIsotopicToIdIn_affine (hc : IsSphereChart c) {a b : ℝ} (ha : 0 < a) (R : ℝ) :
    ∃ h : N → N, Canon.IsIsotopicToIdIn (𝓡 3) (range c) h ∧
      ∀ v t, |t| ≤ R → h (c (v, t)) = c (v, a * t + b) := by
  let G : ℝ × (S2 × ℝ) → S2 × ℝ := fun p => (p.2.1, (1 - p.1 + p.1 * a) * p.2.2 + p.1 * b)
  have hG : ContMDiff (𝓘(ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ G := by
    have hs : ContMDiff (𝓘(ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ) ∞
        (fun p : ℝ × (S2 × ℝ) => p.1) := contMDiff_fst
    have ht : ContMDiff (𝓘(ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ) ∞
        (fun p : ℝ × (S2 × ℝ) => p.2.2) := contMDiff_snd.comp contMDiff_snd
    exact (contMDiff_fst.comp contMDiff_snd).prodMk
      ((((contMDiff_const.sub hs).add (hs.mul contMDiff_const)).mul ht).add
        (hs.mul contMDiff_const))
  have hpos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < 1 - s + s * a := fun s hs => by
    rcases hs.1.eq_or_lt with h | h
    · simp [← h]
    · have := mul_pos h ha
      linarith [hs.2]
  obtain ⟨h, hh, hhe⟩ := hc.exists_isIsotopicToIdIn_family isOpen_univ hG.contMDiffOn
    (isCompact_univ.prod (isCompact_Icc (a := -R) (b := R))) (subset_univ _)
    (fun s hs => ((lineReparam _ (s * b) (hpos s hs).ne').injective.injOn :))
    (fun s hs x _ => ⟨((lineReparam _ (s * b) (hpos s hs).ne').contMDiff x).mdifferentiableAt
      (by simp), (((lineReparam _ (s * b) (hpos s hs).ne').isLocalDiffeomorph
        x).mfderivToContinuousLinearEquiv (by simp)).injective⟩)
  refine ⟨h, hh, fun v t ht => ?_⟩
  simpa [G] using hhe (v, t) ⟨mem_univ v, abs_le.1 ht⟩

/-- A closed set off a sphere is pushed out of a wide band of it by an isotopy which fixes the
sphere. -/
theorem exists_isIsotopicToIdIn_stretch (hc : IsSphereChart c) {L : Set N} (hL : IsClosed L)
    (hLc : Disjoint L (core c)) :
    ∃ h : N → N, Canon.IsIsotopicToIdIn (𝓡 3) (range c) h ∧ (∀ v, h (c (v, 0)) = c (v, 0)) ∧
      Disjoint (h '' L) (c '' univ ×ˢ Icc (-3) 3) := by
  obtain ⟨u, w, hu, hw, hu1, hw0, huw⟩ := generalized_tube_lemma (isCompact_univ (X := S2))
    (isCompact_singleton (x := (0 : ℝ)))
    (hL.isOpen_compl.preimage hc.isOpenEmbedding.continuous) (by
      rintro ⟨v, t⟩ ⟨-, rfl : t = 0⟩
      exact fun h => disjoint_left.1 hLc h (mem_core c v))
  obtain ⟨δ, hδ, hδw⟩ := nhds_basis_closedBall.mem_iff.1 (hw.mem_nhds (hw0 rfl))
  obtain ⟨h, hh, hhe⟩ :=
    hc.exists_isIsotopicToIdIn_affine (a := 3 / δ) (b := 0) (by positivity) δ
  refine ⟨h, hh, fun v => by simpa using hhe v 0 (by simpa using hδ.le), disjoint_left.2 ?_⟩
  rintro _ ⟨x, hx, rfl⟩ ⟨⟨v, t⟩, ⟨-, ht⟩, hvt⟩
  have ht' : |t * δ / 3| ≤ δ := by
    rw [abs_div, abs_mul, abs_of_pos hδ, abs_of_pos (three_pos (α := ℝ)), div_le_iff₀ three_pos]
    nlinarith [abs_le.2 ht]
  have h1 : h (c (v, t * δ / 3)) = h x := by
    rw [hhe v _ ht', ← hvt]
    congr 2
    field_simp
    ring
  have hin : ((v, t * δ / 3) : S2 × ℝ) ∈ c ⁻¹' Lᶜ := huw ⟨hu1 (mem_univ v), hδw (by
    rw [mem_closedBall, Real.dist_eq, sub_zero]
    exact ht')⟩
  exact hin (hh.bijective.1 h1 ▸ hx)

/-- The parallel levels of a collar are isotopic. -/
theorem exists_isIsotopicToIdIn_level (hc : IsSphereChart c) (b : ℝ) :
    ∃ h : N → N, Canon.IsIsotopicToIdIn (𝓡 3) (range c) h ∧ ∀ v, h (c (v, 0)) = c (v, b) := by
  obtain ⟨h, hh, hhe⟩ := hc.exists_isIsotopicToIdIn_affine (a := 1) (b := b) one_pos 0
  exact ⟨h, hh, fun v => by simpa using hhe v 0 (by simp)⟩

end IsSphereChart

end HandleCalculus
