/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.ConjugationOrbit

/-!
# Smooth sections of orbit maps

For a smooth action of a compact Lie group the points of an orbit near a given one are moved to by
group elements that depend smoothly on the point.  So a smooth family of elements of one conjugacy
class is locally conjugated to a constant one by a smooth family.

## Main results

* `Manifold.exists_section_orbitMap`: the section.
* `LieGroup.exists_contMDiffAt_conj_eq`: the case of conjugation.
-/

open Set Function Module Filter Topology
open scoped Manifold ContDiff

universe u

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [CompactSpace G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] [T2Space M] [MulAction G M]
  [ContMDiffSMul I J ∞ G M]

variable (I J) in
/-- Near `c` the orbit map of `c` has a smooth section, defined on an open set. -/
theorem exists_section_orbitMap (c : M) :
    ∃ (O : Set M) (s : M → G), IsOpen O ∧ c ∈ O ∧ ContMDiffOn J I ∞ s O ∧ s c = 1 ∧
      ∀ z ∈ O ∩ MulAction.orbit G c, s z • c = z := by
  have hk := (Nat.sub_add_cancel
    (LinearMap.finrank_range_le (orbitMapDeriv I J c (1 : G)))).symm
  obtain ⟨e, B₁, B₂, O, T, hB₁, hB₂, hO, h1e, h1B, hB, he, hei, hT, hev, hconst⟩ :=
    exists_orbitMap_factorisation (I := I) (J := J) c rfl hk
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨U, hU, hUeq⟩ := exists_isOpen_image_orbitMap_eq
    (contMDiff_orbitMap (I := I) (J := J) c).continuous (e.isOpen_inter_preimage (hB₁.prod hB₂))
  have h1 := hev 1 h1e
  rw [one_smul] at h1
  have hc : c ∈ U := (hUeq.ge ⟨1, ⟨h1e, h1B⟩, one_smul G c⟩).1
  refine ⟨U ∩ (O ∩ T ⁻¹' B₂), fun z => e.symm ((e 1).1, T z),
    hU.inter (hT.continuousOn.isOpen_inter_preimage hO hB₂),
    ⟨hc, h1.1, show T c ∈ B₂ from h1.2 ▸ h1B.2⟩,
    hei.comp (contMDiffOn_const.prodMk_space (hT.mono fun z hz => hz.2.1))
      fun z hz => hB ⟨h1B.1, hz.2.2⟩, ?_, ?_⟩
  · beta_reduce
    rw [← h1.2, Prod.mk.eta, e.left_inv h1e]
  · rintro z ⟨hz, hzc⟩
    obtain ⟨g, ⟨hge, hgB⟩, rfl⟩ := hUeq.le ⟨hz.1, hzc⟩
    show e.symm ((e 1).1, T (g • c)) • c = g • c
    rw [← (hev g hge).2, hconst _ h1B.1 _ hgB.1 _ hgB.2, Prod.mk.eta, e.left_inv hge]

end Manifold

namespace LieGroup

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [CompactSpace G] [T2Space G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type*} [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} {W : Type*} [TopologicalSpace W] [ChartedSpace K W]

/-- A smooth family of elements of one conjugacy class of a compact Lie group is locally conjugated
to a constant one by a smooth family. -/
theorem exists_contMDiffAt_conj_eq {f : W → G} {w : W} (hf : ∀ᶠ v in 𝓝 w, ContMDiffAt J I ∞ f v)
    (hc : ∀ᶠ v in 𝓝 w, IsConj (f w) (f v)) :
    ∃ k : W → G, k w = 1 ∧ ∀ᶠ v in 𝓝 w, ContMDiffAt J I ∞ k v ∧ f v = k v * f w * (k v)⁻¹ := by
  let a : MulAction G G := MulAction.compHom G (ConjAct.toConjAct (G := G)).toMonoidHom
  let _ : SMul G G := a.toSMul
  have : ContMDiffSMul I I ∞ G G := contMDiffSMul_conj
  have : IsManifold I ∞ G := inferInstance
  obtain ⟨O, s, hO, hwO, hs, hs1, hsz⟩ := Manifold.exists_section_orbitMap (G := G) I I (f w)
  refine ⟨fun v => s (f v), hs1, ?_⟩
  filter_upwards [hf, hc, hf.self_of_nhds.continuousAt.eventually (hO.mem_nhds hwO)]
    with v hv hcv hvO
  obtain ⟨g, hg⟩ := isConj_iff.1 hcv
  exact ⟨(hs.contMDiffAt (hO.mem_nhds hvO)).comp v hv, (hsz _ ⟨hvO, g, hg⟩).symm⟩

end LieGroup
