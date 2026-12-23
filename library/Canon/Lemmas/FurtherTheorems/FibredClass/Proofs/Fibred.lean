/-
The real classes in the open cone over a fibred face are fibred.
-/
import Canon.Lemmas.FurtherTheorems.FibredClass.LevelMap
import Canon.Lemmas.FurtherTheorems.FibredClass.Proofs.Growth
import Canon.Lemmas.FurtherTheorems.FibredClass.Proofs.OrientedReturn
import Canon.Lemmas.FurtherTheorems.FibredClass.Proofs.PiecesGrow
import Canon.Lemmas.FurtherTheorems.FibredClass.Proofs.RisingLift
import Canon.Lemmas.FurtherTheorems.FibredClass.Proofs.SetupCover
import Canon.Lemmas.FurtherTheorems.FibredClass.Proofs.SetupFibre
import Canon.Lemmas.FurtherTheorems.FibredClass.ReturnLift

/-!
# Classes over a fibred face

Let `v` be a real class in the open cone over a fibred face of a 3-manifold.  It is a positive
multiple of an integral fibred class `φ` and a combination of other integral classes over the face.
The monodromy of `φ` is isotopic to a homeomorphism of the fibre which is made of maps of finite
order and of stretched maps.  Along its orbits in the universal covering the heights of `v` rise, so
`v` is fibred.

## Main result

* `FurtherTheorems.FibredClass.isFibred_of_mem_openConeOver`
-/

open Set Manifold3
open scoped Manifold ContDiff
open Homeomorph (IsotopicThrough)

namespace FurtherTheorems.FibredClass

/-- **Every real class in the open cone over a fibred face is fibred.** -/
theorem isFibred_of_mem_openConeOver {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [ConnectedSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] {x₀ : N}
    {p : Seminorm ℝ (RealFirstCohomology N x₀)} {F : Set (RealFirstCohomology N x₀)}
    (hF : IsFibredFace p F) {v : RealFirstCohomology N x₀} (hv : v ∈ Seminorm.openConeOver F) :
    IsFibred v := by
  obtain ⟨hp, ⟨o⟩, hFtop, -⟩ := id hF
  -- the class as a combination of integral classes
  obtain ⟨X, φ, ι, _, β, m, ε, c, hX, htan, hφ, hφF, hXφ, hm, hε, hc, hvβ, hβ⟩ :=
    exists_eq_smul_add_sum hF hv
  -- the flow on the manifold and on its universal covering
  obtain ⟨f, Θ, hf, hfφ, hfX, hΘ, hΘ0, hΘadd, hΘf⟩ := hXφ.exists_unitSpeed hX htan
  obtain ⟨Y, _, Γ, _, _, π, _, _, _, _, hπ⟩ := exists_universalCovering N
  obtain ⟨L, hL⟩ := Circle.exists_lift_of_simplyConnected (f.comp π)
  obtain ⟨Φ, hΦπ, hΦL, hΦg⟩ := exists_flow_lift hπ.isCoveringMap hΘ.continuous hΘ0 hΘadd hΘf hL
  have := hπ.toContinuousConstSMul
  have hΦΓ : ∀ t (γ : Γ) y, Φ t (γ • y) = γ • Φ t y := fun t γ =>
    hΦg (Homeomorph.smul γ) (fun y => hπ.map_smul γ) t
  -- the fibre, its covering and the lifted return map
  obtain ⟨_, _, hιs, hfac, ⟨oS⟩, h₀, hh₀⟩ := exists_smooth_fibre o hf hΘ hΘ0 hΘadd hΘf 1
  obtain ⟨_, g, n, hS, hgn⟩ := exists_isOfType_fibre o hf hΘ hΘ0 hΘf hφ hfφ
    (thurstonNormOfHom_mul hp hFtop hφF hφF).1 1
  have : CompactSpace ↥(f ⁻¹' {1}) :=
    isCompact_iff_compactSpace.1 (isClosed_singleton.preimage f.continuous).isCompact
  obtain ⟨E, _, _, i, q, hi, hiL, hiΓ, hq, hqi⟩ := exists_levelCovering hπ (f := f) hL
    (ι := (Subtype.val : ↥(f ⁻¹' {1}) → N)) .subtypeVal Subtype.range_coe
  obtain ⟨P₀, hP₀Γ, hP₀⟩ := exists_return_lift hΦL hΦΓ hi.isEmbedding hiL hiΓ
  -- the normal form of the return map
  obtain ⟨p₁, G, k, γ, hG, hG0, hp₁, hred⟩ := exists_isReduced oS hS hgn h₀
  have hpo := homeomorphPreserves_of_isotopic
    (preserves_return o hf hΘ hΘ0 hΘadd hΘf hιs hfac oS hh₀) hG hG0 (p := p₁.toHomeomorph) hp₁
  have hiso : IsotopicThrough ⊤ h₀.toHomeomorph p₁.toHomeomorph :=
    Homeomorph.isotopicThrough_iff.2 ⟨⟨fun z => G z.1 (h₀ z.2), by fun_prop⟩,
      fun x => by simp [hG0], fun x => (hp₁ x).symm,
      fun t => ⟨h₀.toHomeomorph.trans (G t), Subgroup.mem_top _, fun x => rfl⟩⟩
  obtain ⟨P₁, hP₁, hq₁⟩ := exists_isotopicThrough_lift hq hiso hP₀Γ fun e => Subtype.ext <| by
    rw [hqi, hP₀, hΦπ, ← hqi]
    exact (hh₀ _).symm
  -- the heights rise
  obtain ⟨h, hh⟩ := exists_isHeight π v
  have : PathConnectedSpace N := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 3) N
  obtain ⟨u, hu⟩ := exists_forall_isHeight_smul hπ v
  obtain ⟨P, hP, l, hl⟩ := exists_rising_lift oS hS hgn hred hpo hq hP₁.mem_right hq₁
    (h := fun e => h (i e)) (hh.continuous.comp hi.continuous) (u := u)
    (fun γ e => by rw [hiΓ, hu h hh]) fun κ Q j hcut p' P' hP' hPp k r hr s hs hrs =>
    exists_forall_add_le_of_isPieceModel hF hX htan hφF hm hε hc hv hvβ hβ hf hfX hfφ hπ hL hh hi
      hiL hiΓ (simplyConnectedSpace_connectedComponent_levels hΦL hi.isEmbedding hiL) oS hS hgn
      hred.isPantsSystem hcut hq (fun e => by rw [hP₀, hΦL]) (hP₁.trans hP') hPp hr hs hrs
  exact hh.isFibred_of_isotopicThrough hπ.isCoveringMap hπ.surjective hΘ.continuous hΘ0 hΘadd hΘf
    .subtypeVal Subtype.range_coe hΦπ hL hq hi.continuous hiL hqi hP₀ (hP₁.trans hP) hl

end FurtherTheorems.FibredClass
