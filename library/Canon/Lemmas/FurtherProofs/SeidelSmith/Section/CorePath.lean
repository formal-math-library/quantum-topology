/-
Paths of structures that carry structures from a core.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.CoreRegion
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.OpenTaming

/-!
# Structures from a core

A path of complex structures on the core of two subsets, which is near `i`, is carried to a path on
the whole space, by the coordinates near the core and a cutoff in the normal directions.  The core
and its normal coordinates are holomorphic for it.

## Main results

* `SeidelSmith.IsCore.exists_box`: compact boxes near finitely many points.
* `SeidelSmith.isCoreFor_productPath`: the structures on the whole space.
-/

open Filter Set Metric HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis Manifold
open FloerAnalysis.Scaling FurtherTheory.FloerNaturality
open scoped ContDiff Topology

noncomputable section

namespace SeidelSmith

variable {m d : ℕ} {Z X : Type*} [TopologicalSpace Z] [ChartedSpace (Fin m → ℂ) Z]
  [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {j : C(Z, X)} {π : X → Z} {a : X → ℂ}
  {V Tα Tβ : Set X}

/-- **Boxes near finitely many points** of the core: coordinates over an open set `N`, and a compact
part of `N` given by a bound on the normal coordinates over a neighbourhood `L` in the core. -/
theorem IsCore.exists_box [T2Space X] (h : IsCore m d j π a V Tα Tβ) {P : Set Z}
    (hP : P.Finite) (hPV : ∀ ζ ∈ P, j ζ ∈ V) {O : Set X} (hO : IsOpen O) (hPO : MapsTo j P O) :
    ∃ (z : X → ℂ × ℂ) (N : Set X) (L : Set Z) (δ : ℝ), 0 < δ ∧ N ⊆ V ∧ N ⊆ O ∧ IsCompact L ∧
      P ⊆ interior L ∧ MapsTo j L N ∧ IsCompact (N ∩ {x | π x ∈ L ∧ ‖z x‖ ≤ δ}) ∧
      IsNormalRegion m d j π a Tα z N := by
  have := ChartedSpace.locallyCompactSpace (Fin m → ℂ) Z
  have := ChartedSpace.locallyCompactSpace (Fin d → ℂ) X
  have : T2Space Z := h.isSmoothEmbedding.isEmbedding.t2Space
  obtain ⟨z, N, hPN, hNV, hN⟩ := h.exists_isNormalRegion hP hPV
  obtain ⟨C, hC, hPC, hCN⟩ := exists_compact_between (hP.image j).isCompact
    (hN.isProductRegion.isOpen.inter hO) (image_subset_iff.2 fun ζ hζ => ⟨hPN hζ, hPO hζ⟩)
  have hc : ContinuousOn (fun x => (π x, z x)) C :=
    (hN.isProductRegion.contMDiffOn_fst.continuousOn.prodMk
      hN.isProductRegion.contMDiffOn_snd.continuousOn).mono fun x hx => (hCN hx).1
  have hS : IsCompact ((fun x => (π x, z x)) '' (C \ interior C)) :=
    (hC.diff isOpen_interior).image_of_continuousOn (hc.mono sdiff_subset)
  obtain ⟨u, v, hu, hv, hPu, h0v, huv⟩ := generalized_tube_lemma hP.isCompact
    (isCompact_singleton (x := (0 : ℂ × ℂ))) hS.isClosed.isOpen_compl (by
      rintro ⟨ζ, w⟩ ⟨hζ, hw⟩ ⟨x, hx, hxe⟩
      obtain rfl : w = 0 := hw
      obtain ⟨rfl, hzx⟩ := Prod.mk.inj hxe
      obtain ⟨ζ, rfl⟩ := (hN.mem_range_iff x (hCN hx.1).1).2 hzx
      refine hx.2 (hPC (mem_image_of_mem j ?_))
      rwa [← h.apply_section ζ (hNV (hCN hx.1).1)])
  obtain ⟨δ, hδ, hδv⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hv.mem_nhds (h0v rfl))
  obtain ⟨L, hL, hPL, hLu⟩ := exists_compact_between hP.isCompact
    (hu.inter (isOpen_interior.preimage j.continuous))
    fun ζ hζ => ⟨hPu hζ, hPC (mem_image_of_mem j hζ)⟩
  refine ⟨z, interior C, L, δ, hδ, fun x hx => hNV (hCN (interior_subset hx)).1,
    fun x hx => (hCN (interior_subset hx)).2, hL, hPL, fun ζ hζ => (hLu hζ).2, ?_,
    hN.mono isOpen_interior fun x hx => (hCN (interior_subset hx)).1⟩
  have h1 : interior C ∩ {x | π x ∈ L ∧ ‖z x‖ ≤ δ} =
      C ∩ (fun x => (π x, z x)) ⁻¹' (L ×ˢ closedBall 0 δ) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_prod, mem_closedBall_zero_iff]
    refine ⟨fun hx => ⟨interior_subset hx.1, hx.2⟩, fun hx => ⟨by_contra fun hxC => ?_, hx.2⟩⟩
    exact huv ⟨(hLu hx.2.1).1, hδv (mem_closedBall_zero_iff.2 hx.2.2)⟩ ⟨x, ⟨hx.1, hxC⟩, rfl⟩
  rw [h1]
  exact hC.of_isClosed_subset (hc.preimage_isClosed_of_isClosed hC.isClosed
    (hL.isClosed.prod isClosed_closedBall)) inter_subset_left

section Path

variable (h : IsCore m d j π a V Tα Tβ) {z : X → ℂ × ℂ} {N : Set X} {L : Set Z} {δ : ℝ}
  (hz : IsNormalRegion m d j π a Tα z N) (hNV : N ⊆ V) (hLN : MapsTo j L N)
  (hK : IsCompact (N ∩ {x | π x ∈ L ∧ ‖z x‖ ≤ δ})) {χ : ℂ × ℂ → ℝ} (hχ0 : χ 0 = 1)
  (hχδ : ∀ w, δ < ‖w‖ → χ w = 0) {J' : EndomorphismPath 𝓘(ℝ, Fin m → ℂ) Z} (hn : IsNearI J')
  (hsq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ ζ, endAt J' s ζ * endAt J' s ζ = -1)
  (hi : ∀ s ∈ Icc (0 : ℝ) 1, ∀ ζ ∉ L, endAt J' s ζ = mulI (Fin m → ℂ))

include hχδ hi

omit [TopologicalSpace X] in
/-- The structures are `i` off a compact set. -/
theorem endAt_cutPath_of_notMem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {x : X}
    (hx : x ∉ N ∩ {x | π x ∈ L ∧ ‖z x‖ ≤ δ}) (hxN : x ∈ N) :
    endAt (cutPath χ J' (z x)) s (π x) = mulI (Fin m → ℂ) := by
  by_cases hL : π x ∈ L
  · exact endAt_cutPath_of_eq_zero (hχδ _ (not_le.1 fun h => hx ⟨hxN, hL, h⟩)) s _
  · exact endAt_cutPath_of_eq (hi s hs _ hL)

include h hz hNV hLN hK hχ0 hn hsq

/-- **The product path has the core.** -/
theorem isCoreFor_productPath [T2Space X] :
    IsCoreFor (d := d) J' (productPath π z N (cutPath χ J')) j π a V Tα Tβ where
  toIsCoreRetraction := h.toIsCoreRetraction
  intertwinesPaths := by
    have h1 := hz.isProductRegion.intertwinesPaths_productPath (F := cutPath χ J') (j := j)
      (h.isSmoothEmbedding.contMDiff.mdifferentiable (by simp)) h.intertwinesPaths
      (fun ζ hζ => ⟨h.apply_section ζ (hNV hζ), (hz.mem_range_iff _ hζ).1 ⟨ζ, rfl⟩⟩)
      (fun ζ hζ s hs => endAt_cutPath_of_eq (hi s hs ζ fun hL => hζ (hLN hL)))
    intro s hs ζ v
    have h2 := h1 s hs ζ v
    rwa [show cutPath χ J' 0 s ζ = J' s ζ from hn.endAt_cutPath_of_eq_one hχ0 hs (hsq s hs ζ)] at h2
  isHolomorphicForOn := by
    refine hz.isProductRegion.isHolomorphicForOn_productPath fun p hp => ?_
    obtain ⟨D, hD, hDI⟩ := h.isHolomorphicForOn p hp
    refine ⟨D, hD, fun v => hDI 0 (by simp) v, fun hpN v hv => ?_⟩
    have hpN' := hz.isProductRegion.isOpen.mem_nhds hpN
    have h1 := ((hz.isProductRegion.contMDiffOn_snd.contMDiffAt hpN').mdifferentiableAt
      (by simp)).hasMFDerivAt
    have h2 : HasFDerivAt (fun w : ℂ × ℂ => w.1 * w.2) (_ : ℂ × ℂ →L[ℝ] ℂ) (z p) :=
      (by fun_prop : DifferentiableAt ℝ (fun w : ℂ × ℂ => w.1 * w.2) (z p)).hasFDerivAt
    have h3 := hasMFDerivAt_unique hD ((h2.hasMFDerivAt.comp p h1).congr_of_eventuallyEq
      (eventually_of_mem hpN' hz.apply_eq))
    rw [h3]
    exact (congrArg (fderiv ℝ (fun w : ℂ × ℂ => w.1 * w.2) (z p)) hv).trans (map_zero _)
  exists_isNormalMap ζ hζ := by
    by_cases hζN : j ζ ∈ N
    · exact ⟨z, N, hζN, hz.isNormalMap h.toIsCoreRetraction hNV
        (hz.isProductRegion.isHolomorphicForOn_productPath fun p hp =>
          ⟨derivAt z p, hz.hasMFDerivAt hp, hz.derivAt_I_smul hp, fun _ v hv => hv⟩)⟩
    · obtain ⟨z', N', hζ', hN'V, hz'⟩ := h.exists_coordinates ζ hζ
      have hz'' := hz'.mono (hz'.isProductRegion.isOpen.inter hK.isClosed.isOpen_compl)
        inter_subset_left
      refine ⟨z', N' ∩ (N ∩ {x | π x ∈ L ∧ ‖z x‖ ≤ δ})ᶜ, ⟨hζ', fun hζK => hζN hζK.1⟩,
        hz''.isNormalMap h.toIsCoreRetraction (inter_subset_left.trans hN'V) fun p hp =>
          ⟨derivAt z' p, hz''.hasMFDerivAt hp, fun s hs v => ?_⟩⟩
      have h1 := hz.isProductRegion.endAt_productPath_of_eq (F := cutPath χ J') (s := s)
        (endAt_cutPath_of_notMem hχδ hi hs hp.2)
      exact (congrArg (fun A : (Fin d → ℂ) →L[ℝ] Fin d → ℂ => derivAt z' p (A v)) h1).trans
        (hz''.derivAt_I_smul hp v)

end Path

end SeidelSmith
