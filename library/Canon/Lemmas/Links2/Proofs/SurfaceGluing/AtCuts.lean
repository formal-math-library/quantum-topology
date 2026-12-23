/-
Tangles with an inverse image at the cuts of a surface gluing.
-/
import Canon.Lemmas.Links2.Proofs.SurfaceGluing.CutMap
import Canon.Lemmas.Links2.Proofs.SurfaceGluing.Cuts
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Lift.Admissible
import Canon.Skein.TangleLift

/-!
# Tangles at the cuts

A tangle of a cut surface which has an inverse image in the pieces crosses the cuts transversally,
upright, and at different heights over each cut.

## Main results

* `Published2.Links.SurfaceGluing.exists_sameBoundaryEdge`: the edges over a cut run along it.
* `Published2.Links.SurfaceGluing.exists_isAdmissible`: a tangle with an inverse image at the cuts.
* `Published2.Links.SurfaceGluing.isTransverseAtB_strands`: its curves cross the cuts transversally.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein Skein FieldTheoryResults.RTDefect
open scoped Manifold ContDiff Topology

namespace Published2.Links.SurfaceGluing

variable {S : MarkedSurface} {G : SurfaceGluing S}

/-- An edge over a cut has a point over every point of the cut. -/
theorem exists_sameBoundaryEdge {k : Fin G.numPieces} {x : (G.piece k).punctured}
    {d : Fin G.numCuts} {y : S.punctured} (hx : G.proj k x ∈ cut G d) (hy : y ∈ cut G d) :
    ∃ x', SameBoundaryEdge x x' ∧ G.proj k x' = y := by
  obtain ⟨γ, σ, -, hr, hc, hσ, -, hsurj⟩ := exists_edges G d
  have hγ : ∀ s, γ s ∉ G.offCut := fun s h => h d (hr.subset (mem_range_self s))
  obtain ⟨ε, s, hs⟩ := hsurj (sheet G k x) (hr.symm.subset hx)
  obtain ⟨s', rfl⟩ : y ∈ range γ := hr.symm.subset hy
  obtain ⟨l, t, ht, he⟩ := (Sigma.isConnected_iff (X := fun k => (G.piece k).punctured)).1
    (isConnected_range (hc ε))
  have hm : ∀ s, ∃ z ∈ t, sheet G l z = σ ε s := fun s => he.subset (mem_range_self s)
  obtain ⟨z, hz, hze⟩ := hm s
  obtain ⟨z', hz', hze'⟩ := hm s'
  obtain rfl : l = k := congrArg Sigma.fst (hze.trans hs)
  obtain rfl : z = x := eq_of_heq (Sigma.ext_iff.1 (hze.trans hs)).2
  have htb : t ⊆ (𝓡∂ 2).boundary (G.piece l).punctured := fun w hw => by
    obtain ⟨u, hu⟩ : (⟨l, w⟩ : Sheets G) ∈ range (σ ε) := he.symm.subset ⟨w, hw, rfl⟩
    refine mem_boundary_sheet_iff.1 (mem_boundary_of_notMem_offCut ?_)
    rw [show sheet G l w = σ ε u from hu.symm, hσ]
    exact hγ u
  exact ⟨z', ht.isPreconnected.subset_connectedComponentIn hz htb hz',
    (congrArg (sheetsProj G) hze').trans (hσ ε s')⟩

/-- **A tangle with an inverse image** crosses the cuts transversally, upright and at different
heights. -/
theorem exists_isAdmissible {T : Canon.Skein.Tangle S.punctured}
    {β : ∀ k, Canon.Skein.Tangle (G.piece k).punctured} (hβ : G.IsPreimage T β) :
    ∃ b : Fin G.numCuts → LevelBand S.punctured, Pairwise (Disjoint on fun d => (b d).range) ∧
      (∀ d, (b d).strip 0 0 = cut G d) ∧
      IsAdmissible b (fun _ => 0) T.strands := by
  obtain ⟨b, hb, hzero⟩ := G.exists_levelBands
  refine ⟨b, hb, hzero, isAdmissible_of_isPreimage hb (fun x hx d hd => hx d ?_)
    (fun d => ⟨d, (hzero d).subset⟩) (fun k x d y _ => exists_sameBoundaryEdge) hβ⟩
  rw [hzero]
  exact hd

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {n m : ℕ}

/-- A strand which crosses the zero line of a band transversally in the coordinates of the band
crosses it transversally. -/
theorem isTransverseAtB_strands {b : LevelBand F} {γ : Strands F n m} (hγ : IsTangle γ)
    (h : IsTransverseAt b 0 γ) {c : Fin n ⊕ Fin m} {t : ℝ} (ht : t ∈ times c)
    (he : (γ c t).proj.1 ∈ b.strip 0 0) :
    IsTransverseAtB (𝓡∂ 2) (b.strip 0 0) (fun s => (γ c s).proj.1) t := by
  have hr := b.strip_subset_range 0 0 he
  have hin := hγ.mem_innerTimes ht (b.isInteriorPoint hr)
  refine ⟨b.range, b.isOpen_range.mem_nhds hr, b.level, fun x hx => ?_, ?_, _, h c t ht he, ?_⟩
  · obtain ⟨q, rfl⟩ := hx
    exact ((contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (n := ∞)).contMDiff.contMDiffAt.comp _
      (contMDiffAt_invFun b.contMDiff b.isOpenEmbedding
        (b.bijective_mfderiv q))).contMDiffWithinAt
  · ext x
    rw [mem_inter_iff, b.mem_strip, Icc_self, mem_singleton_iff, mem_ofPred_eq]
    tauto
  · exact hasFDerivAt_fst.comp_hasDerivAt t ((b.contDiffAt_coords_comp (hγ.contMDiffAt hin)
      hr).differentiableAt (by simp)).fst.hasDerivAt

/-- Strands which cross the zero line of a band transversally do so in its coordinates. -/
theorem isTransverseAt_of_isTransverseAtB {b : LevelBand F} {γ : Strands F n m} (hγ : IsTangle γ)
    (h : ∀ c, ∀ t ∈ times c, (γ c t).proj.1 ∈ b.strip 0 0 →
      IsTransverseAtB (𝓡∂ 2) (b.strip 0 0) (fun s => (γ c s).proj.1) t) : IsTransverseAt b 0 γ := by
  intro c t ht he h0
  have hr := b.strip_subset_range 0 0 he
  have hin := hγ.mem_innerTimes ht (b.isInteriorPoint hr)
  obtain ⟨U, hU, φ, hφ, hcU, d, hd, hder⟩ := h c t ht he
  have hQ : HasDerivAt (fun u => (b.coords (γ c u)).1) (coordVelocity b (γ c) t) t :=
    ((b.contDiffAt_coords_comp (hγ.contMDiffAt hin) hr).differentiableAt (by simp)).fst.hasDerivAt
  have hinv : ∀ {u}, (γ c u).proj.1 ∈ b.range →
      b.toFun (LevelBand.planePart (b.coords (γ c u)).1) = (γ c u).proj.1 := fun hu =>
    congrArg Prod.fst (b.thick_thickInv hu)
  set x₀ : ℝ × ℝ := LevelBand.planePart (b.coords (γ c t)).1 with hx₀
  have hx : b.toFun x₀ = (γ c t).proj.1 := hinv hr
  have hx0 : x₀.1 = 0 := by
    rw [← hx, b.mem_strip, b.level_toFun] at he
    exact le_antisymm he.2.2 he.2.1
  have hψ : DifferentiableAt ℝ (φ ∘ b.toFun) x₀ := by
    rw [← mdifferentiableAt_iff_differentiableAt]
    exact ((hφ.contMDiffAt (hx.symm ▸ hU)).comp x₀ (b.contMDiff x₀)).mdifferentiableAt (by simp)
  have hv : fderiv ℝ (φ ∘ b.toFun) x₀ (0, 1) = 0 := by
    have h1 : HasDerivAt (fun y : ℝ => (x₀.1, y)) ((0 : ℝ), (1 : ℝ)) x₀.2 :=
      (hasDerivAt_const x₀.2 x₀.1).prodMk (hasDerivAt_id x₀.2)
    refine (hψ.hasFDerivAt.comp_hasDerivAt x₀.2 h1).unique
      ((hasDerivAt_const x₀.2 (0 : ℝ)).congr_of_eventuallyEq ?_)
    have hc : Tendsto (fun y : ℝ => b.toFun (x₀.1, y)) (𝓝 x₀.2) (𝓝 (γ c t).proj.1) :=
      hx ▸ (b.contMDiff.continuous.comp (Continuous.prodMk_right x₀.1)).tendsto x₀.2
    filter_upwards [hc.eventually hU] with y hy
    exact (hcU.subset ⟨⟨(x₀.1, y), ⟨by simp [hx0], trivial⟩, rfl⟩, hy⟩).2
  have h3 : HasDerivAt (φ ∘ fun s => (γ c s).proj.1)
      (fderiv ℝ (φ ∘ b.toFun) x₀ (LevelBand.planePart (coordVelocity b (γ c) t))) t := by
    refine (hψ.hasFDerivAt.comp_hasDerivAt t
      (LevelBand.planePart.hasFDerivAt.comp_hasDerivAt t hQ)).congr_of_eventuallyEq ?_
    have hp : ContinuousAt (fun s => (γ c s).proj.1) t :=
      (contMDiffAt_fst.comp t (contMDiffAt_proj_comp (hγ.contMDiffAt hin))).continuousAt
    filter_upwards [hp.eventually (b.isOpen_range.mem_nhds hr)] with u hu
    exact congrArg φ (hinv hu).symm
  have hp : LevelBand.planePart (coordVelocity b (γ c) t) =
      (coordVelocity b (γ c) t).2.re • ((0, 1) : ℝ × ℝ) :=
    Prod.ext (h0.trans (by simp)) (by simp [LevelBand.planePart])
  rw [hp, map_smul, hv, smul_zero] at h3
  exact hd (hder.unique h3)

end Published2.Links.SurfaceGluing
