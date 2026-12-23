/-
The circles in the tunnels of a twisted frame bound discs off the knot.
-/
import Canon.Lemmas.FloerAnalysis.SURG.TriangleDiscs
import Canon.Lemmas.FurtherProofs.ContactClass.BoundaryTwist.Proofs.TwistedDiscs

/-!
# The systems of a twisted frame bound discs

The framing circles of a turned two-handle triple other than the framing of the knot are homotopic
to circles that bound discs off the knot.  So the middle system of a twisted frame bounds discs in
the manifold of the knot.  For the binding of an open book with one more twist along the boundary
the longitude system bounds discs in the manifold of the old open book.

## Main results

* `FurtherProofs.ContactClass.IsTwistedFrame.boundsDiscIn_middleSystem`
* `FurtherProofs.ContactClass.IsTwistedFrame.boundsDiscIn_longitudeSystem`
-/

open Set Function Topology HeegaardFloer FloerAnalysis FloerAnalysis.Surgery
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

open DualCore

section Triple

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}
  {W : BasedCobordism X X₀} {c : X.carrier × unitInterval → W.bordism.carrier}
  {h : W.IsTwoHandle T c} {D₀ : AnalyticDiagram (-X₀.orientation)} {J₀ : D₀.StructurePath}
  {D : AnalyticDiagram (-X.orientation)} {J : D.StructurePath}
  {σ : TurnedTwoHandleTriple h D₀ J₀ D J}
  {t : ℕ} {F : TriangleFrame D₀.Surface t} {i k : Fin (D₀.genus + 1 - 1)} {G : ℝ × ℝ → D₀.Surface}
  {γ : Circle → D₀.Surface} {s₀ δ : ℝ} {χ : ℝ → ℝ}

/-- The circles of the knot's diagram other than the dual one bound discs off the knot. -/
theorem IsTwistedFrame.boundsDiscIn_third
    (hF : IsTwistedFrame D₀.upper σ.third F i k G γ s₀ δ χ) {l : Fin (D₀.genus + 1 - 1)}
    (hl : l ≠ k) : MOV.BoundsDiscIn (D.upperBody \ range (K 0)) (surfaceMap σ ∘ σ.third l) := by
  obtain ⟨n, b, g, hs, hb, -⟩ := hF.exists_isCoreSystem
  obtain ⟨-, -, -, ⟨⟨-, -, ⟨-, hbd, -⟩, -⟩, -⟩, -⟩ := σ.surfaceEquiv.2
  obtain ⟨r, hr⟩ := hs.range_fst
  have hι := isEmbedding_surfaceMap (σ := σ)
  obtain ⟨j, hj : range (D.upper j) = range (σ.surfaceEquiv.1 ∘ σ.third l)⟩ :=
    σ.surfaceEquiv.2.1.2.1.subset ⟨l, rfl⟩
  have h1 : range (surfaceMap σ ∘ b (r.symm j)) = range (surfaceMap σ ∘ σ.third l) := by
    rw [hr, r.apply_symm_apply, range_comp, hj, ← range_comp, surfaceMap, comp_assoc]
  obtain ⟨m, hm⟩ : ∃ m, r.symm j = Fin.succ m := by
    refine (Fin.exists_succ_eq.2 fun h0 => ?_).imp fun _ h => h.symm
    have h2 : range (σ.third k) = range (σ.third l) := hι.injective.image_injective (by
      rw [← hF.radius, ← range_comp, ← range_comp, ← h1, h0, hb])
    refine disjoint_left.1 (hbd hl) (mem_range_self 1) (h2.ge (mem_range_self 1))
  obtain ⟨f, hf, hfA, hfb⟩ := hs.exists_disc_off m
  exact MOV.exists_disc_of_range_eq (f := surfaceMap σ ∘ b m.succ)
    (hι.comp (hs.smooth _).1.isEmbedding)
    (hι.continuous.comp (σ.third_isSmoothEmbedding l).isEmbedding.continuous)
    (hm ▸ h1.ge) ⟨⟨f, hf⟩, hfA, hfb⟩

/-- The framing circles other than the framing of the knot bound discs off the knot. -/
theorem IsTwistedFrame.boundsDiscIn_upper
    (hF : IsTwistedFrame D₀.upper σ.third F i k G γ s₀ δ χ) {l : Fin (D₀.genus + 1 - 1)}
    (hl : l ≠ i) : MOV.BoundsDiscIn (D.upperBody \ range (K 0)) (surfaceMap σ ∘ D₀.upper l) := by
  obtain ⟨-, -, -, ⟨⟨-, -, -, ⟨hup, -⟩, -⟩, τ, L, hL, hdis, -, hhom⟩, -⟩ := σ.surfaceEquiv.2
  obtain ⟨n, b, g, hs, hb, hg, -⟩ := hF.exists_isCoreSystem
  have hcore : range (g 0) = range (D₀.upper i) := by
    rw [hg, range_coreFrom hF.isBand, hF.core]
  have hrad : range (b 0) = range (σ.third k) := by rw [hb, hF.radius]
  have hone : range (σ.third k) ∩ range (D₀.upper i) = {b 0 1} := by
    rw [← hcore, ← hrad]
    ext x
    constructor
    · rintro ⟨⟨s, rfl⟩, u, hu⟩
      rw [((hs.apply_eq_iff s u).1 hu.symm).1]
      rfl
    · rintro rfl
      exact ⟨mem_range_self 1, 1, ((hs.apply_eq_iff 1 1).2 ⟨rfl, rfl⟩).symm⟩
  obtain ⟨h1, h2⟩ := hone.symm.subset rfl
  obtain rfl : i = τ k := by
    by_contra hne
    exact disjoint_left.1 (hdis k i hne) h1 h2
  have hk : k ∈ L := by
    by_contra hk
    have h3 := (hhom k hk).1
    rw [hone, ncard_singleton] at h3
    exact absurd h3 (by norm_num)
  obtain ⟨m, rfl⟩ := τ.surjective l
  have hmk : m ≠ k := fun h => hl (h ▸ rfl)
  have hm : m ∉ L := fun hm => hmk (Finset.card_le_one.1 hL.le m hm k hk)
  obtain ⟨-, f, hf, hf0, hfi, hf1, -⟩ := hhom m hm
  have hι := isEmbedding_surfaceMap (σ := σ)
  have hf1c : Continuous fun u => f (1, u) := by fun_prop
  refine MOV.exists_disc_of_range_eq (f := surfaceMap σ ∘ fun u => f (1, u))
    (hι.comp (hf1c.isClosedEmbedding hfi).isEmbedding)
    (hι.continuous.comp (hup _).isEmbedding.continuous)
    (by rw [range_comp, range_comp, hf1]) ?_
  have h4 := MOV.exists_disc_of_homotopy (A := D.upperBody \ range (K 0))
    (G := fun p : ℝ × Circle => surfaceMap σ (f (projIcc 0 1 zero_le_one p.1, p.2)))
    (hι.continuous.comp (hf.comp ((continuous_projIcc.comp continuous_fst).prodMk continuous_snd)))
    (fun _ _ _ => surfaceMap_mem σ _) (by
      simp only [projIcc_left, show (⟨0, left_mem_Icc.2 zero_le_one⟩ : unitInterval) = 0 from rfl,
        hf0]
      exact hF.boundsDiscIn_third hmk)
  simp only [projIcc_right] at h4
  exact h4

/-- **The circles in the tunnels bound discs off the knot.** -/
theorem IsTwistedFrame.boundsDiscIn_graph
    (hF : IsTwistedFrame D₀.upper σ.third F i k G γ s₀ δ χ) (j : Fin t) {f : ℝ → ℝ}
    (hf : Continuous f) (hper : Periodic f (2 * π)) :
    MOV.BoundsDiscIn (D.upperBody \ range (K 0)) (surfaceMap σ ∘ graphCircle (F.band j) f) := by
  obtain ⟨l, hl, hr⟩ := hF.tunnel j
  obtain ⟨-, -, -, ⟨⟨-, -, -, ⟨hup, -⟩, -⟩, -⟩, -⟩ := σ.surfaceEquiv.2
  have hι := isEmbedding_surfaceMap (σ := σ)
  refine exists_disc_graphCircle hι.continuous (surfaceMap_mem σ) (F.isBand j) hf hper
    (MOV.exists_disc_of_range_eq (f := surfaceMap σ ∘ D₀.upper l)
      (g := surfaceMap σ ∘ graphCircle (F.band j) 0)
      (hι.comp (hup l).isEmbedding) (hι.continuous.comp
        ((F.isBand j).isSmoothEmbedding_graph (h := 0) contDiff_const (fun _ => rfl)
          fun _ => abs_zero.trans_lt one_pos).isEmbedding.continuous) ?_ (hF.boundsDiscIn_upper hl))
  rw [range_comp, range_comp, hr]

/-- **The middle system bounds discs** in the manifold of the knot. -/
theorem IsTwistedFrame.boundsDiscIn_middleSystem
    (hF : IsTwistedFrame D₀.upper σ.third F i k G γ s₀ δ χ) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    (hr : ε ≤ F.radius) (j : Fin (t + 1)) :
    MOV.BoundsDiscIn D.upperBody (surfaceMap σ ∘ F.middleSystem hε hε'.le j) := by
  induction j using Fin.lastCases with
  | last => exact hF.boundsDiscIn_middle hε hε' hr
  | cast j =>
    obtain ⟨f, hf, hfb⟩ := hF.boundsDiscIn_graph j (f := fun s => ε * Real.sin s) (by fun_prop)
      fun s => by simp only [Real.sin_add_two_pi]
    exact ⟨f, hf.trans sdiff_subset, by rwa [TriangleFrame.middleSystem, Fin.snoc_castSucc]⟩

end Triple

variable {N X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) N.carrier 1} {T : Knot.Tube K}
  {E : DualTube N X (backTurn T)} {W : BasedCobordism X X₀}
  {c : X.carrier × unitInterval → W.bordism.carrier} {h : W.IsTwoHandle E.tube c}
  {D₀ : AnalyticDiagram (-X₀.orientation)} {J₀ : D₀.StructurePath}
  {D : AnalyticDiagram (-X.orientation)} {J : D.StructurePath}
  {σ : TurnedTwoHandleTriple h D₀ J₀ D J}
  {t : ℕ} {F : TriangleFrame D₀.Surface t} {i k : Fin (D₀.genus + 1 - 1)} {G : ℝ × ℝ → D₀.Surface}
  {γ : Circle → D₀.Surface} {s₀ δ : ℝ} {χ : ℝ → ℝ}

/-- **The longitude system bounds discs** in the manifold with one twist less. -/
theorem IsTwistedFrame.boundsDiscIn_longitudeSystem (hN : ∀ p, ∃ φ, IsSpaceChart N p φ)
    (hTo : T.PreservesOrientation N.orientation)
    (hF : IsTwistedFrame D₀.upper σ.third F i k G γ s₀ δ χ) (ε : ℝ) (j : Fin (t + 1)) :
    MOV.BoundsDiscIn (E.toBase '' D.upperBody)
      (E.toBase ∘ surfaceMap σ ∘ F.longitudeSystem ε j) := by
  induction j using Fin.lastCases with
  | last =>
    rw [TriangleFrame.longitudeSystem, Fin.snoc_last]
    exact hF.boundsDiscIn_longitude hN hTo
  | cast j =>
    obtain ⟨f, hf, hfb⟩ := hF.boundsDiscIn_graph j
      (f := fun s => 2 * ε * Real.sin (s - π / 3)) (by fun_prop) fun s => by
        simp only [add_sub_right_comm, Real.sin_add_two_pi]
    refine ⟨⟨fun z => E.toBase (f z), continuous_iff_continuousAt.2 fun z => ContinuousAt.comp
      (g := E.toBase) (E.contMDiffAt_toBase _ (hf (mem_range_self z)).2).continuousAt
      f.continuous.continuousAt⟩, range_subset_iff.2 fun z => mem_image_of_mem _
        (hf (mem_range_self z)).1, fun z u hz => congrArg E.toBase ?_⟩
    rw [hfb z u hz, TriangleFrame.longitudeSystem, Fin.snoc_castSucc]

end FurtherProofs.ContactClass

end
