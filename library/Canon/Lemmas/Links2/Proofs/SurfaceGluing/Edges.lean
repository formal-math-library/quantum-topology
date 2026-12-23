/-
The disjoint union of the pieces of a surface gluing, and its edges over the cuts.
-/
import Canon.Lemmas.FieldTheoryResults.RTDefect.SheetUnion
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Neighbourhood
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.LiftExtension
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.Proper
import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.ArcBands

/-!
# The two edges over a cut

The projections of the pieces of a surface gluing form one map on the disjoint union of the pieces.
Over each cut lie two edges of the pieces.

## Main definitions and results

* `Published2.Links.SurfaceGluing.Sheets`, `Published2.Links.SurfaceGluing.sheetsProj`: the disjoint
  union of the pieces and its projection.
* `Published2.Links.SurfaceGluing.exists_edges`: the two edges over a cut.
-/

noncomputable section

open Set Function Filter Canon FieldTheoryResults.RTDefect
open scoped Manifold ContDiff Topology

namespace Published2.Links.SurfaceGluing

variable {S : MarkedSurface} (G : SurfaceGluing S)

/-- The disjoint union of the pieces of a gluing. -/
def Sheets : Type := Σ k, (G.piece k).punctured

instance : TopologicalSpace (Sheets G) :=
  inferInstanceAs (TopologicalSpace (Σ k, (G.piece k).punctured))

instance : T2Space (Sheets G) := inferInstanceAs (T2Space (Σ k, (G.piece k).punctured))

instance : ChartedSpace (EuclideanHalfSpace 2) (Sheets G) :=
  sigmaChartedSpace fun k => (G.piece k).punctured

instance : IsManifold (𝓡∂ 2) ∞ (Sheets G) :=
  isManifold_sigmaChartedSpace (fun k => (G.piece k).punctured) (𝓡∂ 2)

/-- A piece as a part of the disjoint union. -/
def sheet (k : Fin G.numPieces) (x : (G.piece k).punctured) : Sheets G := ⟨k, x⟩

/-- The projections of all pieces together. -/
def sheetsProj (z : Sheets G) : S.punctured := G.proj z.1 z.2

theorem continuous_sheet (k : Fin G.numPieces) : Continuous (sheet G k) :=
  continuous_sigmaMk (σ := fun k => (G.piece k).punctured)

/-- Each side of a cut lifts to the pieces, up to the cut. -/
theorem exists_halfBand_lift (b : Skein.LevelBand S.punctured)
    (hb : ∀ q : ℝ × ℝ, q.1 ≠ 0 → b.toFun q ∈ G.offCut) {ε : ℝ} (hε : ε ≠ 0) :
    ∃ k, ∃ g : ℝ × ℝ → (G.piece k).punctured, ContinuousOn g {q | 0 ≤ ε * q.1} ∧
      ∀ q ∈ {q : ℝ × ℝ | 0 ≤ ε * q.1}, G.proj k (g q) = b.toFun q := by
  have hlin : IsLinearMap ℝ fun q : ℝ × ℝ => ε * q.1 :=
    ⟨fun x y => by simp [mul_add], fun c x => by simp; ring⟩
  have hconv : Convex ℝ {q : ℝ × ℝ | 0 < ε * q.1} := convex_halfSpace_gt hlin 0
  have hsub : {q : ℝ × ℝ | 0 < ε * q.1} ⊆ {q | 0 ≤ ε * q.1} := fun _ => le_of_lt (α := ℝ)
  refine G.exists_lift_extend hsub ?_
    hconv.isPreconnected ⟨(ε, 0), by simpa using mul_self_pos.2 hε⟩ ?_
    b.contMDiff.continuous.continuousOn fun q hq => hb q fun h => by
      simp [h] at hq
  · intro q hq
    refine mem_closure_of_tendsto (f := fun t : ℝ => (q.1 + t * ε, q.2)) (b := 𝓝[>] 0) ?_ ?_
    · have h : Tendsto (fun t : ℝ => (q.1 + t * ε, q.2)) (𝓝 0) (𝓝 (q.1 + 0 * ε, q.2)) :=
        (by fun_prop : Continuous fun t : ℝ => (q.1 + t * ε, q.2)).tendsto 0
      rw [zero_mul, add_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have h1 : 0 < t * (ε * ε) := mul_pos ht (mul_self_pos.2 hε)
      have h2 : 0 ≤ ε * q.1 := hq
      show 0 < ε * (q.1 + t * ε)
      nlinarith
  · intro x _ U hU
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
    exact ⟨_, Metric.ball_mem_nhds x hr, hrU, ((convex_ball x r).inter hconv).isPreconnected⟩

/-- **The two edges over a cut.** The pieces have two edges over each cut, parametrised by two
continuous curves `σ` that lie over one parametrisation of the cut. -/
theorem exists_edges (c : Fin G.numCuts) :
    ∃ (γ : ℝ → S.punctured) (σ : Bool → ℝ → Sheets G),
      Topology.IsEmbedding γ ∧ range γ = Subtype.val ⁻¹' (G.cutArc c).inner ∧
      (∀ ε, Continuous (σ ε)) ∧ (∀ ε s, sheetsProj G (σ ε s) = γ s) ∧
      (∀ s, σ false s ≠ σ true s) ∧
      ∀ x, sheetsProj G x ∈ range γ → ∃ ε s, σ ε s = x := by
  obtain ⟨b, hdis, hzero⟩ := G.exists_levelBands
  have hγ : range (fun s => (b c).toFun (0, s)) = Subtype.val ⁻¹' (G.cutArc c).inner := by
    rw [← hzero c]
    ext x
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨(0, s), ⟨⟨le_rfl, le_rfl⟩, trivial⟩, rfl⟩
    · rintro ⟨⟨t, s⟩, ⟨ht, -⟩, rfl⟩
      obtain rfl : t = 0 := le_antisymm ht.2 ht.1
      exact ⟨s, rfl⟩
  have hb : ∀ q : ℝ × ℝ, q.1 ≠ 0 → (b c).toFun q ∈ G.offCut := by
    intro q hq c' hc'
    by_cases h : c' = c
    · subst h
      obtain ⟨s, hs⟩ : (b c').toFun q ∈ range fun s => (b c').toFun (0, s) := hγ ▸ hc'
      exact hq (congrArg Prod.fst ((b c').isOpenEmbedding.injective hs)).symm
    · have h1 : (b c).toFun q ∈ (b c').strip 0 0 := hzero c' ▸ hc'
      exact (hdis h).notMem_of_mem_left (image_subset_range _ _ h1) (mem_range_self q)
  choose k g hg hgb using fun ε : Bool =>
    exists_halfBand_lift G (b c) hb (ε := if ε then 1 else -1) (by cases ε <;> norm_num)
  have h0 : ∀ (ε : Bool) (s : ℝ), ((0, s) : ℝ × ℝ) ∈
      {q : ℝ × ℝ | 0 ≤ (if ε then 1 else -1 : ℝ) * q.1} := fun ε s => by simp
  have hfull : ∀ x s, sheetsProj G x = (b c).toFun (0, s) →
      ∃ ε, sheet G (k ε) (g ε (0, s)) = x := by
    rintro ⟨l, y⟩ s hs
    change G.proj l y = _ at hs
    -- the interior points of the piece near `y` lie off the cuts, on one of the two sides
    have hint : ∀ z ∈ (𝓡∂ 2).interior (G.piece l).punctured, G.proj l z ∈ G.offCut := by
      intro z hz d hd
      have := (G.fibre_cut (G.proj l z) ⟨d, hd⟩).2 ⟨l, z⟩ rfl
      exact (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left hz
        ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2 this)
    set N := 𝓝[(𝓡∂ 2).interior (G.piece l).punctured] y with hN
    have : N.NeBot := mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_interior y)
    have hlim : Tendsto (G.proj l) N (𝓝 ((b c).toFun (0, s))) := hs ▸
      ((G.proj_contMDiff l).continuous.tendsto y).mono_left nhdsWithin_le_nhds
    obtain ⟨q, hq, hqb⟩ : ∃ q : (G.piece l).punctured → ℝ × ℝ, Tendsto q N (𝓝 (0, s)) ∧
        ∀ᶠ z in N, (b c).toFun (q z) = G.proj l z := by
      set e := (b c).isOpenEmbedding.toOpenPartialHomeomorph
      have he : ∀ z ∈ range (b c).toFun, (b c).toFun (e.symm z) = z := fun z hz =>
        e.right_inv (by simpa [e] using hz)
      refine ⟨fun z => e.symm (G.proj l z), ?_, ?_⟩
      · have h1 := (e.symm.continuousAt (x := (b c).toFun (0, s)) (by simp [e])).tendsto.comp hlim
        have h2 : e.symm ((b c).toFun (0, s)) = (0, s) := e.left_inv (by simp [e])
        rw [h2] at h1
        exact h1
      · filter_upwards [hlim.eventually ((b c).isOpenEmbedding.isOpen_range.mem_nhds
          (mem_range_self (0, s)))] with z hz using he _ hz
    have hne : ∀ᶠ z in N, (q z).1 ≠ 0 := by
      filter_upwards [self_mem_nhdsWithin, hqb] with z hz hzb h0
      have : (b c).toFun (q z) ∈ Subtype.val ⁻¹' (G.cutArc c).inner :=
        hγ ▸ ⟨(q z).2, congrArg (b c).toFun (Prod.ext h0.symm rfl)⟩
      exact hint z hz c (hzb ▸ this)
    obtain ⟨ε, hε⟩ : ∃ ε : Bool, ∃ᶠ z in N, q z ∈
        {q : ℝ × ℝ | 0 ≤ (if ε then 1 else -1 : ℝ) * q.1} := by
      by_contra! h
      obtain ⟨z, hz1, hz2⟩ := ((h true).and (h false)).exists
      simp at hz1 hz2
      linarith
    have hN' : (N ⊓ 𝓟 {z | q z ∈ {q : ℝ × ℝ | 0 ≤ (if ε then 1 else -1 : ℝ) * q.1}}).NeBot :=
      frequently_mem_iff_neBot.1 hε
    refine ⟨ε, tendsto_nhds_unique (f := sheet G l)
      (l := N ⊓ 𝓟 {z | q z ∈ {q : ℝ × ℝ | 0 ≤ (if ε then 1 else -1 : ℝ) * q.1}}) ?_
      (((continuous_sheet G l).tendsto y).mono_left (inf_le_left.trans nhdsWithin_le_nhds))⟩
    have h1 : Tendsto q (N ⊓ 𝓟 {z | q z ∈ {q : ℝ × ℝ | 0 ≤ (if ε then 1 else -1 : ℝ) * q.1}})
        (𝓝[{q : ℝ × ℝ | 0 ≤ (if ε then 1 else -1 : ℝ) * q.1}] (0, s)) :=
      tendsto_nhdsWithin_iff.2 ⟨hq.mono_left inf_le_left,
        eventually_inf_principal.2 (Eventually.of_forall fun _ h => h)⟩
    refine (((continuous_sheet G _).tendsto _).comp
      ((hg ε (0, s) (h0 ε s)).tendsto.comp h1)).congr' ?_
    filter_upwards [hqb.filter_mono inf_le_left,
      mem_inf_of_left (f := N) self_mem_nhdsWithin,
      mem_inf_of_right (mem_principal_self _)] with z hzb hzi hzq
    have h2 : G.proj (k ε) (g ε (q z)) = G.proj l z := (hgb ε _ hzq).trans hzb
    exact SurfaceGluing.eq_of_proj_eq (x := ⟨k ε, g ε (q z)⟩) (y := ⟨l, z⟩) h2
      (show G.proj (k ε) (g ε (q z)) ∈ G.offCut from h2 ▸ hint z hzi)
  have hinj : Injective fun s => (b c).toFun (0, s) := fun s s' h =>
    congrArg Prod.snd ((b c).isOpenEmbedding.injective h)
  refine ⟨fun s => (b c).toFun (0, s), fun ε s => sheet G (k ε) (g ε (0, s)),
    (b c).isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkRight 0), hγ, fun ε => ?_,
    fun ε s => hgb ε (0, s) (h0 ε s), fun s h => ?_, ?_⟩
  · exact (continuous_sheet G _).comp ((hg ε).comp_continuous (by fun_prop) (h0 ε))
  · have hs : (b c).toFun (0, s) ∈ Subtype.val ⁻¹' (G.cutArc c).inner := hγ ▸ mem_range_self s
    have h1 : {x : Sheets G | sheetsProj G x = (b c).toFun (0, s)}.ncard = 2 :=
      (G.fibre_cut _ ⟨c, hs⟩).1
    have h2 : {x : Sheets G | sheetsProj G x = (b c).toFun (0, s)} ⊆
        {sheet G (k true) (g true (0, s))} := fun x hx => by
      obtain ⟨ε, rfl⟩ := hfull x s hx
      cases ε
      exacts [h, rfl]
    have h3 := ncard_le_ncard h2
    rw [h1, ncard_singleton] at h3
    omega
  · rintro x ⟨s, hs⟩
    obtain ⟨ε, hε⟩ := hfull x s hs.symm
    exact ⟨ε, s, hε⟩

end Published2.Links.SurfaceGluing
