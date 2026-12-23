import Canon.Lemmas.FloerAnalysis.SURG.Proofs.TriangleTopCounts
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.Proofs.TranslateCounts
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.Proofs.TriangleGeneratorTriangles
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.Proofs.TriangleTopProduct

/-!
# The models of the surgery triangle

When the linearised triangle equations are Fredholm with the index of the class, products of the
regions of small translates and of the regions at the tops are counted oddly; so the generators
have their small triangles and the tops their even lists.  Together with the two cycles this makes
the quadruples of small width models of the surgery triangle.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.Surgery.hasTriangleModels_of_fredholm`: the models.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily Manifold3

open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.Surgery

open _root_.FloerAnalysis _root_.FloerAnalysis.Surgery

open FurtherProofs.DInvariant

/-- **The models of the surgery triangle**, from Fredholm linearisations of triangles. -/
theorem hasTriangleModels_of_fredholm {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {t : ℕ} (F : TriangleFrame S t)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hfred : ∀ (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (i j l : Fin 4),
      i ≠ j → j ≠ l → i ≠ l →
        HasTriangleFredholm (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l)
          Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
            (complexStructurePath _) 1 p ∧
        HasTriangleFredholmIndex (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l)
          Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
            (complexStructurePath _) 1 p) :
    HasTriangleModels F :=
  hasTriangleModels_of_parts F fun hS hcoarse Q K circ lo hi ch q hfar z hzQ _ => by
    have : CompactSpace S := hS.compactSpace
    obtain ⟨ε₁, hε₁, hsm⟩ := F.exists_smallTriangles (hS := hS) hfar hcoarse
    obtain ⟨ε₂, hε₂, hadm⟩ := F.exists_admissible (hS := hS) hfar hcoarse
    refine ⟨min (min ε₁ ε₂) (min (1 / 16) (F.radius / 2)), lt_min (lt_min hε₁ hε₂)
      (lt_min (by norm_num) (by linarith [F.radius_pos])), fun ε hε hε' hlt h hc Δ => ?_⟩
    simp only [lt_min_iff] at hlt
    obtain ⟨⟨h1, h2⟩, h16, hr⟩ := hlt
    have h4 : ε < 1 / 4 := by linarith
    have hcount : ∀ i j l : Fin 4, i ≠ j → j ≠ l → i ≠ l →
        HasTranslateCounts (F.quadruple h hS hc) Δ i j l := fun i j l hij hjl hil =>
      hasTranslateCounts_of_fredholm hp hp' Δ hij hjl hil (hfred _ Δ i j l hij hjl hil).1
        (hfred _ Δ i j l hij hjl hil).2
    obtain ⟨hfirst, hsecond⟩ := hsm ε hε hε' h1 h hc Δ
      (hcount 0 1 2 (by decide) (by decide) (by decide))
      (hcount 0 2 3 (by decide) (by decide) (by decide)) z hzQ
    -- the tops
    have heven := h.hasEvenTriangles_tops h16 hr.le hS hc Δ fun {σ m c} hσmc T => by
      have : ConnectedSpace S := hS.connectedSpace
      obtain ⟨n₀, n₁, n₂, n₃⟩ := h.base_notMem
      refine T.hasOddCountAt (v := ⟨F.topThird, F.topThird_mem ε⟩) h h4 hσmc hS hc
        (hadm ε hε hε' h2 h hc).1 hp hp' Δ
        (hfred _ Δ 1 2 3 (by decide) (by decide) (by decide)).1
        (hfred _ Δ 1 2 3 (by decide) (by decide) (by decide)).2 rfl
        ⟨fun e => e.elim (fun e => e.elim n₁ n₂) n₃, T.base_notMem h4 h.le_radius hσmc⟩
        (fun x hx => ?_) (fun x hx => ⟨fun e => hx.1 (Or.inl (Or.inl e)),
          fun e => hx.1 (Or.inl (Or.inr e)), fun e => hx.1 (Or.inr e)⟩) fun x hx => hx.2
      have hKc : IsClosed (⋃ k, T.K k) := isClosed_iUnion_of_finite fun k =>
        ((T.region k).image_eq ▸ (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
          (T.region k).inv_continuousOn).isClosed
      refine closure_mono (fun y hy => ?_)
        ((F.quadruple h hS hc).dense_compl_curves.open_subset_closure_inter hKc.isOpen_compl hx)
      exact ⟨fun e => hy.2 (e.elim (fun e => e.elim
        (fun e => mem_iUnion.2 ⟨1, e⟩) fun e => mem_iUnion.2 ⟨2, e⟩)
        fun e => mem_iUnion.2 ⟨3, e⟩), fun k hk => hy.1 (mem_iUnion.2 ⟨k, hk⟩)⟩
    exact ⟨h.holdsForGenericPath_topFirst h4 hr.le hS hc Δ,
      h.holdsForGenericPath_topSecond h4 hr.le hS hc Δ, heven, hfirst, hsecond⟩

end FurtherProofs.DInvariant.FloerAnalysis.Surgery

end
