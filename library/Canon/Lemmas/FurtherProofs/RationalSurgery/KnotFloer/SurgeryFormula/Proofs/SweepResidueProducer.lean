/-
The sweep of one residue at generic choices from the geometry of the surgery.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.LevelHookLow
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.SweepAdmissibleLast
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.SweepAdmissiblePoint
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.SweepCyclesMove
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.SweepGrading
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.SweepProducts
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.SweepPush
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.SweepResidue

/-!
# The sweep of a residue on the geometry of the surgery

For each residue a push of the window of the residue gives three quadruples of a sweep; beside the
first strand in the row of `z` two points off them serve as their basepoints.  Common data of the
three quadruples, whose marked points hold the basepoints, give the sweep of the residue at generic
choices.

Ozsváth and Szabó, *Knot Floer homology and rational surgeries*, Section 4.

## Main results

* `KnotFloer.SurgeryFormula.SurgeryGeometry.exists_residueProducer`: the sweep of one residue.
-/

open scoped Manifold ContDiff Topology Real ENNReal
open Set Filter Function Metric Manifold Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Diag FloerAnalysis.Weighted
  HeegaardFloer HeegaardFloer.CurveFamily
open FloerAnalysis.Degeneration (Gen)
open FloerAnalysis.Isotopy (abs_wave_le)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- Generic paths of a pair of a quadruple are generic paths of two families with its names. -/
private theorem holdsForGenericPath_of_pair {M : MultiDiagram 4} (Δ : MultiAnalyticData M)
    {i j : Fin 4} (hij : i ≠ j) {a b : Fin M.d → Circle → M.Surface} (ha : M.curve i = a)
    (hb : M.curve j = b) {B : Set M.Surface} {V : Set (SymmetricProductSpace M.Surface M.d)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : M.Surface => TangentSpace 𝓘(ℝ, ℂ) p}
    (hB : Δ.marked = B) (hV : Δ.nearDiagonal = V) (hg : Δ.metric = g)
    (h : ∃ J, IsNearlySymmetric (range ∘ a) (range ∘ b) B V g J)
    {P Q : M.PathOn → Prop} (hP : (Δ.pairData i j hij).HoldsForGenericPath P)
    (hPQ : ∀ J, P J → Q J) : HeegaardFloer.HoldsForGenericPath h Q := by
  subst ha hb hB hV hg
  obtain ⟨U, hU, hd, hUP⟩ := hP
  exact ⟨U, hU, hd, fun J hJ => hPQ _ (hUP J hJ)⟩

variable {K₀ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K₀}
  {q : ℕ} {n : ℤ}

namespace SurgeryGeometry

variable (G : SurgeryGeometry T q n)

set_option maxHeartbeats 400000 in
/-- **The sweep of one residue at generic choices**: three quadruples, a band along the second
curve and, for every small `v`, common data with the point at `v` in the band marked give, for
paths and families in generic sets, the sweep to the residue of the next window. -/
theorem exists_residueProducer (ho : T.PreservesOrientation (Manifold.sphereOrientation 3))
    {m : ℕ} {c : ℝ}
    (D : IsTwistedSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q n m 0 G.ε G.b c G.η
      G.φ G.γ (G.δ c m 0))
    (hN : (q : ℤ) < n + q * m) {Hb : Fin (G.t + 1) → ℝ → ℝ} {M : Fin (G.t + 1) → ℝ × ℝ → ℝ}
    (hM : G.F.IsBandLifts Hb M) {R : ℝ × ℝ → ℝ} {H₀ : ℝ → ℝ}
    (hH₀ : IsFractionalLift G.F G.a₀ G.δ₀ q (n + q * m) G.ε (G.b + c)
      (twistLevel q n m 0 G.ε (G.b + c)) (G.δ c m 0) (M G.F.μ) R H₀)
    (r : Fin q) :
    ∃ (cr : Fin 3 → Fin 4 → Fin (G.t + 1) → Circle → G.S) (ρ' : ℝ) (P : ℝ × ℝ → G.S),
      IsCurveBand T (level G.collar ∘ G.Φ) q (stackedLevel (n + q * m) G.a₀ G.δ₀
        (angleStrands G.σ (twistLevel q n m 0 G.ε (G.b + c)))) ρ' P ∧
      (∀ e i, CurveFamily.IsCurveFamily (cr e i)) ∧
      (∀ e (x : G.S), ∃ U ∈ 𝓝 x, ∃ Q : Bool × Bool → Set G.S,
        (∀ s, IsPreconnected (Q s) ∧ Q s ⊆ (⋃ i, ⋃ j, range (cr e i j))ᶜ) ∧
          U \ (⋃ i, ⋃ j, range (cr e i j)) ⊆ ⋃ s, Q s) ∧
      (∀ e i, G.F.wPoint ∉ circleSet (cr e i) ∧ G.F.zPoint ∉ circleSet (cr e i) ∧
        G.p ∉ circleSet (cr e i)) ∧
      (∀ᶠ x in 𝓝 (G.δ c m 0 (Circle.exp (windowParam G.a₀ G.δ₀ q 0 (1 / 4)))),
        x ∉ circleSet (fractionalFamily G.F (G.δ c m 0)) → ∀ e i, x ∉ circleSet (cr e i)) ∧
      ∃ ρ ∈ Ioo (0 : ℝ) (1 / 4), ∀ v ∈ Ioc 0 ρ,
        (∀ s : ℝ, |s| = v → P (windowParam G.a₀ G.δ₀ q 0 (1 / 4), s) ∉
            circleSet (fractionalFamily G.F (G.δ c m 0)) ∧
          ∃ x, P (windowParam G.a₀ G.δ₀ q 0 (1 / 4), s) = G.F.band G.F.μ (x, 1 / 4)) ∧
        ∀ (B : Set G.S) (V : Set (SymmetricProductSpace G.S (G.t + 1)))
          (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
            fun p : G.S => TangentSpace 𝓘(ℝ, ℂ) p),
          G.F.wPoint ∈ B → P (windowParam G.a₀ G.δ₀ q 0 (1 / 4), v) ∈ B →
          (∀ e, ∀ x ∉ ⋃ i, ⋃ j, range (cr e i j),
            ∃ z ∈ B, z ∈ connectedComponentIn (⋃ i, ⋃ j, range (cr e i j))ᶜ x) →
          (∀ e i, Disjoint (closure V) (torus (range ∘ cr e i))) →
          (∃ J, ∀ e i e' i', IsNearlySymmetric (range ∘ cr e i) (range ∘ cr e' i') B V g J) →
          ∀ r' : Fin q, (strandWindow q (n + q * m) (r' : ℕ) -
              strandWindow q (n + q * m) (r : ℕ) - 1) % (q : ℤ) = 0 →
          ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace G.S (G.t + 1))),
            ∃ (ha : ∃ J, IsNearlySymmetric (range ∘ G.F.lower)
                (range ∘ fractionalFamily G.F (G.δ c m 0)) B V g J)
              (h₀ : ∃ J, IsNearlySymmetric (range ∘ fractionalFamily G.F (G.δ c m 0))
                (range ∘ G.F.core) B V g J)
              (hc : ∃ J, IsNearlySymmetric (range ∘ G.F.lower) (range ∘ G.F.core) B V g J)
              (Sa S₀ Sc : (ℝ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
                TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ]
                  TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x) → Prop),
              (HeegaardFloer.HoldsForGenericPath ha Sa ∧ HeegaardFloer.HoldsForGenericPath h₀ S₀ ∧
                HeegaardFloer.HoldsForGenericPath hc Sc) ∧
              ∀ Ja ∈ O, ∀ J₀ ∈ O, ∀ Jc ∈ O,
                IsNearlySymmetricPathFor SymmetricProductSpace.mk V g Ja →
                IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₀ →
                IsNearlySymmetricPathFor SymmetricProductSpace.mk V g Jc →
                Sa Ja → S₀ J₀ → Sc Jc →
              ∃ Fs : Bool → (ℂ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
                  TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ]
                    TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x) → Prop,
                (∀ b, HoldsForGenericTriangleFamily (range ∘ G.F.lower)
                  (range ∘ fractionalFamily G.F (G.δ c m 0)) (range ∘ G.F.core) B V g Ja J₀ Jc
                  (Fs b)) ∧
                ∀ L, (∀ b, Fs b L) → D.HasResidueSweep Hb r r' Ja Jc L := by
  classical
  let _ : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have := G.F.isOfType.compactSpace
  have := G.F.isOfType.connectedSpace
  have := G.F.isOfType.t2Space
  have hι : Topology.IsEmbedding (level G.collar ∘ G.Φ) :=
    (Continuous.isClosedEmbedding
      ((contMDiff_level G.isCollar.isLocalDiffeomorph).continuous.comp G.Φ.continuous)
      fun x y e => G.Φ.injective (congrArg Prod.fst (G.isCollar.injective e))).isEmbedding
  have hq := D.second.strands.pos
  -- the heights
  obtain ⟨κ₀, hκ₀, hκ₀', -, hcl⟩ := D.exists_clear
  set κ := κ₀ with hκdef
  set ν := κ₀ / 2 with hνdef
  have hκ : 0 ≤ κ := hκ₀.le
  have hν : 0 < ν := half_pos hκ₀
  have hκν : κ + ν < 1 / 16 := by linarith
  have hκν8 : κ + ν < 1 / 8 := by linarith
  have hclear := fun s => (hcl κ ν hκ le_rfl hν.le (by linarith) s).1
  have hclear' := fun s => (hcl κ ν hκ le_rfl hν.le (by linarith) s).2
  -- the set the push avoids
  obtain ⟨ρ₀, hρ₀, hband⟩ := D.second.exists_isCurveBand G.isCollar G.isTunnel
  obtain ⟨P₀, hP₀⟩ := hband ρ₀ hρ₀ le_rfl
  obtain ⟨Z₀, hZ₀, hzZ₀, hplaces, hfar, hZ₀off⟩ :=
    D.exists_sweepAvoided G.le_eighth G.picture G.gap
  set below := (G.F.band G.F.μ '' (Icc G.F.s₀ (G.F.s₀ + 2 * π) ×ˢ Icc (-(1 / 4) : ℝ) 0)) ∩
    circleSet G.F.lower with hbelow
  have hbc : IsClosed below :=
    ((isCompact_Icc.prod isCompact_Icc).image
      (G.F.isBand G.F.μ).contMDiff.continuous).isClosed.inter
      (isClosed_iUnion_of_finite fun k =>
        (isCompact_range (G.F.isCurveFamily_lower.continuous k)).isClosed)
  set W := strandWindow q (n + q * m) (r : ℕ) with hW
  obtain ⟨ρ', P, e, Z, hP', hpush, hZZ, hrad, hmeet, hfix, hcross⟩ :=
    D.exists_sweepPush G.le_eighth hP₀ hκ hν hκν hclear hclear' (hZ₀.union hbc) W
      fun y _ hy => hy.elim (hZ₀off _) fun ⟨⟨⟨s, θ⟩, ⟨_, hθ⟩, he⟩, hlow⟩ => by
        have hθ' : |θ| ≤ 1 / 4 := abs_le.2 ⟨hθ.1, hθ.2.trans (by norm_num)⟩
        obtain ⟨l, hl, -⟩ := D.second.curve.exists_window_of_eq D.second.strands D.second.frame
          D.second.injective (hθ'.trans (by norm_num)) he.symm
        exact D.windowParam_notMem_lower l hθ' (hl ▸ hlow)
  have hzZ : G.F.zPoint ∈ Z := hZZ (Or.inl hzZ₀)
  have hKC : G.far ∪ G.short ⊆ Z := fun x hx => hZZ (Or.inl (hfar hx))
  have hlev : ∀ j, ∀ s ∈ G.F.level G.F.μ j, ∀ θ ∈ Icc (-(1 / 4) : ℝ) 0,
      G.F.band G.F.μ (s, θ) ∈ Z := fun j s hs θ hθ => hZZ (Or.inr ⟨by
    obtain ⟨k, hk⟩ : ∃ k : ℤ, s + k * (2 * π) ∈ Icc G.F.s₀ (G.F.s₀ + 2 * π) := by
      obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos s G.F.s₀
      exact ⟨k, by simpa [zsmul_eq_mul] using hk.1, by simpa [zsmul_eq_mul] using hk.2.le⟩
    exact ⟨(s + k * (2 * π), θ), ⟨hk, hθ⟩, (G.F.isBand G.F.μ).periodic_int _ _ _⟩,
    mem_iUnion.2 ⟨j, ((G.F.isRadial G.F.μ).mem_iff j (s, θ)
      (abs_lt.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)).2 hs⟩⟩)
  have hdip : ∀ u, e (graphCircle (G.F.band G.F.μ) (dipHeight κ G.F.s₀) u) =
      graphCircle (G.F.band G.F.μ) (dipHeight κ G.F.s₀) u := fun u =>
    hfix _ (Or.inl (Or.inl (Or.inr ⟨u, rfl⟩)))
  have W₁ := D.isWaveQuadruple_first G.free_tunnel G.free_meridian G.le_eighth hκ (by linarith)
    hclear
  have W₂ := D.isWaveQuadruple_second G.free_tunnel G.free_meridian G.le_eighth hκ hν hκν hclear
    hclear' hfix hcross
  have W₃ := D.isWaveQuadruple_third G.free_tunnel hκ hν hpush hκν8 hclear' hmeet hcross
  -- the products and the two points
  obtain ⟨θ₁, x₁, x₁', Z₁, hZ₁, hZ₁0, hθ₁, hx₁, hx₁', ρ₁, hρ₁, hprod₁⟩ := D.exists_firstProducts hP'
    hpush hzZ G.free hκ hν G.le_eighth hκν8 hclear
  obtain ⟨θ₂, x₂, x₂', Z₂, hZ₂, hZ₂0, hθ₂, hx₂, hx₂', ρ₂, hρ₂, hprod₂⟩ :=
    D.exists_secondProducts hP' hpush hzZ G.free hκ hν G.le_eighth hκν hclear hclear' hfix
  obtain ⟨θ₃, x₃, x₃', u₁, hu₁, hgu, hθ₃, hx₃, hx₃', ρ₃, hρ₃, hprod₃⟩ := D.exists_thirdProducts
    hP' hpush hzZ G.free hκ hν G.le_eighth hκν8 hclear' hrad
  obtain ⟨ρ₄, hρ₄, hrow, hseg, hpts⟩ := D.exists_row hP' hpush hzZ G.free hκ hν hκν8
  set y := windowParam G.a₀ G.δ₀ q 0 (1 / 4) with hy
  set cr : Fin 3 → Fin 4 → Fin (G.t + 1) → Circle → G.S :=
    ![waveFamilies G.F ![(1 / 4, 0), 0, dipWave]
        ![G.δ c m 0, G.F.core G.F.μ, graphCircle (G.F.band G.F.μ) (dipHeight κ G.F.s₀)],
      waveFamilies G.F ![(1 / 4, 0), dipWave, lowWave]
        ![G.δ c m 0, graphCircle (G.F.band G.F.μ) (dipHeight κ G.F.s₀),
          ⇑e ∘ graphCircle (G.F.band G.F.μ) (lowHeight κ ν G.F.s₀)],
      waveFamilies G.F ![(1 / 4, 0), lowWave, 0]
        ![G.δ c m 0, ⇑e ∘ graphCircle (G.F.band G.F.μ) (lowHeight κ ν G.F.s₀),
          G.F.core G.F.μ]] with hcr
  -- a point off the five families is off the three quadruples
  have hall : ∀ x, x ∉ circleSet G.F.lower ∪ circleSet G.F.core ∪
      circleSet (dipFamily G.F κ) ∪ circleSet (pushedFamily G.F κ ν e) →
      x ∉ circleSet (fractionalFamily G.F (G.δ c m 0)) → ∀ k i, x ∉ circleSet (cr k i) :=
    fun x hx hxA k i => by
    simp only [mem_union, not_or] at hx
    fin_cases k <;> simp only [hcr]
    · rw [waveFamilies_first]; fin_cases i
      exacts [hx.1.1.1, hxA, hx.1.1.2, hx.1.2]
    · rw [waveFamilies_second]; fin_cases i
      exacts [hx.1.1.1, hxA, hx.1.2, hx.2]
    · rw [waveFamilies_third]; fin_cases i
      exacts [hx.1.1.1, hxA, hx.2, hx.1.1.2]
  have hoff : ∀ s : ℝ, |s| ≤ ρ₄ → s ≠ 0 → ∀ k i, P (y, s) ∉ circleSet (cr k i) := fun s hs h0 =>
    hall _ (hseg s hs).2 fun hm => h0 ((hpush.mem_translates_iff (p := (y, s))
      (hs.trans_lt (by linarith [hρ₄.2]))).1 hm)
  have hradius : ∀ s : ℝ, |s| = 1 / 4 → ∀ k i,
      G.F.band G.F.μ (G.F.s₀, s) ∉ circleSet (cr k i) := fun s hs => by
    refine hall _ (fun hm => ?_) fun hm => D.segment_notMem hs.le (Or.inr hm)
    rcases hm with ((hm | hm) | hm) | hm
    · exact D.segment_notMem hs.le (Or.inl (Or.inl hm))
    · exact G.F.notMem_core (hs.trans_lt (by norm_num))
        (fun h => by norm_num [h] at hs) hm
    · obtain ⟨⟨-, hfp⟩, -⟩ := moveHeight_spec κ ν G.F.s₀
      have hr : |s| < 1 := hs.trans_lt (by norm_num)
      have := eq_height_of_mem_waveFamily (by norm_num [dipWave]) hfp (fun x =>
        ((moveHeight_mem hκ hν.le hκν8 G.F.s₀ x).1).trans (by norm_num)) hr hm
      rw [dipHeight, show G.F.s₀ - (G.F.s₀ + π) = π + ((-1 : ℤ) : ℝ) * (2 * π) by push_cast; ring,
        (productHeight_spec κ ν).1.2.int_mul (-1) π, (productHeight_pi (κ := κ) (δ := ν)).1] at this
      have h := abs_of_neg (show s < 0 by linarith)
      linarith
    · exact (hpush.radius_notMem_pushed hκ hν hκν8 hs.le (hrad s hs.le)).2 hm
  have hbase : ∀ k i, G.p ∉ circleSet (cr k i) := by
    have hK : G.p ∈ G.far ∪ G.short := Or.inl (G.picture.far.subset G.picture.base_mem)
    refine hall _ (fun hm => ?_) (D.base_notMem G.picture G.gap 2)
    rcases hm with ((hm | hm) | hm) | hm
    · exact D.base_notMem G.picture G.gap 0 hm
    · exact D.base_notMem G.picture G.gap 3 hm
    · obtain ⟨j, u, hu⟩ := mem_iUnion.1 hm
      obtain ⟨s, rfl⟩ := Circle.exp_surjective u
      rcases eq_or_ne j G.F.μ with rfl | hj
      · rw [dipFamily, waveFamily_self, graphCircle, Manifold.circleDescent_exp
          ((G.F.isBand G.F.μ).periodic_graph (moveHeight_spec κ ν G.F.s₀).1.2)] at hu
        exact G.picture.strip G.F.μ (s, _)
          (((moveHeight_mem hκ hν.le hκν8 G.F.s₀ s).1).le.trans (by norm_num)) (hu ▸ hK)
      · rw [dipFamily, waveFamily_exp _ _ hj] at hu
        exact G.picture.strip j (s, _)
          ((abs_wave_le _ s).trans (by norm_num [dipWave])) (hu ▸ hK)
    · exact Set.disjoint_left.1
        (D.disjoint_compact_last hpush hκ hν hκν8 G.picture G.gap hKC 1) hm hK
  refine ⟨cr, ρ', P, hP', fun k i => ?_, fun k => ?_, fun k i => ⟨hradius _ (by norm_num) k i,
    hradius _ (by norm_num) k i, hbase k i⟩, ?_, ?_⟩
  · fin_cases k
    exacts [W₁.isCurveFamily i, W₂.isCurveFamily i, W₃.isCurveFamily i]
  · have hw := hradius (-(1 / 4)) (by norm_num) k
    fin_cases k
    exacts [(W₁.diagram _ hw).exists_preconnected_cover,
      (W₂.diagram _ hw).exists_preconnected_cover, (W₃.diagram _ hw).exists_preconnected_cover]
  · have h0 := (hseg 0 (by simpa using hρ₄.1.le)).2
    rw [← hpush.apply_zero] at h0
    have hcl' : IsClosed (circleSet G.F.lower ∪ circleSet G.F.core ∪
        circleSet (dipFamily G.F κ) ∪ circleSet (pushedFamily G.F κ ν e)) := by
      have hc := fun {f : Fin (G.t + 1) → Circle → G.S} (hf : IsCurveFamily f) =>
        (isClosed_iUnion_of_finite fun k => (isCompact_range (hf.continuous k)).isClosed :
          IsClosed (circleSet f))
      refine ((( hc G.F.isCurveFamily_lower).union (hc G.F.isCurveFamily_core)).union
        (hc ?_)).union (hc ?_)
      · have := W₁.isCurveFamily 3
        rw [waveFamilies_first] at this
        exact this
      · have := W₂.isCurveFamily 3
        rw [waveFamilies_second] at this
        exact this
    filter_upwards [hcl'.isOpen_compl.mem_nhds h0] with x hx hxA using hall x hx hxA
  obtain ⟨σ₁, hσ₁, hc₁⟩ := D.exists_nhds_cycle_first hP' hpush hzZ G.free hκ hν
    MinusParity.systemInputs hκν8
  obtain ⟨σ₂, hσ₂, hc₂⟩ := D.exists_nhds_cycle_second hP' hpush hzZ G.free hκ hν
    MinusParity.systemInputs hκν hclear
  obtain ⟨σ₃, hσ₃, hc₃⟩ := D.exists_nhds_cycle_third hP' hpush hzZ G.free hκ hν
    MinusParity.systemInputs hκν hclear' hrad hfix
  obtain ⟨τ₁, hτ₁, ht₁⟩ := D.exists_cycle_move_first hP' hpush hzZ G.free hκ hν hκν8
  obtain ⟨τ₂, hτ₂, ht₂⟩ := D.exists_cycle_move_second hP' hpush hzZ G.free hκ hν hκν8 hdip
  obtain ⟨τ₃, hτ₃, ht₃⟩ :=
    G.exists_cycle_move_third ho BDC.moveInputs D hP' hpush hzZ hκ hν hκν8 hrad
  set ρc := min (min (min σ₁ σ₂) (min σ₃ τ₁)) (min τ₂ τ₃) with hρcdef
  have hρc : ρc ∈ Ioo (0 : ℝ) (1 / 4) :=
    ⟨lt_min (lt_min (lt_min hσ₁.1 hσ₂.1) (lt_min hσ₃.1 hτ₁.1)) (lt_min hτ₂.1 hτ₃.1),
      (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt hτ₂.2)⟩
  set ρ := min (min (min ρ₁ ρ₂) (min ρ₃ ρ₄)) ρc
  have hρ : ρ ∈ Ioo (0 : ℝ) (1 / 4) :=
    ⟨lt_min (lt_min (lt_min hρ₁.1 hρ₂.1) (lt_min hρ₃.1 hρ₄.1)) hρc.1,
      (min_le_right _ _).trans_lt hρc.2⟩
  have hle : ρ ≤ ρ₁ ∧ ρ ≤ ρ₂ ∧ ρ ≤ ρ₃ ∧ ρ ≤ ρ₄ ∧ ρ ≤ ρc := by
    simp only [ρ, min_le_iff, le_refl, true_or, or_true, and_self]
  refine ⟨ρ, hρ, fun v hv => ⟨fun s hs => ?_, fun B V g hwB hpB hmeetB hclV hJ r' hwin => ?_⟩⟩
  · have hs0 : s ≠ 0 := fun h => by rw [h, abs_zero] at hs; linarith [hv.1]
    have hs4 : |s| ≤ ρ₄ := hs ▸ hv.2.trans hle.2.2.2.1
    obtain ⟨⟨x, -, hx⟩, -⟩ := hpts s hs0 hs4 _ rfl
    exact ⟨fun hm => hs0 ((hpush.mem_translates_iff (p := (y, s))
      (hs4.trans_lt (by linarith [hρ₄.2]))).1 hm), x, hx⟩
  obtain ⟨J, hJ⟩ := hJ
  obtain ⟨⟨⟨hs₁, hs₂⟩, hs₃, ht₁'⟩, ht₂', ht₃'⟩ : ((v ≤ σ₁ ∧ v ≤ σ₂) ∧ v ≤ σ₃ ∧ v ≤ τ₁) ∧
      v ≤ τ₂ ∧ v ≤ τ₃ := by
    have := hv.2.trans hle.2.2.2.2
    simpa only [hρcdef, le_min_iff] using this
  have hv₄ : v ∈ Ioc 0 ρ₄ := ⟨hv.1, hv.2.trans hle.2.2.2.1⟩
  have hp := hoff v (by rw [abs_of_pos hv.1]; exact hv₄.2) hv.1.ne'
  have hm' := hoff (-v) (by rw [abs_neg, abs_of_pos hv.1]; exact hv₄.2) (neg_ne_zero.2 hv.1.ne')
  have hw := fun k i => hradius (-(1 / 4)) (by norm_num) k i
  obtain ⟨⟨_, hadm₁⟩, _, hadm₂⟩ := D.isAdmissible_sweep_points G.le_eighth hι (by
      rw [abs_of_pos (by linarith [D.radius_lt])]
      linarith [G.le_half, D.neg]) (by
      have : (1 : ℤ) ≤ q := by exact_mod_cast hq
      linarith) G.picture G.gap G.free G.quadrant hP' hpush hκ hν hκν8
    (fun x hx => hZZ (Or.inl (hplaces hx))) hKC W₁ W₂ (hρ₄.2.trans (by norm_num))
    (fun s hs => (hseg s hs).2) hv₄
  have hadm₃ := D.isAdmissible_last hpush hP' hκ hν hκν G.free hrad hlev G.picture G.gap hKC
    G.quadrant W₃ hH₀.isLift hH₀.degree hN (hw 2)
  let Δ₁ : MultiAnalyticData (W₁.diagram _ (hp 0)) :=
    ⟨B, V, g, ⟨J, fun i j => hJ 0 i 0 j⟩, hmeetB 0, fun _ => hpB, hclV 0⟩
  let Δ₂ : MultiAnalyticData (W₂.diagram _ (hp 1)) :=
    ⟨B, V, g, ⟨J, fun i j => hJ 1 i 1 j⟩, hmeetB 1, fun _ => hpB, hclV 1⟩
  let Δ₃ : MultiAnalyticData (W₃.diagram _ (hw 2)) :=
    ⟨B, V, g, ⟨J, fun i j => hJ 2 i 2 j⟩, hmeetB 2, fun _ => hwB, hclV 2⟩
  -- the corners of the chain
  have hWr : (n + q * m) * W % q = ((r : ℕ) : ℤ) :=
    D.mul_strandWindow_emod ⟨Int.natCast_nonneg _, by exact_mod_cast r.2⟩
  have hWr' : (n + q * m) * (W + 1) % q = ((r' : ℕ) : ℤ) := by
    obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hwin
    rw [show W + 1 = strandWindow q (n + q * m) (r' : ℕ) + q * -k by linarith, mul_add,
      mul_left_comm, Int.add_mul_emod_self_left]
    exact D.mul_strandWindow_emod ⟨Int.natCast_nonneg _, by exact_mod_cast r'.2⟩
  have hcorner : ∀ (j : ℤ) (k : Fin q) (z : Gen (fractionalFamily G.F (G.δ c m 0)) G.F.core),
      j % q = ((k : ℕ) : ℤ) →
      z.1 = moveTuple G.F (1 / 4, 0) 0 (G.F.band G.F.μ
        (G.F.s₀ + π + strandOffset q G.ε (G.b + c) G.F.s₀ j, 0)) → z = D.secondCorner k := by
    intro j k z hj hz
    refine Subtype.ext (hz.trans ?_)
    rw [← D.moveTuple_eq_secondCorner hq k 0, zero_mul, add_zero,
      twistLevel_offset (G.b + c) G.F.s₀ _ (by norm_num), (G.F.isBand G.F.μ).periodic_int]
    have hk : ((k : ℕ) : ℤ) % q = k := Int.emod_eq_of_lt (Int.natCast_nonneg _)
      (by exact_mod_cast k.2)
    simp only [strandOffset, hj, hk]
  have e₀ : x₁ (r : ℕ) = D.secondCorner r := hcorner _ r _ (Int.emod_eq_of_lt
    (Int.natCast_nonneg _) (by exact_mod_cast r.2)) (hx₁ _)
  have e₁ : x₂ (r : ℕ) = x₁' (r : ℕ) := Subtype.ext ((hx₂ _).trans (hx₁' _).symm)
  have e₂ : x₃ = x₂' (r : ℕ) := Subtype.ext (by
    rw [hx₃, hx₂']
    simp only [strandOffset, hWr, Int.emod_eq_of_lt (Int.natCast_nonneg (r : ℕ))
      (by exact_mod_cast r.2 : ((r : ℕ) : ℤ) < q)])
  have e₃ : x₃' = D.secondCorner r' := hcorner _ r' _ hWr' hx₃'
  have hns : ∀ {k i j} {a b : Fin (G.t + 1) → Circle → G.S}, cr k i = a → cr k j = b →
      ∃ J, IsNearlySymmetric (range ∘ a) (range ∘ b) B V g J := fun {k i j a b} ha hb =>
    ⟨J, ha ▸ hb ▸ hJ k i k j⟩
  have hcurve₁ := fun i => congrFun (waveFamilies_first (F := G.F) κ (G.δ c m 0)) i
  have hcurve₂ := fun i => congrFun (waveFamilies_second (F := G.F) κ ν (G.δ c m 0) e) i
  have hcurve₃ := fun i => congrFun (waveFamilies_third (F := G.F) κ ν (G.δ c m 0) e) i
  have hm₁ := hasGenericMove_of_quadruple (M := W₁.diagram _ (hp 0)) Δ₁ (0 : Fin 1)
    MinusParity.systemInputs rfl hadm₁ Plus.hasPlusTriangleFacts (hcurve₁ 0) (hcurve₁ 1)
    (hcurve₁ 2) (hcurve₁ 3) rfl rfl rfl (fun i => hm' 0 i) (fun i => hp 0 i)
    (h₁₂ := hns (k := 0) (i := 1) (j := 2) (hcurve₁ 1) (hcurve₁ 2))
    (h₂₃ := hns (k := 0) (i := 2) (j := 3) (hcurve₁ 2) (hcurve₁ 3))
    (x := x₁ (r : ℕ)) (x' := x₁' (r : ℕ)) (τ := θ₁) (ℓ := 0) (by
      obtain ⟨O, hO, h⟩ := hc₁ v ⟨hv.1, hs₁⟩ W₁ (hp 0) hadm₁ Δ₁ (x₁ (r : ℕ)) _ (hx₁ _) 0
      exact ⟨O, hO, holdsForGenericPath_of_pair Δ₁ (i := 1) (j := 2) (by decide)
        (hcurve₁ 1) (hcurve₁ 2) rfl rfl rfl _ h fun _ h => h⟩)
    (⟨univ, univ_mem, holdsForGenericPath_of_pair Δ₁ (i := 2) (j := 3) (by decide)
      (hcurve₁ 2) (hcurve₁ 3) rfl rfl rfl _
      (ht₁ v ⟨hv.1, ht₁'⟩ W₁ (hp 0) Δ₁ θ₁ Z₁ hZ₁ hZ₁0 hθ₁)
      fun _ h _ N y => h N 0 y⟩) (by
      obtain ⟨O, hO, h⟩ := exists_nhds_product_of_meetsGeneric (hcurve₁ 1) (hcurve₁ 2) (hcurve₁ 3)
        (Δ := Δ₁) rfl rfl rfl (hprod₁ v ⟨hv.1, hv.2.trans hle.1⟩ W₁ (hp 0) hadm₁ Δ₁)
      refine ⟨O, hO, fun J₁ o₁ J₂ o₂ J₃ o₃ p₁ p₂ p₃ Q hQ => ?_⟩
      obtain ⟨L, hL, h'⟩ := h J₁ o₁ J₂ o₂ J₃ o₃ p₁ p₂ p₃ Q hQ
      exact ⟨L, hL, fun N => h' (r : ℕ) N 0⟩)
  have hm₂ := hasGenericMove_of_quadruple (M := W₂.diagram _ (hp 1)) Δ₂ (0 : Fin 1)
    MinusParity.systemInputs rfl hadm₂ Plus.hasPlusTriangleFacts (hcurve₂ 0) (hcurve₂ 1)
    (hcurve₂ 2) (hcurve₂ 3) rfl rfl rfl (fun i => hm' 1 i) (fun i => hp 1 i)
    (h₁₂ := hns (k := 1) (i := 1) (j := 2) (hcurve₂ 1) (hcurve₂ 2))
    (h₂₃ := hns (k := 1) (i := 2) (j := 3) (hcurve₂ 2) (hcurve₂ 3))
    (x := x₂ (r : ℕ)) (x' := x₂' (r : ℕ)) (τ := θ₂) (ℓ := 0) (by
      obtain ⟨O, hO, h⟩ := hc₂ v ⟨hv.1, hs₂⟩ W₂ (hp 1) hadm₂ Δ₂ (x₂ (r : ℕ)) _ (hx₂ _) 0
      exact ⟨O, hO, holdsForGenericPath_of_pair Δ₂ (i := 1) (j := 2) (by decide)
        (hcurve₂ 1) (hcurve₂ 2) rfl rfl rfl _ h fun _ h => h⟩)
    (⟨univ, univ_mem, holdsForGenericPath_of_pair Δ₂ (i := 2) (j := 3) (by decide)
      (hcurve₂ 2) (hcurve₂ 3) rfl rfl rfl _
      (ht₂ v ⟨hv.1, ht₂'⟩ W₂ (hp 1) Δ₂ θ₂ Z₂ hZ₂ hZ₂0 hθ₂)
      fun _ h _ N y => h N 0 y⟩) (by
      obtain ⟨O, hO, h⟩ := exists_nhds_product_of_meetsGeneric (hcurve₂ 1) (hcurve₂ 2) (hcurve₂ 3)
        (Δ := Δ₂) rfl rfl rfl (hprod₂ v ⟨hv.1, hv.2.trans hle.2.1⟩ W₂ (hp 1) hadm₂ Δ₂)
      refine ⟨O, hO, fun J₁ o₁ J₂ o₂ J₃ o₃ p₁ p₂ p₃ Q hQ => ?_⟩
      obtain ⟨L, hL, h'⟩ := h J₁ o₁ J₂ o₂ J₃ o₃ p₁ p₂ p₃ Q hQ
      exact ⟨L, hL, fun N => h' (r : ℕ) N 0⟩)
  have hm₃ := hasGenericMove_of_quadruple (M := W₃.diagram _ (hw 2)) Δ₃ (0 : Fin 1)
    MinusParity.systemInputs rfl hadm₃ Plus.hasPlusTriangleFacts (hcurve₃ 0) (hcurve₃ 1)
    (hcurve₃ 2) (hcurve₃ 3) rfl rfl rfl (fun i => hm' 2 i) (fun i => hp 2 i)
    (h₁₂ := hns (k := 2) (i := 1) (j := 2) (hcurve₃ 1) (hcurve₃ 2))
    (h₂₃ := hns (k := 2) (i := 2) (j := 3) (hcurve₃ 2) (hcurve₃ 3))
    (x := x₃) (x' := x₃') (τ := θ₃)
    (ℓ := if (q : ℤ) ∣ W + 1 then 1 else 0) (by
      obtain ⟨O, hO, h⟩ := hc₃ v ⟨hv.1, hs₃⟩ W₃ (hw 2) hadm₃ Δ₃ x₃ _ hx₃ 0
      exact ⟨O, hO, holdsForGenericPath_of_pair Δ₃ (i := 1) (j := 2) (by decide)
        (hcurve₃ 1) (hcurve₃ 2) rfl rfl rfl _ h fun _ h => h⟩)
    (⟨univ, univ_mem, holdsForGenericPath_of_pair Δ₃ (i := 2) (j := 3) (by decide)
      (hcurve₃ 2) (hcurve₃ 3) rfl rfl rfl _
      (ht₃ v ⟨hv.1, ht₃'⟩ W₃ (hw 2) Δ₃ θ₃ u₁ hu₁ hgu hθ₃)
      fun _ h _ N y => h N 0 y⟩) (by
      obtain ⟨O, hO, h⟩ := exists_nhds_product_of_meetsGeneric (hcurve₃ 1) (hcurve₃ 2) (hcurve₃ 3)
        (Δ := Δ₃) rfl rfl rfl (hprod₃ v ⟨hv.1, hv.2.trans hle.2.2.1⟩ W₃ (hw 2) hadm₃ Δ₃)
      refine ⟨O, hO, fun J₁ o₁ J₂ o₂ J₃ o₃ p₁ p₂ p₃ Q hQ => ?_⟩
      obtain ⟨L, hL, h'⟩ := h J₁ o₁ J₂ o₂ J₃ o₃ p₁ p₂ p₃ Q hQ
      refine ⟨L, hL, fun N y _ => (h' N 0 y).trans ?_⟩
      rw [apply_ite (Int.cast : ℤ → ZMod 0), Int.cast_one, Int.cast_zero]
      congr)
  rw [e₀] at hm₁
  rw [e₁] at hm₂
  rw [e₂, e₃] at hm₃
  have hM₁ := D.isMoveTriple_first hκ (by linarith) hclear
  have hM₂ := D.isMoveTriple_second hκ hν hκν hclear hclear' e hfix
  have hM₃ := D.isMoveTriple_third hpush hκ hν hκν8 hclear'
  obtain ⟨R', hR'⟩ := hrow v hv₄
  exact D.exists_residueSweep hM hH₀ hwin hpush hκ hν hκν8 hrad hdip hM₁.second hM₂.second
    hM₃.second (G.exists_core_span ho) ⟨hv.1, hv.2.trans_lt hρ.2⟩
    ⟨R', hR'.1, hR'.2.1, hR'.2.2.1, fun x hx => (hR'.2.2.2 x hx).2⟩
    (fun s hs => (hseg s (hs.trans hv₄.2)).2) hm₁ hm₂ hm₃

end SurgeryGeometry

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
