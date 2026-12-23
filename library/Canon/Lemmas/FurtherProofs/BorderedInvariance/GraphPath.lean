/-
The type A module for generic structures along paths of graphs over bands.
-/
import Canon.Lemmas.FurtherProofs.BorderedGlue.Isotopy
import Canon.Lemmas.FurtherProofs.BorderedInvariance.SmallMoves

/-!
# Paths of graphs

The β-circles of a right piece may be given as graphs of functions over disjoint bands.  As long as
the graphs cross the glued lower circles, the functions can be moved along a segment: each graph is
the core of a band inside the given one, in which the next graphs are small translates.

## Main results

* `FurtherProofs.BorderedGlue.isCircleSystem_graph`: graphs over bands are systems of circles.
* `FurtherProofs.BorderedGlue.hasGenericModule_iff_of_graphs`: the modules at the two ends of a
  segment of graphs.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function HeegaardFloer Manifold3 FloerAnalysis BorderedFloer BorderedFloer.Gluing
open FloerAnalysis.Isotopy (IsBandFamily IsCircleSystem IsTransverse isSmoothCircleIsotopy_mono
  contMDiff_circleDescent_family)

noncomputable section

namespace FurtherProofs.BorderedGlue

section Graphs

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {n : Type*}
  {K : Set S} {G : n → ℝ × ℝ → S} {f : n → ℝ → ℝ}

/-- Smooth periodic functions with values in the strip. -/
structure IsStripFunction (f : n → ℝ → ℝ) : Prop where
  /-- They are smooth. -/
  contDiff : ∀ i, ContDiff ℝ ∞ (f i)
  /-- The argument is an angle. -/
  periodic : ∀ i, Periodic (f i) (2 * π)
  /-- Their values are in the strip. -/
  abs_lt : ∀ i u, |f i u| < 1

/-- The room that a graph leaves in the strip. -/
theorem IsStripFunction.abs_add_lt (hf : IsStripFunction f) (i : n) (u : ℝ) {y : ℝ} (hy : |y| < 1) :
    |f i u + (1 - f i u ^ 2) / 2 * y| < 1 := by
  have h := hf.abs_lt i u
  have hg : 0 < (1 - f i u ^ 2) / 2 := by
    have := (sq_lt_one_iff_abs_lt_one _).2 h
    linarith
  calc |f i u + (1 - f i u ^ 2) / 2 * y| ≤ |f i u| + (1 - f i u ^ 2) / 2 * |y| := by
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_of_pos hg]
    _ < |f i u| + (1 - f i u ^ 2) / 2 := by
        have := mul_lt_of_lt_one_right hg hy
        linarith
    _ ≤ 1 := by nlinarith [sq_abs (f i u), sq_nonneg (1 - |f i u|)]

/-- **The bands about graphs.** -/
theorem IsStripFunction.isBandFamily (hf : IsStripFunction f) (hG : IsBandFamily K G) :
    IsBandFamily K fun i (p : ℝ × ℝ) => G i (p.1, f i p.1 + (1 - f i p.1 ^ 2) / 2 * p.2) := by
  refine FarFloer.Signs.isBandFamily_shear (g := fun i u => (1 - f i u ^ 2) / 2) hG hf.contDiff
    (fun i => (contDiff_const.sub ((hf.contDiff i).pow 2)).div_const 2) hf.periodic
    (fun i u => by simp only [hf.periodic i u]) (fun i u => ?_) fun i u y => hf.abs_add_lt i u
  have := (sq_lt_one_iff_abs_lt_one _).2 (hf.abs_lt i u)
  exact (show (0 : ℝ) < (1 - f i u ^ 2) / 2 by linarith).ne'

/-- **Graphs over bands** form a system of circles. -/
theorem isCircleSystem_graph (hG : IsBandFamily K G) (hf : IsStripFunction f) :
    IsCircleSystem K fun i u => G i (u, f i u) := by
  simpa using FarFloer.Signs.isCircleSystem_core (hf.isBandFamily hG)

/-- The functions on a segment. -/
def segment (f g : n → ℝ → ℝ) (t : ℝ) (i : n) (u : ℝ) : ℝ :=
  f i u + t * (g i u - f i u)

/-- Between strip functions there are strip functions. -/
theorem IsStripFunction.segment (hf : IsStripFunction f) {g : n → ℝ → ℝ} (hg : IsStripFunction g)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : IsStripFunction (segment f g t) where
  contDiff i := (hf.contDiff i).add (contDiff_const.mul ((hg.contDiff i).sub (hf.contDiff i)))
  periodic i u := by simp only [BorderedGlue.segment, hf.periodic i u, hg.periodic i u]
  abs_lt i u := by
    have h := (convex_ball (0 : ℝ) 1) (mem_ball_zero_iff.2 (hf.abs_lt i u))
      (mem_ball_zero_iff.2 (hg.abs_lt i u)) (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at h
    convert h using 2
    simp only [BorderedGlue.segment, smul_eq_mul]
    ring

/-- Graphs over bands are isotopic. -/
theorem isSmoothCircleIsotopy_graph {m : ℕ} {G : Fin m → ℝ × ℝ → S} (hG : IsBandFamily K G)
    {f g : Fin m → ℝ → ℝ} (hf : IsStripFunction f) (hg : IsStripFunction g) :
    IsSmoothCircleIsotopy K (fun i => Manifold.circleDescent fun u => G i (u, f i u))
      fun i => Manifold.circleDescent fun u => G i (u, g i u) := by
  have hper : ∀ i t, Periodic (fun u => G i (u, segment f g t i u)) (2 * π) := fun i t u => by
    simp only [segment, hf.periodic i u, hg.periodic i u]
    exact (hG.isBand i).periodic u _
  refine ⟨fun i p => Manifold.circleDescent (fun u => G i (u, segment f g p.1 i u)) p.2,
    fun i => contMDiff_circleDescent_family (c := fun p => G i (p.2, segment f g p.1 i p.2))
      ((hG.isBand i).contMDiff.comp (contDiff_snd.prodMk (((hf.contDiff i).comp contDiff_snd).add
        (contDiff_fst.mul (((hg.contDiff i).comp contDiff_snd).sub
          ((hf.contDiff i).comp contDiff_snd))))).contMDiff) (hper i), ?_, ?_, fun t ht => ?_⟩
  · exact congrArg range (funext fun i => by simp [segment])
  · exact congrArg range (funext fun i => by simp [segment])
  · have hs := isCircleSystem_graph hG (hf.segment hg ht)
    have hr : ∀ i, (range fun u => Manifold.circleDescent (fun u => G i (u, segment f g t i u)) u) =
        range fun u => G i (u, segment f g t i u) := fun i =>
      Manifold.range_circleDescent (hper i t)
    refine ⟨fun i => ⟨hs.isSmoothEmbedding_circleDescent i, (hr i).symm ▸
      disjoint_left.2 fun x ⟨θ, hθ⟩ => hθ ▸ hs.notMem i θ⟩, fun i j hij => ?_⟩
    have h : Disjoint _ _ := hs.disjoint hij
    rw [← hr i, ← hr j] at h
    exact h

end Graphs

variable {k : ℕ} {W : PointedMatchedCircle k} {M₀ : AInfinityModule (borderedDGA W)}
  {L : AnalyticBorderedDiagram W.reverse} [NeZero L.genus] {H : AnalyticBorderedDiagram W}
  {K : Set (GluedSurface L H)} {G : Fin H.genus → ℝ × ℝ → GluedSurface L H}
  {c c' : Fin H.genus → Circle → GluedSurface L H} {f g : Fin H.genus → ℝ → ℝ}

omit [NeZero L.genus] in
/-- Circles transverse to the glued lower circles cross them. -/
theorem crossesLower_circleDescent {γ : Fin H.genus → ℝ → GluedSurface L H}
    (hγ : IsCircleSystem K γ) (ht : IsTransverse (lowerCurve L H) γ) :
    CrossesLower L H fun i => Manifold.circleDescent (γ i) := by
  intro q j s w hsw
  have he : Manifold.circleDescent (lowerCurve L H ((lowerIndex L H).symm q)) =
      lowerCircle L H q :=
    (Manifold.circleDescent_comp_exp _).trans
      (congrArg (lowerCircle L H) ((lowerIndex L H).apply_symm_apply q))
  have := ht.velocity_circleDescent isCircleSystem_lowerCurve hγ ((lowerIndex L H).symm q) j s w
  rw [he] at this
  exact this hsw

omit [NeZero L.genus] in
/-- Circles that are graphs over bands are isotopic to all graphs. -/
theorem isSmoothCircleIsotopy_of_graph (hG : IsBandFamily K G) (hf : IsStripFunction f)
    (hg : IsStripFunction g) (hc : ∀ i, range (c i) = range fun u => G i (u, f i u)) :
    IsSmoothCircleIsotopy K c fun i => Manifold.circleDescent fun u => G i (u, g i u) :=
  let ⟨F, hF, h0, h1, hall⟩ := isSmoothCircleIsotopy_graph hG hf hg
  ⟨F, hF, h0.trans (congrArg range (funext fun i => (Manifold.range_circleDescent
    ((isCircleSystem_graph hG hf).periodic i)).trans (hc i).symm)), h1, hall⟩

omit [NeZero L.genus] in
/-- Graphs over bands are disjoint circles. -/
theorem pairwise_disjoint_graph (hG : IsBandFamily K G) (hg : IsStripFunction g) :
    Pairwise fun i j => Disjoint (range (Manifold.circleDescent fun u => G i (u, g i u)))
      (range (Manifold.circleDescent fun u => G j (u, g j u))) := fun i j hij => by
  have hs := isCircleSystem_graph hG hg
  have h : Disjoint _ _ := hs.disjoint hij
  rwa [← Manifold.range_circleDescent (hs.periodic i),
    ← Manifold.range_circleDescent (hs.periodic j)] at h

/-- If a system of the right piece consists of graphs, all graphs are systems. -/
theorem IsRightSystem.graph (h : IsRightSystem L H c) (hG : IsBandFamily K G)
    (hK : fixedSide L H ⊆ K) (hf : IsStripFunction f) (hg : IsStripFunction g)
    (hc : ∀ i, range (c i) = range fun u => G i (u, f i u)) :
    IsRightSystem L H fun i => Manifold.circleDescent fun u => G i (u, g i u) :=
  h.move (isSmoothCircleIsotopy_mono (isSmoothCircleIsotopy_of_graph hG hf hg hc) hK)
    (fun i => (isCircleSystem_graph hG hg).isSmoothEmbedding_circleDescent i)
    (pairwise_disjoint_graph hG hg)

/-- If a node consists of graphs, all graphs that cross the lower circles are nodes. -/
theorem IsRightNode.graph {Q : Set (GluedSurface L H)} (h : IsRightNode L H Q c) (hQ : Q.Finite)
    (hG : IsBandFamily (fixedSide L H ∪ Q) G) (hf : IsStripFunction f) (hg : IsStripFunction g)
    (hc : ∀ i, range (c i) = range fun u => G i (u, f i u))
    (ht : IsTransverse (lowerCurve L H) fun i u => G i (u, g i u)) :
    IsRightNode L H Q fun i => Manifold.circleDescent fun u => G i (u, g i u) :=
  h.move hQ (isSmoothCircleIsotopy_of_graph hG hf hg hc)
    (fun i => (isCircleSystem_graph hG hg).isSmoothEmbedding_circleDescent i)
    (pairwise_disjoint_graph hG hg) (crossesLower_circleDescent (isCircleSystem_graph hG hg) ht)

/-- **Along a segment of graphs** that cross the glued lower circles the generic modules do not
change. -/
theorem hasGenericModule_iff_of_graphs (hG : IsBandFamily K G) (hK : fixedSide L H ⊆ K)
    (hf : IsStripFunction f) (hg : IsStripFunction g)
    (ht : ∀ t ∈ Icc (0 : ℝ) 1, IsTransverse (lowerCurve L H) fun i u => G i (u, segment f g t i u))
    (h : IsRightSystem L H c) (hx : CrossesLower L H c) (h' : IsRightSystem L H c')
    (hx' : CrossesLower L H c') (hc : ∀ i, range (c i) = range fun u => G i (u, f i u))
    (hc' : ∀ i, range (c' i) = range fun u => G i (u, g i u)) :
    HasGenericModule M₀ (rightDiagram h hx) ↔ HasGenericModule M₀ (rightDiagram h' hx') := by
  set X : ℝ → Fin H.genus → Circle → GluedSurface L H := fun t i =>
    Manifold.circleDescent fun u => G i (u, segment f g t i u) with hX
  have hsys : ∀ t ∈ Icc (0 : ℝ) 1, IsCircleSystem K fun i u => G i (u, segment f g t i u) :=
    fun t ht => isCircleSystem_graph hG (hf.segment hg ht)
  have hXr : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, range (X t i) = range fun u => G i (u, segment f g t i u) :=
    fun t ht i => Manifold.range_circleDescent ((hsys t ht).periodic i)
  have hXs : ∀ t ∈ Icc (0 : ℝ) 1, IsRightSystem L H (X t) := fun t ht =>
    h.graph hG hK hf (hf.segment hg ht) hc
  have hXx : ∀ t ∈ Icc (0 : ℝ) 1, CrossesLower L H (X t) := fun t h =>
    crossesLower_circleDescent (hsys t h) (ht t h)
  -- nearby graphs are small translates
  have key : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] s,
      ∀ ht : t ∈ Icc (0 : ℝ) 1, HasGenericModule M₀ (rightDiagram (hXs s hs) (hXx s hs)) ↔
        HasGenericModule M₀ (rightDiagram (hXs t ht) (hXx t ht)) := by
    intro s hs
    have hfs := hf.segment hg hs
    have hpos : ∀ i u, 0 < (1 - segment f g s i u ^ 2) / 2 := fun i u => by
      have := (sq_lt_one_iff_abs_lt_one _).2 (hfs.abs_lt i u)
      linarith
    have h1 := (hXs s hs).eventually_nonempty_diagramEquiv (hXx s hs) (hfs.isBandFamily hG) hK
      (fun i => by simpa using hXr s hs i)
      (w := fun i u => (g i u - f i u) / ((1 - segment f g s i u ^ 2) / 2))
      (fun i => ((hg.contDiff i).sub (hf.contDiff i)).div
        ((contDiff_const.sub ((hfs.contDiff i).pow 2)).div_const 2) fun u => (hpos i u).ne')
      fun i u => by simp only [hf.periodic i u, hg.periodic i u, hfs.periodic i u]
    have h2 : Tendsto (fun t : ℝ => t - s) (𝓝[Icc (0 : ℝ) 1] s) (𝓝 0) := by
      refine ((continuous_id.sub continuous_const).tendsto' s 0 (sub_self s)).mono_left
        nhdsWithin_le_nhds
    filter_upwards [h2.eventually h1] with t ht ht'
    obtain ⟨e⟩ := ht _ (hXs t ht') (hXx t ht') fun i => by
      rw [hXr t ht' i]
      refine congrArg range (funext fun u => ?_)
      show G i (u, _) = G i (u, _ + _ * ((t - s) * (_ / _)))
      rw [mul_left_comm, mul_div_cancel₀ _ (hpos i u).ne']
      simp only [segment]
      congr 2
      ring
    exact hasGenericModule_iff_of_diagramEquiv e
  have h01 := isPreconnected_Icc.induction₂ (fun s t => ∀ (hs : s ∈ Icc (0 : ℝ) 1)
      (ht : t ∈ Icc (0 : ℝ) 1), HasGenericModule M₀ (rightDiagram (hXs s hs) (hXx s hs)) ↔
        HasGenericModule M₀ (rightDiagram (hXs t ht) (hXx t ht)))
    (fun s hs => (key s hs).mono fun t ht _ => ht)
    (fun r s t _ hs _ h h' hr ht => (h hr hs).trans (h' hs ht))
    (fun s t hs ht h _ _ => (h hs ht).symm) (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one) (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  refine ((h.hasGenericModule_iff_of_range hx _ _ ?_).trans h01).trans
    (IsRightSystem.hasGenericModule_iff_of_range _ _ h' hx' ?_)
  · exact congrArg range (funext fun i => by
      rw [comp_apply, comp_apply, hc i, hXr 0 (left_mem_Icc.2 zero_le_one)]
      simp [segment])
  · exact congrArg range (funext fun i => by
      rw [comp_apply, comp_apply, hc' i, hXr 1 (right_mem_Icc.2 zero_le_one)]
      simp [segment])

end FurtherProofs.BorderedGlue

end
