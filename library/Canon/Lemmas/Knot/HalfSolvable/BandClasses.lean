/-
Dual classes of the pushed curves of a band on the levels of a circle map.
-/
import Canon.Lemmas.Duality.Oriented.EndPages
import Canon.Lemmas.GordonLitherland.Branched.EmbeddedLoop
import Canon.Lemmas.Knot.HalfSolvable.BandLinking
import Canon.Lemmas.Knot.HalfSolvable.CurveClass
import Canon.Lemmas.Knot.TubeBoundary

/-!
# The dual classes on the levels

Let the part of space outside a tube of a knot be embedded openly in a closed oriented 3-manifold,
with a map to the circle which takes the pushed curves of a band at height `tan (s/2)` to
`exp (i s)`.  The pushed curves are cycles of the levels, homologous within the bands; every band
has classes with compact support dual to them, which vanish on every cycle and take the entries
of the Seifert matrix, or of its transpose, on chains bounded by the curves outside the band.

## Main results

* `Knot.HalfSolvable.CurveBand.levelChain_mem`,
  `Knot.HalfSolvable.CurveBand.isLevelCylinder_levelChain`.
* `Knot.HalfSolvable.CurveBand.exists_isLevelDual`.
-/

open AlgebraicTopology Set Filter Metric Topology
open scoped Manifold ContDiff Matrix

noncomputable section

namespace Knot.HalfSolvable

/-- The height of the band at a level. -/
def levelHeight (s : ℝ) : ℝ := Real.tan (s / 2)

/-- A level in `(-1, 1)` is a half angle of the tangent. -/
theorem half_mem_Ioo {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    s / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
  ⟨by linarith [hs.1, Real.two_le_pi], by linarith [hs.2, Real.two_le_pi]⟩

/-- The heights increase with the levels. -/
theorem levelHeight_lt {s t : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) (ht : t ∈ Ioo (-1 : ℝ) 1)
    (hst : s < t) : levelHeight s < levelHeight t :=
  Real.tan_lt_tan_of_lt_of_lt_pi_div_two (half_mem_Ioo hs).1 (half_mem_Ioo ht).2 (by linarith)

/-- The heights of the levels are continuous. -/
theorem continuousAt_levelHeight {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    ContinuousAt levelHeight s :=
  (Real.continuousAt_tan.2
    (Real.cos_pos_of_mem_Ioo (half_mem_Ioo hs)).ne').comp (f := fun s : ℝ => s / 2) (by fun_prop)

/-- A compactly supported coboundary of the whole space vanishes on the cycles. -/
theorem linearCombination_eq_zero_of_mem_compactSupportCoboundaries {M : Type}
    [TopologicalSpace M] {u : singularCochain M ℚ 2}
    (hu : u ∈ compactSupportCoboundaries (univ : Set M) 2) {z : singularChain M 2}
    (hz : singularChainBoundary M 2 z = 0) : Finsupp.linearCombination ℤ u z = 0 := by
  obtain ⟨η, -, rfl⟩ := mem_compactSupportCoboundaries_succ.1 hu
  rw [linearCombination_singularCoboundary_eq, hz, map_zero]

namespace CurveBand

variable {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {r : ℕ} {a : Fin r → C(Circle, F)}
  (D : CurveBand k F ν a)

/-- The pushed curve at a level, in the part of space outside the closed tube. -/
def levelCurve (i : Fin r) (s : ℝ) : C(Circle, ↥(D.tube.closedTube)ᶜ) :=
  ⟨fun w => ⟨D.pushed i (levelHeight s) w, D.pushed_notMem_closedTube i _ w⟩, by fun_prop⟩

variable {M : Type} [TopologicalSpace M] (e : C(↥(D.tube.closedTube)ᶜ, M))

/-- The cycle of the pushed curve at a level. -/
def levelChain (s : ℝ) (i : Fin r) : singularChain M 1 := loopChain (e.comp (D.levelCurve i s))

variable {p : C(M, Circle)}
  (hp : ∀ i, ∀ s ∈ Ioo (-1 : ℝ) 1, ∀ w, p (e (D.levelCurve i s w)) = Circle.exp s)

include hp

/-- The cycles lie in their levels. -/
theorem levelChain_mem {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) (i : Fin r) :
    D.levelChain e s i ∈ singularChainsIn M (p ⁻¹' {Circle.exp s}) 1 ∧
      singularChainBoundary M 1 (D.levelChain e s i) = 0 := by
  refine ⟨single_mem_singularChainsIn_of_forall_mem _ (fun t => ?_) 1,
    singularChainBoundary_loopChain _⟩
  show p _ = Circle.exp s
  exact hp i s hs _

/-- The moving pushed curve stays in the band. -/
theorem exists_levelHomotopy {a₀ b₀ : ℝ} (ha : -1 ≤ a₀) (hb : b₀ ≤ 1) {s t : ℝ}
    (hs : s ∈ Ioo a₀ b₀) (ht : t ∈ Ioo a₀ b₀) (i : Fin r) :
    ∃ G : C(unitInterval × Circle, M), (∀ q, G q ∈ levelBand p a₀ b₀) ∧
      (∀ w, G (0, w) = e (D.levelCurve i s w)) ∧ ∀ w, G (1, w) = e (D.levelCurve i t w) := by
  have hmem : ∀ τ : unitInterval, s + (τ : ℝ) * (t - s) ∈ Ioo a₀ b₀ := by
    intro τ
    have := τ.2.1
    have := τ.2.2
    rcases le_total s t with hst | hst
    · constructor <;> nlinarith [hs.1, hs.2, ht.1, ht.2]
    · constructor <;> nlinarith [hs.1, hs.2, ht.1, ht.2]
  have hc : Continuous fun τ : unitInterval => levelHeight (s + (τ : ℝ) * (t - s)) :=
    continuous_iff_continuousAt.2 fun τ =>
      (continuousAt_levelHeight (Ioo_subset_Ioo ha hb (hmem τ))).comp
        (f := fun τ : unitInterval => s + (τ : ℝ) * (t - s)) (by fun_prop)
  refine ⟨⟨fun q => e (D.levelCurve i (s + (q.1 : ℝ) * (t - s)) q.2), ?_⟩, fun q => ?_,
    fun w => ?_, fun w => ?_⟩
  · refine e.continuous.comp (Continuous.subtype_mk (D.band.continuous.comp ?_) _)
    exact ((a i).continuous.comp continuous_snd).prodMk (hc.comp continuous_fst)
  · exact ⟨_, hmem q.1, (hp i _ (Ioo_subset_Ioo ha hb (hmem q.1)) q.2).symm⟩
  · simp
  · simp

/-- The cycles of the levels of a band are homologous in it. -/
theorem isLevelCylinder_levelChain : End.IsLevelCylinder p 1 (D.levelChain e) := by
  intro a₀ b₀ ha hb s hs t ht i
  obtain ⟨G, hG, h₀, h₁⟩ := D.exists_levelHomotopy e hp ha hb hs ht i
  refine ⟨annulusChain G, ?_, ?_⟩
  · exact Submodule.sub_mem _ (single_mem_singularChainsIn_of_forall_mem _ (fun t => hG _) 1)
      (single_mem_singularChainsIn_of_forall_mem _ (fun t => hG _) 1)
  · exact singularChainBoundary_annulusChain G _ _ h₀ h₁

/-- **The dual classes.**  With one sign, every band has classes dual to the cycles
whose values on chains bounded by the cycles outside are the transposed Seifert matrix. -/
theorem exists_isLevelDual [T2Space M] (he : IsOpenEmbedding e)
    (hU : IsPreconnected (D.tube.closedTube)ᶜ) {O : singularChain M 3 → M → Prop}
    (hO : IsOrientation O) (hF : IsSeifertSurface k F)
    {S : Matrix (Fin r) (Fin r) ℤ}
    (hS : IsSeifertMatrix.OfCurves ν (fun i t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) S)
    {μk : singularCochain (EuclideanSpace ℝ (Fin 3)) ℤ 1}
    (hμk : ∀ c : C(Circle, EuclideanSpace ℝ (Fin 3)), ContDiff ℝ 1 (fun t => c (Circle.exp t)) →
      (∀ w, c w ∉ range (k 0)) → Finsupp.linearCombination ℤ μk (loopChain c) =
        curveLinkingNumber (k 0) fun t => c (Circle.exp t))
    (hbound : ∀ c : C(Circle, ↥(D.tube.closedTube)ᶜ),
      Finsupp.linearCombination ℤ μk
          (loopChain ((⟨Subtype.val, continuous_subtype_val⟩ : C(_, EuclideanSpace ℝ (Fin 3))).comp
              c)) = 0 →
        ∃ A : singularChain ↥(D.tube.closedTube)ᶜ 2,
          singularChainBoundary _ 2 A = loopChain c) :
    ∃ c : ℚ, (c = 1 ∨ c = -1) ∧
      End.IsLevelDual (D.levelChain e) O p 1 (Sᵀ.map (Int.castRingHom ℚ)) c := by
  classical
  have hUo : IsOpen (D.tube.closedTube)ᶜ := D.tube.isClosed_closedTube.isOpen_compl
  obtain ⟨c, hc, key⟩ := exists_curveClass hO hUo hU e he
  refine ⟨c, hc, fun a₀ b₀ ha hab hb => ?_⟩
  set B := levelBand p a₀ b₀
  have hB : IsOpen B := isOpen_levelBand p a₀ b₀
  set c₀ := (a₀ + b₀) / 2
  have hc₀ : c₀ ∈ Ioo a₀ b₀ := ⟨by simp only [c₀]; linarith, by simp only [c₀]; linarith⟩
  have hc₀' : c₀ ∈ Ioo (-1 : ℝ) 1 := Ioo_subset_Ioo ha hb hc₀
  set incl : C(↥(D.tube.closedTube)ᶜ, EuclideanSpace ℝ (Fin 3)) :=
      ⟨Subtype.val, continuous_subtype_val⟩
  have hincl : IsOpenEmbedding incl := hUo.isOpenEmbedding_subtypeVal
  set W : Set (EuclideanSpace ℝ (Fin 3)) := incl '' (e ⁻¹' B)
  have hWo : IsOpen W := hincl.isOpenMap _ (hB.preimage e.continuous)
  have hWU : W ⊆ (D.tube.closedTube)ᶜ := by rintro _ ⟨x, -, rfl⟩; exact x.2
  -- curves outside the band miss it
  have hout : ∀ {s}, s ∈ Ioo (-1 : ℝ) 1 → s ∉ Ioo a₀ b₀ → ∀ i w,
      D.pushed i (levelHeight s) w ∉ W := by
    rintro s hs hs' i w ⟨x, hx, hxe⟩
    refine hs' ((exp_mem_image_Ioo_iff (by linarith [Real.two_le_pi]) ha hb
      ⟨hs.1.le, hs.2.le⟩).1 ?_)
    rw [← hp i s hs w, show D.levelCurve i s w = x from Subtype.ext hxe.symm]
    exact hx
  -- every pushed curve bounds outside the tube
  have hA : ∀ i s, ∃ A : singularChain ↥(D.tube.closedTube)ᶜ 2,
      singularChainBoundary _ 2 A = loopChain (D.levelCurve i s) := fun i s => by
    refine hbound _ ((hμk _ (D.contDiff_curve i (levelHeight s)) fun w hw => ?_).trans
      (D.linking_knot hF i (levelHeight s)))
    obtain ⟨t, ht⟩ := hw
    exact D.pushed_notMem_closedTube i (levelHeight s) w
      (mem_iUnion.2 ⟨0, (t, 0), ⟨mem_univ _, mem_closedBall_self zero_le_one⟩,
        (D.tube.core 0 t).trans ht⟩)
  -- a knot near the middle curve in the band
  have hzW : ∀ j t, D.curve j (levelHeight c₀) t ∈ W := fun j t =>
    ⟨D.levelCurve j c₀ (Circle.exp t), ⟨c₀, hc₀, (hp j c₀ hc₀' _).symm⟩, rfl⟩
  have hK : ∀ j : Fin r, ∃ K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      ∀ t, segment ℝ (D.curve j (levelHeight c₀) t) (K 0 t) ⊆ W := fun j =>
    GordonLitherland.exists_link_segment_subset hWo (D.contDiff_curve j _).continuous
      (D.periodic_curve j _) (hzW j)
  choose K hKW using hK
  have hKU : ∀ j t, K j 0 t ∈ (D.tube.closedTube)ᶜ := fun j t =>
    hWU (hKW j t (right_mem_segment ℝ _ _))
  have hd : ∀ j, ∃ d : C(Circle, ↥(D.tube.closedTube)ᶜ),
      ∀ t, d (Circle.exp t) = ⟨K j 0 t, hKU j t⟩ := fun j =>
    exists_circleMap_of_periodic (((K j).contDiff 0).continuous.subtype_mk _)
      fun t => Subtype.ext ((K j).periodic 0 t)
  choose d hd using hd
  have hdval : ∀ j t, (d j (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) = K j 0 t := fun j t =>
      congrArg Subtype.val (hd j t)
  have hseg : ∀ j (q : unitInterval × Circle),
      (1 - (q.1 : ℝ)) • D.pushed j (levelHeight c₀) q.2 + (q.1 : ℝ) •
          (d j q.2 : EuclideanSpace ℝ (Fin 3)) ∈ W := by
    rintro j ⟨τ, w⟩
    obtain ⟨t, rfl⟩ := exists_exp_eq w
    exact hKW j t ⟨1 - τ, τ, sub_nonneg.2 τ.2.2, τ.2.1, by ring, by
      simp only [hdval]; rfl⟩
  let H : Fin r → C(unitInterval × Circle, EuclideanSpace ℝ (Fin 3)) := fun j =>
    ⟨fun q => (1 - (q.1 : ℝ)) • D.pushed j (levelHeight c₀) q.2 + (q.1 : ℝ) •
        (d j q.2 : EuclideanSpace ℝ (Fin 3)),
      by fun_prop⟩
  have hdB : ∀ j w, e (d j w) ∈ B := fun j w => by
    obtain ⟨x, hx, hxe⟩ : (d j w : EuclideanSpace ℝ (Fin 3)) ∈ W := by
      obtain ⟨t, rfl⟩ := exists_exp_eq w
      rw [hdval]
      exact hKW j t (right_mem_segment ℝ _ _)
    rwa [show d j w = x from Subtype.ext hxe.symm]
  have hμ : ∀ j, ∃ μ : singularCochain (EuclideanSpace ℝ (Fin 3)) ℤ 1,
      IsVanishingOn (singularCoboundary ℤ (EuclideanSpace ℝ (Fin 3)) ℤ 1 μ) (range (K j 0))ᶜ ∧
      ∀ a : C(Circle, EuclideanSpace ℝ (Fin 3)), ContDiff ℝ 1 (fun t => a (Circle.exp t)) →
        (∀ w, a w ∉ range (K j 0)) → Finsupp.linearCombination ℤ μ (loopChain a) =
          curveLinkingNumber (K j 0) fun t => a (Circle.exp t) := fun j =>
    exists_linkingCocycle (((K j).contDiff 0).of_le ENat.LEInfty.out) ((K j).periodic 0)
  choose μ hμv hμl using hμ
  choose u hu hupair huval using fun j =>
    key (K j) (d j) (hdval j) (μ j) (hμv j) (hμl j) B hB (hdB j)
  -- the value on a cycle of the band is the value on the knot
  have hval : ∀ j, ∀ s ∈ Ioo a₀ b₀, ∀ x ∈ cocyclesOn B 1,
      Finsupp.linearCombination ℤ x (loopChain (e.comp (d j))) =
        Finsupp.linearCombination ℤ x (D.levelChain e s j) := by
    intro j s hs x hx
    obtain ⟨G, hG, hG₀, hG₁⟩ := D.exists_levelHomotopy e hp ha hb hs hc₀ j
    let H' : C(unitInterval × Circle, M) :=
      e.comp ⟨fun q => ⟨H j q, hWU (hseg j q)⟩, (H j).continuous.subtype_mk _⟩
    have hH' : ∀ q, H' q ∈ B := fun q => by
      obtain ⟨y, hy, hye⟩ := hseg j q
      show e ⟨H j q, _⟩ ∈ B
      rw [show (⟨H j q, hWU (hseg j q)⟩ : ↥(D.tube.closedTube)ᶜ) = y from Subtype.ext hye.symm]
      exact hy
    rw [levelChain, linearCombination_loopChain_eq_rat hx G hG (e.comp (D.levelCurve j s))
      (e.comp (D.levelCurve j c₀)) hG₀ hG₁]
    refine (linearCombination_loopChain_eq_rat hx H' hH' _ _ (fun w => congrArg e
      (Subtype.ext ?_)) (fun w => congrArg e (Subtype.ext ?_))).symm
    · simp [H, levelCurve]
    · simp [H]
  refine ⟨u, hu, fun j s hs x hx => by rw [hupair j x hx, hval j s hs x hx], fun j z hz => ?_,
    fun s hs i => ?_, fun s hs i => ?_⟩
  · -- the class vanishes on every cycle
    refine linearCombination_eq_zero_of_mem_compactSupportCoboundaries
      (Oriented.mem_compactSupportCoboundaries_of_forall_cupPairing hO (by norm_num) isOpen_univ
        (show 1 + 2 = 3 from rfl) (compactSupportCocycles_mono (subset_univ B) 2 (hu j))
        fun x hx => ?_) hz
    rw [← Oriented.cupPairing_eq_of_subset hO rfl hB isOpen_univ (subset_univ B) hx (hu j),
      hupair j x (cocyclesOn_anti (subset_univ B) 1 hx),
      hval j c₀ hc₀ x (cocyclesOn_anti (subset_univ B) 1 hx)]
    obtain ⟨A, hA⟩ := hA j c₀
    have h := linearCombination_singularCoboundary_eq (R := ℚ) 1 x (singularChainPush 2 e A)
    rw [singularChainBoundary_singularChainPush, hA, singularChainPush, singularChainPush,
      lmapDomain_loopChain, ← singularChainPush,
      (mem_cocyclesOn.1 hx).linearCombination_eq_zero
        ((mem_singularChainsIn_iff _).2 fun σ _ t => mem_univ _)] at h
    rw [levelChain, ← h, mul_zero]
  all_goals
    obtain ⟨A, hA⟩ := hA i s
    have hsI : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1, hc₀.1, hc₀.2],
      by linarith [hs.2, hc₀.1, hc₀.2]⟩
    have hs' : s ∉ Ioo a₀ b₀ := fun h => by linarith [h.1, h.2, hs.1, hs.2]
    refine ⟨singularChainPush 2 e A, ?_, fun j => ?_⟩
    · rw [singularChainBoundary_singularChainPush, hA, singularChainPush, lmapDomain_loopChain]
      rfl
    have hmiss : ∀ w, D.pushed i (levelHeight s) w ∉ range (K j 0) := by
      rintro w ⟨t, ht⟩
      exact hout hsI hs' i w (ht ▸ hKW j t (right_mem_segment ℝ _ _))
    rw [huval j A ?_, hA]
    swap
    · rw [hA]
      refine single_mem_singularChainsIn_of_forall_mem _ (fun t => ?_) 1
      rintro ⟨w, hw⟩
      obtain ⟨v, rfl⟩ := exists_exp_eq w
      exact hmiss (Circle.loopSimplex t)
        ⟨v, by rw [← hdval j v, hw]; rfl⟩
    rw [singularChainPush, lmapDomain_loopChain,
      hμl j (incl.comp (D.levelCurve i s)) (D.contDiff_curve i _) hmiss]
    show ((curveLinkingNumber (K j 0) (D.curve i (levelHeight s)) : ℤ) : ℚ) = _
    rw [curveLinkingNumber_symm (((K j).contDiff 0).of_le ENat.LEInfty.out)
        (D.contDiff_curve i _) fun u v h => hmiss (Circle.exp v) ⟨u, h⟩,
      ← curveLinkingNumber_eq_of_homotopy (D.contDiff_curve i _) (D.periodic_curve i _)
        (D.contDiff_curve j (levelHeight c₀)) (((K j).contDiff 0).of_le ENat.LEInfty.out) (H j)
        (fun q hq => by
          rw [D.range_curve] at hq
          obtain ⟨w, hw⟩ := hq
          exact hout hsI hs' i w (hw ▸ hseg j q))
        (fun t => by simp [H, curve]) (fun t => by simp [H, hdval])]
  · rw [D.linking_of_gt hS i j (levelHeight_lt hc₀' hsI (by linarith [hs.1, hc₀.2]))]
    simp
  · rw [D.linking_of_lt hS i j (levelHeight_lt hsI hc₀' (by linarith [hs.2, hc₀.1]))]
    simp

end CurveBand

end Knot.HalfSolvable
