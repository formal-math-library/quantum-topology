/-
A knot concordant to a topologically slice knot is topologically slice.
-/
import Canon.Lemmas.TopologicalTheories.CG.SolutionDisc.SliceFilling
import Canon.Lemmas.Knot.TopologicallySlice.SmoothConcordance
import Canon.Lemmas.TopManifold.SliceDiscHalf
import Canon.TopManifold.SliceKnot

/-!
# Concordance preserves topological sliceness

A knot of the 3-sphere that is topologically concordant to a topologically slice knot is
topologically slice: the disc in the ball of half the radius is continued by the annulus in the
shell around it.  Smooth concordances are locally flat, so the same holds for them.

Route: off the common sphere of the ball and the shell the charts of the disc and of the annulus are
used; there the disc has a chart with the values of a chart of the annulus
(`TopManifold.exists_chart_of_face`), and the two glue (`FarTopology.CG.hasFlatChartAt_seam`).

## Main results

* `Knot.TopologicallyConcordant.symm`: topological concordance is symmetric.
* `Knot.TopologicallyConcordant.isTopologicallySliceKnot`: a knot topologically concordant to a
  topologically slice knot is topologically slice.
* `Knot.Concordant.isTopologicallySliceKnot`: so is a knot smoothly concordant to such a knot.
-/

open Set Metric Topology Function TopManifold FarTopology.CG
open Knot.CappedTube (Sphere₃)
open scoped Manifold ContDiff unitInterval NNReal

noncomputable section

namespace Knot

namespace ConcordanceDisc

/-- The closed unit ball of `ℝ⁴`. -/
abbrev Ball₄ : Type := closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- An embedding has an inverse chart on every open set inside its range. -/
theorem exists_inverseChart {A X : Type*} [TopologicalSpace A] [TopologicalSpace X] [Nonempty A]
    {f : A → X} (hf : IsEmbedding f) {U : Set X} (hU : IsOpen U) (hUf : U ⊆ range f) :
    ∃ e : OpenPartialHomeomorph X A, e.source = U ∧ ∀ x ∈ U, f (e x) = x := by
  have hinv : ∀ x ∈ U, f (invFun f x) = x := fun x hx => invFun_eq (hUf hx)
  refine ⟨{ toFun := invFun f
            invFun := f
            source := U
            target := f ⁻¹' U
            map_source' := fun x hx => by rwa [mem_preimage, hinv x hx]
            map_target' := fun _ ha => ha
            left_inv' := hinv
            right_inv' := fun a _ => leftInverse_invFun hf.injective a
            open_source := hU
            open_target := hU.preimage hf.continuous
            continuousOn_toFun := hf.isInducing.continuousOn_iff.2 (continuousOn_id.congr hinv)
            continuousOn_invFun := hf.continuous.continuousOn }, rfl, hinv⟩

/-- The ball shrunk to half its radius. -/
def halfBall (x : Ball₄) : Ball₄ :=
  ⟨(1 / 2 : ℝ) • x.1, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [mem_closedBall_zero_iff.1 x.2]⟩

/-- The cylinder over the sphere as the shell around the ball of half the radius. -/
def shellMap (q : Sphere₃ × I) : Ball₄ :=
  ⟨((1 + q.2) / 2 : ℝ) • q.1.1, by
    rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere,
      Real.norm_of_nonneg (by linarith [q.2.2.1])]
    linarith [q.2.2.2]⟩

theorem norm_halfBall (x : Ball₄) : ‖(halfBall x).1‖ = ‖x.1‖ / 2 := by
  rw [halfBall, norm_smul, Real.norm_of_nonneg (by norm_num)]
  ring

theorem norm_shellMap (q : Sphere₃ × I) : ‖(shellMap q).1‖ = (1 + q.2) / 2 := by
  rw [shellMap, norm_smul, norm_eq_of_mem_sphere, mul_one,
    Real.norm_of_nonneg (by linarith [q.2.2.1])]

theorem isClosedEmbedding_halfBall : IsClosedEmbedding halfBall := by
  have : CompactSpace Ball₄ := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  refine Continuous.isClosedEmbedding (Continuous.subtype_mk (by fun_prop) _) fun x y h => ?_
  exact Subtype.ext (smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0)
    (congrArg Subtype.val h))

theorem isClosedEmbedding_shellMap : IsClosedEmbedding shellMap := by
  refine Continuous.isClosedEmbedding (Continuous.subtype_mk (by fun_prop) _) fun p q h => ?_
  have h2 : (p.2 : ℝ) = q.2 := by
    have := congrArg (fun x : Ball₄ => ‖x.1‖) h
    simp only [norm_shellMap] at this
    linarith
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext h2)
  have h1 : ((1 + p.2) / 2 : ℝ) • p.1.1 = ((1 + q.2) / 2 : ℝ) • q.1.1 := congrArg Subtype.val h
  rw [← h2] at h1
  exact smul_right_injective _ (by linarith [p.2.2.1] : (0 : ℝ) < (1 + p.2) / 2).ne' h1

/-- The ball of half the radius and the shell around it meet in their common sphere. -/
theorem halfBall_eq_shellMap_iff {x : Ball₄} {q : Sphere₃ × I} :
    halfBall x = shellMap q ↔ q.2 = 0 ∧ x = ballInclusion q.1 := by
  constructor
  · intro h
    have hn := congrArg (fun x : Ball₄ => ‖x.1‖) h
    simp only [norm_halfBall, norm_shellMap] at hn
    have h0 : (q.2 : ℝ) = 0 :=
      le_antisymm (by linarith [mem_closedBall_zero_iff.1 x.2]) q.2.2.1
    refine ⟨Subtype.ext h0, Subtype.ext ?_⟩
    have h1 : (1 / 2 : ℝ) • x.1 = ((1 + q.2) / 2 : ℝ) • q.1.1 := congrArg Subtype.val h
    rw [h0, add_zero] at h1
    exact smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0) h1
  · rintro ⟨h, rfl⟩
    refine Subtype.ext ?_
    show (1 / 2 : ℝ) • q.1.1 = ((1 + q.2) / 2 : ℝ) • q.1.1
    rw [h, Icc.coe_zero, add_zero]

theorem mem_range_halfBall {y : Ball₄} (hy : ‖y.1‖ ≤ 1 / 2) : y ∈ range halfBall := by
  refine ⟨⟨(2 : ℝ) • y.1, ?_⟩, Subtype.ext ?_⟩
  · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg zero_le_two]
    linarith
  · show (1 / 2 : ℝ) • (2 : ℝ) • y.1 = y.1
    rw [smul_smul]
    norm_num

theorem mem_range_shellMap {y : Ball₄} (hy : 1 / 2 ≤ ‖y.1‖) : y ∈ range shellMap := by
  have h0 : 0 < ‖y.1‖ := by linarith
  refine ⟨(⟨‖y.1‖⁻¹ • y.1, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']⟩,
    ⟨2 * ‖y.1‖ - 1, by linarith, by linarith [mem_closedBall_zero_iff.1 y.2]⟩), Subtype.ext ?_⟩
  show ((1 + (2 * ‖y.1‖ - 1)) / 2 : ℝ) • ‖y.1‖⁻¹ • y.1 = y.1
  rw [show (1 + (2 * ‖y.1‖ - 1)) / 2 = ‖y.1‖ by ring, smul_inv_smul₀ h0.ne']

variable {D E : Set Ball₄} {S : Type*} [TopologicalSpace S] {c : S → Sphere₃ × I}

/-- **The seam.**  A disc in the ball of half the radius and an annulus in the shell around it with
the same trace on their common sphere make a flat surface there. -/
theorem hasFlatChartAt_seam_ball (hD : ∀ y, ballInclusion y ∈ D → HasBoundaryChartAt 4 2 D
      (ballInclusion y)) (hc : IsLocallyFlatEmbedding {q : Sphere₃ × I | q.2 = 0 ∨ q.2 = 1} c)
    (hlE : ∀ x, halfBall x ∈ E ↔ x ∈ D) (hrE : ∀ q, shellMap q ∈ E ↔ q ∈ range c) {y : Sphere₃}
    (hy : (y, 0) ∈ range c) : HasFlatChartAt 4 2 E (shellMap (y, 0)) := by
  have hlr : ∀ y : Sphere₃, halfBall (ballInclusion y) = shellMap (y, 0) := fun y =>
    halfBall_eq_shellMap_iff.2 ⟨rfl, rfl⟩
  have hDc : ∀ y : Sphere₃, ballInclusion y ∈ D ↔ (y, 0) ∈ range c := fun y => by
    rw [← hlE, hlr, hrE]
  have hlow : IsOpen {q : Sphere₃ × I | (q.2 : ℝ) < 1} := isOpen_lt (by fun_prop) continuous_const
  obtain ⟨Φ, hyΦ, hΦ1, hΦD, hΦB⟩ := exists_splitChart_of_isLocallyFlatEmbedding hc hy
    (Or.inl rfl) hlow (by simp)
  have hface : ∀ q ∈ Φ.source, (Φ q).1 = 0 ↔ q.2 = 0 := fun q hq => by
    rw [← hΦB q hq]
    exact ⟨fun h => h.resolve_right fun h1 => (show (q.2 : ℝ) < 1 from hΦ1 hq).ne
      (congrArg Subtype.val h1), Or.inl⟩
  -- the chart of the sphere, and a chart of the disc with these values
  have : Nonempty Sphere₃ := ⟨y⟩
  obtain ⟨χ, hχs, hχ⟩ := exists_faceChart (g := fun y : Sphere₃ => (y, (0 : I)))
    (isEmbedding_prodMkLeft 0) Φ fun q hq => (hface q hq).trans
      ⟨fun h => ⟨q.1, Prod.ext rfl h.symm⟩, by rintro ⟨y, rfl⟩; rfl⟩
  obtain ⟨e, hye, heD, heB, -⟩ := exists_chart_of_face (hD y ((hDc y).2 hy)) χ
    (by rw [hχs]; exact hyΦ) fun s hs => by
      rw [hχs] at hs
      exact (hDc s).trans ((hΦD _ hs).trans (by rw [hχ s hs]))
  obtain ⟨Ψ, hΨ, hyΨ, -, hΨD, hΨB⟩ := StackedConcordance.exists_splitChart_onto
    (B := {x : Ball₄ | ‖x.1‖ = 1}) e hye ((hDc y).2 hy) (norm_eq_of_mem_sphere y) heD
    fun x hx => (heB x hx).symm
  have hΨs : ∀ u, (Ψ (0, u)).1 ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun u =>
    mem_sphere_zero_iff_norm.2 ((hΨB _).2 rfl)
  let g : (Fin 3 → ℝ) → Sphere₃ × I := fun u => (⟨(Ψ (0, u)).1, hΨs u⟩, 0)
  have hseam : ∀ u, halfBall (Ψ (0, u)) = shellMap (g u) := fun u => hlr ⟨_, hΨs u⟩
  have hg : IsEmbedding g := by
    refine IsEmbedding.of_comp (by fun_prop) isClosedEmbedding_shellMap.continuous ?_
    rw [show shellMap ∘ g = halfBall ∘ Ψ ∘ fun u => (0, u) from (funext hseam).symm]
    exact isClosedEmbedding_halfBall.isEmbedding.comp
      (hΨ.isEmbedding.comp (isEmbedding_prodMkRight 0))
  obtain ⟨⟨s, u₀⟩, hu₀⟩ := hyΨ
  obtain rfl : s = 0 := (hΨB (s, u₀)).1 (by rw [hu₀]; exact norm_eq_of_mem_sphere y)
  have hgu : g u₀ = (y, 0) :=
    Prod.ext (Subtype.ext (show (Ψ (0, u₀)).1 = y.1 from congrArg Subtype.val hu₀)) rfl
  have hO : IsOpen ((fun q : Sphere₃ × I => ballInclusion q.1) ⁻¹' range Ψ) :=
    hΨ.isOpen_range.preimage ((continuous_inclusion sphere_subset_closedBall).comp continuous_fst)
  rw [← hgu]
  refine hasFlatChartAt_seam isClosedEmbedding_halfBall isClosedEmbedding_shellMap ?_ hΨ hg hseam
    ?_ (Φ.restrOpen _ hO) ?_ ?_ ?_ (hgu ▸ ⟨hyΦ, ⟨_, hu₀⟩⟩)
  · exact eq_univ_of_forall fun y => (le_total ‖y.1‖ (1 / 2)).imp mem_range_halfBall
      mem_range_shellMap
  · rintro p ⟨q, hq⟩
    obtain ⟨-, h⟩ := halfBall_eq_shellMap_iff.1 hq.symm
    exact (hΨB p).1 (by rw [h]; exact norm_eq_of_mem_sphere q.1)
  · rintro q ⟨hq, ⟨⟨s, u⟩, hu⟩⟩
    refine (hface q hq).trans ⟨fun h => ?_, by rintro ⟨u, rfl⟩; rfl⟩
    obtain rfl : s = 0 := (hΨB (s, u)).1 (by rw [hu]; exact norm_eq_of_mem_sphere q.1)
    exact ⟨u, Prod.ext (Subtype.ext (show (Ψ (0, u)).1 = q.1.1 from congrArg Subtype.val hu))
      h.symm⟩
  · intro p
    rw [hlE, hΨD, ← hseam, hlE, hΨD]
  · intro q hq
    rw [hrE]
    exact hΦD q hq.1

end ConcordanceDisc

/-- **Topological concordance is symmetric.** -/
theorem TopologicallyConcordant.symm {m : ℕ} {K L : Fin m × Circle → Sphere₃}
    (h : TopologicallyConcordant K L) : TopologicallyConcordant L K := by
  obtain ⟨c, hc0, hc1, hcend, hc⟩ := h
  let ρ : Sphere₃ × I ≃ₜ Sphere₃ × I := (Homeomorph.refl _).prodCongr unitInterval.symmHomeomorph
  let τ : Fin m × Circle × I ≃ₜ Fin m × Circle × I :=
    (Homeomorph.refl _).prodCongr ((Homeomorph.refl _).prodCongr unitInterval.symmHomeomorph)
  have hρ : ∀ q, ρ (ρ q) = q := fun q => Prod.ext rfl (unitInterval.symm_symm q.2)
  have hends : ∀ q : Sphere₃ × I, q.2 = 0 ∨ q.2 = 1 ↔ (ρ q).2 = 0 ∨ (ρ q).2 = 1 := fun q => by
    show _ ↔ unitInterval.symm q.2 = 0 ∨ unitInterval.symm q.2 = 1
    rw [unitInterval.symm_eq_zero, unitInterval.symm_eq_one, or_comm]
  have hr : ∀ q, q ∈ range (ρ ∘ c ∘ τ) ↔ ρ q ∈ range c := by
    intro q
    rw [← comp_assoc, τ.surjective.range_comp]
    exact ⟨fun ⟨p, hp⟩ => ⟨p, by rw [← hp, comp_apply, hρ]⟩,
      fun ⟨p, hp⟩ => ⟨p, by rw [comp_apply, hp, hρ]⟩⟩
  have key := fun q (hq : q ∈ range (ρ ∘ c ∘ τ)) => StackedConcordance.exists_charts_of_chart hc
    ρ.toOpenPartialHomeomorph (fun y _ => hr y) (fun y _ => hends y) (mem_univ q) hq
  refine ⟨ρ ∘ c ∘ τ, fun i z => ?_, fun i z => ?_, fun p hp => ?_,
    StackedConcordance.isLocallyFlatEmbedding_of_charts
      (ρ.isEmbedding.comp (hc.1.comp τ.isEmbedding)) (fun q hq => (key q hq).1)
        fun q hq => (key q hq).2⟩
  · show ρ (c (i, z, unitInterval.symm 0)) = _
    rw [unitInterval.symm_zero, hc1]
    exact Prod.ext rfl unitInterval.symm_one
  · show ρ (c (i, z, unitInterval.symm 1)) = _
    rw [unitInterval.symm_one, hc0]
    exact Prod.ext rfl unitInterval.symm_zero
  · have h : unitInterval.symm p.2.2 = 0 ∨ unitInterval.symm p.2.2 = 1 :=
      hcend (τ p) ((hends _).2 hp)
    rwa [unitInterval.symm_eq_zero, unitInterval.symm_eq_one, or_comm] at h

open ConcordanceDisc in
/-- **Concordance preserves topological sliceness.** -/
theorem TopologicallyConcordant.isTopologicallySliceKnot_range {j k : Fin 1 × Circle → Sphere₃}
    (h : TopologicallyConcordant j k) (hj : IsTopologicallySliceKnot (range j)) :
    IsTopologicallySliceKnot (range k) := by
  obtain ⟨c, hc0, hc1, hcend, hc⟩ := h
  have hset : ∀ K : Set Sphere₃, ({p | ∃ q ∈ K, (q : EuclideanSpace ℝ (Fin 4)) = p} : Set Ball₄) =
      ballInclusion '' K := fun K => by
    ext p
    exact exists_congr fun q => and_congr_right fun _ => ⟨fun e => Subtype.ext e,
      fun e => congrArg Subtype.val e⟩
  obtain ⟨D, hDp, h₀, hh₀⟩ := hj
  rw [hset] at hh₀
  have hD : IsSliceDisc D (ballInclusion '' range j) := ⟨hDp, h₀, hh₀⟩
  have hi : Injective (ballInclusion : Sphere₃ → Ball₄) := inclusion_injective _
  -- the traces on the common sphere
  have hDj : ∀ x : Ball₄, x ∈ D → (‖x.1‖ = 1 ↔ x ∈ ballInclusion '' range j) := fun x hx => by
    rw [hD.boundary_eq_inter_boundary, boundary_closedBall]
    exact ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩
  have hbot : ∀ y, (y, (0 : I)) ∈ range c ↔ y ∈ range j := by
    intro y
    constructor
    · rintro ⟨⟨i, z, t⟩, h⟩
      have h2 : (c (i, z, t)).2 = 0 := congrArg Prod.snd h
      rcases hcend _ (Or.inl h2) with ht | ht
      · obtain rfl : t = 0 := ht
        exact ⟨(i, z), congrArg Prod.fst ((hc0 i z).symm.trans h)⟩
      · obtain rfl : t = 1 := ht
        exact absurd ((congrArg Prod.snd (hc1 i z)).symm.trans h2) one_ne_zero
    · rintro ⟨⟨i, z⟩, rfl⟩
      exact ⟨(i, z, 0), hc0 i z⟩
  have hDc : ∀ y : Sphere₃, ballInclusion y ∈ D ↔ (y, (0 : I)) ∈ range c := fun y => by
    rw [hbot]
    refine ⟨fun h => ?_, fun h => hD.subset ⟨y, h, rfl⟩⟩
    obtain ⟨y', hy', he⟩ := (hDj _ h).1 (norm_eq_of_mem_sphere y)
    rwa [← hi he]
  set E : Set Ball₄ := halfBall '' D ∪ shellMap '' range c with hE
  have hlE : ∀ x, halfBall x ∈ E ↔ x ∈ D := fun x => by
    refine ⟨?_, fun h => Or.inl ⟨x, h, rfl⟩⟩
    rintro (⟨y, hy, h⟩ | ⟨q, hq, h⟩)
    · exact isClosedEmbedding_halfBall.injective h ▸ hy
    · obtain ⟨h0, rfl⟩ := halfBall_eq_shellMap_iff.1 h.symm
      exact (hDc _).2 (by rwa [← h0])
  have hrE : ∀ q, shellMap q ∈ E ↔ q ∈ range c := fun q => by
    refine ⟨?_, fun h => Or.inr ⟨q, h, rfl⟩⟩
    rintro (⟨y, hy, h⟩ | ⟨w, hw, h⟩)
    · obtain ⟨h0, rfl⟩ := halfBall_eq_shellMap_iff.1 h
      exact (show q = (q.1, 0) from Prod.ext rfl h0) ▸ (hDc _).1 hy
    · exact isClosedEmbedding_shellMap.injective h ▸ hw
  have hsub : IsProperSubmanifold 4 2 E := by
    refine ⟨by norm_num, (isClosedEmbedding_halfBall.isClosedMap _ hDp.2.1).union
      (isClosedEmbedding_shellMap.isClosedMap _ (isCompact_range hc.1.continuous).isClosed), ?_⟩
    have houter : ∀ q ∈ range c, q.2 ≠ 0 →
        HasFlatChartAt 4 2 E (shellMap q) ∨ HasBoundaryChartAt 4 2 E (shellMap q) := by
      intro q hq hq0
      have : Nonempty (Sphere₃ × I) := ⟨q⟩
      have hq0' : 0 < (q.2 : ℝ) := unitInterval.pos_iff_ne_zero.2 hq0
      obtain ⟨e, hes, he⟩ := exists_inverseChart isClosedEmbedding_shellMap.isEmbedding
        (U := {y : Ball₄ | 1 / 2 < ‖y.1‖}) (isOpen_lt continuous_const (by fun_prop))
        fun y hy => mem_range_shellMap (le_of_lt hy)
      have hqs : shellMap q ∈ e.source := by
        rw [hes, mem_ofPred_eq, norm_shellMap]
        linarith
      obtain ⟨h₁, h₂⟩ := StackedConcordance.exists_charts_of_chart hc e (D := E)
        (B := {y : Ball₄ | ‖y.1‖ = 1}) (fun y hy => by rw [← hrE, he y (hes ▸ hy)])
        (fun y hy => by
          have hy' : 1 / 2 < ‖y.1‖ := by rwa [hes] at hy
          have hn := norm_shellMap (e y)
          rw [he y hy'] at hn
          show ‖y.1‖ = 1 ↔ (e y).2 = 0 ∨ (e y).2 = 1
          constructor
          · exact fun h => Or.inr (Subtype.ext (by rw [Icc.coe_one]; linarith))
          · rintro (h | h) <;> rw [h] at hn
            · rw [Icc.coe_zero] at hn
              linarith
            · rw [Icc.coe_one] at hn
              linarith) hqs ((hrE q).2 hq)
      by_cases hB : shellMap q ∈ {y : Ball₄ | ‖y.1‖ = 1}
      · obtain ⟨Φ, hΦ, hΦD, hΦB⟩ := h₂ hB
        exact Or.inr (hasBoundaryChartAt_of_splitChart Φ hΦ ((hΦB _ hΦ).1 hB) hΦD)
      · exact Or.inl (h₁ hB)
    have hseam : ∀ y : Sphere₃, (y, (0 : I)) ∈ range c → HasFlatChartAt 4 2 E (shellMap (y, 0)) :=
      fun y hy => hasFlatChartAt_seam_ball (fun y hy => (hD.mem_boundary_iff_hasBoundaryChartAt
        hy).1 ((hDj _ hy).1 (norm_eq_of_mem_sphere y))) hc hlE hrE hy
    rintro _ (⟨x, hx, rfl⟩ | ⟨q, hq, rfl⟩)
    · by_cases hx1 : ‖x.1‖ = 1
      · obtain ⟨y, hy, rfl⟩ := (hDj x hx).1 hx1
        rw [show halfBall (ballInclusion y) = shellMap (y, 0) from
          halfBall_eq_shellMap_iff.2 ⟨rfl, rfl⟩]
        exact Or.inl (hseam y ((hbot y).2 hy))
      · obtain ⟨Φ, hxΦ, hΦ⟩ := (hD.notMem_boundary_iff_hasFlatChartAt hx).1
          fun h => hx1 ((hDj x hx).2 h)
        have : Nonempty Ball₄ := ⟨x⟩
        obtain ⟨e, hes, he⟩ := exists_inverseChart isClosedEmbedding_halfBall.isEmbedding
          (U := {y : Ball₄ | ‖y.1‖ < 1 / 2}) (isOpen_lt (by fun_prop) continuous_const)
          fun y hy => mem_range_halfBall (le_of_lt hy)
        have hxs : halfBall x ∈ e.source := by
          rw [hes, mem_ofPred_eq, norm_halfBall]
          linarith [lt_of_le_of_ne (mem_closedBall_zero_iff.1 x.2) hx1]
        have hex : e (halfBall x) = x :=
          isClosedEmbedding_halfBall.injective (he _ (hes ▸ hxs))
        refine Or.inl ⟨e.trans Φ, ⟨hxs, show e (halfBall x) ∈ Φ.source by rwa [hex]⟩,
          image_source_inter_eq_of_mem_iff _ _ _ fun y hy => ?_⟩
        have hys : y ∈ e.source := hy.1
        have hyΦ : e y ∈ Φ.source := hy.2
        rw [← he y (hes ▸ hys), hlE, mem_iff_of_image_source_inter_eq Φ hΦ hyΦ, he y (hes ▸ hys)]
        rfl
    · by_cases hq0 : q.2 = 0
      · obtain ⟨y, t⟩ := q
        obtain rfl : t = 0 := hq0
        exact Or.inl (hseam y hq)
      · exact houter q hq hq0
  -- the disc
  have hjc : ∀ z, j (0, z) = (c (0, z, 0)).1 := fun z => (congrArg Prod.fst (hc0 0 z)).symm
  have hJ : IsClosedEmbedding fun z : Circle => (ballInclusion (j (0, z)) : Ball₄) := by
    refine Continuous.isClosedEmbedding ((continuous_inclusion sphere_subset_closedBall).comp ?_)
      fun z w h => ?_
    · simp only [hjc]
      exact continuous_fst.comp (hc.1.continuous.comp (by fun_prop))
    · have := hc.1.injective ((hc0 0 z).trans ((congrArg (·, (0 : I)) (hi h)).trans (hc0 0 w).symm))
      exact (Prod.ext_iff.1 (Prod.ext_iff.1 this).2).1
  have hJr : range (fun z : Circle => (ballInclusion (j (0, z)) : Ball₄)) =
      ballInclusion '' range j := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨_, ⟨_, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨⟨i, z⟩, rfl⟩, rfl⟩
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact ⟨z, rfl⟩
  set P := Complex.closedBallHomeomorphEuclidean.trans h₀
  have hP : ∀ p,
      ((P p : D) : Ball₄) ∈ range (fun z : Circle => (ballInclusion (j (0, z)) : Ball₄)) ↔
      ‖(p : ℂ)‖ = 1 := fun p => by
    rw [hJr, ← hh₀, ← Complex.norm_closedBallHomeomorphEuclidean]
    constructor
    · rintro ⟨q, hq, hqp⟩
      have h : q = Complex.closedBallHomeomorphEuclidean p := h₀.injective (Subtype.ext hqp)
      exact h ▸ hq
    · exact fun h => ⟨_, h, rfl⟩
  let ι : Circle → closedBall (0 : ℂ) 1 := fun u =>
    ⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩
  have hι : ∀ u,
      ((P (ι u) : D) : Ball₄) ∈ range (fun z : Circle => (ballInclusion (j (0, z)) : Ball₄)) :=
    fun u => (hP _).2 (Circle.norm_coe u)
  let θ : Circle → Circle := fun u => hJ.isEmbedding.toHomeomorph.symm ⟨_, hι u⟩
  have hθ : ∀ u, (ballInclusion (j (0, θ u)) : Ball₄) = P (ι u) := fun u =>
    congrArg Subtype.val (hJ.isEmbedding.toHomeomorph.apply_symm_apply ⟨_, hι u⟩)
  have hθc : Continuous θ := hJ.isEmbedding.toHomeomorph.symm.continuous.comp
    ((continuous_subtype_val.comp (P.continuous.comp
      ((by fun_prop : Continuous fun u : Circle => (u : ℂ)).subtype_mk _))).subtype_mk _)
  have hθi : Injective θ := fun u v h => by
    have := (hθ u).symm.trans
      ((congrArg (fun z => (ballInclusion (j (0, z)) : Ball₄)) h).trans (hθ v))
    have h' : ι u = ι v := P.injective (Subtype.ext this)
    exact Circle.ext (congrArg Subtype.val h' :)
  have hθs : Surjective θ := fun z => by
    have hz : (ballInclusion (j (0, z)) : Ball₄) ∈ D := (hDc _).2 ⟨(0, z, 0), hc0 0 z⟩
    obtain ⟨p, hp⟩ := P.surjective ⟨_, hz⟩
    have hp1 : ‖(p : ℂ)‖ = 1 := (hP p).1 ⟨z, (congrArg Subtype.val hp).symm⟩
    refine ⟨⟨p, by simpa [Submonoid.unitSphere] using hp1⟩, hJ.injective ((hθ _).trans ?_)⟩
    exact congrArg Subtype.val hp
  have ha : Continuous fun p => halfBall (P p) :=
    isClosedEmbedding_halfBall.continuous.comp (continuous_subtype_val.comp P.continuous)
  have hb : Continuous fun q : Circle × I => shellMap (c (0, θ q.1, q.2)) :=
    isClosedEmbedding_shellMap.continuous.comp (hc.1.continuous.comp (by fun_prop))
  obtain ⟨d, hd⟩ := exists_disc_of_disc_of_annulus ha
    (fun p q h => P.injective (Subtype.ext (isClosedEmbedding_halfBall.injective h))) hb
    (fun p q h => by
      have := (Prod.ext_iff.1 (hc.1.injective (isClosedEmbedding_shellMap.injective h))).2
      exact Prod.ext (hθi (Prod.ext_iff.1 this).1) (Prod.ext_iff.1 this).2) fun p q => by
      have hh := StackedConcordance.height_eq_iff hc0 hc1 hcend 0 (θ q.1) q.2
      rw [halfBall_eq_shellMap_iff, hh.1]
      refine and_congr_right fun h0 => ?_
      rw [h0, hc0, hθ]
      exact ⟨fun h => congrArg Subtype.val (P.injective (Subtype.ext h)),
        fun h => congrArg (fun p => (P p : Ball₄)) (Subtype.ext h)⟩
  have hr : (range fun p => halfBall (P p)) ∪ (range fun q : Circle × I =>
      shellMap (c (0, θ q.1, q.2))) = E := by
    refine congrArg₂ (· ∪ ·) ?_ ?_
    · ext y
      constructor
      · rintro ⟨p, rfl⟩
        exact ⟨_, (P p).2, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨p, hp⟩ := P.surjective ⟨x, hx⟩
        exact ⟨p, congrArg (fun x : D => halfBall x) hp⟩
    · ext y
      constructor
      · rintro ⟨q, rfl⟩
        exact ⟨_, ⟨_, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨⟨i, z, t⟩, rfl⟩, rfl⟩
        obtain rfl : i = 0 := Subsingleton.elim _ _
        obtain ⟨u, rfl⟩ := hθs z
        exact ⟨(u, t), rfl⟩
  have htop : ∀ y : Sphere₃, shellMap (y, 1) = ballInclusion y := fun y => Subtype.ext (by
    show ((1 + ((1 : I) : ℝ)) / 2 : ℝ) • y.1 = y.1
    norm_num)
  refine ⟨E, hsub, d.trans (Homeomorph.setCongr hr), ?_⟩
  rw [hset]
  refine hd.trans ?_
  ext y
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨_, ⟨(0, θ u), rfl⟩, ?_⟩
    show _ = shellMap (c (0, θ u, 1))
    rw [hc1, htop]
  · rintro ⟨_, ⟨⟨i, z⟩, rfl⟩, rfl⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain ⟨u, rfl⟩ := hθs z
    refine ⟨u, ?_⟩
    show shellMap (c (0, θ u, 1)) = _
    rw [hc1, htop]

/-- The points of a knot are the values of its circle map. -/
theorem range_eq_carrier {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {k : Fin 1 × Circle → Sphere₃} (hk : ∀ i t, k (i, Circle.exp t) = K i t) :
    range k = K.carrier := by
  ext x
  rw [Link.mem_carrier]
  constructor
  · rintro ⟨⟨i, z⟩, rfl⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    exact ⟨i, t, (hk i t).symm⟩
  · rintro ⟨i, t, rfl⟩
    exact ⟨_, hk i t⟩

variable {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **A knot topologically concordant to a topologically slice knot is topologically slice.** -/
theorem TopologicallyConcordant.isTopologicallySliceKnot {k k' : Fin 1 × Circle → Sphere₃}
    (h : TopologicallyConcordant k k') (hk : ∀ i t, k (i, Circle.exp t) = K i t)
    (hk' : ∀ i t, k' (i, Circle.exp t) = K' i t) (hK : IsTopologicallySliceKnot K'.carrier) :
    IsTopologicallySliceKnot K.carrier := by
  rw [← range_eq_carrier hk]
  exact h.symm.isTopologicallySliceKnot_range (range_eq_carrier hk' ▸ hK)

/-- **A knot smoothly concordant to a topologically slice knot is topologically slice.** -/
theorem Concordant.isTopologicallySliceKnot (h : Concordant K K')
    (hK : IsTopologicallySliceKnot K'.carrier) : IsTopologicallySliceKnot K.carrier :=
  (h.topologicallyConcordant (k := fun p => K.toCircle p.1 p.2)
    (j := fun p => K'.toCircle p.1 p.2) K.toCircle_exp K'.toCircle_exp).isTopologicallySliceKnot
      K.toCircle_exp K'.toCircle_exp hK

end Knot
