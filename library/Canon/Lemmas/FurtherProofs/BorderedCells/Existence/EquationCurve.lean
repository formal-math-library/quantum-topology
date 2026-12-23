/-
The curve of a cell whose parametrisation solves the equation of the structures.
-/
import Canon.Lemmas.FloerTheory.BorderedNice.Existence.CellCurve
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.InjectiveDeriv

/-!
# Cells that solve the equation

A cell whose parametrisation is an immersion that solves the equation of a path of structures, with
the strip coordinate of an edge cover, is a curve for these structures: the disc together with one
trivial strip over each common point of the two generators.

## Main definitions

* `FurtherProofs.BorderedCells.SolvesEquation`: the parametrisation solves the equation.

## Main results

* `FurtherProofs.BorderedCells.isCurve_of_solvesEquation`: the curve of such a cell.
-/

open Set Filter Metric HeegaardFloer BorderedFloer Canon.Models
open scoped Real Topology Manifold ContDiff

noncomputable section

open FloerTheory.BorderedNice FloerTheory.BorderedNice.Cell

namespace FurtherProofs.BorderedCells

/-- A real linear map that takes `i` to the structure of the value at `1` commutes with the
structures, and does not vanish unless the value at `1` does. -/
theorem map_I_mul_of_map_I {L K : ℂ →L[ℝ] ℂ} (hK : ∀ v, K (K v) = -v)
    (h : L Complex.I = K (L 1)) (v : ℂ) :
    L (Complex.I * v) = K (L v) ∧ (L 1 ≠ 0 → v ≠ 0 → L v ≠ 0) := by
  have hlin : ∀ (N : ℂ →L[ℝ] ℂ) (a b : ℝ) (w w' : ℂ), N (a * w + b * w') = a * N w + b * N w' :=
    fun N a b w w' => by
      simp only [← Complex.real_smul, map_add, map_smul]
  have h1 : ∀ v, L (Complex.I * v) = K (L v) := fun v => by
    have e1 : L v = v.re * L 1 + v.im * L Complex.I := by
      rw [← hlin, mul_one, Complex.re_add_im]
    have e2 : L (Complex.I * v) = v.re * L Complex.I + (-v.im : ℝ) * L 1 := by
      rw [← hlin]
      congr 1
      apply Complex.ext <;> simp
    rw [e1, e2, hlin, h, hK]
    push_cast
    ring
  refine ⟨h1 v, fun hL hv h0 => hL ?_⟩
  have e : (1 : ℂ) = (v⁻¹.re : ℝ) * v + (v⁻¹.im : ℝ) * (Complex.I * v) := by
    rw [← mul_assoc, ← add_mul, Complex.re_add_im, inv_mul_cancel₀ hv]
  rw [e, hlin, h1, h0, map_zero, mul_zero, mul_zero, add_zero]

open TrivialStrip (bottom top strip)

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {n : H.Surface → ℤ} (C : Cell H x y ρs n)

/-- The parametrisation of the cell is an immersion that solves the equation of the structures `J`
at the strip coordinate `g`. -/
structure SolvesEquation (J : H.StructureFamily) (g : ℂ → ℂ) : Prop where
  /-- It is smooth. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ C.param (ball 0 1)
  /-- It is immersed. -/
  immersed : ∀ z ∈ ball (0 : ℂ) 1, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) C.param z (1 : ℂ) : ℂ) ≠ 0
  /-- The equation. -/
  equation : ∀ z ∈ ball (0 : ℂ) 1, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) C.param z Complex.I =
    J (g z).re (C.param z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) C.param z (1 : ℂ))

section Curve

variable {g : ℂ → ℂ} (hg : EdgeCover.IsEdgeCover C.sides C.corner g)
include hg

/-- Inside, the disc solves the equation of the structures and is immersed. -/
theorem SolvesEquation.holomorphic_disc {J : H.StructureFamily} (hC : SolvesEquation C J g)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (a : H.Surface) (v : ℂ), (J s a (J s a v) : ℂ) = -v)
    (b : Bool) :
    let s := {z : ℂ | 0 < z.im}
    let U := fun z : ℂ => C.param (CayleyDisc.val ((CayleyDisc.chart b).symm
      (EuclideanHalfSpace.ofComplex z)))
    let W := fun z : ℂ => g (CayleyDisc.val ((CayleyDisc.chart b).symm
      (EuclideanHalfSpace.ofComplex z)))
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ U s ∧ DifferentiableOn ℂ W s ∧ ∀ z ∈ s,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z Complex.I =
          J (W z).re (U z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z (1 : ℂ)) ∧
        ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z (1 : ℂ) : ℂ) ≠ 0 ∨ deriv W z ≠ 0) := by
  intro s U W
  have hs : IsOpen s := isOpen_lt continuous_const Complex.continuous_im
  set T := CayleyDisc.invCayley b
  have hT : ∀ z ∈ s, CayleyDisc.val ((CayleyDisc.chart b).symm
      (EuclideanHalfSpace.ofComplex z)) = T z := fun z hz => by
    rw [CayleyDisc.val_chart_symm, EuclideanHalfSpace.toComplex_ofComplex (le_of_lt hz)]
  have hTb : MapsTo T s (ball 0 1) := fun z (hz : 0 < z.im) => by
    rw [mem_ball_zero_iff, CayleyDisc.norm_invCayley,
      div_lt_one (norm_pos_iff.2 (CayleyDisc.add_I_ne_zero hz.le)),
      ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
    simp [Complex.normSq_apply]
    nlinarith
  have hTd : DifferentiableOn ℂ T s := fun z hz =>
    (((differentiableAt_id.sub_const Complex.I).const_mul (CayleyDisc.centre b)).div
      (differentiableAt_id.add_const Complex.I)
        (CayleyDisc.add_I_ne_zero (le_of_lt hz))).differentiableWithinAt
  have hTi : InjOn T s := fun z hz w hw e => by
    rw [← (CayleyDisc.cayley_invCayley (b := b) (CayleyDisc.add_I_ne_zero (le_of_lt hz))).2,
      ← (CayleyDisc.cayley_invCayley (b := b) (CayleyDisc.add_I_ne_zero (le_of_lt hw))).2]
    exact congrArg _ e
  have hU : EqOn U (C.param ∘ T) s := fun z hz => congrArg C.param (hT z hz)
  have hW : EqOn W (g ∘ T) s := fun z hz => congrArg g (hT z hz)
  have hTr : ContDiffOn ℝ ∞ T s := (hTd.contDiffOn hs).restrict_scalars ℝ
  refine ⟨(hC.contMDiffOn.comp hTr.contMDiffOn hTb).congr hU,
    (hg.differentiableOn.comp hTd hTb).congr hW, fun z hz => ?_⟩
  have hd := (hTd z hz).differentiableAt (hs.mem_nhds hz)
  have hc : deriv T z ≠ 0 := StableMappingClass.Moduli.deriv_ne_zero_of_injOn hs hTd hTi hz
  obtain ⟨D, hD⟩ : ∃ D : ℂ →L[ℝ] ℂ, D = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) C.param (T z) := ⟨_, rfl⟩
  have hUz : ∀ v : ℂ, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z v : ℂ) = D (v * deriv T z) := fun v => by
    have hP : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) C.param (T z) D :=
      hD ▸ ((hC.contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds (hTb hz))).mdifferentiableAt
        (by simp)).hasMFDerivAt
    have h := (hP.comp z (hd.hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasMFDerivAt
      ).congr_of_eventuallyEq (hU.eventuallyEq_of_mem (hs.mem_nhds hz))
    rw [h.mfderiv]
    rfl
  have hre : (g (T z)).re ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (hg.re_mem _ (hTb hz))
  obtain ⟨h1, h2⟩ := map_I_mul_of_map_I (L := D) (K := J (g (T z)).re (C.param (T z)))
    (hJ _ hre _) (hD ▸ hC.equation _ (hTb hz)) (deriv T z)
  refine ⟨?_, .inl ?_⟩
  · rw [hUz, hUz, one_mul, hU hz, hW hz]
    exact h1
  · rw [hUz, one_mul]
    exact h2 (hD ▸ hC.immersed _ (hTb hz)) hc

/-- **A cell whose parametrisation solves the equation is a curve.** -/
theorem isCurve_of_solvesEquation {J : H.StructureFamily} (hC : SolvesEquation C J g)
    (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet,
      ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a)
    (hj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (a : H.Surface) (v : ℂ), (J s a (J s a v) : ℂ) = -v) :
    H.IsEmbeddedCurve J x y ρs (curveBottom C) (curveTop C) (curveMap C ⁻¹' {H.puncture})
      (curveMap C) (curveStrip C g) ∧ H.IsDomain (curveMap C) n := by
  classical
  have := (CurvePunctures.finite_generator x).inter_of_left y.1 |>.to_subtype
  have hgen : ∀ {a : H.Surface}, a ∈ x.1 ∪ y.1 → a ∈ H.alphaSet ∧ a ∈ H.betaSet ∧ a ≠ H.puncture :=
    fun {a} ha => ha.elim (fun h => ⟨(x.2.1 h).1.1, (x.2.1 h).2, (x.2.1 h).1.2⟩)
      fun h => ⟨(y.2.1 h).1.1, (y.2.1 h).2, (y.2.1 h).1.2⟩
  have hmem : ∀ q : CayleyDisc.Surface, CayleyDisc.val q ∈ closedBall (0 : ℂ) 1 := fun q =>
    mem_closedBall_zero_iff.2 (CayleyDisc.norm_val_le q)
  -- off the curves only the open disc is covered
  have hoff : ∀ p : CurveSource x y, curveMap C p ∉ H.alphaSet ∪ H.betaSet →
      ∃ q, p = DiscFamily.mk none q ∧ curveMap C p ∈ C.param '' ball 0 1 := fun p hp => by
    obtain ⟨o, q, rfl⟩ := DiscFamily.exists_mk_eq p
    rcases o with - | b
    · refine ⟨q, rfl, ?_⟩
      rcases C.mem_edges_or_mem_disc (mem_image_of_mem _ (hmem q)) with h | h | h
      exacts [h, absurd (.inl (C.alphaEdges_spec.2 h)) hp, absurd (.inr (C.betaEdges_spec.2 h)) hp]
    · exact absurd (.inl (hgen (.inl b.2.1)).1) hp
  refine ⟨{
    source := ⟨inferInstance, inferInstance⟩
    punctures := ?_
    continuous := ⟨?_, ?_⟩
    holomorphic := ?_
    strip := ?_
    boundary := ?_
    eq_puncture_iff := fun q => Iff.rfl
    tendsto := ⟨?_, ?_⟩
    asymptotic := ⟨⟨?_, ?_⟩, ?_, ?_⟩
    branchedCover := ⟨?_, exists_ncard_fibre C hg⟩
    monotone := fun t =>
      ⟨existsUnique_beta C hg t, existsUnique_alpha C hg t, subsingleton_arc C hg t⟩
    avoids := ?_
    embedded := ?_
    nonempty_chords := ?_
    chords := ?_ }, hn, ∅, countable_empty, fun a ha => ?_⟩
  · -- punctures
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine Set.Finite.subset ((((((finite_Iio (2 * C.sides)).image
        fun i => circlePoint (C.corner i)).union (finite_singleton
          (Function.invFunOn C.param (closedBall 0 1) H.puncture))).preimage
            CayleyDisc.val_injective.injOn).image (DiscFamily.mk none)).union (finite_iUnion
              fun b : ↥(x.1 ∩ y.1) => ((finite_singleton (CayleyDisc.pole true)).union
                (finite_singleton (CayleyDisc.pole false))).image (DiscFamily.mk (some b)))) ?_
      intro p hp
      obtain ⟨o, q, rfl⟩ := DiscFamily.exists_mk_eq p
      rcases o with - | b
      · refine .inl ⟨q, ?_, rfl⟩
        rcases hp with hp | hp
        · exact .inl ((mk_none_mem_ends C q).1 hp)
        · refine .inr ?_
          rw [mem_singleton_iff, ← show C.param (CayleyDisc.val q) = H.puncture from hp,
            C.injOn.leftInvOn_invFunOn (hmem q)]
      · refine .inr (mem_iUnion.2 ⟨b, q, ?_, rfl⟩)
        rcases hp with hp | hp
        · exact hp
        · exact absurd hp (hgen (.inl b.2.1)).2.2
    · intro p hp
      obtain ⟨o, q, rfl⟩ := DiscFamily.exists_mk_eq p
      rw [DiscFamily.mem_boundary_iff]
      rcases o with - | b <;> rcases hp with hp | hp
      · obtain ⟨i, -, e⟩ := (mk_none_mem_ends C q).1 hp
        rw [← e, norm_circlePoint]
      · obtain ⟨-, t, -, e, -⟩ := C.exists_of_param_eq_puncture (hmem q) hp
        rw [e, norm_circlePoint]
      · rcases hp with hp | hp <;> (rw [show q = _ from hp]; exact CayleyDisc.norm_centre _)
      · exact absurd hp (hgen (.inl b.2.1)).2.2
    · rw [Set.disjoint_left]
      intro p hp hp'
      obtain ⟨o, q, rfl⟩ := DiscFamily.exists_mk_eq p
      rcases o with - | b
      · obtain ⟨i, hi, e⟩ := hp
        obtain ⟨j, hj, e'⟩ := hp'
        rw [mem_Iio] at hi hj
        have := C.circlePoint_corner_inj (i := 2 * i) (j := 2 * j + 1) (by omega) (by omega)
          (e.trans e'.symm)
        omega
      · have := congrArg CayleyDisc.val ((show q = _ from hp).symm.trans (show q = _ from hp'))
        norm_num [CayleyDisc.val_pole, CayleyDisc.centre] at this
    · rw [Set.disjoint_left]
      intro p hp hp'
      obtain ⟨o, q, rfl⟩ := DiscFamily.exists_mk_eq p
      rcases o with - | b
      · obtain ⟨i, hi, e⟩ := (mk_none_mem_ends C q).1 hp
        rw [mem_Iio] at hi
        have h : C.param (circlePoint (C.corner i)) = H.puncture := by
          rw [show circlePoint (C.corner i) = CayleyDisc.val q from e]; exact hp'
        rcases C.corner_mem (j := i) hi.le with hh | hh
        exacts [(hgen (.inl hh.1)).2.2 h, (hgen (.inr hh.1)).2.2 h]
      · exact (hgen (.inl b.2.1)).2.2 hp'
  · -- continuity of the map to the surface
    refine DiscFamily.continuous_iff.2 fun o => ?_
    rcases o with - | b
    · exact C.continuousOn.comp_continuous CayleyDisc.continuous_val hmem
    · exact continuous_const
  · refine DiscFamily.continuousOn_of_forall fun o => ?_
    rcases o with - | b
    · exact hg.continuousOn.comp CayleyDisc.continuous_val.continuousOn
        fun q hq => ⟨hmem q, fun h => hq ((mk_none_mem_ends C q).2 h)⟩
    · exact TrivialStrip.continuousOn_strip 1
  · -- holomorphy
    intro e he
    obtain ⟨o, b, rfl⟩ := DiscFamily.exists_chart he
    rcases o with - | a
    · obtain ⟨h1, h2, h3⟩ := hC.holomorphic_disc C hg hj b
      exact ⟨h1.mono fun z hz => hz.1, h2.mono fun z hz => hz.1, fun z hz => h3 z hz.1⟩
    · intro s U W
      refine ⟨contMDiffOn_const (c := (a : H.Surface)),
        fun z hz => (TrivialStrip.holomorphic_strip_one b hz.1).1.differentiableWithinAt,
        fun z hz => ⟨?_, .inr (TrivialStrip.holomorphic_strip_one b hz.1).2⟩⟩
      have h0 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z = 0 := mfderiv_const
      rw [h0]
      show (0 : ℂ) = _
      exact (map_zero _).symm
  · -- over the strip
    intro p hp
    obtain ⟨o, q, rfl⟩ := DiscFamily.exists_mk_eq p
    rcases o with - | b
    · show (g (CayleyDisc.val q)).re ∈ _
      rcases strip_cases C hg hp with ⟨-, h⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩
      exacts [Ioo_subset_Icc_self h, by rw [h]; exact right_mem_Icc.2 zero_le_one,
        by rw [h]; exact left_mem_Icc.2 zero_le_one]
    · exact TrivialStrip.strip_re_mem 1 q
  · -- boundary
    rintro p ⟨hb, hp⟩
    rw [mem_union, not_or] at hp
    obtain ⟨o, q, rfl⟩ := DiscFamily.exists_mk_eq p
    rw [DiscFamily.mem_boundary_iff] at hb
    rcases o with - | b
    · rcases strip_cases C hg hp.1 with ⟨h, -⟩ | ⟨-, h, i, hi, s, hs, e⟩ |
        ⟨-, h, i, hi, s, hs, e⟩
      · exact absurd hb (mem_ball_zero_iff.1 h).ne
      · exact .inl ⟨h, show C.param _ ∈ _ from e ▸ C.alpha_arc i hi s (Ioo_subset_Icc_self hs)⟩
      · exact .inr ⟨h, show C.param _ ∈ _ from e ▸ C.beta_arc i hi s (Ioo_subset_Icc_self hs)⟩
    · exact (TrivialStrip.strip_boundary 1 ((CayleyDisc.mem_boundary_iff q).2 hb)).imp
        (fun h => ⟨h, (hgen (.inl b.2.1)).1⟩) fun h => ⟨h, (hgen (.inl b.2.1)).2.1⟩
  · -- the ends
    intro p hp
    obtain ⟨o, q, rfl⟩ := DiscFamily.exists_mk_eq p
    rw [← DiscFamily.map_nhdsNE, tendsto_map'_iff]
    rcases o with - | b
    · obtain ⟨i, hi, e⟩ := hp
      refine (hg.tendsto_bot i hi).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · exact (CayleyDisc.continuous_val.tendsto' q _ e.symm).mono_left nhdsWithin_le_nhds
      · filter_upwards [eventually_mem_nhdsWithin] with r hr
        exact ⟨hmem r, fun h => hr (CayleyDisc.val_injective (h.trans e))⟩
    · exact (TrivialStrip.tendsto_strip one_pos).1 q hp
  · intro p hp
    obtain ⟨o, q, rfl⟩ := DiscFamily.exists_mk_eq p
    rw [← DiscFamily.map_nhdsNE, tendsto_map'_iff]
    rcases o with - | b
    · obtain ⟨i, hi, e⟩ := hp
      refine (hg.tendsto_top i hi).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · exact (CayleyDisc.continuous_val.tendsto' q _ e.symm).mono_left nhdsWithin_le_nhds
      · filter_upwards [eventually_mem_nhdsWithin] with r hr
        exact ⟨hmem r, fun h => hr (CayleyDisc.val_injective (h.trans e))⟩
    · exact (TrivialStrip.tendsto_strip one_pos).2 q hp
  · -- the generator at minus infinity
    intro p hp p' hp' e
    obtain ⟨o, q, rfl⟩ := DiscFamily.exists_mk_eq p
    obtain ⟨o', q', rfl⟩ := DiscFamily.exists_mk_eq p'
    rcases o with - | b <;> rcases o' with - | b'
    · rw [CayleyDisc.val_injective (C.injOn (hmem q) (hmem q') e)]
    · exact absurd (show (b' : H.Surface) ∈ C.param '' closedBall 0 1 from ⟨_, hmem q, e⟩)
        (C.common b' b'.2)
    · exact absurd (show (b : H.Surface) ∈ C.param '' closedBall 0 1 from ⟨_, hmem q', e.symm⟩)
        (C.common b b.2)
    · obtain rfl : b = b' := Subtype.ext e
      rw [show q = q' from (show q = _ from hp).trans (show q' = _ from hp').symm]
  · ext a
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨o, q, rfl⟩ := DiscFamily.exists_mk_eq p
      rcases o with - | b
      · obtain ⟨i, hi, e⟩ := hp
        exact ((show C.param (CayleyDisc.val q) ∈ x.1 \ y.1 from
          (show circlePoint (C.corner (2 * i)) = CayleyDisc.val q from e) ▸
            C.bot_mem (le_of_lt hi))).1
      · exact b.2.1
    · intro ha
      by_cases hay : a ∈ y.1
      · exact ⟨DiscFamily.mk (some ⟨a, ha, hay⟩) (CayleyDisc.pole true), rfl, rfl⟩
      · obtain ⟨i, hi, e⟩ := C.bot_eq.ge (show a ∈ x.1 \ y.1 from ⟨ha, hay⟩)
        exact ⟨DiscFamily.mk none ⟨_, circlePoint_mem _⟩, ⟨i, hi, rfl⟩, e⟩
  · -- the generator at plus infinity
    intro p hp p' hp' e
    obtain ⟨o, q, rfl⟩ := DiscFamily.exists_mk_eq p
    obtain ⟨o', q', rfl⟩ := DiscFamily.exists_mk_eq p'
    rcases o with - | b <;> rcases o' with - | b'
    · rw [CayleyDisc.val_injective (C.injOn (hmem q) (hmem q') e)]
    · exact absurd (show (b' : H.Surface) ∈ C.param '' closedBall 0 1 from ⟨_, hmem q, e⟩)
        (C.common b' b'.2)
    · exact absurd (show (b : H.Surface) ∈ C.param '' closedBall 0 1 from ⟨_, hmem q', e.symm⟩)
        (C.common b b.2)
    · obtain rfl : b = b' := Subtype.ext e
      rw [show q = q' from (show q = _ from hp).trans (show q' = _ from hp').symm]
  · ext a
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨o, q, rfl⟩ := DiscFamily.exists_mk_eq p
      rcases o with - | b
      · obtain ⟨i, hi, e⟩ := hp
        exact ((show C.param (CayleyDisc.val q) ∈ y.1 \ x.1 from
          (show circlePoint (C.corner (2 * i + 1)) = CayleyDisc.val q from e) ▸ C.top_mem hi)).1
      · exact b.2.2
    · intro ha
      by_cases hax : a ∈ x.1
      · exact ⟨DiscFamily.mk (some ⟨a, hax, ha⟩) (CayleyDisc.pole false), rfl, rfl⟩
      · obtain ⟨i, hi, e⟩ := C.top_eq.ge (show a ∈ y.1 \ x.1 from ⟨ha, hax⟩)
        exact ⟨DiscFamily.mk none ⟨_, circlePoint_mem _⟩, ⟨i, hi, rfl⟩, e⟩
  · -- every component has an end
    intro p
    obtain ⟨o, q, rfl⟩ := DiscFamily.exists_mk_eq p
    rw [DiscFamily.connectedComponent_mk]
    rcases o with - | b
    · exact ⟨DiscFamily.mk none ⟨_, circlePoint_mem _⟩, mem_range_self _, 0,
        mem_Iio.2 C.sides_pos, rfl⟩
    · exact ⟨DiscFamily.mk (some b) (CayleyDisc.pole true), mem_range_self _, rfl⟩
  · -- the region of the basepoint
    intro p hp
    obtain ⟨a, ha, hc⟩ := mem_iUnion₂.1 hp
    have hoa : a ∈ (H.alphaSet ∪ H.betaSet)ᶜ := connectedComponentIn_nonempty_iff.1 ⟨_, hc⟩
    have hou : curveMap C p ∉ H.alphaSet ∪ H.betaSet := connectedComponentIn_subset _ _ hc
    obtain ⟨q, -, hd⟩ := hoff p hou
    have h1 := (C.eq_one_iff hou).2 hd
    rw [hn a hoa _ hc, C.baseRay a ha] at h1
    exact zero_ne_one h1
  · -- embedded
    intro p hp p' hp' e
    rw [mem_compl_iff, mem_union, not_or] at hp hp'
    obtain ⟨o, q, rfl⟩ := DiscFamily.exists_mk_eq p
    obtain ⟨o', q', rfl⟩ := DiscFamily.exists_mk_eq p'
    have e1 := congrArg Prod.fst e
    rcases o with - | b <;> rcases o' with - | b'
    · rw [CayleyDisc.val_injective (C.injOn (hmem q) (hmem q') e1)]
    · exact absurd (show (b' : H.Surface) ∈ C.param '' closedBall 0 1 from ⟨_, hmem q, e1⟩)
        (C.common b' b'.2)
    · exact absurd (show (b : H.Surface) ∈ C.param '' closedBall 0 1 from ⟨_, hmem q', e1.symm⟩)
        (C.common b b.2)
    · obtain rfl : b = b' := Subtype.ext e1
      exact congrArg (DiscFamily.mk _) (TrivialStrip.injOn_strip one_ne_zero hp.1 hp'.1
        (congrArg Prod.snd e))
  · -- no set of chords is empty
    intro ρ hρ
    rcases C.chords_eq with h | ⟨c, -, h⟩
    · simp [h] at hρ
    · rw [h, List.mem_singleton] at hρ
      simp [hρ]
  · -- the chord
    rcases C.east with ⟨rfl, hno⟩ | ⟨c, hc, rfl, h1, ⟨t, ht, he⟩, r, hr, hsec⟩
    · have hE : ∀ p, p ∉ curveMap C ⁻¹' {H.puncture} := fun p hp => by
        obtain ⟨o, q, rfl⟩ := DiscFamily.exists_mk_eq p
        rcases o with - | b
        · exact hno ⟨_, hmem q, hp⟩
        · exact (hgen (.inl b.2.1)).2.2 hp
      exact ⟨fun i => i.elim0, fun p => absurd p.2 (hE p), fun i => i.elim0,
        ⟨fun p => absurd p.2 (hE p), fun p => absurd p.2 (hE p), fun l => l.1.elim0⟩,
        fun p => absurd p.2 (hE p)⟩
    set q₀ : CayleyDisc.Surface := ⟨circlePoint t, circlePoint_mem t⟩
    have hE : ∀ p, p ∈ curveMap C ⁻¹' {H.puncture} → p = DiscFamily.mk none q₀ := fun p hp => by
      obtain ⟨o, q, rfl⟩ := DiscFamily.exists_mk_eq p
      rcases o with - | b
      · exact congrArg _ (CayleyDisc.val_injective
          (C.injOn (hmem q) (circlePoint_mem t)
        ((show C.param _ = H.puncture from hp).trans he.symm)))
      · exact absurd hp (hgen (.inl b.2.1)).2.2
    have hg1 : (g (circlePoint t)).re = 1 := hg.re_one 0 C.sides_pos t ht
    obtain ⟨U, hU, θ, hθc, hθ, hθat⟩ := C.exists_chord_angle hc hr hsec (q₀ := q₀) he
    have hsub : Subsingleton (Fin [({c} : Finset (Fin (4 * k) × Fin (4 * k)))].length) :=
      Fin.subsingleton_iff_le_one.2 le_rfl
    refine ⟨fun _ => (g (circlePoint t)).im, fun _ => (⟨0, Nat.one_pos⟩, c),
      Subsingleton.strictMono _, ⟨fun p _ => by simp, fun a _ b _ _ =>
        Subtype.ext ((hE _ a.2).trans (hE _ b.2).symm),
        fun l hl => ⟨⟨DiscFamily.mk none q₀, he⟩, trivial, ?_⟩⟩, fun p => ⟨?_, hc, ?_⟩⟩
    · obtain ⟨i, c'⟩ := l
      obtain rfl : i = ⟨0, Nat.one_pos⟩ := Subsingleton.elim _ _
      exact Prod.ext rfl (Finset.mem_singleton.1 hl).symm
    · rw [hE _ p.2]
      show g (circlePoint t) = _
      apply Complex.ext <;> simp [hg1]
    rw [hE _ p.2]
    refine ⟨DiscFamily.mk none '' U, (DiscFamily.isOpenEmbedding_mk _).isOpenMap.image_mem_nhds hU,
      fun p => θ p.2, ?_, ?_, fun U' hU' a ha => ?_⟩
    · refine DiscFamily.continuousOn_of_forall fun o => ?_
      rcases o with - | b
      · refine hθc.mono ?_
        rintro q ⟨⟨q', hq', e⟩, hne⟩
        obtain rfl : q' = q := DiscFamily.mk_injective _ e
        exact ⟨hq', fun e' => hne (by rw [show q' = q₀ from e']; rfl)⟩
      · intro q hq
        obtain ⟨⟨q', -, e⟩, -⟩ := hq
        exact absurd (DiscFamily.mk_eq_mk.1 e).1.symm (Option.some_ne_none b)
    · rintro _ ⟨⟨q, hq, rfl⟩, hne⟩
      exact hθ q ⟨hq, fun e => hne (by rw [show q = q₀ from e]; rfl)⟩
    · obtain ⟨q, ⟨⟨hq1, hq2⟩, hq3⟩, hn1, hqa⟩ := hθat _
        ((DiscFamily.isOpenEmbedding_mk none).continuous.continuousAt.preimage_mem_nhds hU') a ha
      exact ⟨DiscFamily.mk none q, ⟨⟨⟨hq1, mem_image_of_mem _ hq2⟩,
        (DiscFamily.mem_boundary_iff _ q).2 hn1⟩,
        fun e => hq3 (DiscFamily.mk_injective _ e)⟩, hqa⟩
  · -- the domain
    have ha' : a ∉ H.alphaSet ∪ H.betaSet := fun h => ha (.inl h)
    rw [C.domain_eq a ha', indicator_apply]
    split_ifs with hd
    · obtain ⟨z, hz, rfl⟩ := hd
      rw [show curveMap C ⁻¹' {C.param z} =
        {DiscFamily.mk none ⟨z, ball_subset_closedBall hz⟩} from ?_, ncard_singleton]
      · rfl
      ext p
      refine ⟨fun hp => ?_, fun hp => by rw [hp]; rfl⟩
      obtain ⟨q, rfl, -⟩ := hoff p (by rw [show curveMap C p = C.param z from hp]; exact ha')
      exact congrArg _ (CayleyDisc.val_injective (C.injOn (hmem q) (ball_subset_closedBall hz)
        (show C.param (CayleyDisc.val q) = C.param z from hp)))
    · rw [show curveMap C ⁻¹' {a} = ∅ from eq_empty_of_forall_notMem fun p hp => hd ?_]
      · simp
      obtain ⟨q, -, hq⟩ := hoff p (by rw [show curveMap C p = a from hp]; exact ha')
      rwa [show curveMap C p = a from hp] at hq

end Curve

end FurtherProofs.BorderedCells
