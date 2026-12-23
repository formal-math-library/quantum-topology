/-
The birth and the death of a round circle as flat pieces.
-/
import Canon.FoamCategories.Lasagna.MoveMaps
import Canon.Lemmas.Bordism.EulerContractible
import Canon.Lemmas.FoamCategories.Lasagna.RoundCircle
import Canon.Lemmas.FoamCategories.Lasagna.RoundDisc
import Canon.Lemmas.Knot.Cobordism.Reverse

/-!
# The birth and the death of a round circle

The cap from the empty link to the round circle and its reverse lie at height zero.  At every time
their levels are those of the birth and the death foam of the diamond, moved by homeomorphisms of
the plane that rest far out.  Their surfaces are discs.

## Main results

* `FurtherNotions.RoundPieces.birth`, `FurtherNotions.RoundPieces.death`: the levels.
* `FurtherNotions.RoundPieces.eulerCharacteristic_cap`,
  `FurtherNotions.RoundPieces.eulerCharacteristic_reverse_cap`: the Euler characteristics.
-/

open GlFoam Knot AlgebraicTopology Set
open FoamCat FoamCat.RoundCircle

noncomputable section

namespace FurtherNotions.RoundPieces

/-- Far points are outside the disc of radius seven. -/
theorem le_taxi_of_notMem {q : ℝ × ℝ} (hq : q ∈ (interior (roundDisc 0 7))ᶜ) : 6 ≤ taxi q := by
  by_contra h
  refine hq (lt_mem_interior ?_)
  have h1 := eucl_le_taxi q
  have h2 := eucl_sq q
  have h3 : 0 ≤ eucl q := Real.sqrt_nonneg _
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero]
  nlinarith

/-- The scaled diamonds lie in the disc. -/
theorem mem_roundDisc_of_taxi {q : ℝ × ℝ} {t : ℝ} (h : taxi q = coneLevel t) :
    q ∈ roundDisc 0 7 := by
  by_contra hn
  have h1 := le_taxi_of_notMem fun hi => hn (interior_subset hi)
  have h2 : coneLevel t ≤ 1 := min_le_left _ _
  linarith

/-- The cap lies over the disc. -/
theorem mem_image_of_mem_cap {x : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (h : (x, t) ∈ cap.carrier) :
    planeProj x ∈ roundChart '' roundDisc 0 7 := by
  obtain ⟨-, -, q, hq, hp⟩ := (mem_cap_iff x t).1 h
  refine ⟨stretch t q, ?_, hp⟩
  by_contra hn
  have h1 := le_taxi_of_notMem fun hi => hn (interior_subset hi)
  have h2 : taxi (stretch t q) = profile t (taxi q) := by
    rw [← eucl_roundChart]
    exact eucl_level t q
  have h3 : profile t (taxi q) ≤ 3 := by
    rw [hq]
    have h4 : coneLevel t ≤ 1 := min_le_left _ _
    have h5 : 0 ≤ coneLevel t := hq ▸ taxi_nonneg q
    refine max_le (by linarith) (Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩)
    nlinarith [capRatio_le t]
  linarith

/-- At time one the levels start on the diamond. -/
theorem level_one_eqOn : EqOn (level 1) target.chart (diagramSupport target.diagram) := by
  intro q hq
  refine level_one ?_
  obtain ⟨e, a, b, ha, hb, hab, rfl⟩ := Set.mem_iUnion.1 hq
  obtain rfl : a = 1 - b := by linarith
  fin_cases e <;> simp [target, taxi, DrawnCurves.corner] <;>
    (simp only [abs_of_nonneg, abs_of_nonpos, sub_nonpos, ha, hb,
      show b ≤ 1 by linarith]; ring)

/-- The empty diagram has no points. -/
theorem notMem_diagramSupport_source {q : ℝ × ℝ} (hq : q ∈ diagramSupport source.diagram) :
    False := by
  obtain ⟨e, -⟩ := Set.mem_iUnion.1 hq
  exact e.elim0

variable {N : ℕ} {T : LocalTerm N}

/-- The cap has the levels of the birth foam. -/
theorem birth (hT : T.support = {p | 1 / 2 ≤ p.2 ∧ p.2 ≤ 1 ∧ taxi p.1 = coneLevel p.2}) :
    EqOn source.chart target.chart (interior (roundDisc 0 7))ᶜ ∧
    Continuous (fun p : ℝ × (ℝ × ℝ) => level p.1 p.2) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, EqOn (level t) source.chart (interior (roundDisc 0 7))ᶜ) ∧
    EqOn (level 0) source.chart (diagramSupport source.diagram) ∧
    EqOn (level 1) target.chart (diagramSupport target.diagram) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∉ source.chart '' roundDisc 0 7 →
      ((x, t) ∈ cap.carrier ↔ x ∈ source.link.carrier)) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∈ source.chart '' roundDisc 0 7 →
      ((x, t) ∈ cap.carrier ↔
        x 2 = 0 ∧ ∃ q ∈ roundDisc 0 7, level t q = planeProj x ∧ (q, t) ∈ T.support) := by
  refine ⟨fun _ _ => rfl, continuous_level,
    fun t _ q hq => level_eq_of_le t (le_taxi_of_notMem hq),
    fun q hq => (notMem_diagramSupport_source hq).elim, level_one_eqOn,
    fun t _ x hx => ⟨fun h => (hx (mem_image_of_mem_cap h)).elim,
      fun h => (notMem_carrier_of_fin_zero _ x h).elim⟩, fun t ht x _ => ?_⟩
  rw [mem_cap_iff x t, hT]
  exact and_congr_right fun _ =>
    ⟨fun ⟨h, q, hq, hp⟩ => ⟨q, mem_roundDisc_of_taxi hq, hp, h, ht.2, hq⟩,
      fun ⟨q, _, hp, h, _, hq⟩ => ⟨h, q, hq, hp⟩⟩

/-- The cap backwards has the levels of the death foam. -/
theorem death (hT : T.support = {p | 0 ≤ p.2 ∧ p.2 ≤ 1 / 2 ∧ taxi p.1 = coneLevel (1 - p.2)}) :
    EqOn target.chart source.chart (interior (roundDisc 0 7))ᶜ ∧
    Continuous (fun p : ℝ × (ℝ × ℝ) => level (1 - p.1) p.2) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, EqOn (level (1 - t)) target.chart (interior (roundDisc 0 7))ᶜ) ∧
    EqOn (level (1 - 0)) target.chart (diagramSupport target.diagram) ∧
    EqOn (level (1 - 1)) source.chart (diagramSupport source.diagram) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∉ target.chart '' roundDisc 0 7 →
      ((x, t) ∈ cap.reverse.carrier ↔ x ∈ target.link.carrier)) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∈ target.chart '' roundDisc 0 7 →
      ((x, t) ∈ cap.reverse.carrier ↔
        x 2 = 0 ∧ ∃ q ∈ roundDisc 0 7, level (1 - t) q = planeProj x ∧ (q, t) ∈ T.support) := by
  have htarget : ∀ x ∈ target.link.carrier, (x, (1 : ℝ)) ∈ cap.carrier := fun x hx => by
    obtain ⟨ε, hε, ht⟩ := cap.top'
    exact ((ht 1 (by linarith)).1 x).2 hx
  have hrev : ∀ L : ℝ → ℝ × ℝ → ℝ × ℝ, Continuous (fun p : ℝ × (ℝ × ℝ) => L p.1 p.2) →
      Continuous fun p : ℝ × (ℝ × ℝ) => L (1 - p.1) p.2 := fun L hL =>
    hL.comp (by fun_prop : Continuous fun p : ℝ × (ℝ × ℝ) => ((1 : ℝ) - p.1, p.2))
  refine ⟨fun _ _ => rfl, hrev (fun t => ⇑(level t)) continuous_level,
    fun t _ q hq => level_eq_of_le _ (le_taxi_of_notMem hq), ?_,
    fun q hq => (notMem_diagramSupport_source hq).elim,
    fun t _ x hx => ⟨fun h => (hx (mem_image_of_mem_cap h)).elim,
      fun h => (hx (mem_image_of_mem_cap (htarget x h))).elim⟩, fun t ht x _ => ?_⟩
  · rw [sub_zero]
    exact level_one_eqOn
  · show (x, 1 - t) ∈ cap.carrier ↔ _
    rw [mem_cap_iff x (1 - t), hT]
    exact and_congr_right fun _ =>
      ⟨fun ⟨h, q, hq, hp⟩ =>
          ⟨q, mem_roundDisc_of_taxi hq, hp, ht.1, (show t ≤ 1 / 2 by linarith), hq⟩,
        fun ⟨q, _, hp, _, (h : t ≤ 1 / 2), hq⟩ => ⟨by linarith, q, hq, hp⟩⟩

/-- **The cap is a disc.** -/
theorem eulerCharacteristic_cap : eulerCharacteristic cap.surface = 1 := by
  let K : Set (ℝ × ℝ) := {q | taxi q ≤ 2}
  have hK : Convex ℝ K := by
    intro p hp q hq a b ha hb hab
    have h1 := abs_add_le (a * p.1) (b * q.1)
    have h2 := abs_add_le (a * p.2) (b * q.2)
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at h1 h2
    change |p.1| + |p.2| ≤ 2 at hp
    change |q.1| + |q.2| ≤ 2 at hq
    show |a * p.1 + b * q.1| + |a * p.2 + b * q.2| ≤ 2
    nlinarith
  have hKc : IsCompact K := (isCompact_closedBall (0 : ℝ × ℝ) 2).of_isClosed_subset
    (isClosed_le continuous_taxi continuous_const) fun q hq =>
      mem_closedBall_zero_iff.2 ((norm_le_taxi q).trans hq)
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  have : ContractibleSpace K := hK.contractibleSpace ⟨0, by simp [K, taxi]⟩
  let time : ℝ × ℝ → ℝ := fun q => 1 / 2 + taxi q / 4
  let base : ℝ × ℝ → ℝ × ℝ := fun q => (max 1 (taxi q))⁻¹ • q
  have hpos : ∀ q, 0 < max 1 (taxi q) := fun q => lt_max_of_lt_left one_pos
  have hbase : ∀ q, taxi (base q) = coneLevel (time q) := fun q => by
    rw [taxi_smul (inv_nonneg.2 (hpos q).le), coneLevel, inv_mul_eq_iff_eq_mul₀ (hpos q).ne',
      show 4 * (time q - 1 / 2) = taxi q by simp only [time]; ring, max_mul_min, one_mul]
  let f : K → EuclideanSpace ℝ (Fin 3) × ℝ := fun q =>
    (!₂[(level (time q) (base q)).1, (level (time q) (base q)).2, 0], time q)
  have hf : Continuous f := by
    have ht : Continuous time := by
      have := continuous_taxi
      fun_prop
    have hb : Continuous base :=
      ((continuous_const.max continuous_taxi).inv₀ fun q => (hpos q).ne').smul continuous_id
    have hlev : ∀ L : ℝ → ℝ × ℝ → ℝ × ℝ, Continuous (fun p : ℝ × (ℝ × ℝ) => L p.1 p.2) →
        Continuous fun q : K => L (time q) (base q) := fun L hL =>
      hL.comp ((ht.prodMk hb).comp continuous_subtype_val)
    have hl := hlev (fun t => ⇑(level t)) continuous_level
    refine Continuous.prodMk ?_ (ht.comp continuous_subtype_val)
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    exacts [hl.fst, hl.snd, continuous_const]
  have hi : Function.Injective f := by
    rintro ⟨p, hp⟩ ⟨q, hq⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have ht : taxi p = taxi q := by
      simp only [time] at h2
      linarith
    have hl : level (time p) (base p) = level (time p) (base q) := by
      have e := congrArg planeProj h1
      simp only [planeProj] at e
      rw [h2] at e ⊢
      simpa using e
    have hb := (level (time p)).injective hl
    simp only [base, ht] at hb
    exact Subtype.ext (smul_right_injective _ (inv_ne_zero (hpos q).ne') hb)
  have hr : range f = cap.surface := by
    ext ⟨x, t⟩
    constructor
    · rintro ⟨⟨q, hq⟩, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      have h0 := taxi_nonneg q
      change taxi q ≤ 2 at hq
      exact ⟨(mem_cap_iff _ _).2 ⟨by simp, by simp only [time]; linarith, base q, hbase q,
        by simp [planeProj]⟩, by simp only [time]; linarith, by simp only [time]; linarith⟩
    · rintro ⟨h, -, h1⟩
      obtain ⟨h2, ht, q, hq, hp⟩ := (mem_cap_iff x t).1 h
      change t ≤ 1 at h1
      have hm : 0 < max 1 (4 * (t - 1 / 2)) := lt_max_of_lt_left one_pos
      have hs : taxi (max 1 (4 * (t - 1 / 2)) • q) = 4 * (t - 1 / 2) := by
        rw [taxi_smul hm.le, hq, coneLevel, max_mul_min, one_mul]
      have htime : time (max 1 (4 * (t - 1 / 2)) • q) = t := by
        simp only [time, hs]
        ring
      have hb : base (max 1 (4 * (t - 1 / 2)) • q) = q := by
        simp only [base, hs]
        exact inv_smul_smul₀ hm.ne' q
      refine ⟨⟨max 1 (4 * (t - 1 / 2)) • q, by show taxi _ ≤ 2; rw [hs]; linarith⟩, ?_⟩
      simp only [f, htime, hb, hp]
      refine Prod.ext ?_ rfl
      ext i
      fin_cases i
      exacts [rfl, rfl, h2.symm]
  rw [← hr, ← eulerCharacteristic_eq_of_homeomorph
    (hf.isClosedEmbedding hi).isEmbedding.toHomeomorph]
  exact BordismB.eulerCharacteristic_eq_one_of_contractibleSpace K

/-- So is its reverse. -/
theorem eulerCharacteristic_reverse_cap : eulerCharacteristic cap.reverse.surface = 1 := by
  rw [LinkCobordism.reverse_surface, ← eulerCharacteristic_cap]
  exact (eulerCharacteristic_eq_of_homeomorph (timeFlip.image cap.surface)).symm

end FurtherNotions.RoundPieces

end
