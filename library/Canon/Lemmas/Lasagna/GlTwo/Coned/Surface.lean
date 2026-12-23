/-
Moving surfaces of space-time with finitely many upward cone points.
-/
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.System

/-!
# Coned surfaces

A coned surface over parameters `P` is a moving co-oriented surface of space-time off finitely
many moving points, closed there and bounded below, which near each of the points is a cone with
directions that go upwards at a slope of at least `tilt`.  It gives a capped system: the family of
a set `J` of the points is the surface less small balls round the points of `J`, and a section is
the part in one such ball above a cap.

## Main definitions and results

* `Lasagna.GlTwo.ConedSurface P ι`: the structure.
* `ConedSurface.toCapped`: its capped system.
* `ConedSurface.mem_familyOf_iff`, `ConedSurface.mem_sectOf_iff`: the points of the families.
-/

open Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace Lasagna.GlTwo

/-- The point of the surface over `p` at the point `z` of space-time. -/
def timePoint {P : Type*} (p : P) (z : R3 × ℝ) : (P × ℝ) × R3 := ((p, z.2), z.1)

/-- A moving surface of space-time with finitely many upward cone points. -/
structure ConedSurface (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] (ι : Type) where
  /-- The places and heights of the cone points. -/
  centre : ι → P → R3 × ℝ
  /-- They move smoothly. -/
  centre_contDiff' : ∀ i, ContDiff ℝ ∞ (centre i)
  /-- The radius of the balls in which the surface is a cone. -/
  eta : P → ℝ
  /-- It varies continuously. -/
  eta_continuous' : Continuous eta
  /-- It is positive. -/
  eta_pos' : ∀ p, 0 < eta p
  /-- The balls of two points are apart. -/
  separated' : ∀ p i j, i ≠ j → eta p ≤ dist (centre i p) (centre j p)
  /-- The least slope of the directions of the cones. -/
  tilt : P → ℝ
  /-- It varies smoothly. -/
  tilt_contDiff' : ContDiff ℝ ∞ tilt
  /-- It is positive. -/
  tilt_pos' : ∀ p, 0 < tilt p
  /-- The total set. -/
  carrier : Set ((P × ℝ) × R3)
  /-- It avoids the cone points. -/
  ne_centre' : ∀ q ∈ carrier, ∀ i, (q.2, q.1.2) ≠ centre i q.1.1
  /-- It is closed off the cone points. -/
  isClosed' : IsClosed (carrier ∪ {q | ∃ i, (q.2, q.1.2) = centre i q.1.1})
  /-- The pairs of equations that give the co-orientation, with their domains. -/
  IsEquation : Set ((P × ℝ) × R3) → ((P × ℝ) × R3 → ℝ × ℝ) → Prop
  /-- A pair of equations is smooth, cuts out the surface and has surjective differential on
  space-time. -/
  isEquation' : ∀ U g, IsEquation U g → IsOpen U ∧ ContDiffOn ℝ ∞ g U ∧
    (∀ q ∈ U, q ∈ carrier ↔ g q = 0) ∧
    ∀ q ∈ U ∩ carrier, Function.Surjective fun v : R3 × ℝ => fderiv ℝ g q ((0, v.2), v.1)
  /-- Every point lies in the domain of a pair. -/
  exists_equation' : ∀ q ∈ carrier, ∃ U g, IsEquation U g ∧ q ∈ U
  /-- Two pairs give one co-orientation. -/
  compatible' : ∀ U g U' g', IsEquation U g → IsEquation U' g' → ∀ q ∈ carrier, q ∈ U → q ∈ U' →
    ∀ a b, fderiv ℝ g q a = (1, 0) → fderiv ℝ g q b = (0, 1) →
      0 < pairDet (fderiv ℝ g' q a) (fderiv ℝ g' q b)
  /-- Locally in the parameter it is bounded below, and in space up to every height. -/
  bounded' : ∀ p₀, ∃ U ∈ 𝓝 p₀, (∃ t₀, ∀ p ∈ U, ∀ t ≤ t₀, ∀ x, ((p, t), x) ∉ carrier) ∧
    ∀ T, ∃ R, ∀ p ∈ U, ∀ t ≤ T, ∀ x, ((p, t), x) ∈ carrier → ‖x‖ ≤ R
  /-- In the balls it is invariant under scalings from the centres. -/
  scale' : ∀ p i z, timePoint p z ∈ carrier → dist z (centre i p) < eta p → ∀ s : ℝ, 0 < s →
    s * dist z (centre i p) < eta p →
      timePoint p (centre i p + s • (z - centre i p)) ∈ carrier
  /-- In the balls it lies above the cones of slope `tilt`. -/
  above' : ∀ p i z, timePoint p z ∈ carrier → dist z (centre i p) < eta p →
    tilt p * dist z (centre i p) ≤ z.2 - (centre i p).2

namespace ConedSurface

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι : Type} (X : ConedSurface P ι)

/-- The distance from a cone point in space-time. -/
def away (i : ι) (q : (P × ℝ) × R3) : ℝ := dist (q.2, q.1.2) (X.centre i q.1.1)

/-- The thickness of the caps. -/
def capOf (p : P) : ℝ := X.eta p * min (X.tilt p) 1 / 8

theorem continuous_away (i : ι) : Continuous (X.away i) :=
  (continuous_snd.prodMk (continuous_snd.comp continuous_fst)).dist
    ((X.centre_contDiff' i).continuous.comp (continuous_fst.comp continuous_fst))

theorem continuous_etaOf : Continuous fun q : (P × ℝ) × R3 => X.eta q.1.1 :=
  X.eta_continuous'.comp (continuous_fst.comp continuous_fst)

theorem capOf_pos (p : P) : 0 < X.capOf p :=
  div_pos (mul_pos (X.eta_pos' p) (lt_min (X.tilt_pos' p) one_pos)) (by norm_num)

theorem capOf_le (p : P) :
    8 * X.capOf p ≤ X.eta p ∧ 8 * X.capOf p ≤ X.eta p * X.tilt p := by
  have he := (X.eta_pos' p).le
  have h1 : X.eta p * min (X.tilt p) 1 ≤ X.eta p * 1 :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) he
  have h2 : X.eta p * min (X.tilt p) 1 ≤ X.eta p * X.tilt p :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) he
  rw [mul_one] at h1
  constructor <;> (simp only [capOf]; linarith)

/-- Below the cap of a point the surface in its ball is deep inside and above the point. -/
theorem away_le {q : (P × ℝ) × R3} (hq : q ∈ X.carrier) {i : ι}
    (ht : q.1.2 < (X.centre i q.1.1).2 + X.capOf q.1.1) (h : X.away i q < X.eta q.1.1) :
    X.away i q < X.eta q.1.1 / 4 ∧ X.tilt q.1.1 * X.away i q ≤ q.1.2 - (X.centre i q.1.1).2 ∧
      (X.centre i q.1.1).2 < q.1.2 := by
  have hz : timePoint q.1.1 (q.2, q.1.2) = q := rfl
  have hab : X.tilt q.1.1 * X.away i q ≤ q.1.2 - (X.centre i q.1.1).2 :=
    X.above' _ i (q.2, q.1.2) (hz.symm ▸ hq) h
  have hτ := X.tilt_pos' q.1.1
  have h0 : 0 < X.away i q := dist_pos.2 (X.ne_centre' q hq i)
  have hmul : 0 < X.tilt q.1.1 * X.away i q := mul_pos hτ h0
  refine ⟨?_, hab, by linarith⟩
  refine lt_of_mul_lt_mul_left ?_ hτ.le
  nlinarith [(X.capOf_le q.1.1).2, X.capOf_pos q.1.1]

/-- A point near two centres at once does not exist. -/
theorem eq_of_away_lt {q : (P × ℝ) × R3} {i j : ι} {a b : ℝ} (hi : X.away i q < a)
    (hj : X.away j q < b) (hab : a + b ≤ X.eta q.1.1) : i = j := by
  by_contra hne
  have h := dist_triangle_left (X.centre i q.1.1) (X.centre j q.1.1) (q.2, q.1.2)
  have hs := X.separated' q.1.1 i j hne
  simp only [away] at hi hj
  linarith

variable [Finite ι]

/-- The parameters of the family of `J`. -/
def familyDom (J : Finset ι) : Set (P × ℝ) :=
  {q | (∀ i ∈ J, q.2 < (X.centre i q.1).2 + X.capOf q.1) ∧ ∀ i ∉ J, (X.centre i q.1).2 < q.2}

/-- The parameters of the section at `i`. -/
def sectDom (i : ι) : Set (P × ℝ) :=
  {q | (X.centre i q.1).2 < q.2 ∧ q.2 < (X.centre i q.1).2 + X.capOf q.1}

omit [Finite ι] in
theorem continuous_capOf : Continuous X.capOf :=
  (X.eta_continuous'.mul (X.tilt_contDiff'.continuous.min continuous_const)).div_const _

omit [Finite ι] in
theorem continuous_heightOf (i : ι) : Continuous fun q : P × ℝ => (X.centre i q.1).2 :=
  (continuous_snd.comp (X.centre_contDiff' i).continuous).comp continuous_fst

omit [Finite ι] in
theorem isOpen_sectDom (i : ι) : IsOpen (X.sectDom i) :=
  (isOpen_lt (X.continuous_heightOf i) continuous_snd).inter
    (isOpen_lt continuous_snd ((X.continuous_heightOf i).add
      (X.continuous_capOf.comp continuous_fst)))

theorem isOpen_familyDom (J : Finset ι) : IsOpen (X.familyDom J) := by
  have e : X.familyDom J =
      (⋂ i ∈ J, {q : P × ℝ | q.2 < (X.centre i q.1).2 + X.capOf q.1}) ∩
        ⋂ i ∈ {i | i ∉ J}, {q : P × ℝ | (X.centre i q.1).2 < q.2} := by
    ext q
    simp [familyDom]
  rw [e]
  exact (isOpen_biInter_finset fun i _ => isOpen_lt continuous_snd
    ((X.continuous_heightOf i).add (X.continuous_capOf.comp continuous_fst))).inter
    ((Set.toFinite _).isOpen_biInter fun i _ => isOpen_lt (X.continuous_heightOf i) continuous_snd)

omit [Finite ι] in
/-- The part of a closed set of parameters that avoids the cone points is compact over compact
sets. -/
theorem isCompact_part {K : Set (P × ℝ)} (hK : IsCompact K)
    {C : Set ((P × ℝ) × R3)} (hC : IsClosed C)
    (hne : ∀ q ∈ C, q.1 ∈ K → ∀ i, (q.2, q.1.2) ≠ X.centre i q.1.1) :
    IsCompact (X.carrier ∩ C ∩ K ×ˢ univ) := by
  have hcl : IsClosed (X.carrier ∩ C ∩ K ×ˢ univ) := by
    convert (X.isClosed'.inter hC).inter (hK.isClosed.prod isClosed_univ) using 1
    ext q
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨Or.inl h1, h2⟩, h3⟩
    · rintro ⟨⟨h1 | ⟨i, hi⟩, h2⟩, h3⟩
      · exact ⟨⟨h1, h2⟩, h3⟩
      · exact absurd hi (hne q h2 h3.1 i)
  obtain ⟨T, hT⟩ := (hK.image continuous_snd).bddAbove
  choose V hV _ hR' using X.bounded'
  choose R hR using fun p => hR' p T
  obtain ⟨s, -, hs⟩ := (hK.image continuous_fst).elim_nhds_subcover V fun p _ => hV p
  obtain ⟨R₀, hR₀⟩ := (s.image R).bddAbove
  refine (hK.prod (isCompact_closedBall (0 : R3) R₀)).of_isClosed_subset hcl ?_
  rintro q ⟨⟨hq, -⟩, hqK, -⟩
  obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.1 (hs ⟨q.1, hqK, rfl⟩)
  exact ⟨hqK, mem_closedBall_zero_iff.2 ((hR p q.1.1 hqp q.1.2 (hT ⟨q.1, hqK, rfl⟩) q.2 hq).trans
    (hR₀ (Finset.mem_coe.2 (Finset.mem_image_of_mem R hp))))⟩

omit [Finite ι] in
/-- A pair of equations has surjective differential. -/
theorem surjective_fderiv {U : Set ((P × ℝ) × R3)} {g : (P × ℝ) × R3 → ℝ × ℝ}
    (hg : X.IsEquation U g) {q : (P × ℝ) × R3} (hq : q ∈ U ∩ X.carrier) :
    Function.Surjective (fderiv ℝ g q) := fun y =>
  let ⟨_, hv⟩ := (X.isEquation' U g hg).2.2.2 q hq y
  ⟨_, hv⟩

/-- The surface less the balls at the points of `J`, as a family of levels. -/
def familyOf (J : Finset ι) : LevelFamily (P × ℝ) where
  dom := X.familyDom J
  isOpen_dom' := X.isOpen_familyDom J
  carrier := {q | q ∈ X.carrier ∧ ∀ i ∈ J, X.eta q.1.1 ≤ X.away i q}
  proper' K hKd hK := by
    convert X.isCompact_part hK (C := ⋂ i ∈ J, {q | X.eta q.1.1 ≤ X.away i q})
      (isClosed_biInter fun i _ => isClosed_le X.continuous_etaOf (X.continuous_away i))
      (fun q hq hqK i he => ?_) using 1
    · ext q
      simp
    · by_cases hi : i ∈ J
      · have := mem_iInter₂.1 hq i hi
        have h0 : X.away i q = 0 := dist_eq_zero.2 he
        simp only [mem_ofPred_eq, h0] at this
        linarith [X.eta_pos' q.1.1]
      · exact ((hKd hqK).2 i hi).ne' (congrArg Prod.snd he)
  IsEquation U' g := ∃ U, X.IsEquation U g ∧
    U' = (U ∩ X.familyDom J ×ˢ univ) ∩ ⋂ i ∈ J, {q | X.eta q.1.1 / 2 < X.away i q}
  isEquation' := by
    rintro _ g ⟨U, hg, rfl⟩
    obtain ⟨hU, hgs, hz, -⟩ := X.isEquation' U g hg
    refine ⟨(hU.inter ((X.isOpen_familyDom J).prod isOpen_univ)).inter
      (isOpen_biInter_finset fun i _ => isOpen_lt (X.continuous_etaOf.div_const _)
        (X.continuous_away i)), hgs.mono fun q hq => hq.1.1,
      fun q hq => ⟨fun h => (hz q hq.1.1).1 h.1, fun h => ⟨(hz q hq.1.1).2 h, fun i hi => ?_⟩⟩,
      fun q hq => X.surjective_fderiv hg ⟨hq.1.1.1, hq.2.1⟩⟩
    by_contra hlt
    have h2 : X.eta q.1.1 / 2 < X.away i q := mem_iInter₂.1 hq.2 i hi
    have := (X.away_le ((hz q hq.1.1).2 h) (hq.1.2.1.1 i hi) (not_le.1 hlt)).1
    linarith [X.eta_pos' q.1.1]
  exists_equation' q hq hqd := by
    obtain ⟨U, g, hg, hU⟩ := X.exists_equation' q hq.1
    exact ⟨_, g, ⟨U, hg, rfl⟩, ⟨hU, hqd, mem_univ _⟩, mem_iInter₂.2 fun i hi => by
      have := hq.2 i hi
      show X.eta q.1.1 / 2 < X.away i q
      linarith [X.eta_pos' q.1.1]⟩
  compatible' := by
    rintro _ g _ g' ⟨U, hg, rfl⟩ ⟨U', hg', rfl⟩ q hq hU hU'
    exact X.compatible' U g U' g' hg hg' q hq.1 hU.1.1 hU'.1.1

/-- The part of the surface in the ball at `i`, over the cap, as a family of levels. -/
def sectOf (i : ι) : LevelFamily (P × ℝ) where
  dom := X.sectDom i
  isOpen_dom' := X.isOpen_sectDom i
  carrier := {q | q ∈ X.carrier ∧ X.away i q < X.eta q.1.1}
  proper' K hKd hK := by
    convert X.isCompact_part hK (C := {q | X.away i q ≤ X.eta q.1.1 / 2})
      (isClosed_le (X.continuous_away i) (X.continuous_etaOf.div_const _))
      (fun q hq hqK j he => ?_) using 1
    · ext q
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        have := (X.away_le h1 (hKd h3.1).2 h2).1
        exact ⟨⟨h1, show X.away i q ≤ _ by linarith [X.eta_pos' q.1.1]⟩, h3⟩
      · rintro ⟨⟨h1, h2 : X.away i q ≤ _⟩, h3⟩
        exact ⟨⟨h1, show X.away i q < _ by linarith [X.eta_pos' q.1.1]⟩, h3⟩
    · have hi : X.away i q ≤ X.eta q.1.1 / 2 := hq
      have hj : X.away j q = 0 := dist_eq_zero.2 he
      have he0 := X.eta_pos' q.1.1
      have hij : i = j := X.eq_of_away_lt (q := q) (a := 3 * X.eta q.1.1 / 4) (b := X.eta q.1.1 / 4)
        (by linarith) (by linarith) (by linarith)
      subst hij
      exact (hKd hqK).1.ne' (congrArg Prod.snd he)
  IsEquation U' g := ∃ U, X.IsEquation U g ∧
    U' = (U ∩ X.sectDom i ×ˢ univ) ∩ {q | X.away i q < X.eta q.1.1}
  isEquation' := by
    rintro _ g ⟨U, hg, rfl⟩
    obtain ⟨hU, hgs, hz, -⟩ := X.isEquation' U g hg
    exact ⟨(hU.inter ((X.isOpen_sectDom i).prod isOpen_univ)).inter
      (isOpen_lt (X.continuous_away i) X.continuous_etaOf), hgs.mono fun q hq => hq.1.1,
      fun q hq => ⟨fun h => (hz q hq.1.1).1 h.1, fun h => ⟨(hz q hq.1.1).2 h, hq.2⟩⟩,
      fun q hq => X.surjective_fderiv hg ⟨hq.1.1.1, hq.2.1⟩⟩
  exists_equation' q hq hqd := by
    obtain ⟨U, g, hg, hU⟩ := X.exists_equation' q hq.1
    exact ⟨_, g, ⟨U, hg, rfl⟩, ⟨hU, hqd, mem_univ _⟩, hq.2⟩
  compatible' := by
    rintro _ g _ g' ⟨U, hg, rfl⟩ ⟨U', hg', rfl⟩ q hq hU hU'
    exact X.compatible' U g U' g' hg hg' q hq.1 hU.1.1 hU'.1.1

/-- The points of the family of `J`. -/
theorem mem_familyOf_iff (J : Finset ι) (q : (P × ℝ) × R3) :
    q ∈ (X.familyOf J).carrier ↔ q ∈ X.carrier ∧ ∀ i ∈ J, X.eta q.1.1 ≤ X.away i q := Iff.rfl

omit [Finite ι] in
/-- The points of a section. -/
theorem mem_sectOf_iff (i : ι) (q : (P × ℝ) × R3) :
    q ∈ (X.sectOf i).carrier ↔ q ∈ X.carrier ∧ X.away i q < X.eta q.1.1 := Iff.rfl

omit [Finite ι] in
/-- The differential of equations kills the ray from the centre in a ball. -/
theorem fderiv_ray {U : Set ((P × ℝ) × R3)} {g : (P × ℝ) × R3 → ℝ × ℝ} (hg : X.IsEquation U g)
    {p : P} {z : R3 × ℝ} (hU : timePoint p z ∈ U) (hz : timePoint p z ∈ X.carrier) {i : ι}
    (hi : dist z (X.centre i p) < X.eta p) :
    fderiv ℝ g (timePoint p z) ((0, (z - X.centre i p).2), (z - X.centre i p).1) = 0 := by
  obtain ⟨hUo, hgs, hzero, -⟩ := X.isEquation' U g hg
  set v := z - X.centre i p
  set c : ℝ → (P × ℝ) × R3 := fun s => timePoint p (X.centre i p + s • v)
  have hc : HasDerivAt c ((0, v.2), v.1) 1 :=
    ((hasDerivAt_const 1 p).prodMk
      (((hasDerivAt_id (1 : ℝ)).smul_const v.2).const_add (X.centre i p).2 |>.congr_deriv
        (one_smul ℝ v.2))).prodMk
      ((((hasDerivAt_id (1 : ℝ)).smul_const v.1).const_add (X.centre i p).1).congr_deriv
        (one_smul ℝ v.1))
  have hc1 : c 1 = timePoint p z := by simp [c, v]
  have hev : (g ∘ c) =ᶠ[𝓝 1] fun _ => 0 := by
    have h1 : ∀ᶠ s in 𝓝 (1 : ℝ), c s ∈ U :=
      hc.continuousAt.eventually (hUo.mem_nhds (hc1 ▸ hU))
    have h2 : ∀ᶠ s : ℝ in 𝓝 1, s * dist z (X.centre i p) < X.eta p :=
      (continuous_id.mul continuous_const).continuousAt.eventually
        (Iio_mem_nhds (by simpa using hi))
    filter_upwards [h1, h2, Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with s hs hs' hs0
    exact (hzero _ hs).1 (X.scale' p i z hz hi s hs0 hs')
  have hgd : HasFDerivAt g (fderiv ℝ g (timePoint p z)) (c 1) := by
    rw [hc1]
    exact ((hgs.contDiffAt (hUo.mem_nhds hU)).differentiableAt (by simp)).hasFDerivAt
  exact (hgd.comp_hasDerivAt 1 hc).unique ((hasDerivAt_const 1 0).congr_of_eventuallyEq hev)

/-- **The capped system of a coned surface.** -/
def toCapped [DecidableEq ι] : CappedSystem P ι where
  height i p := (X.centre i p).2
  height_contDiff' i := contDiff_snd.comp (X.centre_contDiff' i)
  cap _ p := X.capOf p
  cap_continuous' _ := X.continuous_capOf
  cap_pos' _ p := X.capOf_pos p
  centre i p := (X.centre i p).1
  centre_contDiff' i := contDiff_fst.comp (X.centre_contDiff' i)
  radius i q := 2 * (q.2 - (X.centre i q.1).2) / X.tilt q.1
  radius_contDiff' i := ((contDiff_const.mul (contDiff_snd.sub
    ((contDiff_snd.comp (X.centre_contDiff' i)).comp contDiff_fst))).div
      (X.tilt_contDiff'.comp contDiff_fst) fun q => (X.tilt_pos' q.1).ne').contDiffOn
  radius_pos' i q hq _ := div_pos (mul_pos two_pos (sub_pos.2 hq)) (X.tilt_pos' q.1)
  family := X.familyOf
  dom_family' J q := Iff.rfl
  isSurfaceOver' J p := by
    rintro _ g ⟨U, hg, rfl⟩ z hz _
    exact (X.isEquation' U g hg).2.2.2 _ ⟨hz.1.1.1, hz.2.1⟩
  sect := X.sectOf
  dom_sect' i := rfl
  sect_regular' i := by
    rintro q hq
    refine ⟨hq, ?_⟩
    rintro _ g ⟨U, hg, rfl⟩ x hx y
    obtain ⟨w, hw⟩ := (X.isEquation' U g hg).2.2.2 _ ⟨hx.1.1.1, hx.2.1⟩ y
    set v : R3 × ℝ := (x, q.2) - X.centre i q.1
    have hv0 : fderiv ℝ g (q, x) ((0, v.2), v.1) = 0 :=
      X.fderiv_ray hg (p := q.1) (z := (x, q.2)) hx.1.1.1 hx.2.1 hx.2.2
    have hv : v.2 ≠ 0 := (sub_pos.2 hq.1).ne'
    refine ⟨w.1 - (w.2 / v.2) • v.1, ?_⟩
    have e : ((0 : P × ℝ), w.1 - (w.2 / v.2) • v.1) =
        (((0 : P), w.2), w.1) - (w.2 / v.2) • ((0, v.2), v.1) := by
      simp [div_mul_cancel₀ _ hv]
    show fderiv ℝ g (q, x) (0, w.1 - (w.2 / v.2) • v.1) = y
    rw [e, map_sub, map_smul, hv0, smul_zero, sub_zero]
    exact hw
  sect_mem_ball' i q hq x hx := by
    obtain ⟨-, hab, -⟩ := X.away_le hx.1 hq.2 hx.2
    refine mem_ball.2 (lt_of_le_of_lt (le_max_left _ (dist q.2 (X.centre i q.1).2)) ?_)
    rw [lt_div_iff₀ (X.tilt_pos' q.1)]
    change X.away i (q, x) * X.tilt q.1 < _
    nlinarith [sub_pos.2 hq.1, hab]
  family_notMem_ball' J i hi q _ hq x hx hmem := by
    have h1 : X.eta q.1 ≤ max (dist x (X.centre i q.1).1) (dist q.2 (X.centre i q.1).2) :=
      hx.2 i hi
    have h2 : dist q.2 (X.centre i q.1).2 < X.eta q.1 := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [(X.capOf_le q.1).1, X.eta_pos' q.1, hq.1, hq.2]
    have h3 : X.eta q.1 ≤ dist x (X.centre i q.1).1 :=
      (le_max_iff.1 h1).resolve_right (not_le.2 h2)
    have h4 := mem_closedBall.1 hmem
    rw [le_div_iff₀ (X.tilt_pos' q.1)] at h4
    nlinarith [(X.capOf_le q.1).2, X.tilt_pos' q.1, hq.2, X.eta_pos' q.1]
  isUnion' J i hi := by
    refine ⟨(X.isOpen_familyDom J).inter (X.isOpen_sectDom i),
      ⟨fun q hq => ⟨fun j hj => hq.1.1 j (Finset.mem_of_mem_erase hj), fun j hj => ?_⟩,
        inter_subset_left, inter_subset_right⟩, fun q hq x => ⟨fun h => ?_, ?_⟩,
      fun q hq x h h' => not_le.2 h'.2 (h.2 i hi), ?_, ?_⟩
    · by_cases hji : j = i
      · exact hji ▸ hq.2.1
      · exact hq.1.2 j fun h => hj (Finset.mem_erase.2 ⟨hji, h⟩)
    · by_cases hlt : X.away i (q, x) < X.eta q.1
      · exact Or.inr ⟨h.1, hlt⟩
      · refine Or.inl ⟨h.1, fun j hj => ?_⟩
        by_cases hji : j = i
        · exact hji ▸ not_lt.1 hlt
        · exact h.2 j (Finset.mem_erase.2 ⟨hji, hj⟩)
    · rintro (h | h)
      · exact ⟨h.1, fun j hj => h.2 j (Finset.mem_of_mem_erase hj)⟩
      · refine ⟨h.1, fun j hj => not_lt.1 fun hlt => (Finset.mem_erase.1 hj).1 ?_⟩
        have h1 := (X.away_le h.1 hq.2.2 h.2).1
        have h2 := (X.away_le h.1 (hq.1.1 j (Finset.mem_of_mem_erase hj)) hlt).1
        exact X.eq_of_away_lt h2 h1 (by linarith [X.eta_pos' q.1])
    · rintro _ g _ g' ⟨U, hg, rfl⟩ ⟨U', hg', rfl⟩ q hq _ hU hU'
      exact X.compatible' U g U' g' hg hg' q hq.1 hU.1.1 hU'.1.1
    · rintro _ g _ g' ⟨U, hg, rfl⟩ ⟨U', hg', rfl⟩ q hq _ hU hU'
      exact X.compatible' U g U' g' hg hg' q hq.1 hU.1.1 hU'.1.1
  balls_disjoint' i j hij q hi hj := by
    refine closedBall_disjoint_closedBall ?_
    have hb : ∀ k, q ∈ X.sectDom k →
        2 * (q.2 - (X.centre k q.1).2) / X.tilt q.1 ≤ X.eta q.1 / 4 := fun k hk => by
      rw [div_le_iff₀ (X.tilt_pos' q.1)]
      nlinarith [hk.1, hk.2, (X.capOf_le q.1).2]
    have hh : dist (X.centre i q.1).2 (X.centre j q.1).2 < X.eta q.1 := by
      rw [Real.dist_eq, abs_lt]
      constructor <;>
        linarith [hi.1, hi.2, hj.1, hj.2, (X.capOf_le q.1).1, X.eta_pos' q.1]
    have hs : X.eta q.1 ≤ dist (X.centre i q.1).1 (X.centre j q.1).1 :=
      (le_max_iff.1 (X.separated' q.1 i j hij)).resolve_right (not_le.2 hh)
    linarith [hb i hi, hb j hj, X.eta_pos' q.1]
  exists_empty' p₀ := by
    obtain ⟨U, hU, ⟨t₀, ht₀⟩, -⟩ := X.bounded' p₀
    exact ⟨U, hU, t₀, fun p hp t ht _ x _ h => ht₀ p hp t ht x h.1⟩

end ConedSurface

end Lasagna.GlTwo

end
