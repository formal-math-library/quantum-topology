/-
The capped system of a glued surface is a block.
-/
import Canon.Lemmas.Lasagna.GlTwo.Coned.GluedPoints
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.Block

/-!
# Glued surfaces are blocks

The capped system of a glued surface is that of the outer surface with the rescaled one of the inner
surface in the ball of half the radius round the cone point: between heights just below the point
and heights of the cap where the inner surface is the cone, the levels are unions.

## Main definitions and results

* `IsGlued.innerSystem`: the rescaled capped system of the inner surface.
* `IsGlued.isBlock`: the block.
* `IsGlued.disjoint_closedBall`: the balls of the outer points are apart from that of the block.
-/

open Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace Lasagna.GlTwo.IsGlued

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι₁ ι₂ : Type} [Finite ι₁]
  [DecidableEq ι₁] {X : ConedSurface P (ι₁ ⊕ ι₂)} {Y : ConedSurface P (Option ι₂)}
  {Z : ConedSurface P ι₁} {b δ : P → ℝ} (h : IsGlued X Y Z b δ)

/-- Below the caps of the inner surface the scalings are similarities. -/
theorem spread_of_lt (p : P) (j : ι₁) (t : ℝ)
    (ht : t < Z.toCapped.height j p + Z.toCapped.cap j p) :
    h.scaling.spread (p, t) = h.scaling.factor p := by
  change t < (Z.centre j p).2 + Z.capOf p at ht
  show b p * δ p * glueSpread (δ p) t = b p * δ p
  rw [glueSpread_of_le (by linarith [h.centre_neg p j, (Z.capOf_le p).1, Z.eta_pos' p]), mul_one]

/-- The capped system of the inner surface, put in place. -/
def innerSystem : CappedSystem P ι₁ :=
  Z.toCapped.rescale contDiff_id h.scaling h.spread_of_lt

include h

theorem innerSystem_height (j : ι₁) (p : P) :
    h.innerSystem.height j p = (X.centre (.inl j) p).2 := by
  rw [h.centre_inl]
  show (Y.centre none p).2 + b p + b p * δ p * (Z.centre j p).2 =
    (Y.centre none p).2 + b p * (1 + δ p * (Z.centre j p).2)
  ring

theorem innerSystem_centre (j : ι₁) (p : P) :
    h.innerSystem.centre j p = (X.centre (.inl j) p).1 := by
  rw [h.centre_inl]
  show (Y.centre none p).1 + (b p * δ p) • (Z.centre j p).1 =
    (Y.centre none p).1 + (b p * δ p * glueSpread (δ p) (Z.centre j p).2) • (Z.centre j p).1
  rw [glueSpread_of_le (by linarith [h.centre_neg p j, Z.eta_pos' p]), mul_one]

/-- The points of a family of the inner system. -/
theorem mem_innerFamily {J : Finset ι₁} {p : P} {z : R3 × ℝ} :
    timePoint p z ∈ (h.innerSystem.family J).carrier ↔
      (p, z.2) ∈ (h.innerSystem.family J).dom ∧
        timePoint p (glueInv (Y.centre none p) (b p) (δ p) z) ∈ Z.carrier ∧
          ∀ j ∈ J, Z.eta p ≤
            dist (glueInv (Y.centre none p) (b p) (δ p) z) (Z.centre j p) := by
  refine (h.scaling.mem_family contDiff_id (hW := Z.toCapped.isSurfaceOver' J)).trans
    (and_congr Iff.rfl ?_)
  rw [h.pull_scaling]
  exact Iff.rfl

/-- The points of a section of the inner system. -/
theorem mem_innerSect {j : ι₁} {p : P} {z : R3 × ℝ} :
    timePoint p z ∈ (h.innerSystem.sect j).carrier ↔
      (p, z.2) ∈ (h.innerSystem.sect j).dom ∧
        timePoint p (glueInv (Y.centre none p) (b p) (δ p) z) ∈ Z.carrier ∧
          dist (glueInv (Y.centre none p) (b p) (δ p) z) (Z.centre j p) < Z.eta p := by
  refine (h.scaling.mem_family contDiff_id (hW := Z.toCapped.sect_isSurfaceOver j)).trans
    (and_congr Iff.rfl ?_)
  rw [h.pull_scaling]
  exact Iff.rfl

/-- The height at which a time of the inner surface lies. -/
theorem time_lt {J : Finset ι₁} {p : P} {z : R3 × ℝ}
    (hd : (p, z.2) ∈ (h.innerSystem.family J).dom) {j : ι₁} (hj : j ∈ J) :
    (glueInv (Y.centre none p) (b p) (δ p) z).2 < (Z.centre j p).2 + Z.capOf p := by
  rw [← h.back_scaling]
  exact ((Z.toCapped.dom_family' J _).1 hd).1 j hj

/-- The lowest region: below the cone point. -/
def baseSet (_h : IsGlued X Y Z b δ) : Set (P × ℝ) := {q | q.2 < (Y.centre none q.1).2}

/-- The lower region: near the cone point and below height `1` of the inner surface. -/
def lowSet (_h : IsGlued X Y Z b δ) : Set (P × ℝ) :=
  {q | (Y.centre none q.1).2 - Y.eta q.1 / 2 < q.2 ∧
    q.2 < (Y.centre none q.1).2 + b q.1 * (1 + δ q.1)}

/-- The upper region: above height `3/4` of the inner surface. -/
def highSet (_h : IsGlued X Y Z b δ) : Set (P × ℝ) :=
  {q | (Y.centre none q.1).2 + b q.1 * (1 + δ q.1 * (3 / 4)) < q.2}

omit [Finite ι₁] [DecidableEq ι₁] in
theorem isOpen_regions : IsOpen h.baseSet ∧ IsOpen h.lowSet ∧ IsOpen h.highSet := by
  have hc : Continuous fun q : P × ℝ => (Y.centre none q.1).2 :=
    (continuous_snd.comp (Y.centre_contDiff' none).continuous).comp continuous_fst
  have hb : Continuous fun q : P × ℝ => b q.1 := h.size_contDiff.continuous.comp continuous_fst
  have hδ : Continuous fun q : P × ℝ => δ q.1 := h.ratio_contDiff.continuous.comp continuous_fst
  exact ⟨isOpen_lt continuous_snd hc,
    (isOpen_lt (hc.sub ((Y.eta_continuous'.comp continuous_fst).div_const _)) continuous_snd).inter
      (isOpen_lt continuous_snd (hc.add (hb.mul (continuous_const.add hδ)))),
    isOpen_lt (hc.add (hb.mul (continuous_const.add (hδ.mul continuous_const)))) continuous_snd⟩

omit [Finite ι₁] [DecidableEq ι₁] in
/-- In the lower region a point of the surface in the ball is deep inside and one of the outer
surface outside the half ball is outside the ball. -/
theorem low_dist {p : P} {z : R3 × ℝ} (hz : (p, z.2) ∈ h.lowSet) :
    (timePoint p z ∈ X.carrier → dist z (Y.centre none p) < Y.eta p →
        dist z (Y.centre none p) < Y.eta p / 2) ∧
      (timePoint p z ∈ Y.carrier → Y.eta p / 2 ≤ dist z (Y.centre none p) →
        Y.eta p ≤ dist z (Y.centre none p)) := by
  refine ⟨fun hX hd => h.dist_lt_of_mem ((h.mem_iff_inner hd).1 hX)
    ((h.snd_glueInv_lt_iff p z 1).2 (by simpa using hz.2)).le,
    fun hY hge => not_lt.1 fun hd => ?_⟩
  have hlt : dist z (Y.centre none p) < Y.eta p / 4 :=
    (Y.away_le (q := timePoint p z) hY (show z.2 < (Y.centre none p).2 + Y.capOf p by
      linarith [show z.2 < (Y.centre none p).2 + b p * (1 + δ p) from hz.2, h.size_lt p]) hd).1
  linarith [Y.eta_pos' p]

omit [Finite ι₁] [DecidableEq ι₁] h in
/-- The outer cone points' balls are away from the centre of the block. -/
theorem half_le_dist_of_near {p : P} {i : ι₂} {z : R3 × ℝ} (hY : timePoint p z ∈ Y.carrier)
    (hcap : z.2 < (Y.centre (some i) p).2 + Y.capOf p)
    (hd : dist z (Y.centre (some i) p) < Y.eta p) :
    3 * Y.eta p / 4 < dist z (Y.centre none p) := by
  have h1 : dist z (Y.centre (some i) p) < Y.eta p / 4 := (Y.away_le (q := timePoint p z) hY hcap hd).1
  linarith [Y.separated' p (some i) none (Option.some_ne_none i),
    dist_triangle_left (Y.centre (some i) p) (Y.centre none p) z]

variable [Finite ι₂] [DecidableEq ι₂]

omit [Finite ι₁] [DecidableEq ι₁] in
/-- The ball of an outer point is apart from that of the block. -/
theorem disjoint_closedBall {p : P} {i : ι₂} {a : ℝ}
    (ha : (p, a) ∈ (Y.toCapped.sect (some i)).dom) (hlo : (p, a) ∈ h.lowSet) :
    Disjoint (closedBall (Y.toCapped.centre none p) (Y.eta p / 2))
      (closedBall (Y.toCapped.centre (some i) p) (Y.toCapped.radius (some i) (p, a))) := by
  refine closedBall_disjoint_closedBall ?_
  show Y.eta p / 2 + 2 * (a - (Y.centre (some i) p).2) / Y.tilt p <
    dist (Y.centre none p).1 (Y.centre (some i) p).1
  obtain ⟨h1, h2⟩ : (Y.centre (some i) p).2 < a ∧ a < (Y.centre (some i) p).2 + Y.capOf p := ha
  obtain ⟨h3, h4⟩ : (Y.centre none p).2 - Y.eta p / 2 < a ∧
    a < (Y.centre none p).2 + b p * (1 + δ p) := hlo
  have hr : 2 * (a - (Y.centre (some i) p).2) / Y.tilt p ≤ Y.eta p / 4 := by
    rw [div_le_iff₀ (Y.tilt_pos' p)]
    nlinarith [(Y.capOf_le p).2]
  have hh : dist (Y.centre none p).2 (Y.centre (some i) p).2 < Y.eta p := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [(Y.capOf_le p).1, h.size_lt p, Y.eta_pos' p]
  have hs : Y.eta p ≤ dist (Y.centre none p).1 (Y.centre (some i) p).1 :=
    (le_max_iff.1 (Y.separated' p none (some i) (Option.some_ne_none i).symm)).resolve_right
      (not_le.2 hh)
  linarith [Y.eta_pos' p]

variable [FiniteDimensional ℝ P]

omit [Finite ι₁] [DecidableEq ι₁] [Finite ι₂] [DecidableEq ι₂] in
/-- In the upper region the co-orientation of the outer surface is that of the inner one. -/
theorem pairDet_high {U : Set ((P × ℝ) × R3)} {g : (P × ℝ) × R3 → ℝ × ℝ}
    (hg : Y.IsEquation U g) {V : Set ((P × ℝ) × R3)} {f : (P × ℝ) × R3 → ℝ × ℝ}
    (hf : Z.IsEquation V f) {x : (P × ℝ) × R3} (hhi : x.1 ∈ h.highSet) (hxY : x ∈ Y.carrier)
    (hxU : x ∈ U) (hxV : h.scaling.pull id x ∈ V) (hxZ : h.scaling.pull id x ∈ Z.carrier)
    (hd : dist (x.2, x.1.2) (Y.centre none x.1.1) < Y.eta x.1.1) {a a' : (P × ℝ) × R3}
    (ha : fderiv ℝ (f ∘ h.scaling.pull id) x a = (1, 0))
    (ha' : fderiv ℝ (f ∘ h.scaling.pull id) x a' = (0, 1)) :
    0 < pairDet (fderiv ℝ g x a) (fderiv ℝ g x a') := by
  have hxX : x ∈ X.carrier := (h.mem_iff_high (p := x.1.1) (z := (x.2, x.1.2)) hhi).2 hxY
  obtain ⟨U', g', hg', hxU'⟩ := X.exists_equation' x hxX
  obtain ⟨hUo, hgs, hg0, -⟩ := Y.isEquation' U g hg
  obtain ⟨hUo', hgs', hg0', -⟩ := X.isEquation' U' g' hg'
  obtain ⟨u, hu⟩ := Y.surjective_fderiv hg ⟨hxU, hxY⟩ (1, 0)
  obtain ⟨v, hv⟩ := Y.surjective_fderiv hg ⟨hxU, hxY⟩ (0, 1)
  have h1 := h.pairDet_inner hg' hf hxU' hxV hxZ hd ha ha'
  have h2 := h.compatible_outer U' g' U g hg' hg x hxY hxU' hxU (Or.inr hhi) u v hu hv
  have hN : IsOpen (U ∩ U' ∩ Prod.fst ⁻¹' h.highSet) :=
    (hUo.inter hUo').inter (h.isOpen_regions.2.2.preimage continuous_fst)
  rw [pairDet_eq_mul_of_zeroSet hN (hgs.mono fun y hy => hy.1.1) (hgs'.mono fun y hy => hy.1.2)
    ⟨⟨hxU, hxU'⟩, hhi⟩ ((hg0 x hxU).1 hxY) (Y.surjective_fderiv hg ⟨hxU, hxY⟩)
    (fun y hy h0 => (hg0' y hy.1.2).1
      ((h.mem_iff_high (p := y.1.1) (z := (y.2, y.1.2)) hy.2).2 ((hg0 y hy.1.1).2 h0)))
    a a' u v hu hv] at h1
  exact (mul_pos_iff_of_pos_right h2).1 h1

/-- The inner sections are those of the inner system. -/
theorem agreeOn_inl (j : ι₁) :
    (X.toCapped.sect (.inl j)).AgreeOn (h.innerSystem.sect j)
      ((X.toCapped.sect (.inl j)).dom ∩ (h.innerSystem.sect j).dom) := by
  refine ⟨(X.toCapped.sect _).isOpen_dom'.inter (h.innerSystem.sect j).isOpen_dom',
    ⟨inter_subset_left, inter_subset_right⟩, fun q hq x => ?_, ?_⟩
  · obtain ⟨⟨hq1, hq2⟩, hqZ⟩ := hq
    have ht := ((Z.toCapped.dom_sect' j).subset hqZ).2
    rw [show (id q.1, h.scaling.time q).2 =
      (glueInv (Y.centre none q.1) (b q.1) (δ q.1) (x, q.2)).2 from
        congrArg Prod.snd (congrFun (h.back_scaling q.1) (x, q.2))] at ht
    refine (h.mem_sect_inl (p := q.1) (z := (x, q.2)) hq2 ht).trans ?_
    refine Iff.symm ((h.mem_innerSect (p := q.1) (z := (x, q.2))).trans (and_iff_right hqZ))
  · rintro _ _ _ _ ⟨V, f, ⟨V₀, hf, rfl⟩, rfl, rfl⟩ ⟨U₀, hg, rfl⟩ y hy hO hyU hyU' a a' ha ha'
    obtain ⟨-, hm, -⟩ := (h.mem_innerSect (p := y.1.1) (z := (y.2, y.1.2))).1 hy
    have ht := ((Z.toCapped.dom_sect' j).subset hO.2).2
    refine h.pairDet_inner hg hf hyU'.1.1 hyU.2.1.1 (by rw [h.pull_scaling]; exact hm)
      ((h.dist_lt_of_mem hm ?_).trans (half_lt_self (Y.eta_pos' _))) ha ha'
    rw [← h.back_scaling]
    change h.scaling.time y.1 < (Z.centre j y.1.1).2 + Z.capOf y.1.1 at ht
    show h.scaling.time y.1 ≤ 1
    linarith [h.centre_neg y.1.1 j, (Z.capOf_le y.1.1).1, Z.eta_pos' y.1.1]

omit [FiniteDimensional ℝ P] in
/-- The outer sections are those of the outer system. -/
theorem agreeOn_inr (i : ι₂) :
    (X.toCapped.sect (.inr i)).AgreeOn (Y.toCapped.sect (some i))
      ((X.toCapped.sect (.inr i)).dom ∩ (Y.toCapped.sect (some i)).dom) := by
  refine ⟨(X.toCapped.sect _).isOpen_dom'.inter (Y.toCapped.sect _).isOpen_dom',
    ⟨inter_subset_left, inter_subset_right⟩, fun q hq x =>
      h.mem_sect_inr (p := q.1) (z := (x, q.2)) hq.1.2 hq.2.2, ?_⟩
  rintro _ g _ g' ⟨V₀, hg, rfl⟩ ⟨U₀, hg', rfl⟩ y hy hO hyU hyU' a a' ha ha'
  refine h.compatible_outer U₀ g' V₀ g hg' hg y hy.1 hyU'.1.1 hyU.1.1 (Or.inl ?_) a a' ha ha'
  linarith [half_le_dist_of_near (p := y.1.1) (z := (y.2, y.1.2)) hy.1 hO.2.2 hy.2,
    Y.eta_pos' y.1.1]

omit [FiniteDimensional ℝ P] in
/-- Below the cone point the families are the outer ones. -/
theorem agreeOn_base (J₁ : Finset ι₁) (J : Finset ι₂) {JX : Finset (ι₁ ⊕ ι₂)}
    {JY : Finset (Option ι₂)} (hJX : JX = Finset.disjSum J₁ J) (hJY : JY = Finset.insertNone J) :
    (X.toCapped.family JX).AgreeOn (Y.toCapped.family JY)
      (h.baseSet ∩ ((X.toCapped.family JX).dom ∩ (Y.toCapped.family JY).dom)) := by
  subst hJX hJY
  refine ⟨h.isOpen_regions.1.inter ((X.toCapped.family _).isOpen_dom'.inter
      (Y.toCapped.family _).isOpen_dom'),
    ⟨fun q hq => hq.2.1, fun q hq => hq.2.2⟩, fun q hq x => ?_, ?_⟩
  · obtain ⟨hlow, hdX, hdY⟩ := hq
    obtain ⟨hXY, hfar⟩ := h.mem_iff_below (p := q.1) (z := (x, q.2)) (le_of_lt hlow)
    constructor
    · rintro ⟨hx, hJ⟩
      refine ⟨hXY.1 hx, Finset.forall_mem_insertNone.2 ⟨hfar (hXY.1 hx), fun i hi =>
        not_lt.1 fun hd => ?_⟩⟩
      exact not_lt.2 (hJ (.inr i) (Finset.inr_mem_disjSum.2 hi))
        ((h.mem_sect_inr (p := q.1) (z := (x, q.2))
          (hdX.1 _ (Finset.inr_mem_disjSum.2 hi))
          (hdY.1 _ (Finset.some_mem_insertNone.2 hi))).2 ⟨hXY.1 hx, hd⟩).2
    · rintro ⟨hx, hJ⟩
      refine ⟨hXY.2 hx, fun k hk => not_lt.1 fun hd => ?_⟩
      rcases k with j | i
      · exact not_lt.2 (le_of_lt hlow) (h.lt_snd_of_near_inl (hXY.2 hx) hd)
      · exact not_lt.2 (hJ _ (Finset.some_mem_insertNone.2 (Finset.inr_mem_disjSum.1 hk)))
          ((h.mem_sect_inr (p := q.1) (z := (x, q.2)) (hdX.1 _ hk)
            (hdY.1 _ (Finset.some_mem_insertNone.2 (Finset.inr_mem_disjSum.1 hk)))).1
              ⟨hXY.2 hx, hd⟩).2
  · rintro _ g _ g' ⟨V₀, hg, rfl⟩ ⟨U₀, hg', rfl⟩ y hy hO hyU hyU' a a' ha ha'
    refine h.compatible_outer U₀ g' V₀ g hg' hg y hy.1 hyU'.1.1 hyU.1.1 (Or.inl ?_) a a' ha ha'
    linarith [(h.mem_iff_below (p := y.1.1) (z := (y.2, y.1.2)) (le_of_lt hO.1)).2 hy.1,
      Y.eta_pos' y.1.1]

/-- In the lower region the families are unions. -/
theorem isUnion_low (J₁ : Finset ι₁) (J₂ : Finset ι₂) {JX : Finset (ι₁ ⊕ ι₂)}
    {JY : Finset (Option ι₂)} (hJX : JX = Finset.disjSum J₁ J₂)
    (hJY : JY = Finset.insertNone J₂) :
    LevelFamily.IsUnion (X.toCapped.family JX) (Y.toCapped.family JY) (h.innerSystem.family J₁)
      (h.lowSet ∩ ((X.toCapped.family JX).dom ∩
        ((Y.toCapped.family JY).dom ∩ (h.innerSystem.family J₁).dom))) := by
  subst hJX hJY
  refine ⟨h.isOpen_regions.2.1.inter ((X.toCapped.family _).isOpen_dom'.inter
      ((Y.toCapped.family _).isOpen_dom'.inter (h.innerSystem.family J₁).isOpen_dom')),
    ⟨fun q hq => hq.2.1, fun q hq => hq.2.2.1, fun q hq => hq.2.2.2⟩,
    fun q hq x => ?_, fun q hq x hY hZ => ?_, ?_, ?_⟩
  · obtain ⟨hlo, hdX, hdY, hdZ⟩ := hq
    obtain ⟨hin, hout⟩ := h.low_dist (p := q.1) (z := (x, q.2)) hlo
    have hZi := (h.mem_innerFamily (J := J₁) (p := q.1) (z := (x, q.2))).trans
      (and_iff_right hdZ)
    have hone : (glueInv (Y.centre none q.1) (b q.1) (δ q.1) (x, q.2)).2 ≤ 1 :=
      ((h.snd_glueInv_lt_iff q.1 (x, q.2) 1).2 (by simpa using hlo.2)).le
    constructor
    · rintro ⟨hx, hJ⟩
      rcases lt_or_ge (dist (x, q.2) (Y.centre none q.1)) (Y.eta q.1) with hd | hd
      · refine Or.inr (hZi.2 ⟨(h.mem_iff_inner hd).1 hx, fun j hj => not_lt.1 fun hdj => ?_⟩)
        exact not_lt.2 (hJ _ (Finset.inl_mem_disjSum.2 hj))
          ((h.mem_sect_inl (p := q.1) (z := (x, q.2))
            (hdX.1 _ (Finset.inl_mem_disjSum.2 hj)) (h.time_lt hdZ hj)).2
              ⟨(h.mem_iff_inner hd).1 hx, hdj⟩).2
      · have hY := (h.mem_outer q.1 (x, q.2) (by linarith [Y.eta_pos' q.1])).1 hx
        refine Or.inl ⟨hY, Finset.forall_mem_insertNone.2 ⟨hd, fun i hi => not_lt.1 fun hdi => ?_⟩⟩
        exact not_lt.2 (hJ _ (Finset.inr_mem_disjSum.2 hi))
          ((h.mem_sect_inr (p := q.1) (z := (x, q.2)) (hdX.1 _ (Finset.inr_mem_disjSum.2 hi))
            (hdY.1 _ (Finset.some_mem_insertNone.2 hi))).2 ⟨hY, hdi⟩).2
    · rintro (⟨hY, hJ⟩ | hZ)
      · obtain ⟨hd, hJ'⟩ := Finset.forall_mem_insertNone.1 hJ
        have hd' : Y.eta q.1 ≤ dist (x, q.2) (Y.centre none q.1) := hd
        have hX := (h.mem_outer q.1 (x, q.2) (by linarith [Y.eta_pos' q.1])).2 hY
        refine ⟨hX, fun k hk => not_lt.1 fun hdk => ?_⟩
        rcases k with j | i
        · have := ((h.mem_sect_inl (p := q.1) (z := (x, q.2)) (hdX.1 _ hk)
            (h.time_lt hdZ (Finset.inl_mem_disjSum.1 hk))).1 ⟨hX, hdk⟩).1
          linarith [h.dist_lt_of_mem this hone, Y.eta_pos' q.1]
        · exact not_lt.2 (hJ' i (Finset.inr_mem_disjSum.1 hk))
            ((h.mem_sect_inr (p := q.1) (z := (x, q.2)) (hdX.1 _ hk)
              (hdY.1 _ (Finset.some_mem_insertNone.2 (Finset.inr_mem_disjSum.1 hk)))).1
                ⟨hX, hdk⟩).2
      · obtain ⟨hw, hJ⟩ := hZi.1 hZ
        have hd := h.dist_lt_of_mem hw hone
        have hX := (h.mem_iff_inner (hd.trans (half_lt_self (Y.eta_pos' q.1)))).2 hw
        refine ⟨hX, fun k hk => not_lt.1 fun hdk => ?_⟩
        rcases k with j | i
        · exact not_lt.2 (hJ j (Finset.inl_mem_disjSum.1 hk))
            ((h.mem_sect_inl (p := q.1) (z := (x, q.2)) (hdX.1 _ hk)
              (h.time_lt hdZ (Finset.inl_mem_disjSum.1 hk))).1 ⟨hX, hdk⟩).2
        · have hcap := hdY.1 _ (Finset.some_mem_insertNone.2 (Finset.inr_mem_disjSum.1 hk))
          obtain ⟨hY, hdY'⟩ := (h.mem_sect_inr (p := q.1) (z := (x, q.2)) (hdX.1 _ hk) hcap).1
            ⟨hX, hdk⟩
          linarith [half_le_dist_of_near hY hcap hdY', Y.eta_pos' q.1]
  · obtain ⟨-, hw, -⟩ := (h.mem_innerFamily (p := q.1) (z := (x, q.2))).1 hZ
    have hd : Y.eta q.1 ≤ dist (x, q.2) (Y.centre none q.1) :=
      hY.2 none (Finset.none_mem_insertNone)
    linarith [Y.eta_pos' q.1, h.dist_lt_of_mem hw
      ((h.snd_glueInv_lt_iff q.1 (x, q.2) 1).2 (by simpa using hq.1.2)).le]
  · rintro _ g _ g' ⟨V₀, hg, rfl⟩ ⟨U₀, hg', rfl⟩ y hy hO hyU hyU' a a' ha ha'
    refine h.compatible_outer U₀ g' V₀ g hg' hg y hy.1 hyU'.1.1 hyU.1.1 (Or.inl ?_) a a' ha ha'
    linarith [show Y.eta y.1.1 ≤ dist (y.2, y.1.2) (Y.centre none y.1.1) from
      hy.2 none (Finset.none_mem_insertNone), Y.eta_pos' y.1.1]
  · rintro _ _ _ _ ⟨V, f, ⟨V₀, hf, rfl⟩, rfl, rfl⟩ ⟨U₀, hg, rfl⟩ y hy hO hyU hyU' a a' ha ha'
    obtain ⟨-, hm, -⟩ := (h.mem_innerFamily (p := y.1.1) (z := (y.2, y.1.2))).1 hy
    exact h.pairDet_inner hg hf hyU'.1.1 hyU.2.1.1 (by rw [h.pull_scaling]; exact hm)
      ((h.dist_lt_of_mem hm ((h.snd_glueInv_lt_iff y.1.1 (y.2, y.1.2) 1).2
        (by simpa using hO.1.2)).le).trans (half_lt_self (Y.eta_pos' _))) ha ha'

/-- Where both regions meet the top of the inner system is the section of the cone point. -/
theorem agreeOn_none :
    (Y.toCapped.sect none).AgreeOn (h.innerSystem.family ∅)
      ((h.lowSet ∩ h.highSet) ∩ ((Y.toCapped.sect none).dom ∩ (h.innerSystem.family ∅).dom)) := by
  refine ⟨(h.isOpen_regions.2.1.inter h.isOpen_regions.2.2).inter
      ((Y.toCapped.sect _).isOpen_dom'.inter (h.innerSystem.family ∅).isOpen_dom'),
    ⟨fun q hq => hq.2.1, fun q hq => hq.2.2⟩, fun q hq x => ?_, ?_⟩
  · obtain ⟨⟨hlo, hhi⟩, -, hdZ⟩ := hq
    have hone : (glueInv (Y.centre none q.1) (b q.1) (δ q.1) (x, q.2)).2 ≤ 1 :=
      ((h.snd_glueInv_lt_iff q.1 (x, q.2) 1).2 (by simpa using hlo.2)).le
    refine Iff.trans ?_ ((h.mem_innerFamily (J := ∅) (p := q.1) (z := (x, q.2))).trans
      (and_iff_right hdZ)).symm
    constructor
    · rintro ⟨hY, hd⟩
      exact ⟨(h.mem_iff_inner (z := (x, q.2)) hd).1
        ((h.mem_iff_high (p := q.1) (z := (x, q.2)) hhi).2 hY), by simp⟩
    · rintro ⟨hw, -⟩
      have hd : dist (x, q.2) (Y.centre none q.1) < Y.eta q.1 :=
        (h.dist_lt_of_mem hw hone).trans (half_lt_self (Y.eta_pos' _))
      exact ⟨(h.mem_iff_high (p := q.1) (z := (x, q.2)) hhi).1 ((h.mem_iff_inner hd).2 hw), hd⟩
  · rintro _ _ _ _ ⟨V, f, ⟨V₀, hf, rfl⟩, rfl, rfl⟩ ⟨U₀, hg, rfl⟩ y hy hO hyU hyU' a a' ha ha'
    obtain ⟨-, hm, -⟩ := (h.mem_innerFamily (p := y.1.1) (z := (y.2, y.1.2))).1 hy
    have hd : dist (y.2, y.1.2) (Y.centre none y.1.1) < Y.eta y.1.1 :=
      (h.dist_lt_of_mem hm ((h.snd_glueInv_lt_iff y.1.1 (y.2, y.1.2) 1).2
        (by simpa using hO.1.1.2)).le).trans (half_lt_self (Y.eta_pos' _))
    exact h.pairDet_high hg hf hO.1.2
      ((h.mem_iff_high (p := y.1.1) (z := (y.2, y.1.2)) hO.1.2).1 ((h.mem_iff_inner hd).2 hm))
      hyU'.1.1 hyU.2.1.1 (by rw [h.pull_scaling]; exact hm) hd ha ha'

omit [FiniteDimensional ℝ P] in
/-- In the upper region the families are the outer ones. -/
theorem agreeOn_high (J : Finset ι₂) {JX : Finset (ι₁ ⊕ ι₂)} {JY : Finset (Option ι₂)}
    (hJX : JX = Finset.disjSum (∅ : Finset ι₁) J) (hJY : JY = J.map Function.Embedding.some) :
    (X.toCapped.family JX).AgreeOn (Y.toCapped.family JY)
      (h.highSet ∩ ((X.toCapped.family JX).dom ∩ (Y.toCapped.family JY).dom)) := by
  subst hJX hJY
  refine ⟨h.isOpen_regions.2.2.inter ((X.toCapped.family _).isOpen_dom'.inter
      (Y.toCapped.family _).isOpen_dom'),
    ⟨fun q hq => hq.2.1, fun q hq => hq.2.2⟩, fun q hq x => ?_, ?_⟩
  · obtain ⟨hhi, hdX, hdY⟩ := hq
    have hXY := h.mem_iff_high (p := q.1) (z := (x, q.2)) hhi
    constructor
    · rintro ⟨hx, hJ⟩
      refine ⟨hXY.1 hx, fun k hk => not_lt.1 fun hd => ?_⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hk
      exact not_lt.2 (hJ _ (Finset.inr_mem_disjSum.2 hi))
        ((h.mem_sect_inr (p := q.1) (z := (x, q.2)) (hdX.1 _ (Finset.inr_mem_disjSum.2 hi))
          (hdY.1 _ hk)).2 ⟨hXY.1 hx, hd⟩).2
    · rintro ⟨hx, hJ⟩
      refine ⟨hXY.2 hx, fun k hk => not_lt.1 fun hd => ?_⟩
      rcases k with j | i
      · simp at hk
      · have hk' := Finset.mem_map_of_mem Function.Embedding.some (Finset.inr_mem_disjSum.1 hk)
        exact not_lt.2 (hJ _ hk')
          ((h.mem_sect_inr (p := q.1) (z := (x, q.2)) (hdX.1 _ hk) (hdY.1 _ hk')).1
            ⟨hXY.2 hx, hd⟩).2
  · rintro _ g _ g' ⟨V₀, hg, rfl⟩ ⟨U₀, hg', rfl⟩ y hy hO hyU hyU' a a' ha ha'
    exact h.compatible_outer U₀ g' V₀ g hg' hg y hy.1 hyU'.1.1 hyU.1.1 (Or.inr hO.1) a a' ha ha'

omit [Finite ι₂] [DecidableEq ι₂] [FiniteDimensional ℝ P] in
/-- Below the cone point the inner system has no points. -/
theorem notMem_innerFamily_base {p : P} {u : ℝ} (hu : u ≤ (Y.centre none p).2) (J₁ : Finset ι₁)
    (x : R3) : ((p, u), x) ∉ (h.innerSystem.family J₁).carrier := fun hx => by
  obtain ⟨-, hm, -⟩ := (h.mem_innerFamily (p := p) (z := (x, u))).1 hx
  have := h.lt_of_mem hm
  rw [h.glue_glueInv] at this
  exact not_lt.2 hu this

omit [Finite ι₁] [DecidableEq ι₁] [FiniteDimensional ℝ P] in
/-- In the lower region the outer part is outside the half ball. -/
theorem outside_low {p : P} {u : ℝ} (hu : (p, u) ∈ h.lowSet) {J : Finset ι₂}
    {JY : Finset (Option ι₂)} (hJY : JY = Finset.insertNone J) {x : R3}
    (hx : ((p, u), x) ∈ (Y.toCapped.family JY).carrier) :
    x ∉ closedBall (Y.centre none p).1 (Y.eta p / 2) := fun hball => by
  obtain ⟨h₁, h₂⟩ : (Y.centre none p).2 - Y.eta p / 2 < u ∧
    u < (Y.centre none p).2 + b p * (1 + δ p) := hu
  subst hJY
  have hd : Y.eta p ≤ dist (x, u) (Y.centre none p) := hx.2 none Finset.none_mem_insertNone
  have hball' : dist x (Y.centre none p).1 ≤ Y.eta p / 2 := mem_closedBall.1 hball
  refine not_lt.2 hd (max_lt (by linarith [Y.eta_pos' p]) ?_)
  show dist u (Y.centre none p).2 < Y.eta p
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [(Y.capOf_le p).1, h.size_lt p, Y.eta_pos' p]

omit [Finite ι₂] [DecidableEq ι₂] [FiniteDimensional ℝ P] in
/-- The inner part is inside it. -/
theorem inside_low {p : P} {u : ℝ} (hu : (p, u) ∈ h.lowSet) {J₁ : Finset ι₁} {x : R3}
    (hx : ((p, u), x) ∈ (h.innerSystem.family J₁).carrier) :
    x ∈ ball (Y.centre none p).1 (Y.eta p / 2) := by
  have h₂ : u < (Y.centre none p).2 + b p * (1 + δ p) := hu.2
  obtain ⟨-, hw, -⟩ := (h.mem_innerFamily (J := J₁) (p := p) (z := (x, u))).1 hx
  have ht : (glueInv (Y.centre none p) (b p) (δ p) (x, u)).2 ≤ 1 :=
    ((h.snd_glueInv_lt_iff p (x, u) 1).2
      (show u < (Y.centre none p).2 + b p * (1 + δ p * 1) by rw [mul_one]; exact h₂)).le
  have hd : dist (x, u) (Y.centre none p) < Y.eta p / 2 := h.dist_lt_of_mem hw ht
  rw [Prod.dist_eq] at hd
  exact mem_ball.2 ((le_max_left _ _).trans_lt hd)

/-- **The capped system of a glued surface is a block.** -/
theorem isBlock {p : P} {b₀ s : ℝ} (h₀ : (Y.centre none p).2 - Y.eta p / 2 < b₀)
    (h₀' : b₀ < (Y.centre none p).2)
    (hs : (Y.centre none p).2 + b p * (1 + δ p * (3 / 4)) < s)
    (hs' : s < (Y.centre none p).2 + b p * (1 + δ p)) :
    CappedSystem.IsBlock X.toCapped Y.toCapped h.innerSystem p h.baseSet h.lowSet h.highSet
      (Y.eta p / 2) b₀ s where
  radius_pos := half_pos (Y.eta_pos' p)
  centre_inl j := (h.innerSystem_centre j p).symm
  centre_inr i := congrArg Prod.fst (h.centre_inr i p)
  agree_inl := h.agreeOn_inl
  agree_inr := h.agreeOn_inr
  mem_base _ hu := hu.trans_lt h₀'
  mem_lo _ hu hu' := ⟨h₀.trans_le hu, hu'.trans_lt hs'⟩
  mem_hi _ hu := hs.trans_le hu
  empty_base _ hu J₁ _ x := h.notMem_innerFamily_base (hu.trans h₀'.le) J₁ x
  agree_base J₁ J _ _ _ := h.agreeOn_base J₁ J
  union J₁ J₂ _ _ := h.isUnion_low J₁ J₂
  agree_none := h.agreeOn_none
  agree_hi J _ _ := h.agreeOn_high J
  outside _ hu hu' _ _ hJY _ _ hx :=
    h.outside_low ⟨h₀.trans_le hu, hu'.trans_lt hs'⟩ hJY hx
  inside _ hu hu' _ _ _ hx := h.inside_low ⟨h₀.trans_le hu, hu'.trans_lt hs'⟩ hx

end Lasagna.GlTwo.IsGlued

end
