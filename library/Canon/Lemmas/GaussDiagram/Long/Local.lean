/-
Crossings of a moving curve on an interval of the line, near a given time.
-/
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.GaussDiagram.Long.Code
import Canon.Lemmas.Reidemeister.GenericOpen
import Canon.Lemmas.Reidemeister.Smooth.EventCross
import Canon.Lemmas.Reidemeister.Smooth.PlaneDet

/-!
# Crossings of a moving curve on an interval

A family `F u : ℝ → ℝ³` of space curves is looked at on a parameter interval `[a, b]` and projected
vertically.  The extended slope of the shadow (`dslope`) vanishes exactly at the pairs of different
parameters with one image and at the diagonal points with zero velocity, and it is jointly
continuous; so near a time `e` all such pairs are near those of the time `e`.  A transversal
crossing persists, with its over and under branch and its sign.

## Main definitions

* `LongLine.shadow`, `LongLine.crossAt`, `LongLine.posAt`: the shadow and the crossing data.
* `LongLine.IsRegularTime`: the shadow is in general position on the interval.

## Main results

* `LongLine.eventually_exists_dist_lt`: crossings of nearby times are near those of the time `e`.
* `LongLine.exists_crossing_continuation`: a transversal crossing persists.
* `LongLine.exists_continuation_family`: finitely many crossings persist together.
* `LongLine.IsRegularTime.exists_hasCode_nearby`: near a regular time the based Gauss diagram is
  constant.
-/

open Set Filter Topology
open scoped ContDiff
open Diagram (vertProj vertProjL planeDet)

noncomputable section

namespace LongLine

variable {F : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} {a b e s t : ℝ}

/-- The vertical projection of the curve at the time `u`. -/
def shadow (F : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (u : ℝ) : ℝ → EuclideanSpace ℝ (Fin 2) :=
  fun t => vertProj (F u t)

/-- `s` is the upper and `t` the lower parameter of a crossing of the time `u` in the interval. -/
def crossAt (F : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (a b u s t : ℝ) : Prop :=
  s ∈ Icc a b ∧ t ∈ Icc a b ∧ shadow F u s = shadow F u t ∧ F u t 2 < F u s 2

/-- The crossing with upper parameter `s` and lower parameter `t` is positive. -/
def posAt (F : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (u s t : ℝ) : Prop :=
  0 < planeDet (deriv (shadow F u) s) (deriv (shadow F u) t)

/-- The upper and the lower parameter of a crossing differ. -/
theorem crossAt.ne {u : ℝ} (h : crossAt F a b u s t) : s ≠ t :=
  fun e => by
    have := h.2.2.2
    rw [e] at this
    exact lt_irrefl _ this

/-- The shadow of a jointly smooth family is jointly smooth. -/
theorem contDiff_shadow (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 p.2) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => shadow F p.1 p.2 :=
  vertProjL.contDiff.comp hF

/-- For different parameters the extended slope vanishes exactly if the values agree. -/
theorem dslope_eq_zero_iff_of_ne {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → V} (h : s ≠ t) : dslope f s t = 0 ↔ f s = f t := by
  have h1 := sub_smul_dslope f s t
  constructor
  · intro h0
    rw [h0, smul_zero] at h1
    exact (sub_eq_zero.1 h1.symm).symm
  · intro h0
    rw [h0, sub_self, smul_eq_zero] at h1
    exact h1.resolve_left (sub_ne_zero.2 h.symm)

/-- At a crossing the extended slope of the shadow vanishes. -/
theorem crossAt.dslope_eq_zero {u : ℝ} (h : crossAt F a b u s t) :
    dslope (shadow F u) s t = 0 :=
  (dslope_eq_zero_iff_of_ne h.ne).2 h.2.2.1

/-- **Crossings move little.**  If the pairs of `[a, b]²` at which the extended slope of the
shadow of the time `e` vanishes lie in `Z`, then at nearby times they are near `Z`. -/
theorem eventually_exists_dist_lt (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 p.2)
    {Z : Set (ℝ × ℝ)}
    (hZ : ∀ z ∈ Icc a b ×ˢ Icc a b, dslope (shadow F e) z.1 z.2 = 0 → z ∈ Z) {δ : ℝ}
    (hδ : 0 < δ) :
    ∀ᶠ u in 𝓝 e, ∀ z ∈ Icc a b ×ˢ Icc a b, dslope (shadow F u) z.1 z.2 = 0 →
      ∃ z₀ ∈ Z, dist z z₀ < δ := by
  have hc := Reidemeister.continuous_dslope_of_contDiff
    ((contDiff_shadow hF).of_le (m := 1) (by simp))
  let K : Set (ℝ × ℝ) := (Icc a b ×ˢ Icc a b) \ ⋃ z₀ ∈ Z, Metric.ball z₀ δ
  have hK : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).diff (isOpen_biUnion fun _ _ => Metric.isOpen_ball)
  have key : ∀ᶠ u in 𝓝 e, ∀ z ∈ K, dslope (shadow F u) z.1 z.2 ≠ 0 := by
    refine hK.eventually_forall_of_forall_eventually fun z hz => ?_
    refine hc.continuousAt.eventually_ne fun h0 => hz.2 ?_
    exact mem_biUnion (hZ z hz.1 h0) (Metric.mem_ball_self hδ)
  filter_upwards [key] with u hu z hz h0
  by_contra hno
  push Not at hno
  refine hu z ⟨hz, fun hmem => ?_⟩ h0
  obtain ⟨z₀, hz₀, hd⟩ := mem_iUnion₂.1 hmem
  exact not_lt.2 (hno z₀ hz₀) hd

/-- The crossings of nearby times are near the pairs at which the extended slope of the time `e`
vanishes. -/
theorem eventually_crossAt_near (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 p.2)
    {Z : Set (ℝ × ℝ)}
    (hZ : ∀ z ∈ Icc a b ×ˢ Icc a b, dslope (shadow F e) z.1 z.2 = 0 → z ∈ Z) {δ : ℝ}
    (hδ : 0 < δ) :
    ∀ᶠ u in 𝓝 e, ∀ s t, crossAt F a b u s t → ∃ z ∈ Z, |s - z.1| < δ ∧ |t - z.2| < δ := by
  filter_upwards [eventually_exists_dist_lt hF hZ hδ] with u hu s t h
  obtain ⟨z, hz, hd⟩ := hu (s, t) ⟨h.1, h.2.1⟩ h.dslope_eq_zero
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hd
  exact ⟨z, hz, hd⟩

/-- A value of the height moves continuously along a continuous path. -/
theorem tendsto_height (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 p.2) {A : ℝ → ℝ}
    (hA : Tendsto A (𝓝 e) (𝓝 s)) : Tendsto (fun u => F u (A u) 2) (𝓝 e) (𝓝 (F e s 2)) := by
  have h1 : Tendsto (fun u => (u, A u)) (𝓝 e) (𝓝 (e, s)) := tendsto_id.prodMk_nhds hA
  have h2 : Continuous fun p : ℝ × ℝ => F p.1 p.2 2 :=
    (EuclideanSpace.proj (2 : Fin 3)).continuous.comp hF.continuous
  exact (h2.tendsto (e, s)).comp h1

/-- A velocity of the shadow moves continuously along a continuous path. -/
theorem tendsto_deriv_shadow (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 p.2) {A : ℝ → ℝ}
    (hA : Tendsto A (𝓝 e) (𝓝 s)) :
    Tendsto (fun u => deriv (shadow F u) (A u)) (𝓝 e) (𝓝 (deriv (shadow F e) s)) := by
  have hc := Reidemeister.continuous_dslope_of_contDiff
    ((contDiff_shadow hF).of_le (m := 1) (by simp))
  have h1 : Tendsto (fun u => (u, A u, A u)) (𝓝 e) (𝓝 (e, s, s)) :=
    tendsto_id.prodMk_nhds (hA.prodMk_nhds hA)
  have h2 := (hc.tendsto (e, s, s)).comp h1
  simpa [Function.comp_def, dslope_same] using h2

/-- **A transversal crossing persists.**  It moves continuously, keeps its upper branch and its
sign, and near it there is no other crossing. -/
theorem exists_crossing_continuation (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 p.2)
    (h : crossAt F a b e s t) (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b)
    (htr : planeDet (deriv (shadow F e) s) (deriv (shadow F e) t) ≠ 0) :
    ∃ A B : ℝ → ℝ, A e = s ∧ B e = t ∧ Tendsto A (𝓝 e) (𝓝 s) ∧ Tendsto B (𝓝 e) (𝓝 t) ∧
      (∀ᶠ u in 𝓝 e, crossAt F a b u (A u) (B u) ∧ (posAt F u (A u) (B u) ↔ posAt F e s t)) ∧
      ∃ δ > 0, ∀ᶠ u in 𝓝 e, ∀ p q, crossAt F a b u p q →
        ((|p - s| < δ → |q - t| < δ → p = A u ∧ q = B u) ∧
          (|p - t| < δ → |q - s| < δ → False)) := by
  have hsm := contDiff_shadow hF
  obtain ⟨A, B, hA0, hB0, -, hloc⟩ := Reidemeister.Smooth.exists_crossing
    Reidemeister.Smooth.isAreaForm_planeDetL hsm hsm h.2.2.1 (by simpa using htr)
  have hev : ∀ ε : ℝ, 0 < ε → ∀ᶠ u in 𝓝 e, |A u - s| < ε ∧ |B u - t| < ε := by
    intro ε hε
    obtain ⟨δ, -, hδ, r, hr, hu⟩ := hloc ε hε
    filter_upwards [Metric.ball_mem_nhds e hr] with u hu'
    obtain ⟨h1, h2, -⟩ := hu u (by rwa [← Real.dist_eq])
    exact ⟨h1.trans_le hδ, h2.trans_le hδ⟩
  have hAt : Tendsto A (𝓝 e) (𝓝 s) := by
    rw [Metric.tendsto_nhds]
    exact fun ε hε => (hev ε hε).mono fun u hu => by rw [Real.dist_eq]; exact hu.1
  have hBt : Tendsto B (𝓝 e) (𝓝 t) := by
    rw [Metric.tendsto_nhds]
    exact fun ε hε => (hev ε hε).mono fun u hu => by rw [Real.dist_eq]; exact hu.2
  obtain ⟨δ, hδ, -, r, hr, hu⟩ := hloc 1 one_pos
  have hheight : ∀ᶠ u in 𝓝 e, F u (B u) 2 < F u (A u) 2 :=
    (tendsto_height hF hBt).eventually_lt (tendsto_height hF hAt) h.2.2.2
  have hdet : Tendsto (fun u => planeDet (deriv (shadow F u) (A u)) (deriv (shadow F u) (B u)))
      (𝓝 e) (𝓝 (planeDet (deriv (shadow F e) s) (deriv (shadow F e) t))) := by
    have h1 := ((tendsto_deriv_shadow hF hAt).prodMk_nhds (tendsto_deriv_shadow hF hBt))
    have h2 : Continuous fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
        planeDet p.1 p.2 := by
      unfold planeDet
      fun_prop
    exact (h2.tendsto _).comp h1
  have hpos : ∀ᶠ u in 𝓝 e, posAt F u (A u) (B u) ↔ posAt F e s t := by
    rcases lt_or_gt_of_ne htr with h0 | h0
    · filter_upwards [hdet.eventually_lt_const h0] with u hu
      exact iff_of_false (not_lt.2 hu.le) (not_lt.2 h0.le)
    · filter_upwards [hdet.eventually_const_lt h0] with u hu
      exact iff_of_true hu h0
  have hcross : ∀ᶠ u in 𝓝 e, crossAt F a b u (A u) (B u) := by
    filter_upwards [hheight, hAt.eventually (Icc_mem_nhds hs.1 hs.2),
      hBt.eventually (Icc_mem_nhds ht.1 ht.2), Metric.ball_mem_nhds e hr] with u h1 h2 h3 h4
    exact ⟨h2, h3, (hu u (by rwa [← Real.dist_eq])).2.2.1, h1⟩
  refine ⟨A, B, hA0, hB0, hAt, hBt, hcross.and hpos, δ, hδ, ?_⟩
  filter_upwards [hheight, Metric.ball_mem_nhds e hr] with u h1 h4 p q hpq
  obtain ⟨-, -, -, huniq⟩ := hu u (by rwa [← Real.dist_eq])
  refine ⟨fun hp hq => huniq p q hp hq hpq.2.2.1, fun hp hq => ?_⟩
  obtain ⟨e1, e2⟩ := huniq q p hq hp hpq.2.2.1.symm
  rw [e1, e2] at hpq
  exact lt_asymm h1 hpq.2.2.2

/-- A compact set all of whose points are isolated in it is finite. -/
theorem finite_of_forall_eventually_eq {X : Type*} [TopologicalSpace X] {Z : Set X}
    (hZ : IsCompact Z) (h : ∀ z ∈ Z, ∀ᶠ z' in 𝓝 z, z' ∈ Z → z' = z) : Z.Finite := by
  obtain ⟨T, -, hT⟩ := hZ.elim_nhds_subcover (fun z => {z' | z' ∈ Z → z' = z}) h
  refine T.finite_toSet.subset fun z hz => ?_
  obtain ⟨y, hy, hyz⟩ := mem_iUnion₂.1 (hT hz)
  exact Finset.mem_coe.2 (hyz hz ▸ hy)

/-- The pairs at which the extended slope of the shadow vanishes form a compact set. -/
theorem isCompact_dslope_zeros (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 p.2) (a b e : ℝ) :
    IsCompact {z : ℝ × ℝ | z ∈ Icc a b ×ˢ Icc a b ∧ dslope (shadow F e) z.1 z.2 = 0} := by
  have hc := Reidemeister.continuous_dslope_of_contDiff
    ((contDiff_shadow hF).of_le (m := 1) (by simp))
  exact (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_eq (hc.comp (by fun_prop : Continuous fun z : ℝ × ℝ => (e, z.1, z.2)))
      continuous_const)

/-- The space curve at the time `e` is injective on the interval, and no double point or zero
of the velocity of its shadow involves an end of the interval. -/
structure IsProperTime (F : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (a b e : ℝ) : Prop where
  /-- The curve is injective on the interval. -/
  injOn : InjOn (F e) (Icc a b)
  /-- The defects of the shadow avoid the ends. -/
  interior : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, dslope (shadow F e) s t = 0 →
    s ∈ Ioo a b ∧ t ∈ Ioo a b

/-- Of the two parameters of a double point of the shadow one is above the other. -/
theorem IsProperTime.crossAt_or (h : IsProperTime F a b e) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hne : s ≠ t) (heq : shadow F e s = shadow F e t) :
    crossAt F a b e s t ∨ crossAt F a b e t s := by
  rcases lt_trichotomy (F e t 2) (F e s 2) with h1 | h1 | h1
  · exact Or.inl ⟨hs, ht, heq, h1⟩
  · exact absurd (h.injOn hs ht (Diagram.eq_of_vertProj_eq_of_apply_two_eq heq h1.symm)) hne
  · exact Or.inr ⟨ht, hs, heq.symm, h1⟩

/-- The parameters of a crossing are inside the interval. -/
theorem IsProperTime.mem_Ioo (h : IsProperTime F a b e) (hc : crossAt F a b e s t) :
    s ∈ Ioo a b ∧ t ∈ Ioo a b :=
  h.interior s hc.1 t hc.2.1 hc.dslope_eq_zero

/-- A transversal double point is isolated among the zeros of the extended slope. -/
theorem eventually_eq_of_transversal (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 p.2) {z : ℝ × ℝ}
    (hne : z.1 ≠ z.2) (heq : shadow F e z.1 = shadow F e z.2)
    (htr : planeDet (deriv (shadow F e) z.1) (deriv (shadow F e) z.2) ≠ 0) :
    ∀ᶠ z' in 𝓝 z, dslope (shadow F e) z'.1 z'.2 = 0 → z' = z := by
  have hsm := contDiff_shadow hF
  obtain ⟨A, B, hA0, hB0, -, hloc⟩ := Reidemeister.Smooth.exists_crossing
    Reidemeister.Smooth.isAreaForm_planeDetL hsm hsm heq (by simpa using htr)
  obtain ⟨δ, hδ, -, r, hr, hu⟩ := hloc (|z.1 - z.2| / 2)
    (half_pos (abs_pos.2 (sub_ne_zero.2 hne)))
  obtain ⟨-, -, -, huniq⟩ := hu e (by simpa using hr)
  have hopen : ∀ᶠ z' in 𝓝 z, z'.1 ≠ z'.2 :=
    (isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hne
  filter_upwards [hopen, Metric.ball_mem_nhds z hδ] with z' hne' hz' h0
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hz'
  obtain ⟨e1, e2⟩ := huniq _ _ hz'.1 hz'.2 ((dslope_eq_zero_iff_of_ne hne').1 h0)
  rw [hA0] at e1
  rw [hB0] at e2
  exact Prod.ext e1 e2

/-- The positions of the ends of a finite set of crossings, numbered by the crossings. -/
def endPos (X : Set (ℝ × ℝ)) (x : X × Bool) : ℝ :=
  if x.2 then x.1.1.2 else x.1.1.1

/-- **Finitely many transversal crossings persist together.** -/
theorem exists_continuation_family (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 p.2)
    (hp : IsProperTime F a b e) {X : Set (ℝ × ℝ)} (hX : X.Finite)
    (hcross : ∀ z ∈ X, crossAt F a b e z.1 z.2)
    (htr : ∀ z ∈ X, planeDet (deriv (shadow F e) z.1) (deriv (shadow F e) z.2) ≠ 0) :
    ∃ w : ℝ → X × Bool → ℝ, w e = endPos X ∧
      (∀ x, Tendsto (fun u => w u x) (𝓝 e) (𝓝 (endPos X x))) ∧
      (∀ᶠ u in 𝓝 e, ∀ k, crossAt F a b u (w u (k, false)) (w u (k, true)) ∧
        (posAt F u (w u (k, false)) (w u (k, true)) ↔ posAt F e k.1.1 k.1.2)) ∧
      ∃ δ > 0, ∀ᶠ u in 𝓝 e, ∀ p q, crossAt F a b u p q → ∀ k : X,
        ((|p - k.1.1| < δ → |q - k.1.2| < δ → p = w u (k, false) ∧ q = w u (k, true)) ∧
          (|p - k.1.2| < δ → |q - k.1.1| < δ → False)) := by
  have := hX.to_subtype
  choose A B hA0 hB0 hAt hBt hgood δ hδ huniq using fun k : X =>
    exists_crossing_continuation hF (hcross k.1 k.2) (hp.mem_Ioo (hcross k.1 k.2)).1
      (hp.mem_Ioo (hcross k.1 k.2)).2 (htr k.1 k.2)
  refine ⟨fun u x => if x.2 then B x.1 u else A x.1 u, ?_, ?_, ?_, ?_⟩
  · funext ⟨k, β⟩
    cases β
    · exact hA0 k
    · exact hB0 k
  · rintro ⟨k, β⟩
    cases β
    · exact hAt k
    · exact hBt k
  · filter_upwards [eventually_all.2 hgood] with u hu k
    exact hu k
  · obtain ⟨δ₀, hδ₀, hle⟩ : ∃ δ₀ > 0, ∀ k, δ₀ ≤ δ k := by
      classical
      obtain ⟨_⟩ := nonempty_fintype X
      rcases isEmpty_or_nonempty X with h | h
      · exact ⟨1, one_pos, fun k => h.elim k⟩
      · obtain ⟨k₀, -, hk₀⟩ := Finset.univ.exists_min_image δ Finset.univ_nonempty
        exact ⟨δ k₀, hδ k₀, fun k => hk₀ k (Finset.mem_univ k)⟩
    refine ⟨δ₀, hδ₀, ?_⟩
    filter_upwards [eventually_all.2 huniq] with u hu p q hpq k
    exact ⟨fun h1 h2 => (hu k p q hpq).1 (h1.trans_le (hle k)) (h2.trans_le (hle k)),
      fun h1 h2 => (hu k p q hpq).2 (h1.trans_le (hle k)) (h2.trans_le (hle k))⟩

/-- The ends keep their strict order for a short time. -/
theorem eventually_lt_imp {κ : Type*} [Finite κ] {w : ℝ → κ → ℝ} {w₀ : κ → ℝ}
    (h : ∀ x, Tendsto (fun u => w u x) (𝓝 e) (𝓝 (w₀ x))) :
    ∀ᶠ u in 𝓝 e, ∀ x y, w₀ x < w₀ y → w u x < w u y :=
  eventually_all.2 fun x => eventually_all.2 fun y => by
    by_cases hxy : w₀ x < w₀ y
    · filter_upwards [(h x).eventually_lt (h y) hxy] with u hu _ using hu
    · exact Eventually.of_forall fun u hc => absurd hc hxy

/-- The shadow of the time `e` is in general position on the interval. -/
structure IsRegularTime (F : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (a b e : ℝ) : Prop extends
    IsProperTime F a b e where
  /-- The shadow is immersed. -/
  deriv_ne_zero : ∀ t ∈ Icc a b, deriv (shadow F e) t ≠ 0
  /-- Double points are transversal. -/
  transversal : ∀ s t, crossAt F a b e s t →
    planeDet (deriv (shadow F e) s) (deriv (shadow F e) t) ≠ 0
  /-- There are no triple points. -/
  no_triple : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ r ∈ Icc a b, shadow F e s = shadow F e t →
    shadow F e t = shadow F e r → s = t ∨ t = r ∨ s = r

/-- At a regular time the zeros of the extended slope are the crossings in the two orders. -/
theorem IsRegularTime.crossAt_or_of_dslope (h : IsRegularTime F a b e) {z : ℝ × ℝ}
    (hz : z ∈ Icc a b ×ˢ Icc a b) (h0 : dslope (shadow F e) z.1 z.2 = 0) :
    crossAt F a b e z.1 z.2 ∨ crossAt F a b e z.2 z.1 := by
  have hne : z.1 ≠ z.2 := by
    intro heq
    rw [← heq, dslope_same] at h0
    exact h.deriv_ne_zero _ hz.1 h0
  exact h.toIsProperTime.crossAt_or hz.1 hz.2 hne ((dslope_eq_zero_iff_of_ne hne).1 h0)

/-- At a regular time there are finitely many crossings. -/
theorem IsRegularTime.finite_crossings (h : IsRegularTime F a b e)
    (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 p.2) :
    {z : ℝ × ℝ | crossAt F a b e z.1 z.2}.Finite := by
  refine (finite_of_forall_eventually_eq (isCompact_dslope_zeros hF a b e) ?_).subset
    fun z hz => ⟨⟨hz.1, hz.2.1⟩, hz.dslope_eq_zero⟩
  rintro z ⟨hz, h0⟩
  rcases h.crossAt_or_of_dslope hz h0 with hc | hc
  · filter_upwards [eventually_eq_of_transversal hF hc.ne hc.2.2.1 (h.transversal _ _ hc)]
      with z' hz' hmem using hz' hmem.2
  · have htr : planeDet (deriv (shadow F e) z.1) (deriv (shadow F e) z.2) ≠ 0 := by
      have := h.transversal _ _ hc
      simp only [planeDet] at this ⊢
      contrapose! this
      linarith
    filter_upwards [eventually_eq_of_transversal hF hc.ne.symm hc.2.2.1.symm htr]
      with z' hz' hmem using hz' hmem.2

/-- Two crossings of a time without triple points with a common parameter are the same. -/
theorem eq_of_crossAt_of_common
    (hnt : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ r ∈ Icc a b, shadow F e s = shadow F e t →
      shadow F e t = shadow F e r → s = t ∨ t = r ∨ s = r) :
    (∀ s t t', crossAt F a b e s t → crossAt F a b e s t' → t = t') ∧
    (∀ s s' t, crossAt F a b e s t → crossAt F a b e s' t → s = s') ∧
      ∀ s t, crossAt F a b e s t → ∀ s' t', crossAt F a b e s' t' → s ≠ t' := by
  refine ⟨fun s t t' h h' => ?_, fun s s' t h h' => ?_, fun s t h s' t' h' hst => ?_⟩
  · rcases hnt t h.2.1 s h.1 t' h'.2.1 h.2.2.1.symm h'.2.2.1 with h1 | h1 | h1
    · exact absurd h1.symm h.ne
    · exact absurd h1 h'.ne
    · exact h1
  · rcases hnt s h.1 t h.2.1 s' h'.1 h.2.2.1 h'.2.2.1.symm with h1 | h1 | h1
    · exact absurd h1 h.ne
    · exact absurd h1.symm h'.ne
    · exact h1
  · subst hst
    rcases hnt t h.2.1 s h.1 s' h'.1 h.2.2.1.symm h'.2.2.1.symm with h1 | h1 | h1
    · exact h.ne h1.symm
    · exact h'.ne h1.symm
    · subst h1
      exact lt_asymm h.2.2.2 h'.2.2.2

/-- The crossing data of a regular time have a based Gauss diagram. -/
theorem IsRegularTime.exists_hasCode (h : IsRegularTime F a b e)
    (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 p.2) :
    ∃ D : BasedGaussDiagram, D.HasCode (crossAt F a b e) (posAt F e) :=
  let ⟨h1, h2, h3⟩ := eq_of_crossAt_of_common h.no_triple
  BasedGaussDiagram.exists_hasCode (h.finite_crossings hF) h3 h1 h2

/-- **Near a regular time the based Gauss diagram is constant.** -/
theorem IsRegularTime.exists_hasCode_nearby (h : IsRegularTime F a b e)
    (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 p.2) :
    ∃ D : BasedGaussDiagram, ∀ᶠ u in 𝓝 e, D.HasCode (crossAt F a b u) (posAt F u) := by
  classical
  obtain ⟨D, hD⟩ := h.exists_hasCode hF
  refine ⟨D, ?_⟩
  let X : Set (ℝ × ℝ) := {z | crossAt F a b e z.1 z.2}
  have hX : X.Finite := h.finite_crossings hF
  have := hX.to_subtype
  obtain ⟨h1, h2, h3⟩ := eq_of_crossAt_of_common h.no_triple
  obtain ⟨w, hw0, hwt, hgood, δ, hδ, huniq⟩ :=
    exists_continuation_family hF h.toIsProperTime hX (fun z hz => hz)
      fun z hz => h.transversal _ _ hz
  have hinj : Function.Injective (endPos X) := by
    rintro ⟨⟨⟨p, q⟩, hk⟩, β⟩ ⟨⟨⟨p', q'⟩, hk'⟩, β'⟩ heq
    cases β <;> cases β' <;> simp only [endPos, Bool.false_eq_true, if_false, if_true] at heq
    · subst heq
      obtain rfl := h1 _ _ _ hk hk'
      rfl
    · exact absurd heq (h3 p q hk p' q' hk')
    · exact absurd heq.symm (h3 p' q' hk' p q hk)
    · subst heq
      obtain rfl := h2 _ _ _ hk hk'
      rfl
  let ε : X → ℤˣ := fun k => if posAt F e k.1.1 k.1.2 then 1 else -1
  have hε : ∀ k, ε k = 1 ↔ posAt F e k.1.1 k.1.2 := fun k => by
    by_cases hk : posAt F e k.1.1 k.1.2
    · simp [ε, hk]
    · simp only [ε, if_neg hk]
      exact iff_of_false (by decide) hk
  have hrec : BasedGaussDiagram.Records (crossAt F a b e) (posAt F e) (endPos X) ε :=
    ⟨hinj, fun k => k.2, hε, fun s t hst => ⟨⟨(s, t), hst⟩, rfl, rfl⟩⟩
  have hcode := hD.isCodeOf hrec
  have hZ : ∀ z ∈ Icc a b ×ˢ Icc a b, dslope (shadow F e) z.1 z.2 = 0 →
      z ∈ X ∪ Prod.swap '' X := by
    intro z hz h0
    rcases h.crossAt_or_of_dslope hz h0 with hc | hc
    · exact Or.inl hc
    · exact Or.inr ⟨z.swap, hc, Prod.swap_swap z⟩
  filter_upwards [hgood, huniq, eventually_lt_imp hwt, eventually_crossAt_near hF hZ hδ]
    with u hg hu hlt hnear
  have hcu : D.IsCodeOf (w u) ε := hcode.of_lt_iff hlt
  refine hcu.hasCode ⟨hcu.injective, fun k => (hg k).1, fun k => ?_, fun p q hpq => ?_⟩
  · rw [hε, (hg k).2]
  · obtain ⟨z, hz | ⟨z', hz', rfl⟩, hd1, hd2⟩ := hnear p q hpq
    · obtain ⟨e1, e2⟩ := (hu p q hpq ⟨z, hz⟩).1 hd1 hd2
      exact ⟨⟨z, hz⟩, e1.symm, e2.symm⟩
    · exact ((hu p q hpq ⟨z', hz'⟩).2 hd1 hd2).elim

end LongLine

end
