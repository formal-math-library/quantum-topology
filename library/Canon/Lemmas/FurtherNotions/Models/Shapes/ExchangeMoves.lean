/-
Moves of the shapes of two born annuli.
-/
import Canon.Lemmas.FurtherNotions.Models.Shapes.ArcExchange
import Canon.Models.StatementNotions.Shapes.Graphs
import Canon.Lemmas.Manifold.SupportedFamilyFibre

/-!
# Moves of two born annuli

The shapes of two annuli born along a component, the radial shift which lets the outer one be
born first, and the motion which exchanges their arcs below the radius `1/2`.

## Main results

* `Lasagna.pairExchange`: the permutation that exchanges the two new pairs.
* `Lasagna.Shape.exists_pairsProfile`: the shapes.
* `Lasagna.Shape.map_bornShape_shift`, `Lasagna.Shape.map_bornShape_braid`: moved annuli.
* `Lasagna.Shape.exists_braidMotion`: the motion.
-/

open scoped Manifold ContDiff Topology
open Metric Set Filter

noncomputable section

namespace Lasagna

variable {m : ℕ} (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m)

/-- The permutation that exchanges the two further pairs. -/
def pairExchange : CablePerm (addPair (addPair k i) i) :=
  Pi.mulSingle i
    (Equiv.swap ⟨k.1 i, by simp [addPair]⟩ ⟨(addPair k i).1 i, by simp [addPair]⟩,
      Equiv.swap ⟨k.2 i, by simp [addPair]⟩ ⟨(addPair k i).2 i, by simp [addPair]⟩)

/-- It exchanges the further pairs and fixes the old strands. -/
theorem pairExchange_spec :
    ((pairExchange k i).onStrands (Strand.old i (Strand.newPos k i)) =
        Strand.newPos (addPair k i) i ∧
      (pairExchange k i).onStrands (Strand.newPos (addPair k i) i) =
        Strand.old i (Strand.newPos k i)) ∧
    ((pairExchange k i).onStrands (Strand.old i (Strand.newNeg k i)) =
        Strand.newNeg (addPair k i) i ∧
      (pairExchange k i).onStrands (Strand.newNeg (addPair k i) i) =
        Strand.old i (Strand.newNeg k i)) ∧
    ∀ a : Strand k, (pairExchange k i).onStrands (Strand.old i (Strand.old i a)) =
      Strand.old i (Strand.old i a) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · simp [pairExchange, CablePerm.onStrands, Strand.old, Strand.newPos, Strand.born]
    exact Equiv.swap_apply_left _ _
  · simp [pairExchange, CablePerm.onStrands, Strand.old, Strand.newPos, Strand.born]
    rfl
  · simp [pairExchange, CablePerm.onStrands, Strand.old, Strand.newNeg, Strand.born]
    exact Equiv.swap_apply_left _ _
  · simp [pairExchange, CablePerm.onStrands, Strand.old, Strand.newNeg, Strand.born]
    rfl
  · rintro ⟨j, x | x⟩ <;> by_cases hj : j = i
    · subst hj
      simp [pairExchange, CablePerm.onStrands, Strand.old]
      refine Equiv.swap_apply_of_ne_of_ne ?_ ?_ <;> refine Fin.ne_of_val_ne ?_
      · exact x.2.ne
      · exact (x.2.trans (by simp [addPair])).ne
    · simp [pairExchange, CablePerm.onStrands, Strand.old, Pi.mulSingle_eq_of_ne hj]
    · subst hj
      simp [pairExchange, CablePerm.onStrands, Strand.old]
      refine Equiv.swap_apply_of_ne_of_ne ?_ ?_ <;> refine Fin.ne_of_val_ne ?_
      · exact x.2.ne
      · exact (x.2.trans (by simp [addPair])).ne
    · simp [pairExchange, CablePerm.onStrands, Strand.old, Pi.mulSingle_eq_of_ne hj]

/-- A permutation of the copies keeps components and directions. -/
theorem CablePerm.onStrands_keeps {l : (Fin m → ℕ) × (Fin m → ℕ)} (σ : CablePerm l)
    (a : Strand l) :
    (σ.onStrands a).1 = a.1 ∧ (σ.onStrands a).direction = a.direction := by
  obtain ⟨j, x | x⟩ := a <;> exact ⟨rfl, rfl⟩

/-- A strand of two further pairs is old or one of the four new ones. -/
theorem Strand.old_old_or_new (a : Strand (addPair (addPair k i) i)) :
    (∃ b, Strand.old i (Strand.old i b) = a) ∨
      a = Strand.old i (Strand.newPos k i) ∨
      a = Strand.old i (Strand.newNeg k i) ∨
      a = Strand.newPos (addPair k i) i ∨ a = Strand.newNeg (addPair k i) i := by
  rcases Strand.old_or_new _ i a with ⟨b, rfl⟩ | h | h
  · rcases Strand.old_or_new k i b with ⟨b', rfl⟩ | rfl | rfl
    exacts [.inl ⟨b', rfl⟩, .inr (.inl rfl), .inr (.inr (.inl rfl))]
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr h)))

namespace Shape

/-- The old strands with two born annuli. -/
def pairsShape (ε r c c' : ℝ) : Shape m :=
  strands k (constPath k) (Icc r 1) ∪ bornShape k i ε c ∪ bornShape (addPair k i) i ε c'

variable {k i}

/-- The old strands with two born annuli are a profile. -/
theorem exists_pairsProfile {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 4) {c c' : ℝ}
    (hc : c ∈ Icc (1 / 4 : ℝ) 1) (hc' : c' ∈ Icc (1 / 4 : ℝ) 1) :
    ∃ (κ : Type) (_ : Fintype κ) (comp : κ → Fin m) (curve : κ → ℝ → ℝ × ℂ),
      IsProfile (1 / 8) k (addPair (addPair k i) i) comp curve ∧
        ofCurves comp curve = pairsShape k i ε (1 / 8) c c' := by
  obtain ⟨h, hs⟩ := isProfile_born (r := 1 / 8) (l := addPair (addPair k i) i) (by norm_num) hε hε'
    (constPath k) (fun _ => contDiff_const) (fun a => Strand.old i (Strand.old i a))
    (fun a => ⟨((Strand.old_spec _ i _).1).trans (Strand.old_spec k i a).1,
      ((Strand.old_spec _ i _).2.2).trans (Strand.old_spec k i a).2.2⟩)
    (fun _ => rfl)
    (fun a => ((Strand.old_spec k i a).2.1.symm).trans (Strand.old_spec _ i _).2.1.symm)
    (fun _ _ _ _ h e => Strand.point_injective h e)
    (fun j : Bool => bif j then addPair k i else k) (fun _ => i) (fun j => bif j then c' else c)
    (fun j => by cases j <;> dsimp only [cond] <;> refine ⟨?_, ?_, ?_⟩ <;>
      linarith [hc.1, hc.2, hc'.1, hc'.2])
    (fun a j ha ρ _ s hs => by
      obtain ⟨h1, h2⟩ := bornArc_ne_point k i ha hs
      cases j
      exacts [h1, h2])
    (fun j j' hj _ s hs t ht => by
      cases j <;> cases j' <;> first | exact absurd rfl hj | skip
      exacts [bornArc_ne_outer k i hs ht, (bornArc_ne_outer k i ht hs).symm])
    (fun j => bif j then Strand.newPos (addPair k i) i
      else Strand.old i (Strand.newPos k i))
    (fun j => bif j then Strand.newNeg (addPair k i) i
      else Strand.old i (Strand.newNeg k i))
    (fun j => by
      cases j
      exacts [Strand.old_spec _ i _, ⟨rfl, rfl, rfl⟩])
    (fun j => by
      cases j
      exacts [Strand.old_spec _ i _, ⟨rfl, rfl, rfl⟩])
    (fun a => by
      rcases Strand.old_old_or_new k i a with h | h | h | h | h
      exacts [.inl h, .inr ⟨false, .inl h⟩, .inr ⟨false, .inr h⟩, .inr ⟨true, .inl h⟩,
        .inr ⟨true, .inr h⟩])
  refine ⟨_, inferInstance, _, _, h, hs.trans ?_⟩
  rw [pairsShape, union_assoc]
  congr 1
  ext q
  simp

/-- A scaled born annulus. -/
theorem scale_bornShape (j : (Fin m → ℕ) × (Fin m → ℕ)) (ε a c : ℝ) :
    scale a (bornShape j i ε c) = arc i (bornCurve j i ε (a * c)) (bornInterval c) := by
  rw [bornShape, scale_arc _ _ _ _ ((contDiff_bornCurve j i ε c).differentiable (by simp))]
  congr 1
  funext u
  simp only [bornCurve, mul_assoc]

/-- The parameter of the arc along a born curve stays in the unit interval. -/
theorem bornTime_mem {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 4) (u : ℝ) :
    bornTime ε u ∈ Icc (0 : ℝ) 1 := by
  rcases le_total u (1 / 2) with h | h
  · exact ⟨((bornTime_bounds hε hε').1 h).1,
      ((bornTime_bounds hε hε').1 h).2.trans (max_le (by linarith) zero_le_one)⟩
  · exact ⟨le_trans (le_min (by linarith) zero_le_one) ((bornTime_bounds hε hε').2 h).1,
      ((bornTime_bounds hε hε').2 h).2⟩

/-- The radius of a born curve is stationary in the middle only, and there the velocity is that
of the arc, run backwards. -/
theorem bornCurve_middle (j : (Fin m → ℕ) × (Fin m → ℕ)) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 4)
    {c : ℝ} (hc : c ≠ 0) {u : ℝ} (h : (deriv (bornCurve j i ε c) u).1 = 0) :
    (bornCurve j i ε c u).2 = bornArc j i (1 / 2) ∧
      (deriv (bornCurve j i ε c) u).2 = -deriv (bornArc j i) (1 / 2) := by
  have h0 : HasDerivAt (fun v : ℝ => 1 - v) (-1) u := (hasDerivAt_id u).const_sub 1
  have h1 : HasDerivAt (fun v => c * bornHeight (1 - v))
      (c * (deriv bornHeight (1 - u) * -1)) u :=
    (((contDiff_bornHeight.differentiable (by simp)) _).hasDerivAt.comp u h0).const_mul c
  have h2 : HasDerivAt (fun v => bornArc j i (bornTime ε (1 - v)))
      ((-1 : ℝ) • deriv (fun s => bornArc j i (bornTime ε s)) (1 - u)) u :=
    (((contDiff_bornArc j i).comp (contDiff_bornTime ε)).differentiable
      (by simp) _).hasDerivAt.scomp u h0
  rw [show deriv (bornCurve j i ε c) u = _ from (h1.prodMk h2).deriv] at h ⊢
  simp only [mul_eq_zero, hc, false_or, mul_neg, mul_one, neg_eq_zero] at h
  have hu : 1 - u = 1 / 2 := by
    rcases lt_trichotomy (1 - u) (1 / 2) with h' | h' | h'
    · exact absurd h (deriv_bornHeight_neg h').ne
    · exact h'
    · exact absurd h (deriv_bornHeight_pos h').ne'
  have hev : (fun s => bornArc j i (bornTime ε s)) =ᶠ[𝓝 (1 - u)] bornArc j i := by
    rw [hu]
    filter_upwards [Icc_mem_nhds (show 2 * ε < 1 / 2 by linarith)
      (show (1 / 2 : ℝ) < 1 - 2 * ε by linarith)] with s hs
    rw [bornTime_of_mem hε hs]
  refine ⟨?_, ?_⟩
  · simp only [bornCurve, hu, bornTime_of_mem hε (show (1 / 2 : ℝ) ∈ Icc (2 * ε) (1 - 2 * ε) from
      ⟨by linarith, by linarith⟩)]
  · rw [hev.deriv_eq, hu, neg_one_smul]

/-- A part of a born curve on one side of its middle is a graph. -/
theorem arc_born_graph {M : ℝ → ℝ × ℂ} (hM : Differentiable ℝ M) {g : ℝ → ℝ}
    (hg : Differentiable ℝ g) (hg' : ∀ x, 0 < deriv g x) {w : ℝ → ℂ} (hw : Differentiable ℝ w)
    {c a b σ : ℝ} (hc : 0 < c) (hab : a < b)
    (hσ : (σ = -1 ∧ b < 1 / 2) ∨ (σ = 1 ∧ 1 / 2 < a))
    (hEq : EqOn M (fun u => (g (c * bornHeight (1 - u)), w (g (c * bornHeight (1 - u)))))
      (Icc a b)) :
    arc i M (Icc a b) =
      graph i w σ (uIcc (g (c * bornHeight (1 - a))) (g (c * bornHeight (1 - b)))) := by
  have hh : Differentiable ℝ bornHeight := contDiff_bornHeight.differentiable (by simp)
  refine arc_eq_graph i (H := fun u => g (c * bornHeight (1 - u))) hM
    (hg.comp ((hh.comp (differentiable_id.const_sub 1)).const_mul c)) hw hab hEq
    (hσ.elim (fun h => .inr h.1) fun h => .inl h.1) fun u hu => ?_
  have h0 : HasDerivAt (fun v : ℝ => 1 - v) (-1) u := (hasDerivAt_id u).const_sub 1
  have h := (hg (c * bornHeight (1 - u))).hasDerivAt.comp u
    ((((hh _).hasDerivAt).comp u h0).const_mul c)
  rw [show deriv (fun u => g (c * bornHeight (1 - u))) u = _ from h.deriv]
  rcases hσ with ⟨rfl, hb⟩ | ⟨rfl, ha⟩
  · have := mul_pos (hg' (c * bornHeight (1 - u)))
      (mul_pos hc (deriv_bornHeight_pos (show 1 / 2 < 1 - u by linarith [hu.2])))
    linarith
  · have := mul_pos (hg' (c * bornHeight (1 - u)))
      (mul_pos hc (neg_pos.2 (deriv_bornHeight_neg (show 1 - u < 1 / 2 by linarith [hu.1]))))
    linarith

/-- An interval split at two inner points. -/
theorem arc_Icc_split (M : ℝ → ℝ × ℂ) {a b c d : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    arc i M (Icc a d) = arc i M (Icc a b) ∪ arc i M (Icc b c) ∪ arc i M (Icc c d) := by
  rw [← arc_union, Icc_union_Icc_eq_Icc hab hbc, ← arc_union,
    Icc_union_Icc_eq_Icc (hab.trans hbc) hcd]

/-- The continued radius at the ends of the unit interval, and below the radius at `ε` between. -/
theorem bornHeight_ends {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 4) :
    bornHeight 0 = 1 ∧ bornHeight 1 = 1 ∧
      ∀ s ∈ Icc ε (1 - ε), bornHeight s ≤ bornHeight ε := by
  have h1 : bornHeight 1 = 1 := by
    rw [bornHeight_eq ⟨zero_le_one, le_rfl⟩, bornRadius, mul_one, Real.sin_pi]
    norm_num
  refine ⟨by rw [← h1, ← bornHeight_one_sub 1, sub_self], h1, fun s hs => ?_⟩
  have hm := strictMonoOn_bornHeight.monotoneOn
  rw [← bornHeight_one_sub ε]
  rcases le_total (1 / 2) s with h | h
  · exact hm h (show 1 / 2 ≤ 1 - ε by linarith) hs.2
  · rw [← bornHeight_one_sub s]
    exact hm (show 1 / 2 ≤ 1 - s by linarith) (show 1 / 2 ≤ 1 - ε by linarith) (by linarith [hs.1])

/-- A radial shift that multiplies by `d` makes an annulus born earlier. -/
theorem map_bornShape_shift {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 4)
    (j : (Fin m → ℕ) × (Fin m → ℕ)) {Φ : Fin m → ℝ × ℂ → ℝ × ℂ}
    (hΦ : ContDiff ℝ ∞ (Φ i)) {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hmul : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ ρ in 𝓝ˢ (Icc (3 / 4) (bornHeight ε)),
      Φ i (ρ, bornArc j i t) = (d * ρ, bornArc j i t))
    (hz : ∀ q, (Φ i q).2 = q.2) (hone : ∀ z, Φ i (1, z) = (1, z))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ ρ, deriv (fun x => (Φ i (x, bornArc j i t)).1) ρ ≠ 0) :
    map Φ (bornShape j i ε 1) = bornShape j i ε d := by
  obtain ⟨h0, h1, hle⟩ := bornHeight_ends hε hε'
  obtain ⟨hE, hEh⟩ := bornEnd_spec hd hd1
  set E := bornEnd d
  have hM : ∀ c, Differentiable ℝ (bornCurve j i ε c) := fun c =>
    (contDiff_bornCurve j i ε c).differentiable (by simp)
  have hΦd : Differentiable ℝ (Φ i) := hΦ.differentiable (by simp)
  have hΦM : Differentiable ℝ (Φ i ∘ bornCurve j i ε 1) := hΦd.comp (hM 1)
  have hεI : bornHeight ε ∈ Icc (3 / 4) (bornHeight ε) := ⟨le_bornHeight _, le_rfl⟩
  let g : ℝ → ℝ → ℝ := fun t x => (Φ i (x, bornArc j i t)).1
  have hpair : ∀ t x, Φ i (x, bornArc j i t) = (g t x, bornArc j i t) := fun t x =>
    Prod.ext rfl (hz _)
  have hgε : ∀ t ∈ Icc (0 : ℝ) 1, g t (bornHeight ε) = d * bornHeight ε := fun t ht => by
    simp only [g, (hmul t ht).self_of_nhdsSet _ hεI]
  have hg1 : ∀ t, g t 1 = 1 := fun t => by simp only [g, hone]
  have hgc : ∀ t, ContDiff ℝ ∞ (g t) := fun t =>
    (hΦ.comp (contDiff_id.prodMk contDiff_const)).fst
  have hg' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, 0 < deriv (g t) x := by
    intro t ht x
    have h34 : deriv (g t) (bornHeight ε) = d := by
      have hev : g t =ᶠ[𝓝 (bornHeight ε)] fun x => d * x := by
        filter_upwards [(hmul t ht).filter_mono (nhds_le_nhdsSet hεI)] with x hx
        simp only [g, hx]
      rw [hev.deriv_eq, ((hasDerivAt_id' (bornHeight ε)).const_mul d).deriv, mul_one]
    by_contra hx
    obtain ⟨y, -, hy⟩ := intermediate_value_uIcc (a := x) (b := bornHeight ε)
      ((hgc t).continuous_deriv (by simp)).continuousOn
      (show (0 : ℝ) ∈ uIcc (deriv (g t) x) (deriv (g t) (bornHeight ε)) from
        Icc_subset_uIcc ⟨not_lt.1 hx, h34.symm ▸ hd.le⟩)
    exact hne t ht y hy
  have hgd : ∀ t, Differentiable ℝ (g t) := fun t => (hgc t).differentiable (by simp)
  have hT0 : ∀ u, 1 - ε ≤ u → bornTime ε (1 - u) = 0 := fun u hu =>
    bornTime_of_le hε hε' (by linarith)
  have hT1 : ∀ u ≤ ε, bornTime ε (1 - u) = 1 := fun u hu => bornTime_of_ge hε (by linarith)
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rw [bornShape, bornInterval_one, map_arc _ _ _ _ hΦd (hM 1), bornShape, bornInterval,
    arc_Icc_split _ hε.le (show ε ≤ 1 - ε by linarith) (show 1 - ε ≤ 1 by linarith),
    arc_Icc_split _ (show 1 - E ≤ ε by linarith) (show ε ≤ 1 - ε by linarith)
      (show 1 - ε ≤ E by linarith)]
  refine congrArg₂ (· ∪ ·) (congrArg₂ (· ∪ ·) ?_ ?_) ?_
  · rw [arc_born_graph hΦM (hgd 1) (hg' 1 i1) (differentiable_const (bornArc j i 1)) one_pos hε
      (.inl ⟨rfl, by linarith⟩) (fun u hu => by
        simp only [Function.comp_apply, bornCurve, hT1 u hu.2, hpair]),
      arc_born_graph (c := d) (hM d) differentiable_id (fun x => by simp)
      (differentiable_const (bornArc j i 1)) hd (show 1 - E < ε by linarith)
      (.inl ⟨rfl, by linarith⟩) (fun u hu => by simp only [bornCurve, hT1 u hu.2, id])]
    simp only [id, one_mul, sub_zero, sub_sub_cancel, bornHeight_one_sub, h1, hg1, hEh,
      hgε 1 i1]
  · refine arc_congr i hΦM (hM d) (by linarith) fun u hu => ?_
    have hu' : 1 - u ∈ Icc ε (1 - ε) := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    simp only [Function.comp_apply, bornCurve, one_mul]
    exact (hmul _ (bornTime_mem hε hε' _)).self_of_nhdsSet _ ⟨le_bornHeight _, hle _ hu'⟩
  · rw [arc_born_graph hΦM (hgd 0) (hg' 0 i0) (differentiable_const (bornArc j i 0)) one_pos
      (show 1 - ε < 1 by linarith) (.inr ⟨rfl, by linarith⟩) (fun u hu => by
        simp only [Function.comp_apply, bornCurve, hT0 u hu.1, hpair]),
      arc_born_graph (c := d) (hM d) differentiable_id (fun x => by simp)
      (differentiable_const (bornArc j i 0)) hd (show 1 - ε < E by linarith)
      (.inr ⟨rfl, by linarith⟩) (fun u hu => by simp only [bornCurve, hT0 u hu.1, id])]
    simp only [id, one_mul, sub_self, sub_sub_cancel, bornHeight_one_sub, h0, hg1, hEh,
      hgε 0 i0]

/-- The braiding motion carries a born annulus to the exchanged one, followed by two moving
strands. -/
theorem map_bornShape_braid {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 4)
    (j j' : (Fin m → ℕ) × (Fin m → ℕ)) {Φ : Fin m → ℝ × ℂ → ℝ × ℂ}
    (hΦ : Differentiable ℝ (Φ i)) (hz : ∀ q, (Φ i q).1 = q.1)
    (hswap : ∀ t ∈ Icc (0 : ℝ) 1, ∀ ρ ∈ Icc (3 / 16 : ℝ) (1 / 2),
      Φ i (ρ, bornArc j i t) = (ρ, bornArc j' i t))
    {c : ℝ} (hc : c ∈ Icc (1 / 4 : ℝ) (1 / 2)) :
    map Φ (bornShape j i ε c) = arc i (bornCurve j' i ε c) (bornInterval (2 * c)) ∪
      graph i (fun ρ => (Φ i (ρ, (Strand.newPos j i).point)).2) 1 (Icc (1 / 2) 1) ∪
      graph i (fun ρ => (Φ i (ρ, (Strand.newNeg j i).point)).2) (-1) (Icc (1 / 2) 1) := by
  have hc0 : 0 < c := by linarith [hc.1]
  obtain ⟨hE, hEh⟩ := bornEnd_spec hc0 (show c ≤ 1 by linarith [hc.2])
  obtain ⟨hE', hEh'⟩ := bornEnd_spec (c := 2 * c) (by linarith) (show 2 * c ≤ 1 by linarith [hc.2])
  have hlt : bornEnd (2 * c) < bornEnd c := by
    refine (strictMonoOn_bornHeight.lt_iff_lt (show 1 / 2 ≤ bornEnd (2 * c) by linarith)
      (show 1 / 2 ≤ bornEnd c by linarith)).1 ?_
    nlinarith
  rw [bornShape, map_arc _ _ _ _ hΦ ((contDiff_bornCurve j i ε c).differentiable (by simp)),
    bornInterval, arc_Icc_split _ (show 1 - bornEnd c ≤ 1 - bornEnd (2 * c) by linarith)
      (show 1 - bornEnd (2 * c) ≤ bornEnd (2 * c) by linarith) hlt.le, ← bornInterval]
  set M := Φ i ∘ bornCurve j i ε c
  have hM : Differentiable ℝ M :=
    hΦ.comp ((contDiff_bornCurve j i ε c).differentiable (by simp))
  have hw : ∀ P : ℂ, Differentiable ℝ fun ρ => (Φ i (ρ, P)).2 := fun P =>
    (hΦ.comp (differentiable_id.prodMk (differentiable_const P))).snd
  have e1 : arc i M (Icc (1 - bornEnd c) (1 - bornEnd (2 * c))) =
      graph i (fun ρ => (Φ i (ρ, (Strand.newNeg j i).point)).2) (-1) (Icc (1 / 2) 1) := by
    rw [arc_born_graph hM differentiable_id (fun x => by simp) (hw (Strand.newNeg j i).point) hc0
      (show 1 - bornEnd c < 1 - bornEnd (2 * c) by linarith) (.inl ⟨rfl, by linarith⟩)
      fun u hu => by
        simp only [M, Function.comp_apply, bornCurve, id]
        rw [bornTime_of_ge hε (by linarith [hu.2]), (bornArc_ends j i).2]
        exact Prod.ext (hz _) rfl]
    simp only [id, sub_sub_cancel, hEh]
    rw [show c * bornHeight (bornEnd (2 * c)) = 1 / 2 by linarith,
      uIcc_of_ge (by norm_num : (1 / 2 : ℝ) ≤ 1)]
  have e3 : arc i M (Icc (bornEnd (2 * c)) (bornEnd c)) =
      graph i (fun ρ => (Φ i (ρ, (Strand.newPos j i).point)).2) 1 (Icc (1 / 2) 1) := by
    rw [arc_born_graph hM differentiable_id (fun x => by simp) (hw (Strand.newPos j i).point) hc0
      hlt (.inr ⟨rfl, by linarith⟩)
      fun u hu => by
        simp only [M, Function.comp_apply, bornCurve, id]
        rw [bornTime_of_le hε hε' (by linarith [hu.1]), (bornArc_ends j i).1]
        exact Prod.ext (hz _) rfl]
    simp only [id, bornHeight_one_sub, hEh]
    rw [show c * bornHeight (bornEnd (2 * c)) = 1 / 2 by linarith,
      uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
  have e2 : arc i M (bornInterval (2 * c)) = arc i (bornCurve j' i ε c) (bornInterval (2 * c)) := by
    refine arc_congr i hM ((contDiff_bornCurve j' i ε c).differentiable (by simp))
      (by linarith) fun u hu => ?_
    have h := (mem_bornInterval (c := 2 * c) (by linarith) (by linarith [hc.2]) u).1 hu
    simp only [M, Function.comp_apply, bornCurve]
    exact hswap _ (bornTime_mem hε hε' _) _
      ⟨by nlinarith [le_bornHeight (1 - u), hc.1], by linarith⟩
  rw [e1, e2, e3]
  ext q
  simp only [mem_union]
  tauto

/-- Strands of two further pairs are the old ones and the four new ones. -/
theorem strands_pairs (w : Strand (addPair (addPair k i) i) → ℝ → ℂ) (J : Set ℝ) :
    strands _ w J = strands k (fun a => w (Strand.old i (Strand.old i a))) J ∪
      graph i (w (Strand.old i (Strand.newPos k i))) 1 J ∪
      graph i (w (Strand.old i (Strand.newNeg k i))) (-1) J ∪
      graph i (w (Strand.newPos (addPair k i) i)) 1 J ∪
      graph i (w (Strand.newNeg (addPair k i) i)) (-1) J := by
  have hdir : ∀ a : Strand k, (Strand.old i (Strand.old i a)).1 = a.1 ∧
      (Strand.old i (Strand.old i a)).direction = a.direction := fun a =>
    ⟨((Strand.old_spec _ i _).1).trans (Strand.old_spec k i a).1,
      ((Strand.old_spec _ i _).2.2).trans (Strand.old_spec k i a).2.2⟩
  ext q
  simp only [strands_eq_iUnion, mem_union, mem_iUnion]
  constructor
  · rintro ⟨a, ha⟩
    rcases Strand.old_old_or_new k i a with ⟨b, rfl⟩ | rfl | rfl | rfl | rfl
    · refine .inl (.inl (.inl (.inl ⟨b, ?_⟩)))
      rwa [(hdir b).1, (hdir b).2] at ha
    exacts [.inl (.inl (.inl (.inr ha))), .inl (.inl (.inr ha)), .inl (.inr ha), .inr ha]
  · rintro ((((⟨b, hb⟩ | h) | h) | h) | h)
    · refine ⟨Strand.old i (Strand.old i b), ?_⟩
      rwa [(hdir b).1, (hdir b).2]
    exacts [⟨Strand.old i (Strand.newPos k i), h⟩, ⟨Strand.old i (Strand.newNeg k i), h⟩,
      ⟨Strand.newPos (addPair k i) i, h⟩, ⟨Strand.newNeg (addPair k i) i, h⟩]

/-- Where the radius of the old strands with two born annuli is stationary, they run backwards
along the middles of the arcs. -/
theorem pairsShape_middle {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 4) {r c c' : ℝ} (hc : c ≠ 0)
    (hc' : c' ≠ 0) {j : Fin m} {p v : ℝ × ℂ} (h : (j, p, v) ∈ pairsShape k i ε r c c')
    (h0 : v.1 = 0) :
    j = i ∧ ∃ b : (Fin m → ℕ) × (Fin m → ℕ), (b = k ∨ b = addPair k i) ∧
      p.2 = bornArc b i (1 / 2) ∧ ∃ s : ℝ, s ≠ 0 ∧ v.2 = s • deriv (bornArc b i) (1 / 2) := by
  have key : ∀ (b : (Fin m → ℕ) × (Fin m → ℕ)) (d u s : ℝ), d ≠ 0 → 0 < s →
      (s • deriv (bornCurve b i ε d) u).1 = 0 →
      (bornCurve b i ε d u).2 = bornArc b i (1 / 2) ∧
        ∃ s' : ℝ, s' ≠ 0 ∧
          (s • deriv (bornCurve b i ε d) u).2 = s' • deriv (bornArc b i) (1 / 2) := by
    intro b d u s hd hs h0
    simp only [Prod.smul_fst, smul_eq_mul, mul_eq_zero, hs.ne', false_or] at h0
    obtain ⟨h1, h2⟩ := bornCurve_middle b hε hε' hd h0
    exact ⟨h1, -s, neg_ne_zero.2 hs.ne', by rw [Prod.smul_snd, h2, smul_neg, neg_smul]⟩
  rcases h with (⟨a, ρ, -, s, hs, e⟩ | ⟨u, -, s, hs, e⟩) | ⟨u, -, s, hs, e⟩ <;>
    simp only [Prod.mk.injEq] at e <;> obtain ⟨hji, rfl, rfl⟩ := e
  · simp [hs.ne', a.direction_ne_zero] at h0
  · obtain ⟨h1, h2⟩ := key k c u s hc hs h0
    exact ⟨hji, k, .inl rfl, h1, h2⟩
  · obtain ⟨h1, h2⟩ := key (addPair k i) c' u s hc' hs h0
    exact ⟨hji, addPair k i, .inr rfl, h1, h2⟩

/-- A map of the pairs that keeps the radius: its differential. -/
theorem fderiv_fibre {f : ℝ × ℂ → ℝ × ℂ} (hf : Differentiable ℝ f) (hz : ∀ q, (f q).1 = q.1)
    (p v : ℝ × ℂ) :
    (fderiv ℝ f p v).1 = v.1 ∧
      (fderiv ℝ f p ((0 : ℝ), v.2)).2 = fderiv ℝ (fun z => (f (p.1, z)).2) p.2 v.2 := by
  constructor
  · have h := (hf p).hasFDerivAt.fst
    rw [show (fun q => (f q).1) = Prod.fst from funext hz] at h
    exact DFunLike.congr_fun (h.unique hasFDerivAt_fst) v
  · have h := ((hf (p.1, p.2)).hasFDerivAt.comp p.2 (f := fun z : ℂ => (p.1, z))
      ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))).snd
    rw [show fderiv ℝ (fun z => (f (p.1, z)).2) p.2 = _ from h.fderiv]
    rfl

variable (k i) in
/-- **The braiding motion.**  A family of the pairs that keeps the radius, is supported in the
shell, is the identity near the old strands and exchanges the arcs at the lower radii. -/
theorem exists_braidMotion :
    ∃ Ψ : ℝ → ℝ × ℂ → ℝ × ℂ, Manifold.IsSupportedFamily (Ioo (1 / 8 : ℝ) 1 ×ˢ univ) Ψ ∧
      (∀ τ q, (Ψ τ q).1 = q.1) ∧
      (∀ a : Strand k, a.1 = i → ∀ τ ρ, Ψ τ =ᶠ[𝓝 (ρ, a.point)] id) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ ρ ∈ Icc (3 / 16 : ℝ) (1 / 2),
        Ψ 1 (ρ, bornArc k i t) = (ρ, bornArc (addPair k i) i t) ∧
          Ψ 1 (ρ, bornArc (addPair k i) i t) = (ρ, bornArc k i t)) ∧
      (∀ τ ρ z, ‖z‖ < 1 → ‖(Ψ τ (ρ, z)).2‖ < 1) ∧
      ∀ τ ρ b, b = k ∨ b = addPair k i →
        (fderiv ℝ (fun z => (Ψ τ (ρ, z)).2) (bornArc b i (1 / 2))
          (deriv (bornArc b i) (1 / 2))).re ≠ 0 := by
  obtain ⟨G, hG, hswap, hre⟩ := exists_arcExchange k i
  let β : ℝ → ℝ := fun ρ => Real.smoothTransition ((ρ - 9 / 64) * 64) *
    Real.smoothTransition ((15 / 16 - ρ) * (8 / 3))
  have hβ : ContDiff ℝ ∞ β :=
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).mul
      contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).mul contDiff_const))
  have hβ0 : ∀ ρ ∉ Icc (9 / 64 : ℝ) (15 / 16), β ρ = 0 := by
    intro ρ hρ
    rcases not_and_or.1 hρ with h | h
    · simp [β, Real.smoothTransition.zero_of_nonpos
        (show (ρ - 9 / 64) * 64 ≤ 0 by linarith [not_le.1 h])]
    · simp [β, Real.smoothTransition.zero_of_nonpos
        (show (15 / 16 - ρ) * (8 / 3) ≤ 0 by linarith [not_le.1 h])]
  have hβ1 : ∀ ρ ∈ Icc (3 / 16 : ℝ) (1 / 2), β ρ = 1 := fun ρ hρ => by
    simp [β, Real.smoothTransition.one_of_one_le
      (show 1 ≤ (ρ - 9 / 64) * 64 by linarith [hρ.1]),
      Real.smoothTransition.one_of_one_le
      (show 1 ≤ (15 / 16 - ρ) * (8 / 3) by linarith [hρ.2])]
  refine ⟨_, (hG.fibre_snd hβ isCompact_Icc
    (Icc_subset_Ioo (show (1 / 8 : ℝ) < 9 / 64 by norm_num) (by norm_num)) hβ0).mono
    (prod_mono le_rfl (subset_univ _)), fun _ _ => rfl, fun a ha τ ρ => ?_,
    fun t ht ρ hρ => ?_, fun τ ρ z hz => ?_, fun τ ρ b hb => ?_⟩
  · obtain ⟨-, -, -, C, hC, hCO, hid⟩ := hG
    filter_upwards [continuous_snd.continuousAt.eventually_mem (show Cᶜ ∈ 𝓝 ((ρ, a.point) : ℝ × ℂ).2
      from hC.isClosed.isOpen_compl.mem_nhds fun h => (hCO h).2 ⟨a, ha, rfl⟩)] with q hq
    exact Prod.ext rfl (hid _ q.2 hq)
  · simp only [hβ1 ρ hρ, mul_one, (hswap t ht).1, (hswap t ht).2, and_self]
  · by_cases h : z ∈ ball (0 : ℂ) 1 \ oldPlaces k i
    · exact mem_ball_zero_iff.1 (hG.mapsTo _ h).1
    · simpa only [hG.eq_of_notMem _ h] using hz
  · show (fderiv ℝ (G (τ * β ρ)) _ _).re ≠ 0
    rcases hb with rfl | rfl
    exacts [(hre _).1, (hre _).2]

end Shape

end Lasagna

end
