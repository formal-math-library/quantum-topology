/-
Surfaces of link cobordisms with two orientations.
-/
import Canon.Knot.CobordismCylinder
import Canon.Knot.CobordismStack
import Canon.Lemmas.Knot.Cobordism.Opposite
import Canon.Lemmas.Knot.Cobordism.TrackOrientation
import Canon.Lemmas.Knot.Isotopy

/-!
# Two orientations of one surface

Two link cobordisms with the same points orient one surface.  The points at which they disagree
are open and closed in it, so they give a colour of the surface; at the ends it says which
components of the links are run backwards.  Conversely every colour gives a cobordism with the
same points between the links with these components reversed.  So a cobordism with the points of
a stack is, up to isotopy, a stack, and one with the points of a cylinder is a cylinder.

## Main definitions

* `Knot.orientationTurn`: whether the second orientation is opposite to the first at a point.
* `Knot.LinkCobordism.recoloured`: a cobordism with the orientation turned along a colour.

## Main results

* `Knot.LinkCobordism.orientationTurn_bottom`, `Knot.LinkCobordism.orientationTurn_top`;
* `Knot.LinkCobordism.eq_of_isPreconnected_bottom_top`: connected components keep the colour;
* `Knot.LinkCobordism.exists_isotopicB_of_carrier`: transport along an isotopy;
* `Knot.LinkCobordism.exists_stack_of_carrier`: cutting at the middle level of a stack;
* `Knot.LinkCobordism.isotopicB_cylinder_of_carrier`: cylinders.
-/

open scoped Manifold ContDiff Topology

open Filter Set

noncomputable section

namespace Knot

section Forms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
  {c c' c'' : E → (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)} {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → E} {r : ℝ × ℝ}

/-- A pair of forms, with the first form negated if `b`. -/
def turnCoframe (b : Bool) (ab : (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)) : (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ) :=
  bif b then (-ab.1, ab.2) else ab

/-- Turning a pair of forms changes the sign of its exterior product. -/
theorem wedge_turnCoframe (b : Bool) (ab : (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)) (u w : E) :
    wedge (turnCoframe b ab) u w = (bif b then -1 else 1) * wedge ab u w := by
  cases b
  · exact (one_mul _).symm
  · simp [turnCoframe, wedge_neg_fst]

/-- Whether the pair of forms `c'` orients the piece of surface at `p` against `c`: it is
negative on a parametrization on which `c` is positive. -/
def orientationTurn (S : Set E) (c c' : E → (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)) (p : E) : Bool :=
  open Classical in
  decide (∃ V φ r, IsPositiveChart S c V φ ∧ r ∈ V ∧ φ r = p ∧
    wedge (c' p) (fderiv ℝ φ r (1, 0)) (fderiv ℝ φ r (0, 1)) < 0)

/-- The turn may be read in any positive parametrization. -/
theorem IsPositiveChart.orientationTurn_eq_true (hφ : IsPositiveChart S c V φ) (hr : r ∈ V) :
    orientationTurn S c c' (φ r) = true ↔
      wedge (c' (φ r)) (fderiv ℝ φ r (1, 0)) (fderiv ℝ φ r (0, 1)) < 0 := by
  classical
  rw [orientationTurn, decide_eq_true_iff]
  refine ⟨?_, fun h => ⟨V, φ, r, hφ, hr, rfl, h⟩⟩
  rintro ⟨W, ξ, q, hξ, hq, hqr, h⟩
  obtain ⟨a, b, c₁, d, hdet, e1, e2⟩ := hξ.exists_fderiv_eq hφ hq hr hqr
  rw [e1, e2] at h
  simp only [wedge, map_add, map_smul, smul_eq_mul] at h ⊢
  nlinarith

/-- A pair of forms that orients the surface vanishes on no positive parametrization. -/
theorem IsPositiveChart.wedge_ne_zero_of_cover (hφ : IsPositiveChart S c V φ) (hr : r ∈ V)
    (hc' : ∀ p ∈ S, ∃ W ξ, IsPositiveChart S c' W ξ ∧ p ∈ ξ '' W) :
    wedge (c' (φ r)) (fderiv ℝ φ r (1, 0)) (fderiv ℝ φ r (0, 1)) ≠ 0 := by
  obtain ⟨W, ξ, hξ, q, hq, hqr⟩ := hc' (φ r) (hφ.mapsTo hr)
  obtain ⟨m, hm⟩ := hφ.exists_wedge_eq_mul (hξ.differentiableAt hq)
    (mem_of_superset (hξ.isOpen.mem_nhds hq) fun _ hx => hξ.mapsTo hx) hr hqr
  have h := hξ.wedge_pos hq
  rw [hqr, hm] at h
  exact right_ne_zero_of_mul h.ne'

/-- The turn is the Boolean by which the second pair must be turned to be positive. -/
theorem IsPositiveChart.orientationTurn_eq (hφ : IsPositiveChart S c V φ) (hr : r ∈ V) {b : Bool}
    (h : 0 < wedge (turnCoframe b (c' (φ r))) (fderiv ℝ φ r (1, 0)) (fderiv ℝ φ r (0, 1))) :
    orientationTurn S c c' (φ r) = b := by
  rw [wedge_turnCoframe] at h
  cases b
  · rw [cond_false, one_mul] at h
    exact Bool.eq_false_iff.2 fun ht => lt_asymm h ((hφ.orientationTurn_eq_true hr).1 ht)
  · rw [cond_true, neg_one_mul, neg_pos] at h
    exact (hφ.orientationTurn_eq_true hr).2 h

/-- The second pair, turned by the turn, is positive where the first is. -/
theorem IsPositiveChart.wedge_turn_pos (hφ : IsPositiveChart S c V φ) (hr : r ∈ V)
    (hc' : ∀ p ∈ S, ∃ W ξ, IsPositiveChart S c' W ξ ∧ p ∈ ξ '' W) :
    0 < wedge (turnCoframe (orientationTurn S c c' (φ r)) (c' (φ r)))
      (fderiv ℝ φ r (1, 0)) (fderiv ℝ φ r (0, 1)) := by
  rw [wedge_turnCoframe]
  cases ht : orientationTurn S c c' (φ r)
  · rw [cond_false, one_mul]
    exact (lt_or_gt_of_ne (hφ.wedge_ne_zero_of_cover hr hc')).resolve_left fun h =>
      Bool.false_ne_true (ht.symm.trans ((hφ.orientationTurn_eq_true hr).2 h))
  · rw [cond_true, neg_one_mul, neg_pos]
    exact (hφ.orientationTurn_eq_true hr).1 ht

/-- The turn is locally constant on the surface. -/
theorem continuousOn_orientationTurn
    (hc : ∀ p ∈ S, ∃ W ξ, IsPositiveChart S c W ξ ∧ p ∈ ξ '' W)
    (hc' : ∀ p ∈ S, ∃ W ξ, IsPositiveChart S c' W ξ ∧ p ∈ ξ '' W) :
    ContinuousOn (orientationTurn S c c') S := by
  classical
  intro p hp
  obtain ⟨V, φ, hφ, r, hr, rfl⟩ := hc p hp
  obtain ⟨W, ξ, hξ, q, hq, hqr⟩ := hc' (φ r) hp
  -- the parameters of the nearby points in the parametrization `ξ`
  let g : ℝ × ℝ → E := fun x => if x ∈ V then φ x else φ r
  have hg : g =ᶠ[𝓝 r] φ := by
    filter_upwards [hφ.isOpen.mem_nhds hr] with x hx
    exact if_pos hx
  have hgS : ∀ x, g x ∈ S := fun x => by
    simp only [g]
    split_ifs with h
    · exact hφ.mapsTo h
    · exact hp
  obtain ⟨w, hwt, hw⟩ := LinkCobordism.exists_param_tendsto hξ
    ((hφ.differentiableAt hr).continuousAt.congr hg.symm) hgS hq (hg.self_of_nhds.trans hqr.symm)
  -- a fixed pair of forms gives continuous functions
  have hcont : ∀ {χ : ℝ × ℝ → E} {U : Set (ℝ × ℝ)} {x : ℝ × ℝ}, IsOpen U →
      ContDiffOn ℝ ∞ χ U → x ∈ U → ContinuousAt (fun y =>
        wedge (c' (φ r)) (fderiv ℝ χ y (1, 0)) (fderiv ℝ χ y (0, 1))) x := by
    intro χ U x hU hχ hx
    have hd : ∀ v, ContinuousAt (fun y => fderiv ℝ χ y v) x := fun v =>
      ((hχ.continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt (hU.mem_nhds hx)).clm_apply
        continuousAt_const
    simp only [wedge]
    exact (((c' (φ r)).1.continuous.continuousAt.comp (hd _)).mul
      ((c' (φ r)).2.continuous.continuousAt.comp (hd _))).sub
        (((c' (φ r)).1.continuous.continuousAt.comp (hd _)).mul
          ((c' (φ r)).2.continuous.continuousAt.comp (hd _)))
  set A := fun y => wedge (c' (φ r)) (fderiv ℝ φ y (1, 0)) (fderiv ℝ φ y (0, 1))
  set B := fun y => wedge (c' (φ r)) (fderiv ℝ ξ y (1, 0)) (fderiv ℝ ξ y (0, 1))
  have hB : 0 < B q := by
    simpa only [B, hqr] using hξ.wedge_pos hq
  have hA : A r ≠ 0 := hφ.wedge_ne_zero_of_cover hr hc'
  have hsame : ∀ᶠ x in 𝓝 r, 0 < A x * A r ∧ 0 < B (w x) :=
    (((hcont hφ.isOpen hφ.contDiffOn hr).mul_const (A r)).eventually_const_lt
      (mul_self_pos.2 hA)).and
      (((hcont hξ.isOpen hξ.contDiffOn hq).tendsto.comp hwt).eventually_const_lt hB)
  have key : ∀ᶠ x in 𝓝 r,
      orientationTurn S c c' (φ x) = orientationTurn S c c' (φ r) := by
    filter_upwards [hφ.isOpen.mem_nhds hr, hw, hg, hsame] with x hx hwx hgx hx'
    obtain ⟨m, hm⟩ := hξ.exists_wedge_eq_mul (hφ.differentiableAt hx)
      (mem_of_superset (hφ.isOpen.mem_nhds hx) fun _ hy => hφ.mapsTo hy) hwx.1
      (hgx.symm.trans hwx.2.symm)
    refine Bool.eq_iff_iff.2 ?_
    rw [hφ.orientationTurn_eq_true hx, hφ.orientationTurn_eq_true hr, hm (c' (φ x))]
    have hP := hξ.wedge_pos hwx.1
    rw [hwx.2, hgx] at hP
    change _ ↔ A r < 0
    have hAm : A x = m * B (w x) := hm (c' (φ r))
    rw [mul_neg_iff]
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact absurd hP h.not_gt
      · by_contra hle
        nlinarith [mul_neg_of_neg_of_pos h hx'.2, lt_of_le_of_ne (not_lt.1 hle) hA.symm]
    · intro h
      refine Or.inr ⟨?_, hP⟩
      by_contra hle
      nlinarith [mul_nonneg (not_lt.1 hle) hx'.2.le]
  obtain ⟨N, hN, hNo, hrN⟩ := _root_.eventually_nhds_iff.1 (key.and (hφ.isOpen.mem_nhds hr))
  obtain ⟨U, hU, hUe⟩ := hφ.exists_isOpen_image (fun x hx => (hN x hx).2) hNo
  refine (continuousWithinAt_const (b := orientationTurn S c c' (φ r))).congr_of_eventuallyEq ?_
    rfl
  have hrU : φ r ∈ U := (hUe.subset ⟨r, hrN, rfl⟩).2
  filter_upwards [inter_mem_nhdsWithin S (hU.mem_nhds hrU)] with y hy
  obtain ⟨x, hx, rfl⟩ := hUe.superset hy
  exact (hN x hx).1

/-- Two pairs of forms with the same turn against a third have the same positive
parametrizations. -/
theorem IsPositiveChart.of_orientationTurn_eq
    (hc : ∀ p ∈ S, ∃ W ξ, IsPositiveChart S c W ξ ∧ p ∈ ξ '' W)
    (hc' : ∀ p ∈ S, ∃ W ξ, IsPositiveChart S c' W ξ ∧ p ∈ ξ '' W)
    (hc'' : ∀ p ∈ S, ∃ W ξ, IsPositiveChart S c'' W ξ ∧ p ∈ ξ '' W)
    (h : ∀ p ∈ S, orientationTurn S c c' p = orientationTurn S c c'' p)
    (hφ : IsPositiveChart S c' V φ) : IsPositiveChart S c'' V φ := by
  refine ⟨hφ.isOpen, hφ.contDiffOn, hφ.injOn, fun _ hV' ho => hφ.exists_isOpen_image hV' ho,
    fun x hx => ?_⟩
  obtain ⟨W, ξ, hξ, q, hq, hqx⟩ := hc (φ x) (hφ.mapsTo hx)
  obtain ⟨m, hm⟩ := hξ.exists_wedge_eq_mul (hφ.differentiableAt hx)
    (mem_of_superset (hφ.isOpen.mem_nhds hx) fun _ hy => hφ.mapsTo hy) hq hqx.symm
  have h1 := hξ.wedge_turn_pos hq hc'
  have h2 := hξ.wedge_turn_pos hq hc''
  have hp := hφ.wedge_pos hx
  rw [hm] at hp ⊢
  rw [hqx, wedge_turnCoframe] at h1 h2
  rw [← h _ (hφ.mapsTo hx)] at h2
  cases ht : orientationTurn S c c' (φ x) <;>
    simp only [ht, cond_true, cond_false, one_mul, neg_one_mul, neg_pos] at h1 h2
  · exact mul_pos ((mul_pos_iff_of_pos_right h1).1 hp) h2
  · rcases mul_pos_iff.1 hp with h' | h'
    · exact absurd h1 h'.2.not_gt
    · exact mul_pos_of_neg_of_neg h'.1 h2

/-- A pair turned from a positive one has that turn. -/
theorem orientationTurn_turnCoframe
    (hc : ∀ p ∈ S, ∃ W ξ, IsPositiveChart S c W ξ ∧ p ∈ ξ '' W) {p : E} (hp : p ∈ S) {b : Bool}
    (h : c' p = turnCoframe b (c p)) : orientationTurn S c c' p = b := by
  obtain ⟨W, ξ, hξ, q, hq, rfl⟩ := hc p hp
  refine hξ.orientationTurn_eq hq ?_
  rw [h, wedge_turnCoframe, wedge_turnCoframe]
  cases b <;> simpa using hξ.wedge_pos hq

end Forms

/-- Turning the coframe of a collar reverses its velocity. -/
theorem turnCoframe_collarCoframe (b : Bool) (v : EuclideanSpace ℝ (Fin 3)) :
    turnCoframe b (collarCoframe v) = collarCoframe (bif b then -v else v) := by
  cases b
  · rfl
  · exact (collarCoframe_neg v).symm

/-- Rescaling commutes with turning. -/
theorem rescaleCoframe_turnCoframe (a : ℝ) (b : Bool)
    (ab : ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ)) :
    rescaleCoframe a (turnCoframe b ab) = turnCoframe b (rescaleCoframe a ab) := by
  cases b
  · rfl
  · refine Prod.ext ?_ rfl
    exact ContinuousLinearMap.neg_comp _ _

/-- The velocity of a link with components reversed. -/
theorem deriv_reorient_flip {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (a : Fin n → Bool) (i : Fin n)
    (s : ℝ) : deriv (L.reorient a i) (Link.flip (a i) s) =
      bif a i then -deriv (L i) s else deriv (L i) s := by
  have h : L.reorient a i = fun t => L i (Link.flip (a i) t) := rfl
  rw [h]
  cases a i
  · rfl
  · simp [Link.flip, deriv_comp_neg]

namespace LinkCobordism

variable {n m : ℕ} {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {M : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
  {a : Fin n → Bool} {b : Fin m → Bool}

/-- Every point of a cobordism with the given points lies in a positive parametrization. -/
theorem exists_chart_of_carrier {n' m' : ℕ}
    {L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n'}
    {M' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m'}
    (T : LinkCobordism L' M') {C : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
    (h : T.carrier = C) :
    ∀ p ∈ C, ∃ W ξ, IsPositiveChart C T.coframe W ξ ∧ p ∈ ξ '' W :=
  h ▸ T.exists_chart'

/-- The turn against the collar of a link at a height where both pairs of forms are collars. -/
theorem orientationTurn_collar {C : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
    {c c' : EuclideanSpace ℝ (Fin 3) × ℝ →
    ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ)}
    (hc : ∀ p ∈ C, ∃ W ξ, IsPositiveChart C c W ξ ∧ p ∈ ξ '' W) (a : Fin n → Bool) (i : Fin n)
    (s t : ℝ) (hmem : ∀ᶠ u in 𝓝 t, ∀ x ∈ L.carrier, (x, u) ∈ C)
    (hct : c (L i s, t) = collarCoframe (deriv (L i) s))
    (hct' : c' (L.reorient a i (Link.flip (a i) s), t) =
      collarCoframe (deriv (L.reorient a i) (Link.flip (a i) s))) :
    orientationTurn C c c' (L i s, t) = a i := by
  refine orientationTurn_turnCoframe hc
    (hmem.self_of_nhds _ (mem_iUnion.2 ⟨i, s, rfl⟩)) ?_
  have e : L.reorient a i (Link.flip (a i) s) = L i s := by
    rw [Link.reorient_apply]
    cases a i <;> simp [Link.flip]
  rw [e] at hct'
  rw [hct', hct, turnCoframe_collarCoframe, deriv_reorient_flip]

/-- At the bottom the turn says which components are reversed. -/
theorem orientationTurn_bottom (S : LinkCobordism L M)
    (S' : LinkCobordism (L.reorient a) (M.reorient b)) (i : Fin n) (s : ℝ) :
    orientationTurn S.carrier S.coframe S'.coframe (L i s, 0) = a i := by
  obtain ⟨ε, hε, h⟩ := S.bottom'
  obtain ⟨ε', hε', h'⟩ := S'.bottom'
  refine orientationTurn_collar S.exists_chart' a i s 0 ?_ ((h 0 hε).2 i s)
    ((h' 0 hε').2 i _)
  filter_upwards [eventually_lt_nhds hε] with u hu x hx using ((h u hu).1 x).2 hx

/-- At the top the turn says which components are reversed. -/
theorem orientationTurn_top (S : LinkCobordism L M)
    (S' : LinkCobordism (L.reorient a) (M.reorient b)) (j : Fin m) (s : ℝ) :
    orientationTurn S.carrier S.coframe S'.coframe (M j s, 1) = b j := by
  obtain ⟨ε, hε, h⟩ := S.top'
  obtain ⟨ε', hε', h'⟩ := S'.top'
  refine orientationTurn_collar S.exists_chart' b j s 1 ?_ ((h 1 (sub_lt_self _ hε)).2 j s)
    ((h' 1 (sub_lt_self _ hε')).2 j _)
  filter_upwards [eventually_gt_nhds (show 1 - ε < 1 from sub_lt_self _ hε)] with u hu x hx
    using ((h u hu).1 x).2 hx

/-- The turn between two cobordisms with the same points is locally constant. -/
theorem continuousOn_turn (S : LinkCobordism L M)
    {S' : LinkCobordism (L.reorient a) (M.reorient b)} (h : S'.carrier = S.carrier) :
    ContinuousOn (orientationTurn S.carrier S.coframe S'.coframe) S.carrier :=
  continuousOn_orientationTurn S.exists_chart' (S'.exists_chart_of_carrier h)

/-- A connected piece that joins components at the two ends has reversed both or none. -/
theorem eq_of_isPreconnected_bottom_top (S : LinkCobordism L M)
    {S' : LinkCobordism (L.reorient a) (M.reorient b)} (h : S'.carrier = S.carrier)
    {C : Set (EuclideanSpace ℝ (Fin 3) × ℝ)} (hC : IsPreconnected C) (hCS : C ⊆ S.carrier)
    {i : Fin n} {j : Fin m}
    {s u : ℝ} (hi : (L i s, 0) ∈ C) (hj : (M j u, 1) ∈ C) : a i = b j := by
  rw [← orientationTurn_bottom S S' i s, ← orientationTurn_top S S' j u]
  exact hC.constant ((S.continuousOn_turn h).mono hCS) hi hj

/-- A connected piece that joins components at the bottom has reversed both or none. -/
theorem eq_of_isPreconnected_bottom (S : LinkCobordism L M)
    {S' : LinkCobordism (L.reorient a) (M.reorient b)} (h : S'.carrier = S.carrier)
    {C : Set (EuclideanSpace ℝ (Fin 3) × ℝ)} (hC : IsPreconnected C) (hCS : C ⊆ S.carrier)
    {i i' : Fin n}
    {s s' : ℝ} (hi : (L i s, 0) ∈ C) (hi' : (L i' s', 0) ∈ C) : a i = a i' := by
  rw [← orientationTurn_bottom S S' i s, ← orientationTurn_bottom S S' i' s']
  exact hC.constant ((S.continuousOn_turn h).mono hCS) hi hi'

/-- A connected piece that joins components at the top has reversed both or none. -/
theorem eq_of_isPreconnected_top (S : LinkCobordism L M)
    {S' : LinkCobordism (L.reorient a) (M.reorient b)} (h : S'.carrier = S.carrier)
    {C : Set (EuclideanSpace ℝ (Fin 3) × ℝ)} (hC : IsPreconnected C) (hCS : C ⊆ S.carrier)
    {j j' : Fin m}
    {u u' : ℝ} (hj : (M j u, 1) ∈ C) (hj' : (M j' u', 1) ∈ C) : b j = b j' := by
  rw [← orientationTurn_top S S' j u, ← orientationTurn_top S S' j' u']
  exact hC.constant ((S.continuousOn_turn h).mono hCS) hj hj'

section Recoloured

variable (S : LinkCobordism L M) (χ : EuclideanSpace ℝ (Fin 3) × ℝ → Bool)
  (hχ : ContinuousOn χ S.carrier)
  (hbot : ∀ i s, χ (L i s, 0) = a i) (htop : ∀ j s, χ (M j s, 1) = b j)

/-- The cobordism with the points of `S` and its orientation turned where the colour `χ` is
true. -/
def recoloured : LinkCobordism (L.reorient a) (M.reorient b) where
  carrier := S.carrier
  coframe p := turnCoframe (χ p) (S.coframe p)
  exists_chart' := by
    intro p hp
    obtain ⟨V, φ, hφ, r, hr, hrp⟩ := S.exists_chart' p hp
    have ho : IsOpen (V ∩ (χ ∘ φ) ⁻¹' {χ p}) :=
      (hχ.comp hφ.contDiffOn.continuousOn hφ.mapsTo).isOpen_inter_preimage hφ.isOpen
        (isOpen_discrete _)
    have hφ' := hφ.mono inter_subset_left ho
    have hr' : r ∈ V ∩ (χ ∘ φ) ⁻¹' {χ p} := ⟨hr, congrArg χ hrp⟩
    have hval : ∀ q ∈ V ∩ (χ ∘ φ) ⁻¹' {χ p},
        turnCoframe (χ (φ q)) (S.coframe (φ q)) = turnCoframe (χ p) (S.coframe (φ q)) :=
      fun q hq => congrArg (turnCoframe · _) hq.2
    cases hb : χ p <;> rw [hb] at hval hr' hφ'
    · exact ⟨_, φ, ⟨hφ'.isOpen, hφ'.contDiffOn, hφ'.injOn,
        fun _ h ho => hφ'.exists_isOpen_image h ho, fun q hq => by
          change 0 < wedge (turnCoframe (χ (φ q)) (S.coframe (φ q))) _ _
          rw [hval q hq]
          exact hφ'.wedge_pos hq⟩, r, hr', hrp⟩
    · refine ⟨_, φ ∘ Prod.swap, hφ'.comp_swap fun q hq => ?_, r.swap, by simpa using hr',
        by simpa using hrp⟩
      rw [hval q hq, wedge_turnCoframe, cond_true, neg_one_mul, neg_lt_zero]
      exact hφ'.wedge_pos hq
  isCompact' := S.isCompact'
  bottom' := by
    obtain ⟨ε, hε, h⟩ := S.bottom'
    refine ⟨ε, hε, fun t ht => ⟨fun x => by rw [Link.carrier_reorient]; exact (h t ht).1 x,
      fun i s => ?_⟩⟩
    have hcol : χ (L i (Link.flip (a i) s), t) = a i := by
      refine Eq.trans ?_ (hbot i (Link.flip (a i) s))
      refine (isPreconnected_Iio.image (fun u => (L i (Link.flip (a i) s), u))
        (continuous_const.prodMk continuous_id).continuousOn).constant (hχ.mono ?_)
        ⟨t, ht, rfl⟩ ⟨0, hε, rfl⟩
      rintro _ ⟨u, hu, rfl⟩
      exact ((h u hu).1 _).2 (mem_iUnion.2 ⟨i, _, rfl⟩)
    rw [Link.reorient_apply, hcol, (h t ht).2, turnCoframe_collarCoframe]
    refine congrArg collarCoframe ?_
    have e := deriv_reorient_flip L a i (Link.flip (a i) s)
    have e' : Link.flip (a i) (Link.flip (a i) s) = s := by cases a i <;> simp [Link.flip]
    rw [e'] at e
    exact e.symm
  top' := by
    obtain ⟨ε, hε, h⟩ := S.top'
    refine ⟨ε, hε, fun t ht => ⟨fun x => by rw [Link.carrier_reorient]; exact (h t ht).1 x,
      fun i s => ?_⟩⟩
    have hcol : χ (M i (Link.flip (b i) s), t) = b i := by
      refine Eq.trans ?_ (htop i (Link.flip (b i) s))
      refine (isPreconnected_Ioi.image (fun u => (M i (Link.flip (b i) s), u))
        (continuous_const.prodMk continuous_id).continuousOn).constant (hχ.mono ?_)
        ⟨t, ht, rfl⟩ ⟨1, show 1 - ε < 1 by linarith, rfl⟩
      rintro _ ⟨u, hu, rfl⟩
      exact ((h u hu).1 _).2 (mem_iUnion.2 ⟨i, _, rfl⟩)
    rw [Link.reorient_apply, hcol, (h t ht).2, turnCoframe_collarCoframe]
    refine congrArg collarCoframe ?_
    have e := deriv_reorient_flip M b i (Link.flip (b i) s)
    have e' : Link.flip (b i) (Link.flip (b i) s) = s := by cases b i <;> simp [Link.flip]
    rw [e'] at e
    exact e.symm

end Recoloured

/-- Two cobordisms with the points of `S` and the same turn against it are isotopic. -/
theorem isotopicB_of_turn_eq (S : LinkCobordism L M)
    {S' S'' : LinkCobordism (L.reorient a) (M.reorient b)} (h' : S'.carrier = S.carrier)
    (h'' : S''.carrier = S.carrier)
    (h : ∀ p ∈ S.carrier, orientationTurn S.carrier S.coframe S'.coframe p =
      orientationTurn S.carrier S.coframe S''.coframe p) : S'.IsotopicB S'' := by
  refine ⟨fun _ => Diffeomorph.refl _ _ _, contDiff_snd, fun _ => rfl, fun _ _ _ => rfl,
    by simpa using h'.trans h''.symm, fun V φ hφ => ?_⟩
  change IsPositiveChart S''.carrier S''.coframe V φ
  rw [h'] at hφ
  rw [h'']
  exact hφ.of_orientationTurn_eq S.exists_chart' (S'.exists_chart_of_carrier h')
    (S''.exists_chart_of_carrier h'') h

/-- A cobordism with the points of an isotopic one is moved along to one with the given points. -/
theorem exists_isotopicB_of_carrier {S R : LinkCobordism L M} (hSR : S.IsotopicB R)
    (T : LinkCobordism (L.reorient a) (M.reorient b)) (hT : T.carrier = R.carrier) :
    ∃ S' : LinkCobordism (L.reorient a) (M.reorient b),
      S'.carrier = S.carrier ∧ S'.IsotopicB T := by
  obtain ⟨ψ, hψ, h0, hfix, himg, hch⟩ := hSR
  set τ := orientationTurn R.carrier R.coframe T.coframe with hτ
  have hmaps : MapsTo (ψ 1) S.carrier R.carrier := fun p hp => himg ▸ mem_image_of_mem _ hp
  have hχ : ContinuousOn (τ ∘ ψ 1) S.carrier :=
    (R.continuousOn_turn hT).comp (ψ 1).continuous.continuousOn hmaps
  have hbot : ∀ i s, (τ ∘ ψ 1) (L i s, 0) = a i := fun i s => by
    rw [Function.comp_apply, hfix 1 _ (Or.inl le_rfl)]
    exact orientationTurn_bottom R T i s
  have htop : ∀ j s, (τ ∘ ψ 1) (M j s, 1) = b j := fun j s => by
    rw [Function.comp_apply, hfix 1 _ (Or.inr le_rfl)]
    exact orientationTurn_top R T j s
  refine ⟨S.recoloured (τ ∘ ψ 1) hχ hbot htop, rfl, ψ, hψ, h0, hfix, himg.trans hT.symm,
    fun V φ hφ => ?_⟩
  have hΨ : ContDiff ℝ ∞ (ψ 1) := (ψ 1).contMDiff.contDiff
  refine hT.symm ▸ himg ▸ hφ.comp_homeomorph (ψ 1).toHomeomorph hΨ fun x hx => ?_
  change 0 < wedge (T.coframe (ψ 1 (φ x))) (fderiv ℝ (ψ 1) (φ x) (fderiv ℝ φ x (1, 0)))
    (fderiv ℝ (ψ 1) (φ x) (fderiv ℝ φ x (0, 1)))
  obtain ⟨W, ξ, hξ, q, hq, hqx⟩ := S.exists_chart' (φ x) (hφ.mapsTo hx)
  obtain ⟨k, hk⟩ := hξ.exists_wedge_eq_mul (hφ.differentiableAt hx)
    (mem_of_superset (hφ.isOpen.mem_nhds hx) fun _ hy => hφ.mapsTo hy) hq hqx.symm
  have hS := hφ.wedge_pos hx
  rw [show (S.recoloured (τ ∘ ψ 1) hχ hbot htop).coframe (φ x) =
    turnCoframe (τ (ψ 1 (φ x))) (S.coframe (φ x)) from rfl, hk, wedge_turnCoframe] at hS
  have hP := hξ.wedge_pos hq
  have hT' := (hch W ξ hξ).wedge_turn_pos hq (T.exists_chart_of_carrier hT)
  have hd : fderiv ℝ (ψ 1 ∘ ξ) q = (fderiv ℝ (ψ 1) (ξ q)).comp (fderiv ℝ ξ q) :=
    fderiv_comp q (hΨ.differentiable (by simp) _) (hξ.differentiableAt hq)
  rw [hqx] at hP hd
  rw [hd, wedge_turnCoframe, Function.comp_apply, hqx, ← hτ] at hT'
  refine lt_of_lt_of_eq ?_ (hk ((T.coframe (ψ 1 (φ x))).1.comp (fderiv ℝ (ψ 1) (φ x)),
    (T.coframe (ψ 1 (φ x))).2.comp (fderiv ℝ (ψ 1) (φ x)))).symm
  set P := wedge ((T.coframe (ψ 1 (φ x))).1.comp (fderiv ℝ (ψ 1) (φ x)),
    (T.coframe (ψ 1 (φ x))).2.comp (fderiv ℝ (ψ 1) (φ x)))
    (fderiv ℝ ξ q (1, 0)) (fderiv ℝ ξ q (0, 1))
  have hT'' : 0 < (bif τ (ψ 1 (φ x)) then -1 else 1) * P := hT'
  cases hb : τ (ψ 1 (φ x)) <;> simp only [hb, cond_true, cond_false, one_mul, neg_one_mul,
    mul_neg, neg_pos] at hS hT''
  · exact mul_pos ((mul_pos_iff_of_pos_right hP).1 hS) hT''
  · exact mul_pos_of_neg_of_neg ((mul_neg_iff.1 hS).resolve_left fun h => hP.not_gt h.2).1 hT''

/-- **Cutting at the middle.**  A cobordism with the points of a stack is, up to isotopy, the
stack of two cobordisms with the points of the two parts; between them some components of the
middle link are reversed. -/
theorem exists_stack_of_carrier {l : ℕ}
    {Y : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l}
    (A : LinkCobordism L Y)
    (B : LinkCobordism Y M) (S' : LinkCobordism (L.reorient a) (M.reorient b))
    (h : S'.carrier = (A.stack B).carrier) :
    ∃ (c : Fin l → Bool) (A' : LinkCobordism (L.reorient a) (Y.reorient c))
      (B' : LinkCobordism (Y.reorient c) (M.reorient b)),
      A'.carrier = A.carrier ∧ B'.carrier = B.carrier ∧ S'.IsotopicB (A'.stack B') := by
  set R := A.stack B
  set τ := orientationTurn R.carrier R.coframe S'.coframe with hτdef
  have hτ : ContinuousOn τ R.carrier := R.continuousOn_turn h
  obtain ⟨εA, hεA, hA⟩ := A.top'
  obtain ⟨εB, hεB, hB⟩ := B.bottom'
  let fA : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ := fun p =>
    (p.1, min p.2 1 / 2)
  let fB : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ := fun p =>
    (p.1, (max p.2 0 + 1) / 2)
  have hfA : MapsTo fA A.carrier R.carrier := fun p hp => by
    refine Or.inl ⟨by simp only [fA]; linarith [min_le_right p.2 1], ?_⟩
    rw [show (p.1, 2 * (fA p).2) = (p.1, min p.2 1) by simp [fA]; ring]
    rcases le_total p.2 1 with hp1 | hp1
    · rwa [min_eq_left hp1]
    · rw [min_eq_right hp1]
      exact ((hA 1 (by linarith)).1 _).2 (((hA p.2 (by linarith)).1 _).1 hp)
  have hfB : MapsTo fB B.carrier R.carrier := fun p hp => by
    refine Or.inr ⟨by simp only [fB]; linarith [le_max_right p.2 0], ?_⟩
    rw [show (p.1, 2 * (fB p).2 - 1) = (p.1, max p.2 0) by simp [fB]; ring]
    rcases le_total 0 p.2 with hp0 | hp0
    · rwa [max_eq_left hp0]
    · rw [max_eq_right hp0]
      exact ((hB 0 hεB).1 _).2 (((hB p.2 (by linarith)).1 _).1 hp)
  let c : Fin l → Bool := fun j => τ (Y j 0, 1 / 2)
  have hmid : ∀ j s, τ (Y j s, 1 / 2) = c j := fun j s => by
    refine ((isPreconnected_range (f := fun u => ((Y j u, 1 / 2) : EuclideanSpace ℝ (Fin 3) × ℝ))
      ((Y.contMDiff j).continuous.prodMk continuous_const))).constant (hτ.mono ?_) ⟨s, rfl⟩
      ⟨0, rfl⟩
    rintro _ ⟨u, rfl⟩
    refine Or.inl ⟨le_rfl, ?_⟩
    rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num]
    exact ((hA 1 (by linarith)).1 _).2 (mem_iUnion.2 ⟨j, u, rfl⟩)
  have hAχ : ContinuousOn (τ ∘ fA) A.carrier :=
    hτ.comp (by fun_prop) hfA
  have hBχ : ContinuousOn (τ ∘ fB) B.carrier :=
    hτ.comp (by fun_prop) hfB
  have hA0 : ∀ i s, (τ ∘ fA) (L i s, 0) = a i := fun i s => by
    simp only [Function.comp_apply, fA, min_eq_left zero_le_one, zero_div]
    exact orientationTurn_bottom R S' i s
  have hA1 : ∀ j s, (τ ∘ fA) (Y j s, 1) = c j := fun j s => by
    simp only [Function.comp_apply, fA, min_self]
    exact hmid j s
  have hB0 : ∀ j s, (τ ∘ fB) (Y j s, 0) = c j := fun j s => by
    simp only [Function.comp_apply, fB, max_self, zero_add]
    exact hmid j s
  have hB1 : ∀ i s, (τ ∘ fB) (M i s, 1) = b i := fun i s => by
    simp only [Function.comp_apply, fB, max_eq_left zero_le_one]
    norm_num
    exact orientationTurn_top R S' i s
  refine ⟨c, A.recoloured (τ ∘ fA) hAχ hA0 hA1, B.recoloured (τ ∘ fB) hBχ hB0 hB1, rfl, rfl,
    R.isotopicB_of_turn_eq h rfl fun p hp => ?_⟩
  rw [← hτdef]
  refine (orientationTurn_turnCoframe R.exists_chart' hp ?_).symm
  change (if p.2 ≤ 1 / 2 then rescaleCoframe 2 (turnCoframe (τ (fA (p.1, 2 * p.2)))
      (A.coframe (p.1, 2 * p.2)))
    else rescaleCoframe 2 (turnCoframe (τ (fB (p.1, 2 * p.2 - 1)))
      (B.coframe (p.1, 2 * p.2 - 1)))) = turnCoframe (τ p)
        (if p.2 ≤ 1 / 2 then rescaleCoframe 2 (A.coframe (p.1, 2 * p.2))
          else rescaleCoframe 2 (B.coframe (p.1, 2 * p.2 - 1)))
  split_ifs with hle
  · rw [rescaleCoframe_turnCoframe]
    congr 2
    refine Prod.ext rfl ?_
    simp only [fA]
    rw [min_eq_left (by linarith)]
    ring
  · rw [rescaleCoframe_turnCoframe]
    congr 2
    refine Prod.ext rfl ?_
    simp only [fB]
    rw [max_eq_left (by linarith [not_le.1 hle])]
    ring

/-- A cobordism with the points of a cylinder reverses the same components at both ends. -/
theorem eq_of_carrier_cylinder {b : Fin n → Bool}
    (S' : LinkCobordism (L.reorient a) (L.reorient b))
    (h : S'.carrier = (cylinder L).carrier) : a = b := funext fun i => by
  refine eq_of_isPreconnected_bottom_top (cylinder L) h
    (isPreconnected_univ.image (fun t => (L i 0, t))
      (continuous_const.prodMk continuous_id).continuousOn) ?_ ⟨0, trivial, rfl⟩ ⟨1, trivial, rfl⟩
  rintro _ ⟨t, -, rfl⟩
  exact mem_iUnion.2 ⟨i, 0, rfl⟩

/-- A cobordism with the points of a cylinder is one. -/
theorem isotopicB_cylinder_of_carrier (S' : LinkCobordism (L.reorient a) (L.reorient a))
    (h : S'.carrier = (cylinder L).carrier) : (cylinder (L.reorient a)).IsotopicB S' :=
  isotopic_of_levels _ _ (Φ := fun _ => L.reorient a)
    (fun i => ((L.reorient a).contMDiff i).contDiff.comp contDiff_snd) (fun _ _ => Iff.rfl)
    (fun t x => by rw [h, Link.carrier_reorient]; rfl) fun _ _ => rfl

end LinkCobordism

end Knot

end
