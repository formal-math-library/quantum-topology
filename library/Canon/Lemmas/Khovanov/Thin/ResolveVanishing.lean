/-
Vanishing of the Khovanov homology of a diagram from that of its two smoothings at a crossing.
-/
import Canon.Lemmas.Khovanov.Incidence
import Canon.Lemmas.Khovanov.ResolveCone

/-!
# Vanishing of Khovanov homology through a crossing

The Khovanov bracket of a diagram `D` with a crossing `c` is an extension of the bracket of the
`0`-smoothing at `c` by the bracket of the `1`-smoothing, the latter with height and degree
raised by one.  For an arbitrary crossing the signs of the edges of the subcomplex differ from
those of the cube of the smoothed diagram by a gauge: a sign for every state.

## Main results

* `KhovanovB.IsResolveLift.incidence_eq_gauge`: incidence numbers of a smoothed diagram at an
  arbitrary crossing.
* `KhovanovB.subsingleton_bracketHomology_of_resolve`: the middle of the long exact sequence of
  a crossing: if the homologies of the two smoothings vanish, so does that of the diagram.
-/

namespace KhovanovB

open Diagram CubeCommutes ReidemeisterII Finset Function

section Gauge

variable {ι X : Type*} [DecidableEq ι] {Circ : (ι → Bool) → Type*}

/-- Multiplying the incidence numbers of a cube by a sign of each of their two states gives an
incidence function for the correspondingly changed signs of the edges. -/
theorem IsCubeIncidence.gauge {circ : ∀ s, X → Circ s} {p q : ι → X}
    {m Δ : Bool → Bool → Bool → ℤ} {sgn sgn' : (ι → Bool) → ι → ℤ}
    {inc : Gen Circ → Gen Circ → ℤ} (h : IsCubeIncidence circ p q m Δ sgn inc)
    (g : (ι → Bool) → ℤ)
    (hg : ∀ s c, s c = false → sgn' s c = g s * g (update s c true) * sgn s c) :
    IsCubeIncidence circ p q m Δ sgn' (fun x y => g x.1 * g y.1 * inc x y) where
  support x y hxy := h.support x y (right_ne_zero_of_mul hxy)
  of_not_agree x y c hc hy ha := by
    show g x.1 * g y.1 * inc x y = 0
    rw [h.of_not_agree x y c hc hy ha, mul_zero]
  split x y c hc hy ha hpq := by
    show g x.1 * g y.1 * inc x y = sgn' x.1 c * _
    rw [h.split x y c hc hy ha hpq, hg x.1 c hc, congrArg g hy]
    ring
  merge x y c hc hy ha hpq := by
    show g x.1 * g y.1 * inc x y = sgn' x.1 c * _
    rw [h.merge x y c hc hy ha hpq, hg x.1 c hc, congrArg g hy]
    ring

end Gauge

variable {D : PD} {c : D.Crossing}

/-- The sign of a state of the diagram smoothed at `c` by which the signs of the face of the cube
differ from the signs of the smoothed cube: `-1` to the number of crossings after `c` with the
`1`-smoothing if `c` itself carries the `1`-smoothing, and `1` otherwise. -/
def resolveGauge (D : PD) (c : D.Crossing) (e : Bool) (t : (D.resolve c e).State) : ℤ :=
  if e = true then
    (-1) ^ (univ.filter fun k : (D.resolve c e).Crossing =>
      c < PD.skip c k ∧ t k = true).card
  else 1

/-- The gauge of a face is a sign. -/
theorem resolveGauge_mul_self (e : Bool) (t : (D.resolve c e).State) :
    resolveGauge D c e t * resolveGauge D c e t = 1 := by
  unfold resolveGauge
  split_ifs
  · rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  · exact one_mul 1

/-- Across an edge the gauge changes sign exactly when the smoothed crossing has the
`1`-smoothing and comes before the crossing that changes. -/
theorem resolveGauge_mul_update (e : Bool) (t : (D.resolve c e).State)
    (k : (D.resolve c e).Crossing) (hk : t k = false) :
    resolveGauge D c e t * resolveGauge D c e (update t k true) =
      if e = true ∧ c < PD.skip c k then -1 else 1 := by
  by_cases he : e = true
  swap
  · simp [resolveGauge, he]
  by_cases hck : c < PD.skip c k
  · have hset : (univ.filter fun i : (D.resolve c e).Crossing =>
        c < PD.skip c i ∧ update t k true i = true) =
        insert k (univ.filter fun i : (D.resolve c e).Crossing =>
          c < PD.skip c i ∧ t i = true) := by
      ext i
      by_cases hik : i = k
      · subst hik; simp [hck]
      · simp [hik]
    have hnot : k ∉ univ.filter fun i : (D.resolve c e).Crossing =>
        c < PD.skip c i ∧ t i = true := by simp [hk]
    rw [resolveGauge, resolveGauge, if_pos he, if_pos he, if_pos ⟨he, hck⟩, hset,
      card_insert_of_notMem hnot, pow_succ, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow,
      one_mul]
  · have hset : (univ.filter fun i : (D.resolve c e).Crossing =>
        c < PD.skip c i ∧ update t k true i = true) =
        univ.filter fun i : (D.resolve c e).Crossing => c < PD.skip c i ∧ t i = true := by
      ext i
      by_cases hik : i = k
      · subst hik; simp [hck]
      · simp [hik]
    rw [resolveGauge, resolveGauge, if_pos he, if_pos he, if_neg (fun h => hck h.2), hset,
      ← mul_pow, neg_one_mul, neg_neg, one_pow]

/-- **Incidence numbers of a smoothed diagram, at any crossing.**  If every edge of the cube of
`D` merges or splits, the incidence number of two enhanced states of `D` over enhanced states of
the smoothed diagram is that of these, times the gauge signs of their two states. -/
theorem IsResolveLift.incidence_eq_gauge {e : Bool} (hD : IsMergeSplit D)
    {x y : EnhancedState (D.resolve c e)} {S T : EnhancedState D}
    (hx : IsResolveLift D c e x S) (hy : IsResolveLift D c e y T) :
    incidence D S T = resolveGauge D c e x.state * resolveGauge D c e y.state *
      incidence (D.resolve c e) x y := by
  rw [hD.incidence_eq_planarCube, (hD.resolve c e).incidence_eq_planarCube]
  let inc := fun a b : Gen (D.resolve c e).Circle =>
    resolveGauge D c e a.1 * resolveGauge D c e b.1 * PlanarCube.incidence (D.resolve c e) a b
  show PlanarCube.incidence D _ _ = inc (EnhancedState.equivSigma _ x) (EnhancedState.equivSigma _ y)
  have hI' := CubeFace.isCubeIncidence_cubeIncidence D.circleOf (fun k => D.edgeOf (k, 0))
    (fun k => D.edgeOf (k, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff
  have hI := IsCubeIncidence.gauge (CubeFace.isCubeIncidence_cubeIncidence
    (D.resolve c e).circleOf
    (fun k => (D.resolve c e).edgeOf (k, 0)) (fun k => (D.resolve c e).edgeOf (k, 2))
    CubeCommutes.mulCoeff CubeCommutes.comulCoeff) (resolveGauge D c e)
    (sgn' := fun s k => (if e = true ∧ c < PD.skip c k then -1 else 1) *
      CubeCommutes.edgeSign s k)
    (fun s k hk => congrArg (· * CubeCommutes.edgeSign s k)
      (resolveGauge_mul_update (D := D) (c := c) e s k hk).symm)
  refine CubeFace.inc_lift (inc := inc) (D.isFace_resolve c e) hI hI' (by decide) (by decide) ?_
    (hD.resolve c e) ?_ (hx.lift false) (hy.lift false)
  · intro s k _
    exact edgeSign_of_skip c e (D.insertState c e s) s (D.insertState_self c e s)
      (D.insertState_skip c e s) k
  · intro s k hk
    have h1 := hD (D.insertState c e s) (PD.skip c k) ((D.insertState_skip c e s k).trans hk)
    rw [← D.insertState_update c e s k true] at h1
    exact h1

universe u

variable (R : Type u) [CommRing R]

/-- The differential of a chain of a smoothed diagram, seen in the diagram, is the twisted
differential of the smoothed diagram at the enhanced states of that smoothing. -/
theorem differential_resolveIncl_lift_gauge {e : Bool} (y : EnhancedState (D.resolve c e) → R)
    (t : EnhancedState (D.resolve c e)) :
    differential R D (resolveIncl R D c e y) t.lift =
      (resolveGauge D c e t.state : R) * differential R (D.resolve c e)
        (fun x => (resolveGauge D c e x.state : R) * y x) t := by
  rw [differential_resolveIncl_apply_eq_sum, differential_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [x.isResolveLift_lift.incidence_eq_gauge (isMergeSplit_of_isPlanar D.isPlanar)
    t.isResolveLift_lift, Int.cast_mul, Int.cast_mul]
  ring

variable {R}

/-- The bracket homology of a diagram vanishes in height `i` and degree `j` as soon as that of
the `0`-smoothing vanishes there and that of the `1`-smoothing vanishes in height `i - 1` and
degree `j - 1`: the long exact sequence of the crossing. -/
theorem subsingleton_bracketHomology_of_resolve (c : D.Crossing) (i j : ℤ)
    (h0 : Subsingleton (bracketHomology R (D.resolve c false) i j))
    (h1 : Subsingleton (bracketHomology R (D.resolve c true) (i - 1) (j - 1))) :
    Subsingleton (bracketHomology R D i j) := by
  unfold bracketHomology at h0 h1 ⊢
  rw [Submodule.Quotient.subsingleton_iff, Submodule.comap_subtype_eq_top] at h0 h1 ⊢
  rintro f ⟨hfd, hfp⟩
  -- the part on the 0-smoothing is a cycle, hence a boundary
  let f0 : EnhancedState (D.resolve c false) → R := fun t => f t.lift
  have hf0d : differential R (D.resolve c false) f0 = 0 := by
    funext t
    have hsplit : f = resolveIncl R D c false f0 +
        resolveIncl R D c true (fun t => f t.lift) := by
      funext S
      cases hS : S.state c
      · rw [Pi.add_apply, resolveIncl_apply, if_pos hS,
          resolveIncl_apply_of_ne R _ (by rw [hS]; exact Bool.false_ne_true), add_zero]
        exact congrArg f (S.lift_restrict hS).symm
      · rw [Pi.add_apply, resolveIncl_apply_of_ne R _ (by rw [hS]; exact fun h => Bool.noConfusion h),
          resolveIncl_apply, if_pos hS, zero_add]
        exact congrArg f (S.lift_restrict hS).symm
    have h := congrFun (LinearMap.mem_ker.1 hfd) t.lift
    rw [hsplit, map_add, Pi.add_apply,
      differential_resolveIncl_true_apply R _ (by rw [t.lift_state_self]), add_zero,
      differential_resolveIncl_lift_gauge] at h
    simpa [resolveGauge] using h
  obtain ⟨a, ha, hda⟩ := h0 (show f0 ∈ _ from ⟨hf0d, comp_lift_false_mem R c hfp⟩)
  -- what is left lives on the 1-smoothing
  let f' := f - differential R D (resolveIncl R D c false a)
  have hia : resolveIncl R D c false a ∈ bracketPiece R D (i - 1) j := by
    have h := (resolveIncl_mem_bracketPiece_iff R a (i - 1) j).2 ha
    rwa [if_neg Bool.false_ne_true, add_zero, add_zero] at h
  have hf'p : f' ∈ bracketPiece R D i j := by
    refine Submodule.sub_mem _ hfp ?_
    have h := differential_mem_bracketPiece R D.isPlanar hia
    rwa [sub_add_cancel] at h
  have hf'd : differential R D f' = 0 := by
    show differential R D (f - _) = 0
    rw [map_sub, LinearMap.mem_ker.1 hfd, ← LinearMap.comp_apply,
      differential_comp_differential R D.isPlanar, LinearMap.zero_apply, sub_zero]
  have hf'0 : ∀ t : EnhancedState (D.resolve c false), f' t.lift = 0 := by
    intro t
    show f t.lift - differential R D (resolveIncl R D c false a) t.lift = 0
    rw [differential_resolveIncl_lift_gauge]
    have h := congrFun hda t
    simp [resolveGauge, h, f0]
  let b : EnhancedState (D.resolve c true) → R :=
    fun t => (resolveGauge D c true t.state : R) * f' t.lift
  have hgg : ∀ t : EnhancedState (D.resolve c true),
      (resolveGauge D c true t.state : R) * (resolveGauge D c true t.state : R) = 1 := by
    intro t
    rw [← Int.cast_mul, resolveGauge_mul_self, Int.cast_one]
  have hf'b : f' = resolveIncl R D c true (fun t => (resolveGauge D c true t.state : R) * b t) := by
    funext S
    cases hS : S.state c
    · rw [resolveIncl_apply_of_ne R _ (by rw [hS]; exact Bool.false_ne_true)]
      have h := hf'0 (S.restrict c false)
      rwa [S.lift_restrict hS] at h
    · rw [resolveIncl_apply, if_pos hS]
      show f' S = _ * (_ * f' (S.restrict c true).lift)
      rw [← mul_assoc, hgg, one_mul, S.lift_restrict hS]
  have hbp : b ∈ bracketPiece R (D.resolve c true) (i - 1) (j - 1) := by
    intro t ht
    obtain ⟨h1, h2⟩ := hf'p t.lift (right_ne_zero_of_mul ht)
    rw [t.height_lift, if_pos rfl] at h1
    rw [t.qDegree_lift, if_pos rfl] at h2
    exact ⟨eq_sub_of_add_eq h1, eq_sub_of_add_eq h2⟩
  have hbd : differential R (D.resolve c true) b = 0 := by
    funext t
    have h := congrFun hf'd t.lift
    rw [hf'b, differential_resolveIncl_lift_gauge] at h
    simp only [← mul_assoc, hgg, one_mul] at h
    have h2 := congrArg ((resolveGauge D c true t.state : R) * ·) h
    simpa [← mul_assoc, hgg] using h2
  obtain ⟨a', ha', hda'⟩ := h1 (show b ∈ _ from ⟨hbd, hbp⟩)
  let a'' : EnhancedState (D.resolve c true) → R :=
    fun t => (resolveGauge D c true t.state : R) * a' t
  have hia' : resolveIncl R D c true a'' ∈ bracketPiece R D (i - 1) j := by
    have h : a'' ∈ bracketPiece R (D.resolve c true) (i - 1 - 1) (j - 1) :=
      fun t ht => ha' t (right_ne_zero_of_mul ht)
    have h' := (resolveIncl_mem_bracketPiece_iff R a'' _ _).2 h
    rwa [if_pos rfl, sub_add_cancel, sub_add_cancel] at h'
  have hda'' : differential R D (resolveIncl R D c true a'') = f' := by
    funext S
    cases hS : S.state c
    · rw [differential_resolveIncl_true_apply R _ hS]
      have h := hf'0 (S.restrict c false)
      rw [S.lift_restrict hS] at h
      exact h.symm
    · rw [← S.lift_restrict hS, differential_resolveIncl_lift_gauge]
      simp only [a'', ← mul_assoc, hgg, one_mul]
      rw [hda']
      simp [b, ← mul_assoc, hgg]
  refine ⟨resolveIncl R D c false a + resolveIncl R D c true a'',
    Submodule.add_mem _ hia hia', ?_⟩
  rw [map_add, hda'']
  exact add_sub_cancel _ _

end KhovanovB
