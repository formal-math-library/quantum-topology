/-
The saddle map between the Lee complexes of the two smoothings of a crossing.
-/
import Canon.Lemmas.Khovanov.Resolution
import Canon.Lemmas.Khovanov.IncidenceBridge
import Canon.Lemmas.Khovanov.MatchingFiltration
import Canon.Lemmas.Khovanov.Rasmussen
import Canon.Lemmas.Lee.Canonical

/-!
# The saddle map on Lee's complex

Let `c` be a crossing of a diagram `D` whose cube of resolutions consists of merges and splits
(a planar diagram, for instance).  The two smoothings `D.resolve c false` and `D.resolve c true`
differ by a saddle, and the part of Lee's differential of `D` that changes `c` is a chain map
between their Lee complexes, up to signs of the generators.  It is filtered of degree `-1` for
the `q`-filtrations, and in the basis of Lee's canonical generators
(`Canon/Lemmas/Lee/Canonical.lean`) it sends the idempotent of a colouring to a nonzero multiple
of the idempotent of the colouring with the same colours of the arcs of `D`, if there is one,
and to zero otherwise.

## Main definitions and results

* `KhovanovB.IsMergeSplit.cubeIncidence_eq`: the matrix of a cube differential, for all structure
  constants, as the incidence matrix of the abstract cube of resolutions.
* `KhovanovB.resolveSign`, `KhovanovB.IsResolveLift.cubeIncidence_eq`: the incidence numbers of a
  smoothed diagram inside those of the diagram, for any crossing.
* `KhovanovB.IsMergeSplit.leeDifferential_leeDifferential`: Lee's differential squares to zero.
* `KhovanovB.resolveProj`, `KhovanovB.resolveProj_leeDifferential_resolveIncl`: the blocks of Lee's
  differential of `D` on the two smoothings of `c`.
* `KhovanovB.leeSaddle D c`, `KhovanovB.leeSaddle_comp_leeDifferential`: the saddle map, a chain
  map.
* `KhovanovB.leeSaddle_mem_qFiltration`: it is filtered of degree `-1`.
* `Khovanov.leeCoord_leeSaddle_leeCanonicalCycle_ne_zero_iff`: its zero pattern on canonical
  cycles.
-/

namespace KhovanovB

open Diagram CubeCommutes ReidemeisterII Finset

variable {D : PD}

/-- **The cube of a diagram whose edges merge or split.**  If every edge of the cube of
resolutions of `D` merges two circles or splits one, the matrix `KhovanovB.cubeIncidence` is the
incidence matrix of the abstract cube of resolutions on the arcs of the diagram, for all
structure constants `m` and `Δ`. -/
theorem IsMergeSplit.cubeIncidence_eq (h : IsMergeSplit D) (m Δ : Bool → Bool → Bool → ℤ)
    (x y : EnhancedState D) :
    KhovanovB.cubeIncidence m Δ D x y =
      CubeCommutes.cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
        m Δ (EnhancedState.equivSigma D x) (EnhancedState.equivSigma D y) := by
  obtain ⟨sx, lx⟩ := x
  obtain ⟨sy, ly⟩ := y
  unfold KhovanovB.cubeIncidence CubeCommutes.cubeIncidence
  refine Finset.sum_congr rfl fun c _ => ?_
  show KhovanovB.edgeSign sx c * edgeIncidence m Δ D c ⟨sx, lx⟩ ⟨sy, ly⟩ =
    if sx c = false ∧ sy = Function.update sx c true ∧
        ∀ z : D.Edge, D.circleOf sx z ≠ D.circleOf sx (D.edgeOf (c, 0)) →
          D.circleOf sx z ≠ D.circleOf sx (D.edgeOf (c, 2)) →
          ly (D.circleOf sy z) = lx (D.circleOf sx z) then
      CubeCommutes.edgeSign sx c *
        (if D.circleOf sx (D.edgeOf (c, 0)) = D.circleOf sx (D.edgeOf (c, 2)) then
          Δ (lx (D.circleOf sx (D.edgeOf (c, 0)))) (ly (D.circleOf sy (D.edgeOf (c, 0))))
            (ly (D.circleOf sy (D.edgeOf (c, 2))))
        else
          m (lx (D.circleOf sx (D.edgeOf (c, 0)))) (lx (D.circleOf sx (D.edgeOf (c, 2))))
            (ly (D.circleOf sy (D.edgeOf (c, 0)))))
    else 0
  unfold edgeIncidence
  by_cases H : sx c = false ∧ sy = Function.update sx c true ∧
      ∀ z : D.Edge, D.circleOf sx z ≠ D.circleOf sx (D.edgeOf (c, 0)) →
        D.circleOf sx z ≠ D.circleOf sx (D.edgeOf (c, 2)) →
        ly (D.circleOf sy z) = lx (D.circleOf sx z)
  · rw [if_pos H, if_pos ⟨H.1, H.2.1, (label_condition_iff c sx sy lx ly).2 H.2.2⟩]
    obtain ⟨hc, rfl, -⟩ := H
    congr 1
    rcases h sx c hc with ⟨k1, k2, -⟩ | ⟨k2, k1, -⟩
    · rw [if_neg k1, if_pos ⟨k1, k2⟩]
      rfl
    · rw [if_pos k1, if_neg (fun h' => h'.1 k1), if_pos ⟨k1, k2⟩]
      rfl
  · rw [if_neg H, if_neg, mul_zero]
    rintro ⟨h1, h2, h3, h4⟩
    exact H ⟨h1, h2, (label_condition_iff c sx sy lx ly).1 ⟨h3, h4⟩⟩

section Sign

variable {n : ℕ}

/-- The sign by which the generators of the cube of a diagram smoothed at the crossing `c` are
rescaled in the cube of the diagram: `1` for the `0`-smoothing, and for the `1`-smoothing `-1`
to the number of crossings after `c` that carry the `1`-smoothing. -/
def resolveSign (c : Fin n) (e : Bool) (t : Fin (n - 1) → Bool) : ℤ :=
  ∏ j : Fin (n - 1), if e = true ∧ c < PD.skip c j ∧ t j = true then -1 else 1

/-- The sign of a `0`-smoothing is `1`. -/
theorem resolveSign_false (c : Fin n) (t : Fin (n - 1) → Bool) : resolveSign c false t = 1 := by
  unfold resolveSign
  exact Finset.prod_eq_one fun j _ => if_neg fun h => Bool.noConfusion h.1

/-- The sign of a smoothing squares to `1`. -/
theorem resolveSign_mul_self (c : Fin n) (e : Bool) (t : Fin (n - 1) → Bool) :
    resolveSign c e t * resolveSign c e t = 1 := by
  unfold resolveSign
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun j _ => ?_
  split_ifs <;> norm_num

/-- Changing a crossing to the `1`-smoothing changes the sign exactly when the smoothed crossing
carries the `1`-smoothing and comes before it. -/
theorem resolveSign_update (c : Fin n) (e : Bool) (t : Fin (n - 1) → Bool) (k : Fin (n - 1))
    (hk : t k = false) :
    resolveSign c e (Function.update t k true) =
      (if e = true ∧ c < PD.skip c k then -1 else 1) * resolveSign c e t := by
  unfold resolveSign
  rw [← Finset.mul_prod_erase univ _ (mem_univ k), ← Finset.mul_prod_erase univ _ (mem_univ k),
    ← mul_assoc]
  have h1 : ∀ j ∈ univ.erase k,
      (if e = true ∧ c < PD.skip c j ∧ Function.update t k true j = true then (-1 : ℤ) else 1) =
        if e = true ∧ c < PD.skip c j ∧ t j = true then -1 else 1 := by
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [Finset.prod_congr rfl h1]
  congr 1
  rw [Function.update_self, hk]
  by_cases h : e = true ∧ c < PD.skip c k
  · rw [if_pos ⟨h.1, h.2, rfl⟩, if_pos h, if_neg (fun h' => Bool.noConfusion h'.2.2), mul_one]
  · rw [if_neg (fun h' => h ⟨h'.1, h'.2.1⟩), if_neg h, if_neg (fun h' => Bool.noConfusion h'.2.2),
      mul_one]

end Sign

variable {c : D.Crossing} {e : Bool}

/-- **Incidence numbers of a smoothed diagram, for all structure constants.**  Let every edge of
the cube of `D` merge or split and let the structure constants be symmetric.  The incidence
number of two enhanced states of `D` that lie over enhanced states of the diagram smoothed at
`c` is the incidence number of these, times the signs `KhovanovB.resolveSign` of their states. -/
theorem IsResolveLift.cubeIncidence_eq (hD : IsMergeSplit D) (m Δ : Bool → Bool → Bool → ℤ)
    (hm : ∀ a b c, m a b c = m b a c) (hΔ : ∀ a b c, Δ a b c = Δ a c b)
    {x y : EnhancedState (D.resolve c e)} {S T : EnhancedState D}
    (hx : IsResolveLift D c e x S) (hy : IsResolveLift D c e y T) :
    KhovanovB.cubeIncidence m Δ D S T =
      resolveSign c e x.state * KhovanovB.cubeIncidence m Δ (D.resolve c e) x y *
        resolveSign c e y.state := by
  rw [hD.cubeIncidence_eq, (hD.resolve c e).cubeIncidence_eq]
  have hI' := CubeFace.isCubeIncidence_cubeIncidence D.circleOf (fun k => D.edgeOf (k, 0))
    (fun k => D.edgeOf (k, 2)) m Δ
  have hI := (CubeFace.isCubeIncidence_cubeIncidence (D.resolve c e).circleOf
    (fun k => (D.resolve c e).edgeOf (k, 0)) (fun k => (D.resolve c e).edgeOf (k, 2))
    m Δ).gauge (resolveSign c e)
  refine CubeFace.inc_lift (D.isFace_resolve c e) hI hI' hm hΔ ?_
    (hD.resolve c e) ?_ (hx.lift false) (hy.lift false)
  · intro s k hk
    show CubeCommutes.edgeSign (D.insertState c e s) (PD.skip c k) =
      resolveSign c e s * CubeCommutes.edgeSign s k * resolveSign c e (Function.update s k true)
    rw [edgeSign_of_skip c e (D.insertState c e s) s (D.insertState_self c e s)
      (D.insertState_skip c e s) k, resolveSign_update c e s k hk]
    have key : ∀ a b r : ℤ, r * r = 1 → a * b = r * b * (a * r) := by
      intro a b r h
      linear_combination (-(a * b)) * h
    exact key _ _ _ (resolveSign_mul_self c e s)
  · intro s k hk
    have h1 := hD (D.insertState c e s) (PD.skip c k) ((D.insertState_skip c e s k).trans hk)
    rw [← D.insertState_update c e s k true] at h1
    exact h1

section Lee

/-- A nonzero entry of the matrix of a cube differential, for any structure constants, joins two
enhanced states whose states differ at exactly one crossing, which changes from the `0`- to the
`1`-smoothing. -/
theorem exists_of_cubeIncidence_ne_zero' {m Δ : Bool → Bool → Bool → ℤ} {x y : EnhancedState D}
    (h : KhovanovB.cubeIncidence m Δ D x y ≠ 0) :
    ∃ c, x.state c = false ∧ y.state = Function.update x.state c true := by
  unfold KhovanovB.cubeIncidence at h
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 : edgeIncidence m Δ D c x y ≠ 0 := right_ne_zero_of_mul hc
  unfold edgeIncidence at h1
  by_contra hno
  rw [if_neg] at h1
  · exact h1 rfl
  · rintro ⟨h2, h3, -⟩
    exact hno ⟨c, h2, h3⟩

/-- The sign `-1` to the number of crossings with the `1`-smoothing. -/
def EnhancedState.heightSign (x : EnhancedState D) : ℚ :=
  (-1) ^ (Finset.univ.filter fun c => x.state c = true).card

/-- Along a nonzero entry of Lee's differential the number of `1`-smoothings grows by one. -/
theorem heightSign_of_leeIncidence_ne_zero {x y : EnhancedState D}
    (h : leeIncidence D x y ≠ 0) : y.heightSign = -x.heightSign := by
  obtain ⟨c, hc, hy⟩ := exists_of_cubeIncidence_ne_zero' h
  unfold EnhancedState.heightSign
  have hset : (Finset.univ.filter fun k => y.state k = true) =
      insert c (Finset.univ.filter fun k => x.state k = true) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    rw [hy]
    by_cases hk : k = c
    · subst hk
      simp
    · simp [hk]
  rw [hset, Finset.card_insert_of_notMem (by simp [hc]), pow_succ]
  ring

/-- Under the merge-or-split hypothesis the entries of Lee's differential are those of Lee's
matrix of the cube of resolutions of the diagram. -/
theorem IsMergeSplit.leeIncidence_eq_leeMatrix (h : IsMergeSplit D) (x y : EnhancedState D) :
    (leeIncidence D x y : ℚ) = LeeCube.leeMatrix D.circleOf (fun c => D.edgeOf (c, 0))
      (fun c => D.edgeOf (c, 2)) (EnhancedState.equivSigma D x) (EnhancedState.equivSigma D y) := by
  unfold leeIncidence LeeCube.leeMatrix
  rw [h.cubeIncidence_eq, leeMulCoeff_eq, leeComulCoeff_eq]

/-- Lee's differential of a diagram whose edges merge or split, written on pairs of a state and
a labelling. -/
theorem IsMergeSplit.leeDifferential_eq_vecMul (h : IsMergeSplit D) (f : EnhancedState D → ℚ) :
    leeDifferential D f = fun y => Matrix.vecMul (fun z => f ((EnhancedState.equivSigma D).symm z))
      (LeeCube.leeMatrix D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2)))
      (EnhancedState.equivSigma D y) := by
  funext y
  show Matrix.vecMul f (Matrix.of fun x y => (leeIncidence D x y : ℚ)) y = _
  simp only [Matrix.vecMul, dotProduct]
  rw [← Equiv.sum_comp (EnhancedState.equivSigma D)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Equiv.symm_apply_apply, Matrix.of_apply, h.leeIncidence_eq_leeMatrix]

/-- **Lee's differential squares to zero** on a diagram whose edges merge or split. -/
theorem IsMergeSplit.leeDifferential_leeDifferential (h : IsMergeSplit D)
    (f : EnhancedState D → ℚ) : leeDifferential D (leeDifferential D f) = 0 := by
  rw [h.leeDifferential_eq_vecMul (leeDifferential D f), h.leeDifferential_eq_vecMul f]
  funext y
  simp only [Equiv.apply_symm_apply]
  rw [Matrix.vecMul_vecMul, LeeCube.leeMatrix_mul_self D.circleOf _ _ D.circleOf_surjective
    h.mergeOrSplit, Matrix.vecMul_zero]
  rfl

/-- **Lee's differential does not lower the degree**: along a nonzero entry of Lee's
differential of a diagram whose edges merge or split, the degree stays the same or grows by
four. -/
theorem IsMergeSplit.qDegree_le_of_leeIncidence_ne_zero (h : IsMergeSplit D)
    {x y : EnhancedState D} (hxy : leeIncidence D x y ≠ 0) : x.qDegree ≤ y.qDegree := by
  unfold leeIncidence at hxy
  rw [h.cubeIncidence_eq] at hxy
  have key := (CubeDegree.qDegree_of_cubeIncidence_ne_zero D.circleOf
    (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2)) D.circleOf_surjective h.mergeOrSplit
    leeMulCoeff leeComulCoeff (by decide) (by decide) hxy).2
  rw [qDegree_eq_cube, qDegree_eq_cube]
  rcases key with h1 | h1 <;> omega

end Lee

section Saddle

variable (D) (c) (e)

/-- The part of a chain of `D` on the enhanced states with the smoothing `e` at `c`, as a chain
of the diagram smoothed at `c`. -/
noncomputable def resolveProj :
    (EnhancedState D → ℚ) →ₗ[ℚ] (EnhancedState (D.resolve c e) → ℚ) where
  toFun g := fun x => g x.lift
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Multiplication of the generators of the diagram smoothed at `c` by the signs
`KhovanovB.resolveSign` of their states. -/
def resolveTwist :
    (EnhancedState (D.resolve c e) → ℚ) →ₗ[ℚ] (EnhancedState (D.resolve c e) → ℚ) where
  toFun f := fun x => (resolveSign c e x.state : ℚ) * f x
  map_add' f g := by
    funext x
    simp only [Pi.add_apply, mul_add]
  map_smul' r f := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- Multiplication of the generators by `-1` to the number of their `1`-smoothings. -/
def heightTwist (D : PD) : (EnhancedState D → ℚ) →ₗ[ℚ] (EnhancedState D → ℚ) where
  toFun f := fun x => x.heightSign * f x
  map_add' f g := by
    funext x
    simp only [Pi.add_apply, mul_add]
  map_smul' r f := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

variable {D} {c} {e}

/-- The value of `resolveProj D c e g` at a state of the smoothing is the value of `g` at its
lift. -/
theorem resolveProj_apply (g : EnhancedState D → ℚ) (x : EnhancedState (D.resolve c e)) :
    resolveProj D c e g x = g x.lift :=
  rfl

/-- The map `resolveTwist` multiplies a chain by the sign of the smoothing, state by state. -/
theorem resolveTwist_apply (f : EnhancedState (D.resolve c e) → ℚ)
    (x : EnhancedState (D.resolve c e)) :
    resolveTwist D c e f x = (resolveSign c e x.state : ℚ) * f x :=
  rfl

/-- The map `heightTwist` multiplies a chain by the sign of the height, state by state. -/
theorem heightTwist_apply (f : EnhancedState D → ℚ) (x : EnhancedState D) :
    heightTwist D f x = x.heightSign * f x :=
  rfl

/-- A chain of `D` is the sum of its parts on the two smoothings of `c`. -/
theorem resolveIncl_resolveProj_add (g : EnhancedState D → ℚ) :
    resolveIncl ℚ D c false (resolveProj D c false g) +
      resolveIncl ℚ D c true (resolveProj D c true g) = g := by
  funext S
  rw [Pi.add_apply, resolveIncl_apply, resolveIncl_apply, resolveProj_apply, resolveProj_apply]
  rcases hS : S.state c with _ | _
  · rw [if_pos rfl, if_neg (by simp), add_zero, S.lift_restrict hS]
  · rw [if_neg (by simp), if_pos rfl, zero_add, S.lift_restrict hS]

/-- Twisting twice by the sign of a smoothing is the identity. -/
theorem resolveTwist_resolveTwist (f : EnhancedState (D.resolve c e) → ℚ) :
    resolveTwist D c e (resolveTwist D c e f) = f := by
  funext x
  have h : ((resolveSign c e x.state : ℤ) : ℚ) * ((resolveSign c e x.state : ℤ) : ℚ) = 1 := by
    exact_mod_cast resolveSign_mul_self c e x.state
  rw [resolveTwist_apply, resolveTwist_apply, ← mul_assoc, h, one_mul]

/-- The twist by the sign of a `0`-smoothing is the identity. -/
theorem resolveTwist_false (f : EnhancedState (D.resolve c false) → ℚ) :
    resolveTwist D c false f = f := by
  funext x
  have h : ((resolveSign c false x.state : ℤ) : ℚ) = 1 := by
    exact_mod_cast resolveSign_false c x.state
  rw [resolveTwist_apply, h, one_mul]

/-- **Lee's differential of a smoothed diagram.**  On the enhanced states with the smoothing `e`
at `c`, Lee's differential of the image of a chain of the diagram smoothed at `c` is Lee's
differential of the smoothed diagram, conjugated by the signs `KhovanovB.resolveSign`. -/
theorem resolveProj_leeDifferential_resolveIncl (hD : IsMergeSplit D)
    (f : EnhancedState (D.resolve c e) → ℚ) :
    resolveProj D c e (leeDifferential D (resolveIncl ℚ D c e f)) =
      resolveTwist D c e (leeDifferential (D.resolve c e) (resolveTwist D c e f)) := by
  funext y
  rw [resolveProj_apply, leeDifferential_apply, resolveTwist_apply, leeDifferential_apply,
    Finset.mul_sum]
  have h1 : ∀ S : EnhancedState D, resolveIncl ℚ D c e f S * (leeIncidence D S y.lift : ℚ) =
      if S.state c = e then f (S.restrict c e) * (leeIncidence D S y.lift : ℚ) else 0 := by
    intro S
    rw [resolveIncl_apply]
    by_cases hS : S.state c = e
    · rw [if_pos hS, if_pos hS]
    · rw [if_neg hS, if_neg hS, zero_mul]
  rw [Finset.sum_congr rfl (fun S _ => h1 S),
    sum_ite_state_eq (fun S => f (S.restrict c e) * (leeIncidence D S y.lift : ℚ))]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h2 : leeIncidence D x.lift y.lift =
      resolveSign c e x.state * leeIncidence (D.resolve c e) x y * resolveSign c e y.state :=
    x.isResolveLift_lift.cubeIncidence_eq hD leeMulCoeff leeComulCoeff (by decide) (by decide)
      y.isResolveLift_lift
  rw [x.restrict_lift, h2, resolveTwist_apply]
  push_cast
  ring

/-- Lee's differential anticommutes with the sign of the number of `1`-smoothings. -/
theorem leeDifferential_heightTwist (f : EnhancedState D → ℚ) :
    leeDifferential D (heightTwist D f) = -heightTwist D (leeDifferential D f) := by
  funext y
  rw [leeDifferential_apply, Pi.neg_apply, heightTwist_apply, leeDifferential_apply,
    Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [heightTwist_apply]
  by_cases h : leeIncidence D x y = 0
  · rw [h, Int.cast_zero, mul_zero, mul_zero, mul_zero, neg_zero]
  · rw [heightSign_of_leeIncidence_ne_zero h]
    ring

variable (D) (c)

/-- **The saddle map.**  Let `c` be a crossing of the diagram `D`.  The part of Lee's
differential of `D` that changes `c` from the `0`-smoothing to the `1`-smoothing, as a map from
the chains of the diagram with the `0`-smoothing at `c` to those of the diagram with the
`1`-smoothing at `c`, with the signs that make it commute with Lee's differentials of the two
smoothed diagrams. -/
noncomputable def leeSaddle :
    (EnhancedState (D.resolve c false) → ℚ) →ₗ[ℚ] (EnhancedState (D.resolve c true) → ℚ) :=
  resolveTwist D c true ∘ₗ resolveProj D c true ∘ₗ leeDifferential D ∘ₗ
    resolveIncl ℚ D c false ∘ₗ heightTwist (D.resolve c false)

variable {D} {c}

/-- The saddle map, spelled out: twist by the height, include the `0`-smoothing, apply Lee's
differential, project to the `1`-smoothing and twist by its sign. -/
theorem leeSaddle_apply (f : EnhancedState (D.resolve c false) → ℚ) :
    leeSaddle D c f = resolveTwist D c true (resolveProj D c true (leeDifferential D
      (resolveIncl ℚ D c false (heightTwist (D.resolve c false) f)))) :=
  rfl

/-- **The saddle map is a chain map** between the Lee complexes of the two smoothings of a
crossing of a diagram whose edges merge or split. -/
theorem leeSaddle_comp_leeDifferential (hD : IsMergeSplit D) :
    leeSaddle D c ∘ₗ leeDifferential (D.resolve c false) =
      leeDifferential (D.resolve c true) ∘ₗ leeSaddle D c := by
  refine LinearMap.ext fun f => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, leeSaddle_apply, leeSaddle_apply]
  set g := heightTwist (D.resolve c false) f with hg
  set h := leeDifferential D (resolveIncl ℚ D c false g) with hh
  -- the differential of the smoothed diagram, seen in `D`
  have e1 : heightTwist (D.resolve c false) (leeDifferential (D.resolve c false) f) =
      -resolveProj D c false h := by
    have h1 := leeDifferential_heightTwist (D := D.resolve c false) f
    have h2 := resolveProj_leeDifferential_resolveIncl (c := c) (e := false) hD g
    rw [resolveTwist_false, resolveTwist_false] at h2
    rw [hh, h2, hg, h1, neg_neg]
  -- the square of the differential of `D`
  have e2 : leeDifferential D (resolveIncl ℚ D c false (resolveProj D c false h)) =
      -leeDifferential D (resolveIncl ℚ D c true (resolveProj D c true h)) := by
    have h1 := congrArg (leeDifferential D) (resolveIncl_resolveProj_add (c := c) h)
    rw [map_add, hh, hD.leeDifferential_leeDifferential] at h1
    exact eq_neg_of_add_eq_zero_left h1
  have e3 := resolveProj_leeDifferential_resolveIncl (c := c) (e := true) hD
    (resolveProj D c true h)
  rw [e1, map_neg, map_neg, e2, neg_neg, e3, resolveTwist_resolveTwist]

end Saddle

section Filtration

/-- The crossings of the two smoothings of `c` have the same signs, for orientations that agree
on the darts. -/
theorem sign_resolve_eq (o₀ : (D.resolve c false).Orientation)
    (o₁ : (D.resolve c true).Orientation) (ho : o₁.out = o₀.out)
    (k : (D.resolve c false).Crossing) :
    (D.resolve c true).sign o₁ k = (D.resolve c false).sign o₀ k := by
  unfold PD.sign
  rw [ho]
  rfl

/-- The two smoothings of `c` have as many crossings of each sign, for orientations that agree
on the darts. -/
theorem card_sign_resolve_eq (o₀ : (D.resolve c false).Orientation)
    (o₁ : (D.resolve c true).Orientation) (ho : o₁.out = o₀.out) (ε : ℤ) :
    (Finset.univ.filter fun k : (D.resolve c true).Crossing =>
        (D.resolve c true).sign o₁ k = ε).card =
      (Finset.univ.filter fun k : (D.resolve c false).Crossing =>
        (D.resolve c false).sign o₀ k = ε).card := by
  refine Finset.card_bij (fun k _ => (k : (D.resolve c false).Crossing)) (fun k hk => ?_)
    (fun _ _ _ _ h => h) (fun k hk => ⟨k, ?_, rfl⟩)
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (sign_resolve_eq o₀ o₁ ho k).symm.trans (Finset.mem_filter.1 hk).2⟩
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (sign_resolve_eq o₀ o₁ ho k).trans (Finset.mem_filter.1 hk).2⟩

/-- **The saddle map is filtered of degree `-1`.**  For orientations of the two smoothings of
`c` that agree on the darts, the saddle map carries the `n`-th term of the `q`-filtration into
the term `n - 1`. -/
theorem leeSaddle_mem_qFiltration (hD : IsMergeSplit D) (o₀ : (D.resolve c false).Orientation)
    (o₁ : (D.resolve c true).Orientation) (ho : o₁.out = o₀.out) {n : ℤ}
    {f : EnhancedState (D.resolve c false) → ℚ} (hf : f ∈ qFiltration (D.resolve c false) o₀ n) :
    leeSaddle D c f ∈ qFiltration (D.resolve c true) o₁ (n - 1) := by
  rw [mem_qFiltration_iff] at hf ⊢
  intro y hy
  rw [leeSaddle_apply, resolveTwist_apply, resolveProj_apply, leeDifferential_apply] at hy
  obtain ⟨S, -, hS⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hy)
  have h1 : resolveIncl ℚ D c false (heightTwist (D.resolve c false) f) S ≠ 0 :=
    left_ne_zero_of_mul hS
  have h2 : leeIncidence D S y.lift ≠ 0 := fun h0 =>
    right_ne_zero_of_mul hS (by rw [h0, Int.cast_zero])
  rw [resolveIncl_apply] at h1
  have hSc : S.state c = false := by
    by_contra hne
    exact h1 (if_neg hne)
  rw [if_pos hSc, heightTwist_apply] at h1
  have h3 := hf _ (right_ne_zero_of_mul h1)
  have h4 := hD.qDegree_le_of_leeIncidence_ne_zero h2
  have h5 := (S.restrict c false).qDegree_lift
  rw [S.lift_restrict hSc] at h5
  have h6 := y.qDegree_lift
  simp only [Bool.false_eq_true, if_false, add_zero, if_true] at h5 h6
  rw [card_sign_resolve_eq o₀ o₁ ho 1, card_sign_resolve_eq o₀ o₁ ho (-1)]
  linarith

end Filtration

section Coordinates

/-- The value at a colouring of the image of a chain of the diagram smoothed at `c`: the value
of the chain at the restricted colouring, for a state with the smoothing `e` at `c`, and zero
otherwise. -/
theorem leeCoord_resolveIncl (Y : EnhancedState D) (f : EnhancedState (D.resolve c e) → ℚ) :
    leeCoord Y (resolveIncl ℚ D c e f) =
      if Y.state c = e then leeCoord (Y.restrict c e) f else 0 := by
  rw [leeCoord_apply]
  by_cases hY : Y.state c = e
  · rw [if_pos hY, leeCoord_apply]
    let rc : (D.resolve c e).Circle (fun k => Y.state (PD.skip c k)) ≃ D.Circle Y.state :=
      Equiv.ofBijective (resolveCircle D c e Y.state)
        ⟨resolveCircle_injective hY, resolveCircle_surjective hY⟩
    show _ = ∑ ε : (D.resolve c e).Circle (fun k => Y.state (PD.skip c k)) → Bool,
      f ⟨fun k => Y.state (PD.skip c k), ε⟩ *
        LeeCube.chi ε (fun C => Y.label (resolveCircle D c e Y.state C))
    rw [← (Equiv.arrowCongr rc (Equiv.refl Bool)).sum_comp]
    refine Finset.sum_congr rfl fun ε _ => ?_
    have hε : ∀ C, (Equiv.arrowCongr rc (Equiv.refl Bool)) ε (resolveCircle D c e Y.state C) =
        ε C := fun C => congrArg ε (rc.symm_apply_apply C)
    congr 1
    · rw [resolveIncl_apply, if_pos hY]
      show f ⟨fun k => Y.state (PD.skip c k), fun C =>
        (Equiv.arrowCongr rc (Equiv.refl Bool)) ε (resolveCircle D c e Y.state C)⟩ = _
      rw [funext hε]
    · unfold LeeCube.chi
      rw [← rc.prod_comp]
      refine Finset.prod_congr rfl fun C _ => ?_
      show LeeCube.sg ((Equiv.arrowCongr rc (Equiv.refl Bool)) ε (resolveCircle D c e Y.state C)
        && Y.label (resolveCircle D c e Y.state C)) = _
      rw [hε C]
  · rw [if_neg hY]
    refine Finset.sum_eq_zero fun E _ => ?_
    rw [resolveIncl_apply, if_neg hY, zero_mul]

/-- The value at a colouring of the part of a chain on the smoothing `e` of `c` is the value of
the chain at the lifted colouring. -/
theorem leeCoord_resolveProj (y : EnhancedState (D.resolve c e)) (g : EnhancedState D → ℚ) :
    leeCoord y (resolveProj D c e g) = leeCoord y.lift g := by
  have h1 := leeCoord_resolveIncl y.lift (resolveProj D c e g)
  rw [if_pos y.lift_state_self, y.restrict_lift] at h1
  rw [← h1, leeCoord_apply, leeCoord_apply]
  refine Finset.sum_congr rfl fun E _ => ?_
  congr 1
  have hE : (⟨y.lift.state, E⟩ : EnhancedState D).state c = e := y.lift_state_self
  rw [resolveIncl_apply, if_pos hE, resolveProj_apply, EnhancedState.lift_restrict _ hE]

/-- The value at a colouring of a chain multiplied by the signs of the states. -/
theorem leeCoord_resolveTwist (y : EnhancedState (D.resolve c e))
    (f : EnhancedState (D.resolve c e) → ℚ) :
    leeCoord y (resolveTwist D c e f) = (resolveSign c e y.state : ℚ) * leeCoord y f := by
  rw [leeCoord_apply, leeCoord_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [resolveTwist_apply]
  ring

/-- The value at a colouring of a chain multiplied by the signs of the numbers of
`1`-smoothings. -/
theorem leeCoord_heightTwist (x : EnhancedState D) (f : EnhancedState D → ℚ) :
    leeCoord x (heightTwist D f) = x.heightSign * leeCoord x f := by
  rw [leeCoord_apply, leeCoord_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [heightTwist_apply]
  show x.heightSign * f ⟨x.state, ε⟩ * _ = _
  ring

/-- **Lee's differential in canonical coordinates.**  The value of a boundary at a colouring `Z`
is the combination of the values of the chain with the weights of the edges of the cube that
end at `Z`. -/
theorem IsMergeSplit.leeCoord_leeDifferential_eq_sum (hD : IsMergeSplit D) (Z : EnhancedState D)
    (g : EnhancedState D → ℚ) :
    leeCoord Z (leeDifferential D g) =
      ∑ X : EnhancedState D, leeCoord X g *
        LeeCube.wMatrix D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
          (EnhancedState.equivSigma D X) (EnhancedState.equivSigma D Z) := by
  have h1 : leeCoord Z (leeDifferential D g) =
      LeeCube.coord (EnhancedState.equivSigma D Z)
        (Matrix.vecMul (fun z => g ((EnhancedState.equivSigma D).symm z))
          (LeeCube.leeMatrix D.circleOf (fun c => D.edgeOf (c, 0))
            (fun c => D.edgeOf (c, 2)))) := by
    rw [hD.leeDifferential_eq_vecMul g]
    show LeeCube.coord (EnhancedState.equivSigma D Z) (fun z => Matrix.vecMul _ _
      (EnhancedState.equivSigma D ((EnhancedState.equivSigma D).symm z))) = _
    simp only [Equiv.apply_symm_apply]
  rw [h1, LeeCube.coord_eq, Matrix.vecMul_vecMul,
    LeeCube.leeMatrix_mul_charMatrix D.circleOf _ _ D.circleOf_surjective hD.mergeOrSplit,
    ← Matrix.vecMul_vecMul, Matrix.vecMul, dotProduct,
    ← Equiv.sum_comp (EnhancedState.equivSigma D)]
  rfl

end Coordinates

section Matrix

/-- **The saddle map in canonical coordinates.**  The value of the image of a chain at a
colouring `y` of the `1`-smoothing is the combination of the values of the chain at the
colourings `x` of the `0`-smoothing with the weights of the edges of the cube of `D` from the
lift of `x` to the lift of `y`, up to the signs of the states. -/
theorem leeCoord_leeSaddle (hD : IsMergeSplit D) (y : EnhancedState (D.resolve c true))
    (f : EnhancedState (D.resolve c false) → ℚ) :
    leeCoord y (leeSaddle D c f) =
      (resolveSign c true y.state : ℚ) *
        ∑ x : EnhancedState (D.resolve c false), x.heightSign * leeCoord x f *
          LeeCube.wMatrix D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
            (EnhancedState.equivSigma D x.lift) (EnhancedState.equivSigma D y.lift) := by
  rw [leeSaddle_apply, leeCoord_resolveTwist, leeCoord_resolveProj,
    hD.leeCoord_leeDifferential_eq_sum]
  congr 1
  have h1 : ∀ X : EnhancedState D,
      leeCoord X (resolveIncl ℚ D c false (heightTwist (D.resolve c false) f)) *
          LeeCube.wMatrix D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
            (EnhancedState.equivSigma D X) (EnhancedState.equivSigma D y.lift) =
        if X.state c = false then
          leeCoord (X.restrict c false) (heightTwist (D.resolve c false) f) *
            LeeCube.wMatrix D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
              (EnhancedState.equivSigma D X) (EnhancedState.equivSigma D y.lift)
        else 0 := by
    intro X
    rw [leeCoord_resolveIncl]
    by_cases hX : X.state c = false
    · rw [if_pos hX, if_pos hX]
    · rw [if_neg hX, if_neg hX, zero_mul]
  rw [Finset.sum_congr rfl (fun X _ => h1 X),
    sum_ite_state_eq (fun X => leeCoord (X.restrict c false)
      (heightTwist (D.resolve c false) f) *
        LeeCube.wMatrix D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
          (EnhancedState.equivSigma D X) (EnhancedState.equivSigma D y.lift))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [x.restrict_lift, leeCoord_heightTwist]

/-- **The saddle map on canonical cycles.**  The value at a colouring `y` of the image of the
idempotent of a colouring `x` is, up to sign, the weight of the edge of the cube of `D` from the
lift of `x` to the lift of `y`. -/
theorem leeCoord_leeSaddle_leeCanonicalCycle (hD : IsMergeSplit D)
    (x : EnhancedState (D.resolve c false)) (y : EnhancedState (D.resolve c true)) :
    leeCoord y (leeSaddle D c (leeCanonicalCycle x)) =
      (resolveSign c true y.state : ℚ) * (x.heightSign *
        LeeCube.wMatrix D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
          (EnhancedState.equivSigma D x.lift) (EnhancedState.equivSigma D y.lift)) := by
  rw [leeCoord_leeSaddle hD]
  congr 1
  rw [Finset.sum_eq_single x]
  · rw [leeCoord_leeCanonicalCycle, if_pos rfl, mul_one]
  · intro x' _ hx'
    rw [leeCoord_leeCanonicalCycle, if_neg hx', mul_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The sign of the height of an enhanced state is not zero. -/
theorem EnhancedState.heightSign_ne_zero (x : EnhancedState D) : x.heightSign ≠ 0 :=
  pow_ne_zero _ (by norm_num)

/-- The sign of a smoothing is not zero. -/
theorem resolveSign_ne_zero {n : ℕ} (c : Fin n) (e : Bool) (t : Fin (n - 1) → Bool) :
    resolveSign c e t ≠ 0 := fun h => by
  have h1 := resolveSign_mul_self c e t
  rw [h, mul_zero] at h1
  exact zero_ne_one h1

/-- The states of the lifts of two enhanced states of the two smoothings of `c` differ exactly
at `c` when the two enhanced states have the same state. -/
theorem lift_state_eq_update_iff (x : EnhancedState (D.resolve c false))
    (y : EnhancedState (D.resolve c true)) :
    y.lift.state = Function.update x.lift.state c true ↔ y.state = x.state := by
  constructor
  · intro h
    funext k
    have h1 := congrFun h (PD.skip c k)
    rw [Function.update_of_ne (PD.skip_ne c k), y.lift_state_skip k, x.lift_state_skip k] at h1
    exact h1
  · intro h
    funext k'
    by_cases hk : k' = c
    · rw [hk, Function.update_self, y.lift_state_self]
    · rw [Function.update_of_ne hk]
      obtain ⟨k, rfl⟩ : ∃ k, PD.skip c k = k' := ⟨PD.unskip c k' hk, PD.skip_unskip c k' hk⟩
      rw [y.lift_state_skip k, x.lift_state_skip k]
      exact congrFun h k

/-- **The zero pattern of the saddle map on canonical cycles.**  The image of the idempotent of
a colouring `x` of the `0`-smoothing has a nonzero value at a colouring `y` of the `1`-smoothing
exactly when `x` and `y` have the same state and their lifts give every arc of `D` the same
label. -/
theorem leeCoord_leeSaddle_leeCanonicalCycle_ne_zero_iff (hD : IsMergeSplit D)
    (x : EnhancedState (D.resolve c false)) (y : EnhancedState (D.resolve c true)) :
    leeCoord y (leeSaddle D c (leeCanonicalCycle x)) ≠ 0 ↔
      y.state = x.state ∧ ∀ z : D.Edge,
        y.lift.label (D.circleOf y.lift.state z) = x.lift.label (D.circleOf x.lift.state z) := by
  rw [leeCoord_leeSaddle_leeCanonicalCycle hD]
  have hu : (resolveSign c true y.state : ℚ) ≠ 0 := by
    exact_mod_cast resolveSign_ne_zero c true y.state
  have hx0 : x.lift.state c = false := x.lift_state_self
  constructor
  · intro h
    have hW := right_ne_zero_of_mul (right_ne_zero_of_mul h)
    obtain ⟨c', hc'⟩ := LeeCube.exists_wEntry_ne_zero D.circleOf _ _ hW
    obtain ⟨a1, a2, a3⟩ := (LeeCube.wEntry_ne_zero_iff D.circleOf _ _ c' _ _).1 hc'
    have a2' : y.lift.state = Function.update x.lift.state c' true := a2
    have hcc : c' = c := by
      by_contra hne
      have h1 := congrFun a2' c
      rw [Function.update_of_ne (Ne.symm hne), y.lift_state_self, hx0] at h1
      exact Bool.noConfusion h1
    rw [hcc] at a2'
    exact ⟨(lift_state_eq_update_iff x y).1 a2', fun z => congrFun a3 z⟩
  · rintro ⟨h1, h2⟩
    have a2 : y.lift.state = Function.update x.lift.state c true :=
      (lift_state_eq_update_iff x y).2 h1
    rw [LeeCube.wMatrix_apply_of D.circleOf _ _ (c := c) hx0 a2]
    refine mul_ne_zero hu (mul_ne_zero x.heightSign_ne_zero (mul_ne_zero ?_ ?_))
    · have : CubeCommutes.edgeSign x.lift.state c ≠ 0 := pow_ne_zero _ (by norm_num)
      exact_mod_cast this
    · exact (LeeCube.wEntry_ne_zero_iff D.circleOf _ _ c _ _).2 ⟨hx0, a2, funext h2⟩

end Matrix

section Targets

/-- The lift of an enhanced state of a smoothed diagram labels the circle through a dart away
from the smoothed crossing as the enhanced state labels the circle through that dart. -/
theorem EnhancedState.lift_label_dartCircle (x : EnhancedState (D.resolve c e))
    (d : (D.resolve c e).Dart) :
    x.lift.label (D.dartCircle x.lift.state (D.resolveDart c e d)) =
      x.label ((D.resolve c e).dartCircle x.state d) := by
  have h := x.isResolveLift_lift.2 ((D.resolve c e).edgeOf d)
  rw [D.circleOf_resolveArc_edgeOf c x.lift_state_self d] at h
  exact h

/-- If the two arcs of the smoothing at `c` carry the same label in the colouring `x` of the
`0`-smoothing, there is a colouring `y` of the `1`-smoothing with the same state whose lift
gives every arc of `D` the label that the lift of `x` gives it. -/
theorem exists_saddle_target (hD : IsMergeSplit D) (x : EnhancedState (D.resolve c false))
    (hx : x.lift.label (D.dartCircle x.lift.state (c, 0)) =
      x.lift.label (D.dartCircle x.lift.state (c, 2))) :
    ∃ y : EnhancedState (D.resolve c true), y.state = x.state ∧ ∀ z : D.Edge,
      y.lift.label (D.circleOf y.lift.state z) = x.lift.label (D.circleOf x.lift.state z) := by
  have hMS := hD x.lift.state c x.lift_state_self
  have hg := D.circleOf_surjective (Function.update x.lift.state c true)
  let Y : EnhancedState D := ⟨Function.update x.lift.state c true, fun C' =>
    x.lift.label (D.circleOf x.lift.state (Function.surjInv hg C'))⟩
  have hYc : Y.state c = true := Function.update_self c true x.lift.state
  have hY : (Y.restrict c true).lift = Y := Y.lift_restrict hYc
  refine ⟨Y.restrict c true, ?_, fun z => ?_⟩
  · refine (lift_state_eq_update_iff x (Y.restrict c true)).1 ?_
    rw [hY]
  · rw [hY]
    exact LeeCube.col_surjInv_of_mergeOrSplit hMS hg (κ := x.lift.label) hx z

end Targets

end KhovanovB
