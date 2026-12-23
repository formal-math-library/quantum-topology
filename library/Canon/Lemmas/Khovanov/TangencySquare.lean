/-
The square of saddle maps between the four smoothings of two crossings of a diagram.
-/
import Canon.Lemmas.Khovanov.SaddleSquare
import Canon.Lemmas.Khovanov.SaddleMap
import Canon.Lemmas.Khovanov.EdgeMapCommute
import Canon.Lemmas.Diagram.ResolveCommute
import Canon.Lemmas.Diagram.BigonSmoothings

/-!
# The square of the tangency move

Let `a`, `b` be two different crossings of a diagram `D₁`, and `D₁(∗uv)` the diagram in which `a`
is smoothed by `u` and `b` by `v`.  The chains of the four diagrams `D₁(∗uv)` are joined by the
four sides of a square, `KhovanovB.saddleSquareFst` and `KhovanovB.saddleSquareSnd`: the two
sides that change the smoothing of `a` and the two sides that change the smoothing of `b`.  This
file proves that inside the chains of `D₁` they are the maps of the edges of the cube that change
`a` and `b`, that the square which they form commutes, that they commute with the maps of the
edges of the cubes of the smoothed diagrams and with their differentials, and that they lower
the degree by one.  The sides are the maps of `KhovanovB.tangencyMaps`, which is defined on these
results.

## Main results

* `KhovanovB.edgeMap_resolveIncl`: the maps of the edges of the cube of a smoothed diagram are
  the maps of the edges of the cube of the diagram at the other crossings.
* `KhovanovB.saddleMap_edgeMap`, `KhovanovB.saddleMap_mul_state`: the saddle map commutes with
  the maps of the edges of the two smoothed cubes, and with the multiplication by a function of
  the state.
* `KhovanovB.resolveIncl_tangencyMaps_fst`, `KhovanovB.resolveIncl_tangencyMaps_snd`: the sides
  inside the chains of `D₁`.
* `KhovanovB.tangencyMaps_snd_tangencyMaps_fst`: the square commutes.
* `KhovanovB.differential_tangencyMaps_fst`, `KhovanovB.differential_tangencyMaps_snd`: the sides
  are maps of complexes.
* `KhovanovB.tangencyMaps_fst_mem_bracketPiece`, `KhovanovB.tangencyMaps_snd_mem_bracketPiece`:
  their degree.
* `KhovanovB.differential_resolveIncl_false_false` and the three theorems after it: the complex
  of a diagram with two crossings is the total complex of the square.
* `Diagram.PD.resolveTwo_comm`, `Diagram.PD.resolveTwo_eq_addLoop_of_bigon`: the double
  smoothings in either order, and at the corners of a face with two sides.
-/

namespace Diagram

namespace PD

variable (D : PD)

/-- The two crossings can be smoothed in either order: the diagram `D(∗uv)` for the crossings
`a`, `b` is the diagram `D(∗vu)` for the crossings `b`, `a`. -/
theorem resolveTwo_comm {a b : D.Crossing} (hab : a ≠ b) (u v : Bool) :
    D.resolveTwo a b hab u v = D.resolveTwo b a hab.symm v u :=
  D.resolve_resolve_comm hab u v

/-- **The smoothings at the corners of a face with two sides.**  Let the arcs from the darts
after `p` and after `q` counterclockwise lead to `q` and to `p`, at two different crossings, so
that the two arcs bound a face with two sides.  Smooth both crossings so that the two sides are
joined at each corner: the sides close up to a circle, and the diagram is the diagram with the
other smoothing at the second corner together with one more circle without crossings. -/
theorem resolveTwo_eq_addLoop_of_bigon {p q : D.Dart} (hpq : p.1 ≠ q.1)
    (h₁ : D.edge (D.rot p) = q) (h₂ : D.edge (D.rot q) = p) :
    D.resolveTwo p.1 q.1 hpq (D.isOver p) (D.isOver q) =
      (D.resolveTwo p.1 q.1 hpq (D.isOver p) (!D.isOver q)).addLoop := by
  have hc := D.resolve_edge_of_bigon hpq h₁ h₂ (β := D.isOver p) rfl
  have ho : (D.resolve p.1 (D.isOver p)).isOver (unskip p.1 q.1 hpq.symm, q.2) = D.isOver q := by
    show D.isOver (skip p.1 (unskip p.1 q.1 hpq.symm), q.2) = D.isOver q
    rw [skip_unskip]
  exact (D.resolve p.1 (D.isOver p)).resolve_eq_addLoop_of_curl hc ho

end PD

end Diagram

namespace KhovanovB

open Diagram Finset

section Face

variable (R : Type*) [CommRing R] {D : PD} {c : D.Crossing} {e : Bool}

/-- The sign of a smoothing is `1` or `-1`. -/
theorem natAbs_resolveSign {n : ℕ} (c : Fin n) (e : Bool) (t : Fin (n - 1) → Bool) :
    (resolveSign c e t).natAbs = 1 := by
  have h := congrArg Int.natAbs (resolveSign_mul_self c e t)
  rw [Int.natAbs_mul] at h
  exact Nat.eq_one_of_mul_eq_one_right h

/-- The entries of the edges that change a crossing `k` of the diagram smoothed at `c` are the
entries of the edges of `D` that change the same crossing, between the lifts. -/
theorem edgeIncidence_lift (k : (D.resolve c e).Crossing)
    (x y : EnhancedState (D.resolve c e)) :
    edgeIncidence mulCoeff comulCoeff D (PD.skip c k) x.lift y.lift =
      edgeIncidence mulCoeff comulCoeff (D.resolve c e) k x y := by
  by_cases h : x.state k = false ∧ y.state k = true
  · have hx : x.lift.state (PD.skip c k) = false := (x.lift_state_skip k).trans h.1
    have hy : y.lift.state (PD.skip c k) = true := (y.lift_state_skip k).trans h.2
    rw [← natAbs_incidence_eq (PD.skip c k) x.lift y.lift hx hy,
      ← natAbs_incidence_eq k x y h.1 h.2]
    have h2 : incidence D x.lift y.lift =
        resolveSign c e x.state * incidence (D.resolve c e) x y * resolveSign c e y.state :=
      x.isResolveLift_lift.cubeIncidence_eq (isMergeSplit_of_isPlanar D.isPlanar) mulCoeff
        comulCoeff (by decide) (by decide) y.isResolveLift_lift
    have hsx : (resolveSign c e x.state).natAbs = 1 := natAbs_resolveSign c e _
    have hsy : (resolveSign c e y.state).natAbs = 1 := natAbs_resolveSign c e _
    rw [h2, Int.natAbs_mul, Int.natAbs_mul, hsx, hsy, one_mul, mul_one]
  · have h1 : edgeIncidence mulCoeff comulCoeff D (PD.skip c k) x.lift y.lift = 0 := by
      by_contra h0
      obtain ⟨h2, h3⟩ := edgeIncidence_ne_zero h0
      refine h ⟨(x.lift_state_skip k).symm.trans h2, ?_⟩
      rw [← y.lift_state_skip k, h3, Function.update_self]
    have h2 : edgeIncidence mulCoeff comulCoeff (D.resolve c e) k x y = 0 := by
      by_contra h0
      obtain ⟨h2, h3⟩ := edgeIncidence_ne_zero h0
      exact h ⟨h2, by rw [h3, Function.update_self]⟩
    rw [h1, h2]

/-- **The cube of a smoothed diagram is a face of the cube of the diagram.**  On the chains of
the diagram smoothed at `c`, taken as chains of `D`, the map of the edges of the cube of `D` that
change another crossing is the map of the edges of the cube of the smoothed diagram that change
this crossing. -/
theorem edgeMap_resolveIncl (k : (D.resolve c e).Crossing)
    (y : EnhancedState (D.resolve c e) → R) :
    edgeMap R D (PD.skip c k) (resolveIncl R D c e y) =
      resolveIncl R D c e (edgeMap R (D.resolve c e) k y) := by
  funext T
  rw [edgeMap_apply]
  have h1 : ∀ S : EnhancedState D,
      resolveIncl R D c e y S * (edgeIncidence mulCoeff comulCoeff D (PD.skip c k) S T : R) =
        if S.state c = e then
          y (S.restrict c e) * (edgeIncidence mulCoeff comulCoeff D (PD.skip c k) S T : R)
        else 0 := by
    intro S
    rw [resolveIncl_apply]
    by_cases hS : S.state c = e
    · rw [if_pos hS, if_pos hS]
    · rw [if_neg hS, if_neg hS, zero_mul]
  rw [Finset.sum_congr rfl (fun S _ => h1 S),
    sum_ite_state_eq (fun S =>
      y (S.restrict c e) * (edgeIncidence mulCoeff comulCoeff D (PD.skip c k) S T : R))]
  by_cases hT : T.state c = e
  · rw [resolveIncl_apply, if_pos hT, edgeMap_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [x.restrict_lift, ← edgeIncidence_lift k x (T.restrict c e), T.lift_restrict hT]
  · rw [resolveIncl_apply_of_ne R _ hT]
    refine Finset.sum_eq_zero fun x _ => ?_
    have h0 : edgeIncidence mulCoeff comulCoeff D (PD.skip c k) x.lift T = 0 := by
      by_contra h
      obtain ⟨-, h3⟩ := edgeIncidence_ne_zero h
      apply hT
      rw [h3, Function.update_of_ne (PD.skip_ne c k).symm, x.lift_state_self]
    rw [h0, Int.cast_zero, mul_zero]

/-- The part of a chain of the smoothed diagram, taken as a chain of `D`, is the chain. -/
theorem resolvePart_resolveIncl (y : EnhancedState (D.resolve c e) → R) :
    resolvePart R D c e (resolveIncl R D c e y) = y := by
  funext x
  rw [resolvePart_apply, resolveIncl_apply_lift]

end Face

section Saddle

variable (R : Type*) [CommRing R] {D : PD} {c : D.Crossing}

/-- **The saddle map is a map of cubes.**  It commutes with the maps of the edges of the cubes of
the two smoothings of `c` that change any other crossing. -/
theorem saddleMap_edgeMap (k : (D.resolve c false).Crossing)
    (y : EnhancedState (D.resolve c false) → R) :
    saddleMap R D c (edgeMap R (D.resolve c false) k y) =
      edgeMap R (D.resolve c true) k (saddleMap R D c y) := by
  apply resolveIncl_injective R (D := D) (c := c) (e := true)
  have h1 := resolveIncl_saddleMap R (D := D) (c := c) (edgeMap R (D.resolve c false) k y)
  have h2 := edgeMap_resolveIncl R (D := D) (c := c) (e := false) k y
  have h3 := edgeMap_resolveIncl R (D := D) (c := c) (e := true) k (saddleMap R D c y)
  have h4 := resolveIncl_saddleMap R (D := D) (c := c) y
  have h5 := LinearMap.congr_fun (edgeMap_comp_comm R D.isPlanar (PD.skip c k) c)
    (resolveIncl R D c false y)
  exact h1.trans ((congrArg (edgeMap R D c) h2.symm).trans
    (h5.trans ((congrArg (edgeMap R D (PD.skip c k)) h4.symm).trans h3)))

/-- A nonzero entry of the saddle map joins two enhanced states with the same smoothings at the
other crossings. -/
theorem state_eq_of_edgeIncidence_lift_ne_zero {x₀ : EnhancedState (D.resolve c false)}
    {x₁ : EnhancedState (D.resolve c true)}
    (h : edgeIncidence mulCoeff comulCoeff D c x₀.lift x₁.lift ≠ 0) :
    (x₁.state : Fin (D.numCrossings - 1) → Bool) = x₀.state := by
  obtain ⟨-, h2⟩ := edgeIncidence_ne_zero h
  funext j
  have h1 := x₁.lift_state_skip j
  have h0 := x₀.lift_state_skip j
  rw [h2, Function.update_of_ne (PD.skip_ne c j)] at h1
  exact h1.symm.trans h0

/-- The saddle map commutes with the multiplication of the coefficients by a function of the
state. -/
theorem saddleMap_mul_state (g : (Fin (D.numCrossings - 1) → Bool) → R)
    (y : EnhancedState (D.resolve c false) → R) :
    saddleMap R D c (fun x => g x.state * y x) =
      fun x₁ => g x₁.state * saddleMap R D c y x₁ := by
  funext x₁
  rw [saddleMap_apply, saddleMap_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₀ _ => ?_
  by_cases h : edgeIncidence mulCoeff comulCoeff D c x₀.lift x₁.lift = 0
  · rw [h, Int.cast_zero, mul_zero, mul_zero, mul_zero]
  · rw [state_eq_of_edgeIncidence_lift_ne_zero h]
    ring

end Saddle

section Square

variable (R : Type*) [CommRing R] {D₁ : PD} {a b : D₁.Crossing} (hab : a ≠ b)

/-- The saddle map at `a` carries the chains with the smoothing `v` at `b` to chains with the
smoothing `v` at `b`: on them it is the side of the square from `D₁(∗0v)` to `D₁(∗1v)`. -/
theorem saddleMap_resolveIncl (v : Bool)
    (y : EnhancedState (D₁.resolveTwo a b hab false v) → R) :
    saddleMap R D₁ a (resolveIncl R (D₁.resolve a false) (PD.unskip a b hab.symm) v y) =
      resolveIncl R (D₁.resolve a true) (PD.unskip a b hab.symm) v
        (saddleSquareFst R D₁ a b hab v y) := by
  funext T
  by_cases hT : T.state (PD.unskip a b hab.symm) = v
  · exact ((resolveIncl_apply R _ T).trans
      ((if_pos hT).trans (resolvePart_apply_restrict R _ hT))).symm
  · refine Eq.trans ?_ ((resolveIncl_apply R _ T).trans (if_neg hT)).symm
    refine (saddleMap_apply R _ T).trans (Finset.sum_eq_zero fun x₀ _ => ?_)
    by_cases h : edgeIncidence mulCoeff comulCoeff D₁ a x₀.lift T.lift = 0
    · rw [h, Int.cast_zero, mul_zero]
    · have hst := state_eq_of_edgeIncidence_lift_ne_zero h
      have h0 : resolveIncl R (D₁.resolve a false) (PD.unskip a b hab.symm) v y x₀ = 0 :=
        resolveIncl_apply_of_ne R _ (fun h' => hT ((congrFun hst _).trans h'))
      rw [h0, zero_mul]

/-- **The first side of the square inside the cube.**  On the chains of `D₁(∗0v)`, taken as
chains of `D₁`, the map of the edges of the cube of `D₁` that change `a` is the side of the
square from `D₁(∗0v)` to `D₁(∗1v)`. -/
theorem resolveIncl_tangencyMaps_fst (v : Bool)
    (y : EnhancedState (D₁.resolveTwo a b hab false v) → R) :
    resolveIncl R D₁ a true (resolveIncl R (D₁.resolve a true) (PD.unskip a b hab.symm) v
        (saddleSquareFst R D₁ a b hab v y)) =
      edgeMap R D₁ a (resolveIncl R D₁ a false
        (resolveIncl R (D₁.resolve a false) (PD.unskip a b hab.symm) v y)) :=
  (congrArg (resolveIncl R D₁ a true) (saddleMap_resolveIncl R hab v y).symm).trans
    (resolveIncl_saddleMap R _)

/-- **The second side of the square inside the cube.**  On the chains of `D₁(∗u0)`, taken as
chains of `D₁`, the map of the edges of the cube of `D₁` that change `b` is the side of the
square from `D₁(∗u0)` to `D₁(∗u1)`. -/
theorem resolveIncl_tangencyMaps_snd (u : Bool)
    (y : EnhancedState (D₁.resolveTwo a b hab u false) → R) :
    resolveIncl R D₁ a u (resolveIncl R (D₁.resolve a u) (PD.unskip a b hab.symm) true
        (saddleSquareSnd R D₁ a b hab u y)) =
      edgeMap R D₁ b (resolveIncl R D₁ a u
        (resolveIncl R (D₁.resolve a u) (PD.unskip a b hab.symm) false y)) := by
  have h := edgeMap_resolveIncl R (D := D₁) (c := a) (e := u) (PD.unskip a b hab.symm)
    (resolveIncl R (D₁.resolve a u) (PD.unskip a b hab.symm) false y)
  rw [PD.skip_unskip] at h
  exact (congrArg (resolveIncl R D₁ a u)
    (resolveIncl_saddleMap R (D := D₁.resolve a u) (c := PD.unskip a b hab.symm) y)).trans h.symm

/-- **The square of the tangency move commutes**: from the chains of `D₁(∗00)` to the chains of
`D₁(∗11)`, the composite through `D₁(∗10)` is the composite through `D₁(∗01)`. -/
theorem tangencyMaps_snd_tangencyMaps_fst
    (y : EnhancedState (D₁.resolveTwo a b hab false false) → R) :
    saddleSquareSnd R D₁ a b hab true (saddleSquareFst R D₁ a b hab false y) =
      saddleSquareFst R D₁ a b hab true (saddleSquareSnd R D₁ a b hab false y) := by
  apply resolveIncl_injective R (D := D₁.resolve a true) (c := PD.unskip a b hab.symm) (e := true)
  apply resolveIncl_injective R (D := D₁) (c := a) (e := true)
  have h1 := resolveIncl_tangencyMaps_snd R hab true (saddleSquareFst R D₁ a b hab false y)
  have h2 := resolveIncl_tangencyMaps_fst R hab false y
  have h3 := resolveIncl_tangencyMaps_fst R hab true (saddleSquareSnd R D₁ a b hab false y)
  have h4 := resolveIncl_tangencyMaps_snd R hab false y
  have h5 := LinearMap.congr_fun (edgeMap_comp_comm R D₁.isPlanar a b)
    (resolveIncl R D₁ a false
      (resolveIncl R (D₁.resolve a false) (PD.unskip a b hab.symm) false y))
  exact h1.trans ((congrArg (edgeMap R D₁ b) h2).trans
    (h5.trans ((congrArg (edgeMap R D₁ a) h4.symm).trans h3.symm)))

/-- **The first side of the square is a map of cubes.**  It commutes with the maps of the edges
of the cubes of `D₁(∗0v)` and `D₁(∗1v)` that change any crossing. -/
theorem tangencyMaps_fst_edgeMap (v : Bool) (k : (D₁.resolveTwo a b hab false v).Crossing)
    (y : EnhancedState (D₁.resolveTwo a b hab false v) → R) :
    saddleSquareFst R D₁ a b hab v (edgeMap R (D₁.resolveTwo a b hab false v) k y) =
      edgeMap R (D₁.resolveTwo a b hab true v) k (saddleSquareFst R D₁ a b hab v y) := by
  apply resolveIncl_injective R (D := D₁.resolve a true) (c := PD.unskip a b hab.symm) (e := v)
  have h1 := saddleMap_resolveIncl R hab v (edgeMap R (D₁.resolveTwo a b hab false v) k y)
  have h2 := edgeMap_resolveIncl R (D := D₁.resolve a false) (c := PD.unskip a b hab.symm)
    (e := v) k y
  have h3 := saddleMap_edgeMap R (D := D₁) (c := a) (PD.skip (PD.unskip a b hab.symm) k)
    (resolveIncl R (D₁.resolve a false) (PD.unskip a b hab.symm) v y)
  have h4 := saddleMap_resolveIncl R hab v y
  have h5 := edgeMap_resolveIncl R (D := D₁.resolve a true) (c := PD.unskip a b hab.symm)
    (e := v) k (saddleSquareFst R D₁ a b hab v y)
  exact h1.symm.trans ((congrArg (saddleMap R D₁ a) h2.symm).trans (h3.trans
    ((congrArg (edgeMap R (D₁.resolve a true) (PD.skip (PD.unskip a b hab.symm) k)) h4).trans
      h5)))

/-- **The second side of the square is a map of cubes.**  It commutes with the maps of the edges
of the cubes of `D₁(∗u0)` and `D₁(∗u1)` that change any crossing. -/
theorem tangencyMaps_snd_edgeMap (u : Bool) (k : (D₁.resolveTwo a b hab u false).Crossing)
    (y : EnhancedState (D₁.resolveTwo a b hab u false) → R) :
    saddleSquareSnd R D₁ a b hab u (edgeMap R (D₁.resolveTwo a b hab u false) k y) =
      edgeMap R (D₁.resolveTwo a b hab u true) k (saddleSquareSnd R D₁ a b hab u y) :=
  saddleMap_edgeMap R k y

/-- The first side of the square commutes with the multiplication of the coefficients by a
function of the state. -/
theorem tangencyMaps_fst_mul_state (v : Bool) (g : (Fin (D₁.numCrossings - 1 - 1) → Bool) → R)
    (y : EnhancedState (D₁.resolveTwo a b hab false v) → R) :
    saddleSquareFst R D₁ a b hab v (fun x => g x.state * y x) =
      fun x₁ => g x₁.state * saddleSquareFst R D₁ a b hab v y x₁ := by
  have h1 : resolveIncl R (D₁.resolve a false) (PD.unskip a b hab.symm) v
        (fun x => g x.state * y x) =
      fun S => g (fun k => S.state (PD.skip (PD.unskip a b hab.symm) k)) *
        resolveIncl R (D₁.resolve a false) (PD.unskip a b hab.symm) v y S := by
    funext S
    by_cases hS : S.state (PD.unskip a b hab.symm) = v
    · exact ((resolveIncl_apply R _ S).trans (if_pos hS)).trans
        (congrArg (_ * ·) ((resolveIncl_apply R y S).trans (if_pos hS)).symm)
    · exact ((resolveIncl_apply R _ S).trans (if_neg hS)).trans
        (by rw [resolveIncl_apply_of_ne R y hS, mul_zero])
  have h2 := saddleMap_mul_state R (D := D₁) (c := a)
    (fun s => g (fun k => s (PD.skip (PD.unskip a b hab.symm) k)))
    (resolveIncl R (D₁.resolve a false) (PD.unskip a b hab.symm) v y)
  funext x₁
  have e1 : saddleSquareFst R D₁ a b hab v (fun x => g x.state * y x) x₁ =
      saddleMap R D₁ a (resolveIncl R (D₁.resolve a false) (PD.unskip a b hab.symm) v
        (fun x => g x.state * y x)) (EnhancedState.lift (D := D₁.resolve a true)
          (c := PD.unskip a b hab.symm) (e := v) x₁) := resolvePart_apply R _ x₁
  have e2 : saddleSquareFst R D₁ a b hab v y x₁ =
      saddleMap R D₁ a (resolveIncl R (D₁.resolve a false) (PD.unskip a b hab.symm) v y)
        (EnhancedState.lift (D := D₁.resolve a true) (c := PD.unskip a b hab.symm) (e := v) x₁) :=
    resolvePart_apply R _ x₁
  have e3 := congrFun ((congrArg (saddleMap R D₁ a) h1).trans h2)
    (EnhancedState.lift (D := D₁.resolve a true) (c := PD.unskip a b hab.symm) (e := v) x₁)
  have e4 : (fun k => (EnhancedState.lift (D := D₁.resolve a true)
      (c := PD.unskip a b hab.symm) (e := v) x₁).state (PD.skip (PD.unskip a b hab.symm) k)) =
      x₁.state := funext fun k => EnhancedState.lift_state_skip x₁ k
  exact e1.trans (e3.trans (congrArg₂ (· * ·) (congrArg g e4) e2.symm))

/-- The second side of the square commutes with the multiplication of the coefficients by a
function of the state. -/
theorem tangencyMaps_snd_mul_state (u : Bool) (g : (Fin (D₁.numCrossings - 1 - 1) → Bool) → R)
    (y : EnhancedState (D₁.resolveTwo a b hab u false) → R) :
    saddleSquareSnd R D₁ a b hab u (fun x => g x.state * y x) =
      fun x₁ => g x₁.state * saddleSquareSnd R D₁ a b hab u y x₁ :=
  saddleMap_mul_state R (D := D₁.resolve a u) (c := PD.unskip a b hab.symm) g y

/-- **The first side of the square is a map of complexes**: it commutes with the Khovanov
differentials of `D₁(∗0v)` and `D₁(∗1v)`. -/
theorem differential_tangencyMaps_fst (v : Bool)
    (y : EnhancedState (D₁.resolveTwo a b hab false v) → R) :
    differential R (D₁.resolveTwo a b hab true v) (saddleSquareFst R D₁ a b hab v y) =
      saddleSquareFst R D₁ a b hab v (differential R (D₁.resolveTwo a b hab false v) y) := by
  have hL := differential_eq_sum_edgeMap R (D := D₁.resolveTwo a b hab true v)
    (saddleSquareFst R D₁ a b hab v y)
  have hR := differential_eq_sum_edgeMap R (D := D₁.resolveTwo a b hab false v) y
  refine hL.trans (Eq.trans ?_ (congrArg (saddleSquareFst R D₁ a b hab v) hR).symm)
  refine Eq.trans ?_ (map_sum (saddleSquareFst R D₁ a b hab v) _ _).symm
  refine Finset.sum_congr rfl fun k _ => ?_
  exact (congrArg (edgeMap R (D₁.resolveTwo a b hab true v) k)
    (tangencyMaps_fst_mul_state R hab v
      (fun s => ((edgeSign (D := D₁.resolveTwo a b hab false v) s k : ℤ) : R)) y).symm).trans
    (tangencyMaps_fst_edgeMap R hab v k _).symm

/-- **The second side of the square is a map of complexes**: it commutes with the Khovanov
differentials of `D₁(∗u0)` and `D₁(∗u1)`. -/
theorem differential_tangencyMaps_snd (u : Bool)
    (y : EnhancedState (D₁.resolveTwo a b hab u false) → R) :
    differential R (D₁.resolveTwo a b hab u true) (saddleSquareSnd R D₁ a b hab u y) =
      saddleSquareSnd R D₁ a b hab u (differential R (D₁.resolveTwo a b hab u false) y) :=
  differential_saddleMap R y

/-- The first side of the square keeps the height and lowers the degree by one. -/
theorem tangencyMaps_fst_mem_bracketPiece (v : Bool)
    {y : EnhancedState (D₁.resolveTwo a b hab false v) → R} {i j : ℤ}
    (hy : y ∈ bracketPiece R (D₁.resolveTwo a b hab false v) i j) :
    saddleSquareFst R D₁ a b hab v y ∈ bracketPiece R (D₁.resolveTwo a b hab true v) i (j - 1) := by
  have h1 := (resolveIncl_mem_bracketPiece_iff R (D := D₁.resolve a false)
    (c := PD.unskip a b hab.symm) (e := v) y i j).2 hy
  have h2 := saddleMap_mem_bracketPiece R (D := D₁) (c := a) h1
  have h3 : resolveIncl R (D₁.resolve a true) (PD.unskip a b hab.symm) v
      (saddleSquareFst R D₁ a b hab v y) ∈ bracketPiece R (D₁.resolve a true)
        (i + if v = true then 1 else 0) (j - 1 + if v = true then 1 else 0) := by
    have e : j - 1 + (if v = true then (1 : ℤ) else 0) = j + (if v = true then 1 else 0) - 1 := by
      ring
    rw [e]
    exact (saddleMap_resolveIncl R hab v y) ▸ h2
  exact (resolveIncl_mem_bracketPiece_iff R (D := D₁.resolve a true)
    (c := PD.unskip a b hab.symm) (e := v) _ i (j - 1)).1 h3

/-- **The shifts of the four diagrams.**  A chain of `D₁(∗uv)`, taken as a chain of `D₁`, has its
height and its degree raised by the number of `1`-smoothings among `u` and `v`. -/
theorem resolveIncl_resolveIncl_mem_bracketPiece_iff (u v : Bool)
    (y : EnhancedState (D₁.resolveTwo a b hab u v) → R) (i j : ℤ) :
    resolveIncl R D₁ a u (resolveIncl R (D₁.resolve a u) (PD.unskip a b hab.symm) v y) ∈
        bracketPiece R D₁ (i + ((if u = true then 1 else 0) + if v = true then 1 else 0))
          (j + ((if u = true then 1 else 0) + if v = true then 1 else 0)) ↔
      y ∈ bracketPiece R (D₁.resolveTwo a b hab u v) i j := by
  have h1 := resolveIncl_mem_bracketPiece_iff R (D := D₁) (c := a) (e := u)
    (resolveIncl R (D₁.resolve a u) (PD.unskip a b hab.symm) v y)
    (i + if v = true then 1 else 0) (j + if v = true then 1 else 0)
  have h2 := resolveIncl_mem_bracketPiece_iff R (D := D₁.resolve a u)
    (c := PD.unskip a b hab.symm) (e := v) y i j
  have ei : i + (((if u = true then 1 else 0) : ℤ) + if v = true then 1 else 0) =
      i + (if v = true then 1 else 0) + if u = true then 1 else 0 := by ring
  have ej : j + (((if u = true then 1 else 0) : ℤ) + if v = true then 1 else 0) =
      j + (if v = true then 1 else 0) + if u = true then 1 else 0 := by ring
  rw [ei, ej]
  exact h1.trans h2

/-- The second side of the square keeps the height and lowers the degree by one. -/
theorem tangencyMaps_snd_mem_bracketPiece (u : Bool)
    {y : EnhancedState (D₁.resolveTwo a b hab u false) → R} {i j : ℤ}
    (hy : y ∈ bracketPiece R (D₁.resolveTwo a b hab u false) i j) :
    saddleSquareSnd R D₁ a b hab u y ∈ bracketPiece R (D₁.resolveTwo a b hab u true) i (j - 1) :=
  saddleMap_mem_bracketPiece R hy

end Square

section Total

variable (R : Type*) [CommRing R]

/-- The map of the edges that change `c` vanishes on the chains over the enhanced states with
the `1`-smoothing at `c`. -/
theorem edgeMap_eq_zero_of_state {D : PD} (c : D.Crossing) (f : EnhancedState D → R)
    (hf : ∀ S, f S ≠ 0 → S.state c = true) : edgeMap R D c f = 0 := by
  funext T
  rw [edgeMap_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : f x = 0
  · rw [hx, zero_mul]
  · have h0 : edgeIncidence mulCoeff comulCoeff D c x T = 0 := by
      by_contra h
      obtain ⟨h2, -⟩ := edgeIncidence_ne_zero h
      rw [hf x hx] at h2
      exact Bool.noConfusion h2
    rw [h0, Int.cast_zero, mul_zero]

variable {D₁ : PD} {a b : D₁.Crossing} (hab : a ≠ b)

/-- A chain of `D₁(∗uv)`, taken as a chain of `D₁`, lies over the enhanced states with the
smoothing `u` at `a`. -/
theorem state_fst_of_resolveIncl_ne_zero (u v : Bool)
    (y : EnhancedState (D₁.resolveTwo a b hab u v) → R) {S : EnhancedState D₁}
    (hS : resolveIncl R D₁ a u
      (resolveIncl R (D₁.resolve a u) (PD.unskip a b hab.symm) v y) S ≠ 0) :
    S.state a = u := by
  by_contra h
  exact hS (resolveIncl_apply_of_ne R _ h)

/-- A chain of `D₁(∗uv)`, taken as a chain of `D₁`, lies over the enhanced states with the
smoothing `v` at `b`. -/
theorem state_snd_of_resolveIncl_ne_zero (u v : Bool)
    (y : EnhancedState (D₁.resolveTwo a b hab u v) → R) {S : EnhancedState D₁}
    (hS : resolveIncl R D₁ a u
      (resolveIncl R (D₁.resolve a u) (PD.unskip a b hab.symm) v y) S ≠ 0) :
    S.state b = v := by
  have ha := state_fst_of_resolveIncl_ne_zero R hab u v y hS
  have h1 : resolveIncl R (D₁.resolve a u) (PD.unskip a b hab.symm) v y (S.restrict a u) ≠ 0 :=
    fun h => hS (((resolveIncl_apply R _ S).trans (if_pos ha)).trans h)
  have h2 : (S.restrict a u).state (PD.unskip a b hab.symm) = v := by
    by_contra h
    exact h1 (resolveIncl_apply_of_ne R _ h)
  have h3 : (S.restrict a u).state (PD.unskip a b hab.symm) = S.state b :=
    congrArg S.state (PD.skip_unskip a b hab.symm)
  exact h3.symm.trans h2

/-- The sign of the edges that change `a`, in a diagram whose only crossings are `a` and `b`: it
is `-1` when `b` comes before `a` and carries the `1`-smoothing, and `1` otherwise. -/
theorem edgeSign_of_forall_eq_or {D : PD} {a b : D.Crossing} (h2 : ∀ c : D.Crossing, c = a ∨ c = b)
    (s : D.State) : edgeSign s a = if b < a ∧ s b = true then -1 else 1 := by
  unfold edgeSign
  by_cases h : b < a ∧ s b = true
  · have he : (Finset.univ.filter fun k : D.Crossing => k < a ∧ s k = true) = {b} := by
      ext k
      rw [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨-, hk, -⟩
        rcases h2 k with rfl | rfl
        · exact absurd hk (lt_irrefl _)
        · rfl
      · rintro rfl
        exact ⟨Finset.mem_univ _, h⟩
    rw [he, Finset.card_singleton, pow_one, if_pos h]
  · have he : (Finset.univ.filter fun k : D.Crossing => k < a ∧ s k = true) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro k - hk
      rcases h2 k with rfl | rfl
      · exact lt_irrefl _ hk.1
      · exact h hk
    rw [he, Finset.card_empty, pow_zero, if_neg h]

/-- **The differential of a diagram with two crossings.**  Let `a` and `b` be the only crossings
of `D₁`.  On a chain of `D₁(∗uv)`, taken as a chain of `D₁`, the Khovanov differential of `D₁` is
the sum of the maps of the edges that change `a` and of the edges that change `b`; the edges
that change the later of the two crossings have the sign `-` over the `1`-smoothing of the
earlier one. -/
theorem differential_resolveIncl_resolveIncl (h2 : ∀ c : D₁.Crossing, c = a ∨ c = b)
    (u v : Bool) (y : EnhancedState (D₁.resolveTwo a b hab u v) → R) :
    differential R D₁ (resolveIncl R D₁ a u
        (resolveIncl R (D₁.resolve a u) (PD.unskip a b hab.symm) v y)) =
      (if b < a ∧ v = true then (-1 : R) else 1) • edgeMap R D₁ a (resolveIncl R D₁ a u
          (resolveIncl R (D₁.resolve a u) (PD.unskip a b hab.symm) v y)) +
        (if a < b ∧ u = true then (-1 : R) else 1) • edgeMap R D₁ b (resolveIncl R D₁ a u
          (resolveIncl R (D₁.resolve a u) (PD.unskip a b hab.symm) v y)) := by
  have huniv : (Finset.univ : Finset D₁.Crossing) = {a, b} := by
    ext c
    rw [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun _ => h2 c, fun _ => Finset.mem_univ c⟩
  have hsign : ∀ (c d : D₁.Crossing) (w : Bool), (∀ k : D₁.Crossing, k = c ∨ k = d) →
      (∀ S : EnhancedState D₁, resolveIncl R D₁ a u
        (resolveIncl R (D₁.resolve a u) (PD.unskip a b hab.symm) v y) S ≠ 0 → S.state d = w) →
      (fun S : EnhancedState D₁ => (edgeSign S.state c : R) *
          resolveIncl R D₁ a u
            (resolveIncl R (D₁.resolve a u) (PD.unskip a b hab.symm) v y) S) =
        (if d < c ∧ w = true then (-1 : R) else 1) • resolveIncl R D₁ a u
          (resolveIncl R (D₁.resolve a u) (PD.unskip a b hab.symm) v y) := by
    intro c d w hcd hw
    funext S
    rw [Pi.smul_apply, smul_eq_mul]
    by_cases hS : resolveIncl R D₁ a u
        (resolveIncl R (D₁.resolve a u) (PD.unskip a b hab.symm) v y) S = 0
    · rw [hS, mul_zero, mul_zero]
    · rw [edgeSign_of_forall_eq_or hcd S.state, hw S hS]
      split_ifs <;> simp
  rw [differential_eq_sum_edgeMap, huniv, Finset.sum_pair hab,
    hsign a b v h2 (fun S hS => state_snd_of_resolveIncl_ne_zero R hab u v y hS),
    hsign b a u (fun k => (h2 k).symm)
      (fun S hS => state_fst_of_resolveIncl_ne_zero R hab u v y hS), map_smul, map_smul]

/-- **The complex of a diagram with two crossings is the total complex of the square.**  Let `a`
and `b` be the only crossings of `D₁`.  On the chains of `D₁(∗00)` the differential of `D₁` is
`ψ₁ + ψ₂`. -/
theorem differential_resolveIncl_false_false (h2 : ∀ c : D₁.Crossing, c = a ∨ c = b)
    (y : EnhancedState (D₁.resolveTwo a b hab false false) → R) :
    differential R D₁ (resolveIncl R D₁ a false
        (resolveIncl R (D₁.resolve a false) (PD.unskip a b hab.symm) false y)) =
      resolveIncl R D₁ a true (resolveIncl R (D₁.resolve a true) (PD.unskip a b hab.symm) false
          (saddleSquareFst R D₁ a b hab false y)) +
        resolveIncl R D₁ a false (resolveIncl R (D₁.resolve a false) (PD.unskip a b hab.symm) true
          (saddleSquareSnd R D₁ a b hab false y)) := by
  rw [differential_resolveIncl_resolveIncl R hab h2, if_neg (fun h => Bool.false_ne_true h.2),
    if_neg (fun h => Bool.false_ne_true h.2), one_smul, one_smul, resolveIncl_tangencyMaps_fst,
    resolveIncl_tangencyMaps_snd]

/-- On the chains of `D₁(∗10)` the differential of a diagram `D₁` with the two crossings `a`,
`b` only is `ψ₄` if `b` comes before `a`, and `-ψ₄` if `a` comes before `b`. -/
theorem differential_resolveIncl_true_false (h2 : ∀ c : D₁.Crossing, c = a ∨ c = b)
    (y : EnhancedState (D₁.resolveTwo a b hab true false) → R) :
    differential R D₁ (resolveIncl R D₁ a true
        (resolveIncl R (D₁.resolve a true) (PD.unskip a b hab.symm) false y)) =
      (if a < b then (-1 : R) else 1) • resolveIncl R D₁ a true
        (resolveIncl R (D₁.resolve a true) (PD.unskip a b hab.symm) true
          (saddleSquareSnd R D₁ a b hab true y)) := by
  rw [differential_resolveIncl_resolveIncl R hab h2, resolveIncl_tangencyMaps_snd,
    edgeMap_eq_zero_of_state R a _ (fun S hS =>
      state_fst_of_resolveIncl_ne_zero R hab true false y hS), smul_zero, zero_add]
  by_cases h : a < b
  · rw [if_pos ⟨h, rfl⟩, if_pos h]
  · rw [if_neg (fun h' => h h'.1), if_neg h]

/-- On the chains of `D₁(∗01)` the differential of a diagram `D₁` with the two crossings `a`,
`b` only is `-ψ₃` if `b` comes before `a`, and `ψ₃` if `a` comes before `b`. -/
theorem differential_resolveIncl_false_true (h2 : ∀ c : D₁.Crossing, c = a ∨ c = b)
    (y : EnhancedState (D₁.resolveTwo a b hab false true) → R) :
    differential R D₁ (resolveIncl R D₁ a false
        (resolveIncl R (D₁.resolve a false) (PD.unskip a b hab.symm) true y)) =
      (if b < a then (-1 : R) else 1) • resolveIncl R D₁ a true
        (resolveIncl R (D₁.resolve a true) (PD.unskip a b hab.symm) true
          (saddleSquareFst R D₁ a b hab true y)) := by
  rw [differential_resolveIncl_resolveIncl R hab h2, resolveIncl_tangencyMaps_fst,
    edgeMap_eq_zero_of_state R b _ (fun S hS =>
      state_snd_of_resolveIncl_ne_zero R hab false true y hS), smul_zero, add_zero]
  by_cases h : b < a
  · rw [if_pos ⟨h, rfl⟩, if_pos h]
  · rw [if_neg (fun h' => h h'.1), if_neg h]

/-- On the chains of `D₁(∗11)` the differential of a diagram `D₁` with the two crossings `a`,
`b` only vanishes. -/
theorem differential_resolveIncl_true_true (h2 : ∀ c : D₁.Crossing, c = a ∨ c = b)
    (y : EnhancedState (D₁.resolveTwo a b hab true true) → R) :
    differential R D₁ (resolveIncl R D₁ a true
        (resolveIncl R (D₁.resolve a true) (PD.unskip a b hab.symm) true y)) = 0 := by
  rw [differential_resolveIncl_resolveIncl R hab h2,
    edgeMap_eq_zero_of_state R a _ (fun S hS =>
      state_fst_of_resolveIncl_ne_zero R hab true true y hS),
    edgeMap_eq_zero_of_state R b _ (fun S hS =>
      state_snd_of_resolveIncl_ne_zero R hab true true y hS), smul_zero, smul_zero, add_zero]

end Total

end KhovanovB
