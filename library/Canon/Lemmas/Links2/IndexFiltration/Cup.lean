import Canon.Lemmas.Bordism.Higher.Cup
import Canon.Lemmas.Links2.FramedFunction.Curve

/-!
# Framed functions on the cup

The cup is the disc of dimension one, as a bordism from the empty set to its boundary.  Its height
is a framed function with one critical point, of index `0`.  A function that takes its greatest
values at the ends of the cup has a critical point.
-/

open HigherBord
open scoped ContDiff Manifold Topology

namespace Published2.IndexFiltration

open FramedFunction

/-- The parametrisation of the cup at one of its points. -/
noncomputable def cupChart (x : Total 1 1 0) (y : EuclideanSpace ℝ (Fin 1)) :
    (Fin 1 → ℝ) × (Fin 1 → ℝ) :=
  (fun _ => x.1 0 + lineCoordinate y, fun _ => 1 / 2 + 2 * (x.1 0 + lineCoordinate y) ^ 2)

variable {x : Total 1 1 0}

/-- The derivative of the parametrisation. -/
theorem fderiv_cupChart (u : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (cupChart x) 0 u = lineCoordinate u • (fun _ => 1, fun _ => 4 * x.1 0) := by
  have h1 := (lineCoordinate.hasFDerivAt (x := 0)).const_add (x.1 0)
  have h2 := ((hasFDerivAt_pi.2 fun _ : Fin 1 => h1).prodMk (hasFDerivAt_pi.2 fun _ : Fin 1 =>
    ((h1.pow 2).const_mul 2).const_add (1 / 2))).fderiv
  refine (DFunLike.congr_fun h2 u).trans (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
  · simp
  · simp
    ring

/-- The parametrisation of the cup. -/
theorem isParametrization_cupChart (hx : x ∈ cupSet) :
    IsParametrization cupSet x (cupChart x) := by
  have h1 : ContDiff ℝ ∞ (cupChart x) := by
    have := lineCoordinate.contDiff (n := ∞)
    unfold cupChart
    fun_prop
  refine ⟨.of_forall fun y => h1.contDiffAt, ?_, fun u w h => ?_, ?_⟩
  · refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simp [cupChart, Fin.fin_one_eq_zero i]
    · simpa [cupChart, Fin.fin_one_eq_zero i] using hx.1.symm
  · rw [fderiv_cupChart, fderiv_cupChart] at h
    exact lineCoordinate.injective (by simpa using congrFun (congrArg Prod.fst h) 0)
  · have h2 : Continuous fun y => (cupChart x y).2 0 := by
      have := h1.continuous
      fun_prop
    have h3 : (cupChart x 0).2 0 < 1 := by
      simpa [cupChart] using hx.1.symm.trans_lt hx.2
    exact (h2.continuousAt.eventually_lt_const h3).mono fun y hy => ⟨rfl, hy⟩

/-- The height of the cup is a framed function. -/
theorem isTypicalFamily_cup {k : ℤ} (hk : 0 ≤ k) :
    IsTypicalFamily 1 k cupSet (fun x => x.2.1 0) 0 := by
  refine ⟨PBordSimplex.cup.submersion, fun x _ => ⟨fun e => e.2.1 0, by fun_prop,
    .of_forall fun _ => rfl⟩, fun x hx => ⟨_, isParametrization_cupChart hx, ?_⟩,
      fun _ => continuousOn_const⟩
  have h1 : (deriv fun s => 1 / 2 + 2 * (x.1 0 + s) ^ 2) = fun s => 4 * (x.1 0 + s) :=
    funext fun s => ((((hasDerivAt_id s).const_add (x.1 0)).pow 2).const_mul 2).const_add (1 / 2)
      |>.deriv.trans (by simp; ring)
  have h2 : (deriv fun s => 4 * (x.1 0 + s)) = fun _ => 4 :=
    funext fun s => (((hasDerivAt_id s).const_add (x.1 0)).const_mul 4).deriv.trans (mul_one 4)
  refine (isTypicalPoint_curve_iff (h := fun s => 1 / 2 + 2 * (x.1 0 + s) ^ 2) (by fun_prop)
    (fun y => rfl) fderiv_cupChart).2 ?_
  rw [h1, h2]
  by_cases h0 : 4 * (x.1 0 + 0) = 0
  · exact .inr (.inl ⟨h0, by norm_num, hk, rfl⟩)
  · exact .inl ⟨h0, rfl⟩

/-- A function on the cup has a critical point if it is `3/4` at the height `3/4` and smaller
below. -/
theorem exists_fderiv_cup_eq_zero {f : Total 1 1 0 → ℝ} (hf : ContinuousOn f cupSet)
    (h0 : ∀ x ∈ cupSet, x.2.1 0 = 3 / 4 → f x = 3 / 4)
    (h1 : ∀ x ∈ cupSet, x.2.1 0 < 3 / 4 → f x < 3 / 4) :
    ∃ x ∈ cupSet, fderiv ℝ (inMember f x (cupChart x)) 0 = 0 := by
  let P (u : ℝ) : Total 1 1 0 := (fun _ => u, fun _ => 1 / 2 + 2 * u ^ 2, ExtSimplex.vertex 0)
  let S : Set ℝ := {u | 2 * u ^ 2 ≤ 1 / 4}
  have hP : Set.MapsTo P S cupSet := fun u hu => ⟨rfl, by
    change 1 / 2 + 2 * u ^ 2 < 1
    linarith [show 2 * u ^ 2 ≤ 1 / 4 from hu]⟩
  have hS : IsCompact S := isCompact_Icc.of_isClosed_subset
    (isClosed_le (by fun_prop) (by fun_prop)) fun u hu => abs_le.1 (sq_le_one_iff_abs_le_one u |>.1
      (by linarith [show 2 * u ^ 2 ≤ 1 / 4 from hu]))
  obtain ⟨u, huS, hu⟩ := hS.exists_isMinOn ⟨0, by simp [S]⟩
    (hf.comp (f := P) (by unfold P; fun_prop) hP)
  have hu0 : f (P u) < 3 / 4 := (hu (show 0 ∈ S by simp [S])).trans_lt
    (h1 _ (hP (by simp [S])) (by simp [P]; norm_num))
  have hu' : 2 * u ^ 2 < 1 / 4 := lt_of_le_of_ne huS fun h => hu0.ne (h0 _ (hP huS) (by
    change 1 / 2 + 2 * u ^ 2 = 3 / 4
    linarith))
  refine ⟨P u, hP huS, IsLocalMin.fderiv_eq_zero ?_⟩
  have h2 : ContinuousAt (fun y => 2 * (u + lineCoordinate y) ^ 2) 0 := by
    have := lineCoordinate.continuous
    fun_prop
  filter_upwards [h2.eventually_lt_const (u := 1 / 4) (by simpa using hu')] with y hy
  simpa [inMember, cupChart, P] using hu hy.le

end Published2.IndexFiltration
