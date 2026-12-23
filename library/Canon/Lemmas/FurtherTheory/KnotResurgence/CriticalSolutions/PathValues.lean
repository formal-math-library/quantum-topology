/-
Path cocycles on ideal triangulations and their values along cusp loops.
-/
import Canon.Lemmas.FurtherTheory.KnotResurgence.Peripheral.ChordDisplacement
import Canon.Lemmas.KnotResurgence.EdgeLoops
import Canon.Lemmas.SpineCalculus.PathCocycle
import Mathlib.Topology.Subpath

/-!
# Values of path cocycles along cusp loops

Inside a tetrahedron the value of a path cocycle depends on the ends of the path only, so every
point has a value, measured from the centre.  The values of two glued points differ by a number of
their face, and the value of a simple curve of a cusp loop is the sum of these numbers, up to
signs, over the faces that it crosses.

## Main results

* `FurtherTheory.CriticalSolutions.exists_faceValue`: the numbers of the faces.
* `FurtherTheory.CriticalSolutions.apply_simpleCurve`: the value of a simple curve.
-/

noncomputable section

open Finset TuraevViro TuraevViro.GluedTetrahedra SpineCalculus
open PotentialHolonomy EdgeLoops
open scoped unitInterval

namespace FurtherTheory.CriticalSolutions

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {A : Type*} [AddCommGroup A]
  (ψ : PathCocycle M A)

/-- The value of a path cocycle on the paths inside a tetrahedron from its centre to a point. -/
def pointValue (p : Point T) : A :=
  have := simplyConnected (T := T) p.1
  (ψ.comap (inclusion p.1)).toFun (PathConnectedSpace.somePath (middle p.1) p.2)

/-- Inside a tetrahedron the value of a path is the difference of the values of its ends. -/
theorem comap_inclusion_apply {t : T.Tet} {x y : TuraevViro.truncatedTetrahedron (T.ideal t)}
    (δ : Path x y) :
    (ψ.comap (inclusion t)).toFun δ = pointValue ψ ⟨t, y⟩ - pointValue ψ ⟨t, x⟩ := by
  have := simplyConnected (T := T) t
  refine eq_sub_iff_add_eq'.2 (((ψ.comap (inclusion t)).trans _ _).symm.trans ?_)
  exact PathCocycle.homotopic _ (SimplyConnectedSpace.paths_homotopic _ _)

/-- The straight path between two points of a truncated tetrahedron. -/
def straight {J : Fin 4 → Prop} (x y : TuraevViro.truncatedTetrahedron J) : Path x y where
  toFun s := ⟨(1 - (s : ℝ)) • (x : Fin 4 → ℝ) + (s : ℝ) • (y : Fin 4 → ℝ),
    convex_truncatedTetrahedron J x.2 y.2 (by linarith [s.2.2]) s.2.1 (by ring)⟩
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- **The value changes by a number of the face** from a point to the point glued to it. -/
theorem exists_faceValue :
    ∃ c : T.Face → A, ∀ f p q, Step f p q → pointValue ψ p - pointValue ψ q = c f := by
  classical
  have key : ∀ f (p q p' q' : Point T), Step f p q → Step f p' q' →
      pointValue ψ p' - pointValue ψ p = pointValue ψ q' - pointValue ψ q := by
    rintro f ⟨t, x, _⟩ ⟨t₁, y, _⟩ ⟨t', x', _⟩ ⟨t₁', y', _⟩ ⟨e, h0, e₁, hy⟩ ⟨e', h0', e₁', hy'⟩
    dsimp only at e e₁ e' e₁' h0 h0' hy hy'
    subst e e₁ e' e₁'
    rw [← comap_inclusion_apply ψ (straight _ _), ← comap_inclusion_apply ψ (straight _ _)]
    refine ψ.apply_congr _ _ fun s => congrArg T.homeo (Quot.sound ⟨f, rfl, ?_, rfl, ?_⟩)
    · simp [straight, h0, h0']
    · funext b
      simp [straight, hy, hy']
  refine ⟨fun f => if h : ∃ r : Point T × Point T, Step f r.1 r.2
    then pointValue ψ h.choose.1 - pointValue ψ h.choose.2 else 0, fun f p q hs => ?_⟩
  have h : ∃ r : Point T × Point T, Step f r.1 r.2 := ⟨(p, q), hs⟩
  dsimp only
  rw [dif_pos h, sub_eq_sub_iff_sub_eq_sub]
  exact key f _ _ _ _ h.choose_spec hs

/-- The middle of an edge of a tetrahedron. -/
def edgePoint (t : T.Tet) {x y : Fin 4} (h : x ≠ y) : Point T :=
  ⟨t, fun u => if u = x ∨ u = y then 1 / 2 else 0, ⟨fun u => by dsimp only; split_ifs <;> norm_num,
    by
      rw [sum_ite, sum_const_zero, add_zero, sum_const, filter_or, filter_eq', filter_eq',
        if_pos (mem_univ _), if_pos (mem_univ _), card_union_of_disjoint (by simpa using h)]
      norm_num⟩, fun u _ => by dsimp only; split_ifs <;> norm_num⟩

/-- The middles of glued edges are glued. -/
theorem step_edgePoint (f : T.Face) {x y : Fin 4} (h : x ≠ y) (hx : x ≠ (T.side (f, false)).2)
    (hy : y ≠ (T.side (f, false)).2) :
    Step f (edgePoint (T.side (f, false)).1 h)
      (edgePoint (T.side (f, true)).1 ((T.perm f).injective.ne h)) := by
  refine ⟨rfl, if_neg (by tauto), rfl, funext fun u => ?_⟩
  simp [edgePoint, Equiv.symm_apply_eq]

/-- The value of a path is the sum of the values of its pieces. -/
theorem apply_eq_sum_subpath {x y : M} (γ : Path x y) {n : ℕ} (t : ℕ → I) (h0 : t 0 = 0)
    (hn : t n = 1) : ψ.toFun γ = ∑ i ∈ range n, ψ.toFun (γ.subpath (t i) (t (i + 1))) := by
  have h : ∀ a b, ψ.toFun (γ.subpath a b) = ψ.toFun (γ.subpath 0 b) - ψ.toFun (γ.subpath 0 a) :=
    fun a b => eq_sub_iff_add_eq'.2 ((ψ.trans _ _).symm.trans
      (ψ.homotopic ⟨Path.Homotopy.subpathTransSubpath γ 0 a b⟩))
  have h0' : ψ.toFun (γ.subpath 0 0) = 0 := by rw [h, sub_self]
  simp only [h (t _)]
  rw [sum_range_sub fun i => ψ.toFun (γ.subpath 0 (t i)), h0, hn, h0', sub_zero]
  exact ψ.apply_congr _ _ fun s => by simp [Path.subpath]

variable {L : T.CuspLoop}

/-- The point at the parameter `s` of the step `i` of a simple curve. -/
def curvePoint (C : L.SimpleCurve) (i : Fin (L.n + 1)) (s : I) : Point T :=
  ⟨(L.step i).1, ⟨CuspLoop.chordPoint (L.step i).2 (C.entry i) (C.exit i) s,
    CuspLoop.chordPoint_mem _ _ _ s _⟩⟩

/-- The value of a simple curve is the sum of the changes of the values along its chords. -/
theorem apply_simpleCurve (C : L.SimpleCurve) : ψ.toFun C.path =
    ∑ i, (pointValue ψ (curvePoint C i 1) - pointValue ψ (curvePoint C i 0)) := by
  have hn : (L.n : ℝ) + 1 ≠ 0 := by positivity
  let t : ℕ → I := fun i => Set.projIcc 0 1 zero_le_one ((i : ℝ) / (L.n + 1))
  rw [apply_eq_sum_subpath ψ C.path t (n := L.n + 1) (by simp [t]) (by simp [t, hn]),
    ← Fin.sum_univ_eq_sum_range fun i => ψ.toFun (C.path.subpath (t i) (t (i + 1)))]
  refine sum_congr rfl fun i _ => ?_
  have h0 : t i = CuspLoop.time i 0 := by
    simp only [t]
    rw [← Set.projIcc_val zero_le_one (CuspLoop.time i 0)]
    simp [CuspLoop.time]
  have h1 : t (i + 1) = CuspLoop.time i 1 := by
    simp only [t]
    rw [← Set.projIcc_val zero_le_one (CuspLoop.time i 1)]
    simp [CuspLoop.time]
  let δ : Path (curvePoint C i 0).2 (curvePoint C i 1).2 :=
    { toFun := fun s => (curvePoint C i s).2
      continuous_toFun := by
        refine (continuous_pi fun c => ?_).subtype_mk _
        simp only [CuspLoop.chordPoint, Function.comp_apply]
        generalize (L.step i).2.symm c = j
        fin_cases j <;> simp <;> fun_prop
      source' := rfl
      target' := rfl }
  refine Eq.trans ?_ (comap_inclusion_apply ψ δ)
  refine ψ.apply_congr _ _ fun s => ?_
  rw [h0, h1]
  refine Eq.trans ?_ (C.apply_time i s)
  refine congrArg C.path (Subtype.ext ?_)
  simp only [CuspLoop.time, Set.Icc.convexComb, Set.Icc.coe_zero, Set.Icc.coe_one]
  field_simp
  ring

/-- The face through which a step of a cusp loop leaves its tetrahedron. -/
def crossedFace (L : T.CuspLoop) (i : Fin (L.n + 1)) : T.Face :=
  (T.side.symm ((L.step i).1, (L.step i).2 3)).1

/-- **The next chord begins at the point glued to the end of the last one.** -/
theorem step_curvePoint (C : L.SimpleCurve) (i : Fin (L.n + 1)) :
    Step (crossedFace L i) (curvePoint C i 1) (curvePoint C (i + 1) 0) ∨
      Step (crossedFace L i) (curvePoint C (i + 1) 0) (curvePoint C i 1) := by
  have h := SpineCalculus.Peripheral.chordPoint_zero_eq _ _ _ (L.gluingPerm_step_three i).symm
    (L.vertex_step_succ i) (b' := C.exit (i + 1)) (a := C.entry i) (C.entry_succ i)
  have ht := L.tet_step_succ i
  obtain ⟨f, β, hf⟩ := T.exists_side_eq ((L.step i).1, (L.step i).2 3)
  have hc : crossedFace L i = f := by rw [crossedFace, ← hf, Equiv.symm_apply_apply]
  have h1 : (T.side (f, β)).1 = (L.step i).1 := by rw [hf]
  have h2 : (T.side (f, β)).2 = (L.step i).2 3 := by rw [hf]
  rw [← h1, ← h2] at h ht
  rw [hc]
  cases β
  · rw [T.gluingPerm_side_false] at h
    rw [T.neighbourSide_side_false] at ht
    exact Or.inl ⟨h1.symm, by rw [h2]; simp [curvePoint, CuspLoop.chordPoint],
      congrArg Prod.fst ht, h⟩
  · rw [T.gluingPerm_side_true] at h
    rw [T.neighbourSide_side_true] at ht
    refine Or.inr ⟨congrArg Prod.fst ht, ?_, h1.symm, ?_⟩
    · rw [← congrArg Prod.snd ht]
      simp [curvePoint, CuspLoop.chordPoint]
    · funext b
      simp [curvePoint, h]

/-- **The value of a simple curve modulo two** is the sum of the numbers of the faces that it
crosses. -/
theorem two_dvd_apply_simpleCurve_sub (ψ : PathCocycle M ℤ) {c : T.Face → ℤ}
    (hc : ∀ f p q, Step f p q → pointValue ψ p - pointValue ψ q = c f) (C : L.SimpleCurve) :
    2 ∣ ψ.toFun C.path - ∑ i, c (crossedFace L i) := by
  rw [apply_simpleCurve, sum_sub_distrib,
    ← Equiv.sum_comp (Equiv.addRight (1 : Fin (L.n + 1))) fun i => pointValue ψ (curvePoint C i 0),
    ← sum_sub_distrib, ← sum_sub_distrib]
  refine dvd_sum fun i _ => ?_
  rcases step_curvePoint C i with h | h
  · rw [Equiv.coe_addRight, hc _ _ _ h, sub_self]
    exact dvd_zero _
  · rw [Equiv.coe_addRight, ← hc _ _ _ h]
    exact ⟨pointValue ψ (curvePoint C i 1) - pointValue ψ (curvePoint C (i + 1) 0), by ring⟩

end FurtherTheory.CriticalSolutions

end
