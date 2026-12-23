/-
Twisted coefficients on a spine of the ball.
-/
import Canon.Lemmas.Links2.TwistedSpine.BallTable
import Canon.Lemmas.Links2.TwistedSpine.Boundary

/-!
# Twisted coefficients on a spine of the ball

The dual spine of the ideal triangulation of the ball by one tetrahedron is simply connected, so all
coefficients on it are constant, and its homology is that of a point.

* `Published2.TwistedSpine.ballCoefficients V`: the constant coefficients with fibre `V`.
* `Published2.TwistedSpine.transport_ball`: all coefficients are constant.
* `Published2.TwistedSpine.faceBoundary_ball`,
  `Published2.TwistedSpine.bijective_edgeBoundary_ball`: the boundary maps.
-/

open TuraevViro.GluedTetrahedra

namespace Published2.TwistedSpine

/-- The constant coefficients. -/
def ballCoefficients (V : Type*) [AddCommGroup V] :
    Coefficients SphereCusp.gluing ℤ fun _ => V where
  transport _ := LinearEquiv.refl ℤ V
  exists_edgeChain t b d h v := by
    obtain ⟨x, y, e⟩ := exists_ballChain t h v
    exact ⟨_, ⟨ballChain_self x y, ballChain_symm x y, fun f b _ => ballChain_glue x y f b⟩, e⟩

variable {V : Type*} [AddCommGroup V] (A : Coefficients SphereCusp.gluing ℤ fun _ => V)

/-- All coefficients are constant. -/
theorem transport_ball (f : Fin 2) (v : V) : A.transport f v = v := by
  have h0 (v : V) : A.transport 0 v = v := by
    obtain ⟨Y, hY, rfl⟩ := A.exists_edgeChain () 1 0 (by decide) v
    exact (hY.2.2 0 1 (by decide)).symm
  have h1 (v : V) : A.transport 1 v = v := by
    obtain ⟨Y, hY, hv⟩ := A.exists_edgeChain () 3 1 (by decide) v
    have e1 : Y () 1 2 = Y () 2 0 := (hY.2.2 0 2 (by decide)).trans (h0 _)
    have e2 : Y () 1 3 = Y () 3 0 := (hY.2.2 0 3 (by decide)).trans (h0 _)
    have e3 : Y () 3 1 = A.transport 1 (Y () 0 2) := hY.2.2 1 0 (by decide)
    have e4 : Y () 3 2 = A.transport 1 (Y () 1 2) := hY.2.2 1 1 (by decide)
    have e5 : Y () 3 0 = A.transport 1 (Y () 3 2) := hY.2.2 1 3 (by decide)
    have e6 : Y () 3 2 = -v := by rw [e4, e1, hY.2.1 () 0 2, map_neg, ← e3, hv]
    have e7 : Y () 3 0 = -v := by rw [← e2, hY.2.1 () 3 1, hv]
    rw [e6, e7, map_neg, neg_inj] at e5
    exact e5.symm
  fin_cases f
  · exact h0 v
  · exact h1 v

/-- The edges of the spine are loops. -/
theorem faceBoundary_ball : faceBoundary A = 0 := by
  classical
  refine LinearMap.ext fun X => (faceBoundary_eq_sum A X).trans (Finset.sum_eq_zero fun f _ => ?_)
  rw [transport_ball]
  exact sub_self _

theorem ballChain_mem (x y : V) : (ballChain x y : SphereCusp.gluing.Tet → Fin 4 → Fin 4 → V) ∈
    edgeChains (T := SphereCusp.gluing) (V := fun _ => V) A.transport :=
  ⟨ballChain_self x y, ballChain_symm x y,
    fun f b _ => (ballChain_glue x y f b).trans (transport_ball A f _).symm⟩

/-- Every chain on the discs is one of these. -/
theorem eq_ballChain (Y : edgeChains (T := SphereCusp.gluing) (V := fun _ => V) A.transport) :
    Y = ⟨_, ballChain_mem A (Y.1 () 0 1) (Y.1 () 0 2)⟩ := by
  have e1 : Y.1 () 1 2 = Y.1 () 2 0 := (Y.2.2.2 0 2 (by decide)).trans (transport_ball A 0 _)
  have e2 : Y.1 () 1 3 = Y.1 () 3 0 := (Y.2.2.2 0 3 (by decide)).trans (transport_ball A 0 _)
  have e3 : Y.1 () 3 1 = Y.1 () 0 2 := (Y.2.2.2 1 0 (by decide)).trans (transport_ball A 1 _)
  have e4 : Y.1 () 3 2 = Y.1 () 1 2 := (Y.2.2.2 1 1 (by decide)).trans (transport_ball A 1 _)
  have hn := Y.2.2.1 ()
  have h12 := e1.trans (hn 0 2)
  have h13 := (hn 3 1).trans (congrArg Neg.neg e3)
  have h30 := e2.symm.trans h13
  have h32 := e4.trans h12
  refine Subtype.ext (funext fun t => funext fun b => funext fun d => ?_)
  fin_cases b <;> fin_cases d <;>
    first
    | rfl
    | exact Y.2.1 () _
    | exact hn 0 1
    | exact hn 0 2
    | exact h12
    | exact h13
    | exact h30
    | exact h32
    | exact e3
    | exact (hn 3 0).trans ((congrArg Neg.neg h30).trans (neg_neg _))
    | exact (hn 1 2).trans ((congrArg Neg.neg h12).trans (neg_neg _))
    | exact (hn 3 2).trans ((congrArg Neg.neg h32).trans (neg_neg _))

/-- The boundary map from the discs to the loops is bijective. -/
theorem bijective_edgeBoundary_ball : Function.Bijective (edgeBoundary A) := by
  have h0 (x y : V) : edgeBoundary A ⟨_, ballChain_mem A x y⟩ (0 : Fin 2) = -x - y - y := by
    refine (edgeBoundary_apply A _ _).trans ((Fin.sum_univ_four _).trans ?_)
    show 0 + -x + -y + -y = _
    abel
  have h1 (x y : V) : edgeBoundary A ⟨_, ballChain_mem A x y⟩ (1 : Fin 2) = -y := by
    refine (edgeBoundary_apply A _ _).trans ((Fin.sum_univ_four _).trans ?_)
    show y + -y + 0 + -y = _
    abel
  refine ⟨(injective_iff_map_eq_zero _).2 fun Y hY => ?_, fun X => ?_⟩
  · have hb := congrArg (edgeBoundary A) (eq_ballChain A Y)
    have hy : Y.1 () 0 2 = 0 :=
      neg_eq_zero.1 ((h1 _ _).symm.trans ((congrFun hb.symm 1).trans (congrFun hY 1)))
    have hx := (h0 _ _).symm.trans ((congrFun hb.symm 0).trans (congrFun hY 0))
    rw [hy, sub_zero, sub_zero] at hx
    refine (eq_ballChain A Y).trans
      (Subtype.ext (funext fun t => funext fun b => funext fun d => ?_))
    show ballChain _ _ t b d = 0
    rw [neg_eq_zero.1 hx, hy]
    fin_cases b <;> fin_cases d <;> first | rfl | exact neg_zero
  · refine ⟨⟨_, ballChain_mem A (-X (0 : Fin 2) + X (1 : Fin 2) + X (1 : Fin 2)) (-X (1 : Fin 2))⟩,
      funext fun f => ?_⟩
    fin_cases f
    · refine (h0 _ _).trans ?_
      show _ = X (0 : Fin 2)
      abel
    · exact (h1 _ _).trans (neg_neg _)

end Published2.TwistedSpine
