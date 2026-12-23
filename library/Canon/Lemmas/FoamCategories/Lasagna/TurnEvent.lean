/-
Planar turns of drawn links as events of movies.
-/
import Canon.Lemmas.FoamCategories.Lasagna.IdentityEvent
import Canon.Lemmas.FoamCategories.Cobordism.LinearLoop

/-!
# Full turns

A cobordism whose level at every time is a drawn link turned about the vertical axis, by an angle
that starts at zero and ends at a whole number of turns, is one planar event: the diagram moves
with the turn and returns, so the map is the identity.

## Main definitions

* `FoamCat.planeTurn a`: the turn of the plane by the angle `a`.

## Main results

* `FoamCat.draws_turn`: a turned drawn link is drawn by the same diagram under the turned chart.
* `FoamCat.isMovieMap_fullTurn`: full turns have the identity as a movie map.
-/

open Knot Set
open scoped Manifold ContDiff

noncomputable section

namespace FoamCat

/-- The turn of the plane by the angle `a`. -/
def planeTurn (a : ℝ) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun x := (x.1 * Real.cos a - x.2 * Real.sin a, x.1 * Real.sin a + x.2 * Real.cos a)
  invFun x := (x.1 * Real.cos a + x.2 * Real.sin a, x.2 * Real.cos a - x.1 * Real.sin a)
  left_inv x := Prod.ext (by linear_combination x.1 * Real.cos_sq_add_sin_sq a)
    (by linear_combination x.2 * Real.cos_sq_add_sin_sq a)
  right_inv x := Prod.ext (by linear_combination x.1 * Real.cos_sq_add_sin_sq a)
    (by linear_combination x.2 * Real.cos_sq_add_sin_sq a)

/-- The value of a turn of the plane. -/
theorem planeTurn_apply (a : ℝ) (x : ℝ × ℝ) : planeTurn a x =
    (x.1 * Real.cos a - x.2 * Real.sin a, x.1 * Real.sin a + x.2 * Real.cos a) :=
  rfl

/-- The turn by the angle zero does not move. -/
@[simp] theorem planeTurn_zero (x : ℝ × ℝ) : planeTurn 0 x = x := by
  simp [planeTurn_apply]

/-- A full number of turns does not move. -/
theorem planeTurn_two_pi_mul_int (k : ℤ) (x : ℝ × ℝ) : planeTurn (2 * Real.pi * k) x = x := by
  rw [planeTurn_apply, show 2 * Real.pi * (k : ℝ) = k * (2 * Real.pi) by ring,
    Real.cos_int_mul_two_pi, show (k : ℝ) * (2 * Real.pi) = ((2 * k : ℤ) : ℝ) * Real.pi by
      push_cast; ring, Real.sin_int_mul_pi]
  simp

/-- The vertical projection carries a turn of space to the turn of the plane. -/
theorem planeProj_verticalTurn (a : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    planeProj (verticalTurn a x) = planeTurn a (planeProj x) := by
  simp [planeProj, verticalTurn_apply, planeTurn_apply]

/-- A turn about the vertical axis keeps the heights. -/
theorem verticalTurn_apply_two (a : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    verticalTurn a x 2 = x 2 := by
  simp [verticalTurn_apply]

/-- Turns about the vertical axis are injective. -/
theorem injective_verticalTurn (a : ℝ) : Function.Injective (verticalTurn a) := fun x y h => by
  have h2 := congrArg planeProj h
  rw [planeProj_verticalTurn, planeProj_verticalTurn] at h2
  have h3 := (planeTurn a).injective h2
  have h4 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  simp only [verticalTurn_apply_two] at h4
  ext i
  fin_cases i
  · exact congrArg Prod.fst h3
  · exact congrArg Prod.snd h3
  · exact h4

/-- A link turned about the vertical axis. -/
def turnLink (a : ℝ) {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n :=
  Link.ofContDiff (fun i s => verticalTurn a (L i s))
    (fun i => (verticalTurn a).contDiff.comp (L.contDiff i))
    (fun i s => congrArg (verticalTurn a) (L.periodic i s))
    (fun i s => by
      have h := (verticalTurn a).hasFDerivAt.comp_hasDerivAt s
        ((L.contDiff i).differentiable (by simp) s).hasDerivAt
      rw [show deriv (fun s => verticalTurn a (L i s)) s = _ from h.deriv]
      exact fun h0 => L.deriv_ne_zero i s (injective_verticalTurn a (h0.trans (map_zero _).symm)))
    (fun _ _ _ _ h => L.injective (injective_verticalTurn a h))

/-- The components of a turned link. -/
theorem turnLink_apply (a : ℝ) {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) (s : ℝ) :
    turnLink a L i s = verticalTurn a (L i s) :=
  rfl

/-- The turn of the plane as a linear map of the Euclidean plane. -/
def planeTurnLinear (a : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight !₂[Real.cos a, Real.sin a] +
    (EuclideanSpace.proj (1 : Fin 2)).smulRight !₂[-Real.sin a, Real.cos a]

/-- The projection of a turned point is the turned projection. -/
theorem vertProj_verticalTurn (a : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    Diagram.vertProj (verticalTurn a x) = planeTurnLinear a (Diagram.vertProj x) := by
  ext i
  fin_cases i <;> simp [Diagram.vertProj, verticalTurn_apply, planeTurnLinear]; ring

/-- The linear turn of the plane is injective. -/
theorem injective_planeTurnLinear (a : ℝ) : Function.Injective (planeTurnLinear a) := fun x y h => by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  simp [planeTurnLinear] at h0 h1
  ext i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
  · linear_combination Real.cos a * h0 + Real.sin a * h1 -
      (x 0 - y 0) * Real.cos_sq_add_sin_sq a
  · linear_combination Real.cos a * h1 - Real.sin a * h0 -
      (x 1 - y 1) * Real.cos_sq_add_sin_sq a

/-- A turned drawn link is drawn by the same diagram under the turned chart. -/
theorem draws_turn {D : GlFoam.DrawnDiagram} {n : ℕ}
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hD : Draws D L h) (a : ℝ) :
    Draws D (turnLink a L) (h.trans (planeTurn a)) := by
  obtain ⟨⟨ψ, hψ⟩, ⟨P, hP, hPo⟩, comp, u, hu, hjoin, hall, hcross⟩ := hD
  refine ⟨⟨⟨fun s => (ψ.toFun s).trans (planeTurn (s * a)), ?_, fun x => ?_⟩, fun x => ?_⟩, ?_,
    comp, u, fun e => ⟨(hu e).1, (hu e).2.1, fun s hs => ?_⟩, fun e e' he => ?_, fun i θ => ?_,
    fun c s hs s' hs' hcs => ?_⟩
  · have h1 : Continuous fun p : ℝ × (ℝ × ℝ) => ψ.toFun p.1 p.2 := ψ.2.1
    have h2 : Continuous fun q : ℝ × (ℝ × ℝ) => planeTurn q.1 q.2 := by
      simp only [planeTurn_apply]
      fun_prop
    exact h2.comp ((continuous_fst.mul continuous_const).prodMk h1)
  · show planeTurn (0 * a) (ψ.toFun 0 x) = x
    rw [zero_mul, planeTurn_zero]
    exact ψ.2.2 x
  · show planeTurn (1 * a) (ψ.toFun 1 x) = planeTurn a (h x)
    rw [one_mul, hψ]
  · have hd : ∀ i t, deriv (fun s => planeTurnLinear a (P i s)) t =
        planeTurnLinear a (deriv (P i) t) := fun i t =>
      ((planeTurnLinear a).hasFDerivAt.comp_hasDerivAt t
        ((P.contDiff i).differentiable (by simp) t).hasDerivAt).deriv
    have heq : ∀ {i j : Fin n} {s t : ℝ}, planeTurnLinear a (P i s) = planeTurnLinear a (P j t) ↔
        P i s = P j t := fun {i j s t} => (injective_planeTurnLinear a).eq_iff
    refine ⟨
      { toFun := fun i s => planeTurnLinear a (P i s)
        contDiff' := fun i => (planeTurnLinear a).contDiff.comp (P.contDiff i)
        periodic' := fun i s => congrArg (planeTurnLinear a) (P.periodic i s)
        deriv_ne_zero' := fun i t => by
          rw [hd]
          exact fun h0 => P.deriv_ne_zero i t
            (injective_planeTurnLinear a (h0.trans (map_zero _).symm))
        transversal' := fun i j s t he hne => by
          rw [hd, hd]
          have := (P.transversal (heq.1 he) hne).map' (planeTurnLinear a).toLinearMap
            (LinearMap.ker_eq_bot.2 (injective_planeTurnLinear a))
          have e : ⇑(planeTurnLinear a).toLinearMap ∘ ![deriv (P i) s, deriv (P j) t] =
              ![planeTurnLinear a (deriv (P i) s), planeTurnLinear a (deriv (P j) t)] := by
            funext m
            fin_cases m <;> rfl
          rw [← e]
          exact this
        no_triple' := fun i j l s t v he he' => P.no_triple (heq.1 he) (heq.1 he')
        IsOver := P.IsOver
        isOver_periodic' := P.isOver_periodic
        isOver_crossing' := fun i s ho => by
          obtain ⟨j, t, he, hne⟩ := P.isOver_crossing ho
          exact ⟨j, t, heq.2 he, hne⟩
        isOver_xor' := fun i j s t he hne => P.isOver_xor (heq.1 he) hne }, fun i t => ?_, ?_⟩
    · show planeTurnLinear a (P i t) = Diagram.vertProj (verticalTurn a (L i t))
      rw [vertProj_verticalTurn, hP i t]
    · intro i j s t he hne
      simp only [turnLink_apply, verticalTurn_apply_two]
      exact hPo i j s t (heq.1 he) hne
  · rw [turnLink_apply, planeProj_verticalTurn, (hu e).2.2 s hs]
    rfl
  · exact congrArg (verticalTurn a) (hjoin e e' he)
  · obtain ⟨e, s, hs, he⟩ := hall i θ
    exact ⟨e, s, hs, congrArg (verticalTurn a) he⟩
  · simp only [turnLink_apply, verticalTurn_apply_two]
    exact hcross c s hs s' hs' hcs

variable (N : ℕ) (k : Type) [CommRing k]

/-- A cobordism that turns a drawn link about the vertical axis a whole number of times has the
identity as a movie map. -/
theorem isMovieMap_fullTurn (X : DrawnLink) (E : LinkCobordism X.link X.link) {a : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (h0 : a 0 = 0) {m : ℤ} (h1 : a 1 = 2 * Real.pi * m)
    (hE : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      (x, t) ∈ E.carrier ↔ x ∈ verticalTurn (a t) '' X.link.carrier) :
    IsMovieMap N k X X E LinearMap.id := by
  obtain ⟨F, hF, hid⟩ := exists_isotopyMap_refl (N := N) X.uncoloured
  refine .event (E := E)
    (Or.inl ⟨PlaneIsotopy.refl, Equiv.refl _, F, fun t => turnLink (a t) X.link,
      fun t => X.chart.trans (planeTurn (a t)), hF.isIsotopyMap,
      (homologyMap_eq_id k F hid).symm, ⟨fun i => ?_, fun t ht x => ?_⟩, ?_,
      fun t _ => draws_turn X.draws (a t),
      fun x _ => ?_, fun x _ => ?_⟩)
    ⟨fun _ => Diffeomorph.refl _ _ _, contDiff_snd, fun _ => rfl, fun _ _ _ => rfl,
      Set.image_id _, fun V φ hφ => hφ⟩
  · simp only [turnLink_apply, verticalTurn]
    exact (contDiff_planarMap
      ((((Complex.ofRealCLM.contDiff.comp (ha.comp contDiff_fst)).mul contDiff_const)).cexp)
      (((((Complex.ofRealCLM.contDiff.comp (ha.comp contDiff_fst)).mul contDiff_const)).cexp).mul
        contDiff_const)).clm_apply ((X.link.contDiff i).comp contDiff_snd)
  · rw [hE t ht, Link.carrier, Link.carrier, image_iUnion]
    simp only [← range_comp]
    rfl
  · simp only [planeTurn_apply, Homeomorph.trans_apply]
    fun_prop
  · show planeTurn (a 0) (X.chart x) = X.chart x
    rw [h0, planeTurn_zero]
  · show planeTurn (a 1) (X.chart x) = X.chart x
    rw [h1, planeTurn_two_pi_mul_int]

end FoamCat
