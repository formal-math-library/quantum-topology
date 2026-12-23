import Canon.Lemmas.FurtherProofs.EmergentFermions.Cocycle.Cochains
import Canon.Lemmas.FurtherProofs.EmergentFermions.Cocycle.Moves

/-!
# Normalised supercohomology cocycles

A supercohomology cocycle is normalised if its layers are trivial on degenerate simplices.  The
changes of a cocycle by normalised cochains keep it normalised, and every cocycle whose twist is
normalised becomes normalised by changes of its three layers.
-/

namespace FurtherProofs.EmergentFermions

open StatementNotions StatementNotions.BitExpr Supercocycle Supersimplex

variable {ι : Type}

/-- The layers of a cocycle are trivial where two neighbouring vertices agree. -/
structure IsNormalised (x : Supersimplex ι) : Prop where
  parity (a : ι) : x.parity a a = 0
  majorana (a b : ι) : x.majorana a a b = 0 ∧ x.majorana a b b = 0
  fermion (a b c : ι) : x.fermion a a b c = 0 ∧ x.fermion a b b c = 0 ∧ x.fermion a b c c = 0
  phase (a b c d : ι) : x.phase a a b c d = 1 ∧ x.phase a b b c d = 1 ∧ x.phase a b c c d = 1 ∧
    x.phase a b c d d = 1

theorem lift_zero : lift 0 = 0 := rfl

theorem twist_self {γ : ι → ι → ZMod 2} (h : ∀ a, γ a a = 0) (a b : ι) :
    twist γ a a b = 0 ∧ twist γ a b b = 0 := by
  simp [twist, h, CharTwo.add_self_eq_zero]

namespace IsNormalised

theorem stack {x y : Supersimplex ι} (hx : IsNormalised x) (hy : IsNormalised y)
    (h : y.parity = x.parity) : IsNormalised (stack x y h) where
  parity := hx.parity
  majorana a b := by simp [Supersimplex.stack, hx.majorana, hy.majorana]
  fermion a b c := by
    simp [Supersimplex.stack, hx.fermion, hy.fermion, hx.majorana, hy.majorana, cupOne]
  phase a b c d := by
    simp [Supersimplex.stack, hx.phase, hy.phase, hx.fermion, hy.fermion, hx.majorana, hy.majorana,
      twist_self hx.parity, stackRoot, stackExponent, stackSign, cross, cupOne, fermionCoboundary,
      lift_zero, root_zero]

theorem boundary {γ s : ι → ι → ZMod 2} (hγ : ∀ a, γ a a = 0) (hs : ∀ a, s a a = 0) :
    IsNormalised (boundary γ s) where
  parity := hγ
  majorana := twist_self hs
  fermion a b c := by
    simp [EmergentFermions.boundary, hs, twist_self hs, twist_self hγ]
  phase a b c d := by
    have h : ∀ z : ZMod 2, z * z = z := by decide
    simp [EmergentFermions.boundary, hs, twist_self hs, twist_self hγ, trivialisationRoot,
      closedFermion, CharTwo.add_self_eq_zero, lift_zero, root_zero, h]

theorem gauge {x : Supersimplex ι} (hx : IsNormalised x) {k : ι → ι → ι → ZMod 2}
    (hk : ∀ a b, k a a b = 0 ∧ k a b b = 0) : IsNormalised (gauge k 0 x) where
  parity := hx.parity
  majorana := hx.majorana
  fermion a b c := by
    simp [Supersimplex.gauge, change, coboundaryTwo, hx.fermion, hk, CharTwo.add_self_eq_zero]
  phase a b c d := by
    simp [Supersimplex.gauge, change, coboundaryTwo, gaugeSign, cross, fermionCoboundary,
      twist_self hx.parity, hx.phase, hx.majorana, hx.fermion, hk, CharTwo.add_self_eq_zero,
      lift_zero, root_zero]

theorem retwist {x : Supersimplex ι} (hx : IsNormalised x) {r : ι → ι → ZMod 2}
    (hr : ∀ a, r a a = 0) : IsNormalised (retwist r x) where
  parity a := by simp [Supersimplex.retwist, change, hx.parity, hr]
  majorana := hx.majorana
  fermion a b c := by
    simp [Supersimplex.retwist, change, hx.majorana, hx.fermion, hr]
  phase a b c d := by
    simp [Supersimplex.retwist, change, hx.phase, hx.majorana, hx.fermion, hr, retwistRoot, cross,
      fermionCoboundary, twist_self hx.parity, CharTwo.add_self_eq_zero, lift_zero, root_zero]

theorem ofTwist {γ : ι → ι → ZMod 2} (hγ : ∀ a, γ a a = 0) : IsNormalised (ofTwist γ) where
  parity := hγ
  majorana := twist_self hγ
  fermion _ _ _ := ⟨rfl, rfl, rfl⟩
  phase _ _ _ _ := ⟨rfl, rfl, rfl, rfl⟩

end IsNormalised

/-! ### Making cocycles normalised -/

variable {x : Supersimplex ι}

/-- The Majorana layer becomes trivial on degenerate simplices. -/
theorem majorana_self (x : Supersimplex ι) (a b : ι) :
    let s : ι → ι → ZMod 2 := fun a _ => x.majorana a a a
    x.majorana a a b + twist s a a b = 0 ∧ x.majorana a b b + twist s a b b = 0 := by
  have h1 := x.majorana_coboundary a a a b
  have h2 := x.majorana_coboundary a b b b
  have h3 : (2 : ZMod 2) = 0 := rfl
  simp only [twist]
  constructor
  · linear_combination h1 + (x.majorana a a a - x.majorana a a b) * h3
  · linear_combination h2 + (x.majorana a a a - x.majorana a b b) * h3

theorem deltaThree_fermion_self (h : ∀ a, x.parity a a = 0)
    (h' : ∀ a b, x.majorana a a b = 0 ∧ x.majorana a b b = 0) (a b c d : ι) :
    deltaThree x.fermion a a b c d = 0 ∧ deltaThree x.fermion a b b c d = 0 ∧
      deltaThree x.fermion a b c c d = 0 ∧ deltaThree x.fermion a b c d d = 0 := by
  have h1 (a b c d e : ι) : deltaThree x.fermion a b c d e =
      fermionCoboundary (twist x.parity) x.majorana a b c d e := by
    rw [← x.coboundary_fermion]
    simp only [deltaThree, CharTwo.sub_eq_add]
  simp [h1, fermionCoboundary, twist_self h, h']

theorem deltaFour_phase_self (h : ∀ a, x.parity a a = 0)
    (h' : ∀ a b, x.majorana a a b = 0 ∧ x.majorana a b b = 0)
    (h'' : ∀ a b c, x.fermion a a b c = 0 ∧ x.fermion a b b c = 0 ∧ x.fermion a b c c = 0)
    (a b c d e : ι) :
    let f a b c d e := Additive.ofMul (x.phase a b c d e)
    deltaFour f a a b c d e = 0 ∧ deltaFour f a b b c d e = 0 ∧ deltaFour f a b c c d e = 0 ∧
      deltaFour f a b c d d e = 0 ∧ deltaFour f a b c d e e = 0 := by
  intro f
  have h1 (a b c d e g : ι) : deltaFour f a b c d e g = Additive.ofMul (phaseCoboundary
      (twist x.parity) x.fermion (fermionCoboundary (twist x.parity) x.majorana) a b c d e g) := by
    rw [← x.coboundary_phase]
    simp only [deltaFour, f, ofMul_mul, ofMul_div]
  simp [h1, phaseCoboundary, cupOneSelf, cupTwo, fermionCoboundary, twist_self h, h', h'',
    CharTwo.add_self_eq_zero]

theorem coboundaryTwo_eq (k : ι → ι → ι → ZMod 2) (a b c d : ι) :
    coboundaryTwo k a b c d = deltaTwo k a b c d := by
  simp only [coboundaryTwo, deltaTwo, CharTwo.sub_eq_add]

/-- The fermion layer becomes trivial on degenerate simplices. -/
theorem fermion_gauge_self (h : ∀ a, x.parity a a = 0)
    (h' : ∀ a b, x.majorana a a b = 0 ∧ x.majorana a b b = 0) (a b c : ι) :
    let y := gauge (fillThree x.fermion) 0 x
    y.fermion a a b c = 0 ∧ y.fermion a b b c = 0 ∧ y.fermion a b c c = 0 := by
  obtain ⟨h1, h2, h3⟩ := deltaTwo_fillThree (deltaThree_fermion_self h h') a b c
  simp [gauge, change, coboundaryTwo_eq, h1, h2, h3, CharTwo.add_self_eq_zero]

theorem ofMul_phase_rephase (g : ι → ι → ι → ι → Additive ℂˣ) (x : Supersimplex ι) (a b c d e : ι) :
    Additive.ofMul ((rephase (fun a b c d => (g a b c d).toMul) x).phase a b c d e) =
      Additive.ofMul (x.phase a b c d e) + deltaThree g a b c d e := by
  simp only [rephase, deltaThree, ofMul_mul, ofMul_div, ofMul_toMul]

/-- The phases become trivial on degenerate simplices. -/
theorem isNormalised_rephase (h : ∀ a, x.parity a a = 0)
    (h' : ∀ a b, x.majorana a a b = 0 ∧ x.majorana a b b = 0)
    (h'' : ∀ a b c, x.fermion a a b c = 0 ∧ x.fermion a b b c = 0 ∧ x.fermion a b c c = 0) :
    let f a b c d e := Additive.ofMul (x.phase a b c d e)
    IsNormalised (rephase (fun a b c d => (-fillFour f a b c d).toMul) x) where
  parity := h
  majorana := h'
  fermion := h''
  phase a b c d := by
    obtain ⟨h1, h2, h3, h4⟩ := deltaThree_fillFour (deltaFour_phase_self h h' h'') a b c d
    have h5 (a b c d e : ι) (h : deltaThree (fillFour fun a b c d e => Additive.ofMul
        (x.phase a b c d e)) a b c d e = Additive.ofMul (x.phase a b c d e)) :
        (rephase (fun a b c d => (-fillFour (fun a b c d e => Additive.ofMul (x.phase a b c d e))
          a b c d).toMul) x).phase a b c d e = 1 := by
      refine Additive.ofMul.injective ((ofMul_phase_rephase _ x a b c d e).trans ?_)
      rw [← h, ofMul_one]
      simp only [deltaThree]
      abel
    exact ⟨h5 _ _ _ _ _ h1, h5 _ _ _ _ _ h2, h5 _ _ _ _ _ h3, h5 _ _ _ _ _ h4⟩

end FurtherProofs.EmergentFermions
