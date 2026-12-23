import Canon.Lemmas.FurtherProofs.EmergentFermions.Cocycle.Normal

/-!
# Changes that connect two supercohomology cocycles

Two cocycles whose pullbacks along a map of vertices agree differ by the changes that the prisms of
their differences give, one layer after the other.
-/

namespace FurtherProofs.EmergentFermions

open StatementNotions StatementNotions.BitExpr Supercocycle Supersimplex

variable {ι : Type}

theorem twist_prismTwo {x z : Supersimplex ι} {P : ι → ι}
    (hP : ∀ a b c, x.majorana (P a) (P b) (P c) = z.majorana (P a) (P b) (P c)) (a b c : ι) :
    twist (prismTwo P (x.majorana - z.majorana)) a b c = x.majorana a b c - z.majorana a b c := by
  refine Eq.trans ?_ (delta_prismTwo P (c := x.majorana - z.majorana) (fun p q r s => ?_)
    (fun p q r => sub_eq_zero.2 (hP p q r)) a b c)
  · simp only [twist, CharTwo.sub_eq_add]
  · have h1 := x.majorana_coboundary p q r s
    have h2 := z.majorana_coboundary p q r s
    simp only [deltaTwo, Pi.sub_apply, CharTwo.sub_eq_add]
    linear_combination h1 + h2

/-- The cochain of degree two that connects two fermion layers. -/
def connectFermion (P : ι → ι) (c : ι → ι → ι → ι → ZMod 2) (a b d : ι) : ZMod 2 :=
  prismThree P c a b d - prismThree P c b b b

theorem coboundaryTwo_connectFermion {x z : Supersimplex ι} {P : ι → ι}
    (h : x.parity = z.parity) (h' : x.majorana = z.majorana)
    (hP : ∀ a b c d, x.fermion (P a) (P b) (P c) (P d) = z.fermion (P a) (P b) (P c) (P d))
    (a b c d : ι) :
    coboundaryTwo (connectFermion P (x.fermion - z.fermion)) a b c d =
      x.fermion a b c d - z.fermion a b c d := by
  refine Eq.trans ?_ (deltaTwo_prismThree P (c := x.fermion - z.fermion) (fun p q r s t => ?_)
    (fun p q r s => sub_eq_zero.2 (hP p q r s)) a b c d)
  · simp only [coboundaryTwo_eq, deltaTwo, connectFermion]
    abel
  · have h1 := x.coboundary_fermion p q r s t
    have h2 := z.coboundary_fermion p q r s t
    rw [h, h'] at h1
    have h3 : (2 : ZMod 2) = 0 := rfl
    simp only [deltaThree, Pi.sub_apply, CharTwo.sub_eq_add]
    linear_combination h1 + h2 + fermionCoboundary (twist z.parity) z.majorana p q r s t * h3

theorem connectFermion_self {P : ι → ι} {c : ι → ι → ι → ι → ZMod 2}
    (h : ∀ a b d e, coboundaryTwo (connectFermion P c) a b d e = c a b d e) (a b : ι) :
    connectFermion P c a a b = c a a a b ∧ connectFermion P c a b b = c a b b b := by
  have h1 := h a a a b
  have h2 := h a b b b
  have h3 : (2 : ZMod 2) = 0 := rfl
  simp only [coboundaryTwo, connectFermion] at *
  constructor
  · linear_combination h1 - (prismThree P c a a b - prismThree P c a a a) * h3
  · linear_combination h2 - (prismThree P c a b b - prismThree P c b b b) * h3

/-- The cochain of degree three that connects two families of phases. -/
def connectPhase (P : ι → ι) (c : ι → ι → ι → ι → ι → Additive ℂˣ) (a b d e : ι) : Additive ℂˣ :=
  prismFour P c a b d e - deltaTwo (fillThree (prismFour P c)) a b d e

theorem deltaThree_prismFour_phase {x z : Supersimplex ι} {P : ι → ι}
    (h : x.parity = z.parity) (h' : x.majorana = z.majorana) (h'' : x.fermion = z.fermion)
    (hP : ∀ a b c d e, x.phase (P a) (P b) (P c) (P d) (P e) =
      z.phase (P a) (P b) (P c) (P d) (P e)) (a b c d e : ι) :
    deltaThree (prismFour P fun a b c d e => Additive.ofMul (x.phase a b c d e) -
        Additive.ofMul (z.phase a b c d e)) a b c d e =
      Additive.ofMul (x.phase a b c d e) - Additive.ofMul (z.phase a b c d e) := by
  refine deltaThree_prismFour P (fun p q r s t u => ?_)
    (fun p q r s t => sub_eq_zero.2 (congrArg Additive.ofMul (hP p q r s t))) a b c d e
  have h1 := congrArg Additive.ofMul (x.coboundary_phase p q r s t u)
  have h2 := congrArg Additive.ofMul (z.coboundary_phase p q r s t u)
  rw [h, h', h''] at h1
  simp only [ofMul_mul, ofMul_div] at h1 h2
  simp only [deltaFour]
  linear_combination (norm := module) h1 - h2

theorem rephase_connectPhase {x z : Supersimplex ι} {P : ι → ι}
    (h : x.parity = z.parity) (h' : x.majorana = z.majorana) (h'' : x.fermion = z.fermion)
    (hP : ∀ a b c d e, x.phase (P a) (P b) (P c) (P d) (P e) =
      z.phase (P a) (P b) (P c) (P d) (P e)) :
    rephase (fun a b c d => (-connectPhase P (fun a b c d e => Additive.ofMul
      (x.phase a b c d e) - Additive.ofMul (z.phase a b c d e)) a b c d).toMul) x = z := by
  refine Supersimplex.ext h h' h'' ?_
  funext a b c d e
  refine Additive.ofMul.injective ((ofMul_phase_rephase _ x a b c d e).trans ?_)
  have h1 := deltaThree_prismFour_phase h h' h'' hP a b c d e
  simp only [deltaThree, connectPhase, deltaTwo] at *
  linear_combination (norm := module) -h1

end FurtherProofs.EmergentFermions
