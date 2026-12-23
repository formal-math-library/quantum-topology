/-
The root value after a foam of thickness one.
-/
import Canon.Lemmas.FloerLinks.RootValue.Monochrome
import Canon.Lemmas.FloerLinks.RootValue.OneColour

/-!
# The values of foams on colourings by one pigment

A foam between two webs of thickness one, itself of thickness one, each of whose facets reaches
an end, has one colouring that puts the pigment `a` on both ends.  So between the two monochrome
colourings its colour matrix has one entry: the decorations at `x_a` times a power of the value of
a sphere, in the factors of the two webs.

## Main definitions

* `FloerLinks.RootValue.ReachesEnds`: every facet reaches an end.
* `FloerLinks.RootValue.singleColouring`: the colouring by one pigment.
* `FloerLinks.RootValue.foamRoot`: the number by which a foam multiplies root values.

## Main results

* `FloerLinks.RootValue.colourMatrix_monochrome`: the entry.
* `FloerLinks.RootValue.foamRoot_ne_zero`: without decorations it does not vanish.
-/

namespace FloerLinks.RootValue

open GlFoam GlFoam.Triangulation

variable {N : ℕ} {Γ Γ' : PlaneWeb}

/-- Every facet of the foam holds a segment of one of its two webs. -/
def ReachesEnds (W : FoamBetween Γ Γ') : Prop :=
  ∀ f, (∃ e, W.toFoam.facet (W.bottomSide e).1 = f) ∨ ∃ e, W.toFoam.facet (W.topSide e).1 = f

/-- The colouring of a foam of thickness one by one pigment. -/
def singleColouring {α : Type} [DecidableEq α] {F : Foam α} (hF : ∀ f, F.thickness f = 1)
    (a : Fin N) : Colouring N F :=
  ⟨fun _ => {a}, fun f => by rw [hF, Finset.card_singleton], fun s hs => by
    have := F.flow s hs
    simp only [hF] at this
    omega⟩

/-- A colouring that puts one pigment on both ends is the colouring by it. -/
theorem eq_singleColouring {W : FoamBetween Γ Γ'} (hW : ∀ f, W.thickness f = 1)
    (hr : ReachesEnds W) {a : Fin N} {y : Colouring N W.toFoam}
    (hb : W.bottomPigments y = monochrome a) (ht : W.topPigments y = monochrome a) :
    y = singleColouring hW a := by
  refine Subtype.ext (funext fun f => ?_)
  rcases hr f with ⟨e, rfl⟩ | ⟨e, rfl⟩
  · exact congrFun hb e
  · exact congrFun ht e

/-- The number by which a foam of thickness one multiplies root values, read in the factors of
its two webs: its decorations at `x_a` times a power of the value of a sphere. -/
noncomputable def foamRoot (W : FoamBetween Γ Γ') (hW : ∀ f, W.thickness f = 1) (a : Fin N) :
    FractionRing (MvPolynomial (Fin N) ℤ) :=
  algebraMap (MvPolynomial (Fin N) ℤ) _ (W.numerator (singleColouring hW a)) *
    sphereRoot a ^ ((eulerChar W.vertex Finset.univ +
      Γ'.circlesOf Finset.univ - Γ.circlesOf Finset.univ) / 2)

/-- **The entry.** -/
theorem colourMatrix_monochrome (W : FoamBetween Γ Γ') (hW : ∀ f, W.thickness f = 1)
    (hr : ReachesEnds W) {a : Fin N}
    (hb : FoamBetween.IsFillable (monochrome (Γ := Γ) a))
    (ht : FoamBetween.IsFillable (monochrome (Γ := Γ') a)) :
    FoamBetween.colourMatrix N W (monochrome a) (monochrome a) * rootGauge Γ a =
      rootGauge Γ' a * foamRoot W hW a := by
  classical
  have e : FoamBetween.colourMatrix N W (monochrome a) (monochrome a) =
      algebraMap (MvPolynomial (Fin N) ℤ) _ (W.numerator (singleColouring hW a)) *
        FoamBetween.transferWeight W (singleColouring hW a) := by
    unfold FoamBetween.colourMatrix
    refine Finset.sum_eq_single (M := FractionRing (MvPolynomial (Fin N) ℤ)) _ (fun y hy hne => ?_)
      fun h => ?_
    · obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hy
      exact absurd (eq_singleColouring hW hr h1 h2) hne
    · exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, rfl⟩) h
  rw [e, mul_assoc, transferWeight_mul_rootGauge W _ (fun _ => rfl) hb ht, foamRoot]
  ring

/-- Without decorations the number is a power of the value of a sphere. -/
theorem foamRoot_of_undecorated (W : FoamBetween Γ Γ') (hW : ∀ f, W.thickness f = 1)
    (hd : ∀ f, W.decoration f = 1) (a : Fin N) :
    foamRoot W hW a = sphereRoot a ^ ((eulerChar W.vertex Finset.univ +
      Γ'.circlesOf Finset.univ - Γ.circlesOf Finset.univ) / 2) := by
  have : W.numerator (singleColouring hW a) = 1 := by
    unfold DecoratedFoam.numerator
    refine Finset.prod_eq_one fun f _ => ?_
    rw [hd f]
    exact map_one _
  rw [foamRoot, this, map_one, one_mul]

/-- Without decorations the number does not vanish. -/
theorem foamRoot_ne_zero (W : FoamBetween Γ Γ') (hW : ∀ f, W.thickness f = 1)
    (hd : ∀ f, W.decoration f = 1) (a : Fin N) : foamRoot W hW a ≠ 0 := by
  rw [foamRoot_of_undecorated W hW hd]
  exact zpow_ne_zero _ (sphereRoot_ne_zero a)

end FloerLinks.RootValue
