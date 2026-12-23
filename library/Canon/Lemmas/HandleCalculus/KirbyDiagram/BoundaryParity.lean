/-
A sign that sees the parity of the first Betti number of a front boundary.
-/
import Canon.Lemmas.Kirby.FluxColouring
import Canon.Lemmas.Kirby.Handlebody.TradeFactor
import Canon.Lemmas.Kirby.SignatureBoundary

/-!
# A dotted unknot is not the empty cobordism

The flux colourings without phases weigh a closed diagram by `-1` to the number of undotted
components and of dotted unknots, as four is `-1` modulo five.  A trade keeps this sign and the
signature, a blow-up changes the sign and moves the signature by one.  So their product depends
on the front boundary only.

## Main results

* `Kirby.KirbyDiagram.FrontBoundaryEquiv.fluxValue_eq`: the invariance.
* `Kirby.KirbyDiagram.not_frontBoundaryEquiv_ring_zero`: a lone dotted unknot is not empty.
* `Kirby.not_boundaryRel_ring_zero`: nor is its 2-handlebody front boundary equivalent to a ball.
-/

open CategoryTheory MonoidalCategory

namespace Kirby

namespace KirbyDiagram

/-- Without phases, diagrams with equal values keep equal values inside any diagram. -/
theorem Context.fluxValue_fill_congr {a b A B : ℕ} (T : Context a b A B)
    {f g : KirbyDiagram a b} (h : fluxValue false f = fluxValue false g) :
    fluxValue false (T.fill f) = fluxValue false (T.fill g) := by
  induction T with
  | hole => exact h
  | compBelow D T ih => simp only [Context.fill, fluxValue, ih]
  | compAbove T D ih => simp only [Context.fill, fluxValue, ih]
  | tensorLeft D T ih => funext x y; simp only [Context.fill, fluxValue, ih]
  | tensorRight T D ih => funext x y; simp only [Context.fill, fluxValue, ih]

/-- Without phases a simple crossing is its own inverse. -/
theorem _root_.HandleCalculus.fluxValue_crossing_one : fluxValue false (crossing 1 1) =
    fluxValue false (crossingInv 1 1) := by
  have h : ∀ x y : Fluxes 2, fluxEntry false (crossing 1 1) x y =
      fluxEntry false (crossingInv 1 1) x y := by decide +kernel
  exact funext fun x => funext fun y => h x y

/-- Without phases a trade keeps the value. -/
theorem _root_.HandleCalculus.fluxValue_ring_eq_meridianCircle (n : ℕ) :
    fluxValue false (ring n) = fluxValue false (meridianCircle n) := by
  have mid : fluxValue false ((KirbyDiagram.id 1).tensor ((crossing 1 1).comp (crossing 1 1))) =
      fluxValue false (KirbyDiagram.id 3) := by
    have h : fluxValue false ((crossing 1 1).comp (crossing 1 1)) =
        fluxValue false (KirbyDiagram.id 2) := by
      rw [← fluxValue_crossing_inv 1 1]
      change fluxValue false (crossing 1 1) * fluxValue false (crossing 1 1) = _
      conv_lhs => arg 2; rw [HandleCalculus.fluxValue_crossing_one]
      rfl
    rw [← fluxValue_tensor_id 1 2]
    funext x y
    simp only [fluxValue] at h ⊢
    rw [h]
  have loop : ∀ x y : Fluxes 1, fluxEntry false (ring 1) x y = fluxEntry false
      ((cup.tensor (KirbyDiagram.id 1)).comp (cap.tensor (KirbyDiagram.id 1))) x y := by
    decide +kernel
  have one : fluxValue false (ring 1) = fluxValue false (meridianCircle 1) := by
    refine (funext fun x => funext fun y => loop x y).trans ?_
    change fluxValue false (cup.tensor (KirbyDiagram.id 1)) *
        fluxValue false (cap.tensor (KirbyDiagram.id 1)) =
      ((1 * fluxValue false (cup.tensor (KirbyDiagram.id 1)) * 1) *
        (fluxValue false ((KirbyDiagram.id 1).tensor ((crossing 1 1).comp (crossing 1 1))) * 1)) *
          (fluxValue false (cap.tensor (KirbyDiagram.id 1)) * 1)
    rw [mid, show fluxValue false (KirbyDiagram.id 3) = 1 from rfl]
    simp only [Matrix.mul_one, Matrix.one_mul]
  obtain ⟨P, hr, hm⟩ := Context.exists_fill_one n
  rw [← fluxValue_eq_of_twoDeformation hr, ← fluxValue_eq_of_twoDeformation hm]
  exact P.fluxValue_fill_congr one

/-- Without phases an unknot of framing `1` or `-1` counts minus one. -/
theorem _root_.HandleCalculus.fluxValue_framedUnknot (p : Bool) :
    fluxValue false (framedUnknot p) = -fluxValue false (KirbyDiagram.id 0) := by
  have kink : fluxValue false ((bundleKink p 1).tensor (KirbyDiagram.id 1)) =
      fluxValue false (KirbyDiagram.id 2) := by
    have h : fluxValue false (bundleKink p 1) = fluxValue false (KirbyDiagram.id 1) := by
      funext x y
      rw [fluxValue_bundleKink, fluxValue_id]
      simp [linkCoeff, phase_zero]
    rw [← fluxValue_tensor_id 1 1]
    funext x y
    simp only [fluxValue] at h ⊢
    rw [h]
  have loop : ∀ x y : Fluxes 0, fluxEntry false (cup.comp cap) x y =
      -fluxEntry false (KirbyDiagram.id 0) x y := by decide +kernel
  refine Eq.trans ?_ (funext fun x => funext fun y => loop x y)
  change fluxValue false cup * fluxValue false ((bundleKink p 1).tensor (KirbyDiagram.id 1)) *
    fluxValue false cap = fluxValue false cup * fluxValue false cap
  rw [kink, show fluxValue false (KirbyDiagram.id 2) = 1 from rfl, Matrix.mul_one]

/-- The sign of an integer in `ℤ/5`. -/
def _root_.HandleCalculus.paritySign (k : ℤ) : ZMod 5 :=
  ((-1 : (ZMod 5)ˣ) ^ k : (ZMod 5)ˣ)

/-- Signs multiply. -/
theorem _root_.HandleCalculus.paritySign_add (j k : ℤ) :
    HandleCalculus.paritySign (j + k) =
      HandleCalculus.paritySign j * HandleCalculus.paritySign k := by
  rw [HandleCalculus.paritySign, zpow_add, Units.val_mul]
  rfl

/-- The sign of zero. -/
theorem _root_.HandleCalculus.paritySign_zero : HandleCalculus.paritySign 0 = 1 := by
  rw [HandleCalculus.paritySign, zpow_zero, Units.val_one]

/-- Equivalent front boundaries have the same product of value without phases and sign of the
signature, inside every diagram. -/
theorem FrontBoundaryEquiv.fluxValue_eq {a b : ℕ} {f g : KirbyDiagram a b}
    (h : FrontBoundaryEquiv f g) :
    fluxValue false g = HandleCalculus.paritySign (g.signature - f.signature) • fluxValue false f
        := by
  induction h with
  | deformation h =>
    rw [h.signature_eq, sub_self, HandleCalculus.paritySign_zero, one_smul,
        fluxValue_eq_of_twoDeformation h]
  | @symm a b f g _ ih =>
    rw [ih, smul_smul, ← HandleCalculus.paritySign_add,
      show f.signature - g.signature + (g.signature - f.signature) = 0 by ring,
          HandleCalculus.paritySign_zero,
      one_smul]
  | @trans a b f g h _ _ ih ih' =>
    rw [ih', ih, smul_smul, ← HandleCalculus.paritySign_add, sub_add_sub_cancel]
  | @comp_congr a b c f f' g g' hf hg ih ih' =>
    obtain ⟨j, hj⟩ := hf.exists_shift
    obtain ⟨k, hk⟩ := hg.exists_shift
    have j₀ := hj .hole
    have k₀ := hk .hole
    have j₁ := hj (.compAbove .hole g)
    have k₁ := hk (.compBelow f' .hole)
    simp only [Context.fill] at j₀ k₀ j₁ k₁
    rw [show (f'.comp g').signature - (f.comp g).signature =
      (f'.signature - f.signature) + (g'.signature - g.signature) by omega,
          HandleCalculus.paritySign_add]
    change fluxValue false f' * fluxValue false g' =
      _ • (fluxValue false f * fluxValue false g)
    rw [ih, ih', Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  | @tensor_congr a b c d f f' g g' hf hg ih ih' =>
    obtain ⟨j, hj⟩ := hf.exists_shift
    obtain ⟨k, hk⟩ := hg.exists_shift
    have j₀ := hj .hole
    have k₀ := hk .hole
    have j₁ := hj (.tensorRight .hole g)
    have k₁ := hk (.tensorLeft f' .hole)
    simp only [Context.fill] at j₀ k₀ j₁ k₁
    rw [show (f'.tensor g').signature - (f.tensor g).signature =
      (f'.signature - f.signature) + (g'.signature - g.signature) by omega,
          HandleCalculus.paritySign_add]
    funext x y
    simp only [fluxValue, ih, ih', Matrix.smul_apply, smul_eq_mul]
    exact mul_mul_mul_comm _ _ _ _
  | trade n =>
    have h := signature_fill_trade (n := n) .hole
    simp only [Context.fill] at h
    rw [h, sub_self, HandleCalculus.paritySign_zero, one_smul,
        HandleCalculus.fluxValue_ring_eq_meridianCircle n]
  | blowUp p =>
    have h := signature_fill_framedUnknot .hole p
    simp only [Context.fill] at h
    rw [HandleCalculus.fluxValue_framedUnknot, h]
    cases p <;> simp [HandleCalculus.paritySign]

/-- A dotted unknot with nothing through it has signature zero. -/
theorem _root_.HandleCalculus.signature_ring_zero : (ring 0).signature = (KirbyDiagram.id
    0).signature := by
  have : Subsingleton (Submodule ℝ (Fin 0 → ℝ)) := inferInstance
  have e : cycleSpace (ring 0) = cycleSpace (KirbyDiagram.id 0) := this.elim _ _
  rw [KirbyDiagram.signature, KirbyDiagram.signature]
  erw [e]
  rfl

/-- A dotted unknot with nothing through it does not bound the front boundary of the ball. -/
theorem not_frontBoundaryEquiv_ring_zero :
    ¬ FrontBoundaryEquiv (ring 0) (KirbyDiagram.id 0) := fun h => by
  have e := congrFun (congrFun h.fluxValue_eq Fin.elim0) Fin.elim0
  rw [HandleCalculus.signature_ring_zero, sub_self, HandleCalculus.paritySign_zero, one_smul] at e
  have ne : fluxEntry false (KirbyDiagram.id 0) Fin.elim0 Fin.elim0 ≠
      fluxEntry false (ring 0) Fin.elim0 Fin.elim0 := by decide +kernel
  exact ne e

end KirbyDiagram

open KirbyDiagram KirbyTangleCat HandlebodyCat in
/-- The 2-handlebody of a dotted unknot with nothing through it is not front boundary equivalent to
an identity. -/
theorem not_boundaryRel_ring_zero :
    ¬ boundaryRel (ofDiagram (g := 0) (h := 0) (ring 0)) (𝟙 _) := fun hr => by
  have hr' : FrontBoundaryEquiv
      ((KirbyDiagram.id 0).comp ((ring 0).comp (KirbyDiagram.id 0))) (KirbyDiagram.id 0) := hr
  exact not_frontBoundaryEquiv_ring_zero
    (.trans (.deformation (.trans (TwoDeformation.comp_id _).symm (TwoDeformation.id_comp _).symm))
      hr')

end Kirby
