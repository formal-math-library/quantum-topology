/-
The value of a gauge at band shift zero.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Coordinates.BorderSign
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.Independence
import Canon.Lemmas.FloerAnalysis.TRI.RectangleGluedChart

/-!
# The value at band shift zero

At band shift zero the value of a gauge at the border without unknown and equation is the sign of
that border for the gauged fields at the height of the family.

## Main results

* `FloerTheory.RectangleSigns.gaugedBandSign_zero`: the value of a gauge at band shift zero.
-/

open scoped Manifold ContDiff Topology Real ENNReal
open Set Metric Filter MeasureTheory SingularInstanton HeegaardFloer
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Orientation hiding frameStructure

noncomputable section

namespace FloerTheory.RectangleSigns

/-- The translation of the band by zero does nothing. -/
theorem bandBack_zero (h : ℝ) : bandBack h 0 = id := by
  have e : (fun t : ℝ => t + 0 * rectangleBandWeight h t) = id := funext fun t => by simp
  rw [bandBack, e]
  exact funext fun t => Function.leftInverse_invFun Function.injective_id t

section Value

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {Ta Tb Tc Td : Set (SymmetricProductSpace S d)}
  {F : FramedQuadruple (d := d) Ta Tb Tc Td}
  {x y z v : SymmetricProductSpace S d} {h : ℝ} {hh : 1 / 5 ≤ h}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d} {ξ : RectangleW d hh} {k : ℤ}
  {G : ℝ × ℝ → RealLinearMaps d}

/-- **At band shift zero** the value at the border without unknown and equation is the sign of
that border for the gauged fields at the height of the family. -/
theorem gaugedBandSign_zero (J : RectangleFields S d)
    (sgn : (Fin 4 → Fin d → ℝ) → ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
      (ℝ × ℝ → RealLinearMaps d) → RectangleBorder d hH → ℤ)
    (hr : IsGaugedReading F x y z v hh Φ 0 ξ k G) :
    gaugedBandSign J sgn hr emptyColumns =
      rectangleFramedSign hh (sgn (F.angles x y z v k) h hh)
        (gaugedStructure J h Φ (Punctured.rep ξ) G) (gaugedTerm J h Φ (Punctured.rep ξ) G)
        emptyColumns := by
  have key : ∀ (H : ℝ) (hH : 1 / 5 ≤ H), H = h → ∀ Φ', Φ' = Φ → ∀ f', f' = Punctured.rep ξ →
      ∀ b : RectangleBorder d hH, b.m = 0 → b.n = 0 →
      rectangleFramedSign hH (sgn (F.angles x y z v k) H hH) (gaugedStructure J H Φ' f' G)
          (gaugedTerm J H Φ' f' G) b =
        rectangleFramedSign hh (sgn (F.angles x y z v k) h hh)
          (gaugedStructure J h Φ (Punctured.rep ξ) G) (gaugedTerm J h Φ (Punctured.rep ξ) G)
          emptyColumns := by
    rintro H hH rfl _ rfl _ rfl ⟨_, _, ψ, Q, M⟩ rfl rfl
    rw [show ψ = Fin.elim0 from funext fun i => i.elim0,
      show Q = fun _ => Fin.elim0 from funext fun _ => funext fun i => i.elim0,
      show M = 0 from Matrix.ext fun i => i.elim0]
    rfl
  have e : ∀ p : ℝ × ℝ, movePoint (bandBack h 0) p = p := fun p => by
    rw [bandBack_zero]
    rfl
  exact key _ hr.le_height (add_zero h) _ (funext fun q => by simp [moveChart, e]) _
    (funext fun p => by simp [e]) _ rfl rfl

end Value

end FloerTheory.RectangleSigns

end
