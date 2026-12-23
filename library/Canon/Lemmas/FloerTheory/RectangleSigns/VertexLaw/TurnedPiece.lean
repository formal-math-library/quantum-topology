/-
The piece of a rectangle in a gauge followed by whole turns across the strip.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexLaw.GluedColumn
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexLaw.PiecesFirst
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexLaw.RigidPiece
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexLaw.RotatedFields
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexLaw.RotatedStrip

/-!
# The turned piece of a rectangle

A gauged reading followed by whole turns across the strip is one of the quadruple shifted at the
lower end.  Where the orientations of the potentials take one value at terms and borders and at
the rotated ones, a column has the same sign in both readings.

## Main results

* `FloerTheory.RectangleSigns.angles_shifted_rotated`: the ends.
* `FloerTheory.RectangleSigns.IsGaugedReading.mul_turns`: the turned reading.
* `FloerTheory.RectangleSigns.IsGaugedReading.turned_column_sign`: **the sign of a column in it**.
-/

open Set Metric Filter MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open FloerAnalysis.Orientation
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace FloerTheory.RectangleSigns

/-- **The ends of the shifted quadruple** with the turns taken from the shift are the rotated
ones. -/
theorem angles_shifted_rotated {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Ta Tb Tc Td : Set X}
    (F : FramedQuadruple (d := d) Ta Tb Tc Td) (x y z v : X) (k n : ℤ) :
    (F.shifted (-n)).angles x y z v (k - n) = rotatedEnds n (F.angles x y z v k) := by
  rw [FramedQuadruple.angles_shifted]
  funext j
  fin_cases j
  all_goals simp [rotatedEnds, FramedQuadruple.angles, shiftEnd_shiftEnd, sub_eq_add_neg, add_comm]

open FloerAnalysis.MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
  {σ : Fin 4 → ℝ → ℝ} {J : RectangleFields D.Surface D.d}
  (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P σ J)
  {x y z v : SymmetricProductSpace D.Surface D.d}
  {h c₀ ρ R : ℝ} {hh : 1 / 5 ≤ h}
  {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)}
  {F : FramedQuadruple (d := D.d) (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))} (hF : F.ExtendsLocally)
  (hc : IsRectangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) h x y z v Φ Ψ V W ρ R)
  {ξ : RectangleW D.d hh} (hξ : IsDecayingSection hh ρ ξ) {k : ℤ}
  {G : ℝ × ℝ → RealLinearMaps D.d} (hG : IsGaugedReading F x y z v hh Φ c₀ ξ k G) (n : ℤ)
include Δ hP hJ hF hc hξ hG

/-- **A gauged reading followed by turns.** -/
theorem IsGaugedReading.mul_turns :
    IsGaugedReading (F.shifted (-n)) x y z v hh Φ c₀ ξ (k - n)
      fun p => G p * rotationField D.d n p := by
  obtain ⟨R', hc', -⟩ := exists_gauged_strip Δ hP hJ hc hξ hF hG.abs_lt hG.le_height hG.gauge
  have hgauge := hG.gauge.mul_turns_start hG.le_height hc' n
  obtain ⟨-, -, -, -, hI⟩ := exists_gauged_strip Δ hP hJ hc hξ
    (FramedQuadruple.ExtendsLocally.shifted hF (-n)) hG.abs_lt hG.le_height hgauge
  exact ⟨hG.abs_lt, hG.le_height, hgauge, hI⟩

variable {M : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))}
  (hS : IsRectangleSpace (D.curve i) (D.curve j) (D.curve l) (D.curve o) J x y z v M)
  {sgn : (Fin 4 → Fin D.d → ℝ) → ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
    (ℝ × ℝ → RealLinearMaps D.d) → RectangleBorder D.d hH → ℤ}
  (hsgn : ∀ φ, IsGenericEnds φ → IsRectangleSignSystem φ (sgn φ))
  (hrot : ∀ φ, IsGenericEnds φ → ∀ (m : ℤ) (H : ℝ) (hH : 1 / 5 ≤ H) (B : ℝ × ℝ → _)
    (f : RectangleBorder D.d hH),
    IsRectanglePotential H φ B → IsRectangleFraming f (rectangleModelMap hH B) →
    sgn (rotatedEnds m φ) H hH (rotatedTerm m B)
      (gaugeBorder hH (isInvertibleGauge_rotationField H D.d m) f) = sgn φ H hH B f)
  (hφ : IsGenericEnds (F.angles x y z v k))
include hS hsgn hrot hφ

/-- **A column in the turned reading** frames with the sign that it has in the reading. -/
theorem IsGaugedReading.turned_column_sign {colb : RectangleE D.d h}
    (hb : IsRectangleFraming ⟨1, 0, fun _ => colb, fun _ => Fin.elim0, 0⟩
      (sliceLinearization J hh Φ c₀ ξ)) :
    let G' := fun p => G p * rotationField D.d n p
    let hG' := hG.mul_turns Δ hP hJ hF hc hξ n
    let f := Punctured.rep ξ ∘ movePoint (bandBack h c₀)
    let Φ' := moveChart (bandBack h c₀) Φ
    let ψ' := (gaugeFields hG.le_height hG'.invertible).symm
      ((moveFields (isHeightMove_band hh hG.abs_lt) hh hG.le_height).symm colb)
    let ψ := (gaugeFields hG.le_height hG.invertible).symm
      ((moveFields (isHeightMove_band hh hG.abs_lt) hh hG.le_height).symm colb)
    IsRectangleFraming ⟨1, 0, fun _ => ψ', fun _ => Fin.elim0, 0⟩
        (rectangleFramedMap hG.le_height (gaugedStructure J (h + c₀) Φ' f G')
          (gaugedTerm J (h + c₀) Φ' f G') 1) ∧
      rectangleFramedSign hG.le_height
          (sgn ((F.shifted (-n)).angles x y z v (k - n)) (h + c₀) hG.le_height)
          (gaugedStructure J (h + c₀) Φ' f G') (gaugedTerm J (h + c₀) Φ' f G')
          ⟨1, 0, fun _ => ψ', fun _ => Fin.elim0, 0⟩ =
        rectangleFramedSign hG.le_height (sgn (F.angles x y z v k) (h + c₀) hG.le_height)
          (gaugedStructure J (h + c₀) Φ' f G) (gaugedTerm J (h + c₀) Φ' f G)
          ⟨1, 0, fun _ => ψ, fun _ => Fin.elim0, 0⟩ := by
  intro G' hG' f Φ' ψ' ψ
  have hH := hG.le_height
  have hF' := FramedQuadruple.ExtendsLocally.shifted hF (-n)
  have hfr' := (hG'.column_framed Δ hP hJ hS hc (sgn := sgn) hξ hF' hb).1
  refine ⟨hfr', ?_⟩
  obtain ⟨hfr, -⟩ := hG.column_framed Δ hP hJ hS hc (sgn := sgn) hξ hF hb
  have hK := (hG.framed Δ hP hJ hS hc hξ hF).1
  have hK' := (hG'.framed Δ hP hJ hS hc hξ hF').1
  set bm := moveBorder (isHeightMove_bandBack hh hG.abs_lt) hH hh
    (⟨1, 0, fun _ => colb, fun _ => Fin.elim0, 0⟩ : RectangleBorder D.d hh)
  have e₁ : gaugeBorder hH hG.invertible bm = ⟨1, 0, fun _ => ψ, fun _ => Fin.elim0, 0⟩ :=
    gaugeBorder_moveBorder_bandBack_column hG.abs_lt hH hG.invertible colb
  have e₂ : gaugeBorder hH hG'.invertible bm = ⟨1, 0, fun _ => ψ', fun _ => Fin.elim0, 0⟩ :=
    gaugeBorder_moveBorder_bandBack_column hG.abs_lt hH hG'.invertible colb
  rw [← e₂, gaugeBorder_mul hG.invertible (isInvertibleGauge_rotationField (h + c₀) D.d n)
    hG'.invertible (fun _ _ => rfl), e₁]
  have hu : ∀ p ∈ rectangleStrip (h + c₀), IsUnit (G p) := fun p hp => (hG.gauge.frame p hp).1
  rw [angles_shifted_rotated] at hK' ⊢
  refine (rectangleFramedSign_rotated (η := 1) hφ
    ((hsgn _ (isGenericEnds_rotatedEnds n hφ)).model _ hH) hK hK'
    (fun τ _ p hp => gaugedStructure_rotated hu (fun _ _ => rfl) τ hp)
    (fun p hp => gaugedTerm_rotated hu (fun _ _ => rfl) hG.gauge.contDiffOn
      (fun q hq => stripStructure_one Δ hJ (by linarith) hq) hp)
    (fun S g hS' hg => by rw [hrot _ hφ n _ hH S g hS' hg, one_mul]) hfr).trans (one_mul _)

end FloerTheory.RectangleSigns

end
