/-
The shift of a gauge from the index of the linearisation.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Coordinates.BorderSign
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.Readings
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.ZeroMapTransport

/-!
# The shift from the index

The linearisation at a reading is, moved and read in a gauge, the operator of a framed strip, whose
index is the sum of the levels of its ends less twice the dimension.  The shift raises the level of
the last end by two for each turn.  So at framings with as many equations and unknowns two gauged
readings with the same vertices have one shift.

## Main results

* `FloerTheory.RectangleSigns.IsGaugedReading.shift_index`: the shift from a framing.
-/

open Set Metric Filter MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open FloerAnalysis.Orientation
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace FloerTheory.RectangleSigns

/-- The levels of the four ends after a shift. -/
theorem sum_levels_angles {d : ℕ} [NeZero d] {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Ta Tb Tc Td : Set X}
    (F : FramedQuadruple (d := d) Ta Tb Tc Td) (x y z v : X) (k : ℤ) :
    ∑ j, ⌊F.angles x y z v k 3 j / π⌋ - ∑ j, ⌊F.angles x y z v k 0 j / π⌋ -
        ∑ j, ⌊F.angles x y z v k 1 j / π⌋ - ∑ j, ⌊F.angles x y z v k 2 j / π⌋ =
      ∑ j, ⌊F.acd.ac.angle v j / π⌋ - ∑ j, ⌊F.abc.ab.angle x j / π⌋ -
        ∑ j, ⌊F.abc.bc.angle y j / π⌋ - ∑ j, ⌊F.acd.bc.angle z j / π⌋ + 2 * k := by
  simp only [FramedQuadruple.angles, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [sum_floor_shiftEnd]
  ring

/-- A border written out has the numbers it is written with. -/
theorem levels_of_eq {U T : Type*} {c : Border U T} {m n : ℕ} {ψ : Fin m → T}
    {Q : U → Fin n → ℝ} {M : Matrix (Fin n) (Fin m) ℝ} (e : c = ⟨m, n, ψ, Q, M⟩) :
    c.n = n ∧ c.m = m := by
  subst e
  exact ⟨rfl, rfl⟩

/-- A border read in a frame at another height has the numbers of its equations and unknowns. -/
theorem levels_gaugeBorder_moveBorder {d : ℕ} {h H : ℝ} {g : ℝ → ℝ} (hg : IsHeightMove h H g)
    (hh : 1 / 5 ≤ h) (hH : 1 / 5 ≤ H) {G : ℝ × ℝ → RealLinearMaps d} (hG : IsInvertibleGauge h G)
    (b : RectangleBorder d hH) :
    (gaugeBorder hh hG (moveBorder hg hh hH b)).n = b.n ∧
      (gaugeBorder hh hG (moveBorder hg hh hH b)).m = b.m :=
  have e := levels_of_eq (show moveBorder hg hh hH b = ⟨b.m, b.n,
    fun j => moveFields hg hh hH (b.ψ j), fun u => b.Q ((moveSections hg hh hH).symm u), b.M⟩
    from rfl)
  have e' : ∀ c : RectangleBorder d hh, (gaugeBorder hh hG c).n = c.n ∧
      (gaugeBorder hh hG c).m = c.m := fun _ => ⟨rfl, rfl⟩
  ⟨(e' _).1.trans e.1, (e' _).2.trans e.2⟩

variable {N : ℕ} {D : MultiDiagram N} [NeZero D.d] {i j l o : Fin N}
  {J : RectangleFields D.Surface D.d}
  {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {s : Fin 4 → ℝ → ℝ} (Δ : MultiAnalyticData D)
  (hP : ∀ r, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P r))
  (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P s J)
  {F : FramedQuadruple (d := D.d) (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))}
  (hF : F.ExtendsLocally)
  {x y z v : SymmetricProductSpace D.Surface D.d}
  {M : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))}
  (hS : IsRectangleSpace (D.curve i) (D.curve j) (D.curve l) (D.curve o) J x y z v M)
  {h δ : ℝ} {hh : 1 / 5 ≤ h} {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}
  (hc : IsRectangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) h x y z v Φ Ψ V W ρ R)
  {ξ : RectangleW D.d hh} (hξ : IsDecayingSection hh ρ ξ)
  {k : ℤ} {G : ℝ × ℝ → RealLinearMaps D.d}
  (hG : IsGaugedReading F x y z v hh Φ δ ξ k G) (hφ : IsGenericEnds (F.angles x y z v k))

include Δ hP hJ hS hc hξ hG hφ hF

/-- **The shift from a framing**: the levels of the ends, twice the shift and the dimension give
the number of equations less that of unknowns. -/
theorem IsGaugedReading.shift_index {b : RectangleBorder D.d hh}
    (hb : IsRectangleFraming b (sliceLinearization J hh Φ δ ξ)) :
    (b.n : ℤ) - b.m = ∑ r, ⌊F.acd.ac.angle v r / π⌋ - ∑ r, ⌊F.abc.ab.angle x r / π⌋ -
      ∑ r, ⌊F.abc.bc.angle y r / π⌋ - ∑ r, ⌊F.acd.bc.angle z r / π⌋ + 2 * k - 2 * D.d := by
  obtain ⟨hK, -, hop, -⟩ := hG.framed Δ hP hJ hS hc hξ hF
  have hm := (isRectangleFraming_gaugeBorder hG.le_height hG.invertible).2
    (hG.isFraming_moved Δ hP hJ hS hc hξ hF hb)
  rw [hop] at hm
  obtain ⟨hFr, hI⟩ := isFredholm_index_rectangleFramedMap hK hφ hG.le_height
    (right_mem_Icc.2 zero_le_one)
  have hi := (banachRealisation (RectangleW D.d hG.le_height)
    (RectangleE D.d (h + δ))).index_eq_of_isFraming (banachRealisation_realises _) hFr hm
  rw [hI, sum_levels_angles] at hi
  obtain ⟨en, em⟩ := levels_gaugeBorder_moveBorder (isHeightMove_bandBack hh hG.abs_lt)
    hG.le_height hh hG.invertible b
  rw [en, em] at hi
  exact hi.symm

end FloerTheory.RectangleSigns

end
