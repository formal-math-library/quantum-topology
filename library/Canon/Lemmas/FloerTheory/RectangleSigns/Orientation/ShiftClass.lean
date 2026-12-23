/-
The shift of a gauge from the index of the class.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.ReadingStructure
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.ShiftIndex
import Canon.Lemmas.FloerAnalysis.TRI.RectangleFredholm
import Canon.Lemmas.FloerAnalysis.TRI.RectangleSliceRegular

/-!
# The shift from the index of the class

The linearisation at the height of a rectangle has the index of the class.  So all gauges along
the rectangles of a class have one shift, regular or not.

## Main results

* `FloerTheory.RectangleSigns.IsGaugedReading.shift_of_class`: **the shift**.
-/

open Set Metric Filter MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open FloerAnalysis.Orientation
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace FloerTheory.RectangleSigns

open FloerAnalysis.MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} {i j l o : Fin N} (Δ : MultiAnalyticData D)
  (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
  {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hP : ∀ r, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P r))
  {s : Fin 4 → ℝ → ℝ} {J : RectangleFields D.Surface D.d}
  (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P s J)
  {F : FramedQuadruple (d := D.d) (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))}
  (hF : F.ExtendsLocally)
  {x y z v : SymmetricProductSpace D.Surface D.d}
  {M : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))}
  (hS : IsRectangleSpace (D.curve i) (D.curve j) (D.curve l) (D.curve o) J x y z v M)
  (hx : x ∈ torus (range ∘ D.curve i) ∩ torus (range ∘ D.curve j))
  (hy : y ∈ torus (range ∘ D.curve j) ∩ torus (range ∘ D.curve l))
  (hz : z ∈ torus (range ∘ D.curve l) ∩ torus (range ∘ D.curve o))
  (hv : v ∈ torus (range ∘ D.curve i) ∩ torus (range ∘ D.curve o))

include Δ hij hjl hlo hio hP hJ hF hS hx hy hz hv in
/-- **The shift from the class**: the levels of the ends, twice the shift and the index of the
class make twice the dimension. -/
theorem IsGaugedReading.shift_of_class
    {R : RectangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) x y z v} {μ : ℤ}
    (hμ : Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R μ)
    {q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hq : q ∈ M) (hqR : q ∈ rectangleModuli J R) {h : ℝ} {hh : 1 / 5 ≤ h}
    {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ} {ξ : RectangleW D.d hh}
    (hr : IsRectangleReading (D.curve i) (D.curve j) (D.curve l) (D.curve o) J q hh Φ Ψ 0 ξ)
    {n : ℤ} {G : ℝ × ℝ → RealLinearMaps D.d} (hG : IsGaugedReading F x y z v hh Φ 0 ξ n G) :
    ∑ r, ⌊F.acd.ac.angle v r / π⌋ - ∑ r, ⌊F.abc.ab.angle x r / π⌋ -
      ∑ r, ⌊F.abc.bc.angle y r / π⌋ - ∑ r, ⌊F.acd.bc.angle z r / π⌋ + 2 * n =
        μ + 2 * D.d := by
  have : NeZero D.d := ⟨D.d_pos.ne'⟩
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hφ := F.isGenericEnds_angles hx hy hz hv n
  obtain ⟨V, W, ρ, R₀, hc, -, hξ⟩ :=
    hS.isDecayingSection Δ hij hjl hlo hio hP hJ hq hr (by simpa using hh)
  obtain ⟨x', y', z', v', _, _, ρ', _, hsm, hc', hqh, -, hbs, -⟩ := id hr
  obtain ⟨hpos, hu, -, hR⟩ := hqR
  have eu := fun k => (apply_rectangleVertex hu k).symm.trans (apply_rectangleVertex hsm.2.1 k)
  obtain rfl : x = x' := eu 0
  obtain rfl : y = y' := eu 1
  obtain rfl : z = z' := eu 2
  obtain rfl : v = v' := eu 3
  rw [add_zero] at hqh
  rw [hqh] at hsm
  obtain ⟨hF₀, hind⟩ := Δ.hasRectangleFredholmIndex hij hjl hlo hio hP hp hp' s J hJ _ _ _ _ h
    (isSpaced_pair hh) q.2 hh hsm Φ Ψ _ _ ρ' _ hc' ξ (isBandSection_zero.1 hbs)
  obtain ⟨R', hco⟩ := Δ.hasRectangleCoefficients hij hjl hlo P s _ _ _ _ h hh Φ Ψ _ _ ρ' _ hc'
    (univ : Set (EuclideanSpace ℝ (Fin 0))) (fun _ => J) isOpen_univ
    (hJ.isSmoothRectangleFamilies 0)
  have hr₀ : 0 < bandRadius h := bandRadius_pos (by linarith)
  have hcd := contDiffAt_rectangleEquation (P := EuclideanSpace ℝ (Fin 0)) hp hp' hco
    (z := (((0 : EuclideanSpace ℝ (Fin 0)), (0 : ℝ)), ξ))
    ⟨mk_mem_prod (mem_univ _)
      (show (0 : ℝ) ∈ Ioo (-bandRadius h) (bandRadius h) from ⟨neg_lt_zero.2 hr₀, hr₀⟩),
      exists_norm_rep_le (isBandSection_zero.1 hbs).1⟩
  have hfix := fderiv_rectangleEquation_section (J := fun _ : EuclideanSpace ℝ (Fin 0) => J)
    (hcd.differentiableAt (WithTop.coe_ne_zero.2 ENat.top_ne_zero))
  set L := sliceLinearization J hh Φ 0 ξ with hLdef
  have hL : L.IsFredholm := hG.isFredholm_slice Δ hP hJ hS hF hc hξ hφ
  have hLμ : L.toLinearMap.index = μ := by
    subst hqh
    have e : L = (fderiv ℝ (Punctured.puncturedMap
        (triangleLead Φ fun (_ : EuclideanSpace ℝ (Fin 0)) w => J (q.1, w))
        (triangleZero Φ fun (_ : EuclideanSpace ℝ (Fin 0)) w => J (q.1, w))) (0, ξ)).comp
          (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0)) (RectangleW D.d hh)) := by
      rw [← hfix]
      exact ContinuousLinearMap.ext fun w => rfl
    rw [e]
    exact hind hpos hu μ (hR ▸ hμ)
  obtain ⟨g, hg⟩ := (banachRealisation _ _).exists_framing (banachRealisation_realises L) hL
  have hlev := hG.shift_index Δ hP hJ hF hS hc hξ hφ hg
  have he := (banachRealisation _ _).index_eq_of_isFraming (banachRealisation_realises L) hL hg
  omega

end FloerTheory.RectangleSigns

end
