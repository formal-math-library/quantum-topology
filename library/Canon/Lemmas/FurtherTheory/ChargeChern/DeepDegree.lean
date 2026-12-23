/-
The degree on the meridian sphere read on small meridian discs.
-/
import Canon.Lemmas.EulerStructure.ZeroSurgery.SphereDegree
import Canon.Lemmas.FurtherTheory.ChargeChern.DeepExterior

/-!
# The degree read on small meridian discs

The meridian sphere of the surgery framed by `0` may be split at any radius `δ` with `0 < δ ≤ 1`:
on the common circle the lifts of the two readings differ by a factor which turns as many times
as the degree.

## Main results

* `FurtherTheory.ChargeChern.winds_deep`: the degree from lifts at the radius `δ`.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter PoleDegree EulerVect ComplexConjugate SmoothEulerStructure

noncomputable section

namespace FurtherTheory.ChargeChern

open Knot.SphereTube Manifold3.ChargeDetermined Manifold3.ZeroSurgery

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {K : Knot.Link (𝓡 3) M 1} {T' : Knot.Tube K} {G : ∀ x : M, TangentSpace (𝓡 3) x}

/-- The reading of a field outside the radius `δ`, in the quaternion frame. -/
def deepOuter (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
    (G : ∀ x : M, TangentSpace (𝓡 3) x) (δ : ℝ) (ζ : ℂ) : ℝ × ℂ :=
  (1 + δ ^ 2) • fieldCoord (deepPoint δ (1, conj ζ)) (pullBack φ G (deepPoint δ (1, conj ζ)))

/-- The reading of a field inside the radius `δ`. -/
def deepInner (T' : Knot.Tube K) (G : ∀ x : M, TangentSpace (𝓡 3) x) (δ : ℝ) (ζ : ℂ) : ℝ × ℂ :=
  deepFrame δ ((δ : ℂ) * ζ) (T'.coords 0 G (0, (δ : ℂ) * ζ))

/-- The outer readings are continuous in the radius and the point. -/
theorem continuousOn_deepOuter
    (hφ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) (tube 0) 0 1 o φ)
    (hG : IsRelativeVectorField (𝓡 3) G) {r : ℝ × ℂ → ℝ} {D : Set (ℝ × ℂ)}
    (hr : ContinuousOn r D) (h0 : ∀ p ∈ D, 0 < r p) :
    ContinuousOn (fun p => deepOuter φ G (r p) p.2) D := by
  set γ : ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun p =>
    deepPoint (r p) (1, conj p.2)
  have hc : ContinuousOn (fun p : ℝ × ℂ => (r p, ((1 : Circle), conj p.2))) D :=
    hr.prodMk
      (continuousOn_const.prodMk (Complex.continuous_conj.comp_continuousOn continuousOn_snd))
  have hγ : ContinuousOn γ D :=
    (continuous_deepPoint.comp_continuousOn' hc).congr fun p _ => rfl
  have hm : MapsTo γ D (greatCircle.complement : Set _) := fun p hp =>
    deepPoint_mem_complement (h0 p hp).ne' _
  have hφγ : ContinuousOn (fun p => φ (γ p)) D := hφ.continuousOn.comp hγ hm
  have hF : ContinuousOn (fun p => (⟨φ (γ p), G (φ (γ p))⟩ : TangentBundle (𝓡 3) M)) D :=
    hG.1.comp_continuousOn hφγ
  have h := continuousOn_fieldCoord_pullBack hφ (F := fun _ : ℝ × ℂ => G) hγ hm hF
  exact (continuousOn_const.add (hr.pow 2)).smul h

/-- The inner readings are continuous in the radius and the point. -/
theorem continuousOn_deepInner (hG : IsRelativeVectorField (𝓡 3) G) {r : ℝ × ℂ → ℝ}
    {D : Set (ℝ × ℂ)} (hr : ContinuousOn r D) (h0 : ∀ p ∈ D, 0 < r p) :
    ContinuousOn (fun p => deepInner T' G (r p) p.2) D := by
  have hw : ContinuousOn (fun p : ℝ × ℂ => (r p : ℂ) * p.2) D :=
    (Complex.continuous_ofReal.comp_continuousOn hr).mul continuousOn_snd
  have hp : ContinuousOn (fun p : ℝ × ℂ => ((0 : ℝ), (r p : ℂ) * p.2)) D :=
    continuousOn_const.prodMk hw
  have hF : ContinuousOn (fun p : ℝ × ℂ =>
      (⟨T' 0 (0, (r p : ℂ) * p.2), G (T' 0 (0, (r p : ℂ) * p.2))⟩ :
        TangentBundle (𝓡 3) M)) D :=
    hG.1.comp_continuousOn ((T'.continuous 0).comp_continuousOn hp)
  have h := T'.continuousOn_coords 0 (F := fun _ : ℝ × ℂ => G) hp hF
  have hq : ContinuousOn (fun p : ℝ × ℂ =>
      (r p, ((r p : ℂ) * p.2, T'.coords 0 G (0, (r p : ℂ) * p.2)))) D :=
    hr.prodMk (hw.prodMk h)
  have hm : MapsTo (fun p : ℝ × ℂ =>
      (r p, ((r p : ℂ) * p.2, T'.coords 0 G (0, (r p : ℂ) * p.2)))) D
      {q : ℝ × ℂ × ℝ × ℂ | 0 < q.1} := fun p hp => h0 p hp
  exact (continuousOn_deepFrame.comp hq hm).congr fun p _ => rfl

/-- **The degree from lifts at the radius `δ`.** -/
theorem winds_deep
    (hφ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) (tube 0) 0 1 o φ)
    (hT' : IsNewTube φ T') (hG : IsRelativeVectorField (𝓡 3) G) {d : ℤ}
    (hd : HasSphereDegree φ T' 1 G d) {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1) {a a' : ℂ → ℂ × ℂ}
    (ha : ContinuousOn a (closedBall 0 1)) (ha' : ContinuousOn a' (closedBall 0 1))
    (hax : ∀ ζ ∈ closedBall (0 : ℂ) 1, IsSpinor (deepOuter φ G δ ζ) (a ζ) ∧ a ζ ≠ 0)
    (hax' : ∀ ζ ∈ closedBall (0 : ℂ) 1, IsSpinor (deepInner T' G δ ζ) (a' ζ) ∧ a' ζ ≠ 0) :
    Winds (fun θ => spinorFactor (a (rim θ)) (a' (rim θ))) d := by
  set D := Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1
  set r : ℝ → ℝ := fun t => 1 + t * (δ - 1)
  have hr : ∀ t ∈ Icc (0 : ℝ) 1, r t ∈ Ioc (0 : ℝ) 1 := fun t ht => by
    constructor <;> simp only [r] <;> nlinarith [ht.1, ht.2, hδ.1, hδ.2]
  have hrc : Continuous fun p : ℝ × ℂ => r p.1 := by fun_prop
  set fo : ℝ × ℂ → ℝ × ℂ := fun p => deepOuter φ G (r p.1) p.2
  set fi : ℝ × ℂ → ℝ × ℂ := fun p => deepInner T' G (r p.1) p.2
  have hcomp : ∀ p ∈ D, deepPoint (r p.1) (1, conj p.2) ∈ greatCircle.complement := fun p hp =>
    deepPoint_mem_complement (hr _ hp.1).1.ne' _
  have hfo : ContinuousOn fo D :=
    continuousOn_deepOuter hφ hG hrc.continuousOn fun p hp => (hr _ hp.1).1
  have hfi : ContinuousOn fi D :=
    continuousOn_deepInner hG hrc.continuousOn fun p hp => (hr _ hp.1).1
  have hfo0 : ∀ x ∈ D, fo x ≠ 0 := fun x hx =>
    smul_ne_zero (by positivity : (1 + r x.1 ^ 2 : ℝ) ≠ 0) fun h => hG.2.1 _
      ((pullBack_eq_zero_iff (bijective_mfderiv hφ (hcomp x hx))).1
        (fieldCoord_eq_zero_iff.1 h))
  have hfi0 : ∀ x ∈ D, fi x ≠ 0 := fun x hx =>
    deepFrame_ne_zero (hr _ hx.1) (by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr _ hx.1).1.le]
      exact mul_le_of_le_one_right (hr _ hx.1).1.le (mem_closedBall_zero_iff.1 hx.2))
      fun h => hG.2.1 _ ((T'.coords_eq_zero_iff 0).1 h)
  obtain ⟨S, hS, hSx⟩ := exists_spinor fo hfo hfo0
  obtain ⟨S', hS', hSx'⟩ := exists_spinor fi hfi hfi0
  have heq : ∀ t ∈ Icc (0 : ℝ) 1, ∀ θ, fi (t, rim θ) = fo (t, rim θ) := fun t ht θ =>
    (deepReading_rim hφ hT' (hr t ht).1 θ).symm
  obtain ⟨k, hk⟩ := exists_winds_spinorFactor hS hS' hSx hSx'
    (fun t ht θ => hfo0 _ ⟨ht, rim_mem θ⟩) heq
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  -- the radius one
  obtain ⟨b, b', hb, hb', hbx, hbx', hw⟩ := hd
  have r0 : r 0 = 1 := by simp [r]
  have eo : ∀ ζ, fo (0, ζ) = outerReading φ G 1 ζ := fun ζ => by
    show deepOuter φ G (r 0) ζ = _
    rw [r0, deepOuter, deepPoint_one, outerReading, show outerScale 1 = 1 by norm_num [outerScale],
      Complex.ofReal_one, one_mul]
    rfl
  have ei : ∀ ζ, fi (0, ζ) = innerReading T' G 1 ζ := fun ζ => by
    show deepInner T' G (r 0) ζ = _
    rw [r0, deepInner, deepFrame_one, innerReading]
  have hS0 : ContinuousOn (fun ζ => S (0, ζ)) (closedBall 0 1) :=
    hS.comp (Continuous.continuousOn (by fun_prop)) fun ζ hζ => ⟨hzero, hζ⟩
  have hS0' : ContinuousOn (fun ζ => S' (0, ζ)) (closedBall 0 1) :=
    hS'.comp (Continuous.continuousOn (by fun_prop)) fun ζ hζ => ⟨hzero, hζ⟩
  have hd0 : Winds (fun θ => spinorFactor (S (0, rim θ)) (S' (0, rim θ))) d :=
    winds_spinorFactor_change (f := outerReading φ G 1) (f' := innerReading T' G 1)
      (a := b) (a' := b') (b := fun ζ => S (0, ζ)) (b' := fun ζ => S' (0, ζ))
      (fun ζ _ => outerReading_ne_zero (G := G) (ρ := 1) hφ (hG.2.1 _))
      (fun ζ _ => innerReading_ne_zero hG.2.1 1 ζ) hb hb' hS0 hS0' hbx hbx'
      (fun ζ hζ => by rw [← eo]; exact hSx (0, ζ) ⟨hzero, hζ⟩)
      (fun ζ hζ => by rw [← ei]; exact hSx' (0, ζ) ⟨hzero, hζ⟩)
      (fun θ => (outerReading_rim hφ hT' le_rfl θ).symm) hw
  obtain rfl : k = d := (hk 0 hzero).unique hd0
  -- the radius `δ`
  have r1 : r 1 = δ := by simp [r]
  have hS1 : ContinuousOn (fun ζ => S (1, ζ)) (closedBall 0 1) :=
    hS.comp (Continuous.continuousOn (by fun_prop)) fun ζ hζ => ⟨hone, hζ⟩
  have hS1' : ContinuousOn (fun ζ => S' (1, ζ)) (closedBall 0 1) :=
    hS'.comp (Continuous.continuousOn (by fun_prop)) fun ζ hζ => ⟨hone, hζ⟩
  exact winds_spinorFactor_change (f := fun ζ => fo (1, ζ)) (f' := fun ζ => fi (1, ζ))
    (a := fun ζ => S (1, ζ)) (a' := fun ζ => S' (1, ζ)) (b := a) (b' := a')
    (fun ζ hζ => hfo0 (1, ζ) ⟨hone, hζ⟩)
    (fun ζ hζ => hfi0 (1, ζ) ⟨hone, hζ⟩) hS1 hS1' ha ha'
    (fun ζ hζ => hSx (1, ζ) ⟨hone, hζ⟩) (fun ζ hζ => hSx' (1, ζ) ⟨hone, hζ⟩)
    (fun ζ hζ => by rw [show fo (1, ζ) = deepOuter φ G (r 1) ζ from rfl, r1]; exact hax ζ hζ)
    (fun ζ hζ => by rw [show fi (1, ζ) = deepInner T' G (r 1) ζ from rfl, r1]; exact hax' ζ hζ)
    (fun θ => heq 1 hone θ) (hk 1 hone)

end FurtherTheory.ChargeChern
