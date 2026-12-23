/-
The turn of the local group of a bifold in a gauge of a flat connection.
-/
import Canon.Lemmas.GaugeAnalysis.ConvexCharts
import Canon.Lemmas.GaugeAnalysis.Irreducible.Frames
import Canon.Lemmas.GaugeAnalysis.WebAtlas.Signs

/-!
# The turn of the local group

In a chart of a bifold of dimension three let `g` be a gauge of a flat connection near a point with
a stabiliser of order two.  The generator of the stabiliser turns the fibre by conjugation with a
unit quaternion, which is constant up to sign in the gauge.  Its square is `-1`: else the bundle
would extend over the singular point by the identity.

## Main result

* `GaugeAnalysis.isotropy_mul_self`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Metric InstantonWeb InstantonWeb.FlatModel
open FarTopology.Excision.ParallelFrame

noncomputable section

namespace GaugeAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M}
  {A : BifoldAtlas 3 I M S} {P : BifoldBundle A} {B : FrameOneForm A}

/-- **The local group turns the fibre** by a half turn. -/
theorem isotropy_mul_self (hB : P.IsConnection B) {i : A.Index} {D : Set (Coord 3)}
    {g : Coord 3 → ℍ[ℝ]} (hD : IsOpen D) (hDi : D ⊆ A.domain i) (hg : IsFlatGauge B i D g)
    {s : Fin 3 → ℤˣ} (hs : s ∈ signGroup (A.axes i)) (hs1 : s ≠ 1) (hsD : MapsTo (signAct s) D D)
    (hconn : IsPreconnected {y ∈ D | IsFree (A.axes i) y}) {x : Coord 3} (hx : x ∈ D)
    (hsx : signAct s x = x)
    (hx2 : ∀ s' ∈ signGroup (A.axes i), signAct s' x = x → s' = 1 ∨ s' = s) {y : Coord 3}
    (hy : y ∈ D) (hf : IsFree (A.axes i) y) {q : ℍ[ℝ]}
    (hq : LiftsRotation q (P.transition i i y (signAct s y))) :
    g (signAct s y) * q * star (g y) * (g (signAct s y) * q * star (g y)) = -1 := by
  set V : Set (Coord 3) := {y ∈ D | IsFree (A.axes i) y} with hV
  have hVo : IsOpen V := hD.inter (isOpen_setOf_isFree _)
  have hss (z : Coord 3) : signAct s (signAct s z) = z := WebAtlas.signAct_self s z
  have hVs {z : Coord 3} (hz : z ∈ V) : signAct s z ∈ V :=
    ⟨hsD hz.1, (WebAtlas.isFree_signAct s).2 hz.2⟩
  have hreg {z : Coord 3} (hz : z ∈ V) : A.IsRegularPoint i z := ⟨hDi hz.1, hz.2⟩
  have hch {z : Coord 3} (hz : z ∈ V) : A.chart i z = A.chart i (signAct s z) :=
    (A.chart_eq_iff i z (hDi hz.1) _ (hDi (hsD hz.1))).2 ⟨s, hs, rfl⟩
  -- quaternions over the changes of frames
  choose! Q hQ using fun z (hz : z ∈ V) =>
    exists_lifts (P.isRotation i i z _ (hreg hz) (hreg (hVs hz)) (hch hz))
  set J : Coord 3 → ℍ[ℝ] := fun z => g (signAct s z) * Q z * star (g z) with hJ
  have hg1 {z : Coord 3} (hz : z ∈ V) := unit_mul_star (hg z hz.1).1
  have hJn {z : Coord 3} (hz : z ∈ V) : ‖J z‖ = 1 := by
    rw [hJ, norm_mul, norm_mul, norm_star, (hg z hz.1).1, (hg _ (hsD hz.1)).1, (hQ z hz).1, one_mul,
      one_mul]
  have hJc {z z' : Coord 3} (hz : z ∈ V) (hz' : z' ∈ V) : J z = J z' ∨ J z = -J z' :=
    eq_or_neg_of_conj_eq (hJn hz) (hJn hz') fun w =>
      conj_change_const hB (isLift_signAct i hs) hg hg hVo hconn
        (fun t ht => ⟨hDi ht.1, ht.1, hsD ht.1, ht.2⟩) hQ hz hz' w
  have hyV : y ∈ V := ⟨hy, hf⟩
  -- the turn is an involution up to sign
  have h1 : J (signAct s y) * J y = 1 ∨ J (signAct s y) * J y = -1 := by
    have h2 := lifts_mul (hss y ▸ hQ _ (hVs hyV)) (hQ y hyV)
    rw [P.transition_comp i i i y _ y (hreg hyV) (hreg (hVs hyV)) (hreg hyV) (hch hyV)
      (hch hyV).symm, P.transition_self i y (hreg hyV)] at h2
    have h3 : J (signAct s y) * J y = g y * (Q (signAct s y) * Q y) * star (g y) := by
      simp only [hJ, hss, mul_assoc]
      rw [← mul_assoc (star (g (signAct s y))), (hg1 (hVs hyV)).2, one_mul]
    rw [h3]
    rcases eq_or_neg_of_conj_eq h2.1 norm_one fun v => (h2.2 v).symm.trans (liftsRotation_one.2 v)
      with e | e <;> simp [e, (hg1 hyV).1]
  have h2 : g (signAct s y) * q * star (g y) = J y ∨ g (signAct s y) * q * star (g y) = -J y := by
    rcases eq_or_neg_of_conj_eq hq.1 (hQ y hyV).1 fun v => (hq.2 v).symm.trans ((hQ y hyV).2 v)
      with e | e <;> simp [e, hJ]
  have h3 : g (signAct s y) * q * star (g y) * (g (signAct s y) * q * star (g y)) = J y * J y := by
    rcases h2 with e | e <;> rw [e]
    exact neg_mul_neg _ _
  rw [h3]
  by_contra h4
  have h5 : J y * J y = 1 := by
    rcases hJc (hVs hyV) hyV with e | e <;> rw [e] at h1
    · exact h1.resolve_right h4
    · rw [neg_mul, neg_inj, neg_eq_iff_eq_neg] at h1
      exact h1.resolve_left h4
  -- else it extends by the identity to the singular point
  refine P.nontrivial_action i x (hDi hx) s hs hs1 hsx hx2 D
    (fun z => conjTurn (star (g (signAct s z)) * g z)) hD hx ?_ (fun z hz hzr => ?_) ?_
  · refine ConvexCharts.continuous_conjTurn.comp_continuousOn (.mul (.star ?_) ?_)
    · exact ContinuousOn.comp (fun z hz => (hg z hz).2.continuousAt.continuousWithinAt)
        (continuous_signAct s).continuousOn hsD
    · exact fun z hz => (hg z hz).2.continuousAt.continuousWithinAt
  · have hzV : z ∈ V := ⟨hz, hzr.2⟩
    have h6 : J z = 1 ∨ J z = -1 := by
      rcases hJc hzV hyV with e | e <;> rcases mul_self_eq_one_iff.1 h5 with e' | e' <;>
        simp [e, e']
    have h7 : Q z = star (g (signAct s z)) * J z * g z := by
      simp only [hJ, mul_assoc, (hg1 hzV).2, mul_one]
      rw [← mul_assoc, (hg1 (hVs hzV)).2, one_mul]
    refine ContinuousLinearMap.ext fun v => imQuaternion_injective ?_
    rw [(liftsRotation_conjTurn _).2, (hQ z hzV).2, h7]
    · rcases h6 with e | e <;> simp [e]
    · rw [norm_mul, norm_star, (hg z hz).1, (hg _ (hsD hz)).1, one_mul]
  · refine ContinuousLinearMap.ext fun v => imQuaternion_injective ?_
    simp only [hsx]
    rw [(unit_mul_star (hg x hx).1).2, (liftsRotation_conjTurn norm_one).2, liftsRotation_one.2]

end GaugeAnalysis
