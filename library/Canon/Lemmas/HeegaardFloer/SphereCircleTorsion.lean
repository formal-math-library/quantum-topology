/-
On the product of the sphere and the circle one `Spin^c` structure has torsion first Chern class.
-/
import Canon.HeegaardFloer.TorsionStructure
import Canon.Lemmas.FloerAnalysis.SphereCircle.WavePair
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.ChernExists
import Canon.Lemmas.HeegaardFloer.SphereCircleDegree
import Canon.Lemmas.SeibergWitten.FrameForm
import Canon.Lemmas.SeibergWitten.HalfClassFibre.Criterion
import Canon.Lemmas.SeibergWitten.HalfClassFibre.HandlebodyLift
import Canon.Lemmas.SeibergWitten.HalfClassFibre.TransitionRelation
import Canon.Lemmas.Topology.TorusExponential

/-!
# The torsion structure of `S² × S¹`

A field without zeros on `S² × S¹` lifts to spinors over the two solid tori, and the factor of the
lifts is a map of the torus between them to the circle.  Its winding along the equator is
proportional to the degree of the field with the projection to the circle.  When it is zero, the
factor extends over a solid torus up to homotopy, and the field has the class of the frame.

## Main results

* `HeegaardFloer.SphereCircleModel.mk_eq_frameClass`: fields of degree zero.
* `HeegaardFloer.SphereCircleModel.eq_frameClass_of_hasTorsionChernClass`: torsion structures.
-/

open scoped Manifold ContDiff
open Set Manifold Manifold3.SphereCircle Bruschlinsky SeibergWitten PoleDegree EulerVect

noncomputable section

namespace HeegaardFloer.SphereCircleModel

attribute [local instance] fact_finrank chartedSpace isManifold

/-- The equator over `1`, as a circle of the torus between the solid tori. -/
def torusEquator : C(Circle, ↥(lower ∩ upper)) :=
  ⟨fun u => ⟨equator 1 u, equator_mem 1 u⟩,
    (continuous_equator.comp (Continuous.prodMk_right 1)).subtype_mk _⟩

/-- A class of maps of the torus to the circle that does not wind along the equator extends over
the lower solid torus. -/
theorem mem_range_pullback_of_degree_eq_zero {y : H1 ↥(lower ∩ upper)}
    (h : Bruschlinsky.degree torusEquator y = 0) :
    y ∈ LinearMap.range (pullback
      (ContinuousMap.inclusion (inter_subset_left (s := lower) (t := upper)))) := by
  obtain ⟨c, rfl⟩ := cls_surjective y
  let E : C(Circle × Circle, ↥(lower ∩ upper)) :=
    ⟨fun q => ⟨equator q.2 q.1, equator_mem q.2 q.1⟩,
      (continuous_equator.comp continuous_swap).subtype_mk _⟩
  let A : C(↥(lower ∩ upper), Circle × Circle) :=
    ⟨fun p => (angle p, p.1.2), (continuous_angle_comp continuous_subtype_val fun p => p.2).prodMk
      (continuous_snd.comp continuous_subtype_val)⟩
  obtain ⟨G, hG⟩ := Torus.exists_eq_zpow_mul_zpow_mul_exp (c.comp E)
  rw [show Circle.degree ((c.comp E).comp Torus.loopFst) = 0 from h] at hG
  set n := Circle.degree ((c.comp E).comp Torus.loopSnd)
  let a : C(↥lower, Circle) := ⟨fun p => p.1.2 ^ n,
    (continuous_zpow n).comp (continuous_snd.comp continuous_subtype_val)⟩
  refine ⟨cls a, ?_⟩
  rw [pullback_cls, eq_comm, cls_eq_cls_iff]
  refine ⟨G.comp A, fun p => ?_⟩
  have hp : E (A p) = p := Subtype.ext (FloerAnalysis.SphereCirclePair.equator_angle p.2)
  have h1 := hG (A p)
  rw [ContinuousMap.comp_apply, hp, zpow_zero, one_mul] at h1
  rw [ContinuousMap.div_apply, h1]
  exact mul_div_cancel_left _ _

/-- **The class of a field of degree zero.** -/
theorem mk_eq_frameClass {u : ∀ p : Space, TangentSpace (𝓡 3) p}
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    (hus : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun p => (⟨p, u p⟩ : TangentBundle (𝓡 3) Space)))
    (h : IsTuraevClass.degree orientation isLocalFrameOn_frame (circlePow 1) u = 0) :
    Manifold.VectorFieldClass.mk u hu = frameClass := by
  have sp := Manifold3.isHeegaardSplitting_sphereCircle
  have hlift : ∀ n : Space → ℝ × ℂ, Continuous n → (∀ q, n q ≠ 0) →
      ∀ K ∈ ({lower, upper} : Set (Set Space)), ∃ s : Space → ℂ × ℂ, ContinuousOn s K ∧
        ∀ q ∈ K, IsSpinor (n q) (s q) ∧ s q ≠ 0 := by
    rintro n hn h0 K (rfl | rfl)
    · exact exists_lift_of_homeomorph_handlebody sp.exists_homeomorph_fst.choose hn h0
    · exact exists_lift_of_homeomorph_handlebody sp.exists_homeomorph_snd.choose hn h0
  have hh : Continuous fun p : Space => (p.1 : EuclideanSpace ℝ (Fin 3)) 2 := by fun_prop
  have h₁ : IsClosed lower := isClosed_le hh continuous_const
  have h₂ : IsClosed upper := isClosed_le continuous_const hh
  -- the field and the radial field
  let v : Bool → ∀ p : Space, TangentSpace (𝓡 3) p := fun b => cond b u radialField
  have hv : ∀ b, ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun p => (⟨p, v b p⟩ : TangentBundle (𝓡 3) Space)) ∧ ∀ p, v b p ≠ 0 :=
    Bool.rec ⟨contMDiff_radialField, radialField_ne_zero⟩ ⟨hus, hu.2.1⟩
  choose U₁ U₂ s₁ s₂ c ho₁ ho₂ hH₁ hH₂ hs₁ hs₂ l₁ l₂ hc using fun b =>
    exists_transition (I := 𝓡 3) h₁ h₂ hlift
      (contMDiff_direction isLocalFrameOn_frame (v b) (hv b).1 (hv b).2)
      fun p => dotProduct_direction_self isLocalFrameOn_frame (v b) ((hv b).2 p)
  let m : Bool → ℤ := fun b => Bruschlinsky.degree torusEquator (cls (c b))
  have hm : m true = 0 := by
    have key := sum_zsmul_degree_eq_zero_of_mem orientation isLocalFrameOn_frame (fun _ => rfl)
      (contMDiff_circlePow 1) (fun p => Circle.norm_coe _) Finset.univ
      (fun b => cond b (m false) (-m true)) (fun b => (hv b).1) (fun b => (hv b).2) h₁ h₂
      sp.union_eq_univ (fun b => ⟨ho₁ b, ho₂ b, hH₁ b, hH₂ b⟩) (fun b => ⟨hs₁ b, hs₂ b⟩)
      (fun b => ⟨l₁ b, l₂ b⟩) hc (Submodule.mem_sup_left (mem_range_pullback_of_degree_eq_zero (by
        simp [m, mul_comm])))
    obtain ⟨r, hr, hd⟩ := exists_pos_degree_radialField
    rw [Fintype.sum_bool] at key
    simpa [v, h, hd, hr.ne'] using key
  have hq : ∀ p, IsSpinor (coordPair (direction isLocalFrameOn_frame (frame 0) p)) (1, 0) ∧
      ((1, 0) : ℂ × ℂ) ≠ 0 := fun p => by
    rw [congrFun (direction_frame_eq isLocalFrameOn_frame 0) p]
    have e : coordPair (Pi.single 0 1) = (1, 0) := by simp [coordPair, Complex.ext_iff]
    simp [e, IsSpinor, len]
  refine mk_eq_mk_of_cls_sub_mem isLocalFrameOn_frame hu _ h₁ h₂ sp.union_eq_univ
    (s₁' := fun _ => (1, 0)) (s₂' := fun _ => (1, 0)) (c := c true) (c' := 1)
    (fun p hp => (hs₁ true p (hH₁ true hp)).1.continuousAt.continuousWithinAt)
    (fun p hp => (hs₂ true p (hH₂ true hp)).1.continuousAt.continuousWithinAt)
    continuousOn_const continuousOn_const (fun p hp => l₁ true p (hH₁ true hp))
    (fun p hp => l₂ true p (hH₂ true hp)) (fun p _ => hq p) (fun p _ => hq p) (hc true)
    (fun p => by simp [spinorFactor]) ?_
  rw [cls_one, sub_zero]
  exact Submodule.mem_sup_left (mem_range_pullback_of_degree_eq_zero hm)

/-- **The torsion structure.** -/
theorem eq_frameClass_of_hasTorsionChernClass {s : Manifold.VectorFieldClass (𝓡 3) Space}
    (h : FloerAnalysis.HasTorsionChernClass orientation s) : s = frameClass := by
  obtain ⟨⟨u₀, hu₀⟩, rfl⟩ := Quotient.exists_rep s
  obtain ⟨u, hu, hus, hmk⟩ :=
    FloerAnalysis.SpinAdmissible.exists_contMDiff_field isLocalFrameOn_frame hu₀
  exact hmk.symm.trans (mk_eq_frameClass hu hus (h frame isLocalFrameOn_frame u hu (circlePow 1)
    (fun _ => rfl) hmk hus (contMDiff_circlePow 1) fun p => Circle.norm_coe _))

end HeegaardFloer.SphereCircleModel
