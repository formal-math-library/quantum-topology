/-
The zero surgery on the knot of a winding frame.
-/
import Canon.Lemmas.FloerAnalysis.Diag.AdmissiblePullback
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.ClosestGenerator
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.UpperParameters
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.ZeroAdmissible
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.ZeroDiagram
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.ZeroPeriodic
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.ZeroTorsion

/-!
# The zero surgery on the knot of a winding frame

A marked diagram whose circles are those of a winding frame has an admissible diagram of the zero
surgery on its knot, in which every generator has a closest one.

## Main results

* `FurtherNotions.KnotFloer.exists_isZeroSurgeryTriple`: the circles.
* `FurtherNotions.KnotFloer.exists_isZeroSurgery_of_frame`: the diagram.
-/

open scoped Manifold ContDiff Topology
open Set Function HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Surgery

noncomputable section

namespace FurtherNotions.KnotFloer

/-- **The circles of the zero surgery** on a winding frame. -/
theorem exists_isZeroSurgeryTriple {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} (F : WindingFrame S d) :
    ∃ P : S → ℤ,
      IsZeroSurgeryTriple F.lower F.core F.zeroFamily F.wPoint F.zPoint F.μ F.μ P := by
  obtain ⟨P, hP, hj⟩ := F.exists_periodicDomain_zeroFamily
  have ht : |(-(1 / 4) : ℝ)| ≤ 1 / 4 := by norm_num [abs_of_pos]
  have hoff := F.notMem_zeroTriple ht (by norm_num)
  rw [offTriple, WindingFrame.circleSet_zeroFamily, union_right_comm] at hoff
  obtain ⟨he, hs⟩ := F.crossingSign_zeroFamily
  refine ⟨P, ⟨F.isTwoHandleTriple_zeroFamily ht (by norm_num),
    F.isTwoHandleTriple_zeroFamily (by norm_num [abs_of_pos]) (by norm_num)⟩, ?_,
    ⟨_, 1, Circle.exp F.s₀, he, F.range_core_inter_zeroFamily, F.core_notMem_zeroTriple, ?_⟩, hP,
    hj⟩
  · have e : range ∘ F.zeroFamily = range ∘ F.wound loopShift := funext F.range_zeroFamily
    rw [e]
    exact fun θ hθ γ μ n hμ hn => F.isWoundProfile_loopShift.eq_two_mul_of_core_wound
      ⟨_, ht.trans_lt (by norm_num), rfl⟩ hoff hθ hμ hn
  · filter_upwards [F.eventually_sidePoint_core] with r hr
    rw [hs]
    have h : ∀ x : ℝ, besideCurve (F.core F.μ) (Circle.exp F.s₀) x =
        FloerAnalysis.sidePoint (F.core F.μ) F.s₀ x := fun x => rfl
    rw [h, h]
    simpa using hr.symm

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y}

/-- **The zero surgery on the knot of a winding frame** has an admissible diagram.  The upper
circles of the marked diagram are those of the frame as sets. -/
theorem exists_isZeroSurgery_of_frame (D : AnalyticDiagram o)
    (F : WindingFrame D.Surface (D.genus + 1 - 1)) (hl : F.lower = D.lower)
    (hu : ∀ i, range (F.core i) = range (D.upper i)) (hw : F.wPoint = D.basepoint)
    (hA : D.IsAdmissible) :
    ∃ (Y₀ : Type) (_ : TopologicalSpace Y₀) (_ : T2Space Y₀) (_ : CompactSpace Y₀)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₀) (_ : IsManifold (𝓡 3) ∞ Y₀)
      (o₀ : Manifold.Orientation (𝓡 3) Y₀) (c : Fin (D.genus + 1 - 1) → Circle → D.Surface)
      (D₀ : AnalyticDiagram o₀) (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D₀.Surface) (P : Y₀ → ℤ),
      D₀.IsAdmissible ∧ IsZeroSurgery D F.zPoint c D₀ e P := by
  obtain ⟨P, hP⟩ := exists_isZeroSurgeryTriple F
  have hP' := hP.of_range_eq (fun i => PointedDiagram.isSmoothEmbedding_lift
    D.isDiagram.complexStructure (fun _ => rfl) (D.isDiagram.upper_isSmoothEmbedding i))
    fun i => (hu i).symm
  have hf : range ∘ F.core = range ∘ D.upper := funext hu
  have hT := hP.isTwoHandleTriple.1
  have hι := D.isDiagram.complexStructure
  have ha : IsAdmissibleDiagram univ F.lower F.zeroFamily {F.wPoint} :=
    F.isAdmissibleDiagram_zeroFamily (by
      have hs : circleSet F.core = circleSet D.upper := iUnion_congr hu
      rw [IsAdmissibleDiagram, hl, hs, hw]
      refine Diag.isAdmissibleDiagram_of_image hι.isEmbedding ?_
      rwa [image_univ, hι.range_eq, image_singleton])
  have hcl : ∀ x ∈ torus (range ∘ F.lower) ∩ torus (range ∘ F.core),
      ∃ v ∈ torus (range ∘ F.lower) ∩ torus (range ∘ F.zeroFamily),
        IsClosest F.lower F.core F.zeroFamily F.wPoint F.zPoint x v :=
    fun x hx => exists_isClosest_zeroFamily F hT hx
  unfold IsClosest at hcl
  rw [hl, hw] at hP' hT ha
  rw [hl, hf, hw] at hcl
  obtain ⟨⟨-, -, -, hz, -, hlz, -, -⟩, -⟩ := hT
  obtain ⟨Y₀, _, _, _, _, _, _, o₀, D₀, e, h1, h2, h3⟩ :=
    exists_admissible_sameLowerHalf D hz hlz ha
  have hinj : Injective fun p => D₀.inclusion (e p) :=
    D₀.isDiagram.complexStructure.isEmbedding.injective.comp e.injective
  refine ⟨Y₀, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, o₀,
    F.zeroFamily, D₀, e, extend (fun p => D₀.inclusion (e p)) P 0, h3, h1, h2, ⟨F.μ, F.μ, ?_⟩,
    fun x => hcl x.1 x.2⟩
  simpa only [hinj.extend_apply] using hP'

end FurtherNotions.KnotFloer

end
