import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Cancel.Proofs.Trace.Attached
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Cancel.Proofs.Trace.Flow
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Cancel.Proofs.Trace.Framing
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Cancel.Proofs.Trace.Strict
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Square.TubeFraming
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.CobordismMaps.TraceSphere

/-!
# Definite traces of twisted tubes

In a rational homology sphere the tube twisted `n` times, for `n` small enough, has positive
rational framing.  So its surgery is a rational homology sphere and its trace, with the height and
the lines, is negative definite and is the trace of the framed circle of the tube of radius
`√3 / 4`.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace.exists_definite_trace`: the traces.
-/

open scoped Manifold ContDiff ComplexConjugate

open Set Metric Manifold3 AlgebraicTopology

open FurtherProofs.DInvariant.FloerAnalysis (planeIso)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace

open _root_.FloerTheory.NegativeDefinite.Trace

variable {N : BordismB.ClosedOrientedManifold 3} {K : Knot.Link (𝓡 3) N.carrier 1}

/-- A tube scaled by a positive number keeps the orientation. -/
theorem preservesOrientation_scale {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {m : ℕ}
    {J : Knot.Link (𝓡 3) M m} {U : Knot.Tube J} {o : Manifold.Orientation (𝓡 3) M}
    (hT : U.PreservesOrientation o) {r : ℝ} (hr : 0 < r) :
    (U.scale r hr.ne').PreservesOrientation o := by
  let D : (ℝ × ℂ) →L[ℝ] ℝ × ℂ :=
    (ContinuousLinearMap.fst ℝ ℝ ℂ).prod (r • ContinuousLinearMap.snd ℝ ℝ ℂ)
  have hD : (fun q : ℝ × ℂ => (q.1, (r : ℂ) * q.2)) = D :=
    funext fun q => Prod.ext rfl Complex.real_smul.symm
  intro i x
  have hd : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex) (⇑D) x := by
    refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
    rw [D.fderiv]
    change 0 < LinearMap.det
      ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap (r • (LinearMap.id : ℂ →ₗ[ℝ] ℂ)))
    simp [LinearMap.det_prodMap, pow_pos hr]
  rw [← hD] at hd
  exact Manifold.Orientation.PreservesAt.comp (g := U i)
    (f := fun q : ℝ × ℂ => (q.1, (r : ℂ) * q.2)) (hT i _) hd
    ((U.contMDiff_self i).mdifferentiableAt (by simp))
    (by rw [hD]; exact D.differentiableAt.mdifferentiableAt)

/-- The framed circle of the tube of the attaching radius. -/
theorem exists_attachingSphere (hN : IsRationalHomologySphere (𝓡 3) N.carrier) (T : Knot.Tube K)
    (hT : T.PreservesOrientation N.orientation) :
    ∃ S : Manifold.FramedSphere.Embedding N.orientation 1 2,
      (∀ (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
        (v : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (t : ℝ),
        u.1 0 = Real.cos t → u.1 1 = Real.sin t →
          S.toFun (u, v) =
            T.scale squareRadius squareRadius_pos.ne' 0 (t, ⟨v.1 0, -(v.1 1)⟩)) ∧
      ∀ p, S.toFun p = attachPointOf T p.1 p.2 := by
  have := hN.2.2.2.2.1
  let X : FloerAnalysis.BasedThreeManifold :=
    { carrier := N.carrier
      orientation := N.orientation
      basepoint := K 0 0 }
  have hT' : (T.scale squareRadius squareRadius_pos.ne').PreservesOrientation X.orientation :=
    preservesOrientation_scale hT squareRadius_pos
  let S : Manifold.FramedSphere.Embedding N.orientation 1 2 :=
    FloerAnalysis.traceSphere (X := X) (T.scale squareRadius squareRadius_pos.ne') hT'
  have hS : ∀ u v t, u.1 0 = Real.cos t → u.1 1 = Real.sin t → S.toFun (u, v) =
      T.scale squareRadius squareRadius_pos.ne' 0 (t, ⟨v.1 0, -(v.1 1)⟩) := fun u v _ h0 h1 =>
    FloerAnalysis.traceSphere_apply_of_cos_sin (X := X) _ hT' u v h0 h1
  refine ⟨S, hS, ?_⟩
  rintro ⟨u, v⟩
  obtain ⟨θ, rfl⟩ := Manifold.exists_anglePoint_eq u
  have h0 : (Manifold.anglePoint θ).1 0 = Real.cos (θ 0) := by simp [Manifold.anglePoint]
  have h1 : (Manifold.anglePoint θ).1 1 = Real.sin (θ 0) := by simp [Manifold.anglePoint]
  have hu : Canon.circleDir (planeIso (Manifold.anglePoint θ).1) = Circle.exp (θ 0) :=
    Circle.ext (by
      rw [Canon.circleDir_coe (by rw [FloerAnalysis.planeIso_eq_exp h0 h1]
                                  exact Complex.exp_ne_zero _),
        FloerAnalysis.planeIso_eq_exp h0 h1, Complex.norm_exp_ofReal_mul_I, Circle.coe_exp]
      simp)
  rw [hS _ v (θ 0) h0 h1, attachPointOf, hu, Knot.Tube.circleTube_exp, Knot.Tube.scale_apply]
  refine congrArg (fun z => T 0 (θ 0, (squareRadius : ℂ) * z)) ?_
  rw [FloerAnalysis.planeIso_apply]
  apply Complex.ext <;> simp

/-- **Small twists have negative definite traces.** -/
theorem exists_definite_trace (hN : IsRationalHomologySphere (𝓡 3) N.carrier) (T : Knot.Tube K)
    (hT : T.PreservesOrientation N.orientation) :
    ∃ B : ℤ, ∀ n < B,
      ∃ (N' : BordismB.ClosedOrientedManifold 3) (ψ : N.carrier → N'.carrier) (V : BordismB N N')
        (F : BordismB.AdaptedMorseFunction V) (δ : ℝ) (Z : V.carrier → EuclideanSpace ℝ (Fin 4))
        (L : ℝ × N.carrier → V.carrier) (e : ℂ × ℂ → V.carrier) (r : ℝ),
        IsOrientedDehnSurgery N.orientation (twist T n) (fun _ => 0) (fun _ => 1) N'.orientation ∧
        IsTraceFlow ((twist T n).circleTube 0) ψ V F δ Z L e r ∧
        IsRationalHomologySphere (𝓡 3) N'.carrier ∧
        FloerAnalysis.IsNegativeDefinite V.orientation ∧
        ∃ (S : Manifold.FramedSphere.Embedding N.orientation 1 2)
          (c : N.carrier × unitInterval → V.carrier)
          (h : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → V.carrier),
          (∀ (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
            (v : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (t : ℝ),
            u.1 0 = Real.cos t → u.1 1 = Real.sin t → S.toFun (u, v) =
              (twist T n).scale squareRadius squareRadius_pos.ne' 0 (t, ⟨v.1 0, -(v.1 1)⟩)) ∧
          S.IsTraceWith N'.orientation V.orientation (Sum.elim V.inEnd V.outEnd) c h := by
  obtain ⟨a, ha⟩ := exists_twistFraming hN hT
  refine ⟨⌊a⌋, fun n hn => ?_⟩
  have hpos : 0 < a - n := sub_pos.2 (lt_of_lt_of_le (Int.cast_lt.2 hn) (Int.floor_le a))
  have : Nonempty N.carrier := ⟨K 0 0⟩
  have hTn := preservesOrientation_twist hT n
  obtain ⟨N', hN'⟩ := Manifold3.exists_closed_isOrientedDehnSurgery N (twist T n) hTn
    (p := fun _ => 0) (q := fun _ => 1) fun _ => isCoprime_one_right
  have hQ : IsRationalHomologySphere (𝓡 3) N'.carrier :=
    isRationalHomologySphere_of_twist hN hT (ha n 1 one_pos) hpos.ne' hN'
  obtain ⟨σ, ψ, g⟩ := Manifold3.isFramedSurgery_of_isOrientedDehnSurgery (twist T n) hN'
  rw [show (twist T n).circleTube = fun _ : Fin 1 => (twist T n).circleTube 0 from
    funext fun i => by rw [Subsingleton.elim i 0]] at g
  obtain ⟨V, ι, δ, F, Z, L, e, r, hV, hflow⟩ := exists_isTraceFlow g
  obtain ⟨S, hTS, hS⟩ := exists_attachingSphere hN (twist T n) hTn
  obtain ⟨c, h, hW⟩ := exists_isTraceWith g hV hS
  exact ⟨N', ψ, V, F, δ, Z, L, e, r, hN', hflow, hQ,
    isNegativeDefinite_of_framing_pos hW hN hQ hpos fun _ hc =>
      TraceSquare.apply_longitude_eq_of_tube hTS (fun _ hg _ l m =>
        apply_longitude_eq_of_twist (ha n squareRadius squareRadius_pos) squareRadius_pos.ne' hg
          l m) hc,
    S, c, h, hTS, hW⟩

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace

end
