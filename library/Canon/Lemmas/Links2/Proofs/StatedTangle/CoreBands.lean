/-
Bands run along their core lines.
-/
import Canon.Lemmas.Links2.Proofs.StatedTangle.FromBands
import Canon.Lemmas.QuantumTrace.Unique.ArcPeel
import Canon.Lemmas.Skein.DiagramClass.HeightChange

/-!
# Bands represent their framed core lines

The core lines of the bands of a boundary tangle, framed by the velocity across the bands, have the
properties of a tangle when the bands enter the surface transversally.  Moved to heights between `0`
and `1` they are a stated tangle, and up to isotopy the bands run along it.

## Main results

* `Published2.Links.StatedTangle.represents_core`: the bands represent their framed core lines.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein Skein Skein.MarkedBridge Skein.KRel
open scoped Manifold ContDiff Topology

namespace Published2.Links.StatedTangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {n m : ℕ}

/-- The differential of a band with ends after the change of height. -/
theorem mfderivWithin_squashMap_comp {g : ℝ × ℝ → F × ℝ} {p : ℝ × ℝ} (hp : p ∈ bandRect)
    (hg : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) thickeningModel g bandRect p) (v : ℝ × ℝ) :
    (mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (fun q => squashMap (g q)) bandRect p v : Vec3) =
      squashLinear (g p).2 (mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel g bandRect p v) :=
  DFunLike.congr_fun (((hasMFDerivAt_squashMap (g p)).comp_hasMFDerivWithinAt p
    hg.hasMFDerivWithinAt).mfderivWithin (Skein.uniqueMDiffOn_bandRect p hp)) v

/-- The differential of a closed band after the change of height. -/
theorem mfderiv_squashMap_comp {g : ℝ × ℝ → F × ℝ} {p : ℝ × ℝ}
    (hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) thickeningModel g p) (v : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel (fun q => squashMap (g q)) p v : Vec3) =
      squashLinear (g p).2 (mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel g p v) :=
  DFunLike.congr_fun ((hasMFDerivAt_squashMap (g p)).comp p hg.hasMFDerivAt).mfderiv v

/-- A framing by a positive multiple of the direction across a band follows the band. -/
theorem follows_of_smul {p : FramedPoint F} {z : F × ℝ} {u v : Vec3} {k : ℝ} (hk : 0 < k)
    (h : p.proj = z) (hv : p.vector = k • v) (hi : LinearIndependent ℝ ![u, v]) :
    Follows p z u v := by
  refine ⟨h, fun x y e => ?_⟩
  have hy := (LinearIndependent.pair_iff.1 hi x (y - k) (by
    rw [sub_smul, ← add_sub_assoc, ← e, hv, sub_self])).2
  linarith

variable [IsManifold (𝓡∂ 2) ∞ F]

/-- **The bands of a tangle run along their framed core lines**, up to a change of height. -/
theorem represents_core {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a)
    (ht : IsTallTangle (fun i => loopCurve (c i)) fun j => arcCurve (a j))
    (σ : Fin m → Bool → ℤˣ) {T : StatedSurfaceTangle (𝓡∂ 2) F}
    (hT : T.1 = (bandSystemSet c a, bandEnds a σ)) : Represents (lower ht σ) T := by
  have hd : ∀ t, 0 < deriv Real.sigmoid t := fun t => by
    rw [(Real.hasDerivAt_sigmoid t).deriv]
    exact squashSpeed_pos t
  have hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) (fun i x => squashMap (c i x))
      fun j x => squashMap (a j x) :=
    h.comp_heightChange (f := fun p => Real.sigmoid p.2)
      ((contDiff_sigmoid.of_le le_top).contMDiff.comp contMDiff_snd) (fun _ t => hd t)
      fun p hp q hq hpb hqb hpq e => h.2.2.2 p hp q hq
        (TangleStack.mem_boundary_prod_real_iff.2 hpb)
        (TangleStack.mem_boundary_prod_real_iff.2 hqb) hpq (Real.sigmoid_injective e)
  have hl : ∀ (i : Fin n) (t : ℝ), Follows (squashPoint (loopCurve (c i) t))
      (squashMap (c i (t, 0))) (loopVel (fun x => squashMap (c i x)) (t, 0))
      (loopAcross (fun x => squashMap (c i x)) (t, 0)) := fun i t => by
    have hc := (h.1.1.1 i).mdifferentiable (by simp) (t, 0)
    refine follows_of_smul one_pos rfl
      ((mfderiv_squashMap_comp hc (0, 1)).symm.trans (one_smul ℝ _).symm) ?_
    rw [loopVel, loopAcross, mfderiv_squashMap_comp hc, mfderiv_squashMap_comp hc]
    refine (linearIndependent_squashLinear_iff _ _ _).2 ?_
    show LinearIndependent ℝ ![loopVel (c i) (t, 0), loopAcross (c i) (t, 0)]
    exact curveVelocity_core (h.1.1.1 i) t ▸ ht.isMarkedCurves.loops.independent i t
  have ha : ∀ (j : Fin m), ∀ t ∈ Icc (0 : ℝ) 1, Follows (squashPoint (arcCurve (a j) t))
      (squashMap (a j (t, 0))) (bandVel (fun x => squashMap (a j x)) (t, 0))
      (bandAcross (fun x => squashMap (a j x)) (t, 0)) := fun j t ht' => by
    have hb : ((t, 0) : ℝ × ℝ) ∈ bandRect := ⟨ht', by norm_num, zero_le_one⟩
    have hc := (h.1.2.1 j).mdifferentiableOn (by simp) _ hb
    refine follows_of_smul one_pos rfl
      ((mfderivWithin_squashMap_comp hb hc (0, 1)).symm.trans (one_smul ℝ _).symm) ?_
    rw [bandVel, bandAcross, mfderivWithin_squashMap_comp hb hc, mfderivWithin_squashMap_comp hb hc]
    refine (linearIndependent_squashLinear_iff _ _ _).2 ?_
    show LinearIndependent ℝ ![bandVel (a j) (t, 0), bandAcross (a j) (t, 0)]
    exact arcVelocity_core (h.1.2.1 j) ht' ▸ ht.isMarkedCurves.independent j t ht'
  refine ⟨_, StatedTangle.ofParam hp σ, Relation.EqvGen.refl _, ⟨_, _, hp, rfl, hl, ha⟩,
    (StatedTangle.isotopicB_of_heightChange (h := Real.sigmoid) (contDiff_sigmoid.of_le le_top) hd
      ?_).symm⟩
  rw [hT]
  exact Prod.ext (TangleStack.bandSystemSet_comp squashMap c a)
    (funext fun l => TangleStack.bandEnds_comp squashMap a σ l)

end Published2.Links.StatedTangle
