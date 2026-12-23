/-
Surgeries on circle closures along the parallels of a circle.
-/
import Canon.Lemmas.Manifold3.OrientedSurgeryTwist
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.NullParallel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.Pushed
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.Surgered
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.SurgeryBetti

/-!
# Surgeries on circle closures

A circle which links a link of the 3-sphere zero times in all lies in the circle closures of the
link.  Surgery along its parallels turns a circle closure into one of the image of the link.

## Main results

* `FurtherProofs.InstantonKnot.IsCircleClosure.exists_turnedSurgery`: the surgery along the
  parallel that turns `k` times, with its curve and its first Betti number.
-/

open scoped Manifold ContDiff
open Set Knot SeibergWitten.TorsionSide

noncomputable section

namespace FurtherProofs.InstantonKnot

private abbrev S3 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
private abbrev o3 : Manifold.Orientation (𝓡 3) S3 := Manifold.sphereOrientation 3

/-- **Surgery on a circle closure** along a parallel of a circle that links zero times in all. -/
theorem IsCircleClosure.exists_turnedSurgery {n : ℕ} {L : Link (𝓡 3) S3 n} {T : Tube L}
    {A : Marked} {incl : S3 → A.Y} {act : Circle → A.Y → A.Y}
    (h : IsCircleClosure o3 T A incl act) {LS : Link (𝓡 3) S3 (n + 1)} (TS : Tube LS)
    (hTS : TS.PreservesOrientation o3) (hT : ∀ j p, TS j.castSucc p = T j p)
    (hzero : (TS.corePair (Fin.last n)).sphereLinkingNumber 0 1 = 0)
    (hsum : ∑ j : Fin n, LS.sphereLinkingNumber (Fin.last n) j.castSucc = 0)
    {K : Link (𝓡 3) A.Y 1} (TK : Tube K) (hTKo : TK.PreservesOrientation A.orientation)
    (hTK : ∀ p, TK 0 p = incl (TS (Fin.last n) p))
    (hcurve : Disjoint A.curve (solidTorus (TK 0))) (k : ℤ) (core : Prop) :
    ∃ (B : Marked) (f : A.Y → B.Y) (ν : ℝ × ℂ → B.Y), A.IsSurgery B (turnedTube (TK 0) k) f ν ∧
      B.curve = f '' A.curve ∪ {y | core ∧ y ∈ range fun s : ℝ => ν (s, 0)} ∧
      B.betti = A.betti + (if k = 0 then 1 else 0) ∧
      ∀ {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
        [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N} {g : S3 → N} {μ : ℝ × ℂ → N},
        Clasper.IsFramedSurgery o3 (fun _ : Unit => turnedTube (TS (Fin.last n)) k) oN g
          (fun _ => μ) →
        ∀ {L' : Link (𝓡 3) N n} (T' : Tube L'), (∀ j p, T' j p = g (T j p)) →
          ∃ (incl' : N → B.Y) (act' : Circle → B.Y → B.Y), IsCircleClosure oN T' B incl' act' := by
  have : SecondCountableTopology A.Y :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) A.Y
  have hlast : ∀ p, TS (Fin.last n) p ∈ T.exterior := fun p hp => by
    obtain ⟨j, q, -, hq⟩ := mem_iUnion.1 hp
    rw [← hT] at hq
    exact (Fin.castSucc_lt_last j).ne (TS.injective hq).1
  obtain ⟨hpar, hgrad⟩ := h.linkParallel_eq_zero TS hTS hT hzero hsum TK hTK
  have htw : ∀ p, TK.twist (fun _ => k) 0 p = turnedTube (TK 0) k p := fun p => by
    rw [show p = (p.1, p.2) from rfl, Tube.twist_apply, turnedTube, mul_comm]
    push_cast
    rfl
  obtain ⟨B, f, ν, hs, hsurf, hcore, hBcurve, hgenus⟩ := A.exists_isSurgery
    (TK.twist fun _ => k) (fun i => Tube.twist_preserves _ (hTKo i))
    (fun p _ => by
      rw [htw, turnedTube, hTK]
      exact h.surface_incl _ (hlast _))
    hgrad (by
      refine hcurve.mono_right ?_
      rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
      refine ⟨(p.1, p.2 * Complex.exp ((k * p.1 : ℝ) * Complex.I)), ⟨trivial, ?_⟩, (htw p).symm⟩
      rw [mem_closedBall_zero_iff] at hp ⊢
      rwa [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]) core
  rw [show TK.twist (fun _ => k) 0 = turnedTube (TK 0) k from funext htw] at hs
  refine ⟨B, f, ν, hs, hBcurve, finrank_integralH1_of_isFramedSurgery TK hpar k
    hs.isFramedSurgery, fun {N} _ _ _ _ {oN g μ} hg {L'} T' hT' => ?_⟩
  have hturn : turnedTube (TK 0) k = fun q => incl (turnedTube (TS (Fin.last n)) k q) :=
    funext fun q => hTK _
  rw [hturn] at hs
  refine h.exists_surgery hg (fun q _ j p e => ?_) hs (fun y hy => hsurf y ?_) hcore hgenus T' hT'
  · rw [turnedTube, ← hT] at e
    exact (Fin.castSucc_lt_last j).ne' (TS.injective e).1
  · rintro ⟨t, rfl⟩
    refine hy t ?_
    rw [turnedTube, zero_mul, ← hTK, TK.core]

end FurtherProofs.InstantonKnot

end
