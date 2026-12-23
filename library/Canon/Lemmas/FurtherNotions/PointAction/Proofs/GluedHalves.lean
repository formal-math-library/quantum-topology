/-
Framed links of the cylinder beside the strands.
-/
import Canon.Lemmas.Bordism.CylinderStacking
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.FurtherNotions.ColouredCylinder.LinkLift
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.ThroughStrands

/-!
# Framed links of the cylinder beside the strands

* `FurtherNotions.PointAction.exists_offSqueeze_eq`: a framed link of the cylinder which does not meet
  the intervals of banded points comes from the thickened surface without these intervals.
-/

open BordismB Function Manifold Set WRT
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.PointAction

open QuantumAction (cylinder)

variable {S : ExtendedSurface} {P : BandedPoints S}

/-- The thickened surface without the intervals of banded points fills the interior of the cylinder
beside these intervals. -/
theorem exists_offSqueeze {w : (BordismB.cylinder S.surface).carrier}
    (hw : ((cylinderDiffeomorph S.surface w).1 : ℝ) ∈ Ioo (0 : ℝ) 1)
    (hwP : (cylinderDiffeomorph S.surface w).2 ∉ intervalSet P) : ∃ q, offSqueeze P q = w := by
  obtain ⟨t, ht⟩ : _ ∈ range Real.sigmoid := Real.range_sigmoid ▸ hw
  refine ⟨(⟨_, fun h => hwP ((isClosed_intervalSet P).closure_subset h)⟩, t),
    (cylinderDiffeomorph S.surface).symm_apply_eq.2 (Prod.ext ?_ rfl)⟩
  exact (congrArg _ ht).trans (projIcc_val zero_le_one _)

/-- **A framed link of the cylinder which does not meet the intervals of banded points** comes from
the thickened surface without these intervals. -/
theorem exists_offSqueeze_eq {Y : Set (cylinder S).toBordismB.carrier}
    (hY : IsThrough (BandedPoints.empty S) (BandedPoints.empty S) (cylinder S).toBordismB Y)
    (hYP : ∀ w ∈ Y, (cylinderDiffeomorph S.surface w).2 ∉ intervalSet P) :
    ∃ y : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (QuantumRep.punctured (intervalSet P) × ℝ),
      offSqueeze P '' (y : Set _) = Y := by
  obtain ⟨L, rfl⟩ :=
    (PointStateSpace.isTangle_empty_outCollar_iff (cylinder S) Y).1 (isThrough_empty_left.1 hY)
  obtain ⟨ε, hε, hi⟩ := hY.exists_inCollar
  obtain ⟨δ, hδ, ho⟩ := hY.exists_outCollar
  have hL : (L : Set (cylinder S).toBordismB.carrier) ⊆ offSqueeze P '' univ := fun w hw => by
    have h0 : 0 < ((cylinderDiffeomorph S.surface w).1 : ℝ) := by
      refine fst_pos_of_notMem_image_cylinderInCollar ?_
      rintro ⟨q, hq, he⟩
      have h1 : (cylinder S).toBordismB.inCollar q = w :=
        (cylinderDiffeomorph S.surface).injective he
      have h2 := (hi q ((hq : halfLineCoord q.1 = 0).trans_lt hε)).1 (h1 ▸ hw)
      rwa [BandedPoints.cableSet_empty] at h2
    have h1 : ((cylinderDiffeomorph S.surface w).1 : ℝ) < 1 := by
      refine fst_lt_one_of_notMem_image_cylinderOutCollar ?_
      rintro ⟨q, hq, he⟩
      have h1 : (cylinder S).toBordismB.outCollar q = w :=
        (cylinderDiffeomorph S.surface).injective he
      have h2 := (ho q ((hq : halfLineCoord q.1 = 0).trans_lt hδ)).1 (h1 ▸ hw)
      rwa [BandedPoints.cableSet_empty] at h2
    exact image_univ ▸ exists_offSqueeze ⟨h0, h1⟩ (hYP w hw)
  obtain ⟨K, -, hK⟩ := ColouredCylinder.exists_image_eq isOpen_univ
    (fun x _ => (preserves_offSqueeze P).isLocalDiffeomorph (contMDiff_offSqueeze P) x)
    (injective_offSqueeze P).injOn L hL
  exact ⟨K, hK⟩

end FurtherNotions.PointAction
