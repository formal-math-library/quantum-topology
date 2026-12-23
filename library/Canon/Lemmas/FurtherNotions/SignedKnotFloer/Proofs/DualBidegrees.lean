/-
Lemmas only: interchanging the families of circles keeps the groups of the bidegrees.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.Dual
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.SquareZero
import Canon.Lemmas.FurtherNotions.SignedKnotFloer.Proofs.BidegreeEntries
import Canon.Lemmas.FurtherNotions.SignedKnotFloer.TurnedComplex

/-!
# Interchanged families and the groups of the bidegrees

For the reversed path a system of the interchanged diagram turns into one of the diagram whose
signed counts are the transposed ones up to signs of the sources.  Degrees and levels change their
signs.  Transposing does not keep the homology in each degree, but two complexes with isomorphic
homology in all degrees have transposed complexes with isomorphic homology in all degrees.  So
marked diagrams whose interchanged diagrams have the same groups have the same groups themselves.

## Main results

* `FurtherNotions.SignedKnotFloer.exists_isTurned`: one diagram.
* `FurtherNotions.SignedKnotFloer.hasSameBidegreeGroups_of_dual`: two diagrams.
-/

open Set Function Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.BP FloerAnalysis.Orientation
open FarFloer.Signs
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.SignedKnotFloer

variable {D : PointedDiagram} {z : Finset D.Surface}

/-- **A system turned.**  A system of the interchanged diagram gives one of the diagram into whose
signed counts its own for the reversed path are turned. -/
theorem exists_isTurned (A : AnalyticData D)
    (o : CoherentOrientation {K | (Duality.dualData A).IsPath K}
      (torus (range ∘ (Duality.dual D).lower)) (torus (range ∘ (Duality.dual D).upper))) :
    ∃ (o' : CoherentOrientation {K | A.IsPath K} (torus (range ∘ D.lower))
        (torus (range ∘ D.upper))) (s : (Duality.dual D).Generator → ℤˣ), ∀ J, A.IsPath J →
      IsTurned (Duality.dualGenerator D) s
        (blockedDifferential (D := Duality.dual D) z o (revPath J))
        (blockedDifferential z o' J) := by
  let E := Duality.dual D
  obtain ⟨F, hF⟩ := exists_framedTori E.isCurveFamily_lower E.isCurveFamily_upper E.crosses
    E.contMDiff_lower E.contMDiff_upper
  have h' : MapsTo revPath {K | A.IsPath K} {K | (Duality.dualData A).IsPath K} := fun K hK =>
    isNearlySymmetricPathFor_revPath hK
  have h𝒥 : ∀ K ∈ {K | (Duality.dualData A).IsPath K}, IsTamedPath (torus (range ∘ E.lower))
      (torus (range ∘ E.upper)) K := fun K hK => isTamedPath_of_isPath hK
  obtain ⟨s, hs⟩ := exists_signs_signedCount_turnedOrientation o hF h𝒥 h'
  let o' : CoherentOrientation {K | A.IsPath K} (torus (range ∘ D.lower))
    (torus (range ∘ D.upper)) := turnedOrientation o hF h𝒥 h'
  have key : ∀ J, A.IsPath J → ∀ x y : E.Generator,
      blockedDifferential z o' J (single (Duality.dualGenerator D y) 1)
          (Duality.dualGenerator D x) =
        (s x : ℤ) * blockedDifferential (D := E) z o (revPath J) (single x 1) y ∧
      (blockedDifferential (D := E) z o (revPath J) (single x 1) y ≠ 0 → s y = -s x) :=
    fun J hJ x y => by
    have hrev : revPath (revPath J) = J := revPath_revPath J
    have h := hs (revPath J) (h' hJ) (hrev.symm ▸ hJ) x y (IsBlockedClass E z x y)
      (IsBlockedClass D z (Duality.dualGenerator D y) (Duality.dualGenerator D x))
      fun φ => isBlockedClass_classEquiv_iff (D := E) φ
    rw [hrev] at h
    have hy := blockedDifferential_single_apply (D := E) (z := z) o (revPath J) x y
    exact ⟨(blockedDifferential_single_apply (z := z) o' J _ _).trans
      (h.1.trans (congrArg (_ * ·) hy.symm)), fun hne => h.2 fun h0 => hne (hy.trans h0)⟩
  refine ⟨o', s, fun J hJ => ⟨fun x y => ?_, fun x y => (key J hJ x y).2⟩⟩
  rw [(key J hJ x y).1, ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]

/-- The circles span the winding of every loop in whatever order the families are taken. -/
theorem isSpanned_dual (h : D.IsSpanned) : (Duality.dual D).IsSpanned := by
  have h' := h
  unfold PointedDiagram.IsSpanned at h' ⊢
  rwa [union_comm] at h'

/-- A bigrading of the interchanged diagram, read on the diagram. -/
theorem isBigrading_of_dual {N : (Duality.dual D).Generator → ℤ × ℤ}
    (hN : IsBigrading (Duality.dual D) z N) :
    IsBigrading D z fun x => -N ((Duality.dualGenerator D).symm x) where
  degree x y m h := by
    have h' := hN.degree ((Duality.dualGenerator D).symm y) ((Duality.dualGenerator D).symm x) m
      ((Duality.hasDegreeDifference_dual_iff D _ _ m).2 (by simpa using h))
    simp only [Prod.fst_neg]
    omega
  level := isLevel_of_dual hN.level

/-- The signed count of a rigid diagram is a complex for every bigrading. -/
theorem IsBigrading.isComplex {N : D.Generator → ℤ × ℤ} (hN : IsBigrading D z N)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    {o : CoherentOrientation 𝒥 (torus (range ∘ D.lower)) (torus (range ∘ D.upper))}
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hsq : blockedDifferential z o J ∘ₗ blockedDifferential z o J = 0) :
    IsComplex (blockedDifferential z o J) (fun b => supported ℤ ℤ {x | N x = b}) (1, 0) where
  map_mem := by
    rintro _ b rfl v hv
    have h := apply_mem_supported_of_homogeneous (N' := N) (c := -(1, 0))
      (fun x => by rw [← sub_eq_add_neg]; exact hN.blockedDifferential_single_mem o J x) hv
    rwa [add_neg_cancel_right] at h
  sq _ v _ := LinearMap.congr_fun hsq v

/-- **Interchanged families.**  Rigid diagrams whose interchanged diagrams have the same groups of
the bidegrees have the same groups themselves. -/
theorem hasSameBidegreeGroups_of_dual (P Q : MarkedDiagram) (hP : IsRigid P.1 P.2)
    (hQ : IsRigid Q.1 Q.2)
    (h : HasSameBidegreeGroups ⟨Duality.dual P.1, P.2⟩ ⟨Duality.dual Q.1, Q.2⟩) :
    HasSameBidegreeGroups P Q := by
  intro hspan
  obtain ⟨hspan', h⟩ := h (isSpanned_dual hspan)
  refine ⟨isSpanned_dual hspan', fun A A' => ?_⟩
  obtain ⟨Good, Good', hG, hG', hiso⟩ := h (Duality.dualData A) (Duality.dualData A')
  refine ⟨_, _, Duality.holdsForGenericPath_reverse
    (holdsForGenericPath_isPath_and _ hG (hasBlockedSquareZero (isRigid_dual hP) _)),
    Duality.holdsForGenericPath_reverse
      (holdsForGenericPath_isPath_and _ hG' (hasBlockedSquareZero (isRigid_dual hQ) _)),
    fun J J' ⟨hJr, hJ, hJsq⟩ ⟨hJ'r, hJ', hJ'sq⟩ o' N' hN' => ?_⟩
  have hJp : A.IsPath J := by
    have := isNearlySymmetricPathFor_revPath hJr
    exact (congrArg A.IsPath (revPath_revPath J)).mp this
  obtain ⟨od', s', hod'⟩ := exists_isTurned (D := Duality.dual Q.1) (z := Q.2)
    (Duality.dualData A') o'
  obtain ⟨od, Nd, hNd, e⟩ := hiso _ _ hJ hJ' od'
    (fun x => -N' ((Duality.dualGenerator (Duality.dual Q.1)).symm x)) (isBigrading_of_dual hN')
  obtain ⟨o, s, ho⟩ := exists_isTurned (z := P.2) A od
  refine ⟨o, fun x => -Nd ((Duality.dualGenerator P.1).symm x), isBigrading_of_dual hNd,
    fun b => ?_⟩
  have := (Duality.dual P.1).finite_generator
  have := (Duality.dual Q.1).finite_generator
  have h' := hod' _ hJ'r
  rw [show revPath (revPath J') = J' from revPath_revPath J'] at h'
  exact (nonempty_supportedHomology_linearEquiv_of_isTurned (ho J hJp).symm h'
    (fun _ => rfl) (fun x => (neg_neg (N' x)).symm) (hNd.isComplex (hJsq od))
    ((isBigrading_of_dual hN').isComplex (hJ'sq od'))
    (fun m => (e m).map AddEquiv.toIntLinearEquiv) b).map LinearEquiv.toAddEquiv

end FurtherNotions.SignedKnotFloer

end
