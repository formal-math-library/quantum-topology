import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.SystemChange
import Canon.Lemmas.FloerApplications.Signs.Transport.Extension

/-!
# Two choices of analytic data

A system of orientations for the paths of some data of a pointed diagram is the restriction of
one for all paths tamed for the two tori, and that one restricts to the paths of any other data.
Two choices of data share a regular path, where the two systems sign every disc alike and so give
one group in every level.  Hence a diagram whose groups are the same at all regular paths of one
choice of data has the same groups as itself.

## Main results

* `FurtherProofs.DInvariant.FarFloer.Signs.exists_tamed_extension_pointed`: one system for all
  tamed paths.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.BP FloerAnalysis.Orientation

open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.DInvariant.FarFloer.Signs

open _root_.FarFloer.Signs

/-- **Extension.**  A system for the paths of data of a pointed diagram is the restriction of one
for all tamed paths. -/
theorem exists_tamed_extension_pointed {D : PointedDiagram} {A : AnalyticData D}
    (o : CoherentOrientation {J | A.IsPath J} (torus (range ∘ D.lower))
      (torus (range ∘ D.upper))) :
    ∃ õ : CoherentOrientation
        {J | IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J}
        (torus (range ∘ D.lower)) (torus (range ∘ D.upper)),
      ∀ J, A.IsPath J → ∀ (x y : D.Generator)
        (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          (x : SymmetricProductSpace D.Surface D.d) y) O,
        õ.diskSign J φ O = o.diskSign J φ O := by
  obtain ⟨F, hF⟩ := exists_framedTori D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
    D.contMDiff_lower D.contMDiff_upper
  have hJi : A.IsPath (complexPath D.d _) := A.toNearlySymmetricData.isPath_complexStructurePath
  have hconst : ∀ (o₁ o₂ : CoherentOrientation {J | A.IsPath J} (torus (range ∘ D.lower))
      (torus (range ∘ D.upper))) (x : D.Generator)
      (w : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
      (hw : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : SymmetricProductSpace D.Surface D.d) x w),
      (∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → w z = x) →
      (∃ ε : ℤˣ, HasSignRatio (x := x) (y := x) o₁ o₂ (Quot.mk _ ⟨w, hw⟩) ε) →
        HasSignRatio (x := x) (y := x) o₁ o₂ (Quot.mk _ ⟨w, hw⟩) 1 := by
    intro o₁ o₂ x w hw hwx hε
    rcases Nat.eq_zero_or_pos D.d with hd | hd
    · have : IsEmpty (Fin D.d) := by rw [hd]; infer_instance
      have : Subsingleton (SymmetricProductSpace D.Surface D.d) :=
        SymmetricProductSpace.mk_surjective.subsingleton
      obtain ⟨ε, hε⟩ := hε
      have h := pointedSignRatio_juxtapose o₁ o₂ hε hε
      have hself : juxtapose (Quot.mk _ ⟨w, hw⟩ : WhitneyClass (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) (x : SymmetricProductSpace D.Surface D.d) x)
          (Quot.mk _ ⟨w, hw⟩) = Quot.mk _ ⟨w, hw⟩ := by
        obtain ⟨a, ha⟩ := Quot.exists_rep (juxtapose (Quot.mk _ ⟨w, hw⟩ :
          WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
            (x : SymmetricProductSpace D.Surface D.d) x) (Quot.mk _ ⟨w, hw⟩))
        exact ha.symm.trans (congrArg (Quot.mk _) (Subsingleton.elim _ _))
      rw [hself] at h
      rwa [pointedSignRatio_unique o₁ o₂ hε h, Int.units_mul_self] at hε
    · have := NeZero.mk hd.ne'
      have := compactSpace_symmetricProduct D
      exact hasSignRatio_one_of_const F hJi (fun _ _ _ => rfl) ⟨w, hw, rfl, hwx⟩ hε
  obtain ⟨õ, hõ⟩ := exists_extension (hasFlatCharts_tori D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses D.contMDiff_lower D.contMDiff_upper) hF
    (fun _ hJ => isTamedPath_of_isPath hJ) (fun J₀ h₀ J₁ h₁ => by
      obtain ⟨K, hK, hK0, hK1, hKs⟩ := A.toNearlySymmetricData.exists_joiningFamily h₀ h₁
      exact ⟨fun τ => K (2 * τ - 1), fun τ _ => hK _,
        (continuousOn_smoothFamily isOpen_univ hKs).comp (by fun_prop) (mapsTo_univ _ _),
        hK0 _ (by norm_num), hK1 _ (by norm_num)⟩) hJi (fun _ _ _ => rfl) hconst o
  exact ⟨õ, fun J hJ x y φ O => diskSign_eq_of_sign_eq hJ (isTamedPath_of_isPath hJ)
    (fun r b hr hb => hõ φ J r b hJ hr hb) O⟩

end FurtherProofs.DInvariant.FarFloer.Signs

end
