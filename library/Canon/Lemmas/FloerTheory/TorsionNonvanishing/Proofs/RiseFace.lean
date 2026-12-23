/-
The risen face of a torsion part has two classes when the winding with one index less has.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.FaceTransfer
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.ThetaPaths
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.RiseStep

/-!
# The risen face

With the first `s + 1` circles wound many times, a small sine takes the last index out.  At paths
near the complex structure the triangle map at the distinguished point is zero off the risen
generators of a torsion part and invertible on them, so the two twisted classes of the winding of
`s` circles are two classes of the risen face (Ozsváth and Szabó, *Holomorphic disks and
three-manifold invariants: properties and applications*, Section 10).

## Main results

* `FloerTheory.TorsionNonvanishing.WindFrame.exists_riseFace`: the risen face.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Degeneration
open FloerTheory.AbsoluteGrading (IsTorsionAt)
open FloerTheory.TwistedInfinity (HoldsForWindings exists_hasRiseMatrix signedTriangleMatrix
  windDiagram)

noncomputable section

namespace FloerTheory.TorsionNonvanishing.WindFrame

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {d k s : ℕ}

open CurveFamily in
/-- In characteristic two the triangles are a chain map with all signs `1`. -/
private theorem twistedMatrix_mul_signedTriangleMatrix {R : Type*} [CommRing R] [CharP R 2] {l : ℕ}
    {α β γ : Fin d → Circle → X} {q : Fin l → X}
    {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace X d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {K : ℂ → ∀ x : SymmetricProductSpace X d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {A : Set (Gen α β)} {θ : Gen β γ} {C : Set (Gen α γ)} [Fintype A] [Fintype C]
    (h : TriangleInputs α β γ q Jab Jbc Jac K (fun _ _ _ _ => True) A θ C)
    (hα : IsCurveFamily α) (hβ : IsCurveFamily β) (hγ : IsCurveFamily γ)
    (hαβ : Crosses α β) (hβγ : Crosses β γ) (hαγ : Crosses α γ) (u : Fin l → R)
    (hθ : ∀ y, Weighted.discSum u β γ q Jbc θ y = 0) :
    twistedMatrix α γ q Jac u C * signedTriangleMatrix α β γ q K u A θ C (fun _ _ _ => 1) =
      signedTriangleMatrix α β γ q K u A θ C (fun _ _ _ => 1) * twistedMatrix α β q Jab u A := by
  have hT : signedTriangleMatrix α β γ q K u A θ C (fun _ _ _ => 1) =
      twistedTriangle α β γ q K (fun _ _ _ _ => True) u A θ C := Matrix.ext fun v y => by
    simp only [signedTriangleMatrix, twistedTriangle, Matrix.of_apply, Units.val_one, Int.cast_one,
      one_mul]
    exact (finsum_comp_equiv (Equiv.subtypeUnivEquiv fun _ => trivial)
      (f := Weighted.triangleWeight u α β γ q K)).symm
  have : Finite (Gen β γ) := (finite_generators hβ hγ hβγ).to_subtype
  simpa only [hT] using h.twistedMatrix_mul_twistedTriangle hα hβ hγ hαβ hβγ hαγ u hθ

/-- **The risen face has two classes** near the complex structure. -/
theorem exists_riseFace (F : WindFrame X d k) (hd : 0 < d) (hs : s + 1 ≤ k)
    (hprev : F.HasTwistedLines hd (Nat.le_of_succ_le hs)) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ δ : ℝ, 0 < δ ∧
      ∀ h, IsFlatTranslate δ h → ∀ hw : F.IsWinding (-(N : ℤ)) h,
        ∀ Δ : AnalyticData (hw.isSmallTranslate.diagram hd (firstIndices k (s + 1))
          (hw.isPreconnected _) F.z (hw.z_notMem _)),
        HoldsNearComplexStructure Δ fun (J : ℝ → ∀ y : SymmetricProductSpace X d,
            TangentSpace 𝓘(ℝ, Fin d → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) y) =>
          ∀ x, IsTorsionAt (hw.isSmallTranslate.diagram hd (firstIndices k (s + 1))
              (hw.isPreconnected _) F.z (hw.z_notMem _)) x →
            let G : Set (Gen F.lower (F.family (firstIndices k (s + 1)) (-(N : ℤ)) h)) :=
              part (hw.isSmallTranslate.diagram hd (firstIndices k (s + 1))
                (hw.isPreconnected _) F.z (hw.z_notMem _)) x
            ∀ [Fintype G] [DecidablePred fun y : G => F.IsRisenAt (-(N : ℤ)) h ⟨s, hs⟩ y.1.1],
              HasTwoClasses ((twistedMatrix (S := X) F.lower
                (F.family (firstIndices k (s + 1)) (-(N : ℤ)) h)
                (F.twistPoints (Nat.le_of_succ_le hs)) J (turnUnits s) G).submatrix
                (Subtype.val : {y : G // F.IsRisenAt (-(N : ℤ)) h ⟨s, hs⟩ y.1.1} → G)
                Subtype.val) := by
  classical
  have := F.isOfType.t2Space
  have := F.isOfType.compactSpace
  set j : Fin k := ⟨s, hs⟩ with hjdef
  set A : Finset (Fin k) := firstIndices k (s + 1) with hA
  have hlines : HoldsForWindings F fun N h hw =>
      ∀ Δ : AnalyticData (windDiagram hd (A.erase j) hw),
        HoldsNearComplexStructure Δ fun (J : ℝ → ∀ y : SymmetricProductSpace X d,
            TangentSpace 𝓘(ℝ, Fin d → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) y) =>
          ∀ g, IsTorsionAt (windDiagram hd (A.erase j) hw) g →
            let G' : Set (Gen F.lower (F.family (A.erase j) (-(N : ℤ)) h)) := part _ g
            ∀ [Fintype G'], HasTwoClasses (twistedMatrix (S := X) F.lower
              (F.family (A.erase j) (-(N : ℤ)) h) (F.twistPoints (Nat.le_of_succ_le hs)) J
                (turnUnits s) G') := by
    rw [show A.erase j = firstIndices k s from firstIndices_succ_erase hs]
    obtain ⟨N₀, hN₀⟩ := hprev
    exact ⟨N₀, fun N hN => (hN₀ N hN).imp fun δ h =>
      ⟨h.1, fun g hg hw Δ => h.2 g hg hw.isSmallTranslate _ _ Δ⟩⟩
  have hj : j ∈ A := mem_firstIndices.2 (Nat.lt_succ_self s)
  refine (exists_hasRiseMatrix F hd hj hlines).mono
    fun N h hw hN ⟨η, ψ, hsh, hw', hlines, hη, hb, ι, _, a, b, D, hone, hmatrix⟩ Δ P hP O hO => ?_
  obtain ⟨J, Jbc, Jac, K, hJO, hJ, hPJ, hline, hone, hpos, hinputs, hsum⟩ :=
    hsh.exists_thetaPaths hd (hw.isPreconnected A) (hw'.isPreconnected _) hb hη hw hw' (by omega)
      (hsh.isAdmissible hη hw hw' (by omega) fun q r => (hb q r).le) a
      (fun _ => F.thetaPoint A j (-(N : ℤ)) h ψ) b D hone (θ := ⟨_, hsh.thetaPoint_mem⟩) rfl Δ hP
      hlines hO (Nat.le_of_succ_le hs)
      fun i => mem_firstIndices.2 (i.isLt.trans (Nat.lt_succ_self s))
  refine ⟨J, hJO, hJ, hPJ, fun x hx => ?_⟩
  intro G _ _
  obtain ⟨g₀, hg₀, hmatrix⟩ := hmatrix K hone (fun g g' t => hpos g ⟨_, hsh.thetaPoint_mem⟩ g' t)
    x hx
  have : Finite (Gen F.lower (F.family (A.erase j) (-(N : ℤ)) (F.shiftHeights j h η ψ))) :=
    (finite_generators F.isCurveFamily_lower (hw'.isSmallTranslate.isCurveFamily (A.erase j))
      (hw'.isSmallTranslate.crosses_lower_family (A.erase j))).to_subtype
  let G' : Set (Gen F.lower (F.family (A.erase j) (-(N : ℤ)) (F.shiftHeights j h η ψ))) :=
    part (windDiagram hd (A.erase j) hw') g₀
  have : Fintype G' := Fintype.ofFinite _
  obtain ⟨h0, Q, hQP, hPQ⟩ := hmatrix (Fin.castLEEmb (Nat.le_of_succ_le hs)) (turnUnits s)
    fun _ _ _ => 1
  refine (hline g₀ hg₀).submatrix_of_chainMap _ ?_ h0 hQP hPQ
  exact twistedMatrix_mul_signedTriangleMatrix (X := X) (A := G) (C := G')
    (by exact hinputs x hx g₀ hg₀) F.isCurveFamily_lower (hsh.small.isCurveFamily A)
    (hsh.small_shift.isCurveFamily (A.erase j)) (hsh.small.crosses_lower_family A) hsh.crosses
    (hsh.small_shift.crosses_lower_family (A.erase j)) (turnUnits s)
    (by exact hsum _ (turnUnits s))

end FloerTheory.TorsionNonvanishing.WindFrame

end
