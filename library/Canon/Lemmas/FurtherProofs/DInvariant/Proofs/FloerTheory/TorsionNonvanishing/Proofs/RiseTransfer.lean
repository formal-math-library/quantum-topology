import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.FaceTransfer
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.TwistedTriangle
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.TriangleRisen

/-!
# The risen face by triangles

On a torsion part with bounded levels and degrees the twisted triangle map at the distinguished
point to the generators near the risen ones is zero on the others, so when it is invertible on the
risen ones it carries two classes of the winding with one index less back to the risen face
(Ozsváth and Szabó, *Holomorphic disks and three-manifold invariants: properties and
applications*, Section 10).

## Main results

*
  `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame.IsThetaShift.hasTwoClasses_risenFace`:
  the transfer. -/

open scoped Manifold ContDiff Topology Real

open Set Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FloerAnalysis.Degeneration

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame

open _root_.FloerTheory.TorsionNonvanishing

open FurtherProofs.DInvariant

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {d k : ℕ} {F : WindFrame X d k} {A : Finset (Fin k)} {j : Fin k} {n : ℤ} {h : Fin d → ℝ → ℝ}
  {η ψ : ℝ}

open scoped Classical in
/-- **The risen face has two classes** when the triangle map to the winding with one index less is
invertible on it and that winding has two classes. -/
theorem IsThetaShift.hasTwoClasses_risenFace (hs : F.IsThetaShift A j n h η ψ) (hd : 0 < d)
    (hw : F.IsWinding n h) (hw' : F.IsWinding n (F.shiftHeights j h η ψ))
    (hb : ∀ q s, |h q s| + 2 * |η| < 1) {B : ℕ} {C l : ℤ} (hl : (B : ℤ) + 1 < l) (hln : l ≤ -n)
    (hlC : C + 3 * F.tipBound j B < l)
    {x : (hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) F.z (hw.z_notMem A)).Generator}
    (hlevel : ∀ y ∈ part _ x, ∀ v : Fin d → X, SymmetricProductSpace.mk v = (y.1 : _) →
      ∀ t ∈ outerHeights, ∀ i, v i = F.dual j (F.windAngle n h j t, t) → |turns n t| ≤ B)
    (hdeg : ∀ y ∈ part _ x, ∀ z ∈ part _ x, ∀ m,
      (hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) F.z
        (hw.z_notMem A)).HasDegreeDifference y z m → |m| ≤ C)
    {θ : Gen (F.family A n h) (F.family (A.erase j) n (F.shiftHeights j h η ψ))}
    (hθ : θ.1 = F.thetaPoint A j n h ψ)
    {G' : Set (Gen F.lower (F.family (A.erase j) n (F.shiftHeights j h η ψ)))}
    {L : ℕ} {q : Fin L → X}
    {Jab Jbc Jac : ℝ → ∀ p : SymmetricProductSpace X d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) p}
    {K : ℂ → ∀ p : SymmetricProductSpace X d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) p}
    {P : ∀ a b c : SymmetricProductSpace X d, TriangleClass (torus (range ∘ F.lower))
      (torus (range ∘ F.family A n h))
      (torus (range ∘ F.family (A.erase j) n (F.shiftHeights j h η ψ))) a b c → Prop}
    {R : Type*} [CommRing R] [CharP R 2] {u : Fin L → R} :
    let G : Set (Gen F.lower (F.family A n h)) :=
      part (hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) F.z (hw.z_notMem A)) x
    ∀ [Fintype G] [Fintype G'] [DecidablePred fun y : G => F.IsRisenAt n h j y.1.1]
      (r : {y : G // F.IsRisenAt n h j y.1.1} ≃ G'),
      (∀ y, ∃ e : TriangleClass (torus (range ∘ F.lower)) (torus (range ∘ F.family A n h))
          (torus (range ∘ F.family (A.erase j) n (F.shiftHeights j h η ψ))) y.1.1.1
            (F.thetaPoint A j n h ψ) (r y).1.1,
        IsTriangleIndex (range ∘ F.lower) (range ∘ F.family A n h)
          (range ∘ F.family (A.erase j) n (F.shiftHeights j h η ψ)) e 0 ∧
        ∀ p ∈ ({F.z, F.tipPoint n l j, F.tipPoint n (-l) j} : Set X),
          IsTriangleMultiplicity p e 0) →
      (∀ (a : G) (c : G')
        (t : Selected F.lower (F.family A n h)
          (F.family (A.erase j) n (F.shiftHeights j h η ψ)) K P a.1 θ c.1),
        ∀ p ∈ ({F.z, F.tipPoint n l j, F.tipPoint n (-l) j} : Set X), ∀ m,
          IsTriangleMultiplicity p t.1.1.1 m → 0 ≤ m) →
      FloerTheory.TorsionNonvanishing.TriangleInputs F.lower (F.family A n h) (F.family (A.erase j) n
          (F.shiftHeights j h η ψ)) q
        Jab Jbc Jac K P G θ G' →
      (∀ y, Weighted.discSum u (F.family A n h) (F.family (A.erase j) n (F.shiftHeights j h η ψ))
        q Jbc θ y = 0) →
      IsUnit ((twistedTriangle F.lower (F.family A n h)
        (F.family (A.erase j) n (F.shiftHeights j h η ψ)) q K P u G θ G').submatrix r
          Subtype.val).det →
      HasTwoClasses (twistedMatrix (S := X) F.lower
        (F.family (A.erase j) n (F.shiftHeights j h η ψ)) q Jac u G') →
      HasTwoClasses ((twistedMatrix (S := X) F.lower (F.family A n h) q Jab u G).submatrix
        (Subtype.val : {y : G // F.IsRisenAt n h j y.1.1} → G) Subtype.val) := by
  intro G _ _ _ r hsmall hnonneg hT hsum hdet htwo
  have := F.isOfType.t2Space
  have := F.isOfType.compactSpace
  have hβ := hs.small.isCurveFamily A
  have hγ := hs.small_shift.isCurveFamily (A.erase j)
  have : Finite (Gen (F.family A n h) (F.family (A.erase j) n (F.shiftHeights j h η ψ))) :=
    (finite_generators hβ hγ hs.crosses).to_subtype
  refine htwo.submatrix_of_chainMap
    (T := twistedTriangle F.lower (F.family A n h)
      (F.family (A.erase j) n (F.shiftHeights j h η ψ)) q K P u G θ G') _
    (hT.twistedMatrix_mul_twistedTriangle F.isCurveFamily_lower hβ hγ
      (hs.small.crosses_lower_family A) hs.crosses
      (hs.small_shift.crosses_lower_family (A.erase j)) u hsum)
    (fun c a ha => ?_)
    (Q := (((twistedTriangle F.lower (F.family A n h)
      (F.family (A.erase j) n (F.shiftHeights j h η ψ)) q K P u G θ G').submatrix r
        Subtype.val)⁻¹).submatrix id r.symm) ?_ ?_
  · -- no triangle starts at a generator that is not risen
    have : IsEmpty (Selected F.lower (F.family A n h)
        (F.family (A.erase j) n (F.shiftHeights j h η ψ)) K P a.1 θ c.1) := by
      refine ⟨fun t => ha ?_⟩
      obtain ⟨y, rfl⟩ := r.surjective c
      obtain ⟨e₀, hμ₀, hzero⟩ := hsmall y
      let D := hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) F.z (hw.z_notMem A)
      have hax : ∀ b : D.Generator, b ∈ part D a.1 → b ∈ part D x := fun b ⟨m, hm⟩ => by
        obtain ⟨m', hm'⟩ := a.2
        exact ⟨m' + m, hm'.trans hm⟩
      have hya : (y.1.1 : D.Generator) ∈ part D a.1 := by
        obtain ⟨m, hm⟩ := a.2
        obtain ⟨m', hm'⟩ := y.1.2
        exact ⟨-m + m', hm.symm.trans hm'⟩
      obtain ⟨θp, hθp⟩ := θ
      obtain rfl : θp = F.thetaPoint A j n h ψ := hθ
      exact hs.isRisenAt_of_triangles hd hw hw' hb hl hln hlC (x := a.1) (g := y.1.1) hya
        (fun b hb' => hlevel b (hax b hb'))
        (fun b hb' b' hb'' => hdeg b (hax b hb') b' (hax b' hb''))
        y.2 (r y).1.2.1 (r y).1.2.2 t.1.1.2 hμ₀ (hnonneg a (r y) t) hzero
    simp only [twistedTriangle, Matrix.of_apply]
    exact finsum_of_isEmpty _
  · rw [show (twistedTriangle F.lower (F.family A n h)
        (F.family (A.erase j) n (F.shiftHeights j h η ψ)) q K P u G θ G').submatrix id
          (Subtype.val : {y : G // F.IsRisenAt n h j y.1.1} → G) =
        ((twistedTriangle F.lower (F.family A n h)
          (F.family (A.erase j) n (F.shiftHeights j h η ψ)) q K P u G θ G').submatrix r
            Subtype.val).submatrix r.symm id from Matrix.ext fun v y => by simp,
      Matrix.submatrix_mul_equiv, Matrix.nonsing_inv_mul _ hdet]
    exact Matrix.submatrix_id_id 1
  · rw [show (twistedTriangle F.lower (F.family A n h)
        (F.family (A.erase j) n (F.shiftHeights j h η ψ)) q K P u G θ G').submatrix id
          (Subtype.val : {y : G // F.IsRisenAt n h j y.1.1} → G) =
        ((twistedTriangle F.lower (F.family A n h)
          (F.family (A.erase j) n (F.shiftHeights j h η ψ)) q K P u G θ G').submatrix r
            Subtype.val).submatrix r.symm id from Matrix.ext fun v y => by simp,
      ← Matrix.submatrix_mul _ _ _ id _ bijective_id, Matrix.mul_nonsing_inv _ hdet]
    exact Matrix.submatrix_one_equiv r.symm

end FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame

end
