/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum
import Canon.Lemmas.Triangulation.BoundarySigns

/-!
# The sign of a top simplex and the determinant of its frame

In a triangulation of class `C¹` with signs whose chain is a fundamental cycle, the sign of a top
simplex is the one with which its frame represents the orientation: the differential, read in the
chart at one of its inner points, on the edge vectors from its first vertex.  For an orientation
by chart signs it is the chart sign times the sign of the determinant of this frame.

## Main results

* `TriangulationB.IsOfClass.sign_eq_of_frame`
* `TriangulationB.IsOfClass.sign_mul_det_pos`
-/

open Set Module AbstractSimplicialComplex AlgebraicTopology
open scoped Manifold

noncomputable section

universe u

namespace TriangulationB

section LowestUniverse

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {T : TriangulationB M}

/-- The case of the lowest universe of `sign_eq_of_frame`. -/
theorem IsOfClass.sign_eq_of_frame_aux (hT : T.IsOfClass I 1) {o : Manifold.Orientation I M}
    {d : ℕ} {ε : T.Simplex (d + 1) → ℤˣ}
    (hε : Manifold.IsFundamentalCycle o (T.signedChain ε)) (s : T.Simplex (d + 1))
    {b : stdSimplex ℝ (Fin (d + 2))} (hb : ∀ i, b i ≠ 0) {G : (Fin T.numVertices → ℝ) → E}
    {L : (Fin T.numVertices → ℝ) →L[ℝ] E}
    (hG : ∀ y : T.complex.stdRealization, (y : Fin T.numVertices → ℝ) ∈ closedFace s.1 →
      G y = extChartAt I (s.toSingular b) (T.toHomeomorph y))
    (hGd : HasFDerivWithinAt G L (closedFace s.1)
      (stdSimplex.map s.vertex b : Fin T.numVertices → ℝ))
    (bE : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I (s.toSingular b)))
    (hbE : ∀ (i : Fin (finrank ℝ E)) (k : Fin (d + 2)), (k : ℕ) = i + 1 →
      bE i = L (Pi.single (s.vertex k) 1 - Pi.single (s.vertex 0) 1))
    (c : ℤˣ) (hc : bE.orientation = o.toFun (s.toSingular b) ∧ c = 1 ∨
      bE.orientation = -o.toFun (s.toSingular b) ∧ c = -1) :
    ε s = c := by
  have : T2Space M := T.toHomeomorph.t2Space
  have hx := hT.isInteriorPoint_toSingular hε.1 s hb
  have h := hT.isLocalCycleAt_single_of_isFundamentalCycle hε s hb
  have h' := s.isLocalCycleAt_single_of_frame o hε.1 hb hx hG hGd bE hbE (c : ℤ)
    (hc.imp (And.imp id fun e => by rw [e]; rfl) (And.imp id fun e => by rw [e]; rfl))
  by_contra hne
  have hneg : ε s = -c := by
    rcases Int.units_eq_one_or (ε s) with h1 | h1 <;> rcases Int.units_eq_one_or c with h2 | h2 <;>
      simp_all
  rw [hneg, Units.val_neg, Finsupp.single_neg] at h
  obtain ⟨w, u, hu, hw⟩ := Manifold.IsLocalCycleAt.homologousRel hε.1 hx h' h
  refine h'.zsmul_not_homologousRel_zero hε.1 hx (two_ne_zero (α := ℤ)) ⟨w, u, hu, ?_⟩
  rw [hw, two_zsmul]
  abel

end LowestUniverse

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {T : TriangulationB M}

/-- **The sign of a top simplex is that of its frame.** -/
theorem IsOfClass.sign_eq_of_frame (hT : T.IsOfClass I 1) {o : Manifold.Orientation I M}
    {d : ℕ} {ε : T.Simplex (d + 1) → ℤˣ}
    (hε : Manifold.IsFundamentalCycle o (T.signedChain ε)) (s : T.Simplex (d + 1))
    {b : stdSimplex ℝ (Fin (d + 2))} (hb : ∀ i, b i ≠ 0) {G : (Fin T.numVertices → ℝ) → E}
    {L : (Fin T.numVertices → ℝ) →L[ℝ] E}
    (hG : ∀ y : T.complex.stdRealization, (y : Fin T.numVertices → ℝ) ∈ closedFace s.1 →
      G y = extChartAt I (s.toSingular b) (T.toHomeomorph y))
    (hGd : HasFDerivWithinAt G L (closedFace s.1)
      (stdSimplex.map s.vertex b : Fin T.numVertices → ℝ))
    (bE : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I (s.toSingular b)))
    (hbE : ∀ (i : Fin (finrank ℝ E)) (k : Fin (d + 2)), (k : ℕ) = i + 1 →
      bE i = L (Pi.single (s.vertex k) 1 - Pi.single (s.vertex 0) 1))
    (c : ℤˣ) (hc : bE.orientation = o.toFun (s.toSingular b) ∧ c = 1 ∨
      bE.orientation = -o.toFun (s.toSingular b) ∧ c = -1) :
    ε s = c := by
  have := small_of_triangulationB T
  let e : Shrink.{0} M ≃ₜ M := (Shrink.homeomorph M).symm
  let _ := e.chartedSpacePullback (H := H)
  have := Homeomorph.isManifold_pullback (I := I) e 1
  obtain ⟨o₀, ho₀⟩ := Manifold.exists_orientation_comp (I := I) e (fun _ => rfl) o
  let T₀ : TriangulationB (Shrink.{0} M) :=
    { T with toHomeomorph := T.toHomeomorph.trans e.symm }
  let s₀ : T₀.Simplex (d + 1) := s
  have hpt : e (s₀.toSingular b) = s.toSingular b := e.apply_symm_apply _
  refine IsOfClass.sign_eq_of_frame_aux (T := T₀) (hT.transfer e fun _ => rfl) (o := o₀)
    ((signedChain_isFundamentalCycle_transfer_iff e (fun _ => rfl) ho₀ ε).1 hε) s₀ hb (G := G)
    (L := L) (fun y hy => ?_) hGd (show Basis (Fin (finrank ℝ E)) ℝ E from bE) hbE c ?_
  · refine (hG y hy).trans ?_
    show _ = extChartAt I (e (s₀.toSingular b)) (e (e.symm (T.toHomeomorph y)))
    rw [hpt, e.apply_symm_apply]
  · have h0 : (o₀.toFun (s₀.toSingular b) : _root_.Orientation ℝ E (Fin (finrank ℝ E))) =
        o.toFun (s.toSingular b) := by rw [ho₀, hpt]
    rw [h0]
    exact hc

variable {d : ℕ} {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (d + 1))) H'}
  {N : Type u} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N] {S : TriangulationB N}

/-- **The sign of a top simplex is the chart sign times that of the determinant of its frame.** -/
theorem IsOfClass.sign_mul_det_pos (hS : S.IsOfClass J 1) (o : HQFT.ManifoldOrientation J N)
    {ε : S.Simplex (d + 1) → ℤˣ}
    (hε : Manifold.IsFundamentalCycle o.toOrientation (S.signedChain ε)) (s : S.Simplex (d + 1))
    {b : stdSimplex ℝ (Fin (d + 2))} (hb : ∀ i, b i ≠ 0)
    {G : (Fin S.numVertices → ℝ) → EuclideanSpace ℝ (Fin (d + 1))}
    {L : (Fin S.numVertices → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1))}
    (hG : ∀ y : S.complex.stdRealization, (y : Fin S.numVertices → ℝ) ∈ closedFace s.1 →
      G y = extChartAt J (s.toSingular b) (S.toHomeomorph y))
    (hGd : HasFDerivWithinAt G L (closedFace s.1)
      (stdSimplex.map s.vertex b : Fin S.numVertices → ℝ))
    (hdet : (Matrix.of fun i (j : Fin (d + 1)) =>
      L (Pi.single (s.vertex j.succ) 1 - Pi.single (s.vertex 0) 1) i).det ≠ 0) :
    0 < ((ε s * o.sign (s.toSingular b) : ℤˣ) : ℝ) * (Matrix.of fun i (j : Fin (d + 1)) =>
      L (Pi.single (s.vertex j.succ) 1 - Pi.single (s.vertex 0) 1) i).det := by
  classical
  set E₀ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))))) ℝ
      (EuclideanSpace ℝ (Fin (d + 1))) :=
    (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).toBasis.reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d + 1)).symm) with hE₀
  set v : Fin (finrank ℝ (EuclideanSpace ℝ (Fin (d + 1)))) → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun i => L (Pi.single (s.vertex (finCongr finrank_euclideanSpace_fin i).succ) 1 -
      Pi.single (s.vertex 0) 1) with hv
  set A := Matrix.of fun i (j : Fin (d + 1)) =>
    L (Pi.single (s.vertex j.succ) 1 - Pi.single (s.vertex 0) 1) i
  have hEdet : E₀.det v = A.det := by
    rw [Basis.det_apply, ← Matrix.det_submatrix_equiv_self
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d + 1))) A]
    rfl
  have hunit : IsUnit (E₀.det v) := isUnit_iff_ne_zero.2 (hEdet.symm ▸ hdet)
  obtain ⟨hli, hsp⟩ := (Basis.is_basis_iff_det E₀).2 hunit
  let bE : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))))) ℝ
    (EuclideanSpace ℝ (Fin (d + 1))) := Basis.mk hli hsp.ge
  have hbv : ⇑bE = v := Basis.coe_mk _ _
  have hbE : ∀ (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))))) (k : Fin (d + 2)),
      (k : ℕ) = i + 1 →
      bE i = L (Pi.single (s.vertex k) 1 - Pi.single (s.vertex 0) 1) := fun i k hk => by
    obtain rfl : k = (finCongr finrank_euclideanSpace_fin i).succ := Fin.ext (by simpa using hk)
    rw [hbv]
  have horb : bE.orientation = if 0 < A.det then E₀.orientation else -E₀.orientation := by
    rcases lt_or_gt_of_ne hdet with h | h
    · rw [if_neg h.asymm]
      refine (bE.orientation_eq_or_eq_neg E₀.orientation).elim (fun e => absurd ?_ h.asymm)
        fun e => by rw [e]; exact (neg_neg bE.orientation).symm
      have := (E₀.orientation_eq_iff_det_pos bE).1 e
      rwa [hbv, hEdet] at this
    · rw [if_pos h]
      exact ((E₀.orientation_eq_iff_det_pos bE).2 (by rwa [hbv, hEdet])).symm
  have ho : (o.toOrientation.toFun (s.toSingular b) :
      _root_.Orientation ℝ (EuclideanSpace ℝ (Fin (d + 1)))
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (d + 1)))))) =
      if o.sign (s.toSingular b) = 1 then E₀.orientation else -E₀.orientation := rfl
  rcases lt_or_gt_of_ne hdet with h | h
  · rw [if_neg h.asymm] at horb
    rcases Int.units_eq_one_or (o.sign (s.toSingular b)) with h1 | h1
    · have hs := hS.sign_eq_of_frame hε s hb hG hGd
        (show Basis _ ℝ (TangentSpace J (s.toSingular b)) from bE) hbE (-1)
        (.inr ⟨horb.trans (by rw [ho, if_pos h1]; rfl), rfl⟩)
      simpa [hs, h1] using h
    · have hs := hS.sign_eq_of_frame hε s hb hG hGd
        (show Basis _ ℝ (TangentSpace J (s.toSingular b)) from bE) hbE 1
        (.inl ⟨horb.trans (by rw [ho, if_neg (by rw [h1]; decide)]), rfl⟩)
      simpa [hs, h1] using h
  · rw [if_pos h] at horb
    rcases Int.units_eq_one_or (o.sign (s.toSingular b)) with h1 | h1
    · have hs := hS.sign_eq_of_frame hε s hb hG hGd
        (show Basis _ ℝ (TangentSpace J (s.toSingular b)) from bE) hbE 1
        (.inl ⟨horb.trans (by rw [ho, if_pos h1]), rfl⟩)
      simpa [hs, h1] using h
    · have hs := hS.sign_eq_of_frame hε s hb hG hGd
        (show Basis _ ℝ (TangentSpace J (s.toSingular b)) from bE) hbE (-1)
        (.inr ⟨horb.trans (by rw [ho, if_neg (by rw [h1]; decide)]; exact (@neg_neg
          (_root_.Orientation ℝ (EuclideanSpace ℝ (Fin (d + 1)))
            (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (d + 1)))))) _ E₀.orientation).symm), rfl⟩)
      simpa [hs, h1] using h

end TriangulationB

end
