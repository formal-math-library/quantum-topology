/-
Straight arcs between the sides of a square.
-/
import Canon.Lemmas.FurtherTheorems.QuantumTraceNaturality.FaceArcTrace
import Canon.Lemmas.QuantumTrace.Flip.SquarePart
import Canon.Lemmas.QuantumTrace.SquareArcClass

/-!
# The values of the arcs of a square

A square with one of its diagonals has plane coordinates.  In them the middles of two sides are
joined by a segment, which crosses the diagonal at most once.  So every entry of the matrices
`FurtherTheorems.SLnNaturality.squareMatrix` is the quantum trace of an arc.

## Main results

* `FurtherTheorems.QuantumTraceNaturality.exists_isArcs_square`: the segments as arcs of the surface.
* `FurtherTheorems.QuantumTraceNaturality.exists_isSimpleArc_square`: an arc with a given value.
-/

open scoped Manifold ContDiff InnerProductSpace
open Set Function Surface Surface.IdealTriangulation

universe u v t

noncomputable section

namespace FurtherTheorems.QuantumTraceNaturality

open Skein SLnTriangle SLnNaturality

section Segment

variable {S₁ S : Type*} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o₁ : Manifold.Orientation (𝓡∂ 2) S₁} {o : Manifold.Orientation (𝓡∂ 2) S}
  {j : S₁ → S} {ret : S → S₁} {K D : Set (EuclideanSpace ℝ (Fin 2))}
  {par : EuclideanSpace ℝ (Fin 2) → S₁} {pl : S₁ → EuclideanSpace ℝ (Fin 2)}
  {P Q : EuclideanSpace ℝ (Fin 2)}

/-- A segment whose interior lies in `K` lies in every larger set which contains its ends. -/
theorem segment_mem (hKD : K ⊆ D) (hP : P ∈ D) (hQ : Q ∈ D)
    (hPQ : ∀ r ∈ Ioo (0 : ℝ) 1, (1 - r) • P + r • Q ∈ K) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    (1 - r) • P + r • Q ∈ D := by
  rcases hr.1.eq_or_lt with rfl | h0
  · simpa using hP
  · rcases hr.2.eq_or_lt with rfl | h1
    · simpa using hQ
    · exact hKD (hPQ r ⟨h0, h1⟩)

/-- **A segment of the plane as an arc** of a surface with a summand with plane coordinates. -/
theorem isArcs_segment (hj : IsSummand o₁ o j ret) (hc : IsPlaneCoordinates K D par pl)
    (hP : P ∈ D \ K) (hQ : Q ∈ D \ K) (hPQ : ∀ r ∈ Ioo (0 : ℝ) 1, (1 - r) • P + r • Q ∈ K) :
    RiseArcs.IsArcs (𝓡∂ 2) fun _ : Fin 1 => fun r : ℝ => j (par ((1 - r) • P + r • Q)) := by
  have hne : Q - P ≠ 0 := fun h => hP.2 <| by
    rw [sub_eq_zero] at h
    have h2 := hPQ (1 / 2) ⟨by norm_num, by norm_num⟩
    rwa [h, ← add_smul, sub_add_cancel, one_smul] at h2
  have hD : ∀ r ∈ Icc (0 : ℝ) 1, (1 - r) • P + r • Q ∈ D := fun r hr =>
    segment_mem hc.subset hP.1 hQ.1 hPQ hr
  have hpl : ∀ r ∈ Icc (0 : ℝ) 1,
      pl (ret (j (par ((1 - r) • P + r • Q)))) = (1 - r) • P + r • Q := fun r hr => by
    rw [hj.leftInverse, hc.pl_par _ (hD r hr)]
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun r : ℝ => j (par ((1 - r) • P + r • Q)))
      (Icc 0 1) :=
    hj.contMDiff.comp_contMDiffOn (hc.contMDiffOn_par.comp (ContDiff.contMDiff (by fun_prop)
      |>.contMDiffOn) hD)
  refine ⟨fun _ => hsm, fun _ r hr => ?_, fun _ r hr r' hr' e => ?_, fun _ r hr => ?_⟩
  · have hπ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ fun s => ⟪Q - P, pl (ret s)⟫_ℝ :=
      (ContDiff.contMDiff (contDiff_const.inner ℝ contDiff_id)).comp
        (hc.contMDiff_pl.comp hj.contMDiff_retraction)
    refine Manifold.mfderivWithin_ne_zero_of_comp (c := ⟪Q - P, Q - P⟫_ℝ)
      ((hπ _).mdifferentiableAt (by simp)) ((hsm r hr).mdifferentiableWithinAt (by simp))
      (uniqueDiffOn_Icc zero_lt_one r hr) ?_ (inner_self_ne_zero.2 hne)
    have hd : HasDerivAt (fun r : ℝ => ⟪Q - P, P⟫_ℝ + r * ⟪Q - P, Q - P⟫_ℝ) ⟪Q - P, Q - P⟫_ℝ r := by
      simpa using ((hasDerivAt_id r).mul_const ⟪Q - P, Q - P⟫_ℝ).const_add ⟪Q - P, P⟫_ℝ
    have he : ∀ r ∈ Icc (0 : ℝ) 1, ((fun s => ⟪Q - P, pl (ret s)⟫_ℝ) ∘
        fun r : ℝ => j (par ((1 - r) • P + r • Q))) r = ⟪Q - P, P⟫_ℝ + r * ⟪Q - P, Q - P⟫_ℝ :=
      fun r hr => by
        rw [comp_apply, hpl r hr, ← real_inner_smul_right, ← inner_add_right]
        congr 1
        module
    exact hd.hasDerivWithinAt.congr he (he r hr)
  · have h2 : (1 - r) • P + r • Q = (1 - r') • P + r' • Q := by
      rw [← hpl r hr, ← hpl r' hr']
      exact congrArg (fun s => pl (ret s)) e
    have h3 : (r - r') • (Q - P) = 0 := by
      rw [← sub_eq_zero] at h2
      rw [← h2]
      module
    exact sub_eq_zero.1 ((smul_eq_zero.1 h3).resolve_right hne)
  · rw [(hj.isMarkedEmbedding univ).mem_boundary_iff, hc.mem_boundary_iff, hc.pl_par _ (hD r hr)]
    refine ⟨fun h => ?_, ?_⟩
    · by_contra h'
      rw [not_or] at h'
      exact h (hPQ r ⟨lt_of_le_of_ne hr.1 (Ne.symm h'.1), lt_of_le_of_ne hr.2 h'.2⟩)
    · rintro (rfl | rfl)
      · simpa using hP.2
      · simpa using hQ.2

end Segment

/-- The middles of the sides of a square in the plane. -/
def sideMiddle : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[0, 1 / 2], !₂[1 / 4, 0], !₂[3 / 4, 0], !₂[1 / 2, 1 / 2]]

/-- The barycentric coordinates of the middles of the sides. -/
theorem planeToTriangle_sideMiddle (i : Fin 4) :
    planeToTriangle (sideMiddle i) 0 = (![1 / 2, 3 / 4, 1 / 4, 0] : Fin 4 → ℝ) i ∧
    planeToTriangle (sideMiddle i) 1 = (![0, 1 / 4, 3 / 4, 1 / 2] : Fin 4 → ℝ) i ∧
    planeToTriangle (sideMiddle i) 2 = (![1 / 2, 0, 0, 1 / 2] : Fin 4 → ℝ) i := by
  fin_cases i <;> refine ⟨?_, ?_, ?_⟩ <;> simp [planeToTriangle, sideMiddle] <;> norm_num

/-- The middles of the sides lie on the boundary of the square. -/
theorem sideMiddle_mem (i : Fin 4) : sideMiddle i ∈ squarePlaneDomain \ openPlaneTriangle := by
  obtain ⟨h0, h1, h2⟩ := planeToTriangle_sideMiddle i
  refine ⟨⟨mem_idealTriangle_iff.2 ⟨fun k => ?_, ?_, fun k => ?_⟩, fun h => ?_⟩, fun h => ?_⟩
  · fin_cases k
    · exact h0 ▸ by fin_cases i <;> simp [div_nonneg]
    · exact h1 ▸ by fin_cases i <;> simp [div_nonneg]
    · exact h2 ▸ by fin_cases i <;> simp
  · rw [h0, h1, h2]
    fin_cases i <;> simp <;> norm_num
  · fin_cases k
    · exact h0 ▸ by fin_cases i <;> (simp; try norm_num)
    · exact h1 ▸ by fin_cases i <;> (simp; try norm_num)
    · exact h2 ▸ by fin_cases i <;> simp
  · have h0' := h0.symm.trans (congrFun h 0)
    have h2' := h2.symm.trans (congrFun h 2)
    fin_cases i <;> simp [splitPoint] at h0' h2'
    norm_num at h0'
  · have h0' := h 0
    have h1' := h 1
    have h2' := h 2
    rw [h0] at h0'
    rw [h1] at h1'
    rw [h2] at h2'
    fin_cases i <;> simp at h0' h1' h2'

variable {F : Type v} {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {E : Type t}
  {lam : IdealTriangulation S F E} {f₁ f₂ : F} {k₁ k₂ : Fin 3}

/-- **Straight arcs of a square.**  Two sides of the square, other than the second and the third,
are joined by an arc which meets the diagonal at its middle if it separates the sides and does not
meet it otherwise. -/
theorem exists_isArcs_square (h : lam.IsSmooth (𝓡∂ 2) o) (hf : f₁ ≠ f₂)
    (hd : lam.side f₁ k₁ = lam.side f₂ k₂)
    (hbase : ∀ p q : F × Fin 3, lam.side p.1 p.2 = lam.side q.1 q.2 → p = q ∨
      (p = (f₁, k₁) ∧ q = (f₂, k₂)) ∨ (p = (f₂, k₂) ∧ q = (f₁, k₁))) {i j : Fin 4} (hij : i ≠ j)
    (h12 : ¬ (i = 1 ∧ j = 2)) (h21 : ¬ (i = 2 ∧ j = 1)) :
    ∃ c : ℝ → S, RiseArcs.IsArcs (𝓡∂ 2) (fun _ : Fin 1 => c) ∧
      c 0 ∈ lam.edgeSet (squareEdge lam f₁ f₂ k₁ k₂ i) ∧
      c 1 ∈ lam.edgeSet (squareEdge lam f₁ f₂ k₁ k₂ j) ∧ ∀ r ∈ Icc (0 : ℝ) 1,
        (c r ∈ lam.edgeSet (lam.side f₁ k₁) ↔ ¬ (i < 2 ↔ j < 2) ∧ r = 1 / 2) := by
  obtain ⟨U, ret, lamQ, g₁, g₂, -, -, hsum, hres, hsm, hg₁, hg₂, hne, hF, hdU, hbU⟩ :=
    h.exists_isSummand_square hf hd hbase
  obtain ⟨par, pl, hc, hdiag, h0, h1, h2, h3⟩ := hsm.exists_isPlaneCoordinates_of_isSquareTable
    ⟨hne, hF, hdU, hbU, lamQ.side_surjective⟩
  have he₁ : ∀ (z : U) k, (z : S) ∈ lam.edgeSet (lam.side f₁ k) ↔
      z ∈ lamQ.edgeSet (lamQ.side g₁ k) :=
    fun z k => by rw [hres.mem_edgeSet_iff, ← hres.side_eq g₁ k, hg₁]
  have he₂ : ∀ (z : U) k, (z : S) ∈ lam.edgeSet (lam.side f₂ k) ↔
      z ∈ lamQ.edgeSet (lamQ.side g₂ k) :=
    fun z k => by rw [hres.mem_edgeSet_iff, ← hres.side_eq g₂ k, hg₂]
  have hside : ∀ i, (par (sideMiddle i) : S) ∈ lam.edgeSet (squareEdge lam f₁ f₂ k₁ k₂ i) := by
    intro i
    have hmid := planeToTriangle_sideMiddle i
    rw [← hc.pl_par _ (sideMiddle_mem i).1] at hmid
    fin_cases i
    · exact (he₁ _ _).2 ((h0 _).2 hmid.2.1)
    · exact (he₁ _ _).2 ((h1 _).2 ⟨hmid.2.2, by rw [hmid.1, hmid.2.1]; simp; norm_num⟩)
    · exact (he₂ _ _).2 ((h2 _).2 ⟨hmid.2.2, by rw [hmid.1, hmid.2.1]; simp; norm_num⟩)
    · exact (he₂ _ _).2 ((h3 _).2 hmid.1)
  obtain ⟨a0, a1, a2⟩ := planeToTriangle_sideMiddle i
  obtain ⟨b0, b1, b2⟩ := planeToTriangle_sideMiddle j
  have hseg : ∀ r ∈ Ioo (0 : ℝ) 1,
      (1 - r) • sideMiddle i + r • sideMiddle j ∈ openPlaneTriangle := by
    rintro r ⟨hr0, hr1⟩ k
    rw [planeToTriangle_combo _ _ (sub_add_cancel 1 r)]
    fin_cases k
    · show 0 < (1 - r) * planeToTriangle (sideMiddle i) 0 + r * planeToTriangle (sideMiddle j) 0
      rw [a0, b0]
      fin_cases i <;> fin_cases j <;> simp at hij h12 h21 ⊢ <;> linarith
    · show 0 < (1 - r) * planeToTriangle (sideMiddle i) 1 + r * planeToTriangle (sideMiddle j) 1
      rw [a1, b1]
      fin_cases i <;> fin_cases j <;> simp at hij h12 h21 ⊢ <;> linarith
    · show 0 < (1 - r) * planeToTriangle (sideMiddle i) 2 + r * planeToTriangle (sideMiddle j) 2
      rw [a2, b2]
      fin_cases i <;> fin_cases j <;> simp at hij h12 h21 ⊢ <;> linarith
  refine ⟨fun r => par ((1 - r) • sideMiddle i + r • sideMiddle j),
    isArcs_segment hsum hc (sideMiddle_mem i) (sideMiddle_mem j) hseg, by simpa using hside i,
    by simpa using hside j, fun r hr => ?_⟩
  rw [he₁, hdiag, hc.pl_par _
      (segment_mem hc.subset (sideMiddle_mem i).1 (sideMiddle_mem j).1 hseg hr),
    planeToTriangle_combo _ _ (sub_add_cancel 1 r), planeToTriangle_combo _ _ (sub_add_cancel 1 r),
    a0, a1, b0, b1]
  have hdiff : ∀ i : Fin 4, (![1 / 2, 3 / 4, 1 / 4, 0] : Fin 4 → ℝ) i =
      (![0, 1 / 4, 3 / 4, 1 / 2] : Fin 4 → ℝ) i + if i < 2 then 1 / 2 else -(1 / 2) := fun i => by
    fin_cases i
    · exact (by norm_num : (1 / 2 : ℝ) = 0 + 1 / 2)
    · exact (by norm_num : (3 / 4 : ℝ) = 1 / 4 + 1 / 2)
    · exact (by norm_num : (1 / 4 : ℝ) = 3 / 4 + -(1 / 2))
    · exact (by norm_num : (0 : ℝ) = 1 / 2 + -(1 / 2))
  rw [hdiff i, hdiff j]
  by_cases hi : i < 2 <;> by_cases hj : j < 2 <;>
    simp only [hi, hj, if_true, if_false, iff_true, not_true, false_and, iff_false,
      not_false_eq_true, true_and]
  · intro h
    linarith
  · constructor <;> intro h
    · linarith
    · rw [h]
      ring
  · constructor <;> intro h
    · linarith
    · rw [h]
      ring
  · intro h
    linarith

/-- A curve between two components of the boundary carries an arc with given states. -/
theorem exists_isSimpleArc_of_isArcs {n : ℕ} {c : ℝ → S}
    (hc : RiseArcs.IsArcs (𝓡∂ 2) fun _ : Fin 1 => c)
    (hne : connectedComponentIn ((𝓡∂ 2).boundary S) (c 0) ≠
      connectedComponentIn ((𝓡∂ 2).boundary S) (c 1)) {A B : Set S} (hA : c 0 ∈ A) (hB : c 1 ∈ B)
    (s t : Fin n) : ∃ V : FramedWeb (𝓡∂ 2) S n, V.IsSimpleArc A B s t ∧
      ∀ p ∈ V.carrier, ∃ r ∈ Icc (0 : ℝ) 1, c r = p.1 := by
  refine ⟨RiseArcs.riseWeb hc (isSeparated_of_ne (contDiffOn_const (c := (0 : ℝ))) hne)
    fun _ b => bif b then t else s, RiseArcs.isSimpleArc_riseWeb hc _ _ hA hB, fun p hp => ?_⟩
  obtain ⟨⟨i, -⟩⟩ | ⟨-, r, hr, rfl⟩ := (FramedWeb.mem_carrier_iff_of_frames_eq rfl).1 hp
  · exact i.elim0
  · exact ⟨r, hr, rfl⟩

/-- **The values of the arcs of a square.**  Every entry of the matrix of two sides of the square,
other than the second and the third, is the quantum trace of an arc between them. -/
theorem exists_isSimpleArc_square {n : ℕ} {R : Type*} [CommRing R] {w : Rˣ} [Fintype F]
    {Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
      (F : Type v) (E : Type t) [Fintype F] (lam : IdealTriangulation S F E),
      lam.IsSmooth (𝓡∂ 2) o → (StatedSLnSkein n o R (w ^ n) →ₐ[R] FockGoncharovTorus R w lam n)}
    (hn : 2 ≤ n) (hTr : IsSLnQuantumTrace n w Tr) (h : lam.IsSmooth (𝓡∂ 2) o) (hf : f₁ ≠ f₂)
    (hd : lam.side f₁ k₁ = lam.side f₂ k₂)
    (hbase : ∀ p q : F × Fin 3, lam.side p.1 p.2 = lam.side q.1 q.2 → p = q ∨
      (p = (f₁, k₁) ∧ q = (f₂, k₂)) ∨ (p = (f₂, k₂) ∧ q = (f₁, k₁))) {i j : Fin 4} (hij : i ≠ j)
    (h12 : ¬ (i = 1 ∧ j = 2)) (h21 : ¬ (i = 2 ∧ j = 1)) (s t : Fin n) :
    ∃ V : FramedWeb (𝓡∂ 2) S n, V.IsSimpleArc (lam.edgeSet (squareEdge lam f₁ f₂ k₁ k₂ i))
        (lam.edgeSet (squareEdge lam f₁ f₂ k₁ k₂ j)) s t ∧
      toFaceTorus n lam w (Tr S o F E lam h (StatedSLnSkein.mk o R (w ^ n) V)) =
        squareMatrix (faceFamily n w f₁) (faceFamily n w f₂) k₁ k₂ i j s t := by
  obtain ⟨c, hc, h0, h1, hdiag⟩ := exists_isArcs_square h hf hd hbase hij h12 h21
  have hbi := isBoundaryEdge_squareEdge hf hbase i
  have hbj := isBoundaryEdge_squareEdge hf hbase j
  have hne := squareEdge_injective hf hbase |>.ne hij
  obtain ⟨f, x, hx, hx₁, hx₂, hfi, hxi⟩ :=
    exists_squareEdge_eq (lam := lam) (k₁ := k₁) (k₂ := k₂) hf i
  obtain ⟨g, y, hy, hy₁, hy₂, hgj, hyj⟩ :=
    exists_squareEdge_eq (lam := lam) (k₁ := k₁) (k₂ := k₂) hf j
  rw [hx] at h0 hbi hne ⊢
  rw [hy] at h1 hbj hne ⊢
  have hface : f = g → (i < 2 ↔ j < 2) → ∃ V : FramedWeb (𝓡∂ 2) S n,
      V.IsSimpleArc (lam.edgeSet (lam.side f x)) (lam.edgeSet (lam.side g y)) s t ∧
      toFaceTorus n lam w (Tr S o F E lam h (StatedSLnSkein.mk o R (w ^ n) V)) =
        arcMatrix (faceFamily n w f) x y s t := by
    rintro rfl hij'
    obtain ⟨V, hV, hcar⟩ := exists_isSimpleArc_of_isArcs hc
      (connectedComponentIn_ne hbi hbj hne h0 h1) h0 h1 s t
    refine ⟨V, hV, toFaceTorus_mk_of_isSimpleArc_face hn hTr h hf hd hbase
      (fun e => hne (congrArg _ e)) hbi hbj hV fun p hp hp' => ?_⟩
    obtain ⟨r, hr, e⟩ := hcar p hp
    exact ((hdiag r hr).1 (e ▸ hp')).1 hij'
  unfold squareMatrix
  simp only [← hxi, ← hyj]
  by_cases hi : i < 2 <;> by_cases hj : j < 2 <;> simp only [hi, hj, if_true, if_false] at hfi hgj ⊢
  · exact hfi ▸ hface (hfi.trans hgj.symm) (iff_of_true hi hj)
  · subst hfi hgj
    exact exists_isSimpleArc_cross hn hTr h hf hd hbase hc (fun r hr => (hdiag r hr).trans
      (and_iff_right fun e => hj (e.1 hi))) (fun e => hx₁ (by rw [e])) (fun e => hy₂ (by rw [e]))
      h0 h1 s t
  · subst hfi hgj
    exact exists_isSimpleArc_cross hn hTr h hf.symm hd.symm
      (fun p q e => (hbase p q e).imp_right Or.symm) hc
      (fun r hr => hd ▸ (hdiag r hr).trans (and_iff_right fun e => hi (e.2 hj)))
      (fun e => hx₂ (by rw [e])) (fun e => hy₁ (by rw [e])) h0 h1 s t
  · exact hfi ▸ hface (hfi.trans hgj.symm) (iff_of_false hi hj)

end FurtherTheorems.QuantumTraceNaturality
