/-
Systems of frames of a connection on a triangulation.
-/
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Value
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Sections
import Canon.Lemmas.Gauge.SpecialUnitary

/-!
# Systems of frames

Lemmas on the systems of frames `Gauge.IsReidemeisterTorsion.IsFrameSystem` of a connection on a
triangulation: coordinates in an orthonormal frame, the change of frames by orthogonal matrices,
the cocycle property of the transition matrices, and the form `-Re tr (X Y)` on the Lie algebra
of `SU(n)`.
-/

namespace Gauge

open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

namespace IsReidemeisterTorsion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} {r : ℕ}

/-- The inner product of two real combinations of vectors that are orthonormal for the bilinear
form `B`. -/
theorem bilin_sum_smul_sum_smul {B : LinearMap.BilinForm ℝ 𝔸} {u : Fin r → 𝔸}
    (hu : ∀ i j, B (u i) (u j) = if i = j then 1 else 0) (c d : Fin r → ℝ) :
    B (∑ i, c i • u i) (∑ l, d l • u l) = ∑ i, c i * d i := by
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hu,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The coordinates of a real combination of vectors that are orthonormal for the bilinear form
`B`. -/
theorem bilin_sum_smul {B : LinearMap.BilinForm ℝ 𝔸} {u : Fin r → 𝔸}
    (hu : ∀ i j, B (u i) (u j) = if i = j then 1 else 0) (c : Fin r → ℝ) (i : Fin r) :
    B (u i) (∑ l, c l • u l) = c i := by
  simp only [map_sum, map_smul, smul_eq_mul, hu, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

/-- The value of the form `-Re tr (X Y)`. -/
theorem traceForm_apply {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ) :
    traceForm n X Y = -(X * Y).trace.re :=
  rfl

/-- On skew-Hermitian matrices the trace of a product is real, so that `-tr (X Y)` is the value
of the form `-Re tr (X Y)`. -/
theorem ofReal_traceForm_apply {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℂ} (hX : Xᴴ = -X)
    (hY : Yᴴ = -Y) : ((traceForm n X Y : ℝ) : ℂ) = -(X * Y).trace := by
  have h1 : (starRingEnd ℂ) (X * Y).trace = (X * Y).trace := by
    have h := Matrix.trace_conjTranspose (X * Y)
    rw [Matrix.conjTranspose_mul, hX, hY, neg_mul_neg, Matrix.trace_mul_comm] at h
    exact h.symm
  rw [traceForm_apply, Complex.ofReal_neg, Complex.conj_eq_iff_re.1 h1]

/-- The elements of the real span of the Lie algebra of `SU(n)` are skew-Hermitian of trace
zero. -/
theorem conjTranspose_eq_neg_of_mem_span_lieAlgebra {n : ℕ} {Y : Matrix (Fin n) (Fin n) ℂ}
    (h : Y ∈ Submodule.span ℝ (lieAlgebra (Matrix.specialUnitaryGroup (Fin n) ℂ))) :
    Yᴴ = -Y ∧ Y.trace = 0 := by
  refine Submodule.span_induction (p := fun Y _ => Yᴴ = -Y ∧ Y.trace = 0) ?_ ?_ ?_ ?_ h
  · intro Y hY
    exact (mem_lieAlgebra_specialUnitaryGroup_iff Y).1 hY
  · simp
  · rintro Y Z - - ⟨hY1, hY2⟩ ⟨hZ1, hZ2⟩
    refine ⟨?_, ?_⟩
    · rw [Matrix.conjTranspose_add, hY1, hZ1]; abel
    · rw [Matrix.trace_add, hY2, hZ2, add_zero]
  · rintro a Y - ⟨hY1, hY2⟩
    refine ⟨?_, ?_⟩
    · simp [Matrix.conjTranspose_smul, hY1]
    · simp [Matrix.trace_smul, hY2]

section Frames

variable {A : Connection I M G} {B : LinearMap.BilinForm ℝ 𝔸} {T : TriangulationB M}
  {e e' : Finset (Fin T.numVertices) → Fin r → M → 𝔸}
  {g g' : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ}

/-- The sections of a system of frames are parallel sections over the open stars. -/
theorem IsFrameSystem.mem_parallelSections (hFS : IsFrameSystem A B T e g)
    {s : Finset (Fin T.numVertices)} (hs : s ∈ faces T) (i : Fin r) :
    e s i ∈ parallelSections A (openStarB T s) := by
  rw [← (hFS.1 s hs).2.1]
  exact Submodule.subset_span ⟨i, rfl⟩

/-- The sections of a system of frames vanish outside their open stars. -/
theorem IsFrameSystem.apply_of_notMem (hFS : IsFrameSystem A B T e g)
    {s : Finset (Fin T.numVertices)} (hs : s ∈ faces T) (i : Fin r) {x : M}
    (hx : x ∉ openStarB T s) : e s i x = 0 :=
  ((hFS.mem_parallelSections hs i) x).1 hx

/-- The coordinates, in a system of frames, of a parallel section over the open star of a
face. -/
theorem IsFrameSystem.exists_coordinates (hFS : IsFrameSystem A B T e g)
    {s : Finset (Fin T.numVertices)} (hs : s ∈ faces T) {f : M → 𝔸}
    (hf : f ∈ parallelSections A (openStarB T s)) : ∃ c : Fin r → ℝ, f = ∑ j, c j • e s j := by
  rw [← (hFS.1 s hs).2.1] at hf
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hf
  exact ⟨c, hc.symm⟩

/-- Two systems of frames of a connection on the same triangulation have the same rank, when
the triangulation has a face: the rank of the parallel sections over the open star of the
face. -/
theorem IsFrameSystem.rank_eq {r' : ℕ} {e₁ : Finset (Fin T.numVertices) → Fin r' → M → 𝔸}
    {g₁ : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r') (Fin r') ℝ}
    (hFS : IsFrameSystem A B T e g) (hFS' : IsFrameSystem A B T e₁ g₁)
    {s : Finset (Fin T.numVertices)} (hs : s ∈ faces T) : r = r' := by
  have h1 := finrank_span_eq_card (hFS.1 s hs).1
  have h2 := finrank_span_eq_card (hFS'.1 s hs).1
  rw [(hFS.1 s hs).2.1, Fintype.card_fin] at h1
  rw [(hFS'.1 s hs).2.1, Fintype.card_fin] at h2
  exact h1.symm.trans h2

/-- Two systems of frames of a connection on the same triangulation differ by orthogonal
matrices `P s`: `e' s j = ∑ i, P s i j • e s i`, and their transition matrices are conjugate by
them: `g' s s' = (P s')ᵀ * g s s' * P s`. -/
theorem IsFrameSystem.exists_orthogonal_change (hFS : IsFrameSystem A B T e g)
    (hFS' : IsFrameSystem A B T e' g') :
    ∃ P : Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ,
      (∀ s ∈ faces T, ∀ j, e' s j = ∑ i, P s i j • e s i) ∧
      (∀ s ∈ faces T, (P s)ᵀ * P s = 1) ∧
      ∀ s ∈ faces T, ∀ s' ∈ faces T, s ⊆ s' → g' s s' = (P s')ᵀ * g s s' * P s := by
  -- the frames span the parallel sections and are orthonormal, with transition matrices
  have he := fun s hs => (hFS.1 s hs).2
  have hg := hFS.2
  have he' := fun s hs => (hFS'.1 s hs).2
  have hg' := hFS'.2
  -- the matrices of the change of frames
  have hP : ∀ s : Finset (Fin T.numVertices), ∃ P : Matrix (Fin r) (Fin r) ℝ,
      s ∈ faces T → ∀ j, e' s j = ∑ i, P i j • e s i := by
    intro s
    by_cases hs : s ∈ faces T
    · have hmem : ∀ j, e' s j ∈ Submodule.span ℝ (Set.range (e s)) := by
        intro j
        rw [(he s hs).1, ← (he' s hs).1]
        exact Submodule.subset_span ⟨j, rfl⟩
      choose c hc using fun j => (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hmem j)
      exact ⟨Matrix.of fun i j => c j i, fun _ j => (hc j).symm⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose P hP using hP
  have hPx : ∀ s ∈ faces T, ∀ j x, e' s j x = ∑ i, P s i j • e s i x := by
    intro s hs j x
    rw [hP s hs j]
    simp
  -- they are orthogonal
  have horth : ∀ s ∈ faces T, (P s)ᵀ * P s = 1 := by
    intro s hs
    obtain ⟨x, hx⟩ := openStar_nonempty T hs
    ext j k
    have h1 := (he' s hs).2 x hx j k
    rw [hPx s hs k x, hPx s hs j x, bilin_sum_smul_sum_smul ((he s hs).2 x hx)] at h1
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa only [Matrix.transpose_apply] using h1
  -- the transition matrices are conjugate
  have hconj : ∀ s ∈ faces T, ∀ s' ∈ faces T, s ⊆ s' → g' s s' = (P s')ᵀ * g s s' * P s := by
    intro s hs s' hs' hsub
    obtain ⟨x, hx⟩ := openStar_nonempty T hs'
    have hxs : x ∈ openStarB T s := openStar_anti T hsub hx
    have hu := (he s' hs').2 x hx
    have key : P s' * g' s s' = g s s' * P s := by
      ext k j
      have e1 : e' s j x = ∑ l, (P s' * g' s s') l j • e s' l x := by
        rw [hg' s hs s' hs' hsub x hx j]
        simp_rw [hPx s' hs', Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by rw [mul_comm]
      have e2 : e' s j x = ∑ l, (g s s' * P s) l j • e s' l x := by
        rw [hPx s hs j x]
        simp_rw [hg s hs s' hs' hsub x hx, Finset.smul_sum, smul_smul, Matrix.mul_apply,
          Finset.sum_smul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by rw [mul_comm]
      have e3 := bilin_sum_smul hu (fun l => (P s' * g' s s') l j) k
      have e4 := bilin_sum_smul hu (fun l => (g s s' * P s) l j) k
      rw [← e1] at e3
      rw [← e2] at e4
      exact e3.symm.trans e4
    calc g' s s' = ((P s')ᵀ * P s') * g' s s' := by rw [horth s' hs', Matrix.one_mul]
      _ = (P s')ᵀ * g s s' * P s := by rw [Matrix.mul_assoc, key, Matrix.mul_assoc]
  exact ⟨P, hP, horth, hconj⟩

/-- Two systems of frames of a connection on the same triangulation have transition matrices
that are conjugate by orthogonal matrices `P s`: `g' s s' = (P s')ᵀ * g s s' * P s`. -/
theorem IsFrameSystem.exists_orthogonal (hFS : IsFrameSystem A B T e g)
    (hFS' : IsFrameSystem A B T e' g') :
    ∃ P : Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ,
      (∀ s ∈ faces T, (P s)ᵀ * P s = 1) ∧
      ∀ s ∈ faces T, ∀ s' ∈ faces T, s ⊆ s' → g' s s' = (P s')ᵀ * g s s' * P s := by
  obtain ⟨P, -, h1, h2⟩ := hFS.exists_orthogonal_change hFS'
  exact ⟨P, h1, h2⟩

/-- For a fixed triangulation the torsion of an acyclic complex does not depend on the frames:
two systems of frames of a connection on the same triangulation, with their transition matrices
`g` and `g'`, give the same value. -/
theorem IsFrameSystem.value_eq (hFS : IsFrameSystem A B T e g)
    (hFS' : IsFrameSystem A B T e' g') :
    value (k := 0) (faces T) g' 0 = value (k := 0) (faces T) g 0 := by
  obtain ⟨P, horth, hconj⟩ := hFS.exists_orthogonal hFS'
  exact value_frameChange (faces T) g g' P horth hconj

/-- For a fixed triangulation the determinants of the combinatorial Laplacians do not depend on
the frames; in particular whether the cochain complex is acyclic does not. -/
theorem IsFrameSystem.det_laplacian_eq (hFS : IsFrameSystem A B T e g)
    (hFS' : IsFrameSystem A B T e' g') (q : ℕ) :
    (laplacian (faces T) g' q).det = (laplacian (faces T) g q).det := by
  obtain ⟨P, horth, hconj⟩ := hFS.exists_orthogonal hFS'
  exact det_laplacian_frameChange (faces T) g g' P horth hconj q

/-- The transition matrices of a system of frames have the cocycle property: restricting from a
face `s` to a face `s'` and then to a face `s''` is restricting from `s` to `s''`. -/
theorem IsFrameSystem.mul_eq (hFS : IsFrameSystem A B T e g)
    {s s' s'' : Finset (Fin T.numVertices)} (hs : s ∈ faces T) (hs' : s' ∈ faces T)
    (hs'' : s'' ∈ faces T) (h : s ⊆ s') (h' : s' ⊆ s'') : g s' s'' * g s s' = g s s'' := by
  obtain ⟨x, hx⟩ := openStar_nonempty T hs''
  have hx' : x ∈ openStarB T s' := openStar_anti T h' hx
  ext i j
  have h1 := hFS.2 s hs s'' hs'' (h.trans h') x hx j
  have h2 := hFS.2 s hs s' hs' h x hx' j
  have h3 := fun l => hFS.2 s' hs' s'' hs'' h' x hx l
  have hon := (hFS.1 s'' hs'').2.2 x hx
  have c1 := bilin_sum_smul hon (fun i => g s s'' i j) i
  have c2 := bilin_sum_smul hon (fun i => (g s' s'' * g s s') i j) i
  have h4 : e s j x = ∑ k, (g s' s'' * g s s') k j • e s'' k x := by
    rw [h2]
    simp only [h3, Finset.smul_sum, Matrix.mul_apply, Finset.sum_smul, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [mul_comm]
  rw [← h1] at c1
  rw [← h4] at c2
  exact c2.symm.trans c1

/-- The coboundaries of the cochain complex of a system of frames compose to zero. -/
theorem IsFrameSystem.coboundary_mul_coboundary (hFS : IsFrameSystem A B T e g) (q : ℕ) :
    coboundary (faces T) g (q + 2) (q + 1) * coboundary (faces T) g (q + 1) q = 0 :=
  IsReidemeisterTorsion.coboundary_mul_coboundary (faces T) g
    (fun s hs t hts ht => mem_faces.2 (T.down_closed s (mem_faces.1 hs) t hts ht))
    (fun _ hs _ hs' _ hs'' h h' => hFS.mul_eq hs hs' hs'' h h') q

end Frames

end IsReidemeisterTorsion

end Gauge
