/-
The torsion of a flat connection on a triangulation does not depend on the frames.
-/
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Torsion

/-!
# A change of the frames

Two systems of frames of a connection on the same triangulation differ by orthogonal matrices.
The change conjugates the coboundaries and the Laplacians of the cochain complex, and carries
the harmonic cocycles of bases of the cohomology, read in the first frames, to harmonic cocycles
of the same bases read in the second frames, with the same torsion of the cochain complex.  So
the torsion of a flat connection computed on a triangulation does not depend on the system of
frames on that triangulation.
-/

namespace Gauge

open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator

open IsReidemeisterTorsion

set_option maxSynthPendingDepth 3

namespace IsReidemeisterTorsion

section Matrices

variable {N r : ℕ} {R : Type*} [CommRing R]

/-- A change of the frames by orthogonal matrices conjugates the Laplacians by the block
diagonal matrices. -/
theorem laplacian_frameChange (F : Finset (Finset (Fin N)))
    (g g' : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r) (Fin r) R)
    (P : Finset (Fin N) → Matrix (Fin r) (Fin r) R) (hP : ∀ s ∈ F, (P s)ᵀ * P s = 1)
    (hg : ∀ s ∈ F, ∀ s' ∈ F, s ⊆ s' → g' s s' = (P s')ᵀ * g s s' * P s) (q : ℕ) :
    laplacian F g' q = (frameChange F P q)ᵀ * laplacian F g q * frameChange F P q := by
  have h1 : ∀ q, (frameChange F P q)ᵀ * frameChange F P q = 1 :=
    frameChange_transpose_mul_self F P hP
  have h2 : ∀ q, frameChange F P q * (frameChange F P q)ᵀ = 1 := fun q =>
    mul_eq_one_comm.1 (h1 q)
  unfold laplacian
  rw [coboundary_frameChange F g g' P hg (q + 1) q, coboundary_frameChange F g g' P hg q (q - 1)]
  exact conj_laplacian_aux _ _ _ _ _ (h2 (q + 1)) (h2 (q - 1))

/-- A change of the frames by orthogonal matrices, with the cocycles read in the new frames,
does not change the determinants of which the torsion is made. -/
theorem det_frameChange_mul {k : ℕ} (F : Finset (Finset (Fin N)))
    (g g' : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r) (Fin r) R)
    (P : Finset (Fin N) → Matrix (Fin r) (Fin r) R) (hP : ∀ s ∈ F, (P s)ᵀ * P s = 1)
    (hg : ∀ s ∈ F, ∀ s' ∈ F, s ⊆ s' → g' s s' = (P s')ᵀ * g s s' * P s) (q : ℕ)
    (Z : Matrix (Face F q × Fin r) (Fin k) R) :
    (laplacian F g' q + (frameChange F P q)ᵀ * Z * ((frameChange F P q)ᵀ * Z)ᵀ).det =
        (laplacian F g q + Z * Zᵀ).det ∧
      (((frameChange F P q)ᵀ * Z)ᵀ * ((frameChange F P q)ᵀ * Z)).det = (Zᵀ * Z).det := by
  have h1 : (frameChange F P q)ᵀ * frameChange F P q = 1 :=
    frameChange_transpose_mul_self F P hP q
  have h2 : frameChange F P q * (frameChange F P q)ᵀ = 1 := mul_eq_one_comm.1 h1
  constructor
  · have key : laplacian F g' q + (frameChange F P q)ᵀ * Z * ((frameChange F P q)ᵀ * Z)ᵀ =
        (frameChange F P q)ᵀ * (laplacian F g q + Z * Zᵀ) * frameChange F P q := by
      rw [laplacian_frameChange F g g' P hP hg q, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.mul_add, Matrix.add_mul]
      simp only [Matrix.mul_assoc]
    rw [key, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, h1,
      Matrix.det_one, one_mul]
  · rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (frameChange F P q), h2, Matrix.one_mul]

/-- A change of the frames by orthogonal matrices, with the cocycles read in the new frames,
does not change the torsion of the cochain complex. -/
theorem value_frameChange_mul {k : ℕ → ℕ} (F : Finset (Finset (Fin N)))
    (g g' : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r) (Fin r) ℝ)
    (P : Finset (Fin N) → Matrix (Fin r) (Fin r) ℝ) (hP : ∀ s ∈ F, (P s)ᵀ * P s = 1)
    (hg : ∀ s ∈ F, ∀ s' ∈ F, s ⊆ s' → g' s s' = (P s')ᵀ * g s s' * P s)
    (Z : ∀ q, Matrix (Face F q × Fin r) (Fin (k q)) ℝ) :
    value F g' (fun q => (frameChange F P q)ᵀ * Z q) = value F g Z := by
  unfold value
  refine Finset.prod_congr rfl fun q _ => ?_
  obtain ⟨e1, e2⟩ := det_frameChange_mul F g g' P hP hg q (Z q)
  rw [e1, e2]

/-- The entries of a cochain read in the changed frames. -/
theorem frameChange_transpose_mul_apply {k : ℕ} (F : Finset (Finset (Fin N)))
    (P : Finset (Fin N) → Matrix (Fin r) (Fin r) R) (q : ℕ)
    (Z : Matrix (Face F q × Fin r) (Fin k) R) (a : Face F q) (i : Fin r) (j : Fin k) :
    ((frameChange F P q)ᵀ * Z) (a, i) j = ∑ l, P a.1 l i * Z (a, l) j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, frameChange, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ a) h

end Matrices

section Comparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} {r : ℕ}
  {A : Connection I M G} {T : TriangulationB M}
  {e e' : Finset (Fin T.numVertices) → Fin r → M → 𝔸}
  {P : Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ}

/-- **The comparison in other frames.**  If the cochain `c` corresponds to a family of forms in
the frames `e`, and `e' s j = ∑ i, P s i j • e s i` with orthogonal matrices `P s`, then the
cochain with the coordinates `(P s)ᵀ c s` corresponds to the same forms in the frames `e'`. -/
theorem IsDeRhamCocycle.changeFrames (he : ∀ s ∈ faces T, ∀ j, e' s j = ∑ i, P s i j • e s i)
    (hP : ∀ s ∈ faces T, P s * (P s)ᵀ = 1) {p q : ℕ}
    {η : Finset (Fin T.numVertices) → (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸}
    {c : Finset (Fin T.numVertices) → Fin r → ℝ} (hc : IsDeRhamCocycle A T e p q η c) :
    IsDeRhamCocycle A T e' p q η (fun s i => ∑ l, P s l i * c s l) := by
  induction p generalizing q with
  | zero =>
    intro s hs hcard x hx
    rw [hc s hs hcard x hx]
    have h1 : ∀ j, e' s j x = ∑ i, P s i j • e s i x := fun j => by
      rw [he s hs j]
      simp
    simp_rw [h1, Finset.smul_sum, smul_smul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    rw [Finset.sum_comm]
    have h2 := congrFun (congrFun (hP s hs) i)
    calc c s i = ∑ l, (if i = l then 1 else 0) * c s l := by simp
      _ = ∑ l, (∑ j, P s i j * P s l j) * c s l := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Matrix.one_apply, ← h2 l, Matrix.mul_apply]
        simp only [Matrix.transpose_apply]
      _ = ∑ l, ∑ j, P s l j * c s l * P s i j := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
  | succ p ih =>
    obtain ⟨θ, hθ, hrec⟩ := hc
    exact ⟨θ, hθ, ih hrec⟩

variable {g g' : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ}
  {k : ℕ → ℕ} {h : ∀ q, Module.Basis (Fin (k q)) ℝ (A.twistedCohomology q)}
  {Z : ∀ q, Matrix (Face (faces T) q × Fin r) (Fin (k q)) ℝ}

/-- **The harmonic cocycles in other frames.**  If the columns of `Z q` are the harmonic
cocycles of the bases `h` in the frames `e`, with the transition matrices `g`, and
`e' s j = ∑ i, P s i j • e s i`, `g' s s' = (P s')ᵀ * g s s' * P s` with orthogonal matrices
`P s`, then the same cocycles read in the frames `e'` are the harmonic cocycles of the bases
`h` in the frames `e'`. -/
theorem IsHarmonicBasis.changeFrames (he : ∀ s ∈ faces T, ∀ j, e' s j = ∑ i, P s i j • e s i)
    (hP : ∀ s ∈ faces T, (P s)ᵀ * P s = 1)
    (hg : ∀ s ∈ faces T, ∀ s' ∈ faces T, s ⊆ s' → g' s s' = (P s')ᵀ * g s s' * P s)
    (hZ : IsHarmonicBasis A T e g h Z) :
    IsHarmonicBasis A T e' g' h (fun q => (frameChange (faces T) P q)ᵀ * Z q) := by
  have h1 : ∀ q, (frameChange (faces T) P q)ᵀ * frameChange (faces T) P q = 1 :=
    frameChange_transpose_mul_self (faces T) P hP
  have h2 : ∀ q, frameChange (faces T) P q * (frameChange (faces T) P q)ᵀ = 1 := fun q =>
    mul_eq_one_comm.1 (h1 q)
  have hP' : ∀ s ∈ faces T, P s * (P s)ᵀ = 1 := fun s hs => mul_eq_one_comm.1 (hP s hs)
  intro q
  obtain ⟨hc, hrep⟩ := hZ q
  refine ⟨fun p => ⟨?_, ?_⟩, fun j => ?_⟩
  · rw [coboundary_frameChange (faces T) g g' P hg p q, Matrix.mul_assoc, ← Matrix.mul_assoc
      (frameChange (faces T) P q), h2 q, Matrix.one_mul, Matrix.mul_assoc, (hc p).1,
      Matrix.mul_zero]
  · rw [coboundary_frameChange (faces T) g g' P hg q p, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc (frameChange (faces T) P q), h2 q, Matrix.one_mul, (hc p).2,
      Matrix.mul_zero]
  · obtain ⟨η, hη1, hη2⟩ := hrep j
    refine ⟨η, hη1, ?_⟩
    have h3 := hη2.changeFrames he hP'
    convert h3 using 1
    funext s i
    by_cases hs : s ∈ faces T ∧ s.card = q + 1
    · simp only [dif_pos hs]
      exact frameChange_transpose_mul_apply (faces T) P q (Z q) ⟨s, hs⟩ i j
    · simp [hs]

/-- **The torsion of the cochain complex does not depend on the frames.**  Let `Z` be the
harmonic cocycles of the bases `h` for a system of frames on a triangulation.  Every system of
frames on that triangulation has harmonic cocycles of the bases `h` with the same determinants
`det (Δ_q + Z_q Z_qᵀ)` and `det (Z_qᵀ Z_q)`, and so with the same torsion of the cochain
complex. -/
theorem IsFrameSystem.exists_isHarmonicBasis {B : LinearMap.BilinForm ℝ 𝔸}
    (hFS : IsFrameSystem A B T e g) (hFS' : IsFrameSystem A B T e' g')
    (hZ : IsHarmonicBasis A T e g h Z) :
    ∃ Z' : ∀ q, Matrix (Face (faces T) q × Fin r) (Fin (k q)) ℝ,
      IsHarmonicBasis A T e' g' h Z' ∧
      (∀ q, (laplacian (faces T) g' q + Z' q * (Z' q)ᵀ).det =
          (laplacian (faces T) g q + Z q * (Z q)ᵀ).det ∧
        ((Z' q)ᵀ * Z' q).det = ((Z q)ᵀ * Z q).det) ∧
      value (faces T) g' Z' = value (faces T) g Z := by
  obtain ⟨P, he, hP, hg⟩ := hFS.exists_orthogonal_change hFS'
  exact ⟨fun q => (frameChange (faces T) P q)ᵀ * Z q, hZ.changeFrames he hP hg,
    fun q => det_frameChange_mul (faces T) g g' P hP hg q (Z q),
    value_frameChange_mul (faces T) g g' P hP hg Z⟩

end Comparison

end IsReidemeisterTorsion

end Gauge
