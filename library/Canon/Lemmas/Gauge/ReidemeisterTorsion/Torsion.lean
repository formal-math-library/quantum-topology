/-
The torsion of a flat connection in bases of its cohomology: first properties.
-/
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Comparison
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Harmonic
import Mathlib.LinearAlgebra.Matrix.Basis

/-!
# The torsion of a flat connection in bases of its cohomology

Lemmas on the predicate `Gauge.IsReidemeisterTorsion`: the group is a compact group of unitary
matrices, the form is an invariant inner product on its Lie algebra and the connection is flat,
the torsion is positive, it is computed on a triangulation
with frames and harmonic cocycles, it changes with the bases of the cohomology as the coefficient
of an element of the line `⊗_q (det H^q) ^ ((-1) ^ q)`, and when the cohomology vanishes it is
the product of the powers of the determinants of the Laplacians.
-/

namespace Gauge

open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator

open IsReidemeisterTorsion

set_option maxSynthPendingDepth 3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {r : ℕ} {k : ℕ → ℕ}

section Harmonic

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {A : Connection I M G} {h h' : ∀ q, Module.Basis (Fin (k q)) ℝ (A.twistedCohomology q)}
  {T : TriangulationB M} {e : Finset (Fin T.numVertices) → Fin r → M → 𝔸}
  {g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ}
  {Z : ∀ q, Matrix (Face (faces T) q × Fin r) (Fin (k q)) ℝ}

/-- The harmonic cocycles are in the kernel of the Laplacians. -/
theorem IsReidemeisterTorsion.IsHarmonicBasis.laplacian_mul (hZ : IsHarmonicBasis A T e g h Z)
    (q : ℕ) : laplacian (faces T) g q * Z q = 0 := by
  unfold laplacian
  rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, ((hZ q).1 (q + 1)).1,
    ((hZ q).1 (q - 1)).2, Matrix.mul_zero, Matrix.mul_zero, add_zero]

/-- When the cohomology has the empty bases, the condition on the harmonic cocycles is empty. -/
theorem IsReidemeisterTorsion.isHarmonicBasis_of_isEmpty (hk : ∀ q, IsEmpty (Fin (k q)))
    (A : Connection I M G) (T : TriangulationB M) (e : Finset (Fin T.numVertices) → Fin r → M → 𝔸)
    (g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ)
    (h : ∀ q, Module.Basis (Fin (k q)) ℝ (A.twistedCohomology q))
    (Z : ∀ q, Matrix (Face (faces T) q × Fin r) (Fin (k q)) ℝ) : IsHarmonicBasis A T e g h Z := by
  intro q
  have := hk q
  exact ⟨fun p => ⟨Matrix.ext fun a j => isEmptyElim j, Matrix.ext fun a j => isEmptyElim j⟩,
    fun j => isEmptyElim j⟩

/-- The harmonic cocycles of other bases of the cohomology: if the columns of `Z q` are the
harmonic cocycles of the classes `h q j`, the columns of `Z q * P q`, where `P q` is the matrix
of the basis `h' q` in the basis `h q`, are the harmonic cocycles of the classes `h' q j`. -/
theorem IsReidemeisterTorsion.IsHarmonicBasis.mul_toMatrix (hZ : IsHarmonicBasis A T e g h Z)
    (h' : ∀ q, Module.Basis (Fin (k q)) ℝ (A.twistedCohomology q)) :
    IsHarmonicBasis A T e g h' (fun q => Z q * (h q).toMatrix (h' q)) := by
  intro q
  obtain ⟨hc, hrep⟩ := hZ q
  refine ⟨fun p => ⟨?_, ?_⟩, fun j => ?_⟩
  · rw [← Matrix.mul_assoc, (hc p).1, Matrix.zero_mul]
  · rw [← Matrix.mul_assoc, (hc p).2, Matrix.zero_mul]
  · choose η hη1 hη2 using hrep
    refine ⟨∑ i, (h q).toMatrix (h' q) i j • η i, ?_, ?_⟩
    · have h1 : (Submodule.Quotient.mk (∑ i, (h q).toMatrix (h' q) i j • η i) :
          A.twistedCohomology q) =
          ∑ i, (h q).toMatrix (h' q) i j • (Submodule.Quotient.mk (η i) : A.twistedCohomology q) :=
        map_sum (Submodule.mkQ _) _ _
      rw [h1]
      simp only [hη1]
      exact (h q).sum_toMatrix_smul_self (h' q) j
    · have h2 := IsDeRhamCocycle.sum (A := A) (T := T) (e := e) (p := q) (q := 0) Finset.univ
        (η := fun i _ => (h q).toMatrix (h' q) i j • (η i).1.1)
        (c := fun i => (h q).toMatrix (h' q) i j • fun s i' =>
          if hs : s ∈ faces T ∧ s.card = q + 1 then Z q (⟨s, hs⟩, i') i else 0)
        (fun i _ => (hη2 i).smul ((h q).toMatrix (h' q) i j))
      convert h2 using 1
      · funext s
        simp
      · funext s i'
        by_cases hs : s ∈ faces T ∧ s.card = q + 1
        · simp [hs, Matrix.mul_apply, mul_comm]
        · simp [hs]

end Harmonic

variable {n : ℕ} {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)} {A : Connection I M G}
  {B : LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℂ)}
  {h h' : ∀ q, Module.Basis (Fin (k q)) ℝ (A.twistedCohomology q)}

/-- The group of a connection with a torsion is a group of unitary matrices. -/
theorem IsReidemeisterTorsion.le_unitaryGroup {t : ℝ} (ht : IsReidemeisterTorsion A B h t) :
    G ≤ Matrix.unitaryGroup (Fin n) ℂ :=
  ht.1

/-- The group of a connection with a torsion is compact. -/
theorem IsReidemeisterTorsion.isCompact {t : ℝ} (ht : IsReidemeisterTorsion A B h t) :
    IsCompact (G : Set (Matrix (Fin n) (Fin n) ℂ)) :=
  ht.2.1

/-- The form of a connection with a torsion is an invariant inner product on the Lie algebra
of its group. -/
theorem IsReidemeisterTorsion.isInvariantInnerProduct {t : ℝ}
    (ht : IsReidemeisterTorsion A B h t) : IsInvariantInnerProduct G B :=
  ht.2.2.1

/-- A connection with a torsion is flat. -/
theorem IsReidemeisterTorsion.isFlat {t : ℝ} (ht : IsReidemeisterTorsion A B h t) :
    A.IsFlat :=
  ht.2.2.2.1

/-- A torsion is computed on a triangulation with a system of frames and the harmonic cocycles
of the bases, which are independent and span the harmonic cochains. -/
theorem IsReidemeisterTorsion.exists_eq_value {t : ℝ} (ht : IsReidemeisterTorsion A B h t) :
    ∃ (r : ℕ) (T : TriangulationB M)
      (e : Finset (Fin T.numVertices) → Fin r → M → Matrix (Fin n) (Fin n) ℂ)
      (g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ)
      (Z : ∀ q, Matrix (Face (faces T) q × Fin r) (Fin (k q)) ℝ),
      IsFrameSystem A B T e g ∧ IsHarmonicBasis A T e g h Z ∧
        (∀ q, (laplacian (faces T) g q + Z q * (Z q)ᵀ).det ≠ 0 ∧ ((Z q)ᵀ * Z q).det ≠ 0) ∧
        t = value (faces T) g Z :=
  ht.2.2.2.2

/-- **The torsion computed on a triangulation.**  For a flat connection of a compact group of
unitary matrices and an invariant inner product `B` of its Lie algebra, a triangulation with a
system of frames orthonormal for `B` and harmonic cocycles of the bases that are independent and
span the harmonic cochains gives a torsion: the torsion of its cochain complex. -/
theorem isReidemeisterTorsion_value (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ)
    (hc : IsCompact (G : Set (Matrix (Fin n) (Fin n) ℂ))) (hB : IsInvariantInnerProduct G B)
    (hflat : A.IsFlat)
    {T : TriangulationB M} {e : Finset (Fin T.numVertices) → Fin r → M → Matrix (Fin n) (Fin n) ℂ}
    {g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ}
    {Z : ∀ q, Matrix (Face (faces T) q × Fin r) (Fin (k q)) ℝ}
    (hFS : IsFrameSystem A B T e g) (hZ : IsHarmonicBasis A T e g h Z)
    (hdet : ∀ q, (laplacian (faces T) g q + Z q * (Z q)ᵀ).det ≠ 0 ∧ ((Z q)ᵀ * Z q).det ≠ 0) :
    IsReidemeisterTorsion A B h (value (faces T) g Z) :=
  ⟨hG, hc, hB, hflat, r, T, e, g, Z, hFS, hZ, hdet, rfl⟩

/-- The torsion in given bases of the cohomology is a positive real number. -/
theorem IsReidemeisterTorsion.pos {t : ℝ} (ht : IsReidemeisterTorsion A B h t) : 0 < t := by
  obtain ⟨r, T, e, g, Z, -, -, hdet, rfl⟩ := ht.exists_eq_value
  exact value_pos_of_det_ne_zero _ _ _ hdet

/-- In the degrees above the number of the vertices of a triangulation, independent cocycles
are indexed by an empty type. -/
theorem IsReidemeisterTorsion.isEmpty_of_le {T : TriangulationB M}
    {Z : ∀ q, Matrix (Face (faces T) q × Fin r) (Fin (k q)) ℝ} {q : ℕ}
    (hdet : ((Z q)ᵀ * Z q).det ≠ 0) (hq : T.numVertices ≤ q) : IsEmpty (Fin (k q)) := by
  by_contra hne
  rw [not_isEmpty_iff] at hne
  have := isEmpty_face_of_le (faces T) hq
  have h0 : (Z q)ᵀ * Z q = 0 := by
    ext a b
    simp [Matrix.mul_apply]
  exact hdet (by rw [h0, Matrix.det_zero])

/-- **The change of the bases of the cohomology.**  If `t` is a torsion of `A` in the bases
`h`, then `t` times the product over the degrees `q` of `|det P_q| ^ ((-1) ^ (q + 1))`, where
`P_q` is the matrix of the basis `h' q` in the basis `h q`, is a torsion in the bases `h'`,
computed on the same triangulation: it is divided by `|det P_q|` in the even degrees and
multiplied by it in the odd degrees.  This is the rule for the coefficient of one element of the
line `⊗_q (det H^q) ^ ((-1) ^ q)` in the generators that the bases give. -/
theorem IsReidemeisterTorsion.basis_change {t : ℝ} (ht : IsReidemeisterTorsion A B h t)
    (h' : ∀ q, Module.Basis (Fin (k q)) ℝ (A.twistedCohomology q)) :
    IsReidemeisterTorsion A B h'
      (t * ∏ᶠ q, |((h q).toMatrix (h' q)).det| ^ ((-1 : ℤ) ^ (q + 1))) := by
  have hPP : ∀ q, (h' q).toMatrix (h q) * (h q).toMatrix (h' q) = 1 := fun q =>
    (h' q).toMatrix_mul_toMatrix_flip (h q)
  have hP : ∀ q, ((h q).toMatrix (h' q)).det ≠ 0 := by
    intro q h0
    have h1 := congrArg Matrix.det (hPP q)
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hsq : ∀ q, 0 < ((h q).toMatrix (h' q)).det ^ 2 := fun q => by
    have := hP q
    positivity
  obtain ⟨r, T, e, g, Z, hFS, hZ, hdet, rfl⟩ := ht.exists_eq_value
  -- the product over the degrees is a finite product
  have hfin : ∏ᶠ q, |((h q).toMatrix (h' q)).det| ^ ((-1 : ℤ) ^ (q + 1)) =
      ∏ q ∈ Finset.range T.numVertices,
        |((h q).toMatrix (h' q)).det| ^ ((-1 : ℤ) ^ (q + 1)) := by
    refine finprod_eq_prod_of_mulSupport_subset _ fun q hq => ?_
    by_contra hq'
    have hle : T.numVertices ≤ q := by simpa using hq'
    have := isEmpty_of_le (hdet q).2 hle
    refine hq ?_
    change |((h q).toMatrix (h' q)).det| ^ ((-1 : ℤ) ^ (q + 1)) = 1
    rw [Matrix.det_isEmpty, abs_one, one_zpow]
  rw [hfin, ← value_mul (faces T) g _ _ hZ.laplacian_mul (fun q => (hdet q).2) hP]
  refine isReidemeisterTorsion_value ht.le_unitaryGroup ht.isCompact
    ht.isInvariantInnerProduct ht.isFlat hFS
    (hZ.mul_toMatrix h') fun q => ⟨?_, ?_⟩
  · rw [det_add_mul_mul_transpose _ _ _ (hZ.laplacian_mul q) (hdet q).2]
    exact mul_ne_zero (hdet q).1 (hsq q).ne'
  · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Z q)ᵀ, Matrix.det_mul,
      Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (hP q) (mul_ne_zero (hdet q).2 (hP q))

/-- With empty bases of the cohomology the torsion of the cochain complex is the product of the
powers `(det Δ_q) ^ ((-1) ^ (q + 1) * q / 2)` of the determinants of the Laplacians. -/
theorem IsReidemeisterTorsion.value_of_isEmpty_fin {N : ℕ} (hk : ∀ q, IsEmpty (Fin (k q)))
    (F : Finset (Finset (Fin N)))
    (g : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r) (Fin r) ℝ)
    (Z : ∀ q, Matrix (Face F q × Fin r) (Fin (k q)) ℝ) :
    value F g Z = ∏ q ∈ Finset.range N, (laplacian F g q).det ^ ((exponent q : ℝ) / 2) := by
  unfold value
  refine Finset.prod_congr rfl fun q _ => ?_
  have := hk q
  have h1 : Z q * (Z q)ᵀ = 0 := by
    ext a b
    simp [Matrix.mul_apply]
  have h2 : ((Z q)ᵀ * Z q).det = 1 := Matrix.det_isEmpty
  rw [h1, h2, add_zero, Real.one_rpow, mul_one]

/-- **The torsion when the cohomology vanishes.**  In empty bases of the cohomology the number
`t` is a torsion of `A` for the form `B` exactly when the group is a compact group of unitary
matrices, `B` is an invariant inner product on its Lie algebra, `A` is flat, and some
triangulation has a system of frames orthonormal for `B` for which the Laplacians `Δ_q` are
invertible and `t` is the product of the `(det Δ_q) ^ ((-1) ^ (q + 1) * q / 2)`. -/
theorem isReidemeisterTorsion_iff_of_isEmpty_fin (hk : ∀ q, IsEmpty (Fin (k q))) {t : ℝ} :
    IsReidemeisterTorsion A B h t ↔ G ≤ Matrix.unitaryGroup (Fin n) ℂ ∧
      IsCompact (G : Set (Matrix (Fin n) (Fin n) ℂ)) ∧ IsInvariantInnerProduct G B ∧ A.IsFlat ∧
      ∃ (r : ℕ) (T : TriangulationB M)
        (e : Finset (Fin T.numVertices) → Fin r → M → Matrix (Fin n) (Fin n) ℂ)
        (g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ),
        IsFrameSystem A B T e g ∧ (∀ q, (laplacian (faces T) g q).det ≠ 0) ∧
          t = ∏ q ∈ Finset.range T.numVertices,
            (laplacian (faces T) g q).det ^ ((exponent q : ℝ) / 2) := by
  have hZZ : ∀ {r : ℕ} {T : TriangulationB M}
      (g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ)
      (Z : ∀ q, Matrix (Face (faces T) q × Fin r) (Fin (k q)) ℝ) (q : ℕ),
      laplacian (faces T) g q + Z q * (Z q)ᵀ = laplacian (faces T) g q := by
    intro r T g Z q
    have := hk q
    have h1 : Z q * (Z q)ᵀ = 0 := by
      ext a b
      simp [Matrix.mul_apply]
    rw [h1, add_zero]
  constructor
  · rintro ⟨hG, hc, hB, hflat, r, T, e, g, Z, hFS, -, hdet, rfl⟩
    refine ⟨hG, hc, hB, hflat, r, T, e, g, hFS, fun q => ?_, value_of_isEmpty_fin hk _ _ _⟩
    have := (hdet q).1
    rwa [hZZ g Z q] at this
  · rintro ⟨hG, hc, hB, hflat, r, T, e, g, hFS, hdet, rfl⟩
    refine ⟨hG, hc, hB, hflat, r, T, e, g, fun q => 0, hFS,
      isHarmonicBasis_of_isEmpty hk A T e g h _, fun q => ⟨?_, ?_⟩,
      (value_of_isEmpty_fin hk _ _ _).symm⟩
    · rw [hZZ g (fun q => 0) q]
      exact hdet q
    · have := hk q
      rw [Matrix.det_isEmpty]
      exact one_ne_zero

/-- **The torsion when the cohomology vanishes, unfolded.**  In bases of the cohomology indexed
by `Fin 0`, which exist exactly when the cohomology `H^q(M, d_A)` vanishes in every degree, the
number `t` is a torsion of `A` for the form `B` exactly when the group is a compact group of
unitary matrices, `B` is an invariant inner product on its Lie algebra, `A` is flat, and some
triangulation has a system of frames orthonormal for `B` for which the Laplacians `Δ_q` are
invertible and `t` is the product of the `(det Δ_q) ^ ((-1) ^ (q + 1) * q / 2)`. -/
theorem isReidemeisterTorsion_iff (h : ∀ q, Module.Basis (Fin 0) ℝ (A.twistedCohomology q))
    {t : ℝ} :
    IsReidemeisterTorsion A B h t ↔ G ≤ Matrix.unitaryGroup (Fin n) ℂ ∧
      IsCompact (G : Set (Matrix (Fin n) (Fin n) ℂ)) ∧ IsInvariantInnerProduct G B ∧ A.IsFlat ∧
      ∃ (r : ℕ) (T : TriangulationB M)
        (e : Finset (Fin T.numVertices) → Fin r → M → Matrix (Fin n) (Fin n) ℂ)
        (g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ),
        IsFrameSystem A B T e g ∧ (∀ q, (laplacian (faces T) g q).det ≠ 0) ∧
          t = ∏ q ∈ Finset.range T.numVertices,
            (laplacian (faces T) g q).det ^ ((exponent q : ℝ) / 2) :=
  isReidemeisterTorsion_iff_of_isEmpty_fin (fun _ => Fin.isEmpty)

/-- Bases of the cohomology indexed by `Fin 0` exist exactly when the cohomology vanishes in
every degree, and then there is only one family of them. -/
theorem nonempty_basis_fin_zero_iff {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    {G : Submonoid 𝔸} (A : Connection I M G) :
    Nonempty (∀ q, Module.Basis (Fin 0) ℝ (A.twistedCohomology q)) ↔
      ∀ q, Subsingleton (A.twistedCohomology q) := by
  constructor
  · rintro ⟨h⟩ q
    exact (h q).repr.injective.subsingleton
  · intro hsub
    exact ⟨fun q => Module.Basis.empty _⟩

/-- There is at most one family of bases of the cohomology indexed by `Fin 0`. -/
theorem basis_fin_zero_eq {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    {G : Submonoid 𝔸} {A : Connection I M G}
    (h h' : ∀ q, Module.Basis (Fin 0) ℝ (A.twistedCohomology q)) : h = h' := by
  funext q
  exact Module.Basis.eq_of_apply_eq fun j => isEmptyElim j

end Gauge
