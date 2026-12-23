/-
The torsion of a flat connection: the inner product of the Lie algebra.
-/
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Frames
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Compact
import Canon.Lemmas.Gauge.Stabilizer
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The inner product of the Lie algebra and the torsion

The torsion of a flat connection is read in frames of parallel sections that are orthonormal
for an invariant inner product of the Lie algebra.  On the Lie algebra of a group of unitary
matrices, which consists of skew-Hermitian matrices, the form `-Re tr (X Y)` is symmetric,
invariant under conjugation and positive definite: it is an invariant inner product
(`Gauge.isInvariantInnerProduct_traceForm`).  The torsion depends only on the restriction of the
form to the Lie algebra (`Gauge.isReidemeisterTorsion_congr`).  A form that takes a negative
value on a parallel section has no orthonormal frame, and no torsion.  The group of all
invertible matrices is not a group of unitary matrices, and its connections have no torsion.
-/

namespace Gauge

open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator

open IsReidemeisterTorsion

set_option maxSynthPendingDepth 3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section General

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} {r : ℕ}
  {A : Connection I M G} {B : LinearMap.BilinForm ℝ 𝔸} {T : TriangulationB M}
  {e : Finset (Fin T.numVertices) → Fin r → M → 𝔸}
  {g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ}

/-- In a system of frames orthonormal for the form `B`, the form is non-negative on the values
of the parallel sections over the open star of a face. -/
theorem IsReidemeisterTorsion.IsFrameSystem.bilin_self_nonneg (hFS : IsFrameSystem A B T e g)
    {s : Finset (Fin T.numVertices)} (hs : s ∈ faces T) {f : M → 𝔸}
    (hf : f ∈ parallelSections A (openStarB T s)) {x : M} (hx : x ∈ openStarB T s) :
    0 ≤ B (f x) (f x) := by
  obtain ⟨c, rfl⟩ := hFS.exists_coordinates hs hf
  have h := bilin_sum_smul_sum_smul (fun i j => (hFS.1 s hs).2.2 x hx i j) c c
  simp only [Finset.sum_apply, Pi.smul_apply]
  rw [h]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

/-- In a system of frames orthonormal for the form `B`, the form is non-negative on the values
of the parallel sections over the whole manifold. -/
theorem IsReidemeisterTorsion.IsFrameSystem.bilin_self_nonneg_of_mem_univ
    (hFS : IsFrameSystem A B T e g) {f : M → 𝔸} (hf : f ∈ parallelSections A Set.univ) (x : M) :
    0 ≤ B (f x) (f x) := by
  obtain ⟨v, hv⟩ := exists_mem_openStar_singleton T x
  have h := hFS.bilin_self_nonneg (mem_faces.2 (T.complex.singleton_mem v))
    (indicator_mem_parallelSections A (isOpen_openStar T _) (Set.subset_univ _) hf) hv
  rwa [Set.indicator_of_mem hv] at h

/-- The constant function `1` is a parallel section of every connection, when `1` is in the
span of the Lie algebra. -/
theorem IsReidemeisterTorsion.const_one_mem_parallelSections (A : Connection I M G)
    (h1 : (1 : 𝔸) ∈ Submodule.span ℝ (lieAlgebra G)) :
    (fun _ : M => (1 : 𝔸)) ∈ parallelSections A Set.univ := by
  intro x
  refine ⟨fun hx => absurd (Set.mem_univ x) hx,
    fun _ => ⟨h1, mdifferentiableAt_const, fun v => ?_⟩⟩
  rw [mfderiv_const]
  simp

/-- A system of frames orthonormal for the form `B` is orthonormal for every form that agrees
with `B` on the Lie algebra: the values of the frames over the open stars lie in the Lie
algebra. -/
theorem IsReidemeisterTorsion.IsFrameSystem.congr {B' : LinearMap.BilinForm ℝ 𝔸}
    (hBB' : ∀ X ∈ Submodule.span ℝ (lieAlgebra G), ∀ Y ∈ Submodule.span ℝ (lieAlgebra G),
      B X Y = B' X Y) (hFS : IsFrameSystem A B T e g) : IsFrameSystem A B' T e g := by
  refine ⟨fun s hs => ⟨(hFS.1 s hs).1, (hFS.1 s hs).2.1, fun x hx i j => ?_⟩, hFS.2⟩
  rw [← hBB' _ ((hFS.mem_parallelSections hs i x).2 hx).1 _
    ((hFS.mem_parallelSections hs j x).2 hx).1]
  exact (hFS.1 s hs).2.2 x hx i j

end General

variable {n : ℕ}

/-- On the skew-Hermitian matrices the form `-Re tr (X Y)` is positive definite: `-tr (X X)` is
the sum of the squares of the absolute values of the entries of `X`. -/
theorem traceForm_self_pos_of_conjTranspose_eq_neg {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : Xᴴ = -X) (h0 : X ≠ 0) : 0 < traceForm n X X := by
  have h1 : X * X = -(Xᴴ * X) := by rw [hX, neg_mul, neg_neg]
  have h2 : (Xᴴ * X).trace.re = ∑ j, ∑ i, Complex.normSq (X i j) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  rw [traceForm_apply, h1, Matrix.trace_neg, Complex.neg_re, neg_neg, h2]
  obtain ⟨i, j, hij⟩ : ∃ i j, X i j ≠ 0 := by
    by_contra hne
    exact h0 (Matrix.ext fun i j => by_contra fun hij => hne ⟨i, j, hij⟩)
  have hj : 0 < ∑ i, Complex.normSq (X i j) :=
    Finset.sum_pos' (fun i _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ i,
      Complex.normSq_pos.2 hij⟩
  exact Finset.sum_pos' (fun j _ => Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _)
    ⟨j, Finset.mem_univ j, hj⟩

/-- The elements of the real span of the Lie algebra of a group of unitary matrices are
skew-Hermitian. -/
theorem conjTranspose_eq_neg_of_mem_span_lieAlgebra_of_le
    {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)} (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ)
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ Submodule.span ℝ (lieAlgebra G)) : Xᴴ = -X := by
  refine Submodule.span_induction (p := fun Y _ => Yᴴ = -Y) ?_ ?_ ?_ ?_ hX
  · intro Y hY
    exact conjTranspose_eq_neg_of_forall_exp_mem_unitaryGroup fun t => hG (hY t)
  · simp
  · rintro Y Z - - hY hZ
    rw [Matrix.conjTranspose_add, hY, hZ]
    abel
  · rintro a Y - hY
    simp [Matrix.conjTranspose_smul, hY]

/-- On the Lie algebra of a group of unitary matrices the form `-Re tr (X Y)` is positive
definite. -/
theorem traceForm_self_pos {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}
    (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ) {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : X ∈ Submodule.span ℝ (lieAlgebra G)) (h0 : X ≠ 0) : 0 < traceForm n X X :=
  traceForm_self_pos_of_conjTranspose_eq_neg
    (conjTranspose_eq_neg_of_mem_span_lieAlgebra_of_le hG hX) h0

/-- The form `-Re tr (X Y)` is symmetric. -/
theorem IsReidemeisterTorsion.traceForm_comm (X Y : Matrix (Fin n) (Fin n) ℂ) :
    traceForm n X Y = traceForm n Y X := by
  rw [traceForm_apply, traceForm_apply, Matrix.trace_mul_comm]

/-- The form `-Re tr (X Y)` is invariant under conjugation: if `a c = 1`, then the form takes the
same value on `a X c`, `a Y c` as on `X`, `Y`. -/
theorem IsReidemeisterTorsion.traceForm_conj {a c : Matrix (Fin n) (Fin n) ℂ} (hca : c * a = 1)
    (X Y : Matrix (Fin n) (Fin n) ℂ) : traceForm n (a * X * c) (a * Y * c) = traceForm n X Y := by
  rw [traceForm_apply, traceForm_apply]
  have h1 : a * X * c * (a * Y * c) = a * (X * Y * c) := by
    calc a * X * c * (a * Y * c) = a * X * (c * a) * Y * c := by simp only [mul_assoc]
      _ = a * (X * Y * c) := by rw [hca, mul_one]; simp only [mul_assoc]
  rw [h1, Matrix.trace_mul_comm, mul_assoc, mul_assoc, hca, mul_one]

/-- **The trace form is an invariant inner product.**  On the Lie algebra of a group of unitary
matrices the form `-Re tr (X Y)` is an invariant inner product: it is symmetric, invariant
under conjugation by the elements of the group, and positive definite. -/
theorem isInvariantInnerProduct_traceForm {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}
    (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ) : IsInvariantInnerProduct G (traceForm n) :=
  ⟨fun X _ Y _ => traceForm_comm X Y, fun _ hX h0 => traceForm_self_pos hG hX h0,
    fun _ ha X _ Y _ => traceForm_conj (Matrix.mem_unitaryGroup_iff'.1 (hG ha)) X Y⟩

/-- Conjugation by an element of a compact group of unitary matrices preserves the real span of
the Lie algebra of the group. -/
theorem mul_mul_star_mem_span_lieAlgebra {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}
    (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ)
    (hc : IsCompact (G : Set (Matrix (Fin n) (Fin n) ℂ))) {a : Matrix (Fin n) (Fin n) ℂ}
    (ha : a ∈ G) {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ Submodule.span ℝ (lieAlgebra G)) :
    a * X * star a ∈ Submodule.span ℝ (lieAlgebra G) :=
  units_conj_mem_span_lieAlgebra
    ⟨a, star a, Matrix.mem_unitaryGroup_iff.1 (hG ha), Matrix.mem_unitaryGroup_iff'.1 (hG ha)⟩ ha
    (conjTranspose_mem_of_isCompact hG hc ha) hX

/-- A form that agrees on the Lie algebra of a compact group of unitary matrices with an
invariant inner product is an invariant inner product. -/
theorem IsReidemeisterTorsion.IsInvariantInnerProduct.congr
    {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}
    {B B' : LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℂ)}
    (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ)
    (hc : IsCompact (G : Set (Matrix (Fin n) (Fin n) ℂ)))
    (hBB' : ∀ X ∈ Submodule.span ℝ (lieAlgebra G), ∀ Y ∈ Submodule.span ℝ (lieAlgebra G),
      B X Y = B' X Y) (hB : IsInvariantInnerProduct G B) : IsInvariantInnerProduct G B' := by
  refine ⟨fun X hX Y hY => ?_, fun X hX h0 => ?_, fun a ha X hX Y hY => ?_⟩
  · rw [← hBB' X hX Y hY, ← hBB' Y hY X hX]
    exact hB.1 X hX Y hY
  · rw [← hBB' X hX X hX]
    exact hB.2.1 X hX h0
  · rw [← hBB' _ (mul_mul_star_mem_span_lieAlgebra hG hc ha hX) _
      (mul_mul_star_mem_span_lieAlgebra hG hc ha hY), ← hBB' X hX Y hY]
    exact hB.2.2 a ha X hX Y hY

/-- **The torsion depends only on the inner product of the Lie algebra.**  If the forms `B` and
`B'` agree on the Lie algebra of the group, the torsions of a connection for `B` are its
torsions for `B'`. -/
theorem isReidemeisterTorsion_congr {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}
    {B B' : LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℂ)} {A : Connection I M G} {k : ℕ → ℕ}
    {h : ∀ q, Module.Basis (Fin (k q)) ℝ (A.twistedCohomology q)} {t : ℝ}
    (hBB' : ∀ X ∈ Submodule.span ℝ (lieAlgebra G), ∀ Y ∈ Submodule.span ℝ (lieAlgebra G),
      B X Y = B' X Y) : IsReidemeisterTorsion A B h t ↔ IsReidemeisterTorsion A B' h t := by
  constructor
  · rintro ⟨hG, hc, hB, hflat, r, T, e, g, Z, hFS, hZ, hdet, hval⟩
    exact ⟨hG, hc, hB.congr hG hc hBB', hflat, r, T, e, g, Z, hFS.congr hBB', hZ, hdet, hval⟩
  · rintro ⟨hG, hc, hB, hflat, r, T, e, g, Z, hFS, hZ, hdet, hval⟩
    have hBB : ∀ X ∈ Submodule.span ℝ (lieAlgebra G), ∀ Y ∈ Submodule.span ℝ (lieAlgebra G),
        B' X Y = B X Y := fun X hX Y hY => (hBB' X hX Y hY).symm
    exact ⟨hG, hc, hB.congr hG hc hBB, hflat, r, T, e, g, Z, hFS.congr hBB, hZ, hdet, hval⟩

/-- **The inner product of a connection with a torsion.**  On the Lie algebra of the group of
a connection with a torsion the form of the torsion is positive definite. -/
theorem IsReidemeisterTorsion.bilin_self_pos {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}
    {A : Connection I M G} {B : LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℂ)} {k : ℕ → ℕ}
    {h : ∀ q, Module.Basis (Fin (k q)) ℝ (A.twistedCohomology q)} {t : ℝ}
    (ht : IsReidemeisterTorsion A B h t) {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : X ∈ Submodule.span ℝ (lieAlgebra G)) (h0 : X ≠ 0) : 0 < B X X :=
  ht.2.2.1.2.1 X hX h0

/-- On the Lie algebra of the group of a connection with a torsion, for any form, the form
`-Re tr (X Y)` is an invariant inner product. -/
theorem IsReidemeisterTorsion.isInvariantInnerProduct_traceForm
    {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)} {A : Connection I M G}
    {B : LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℂ)} {k : ℕ → ℕ}
    {h : ∀ q, Module.Basis (Fin (k q)) ℝ (A.twistedCohomology q)} {t : ℝ}
    (ht : IsReidemeisterTorsion A B h t) : IsInvariantInnerProduct G (traceForm n) :=
  Gauge.isInvariantInnerProduct_traceForm ht.1

/-- A connection with a parallel section on which the form `B` takes a negative value has no
torsion for `B`, in any bases of its cohomology: it has no orthonormal frames. -/
theorem not_isReidemeisterTorsion_of_bilin_neg {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}
    {A : Connection I M G} {B : LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℂ)}
    {f : M → Matrix (Fin n) (Fin n) ℂ}
    (hf : f ∈ parallelSections A Set.univ) {x : M} (hx : B (f x) (f x) < 0)
    {k : ℕ → ℕ} (h : ∀ q, Module.Basis (Fin (k q)) ℝ (A.twistedCohomology q)) (t : ℝ) :
    ¬ IsReidemeisterTorsion A B h t := by
  rintro ⟨-, -, -, -, r, T, e, g, Z, hFS, -⟩
  exact absurd (hFS.bilin_self_nonneg_of_mem_univ hf x) (not_le.2 hx)

/-- The identity matrix is in the Lie algebra of the group of all invertible matrices. -/
theorem one_mem_lieAlgebra_isUnit (n : ℕ) :
    (1 : Matrix (Fin n) (Fin n) ℂ) ∈ lieAlgebra (IsUnit.submonoid (Matrix (Fin n) (Fin n) ℂ)) :=
  fun _ => Matrix.isUnit_exp _

/-- For the group `GL(n, ℂ)` of all invertible matrices, `n ≥ 1`, which is not a compact group
of unitary matrices, no connection has a torsion, for any form and in any bases of its
cohomology. -/
theorem not_isReidemeisterTorsion_isUnit (hn : 1 ≤ n)
    (A : Connection I M (IsUnit.submonoid (Matrix (Fin n) (Fin n) ℂ)))
    (B : LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℂ)) {k : ℕ → ℕ}
    (h : ∀ q, Module.Basis (Fin (k q)) ℝ (A.twistedCohomology q)) (t : ℝ) :
    ¬ IsReidemeisterTorsion A B h t :=
  fun ht => not_isUnit_submonoid_le_unitaryGroup hn ht.1

/-- On the Lie algebra of the group `GL(n, ℂ)` of all invertible matrices, `n ≥ 1`, the form
`-Re tr (X Y)` is not an inner product: `-Re tr (1 * 1) = -n` is negative. -/
theorem traceForm_one_neg (hn : 1 ≤ n) :
    traceForm n (1 : Matrix (Fin n) (Fin n) ℂ) 1 < 0 := by
  rw [traceForm_apply, mul_one, Matrix.trace_one, Fintype.card_fin, Complex.natCast_re]
  exact neg_neg_of_pos (Nat.cast_pos.2 hn)

end Gauge
