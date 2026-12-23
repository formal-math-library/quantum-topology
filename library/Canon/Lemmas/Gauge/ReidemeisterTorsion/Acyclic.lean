/-
The torsion of a flat `SU(n)`-connection whose cohomology vanishes.
-/
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Torsion
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Representation
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Compact
import Canon.Lemmas.Gauge.Stabilizer

/-!
# The torsion of an `SU(n)`-connection with vanishing cohomology

Lemmas on the predicate `Gauge.IsReidemeisterTorsion` in empty bases of the cohomology: the
torsion is computed on a triangulation with a system of frames and invertible Laplacians, the
torsion of a connection with a non-zero parallel section is not read in empty bases, the cases
`n = 1` and of the empty manifold, and the comparison with the torsion of a based chain complex
and with the torsion of a representation of the fundamental group.
-/

namespace Gauge

open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator

open IsReidemeisterTorsion

set_option maxSynthPendingDepth 3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n r : ℕ}

/-- A family of bases of the cohomology indexed by empty types. -/
theorem isEmpty_fin_of_subsingleton_twistedCohomology {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} {A : Connection I M G} {k : ℕ → ℕ}
    (h : ∀ q, Module.Basis (Fin (k q)) ℝ (A.twistedCohomology q))
    (hsub : ∀ q, Subsingleton (A.twistedCohomology q)) (q : ℕ) : IsEmpty (Fin (k q)) := by
  refine ⟨fun j => ?_⟩
  have := hsub q
  exact (h q).ne_zero j (Subsingleton.elim _ _)

variable {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)} {A : Connection I M G}
  {B : LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℂ)}
  {h : ∀ q, Module.Basis (Fin 0) ℝ (A.twistedCohomology q)}

/-- When the cohomology vanishes, a Reidemeister torsion is computed on a triangulation with a
system of frames: the Laplacians are invertible and the torsion is the value of
`Gauge.IsReidemeisterTorsion.value` on the transition matrices, with no cocycles. -/
theorem IsReidemeisterTorsion.exists_eq_value_zero {t : ℝ} (ht : IsReidemeisterTorsion A B h t) :
    ∃ (r : ℕ) (T : TriangulationB M)
      (e : Finset (Fin T.numVertices) → Fin r → M → Matrix (Fin n) (Fin n) ℂ)
      (g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ),
      IsFrameSystem A B T e g ∧ (∀ q, (laplacian (faces T) g q).det ≠ 0) ∧
        t = value (k := 0) (faces T) g 0 := by
  obtain ⟨-, -, -, -, r, T, e, g, hFS, hdet, rfl⟩ := (isReidemeisterTorsion_iff h).1 ht
  exact ⟨r, T, e, g, hFS, hdet, by rw [value_zero]⟩

/-- When the cohomology vanishes, a triangulation with a system of frames and invertible
Laplacians gives a Reidemeister torsion of a flat connection of a compact group of unitary
matrices, for an invariant inner product of its Lie algebra: the value of
`Gauge.IsReidemeisterTorsion.value` on the transition matrices, with no cocycles. -/
theorem isReidemeisterTorsion_value_zero (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ)
    (hc : IsCompact (G : Set (Matrix (Fin n) (Fin n) ℂ))) (hB : IsInvariantInnerProduct G B)
    (hflat : A.IsFlat)
    {T : TriangulationB M}
    {e : Finset (Fin T.numVertices) → Fin r → M → Matrix (Fin n) (Fin n) ℂ}
    {g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ}
    (hFS : IsFrameSystem A B T e g) (hdet : ∀ q, (laplacian (faces T) g q).det ≠ 0) :
    IsReidemeisterTorsion A B h (value (k := 0) (faces T) g 0) :=
  (isReidemeisterTorsion_iff h).2 ⟨hG, hc, hB, hflat, r, T, e, g, hFS, hdet, value_zero _ _ _⟩

/-- **The torsion lives on compact manifolds.**  A manifold that carries a connection with a
Reidemeister torsion is compact, as the closed manifolds of the sources are: it has a finite
triangulation. -/
theorem IsReidemeisterTorsion.compactSpace {k : ℕ → ℕ}
    {h : ∀ q, Module.Basis (Fin (k q)) ℝ (A.twistedCohomology q)} {t : ℝ}
    (ht : IsReidemeisterTorsion A B h t) : CompactSpace M := by
  obtain ⟨r, T, -, -, -, -⟩ := ht.exists_eq_value
  have : CompactSpace T.complex.stdRealization := inferInstance
  exact T.toHomeomorph.compactSpace

/-- In a system of frames on a triangulation, a parallel section over the whole manifold gives a
cocycle of degree zero, which is not zero when the section is not zero: the Laplacian of degree
zero is not invertible. -/
theorem IsReidemeisterTorsion.IsFrameSystem.det_laplacian_zero_eq_zero
    {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
    {A : Connection I M G} {B : LinearMap.BilinForm ℝ 𝔸} {T : TriangulationB M}
    {e : Finset (Fin T.numVertices) → Fin r → M → 𝔸}
    {g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ}
    (hFS : IsFrameSystem A B T e g) {s : M → 𝔸} (hs : s ∈ parallelSections A Set.univ)
    (hs0 : s ≠ 0) : (laplacian (faces T) g 0).det = 0 := by
  obtain ⟨hF, hg⟩ := hFS
  -- the restrictions of `s` to the open stars, in the frames
  have hc : ∀ σ : Finset (Fin T.numVertices), ∃ c : Fin r → ℝ,
      σ ∈ faces T → (openStarB T σ).indicator s = ∑ j, c j • e σ j := by
    intro σ
    by_cases hσ : σ ∈ faces T
    · have hmem : (openStarB T σ).indicator s ∈ Submodule.span ℝ (Set.range (e σ)) := by
        rw [(hF σ hσ).2.1]
        exact indicator_mem_parallelSections A (isOpen_openStar T σ) (Set.subset_univ _) hs
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hmem
      exact ⟨c, fun _ => hc.symm⟩
    · exact ⟨0, fun h => absurd h hσ⟩
  choose c hc using hc
  -- the frames vanish outside their open stars
  have hvan : ∀ σ ∈ faces T, ∀ i, ∀ x ∉ openStarB T σ, e σ i x = 0 := by
    intro σ hσ i x hx
    have : e σ i ∈ parallelSections A (openStarB T σ) := by
      rw [← (hF σ hσ).2.1]; exact Submodule.subset_span ⟨i, rfl⟩
    exact (this x).1 hx
  -- the coordinates are carried by the transition matrices
  have hrule : ∀ σ ∈ faces T, ∀ σ' ∈ faces T, σ ⊆ σ' →
      ∀ i, ∑ j, g σ σ' i j * c σ j = c σ' i := by
    intro σ hσ σ' hσ' hsub
    have hzero : ∑ i, (c σ' i - ∑ j, g σ σ' i j * c σ j) • e σ' i = 0 := by
      funext x
      by_cases hx : x ∈ openStarB T σ'
      · have hxσ : x ∈ openStarB T σ := openStar_anti T hsub hx
        have h1 := congrFun (hc σ' hσ') x
        have h2 := congrFun (hc σ hσ) x
        rw [Set.indicator_of_mem hx] at h1
        rw [Set.indicator_of_mem hxσ] at h2
        simp only [Finset.sum_apply, Pi.smul_apply] at h1 h2
        have e1 : (∑ i, (c σ' i - ∑ j, g σ σ' i j * c σ j) • e σ' i) x =
            ∑ i, c σ' i • e σ' i x - ∑ i, (∑ j, g σ σ' i j * c σ j) • e σ' i x := by
          simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, sub_smul,
            Finset.sum_sub_distrib]
        rw [e1, ← h1, h2, Pi.zero_apply, sub_eq_zero]
        simp_rw [hg σ hσ σ' hσ' hsub x hx, Finset.smul_sum, Finset.sum_smul, smul_smul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
      · simp [hvan σ' hσ' _ x hx]
    intro i
    have := Fintype.linearIndependent_iff.1 (hF σ' hσ').1 _ hzero i
    linarith
  -- a non-zero cocycle of degree zero
  let w : Face (faces T) 0 × Fin r → ℝ := fun b => c b.1.1 b.2
  have hDw : (coboundary (faces T) g 1 0).mulVec w = 0 := by
    funext ⟨a, i⟩
    rw [coboundary_mulVec]
    have ha : a.1 ∈ T.complex.faces := mem_faces.1 a.2.1
    have key : ∀ v ∈ a.1, (if h : a.1.erase v ∈ faces T ∧ (a.1.erase v).card = 0 + 1 then
        (-1) ^ (a.1.filter (· < v)).card *
          ∑ j, g (a.1.erase v) a.1 i j * w (⟨a.1.erase v, h⟩, j) else 0) =
        (-1) ^ (a.1.filter (· < v)).card * c a.1 i := by
      intro v hv
      have hcard : (a.1.erase v).card = 0 + 1 := by
        rw [Finset.card_erase_of_mem hv, a.2.2]
      have hne : (a.1.erase v).Nonempty := Finset.card_pos.1 (by omega)
      have hmem : a.1.erase v ∈ faces T :=
        mem_faces.2 ((T.complex.isRelLowerSet_faces ha).2 (Finset.erase_subset _ _) hne)
      rw [dif_pos ⟨hmem, hcard⟩]
      congr 1
      exact hrule _ hmem _ a.2.1 (Finset.erase_subset _ _) i
    rw [Finset.sum_congr rfl key, ← Finset.sum_mul, sum_sign_of_card_eq_two _ a.2.2, zero_mul]
    rfl
  have hw : w ≠ 0 := by
    intro hw0
    apply hs0
    funext x
    obtain ⟨v, hv⟩ := exists_mem_openStar_singleton T x
    have hvf : ({v} : Finset (Fin T.numVertices)) ∈ faces T :=
      mem_faces.2 (T.complex.singleton_mem v)
    have h1 := congrFun (hc {v} hvf) x
    rw [Set.indicator_of_mem hv] at h1
    rw [h1]
    have hcz : ∀ j, c {v} j = 0 := fun j =>
      congrFun hw0 ((⟨{v}, hvf, by simp⟩ : Face (faces T) 0), j)
    simp [hcz]
  -- the Laplacian of degree zero kills it
  have hE : coboundary (faces T) g 0 (0 - 1) = 0 := by
    ext a b
    unfold coboundary
    refine Finset.sum_eq_zero fun v hv => ?_
    rw [if_neg]
    intro hb
    have h1 : b.1.1.card = 1 := b.1.2.2
    have h2 : (a.1.1.erase v).card = 0 := by
      rw [Finset.card_erase_of_mem hv, a.1.2.2]
    rw [hb, h2] at h1
    exact absurd h1 (by norm_num)
  have hΔ : (laplacian (faces T) g 0).mulVec w = 0 := by
    unfold laplacian
    rw [hE, Matrix.zero_mul, add_zero, ← Matrix.mulVec_mulVec, hDw, Matrix.mulVec_zero]
  exact Matrix.exists_mulVec_eq_zero_iff.1 ⟨w, hw, hΔ⟩

/-- **A parallel section is an obstruction to a torsion number.**  If the adjoint bundle of a
connection has a non-zero parallel section over the whole manifold, every torsion of the
connection is read in bases of the cohomology whose part of degree zero is not empty: on the
triangulation that computes it the cochain complex has a non-zero cocycle of degree zero, so
that the Laplacian of degree zero is not invertible. -/
theorem IsReidemeisterTorsion.ne_zero_of_mem_parallelSections {k : ℕ → ℕ}
    {h : ∀ q, Module.Basis (Fin (k q)) ℝ (A.twistedCohomology q)} {t : ℝ}
    {s : M → Matrix (Fin n) (Fin n) ℂ} (hs : s ∈ parallelSections A Set.univ) (hs0 : s ≠ 0)
    (ht : IsReidemeisterTorsion A B h t) : k 0 ≠ 0 := by
  intro hk
  obtain ⟨r, T, e, g, Z, hFS, -, hdet, -⟩ := ht.exists_eq_value
  have hE : IsEmpty (Fin (k 0)) := by
    rw [hk]
    exact Fin.isEmpty
  have h1 : Z 0 * (Z 0)ᵀ = 0 := by
    ext a b
    simp [Matrix.mul_apply]
  have h2 := (hdet 0).1
  rw [h1, add_zero] at h2
  exact h2 (hFS.det_laplacian_zero_eq_zero hs hs0)

/-- The Lie algebra of `SU(1)` is zero. -/
theorem eq_zero_of_mem_lieAlgebra_specialUnitaryGroup_one {X : Matrix (Fin 1) (Fin 1) ℂ}
    (hX : X ∈ Submodule.span ℝ (lieAlgebra (Matrix.specialUnitaryGroup (Fin 1) ℂ))) : X = 0 := by
  have h : Submodule.span ℝ (lieAlgebra (Matrix.specialUnitaryGroup (Fin 1) ℂ)) ≤ ⊥ := by
    rw [Submodule.span_le]
    intro Y hY
    have h2 := ((mem_lieAlgebra_specialUnitaryGroup_iff Y).1 hY).2
    rw [Matrix.trace_fin_one] at h2
    show Y = 0
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, h2]
    rfl
  exact (Submodule.mem_bot ℝ).1 (h hX)

/-- A connection on the trivial `SU(1)`-bundle is zero, hence flat. -/
theorem isFlat_specialUnitaryGroup_one
    (A : Connection I M (Matrix.specialUnitaryGroup (Fin 1) ℂ)) : A.IsFlat := by
  have hA : A.toFun = 0 := by
    funext x
    refine ContinuousAlternatingMap.ext fun v => ?_
    exact eq_zero_of_mem_lieAlgebra_specialUnitaryGroup_one
      (Submodule.subset_span (A.mem_lieAlgebra' x v))
  have h0 : Manifold.extDeriv I
      (0 : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] Matrix (Fin 1) (Fin 1) ℂ) = 0 := by
    have h := Manifold.extDeriv_smul (I := I) (0 : ℝ)
      (0 : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] Matrix (Fin 1) (Fin 1) ℂ)
    rw [zero_smul, zero_smul] at h
    exact h
  intro x
  unfold Connection.curvature
  rw [hA, h0, Manifold.wedgeOne_zero_left]
  simp

/-- If every form with values in the Lie algebra vanishes, the cohomology of the covariant
derivative complex vanishes. -/
theorem subsingleton_twistedCohomology_of_forall_eq_zero {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} (A : Connection I M G) (q : ℕ)
    (h : ∀ η ∈ lieAlgebraForms I M G q, η = 0) : Subsingleton (A.twistedCohomology q) := by
  have hs : Subsingleton (LinearMap.ker (A.covariantExtDerivLinear q)) :=
    ⟨fun a b => Subtype.ext (Subtype.ext ((h _ a.1.2).trans (h _ b.1.2).symm))⟩
  exact (Submodule.Quotient.mk_surjective _).subsingleton

/-- If the parallel sections over the open stars of the faces all vanish, the cochain complex of
a system of frames is zero: there are no pairs of a face and an index of the frame. -/
theorem IsReidemeisterTorsion.IsFrameSystem.isEmpty_of_forall_eq_zero
    {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
    {A : Connection I M G} {B : LinearMap.BilinForm ℝ 𝔸} {T : TriangulationB M}
    {e : Finset (Fin T.numVertices) → Fin r → M → 𝔸}
    {g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ}
    (hFS : IsFrameSystem A B T e g)
    (h0 : ∀ s ∈ faces T, ∀ f ∈ parallelSections A (openStarB T s), f = 0) (q : ℕ) :
    IsEmpty (Face (faces T) q × Fin r) := by
  refine ⟨fun a => ?_⟩
  exact (hFS.1 a.1.1 a.1.2.1).1.ne_zero a.2
    (h0 a.1.1 a.1.2.1 _ (hFS.mem_parallelSections a.1.2.1 a.2))

/-- The Lie algebra of `SU(1)` is zero, and every bilinear form is an invariant inner product
on it. -/
theorem isInvariantInnerProduct_specialUnitaryGroup_one
    (B : LinearMap.BilinForm ℝ (Matrix (Fin 1) (Fin 1) ℂ)) :
    IsInvariantInnerProduct (Matrix.specialUnitaryGroup (Fin 1) ℂ) B := by
  refine ⟨fun X hX Y hY => ?_, fun X hX h0 =>
    absurd (eq_zero_of_mem_lieAlgebra_specialUnitaryGroup_one hX) h0, fun a _ X hX Y hY => ?_⟩
  · rw [eq_zero_of_mem_lieAlgebra_specialUnitaryGroup_one hX,
      eq_zero_of_mem_lieAlgebra_specialUnitaryGroup_one hY]
  · rw [eq_zero_of_mem_lieAlgebra_specialUnitaryGroup_one hX,
      eq_zero_of_mem_lieAlgebra_specialUnitaryGroup_one hY]
    simp

/-- For `n = 1` the adjoint bundle has rank zero and its cochain complex is zero: on a
triangulated manifold every connection on the trivial `SU(1)`-bundle has the Reidemeister
torsion `1`, and no other, for every bilinear form. -/
theorem isReidemeisterTorsion_one_iff (T : TriangulationB M)
    (A : Connection I M (Matrix.specialUnitaryGroup (Fin 1) ℂ))
    (B : LinearMap.BilinForm ℝ (Matrix (Fin 1) (Fin 1) ℂ)) {k : ℕ → ℕ}
    (h : ∀ q, Module.Basis (Fin (k q)) ℝ (A.twistedCohomology q)) (t : ℝ) :
    IsReidemeisterTorsion A B h t ↔ t = 1 := by
  have hzero : ∀ (T' : TriangulationB M), ∀ s ∈ faces T',
      ∀ f ∈ parallelSections A (openStarB T' s), f = 0 := by
    intro T' s _ f hf
    funext x
    by_cases hx : x ∈ openStarB T' s
    · exact eq_zero_of_mem_lieAlgebra_specialUnitaryGroup_one ((hf x).2 hx).1
    · exact (hf x).1 hx
  have hFS : IsFrameSystem A B T (fun _ (i : Fin 0) => isEmptyElim i)
      (fun _ _ => 0) := by
    refine ⟨fun σ hσ => ⟨linearIndependent_empty_type, ?_, fun x _ i => isEmptyElim i⟩,
      fun σ _ σ' _ _ x _ j => isEmptyElim j⟩
    rw [Set.range_eq_empty, Submodule.span_empty]
    refine le_antisymm bot_le fun s hs => ?_
    rw [Submodule.mem_bot]
    exact hzero T σ hσ s hs
  have hsub : ∀ q, Subsingleton (A.twistedCohomology q) := fun q =>
    subsingleton_twistedCohomology_of_forall_eq_zero A q fun η hη => by
      funext x
      refine ContinuousAlternatingMap.ext fun v => ?_
      exact eq_zero_of_mem_lieAlgebra_specialUnitaryGroup_one (hη.2 x v)
  rw [isReidemeisterTorsion_iff_of_isEmpty_fin (isEmpty_fin_of_subsingleton_twistedCohomology h hsub)]
  constructor
  · rintro ⟨-, -, -, -, r, T', e, g, hFS', -, rfl⟩
    have hE := hFS'.isEmpty_of_forall_eq_zero (hzero T')
    refine Finset.prod_eq_one fun q _ => ?_
    have := hE q
    rw [Matrix.det_isEmpty, Real.one_rpow]
  · rintro rfl
    refine ⟨specialUnitaryGroup_le_unitaryGroup 1, isCompact_specialUnitaryGroup 1,
      isInvariantInnerProduct_specialUnitaryGroup_one B,
      isFlat_specialUnitaryGroup_one A, 0, T, _, _, hFS, fun q => ?_,
      (Finset.prod_eq_one fun q _ => ?_).symm⟩
    · rw [Matrix.det_isEmpty]
      exact one_ne_zero
    · rw [Matrix.det_isEmpty, Real.one_rpow]

/-- The empty manifold has the triangulation without vertices, and there the cochain complex is
zero for every `n`: every connection of a compact group of unitary matrices on the empty
manifold has the Reidemeister torsion `1`, and no other, for every invariant inner product of
the Lie algebra. -/
theorem isReidemeisterTorsion_iff_of_isEmpty [IsEmpty M]
    (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ)
    (hc : IsCompact (G : Set (Matrix (Fin n) (Fin n) ℂ))) (hB : IsInvariantInnerProduct G B)
    (A : Connection I M G) {k : ℕ → ℕ}
    (h : ∀ q, Module.Basis (Fin (k q)) ℝ (A.twistedCohomology q)) (t : ℝ) :
    IsReidemeisterTorsion A B h t ↔ t = 1 := by
  have hFS : ∀ (r : ℕ) (T : TriangulationB M)
      (e : Finset (Fin T.numVertices) → Fin r → M → Matrix (Fin n) (Fin n) ℂ)
      (g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ),
      IsFrameSystem A B T e g := by
    intro r T e g
    have h0 := numVertices_eq_zero_of_isEmpty T
    have hno : ∀ s ∈ faces T, False := fun s hs => by
      obtain ⟨v, -⟩ := T.nonempty_of_mem s (mem_faces.1 hs)
      exact (h0 ▸ v).elim0
    exact ⟨fun s hs => (hno s hs).elim, fun s hs => (hno s hs).elim⟩
  have hE : ∀ (T : TriangulationB M) (q : ℕ), IsEmpty (Face (faces T) q) := fun T q =>
    isEmpty_face_of_eq_zero (numVertices_eq_zero_of_isEmpty T) (faces T) q
  have : IsEmpty ↥(⋃ s ∈ (∅ : Set (Finset (Fin 0))), AbstractSimplicialComplex.closedFace s) :=
    ⟨fun x => by simpa using x.2⟩
  let T₀ : TriangulationB M :=
    { numVertices := 0
      faces := ∅
      nonempty_of_mem := fun s hs => absurd hs (Set.notMem_empty s)
      down_closed := fun s hs => absurd hs (Set.notMem_empty s)
      singleton_mem := fun v => v.elim0
      toHomeomorph := Homeomorph.empty }
  have hsub : ∀ q, Subsingleton (A.twistedCohomology q) := fun q =>
    subsingleton_twistedCohomology_of_forall_eq_zero A q fun η _ => by
      funext x
      exact isEmptyElim x
  rw [isReidemeisterTorsion_iff_of_isEmpty_fin (isEmpty_fin_of_subsingleton_twistedCohomology h hsub)]
  constructor
  · rintro ⟨-, -, -, -, r, T, e, g, -, -, rfl⟩
    refine Finset.prod_eq_one fun q _ => ?_
    have := hE T q
    rw [Matrix.det_isEmpty, Real.one_rpow]
  · rintro rfl
    refine ⟨hG, hc, hB, fun x => isEmptyElim x, 0, T₀, fun _ _ _ => 0, fun _ _ => 0,
      hFS 0 T₀ _ _, fun q => ?_, (Finset.prod_eq_one fun q _ => ?_).symm⟩
    · have := hE T₀ q
      rw [Matrix.det_isEmpty]
      exact one_ne_zero
    · have := hE T₀ q
      rw [Matrix.det_isEmpty, Real.one_rpow]

/-- **The Reidemeister torsion of a connection is the torsion of a based chain complex.**  If
`t` is a Reidemeister torsion of `A`, there is a triangulation with a system of frames for which
the chain complex dual to the cochain complex of the parallel sections is acyclic (Mathlib's
`HomologicalComplex.Acyclic`), and `t` is the absolute value of the inverse of its torsion
`Torsion.acyclicTorsion` in the bases given by the frames, in any order. -/
theorem IsReidemeisterTorsion.exists_eq_inv_abs_acyclicTorsion {t : ℝ}
    (ht : IsReidemeisterTorsion A B h t) :
    ∃ (r : ℕ) (T : TriangulationB M)
      (e : Finset (Fin T.numVertices) → Fin r → M → Matrix (Fin n) (Fin n) ℂ)
      (g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ)
      (hFS : IsFrameSystem A B T e g),
      (chainComplex (faces T) g hFS.coboundary_mul_coboundary).Acyclic ∧
        ∀ (K : ℕ → ℕ) (ε : ∀ q, Face (faces T) q × Fin r ≃ Fin (K q)),
          t = |Torsion.acyclicTorsion (chainComplex (faces T) g hFS.coboundary_mul_coboundary)
            (chainBasis (faces T) g hFS.coboundary_mul_coboundary ε)|⁻¹ := by
  obtain ⟨r, T, e, g, hFS, hdet, rfl⟩ := ht.exists_eq_value_zero
  exact ⟨r, T, e, g, hFS, (acyclic_chainComplex_iff _ _ _).2 hdet,
    fun K ε => value_eq_inv_abs_acyclicTorsion _ _ _ hdet ε⟩

/-- **The torsion of a based chain complex is a Reidemeister torsion of the connection.**  For
a flat connection `A` of a compact group of unitary matrices whose cohomology vanishes, and an
invariant inner product of the Lie algebra, if on some triangulation with a system of
orthonormal frames the chain complex dual to the cochain complex of the parallel sections is
acyclic, the absolute value of the inverse of its torsion `Torsion.acyclicTorsion` in the bases
given by the frames is a Reidemeister torsion of `A`. -/
theorem isReidemeisterTorsion_inv_abs_acyclicTorsion (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ)
    (hc : IsCompact (G : Set (Matrix (Fin n) (Fin n) ℂ))) (hB : IsInvariantInnerProduct G B)
    (hflat : A.IsFlat)
    {T : TriangulationB M}
    {e : Finset (Fin T.numVertices) → Fin r → M → Matrix (Fin n) (Fin n) ℂ}
    {g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ}
    (hFS : IsFrameSystem A B T e g)
    (hac : (chainComplex (faces T) g hFS.coboundary_mul_coboundary).Acyclic) {K : ℕ → ℕ}
    (ε : ∀ q, Face (faces T) q × Fin r ≃ Fin (K q)) :
    IsReidemeisterTorsion A B h
      |Torsion.acyclicTorsion (chainComplex (faces T) g hFS.coboundary_mul_coboundary)
        (chainBasis (faces T) g hFS.coboundary_mul_coboundary ε)|⁻¹ := by
  have hdet := (acyclic_chainComplex_iff _ _ _).1 hac
  rw [← value_eq_inv_abs_acyclicTorsion _ _ _ hdet ε]
  exact isReidemeisterTorsion_value_zero hG hc hB hflat hFS hdet

/-- **The torsion of a connection and the torsion of a representation.**  Let `A` be a flat
connection of a compact group of unitary matrices whose cohomology vanishes, with an invariant
inner product of the Lie algebra, and suppose that, on some triangulation, `A` has a system of
orthonormal frames whose transition matrices are those of the
local system of a representation `ρ` of the fundamental group, in lifts `γ` of the simplices
(`Gauge.IsReidemeisterTorsion.twistRepresentation`), and that the simplicial chain complex of
that triangulation twisted by `ρ` is acyclic.  Then `|τ|⁻¹` is a Reidemeister torsion of `A`
for a torsion `τ` of `M` with coefficients twisted by `ρ` in the sense of
`TriangulationB.IsSimplicialTorsion`, which is in the normalisation of Turaev. -/
theorem exists_isSimplicialTorsion_isReidemeisterTorsion
    (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ)
    (hc : IsCompact (G : Set (Matrix (Fin n) (Fin n) ℂ))) (hB : IsInvariantInnerProduct G B)
    (hflat : A.IsFlat)
    {T : TriangulationB M}
    {e : Finset (Fin T.numVertices) → Fin r → M → Matrix (Fin n) (Fin n) ℂ} {x₀ : M}
    (ρ : FundamentalGroup M x₀ →* Matrix.GeneralLinearGroup (Fin r) ℝ)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x)
    (hFS : IsFrameSystem A B T e (twistRepresentation T ρ γ))
    (hac : (T.twistedChainComplex ρ γ).Acyclic) :
    ∃ τ : ℝ, TriangulationB.IsSimplicialTorsion x₀ ρ τ ∧ IsReidemeisterTorsion A B h |τ|⁻¹ := by
  obtain ⟨τ, hτ, hval⟩ := exists_isSimplicialTorsion_value_eq T ρ γ hac
  refine ⟨τ, hτ, ?_⟩
  rw [← hval]
  exact isReidemeisterTorsion_value_zero hG hc hB hflat hFS
    ((acyclic_twistedChainComplex_iff_det_laplacian T ρ γ).1 hac)

/-- **The Euler characteristic vanishes.**  If a connection has a Reidemeister torsion in empty
bases, it is computed on a triangulation with a system of frames which, when the rank of the
frames is not zero, has Euler characteristic zero: the alternating sum of the numbers of its
simplices of each dimension vanishes, as it does for the closed manifolds of dimension three of
the sources. -/
theorem IsReidemeisterTorsion.exists_sum_neg_one_pow_card_face {t : ℝ}
    (ht : IsReidemeisterTorsion A B h t) :
    ∃ (r : ℕ) (T : TriangulationB M)
      (e : Finset (Fin T.numVertices) → Fin r → M → Matrix (Fin n) (Fin n) ℂ)
      (g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ),
      IsFrameSystem A B T e g ∧ t = value (k := 0) (faces T) g 0 ∧
        (r ≠ 0 → ∑ q ∈ Finset.range (T.numVertices + 1),
          (-1 : ℤ) ^ q * (Fintype.card (Face (faces T) q) : ℤ) = 0) := by
  obtain ⟨r, T, e, g, hFS, hdet, rfl⟩ := ht.exists_eq_value_zero
  exact ⟨r, T, e, g, hFS, rfl, fun hr =>
    sum_neg_one_pow_card_face_of_det_ne_zero (faces T) g hFS.coboundary_mul_coboundary hdet hr⟩

end Gauge
