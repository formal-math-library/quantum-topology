/-
The Reidemeister torsion of a flat connection as a product of determinants of lifted simplices.
-/
import Canon.Lemmas.Gauge.MilnorTorsion.AdaptedBases
import Canon.Lemmas.Gauge.MilnorTorsion.CellIntegral
import Canon.Lemmas.Gauge.MilnorTorsion.CoverPaths
import Canon.Lemmas.Gauge.MilnorTorsion.SimplexCoordinates
import Canon.Lemmas.Gauge.TorsionInvariance.Proofs.Invariance
import Canon.Lemmas.Triangulation.HomologyVanishing

/-!
# The Reidemeister torsion of a flat connection, written out

Let `A` be a flat connection of a compact group of unitary matrices on a closed 3-manifold `M` with
universal covering `X`, and `K` a smooth triangulation of `M`.  A cochain of `K` with coefficients
in the flat bundle of the Lie algebra is a function on the simplices: its value at a simplex `s` is
the value at a chosen lift `σ s` to `X`.  The theorem of this file writes out Milnor's torsion of
these cochains, in the basis of the lifted simplices paired with an orthonormal basis of the Lie
algebra, and says that it is the Reidemeister torsion of `A`.

## Main results

* `Gauge.isReidemeisterTorsion_iff_eq_prod_lifted`: the torsion as a product of determinants.
* `Gauge.exists_lifted_det_ne_zero`: there are cochains with which the determinants are not zero.
-/

open scoped Manifold ContDiff Topology Matrix Matrix.Norms.L2Operator
open Set AlgebraicTopology Gauge.IsReidemeisterTorsion

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {n r : ℕ} {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}
  {B : LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℂ)}
  {M X Γ : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace X] [SimplyConnectedSpace X] {p : X → M} [Group Γ] [MulAction Γ X]
  {A : Connection (𝓡 3) M G} {K : TriangulationB M} {k m : ℕ → ℕ}
  {h : ∀ q, Module.Basis (Fin (k q)) ℝ (A.twistedCohomology q)}
  {v : Module.Basis (Fin r) ℝ (Submodule.span ℝ (lieAlgebra G))}
  {σ : ∀ q, K.Simplex q → C(stdSimplex ℝ (Fin (q + 1)), X)}
  {γ : ∀ q, K.Simplex (q + 1) → Fin (q + 2) → Γ} {x₁ : X} {P : X → Matrix (Fin n) (Fin n) ℂ}
  {η : ∀ q, Fin (k q) → LinearMap.ker (A.covariantExtDerivLinear q)}
  {z : ∀ q, Fin (k q) → K.Simplex q → Matrix (Fin n) (Fin n) ℂ}
  {a : ∀ q, Fin (m q) → K.Simplex q → Matrix (Fin n) (Fin n) ℂ}
  {b : ∀ q, Fin (m (q + 1)) → K.Simplex q → Matrix (Fin n) (Fin n) ℂ}
  {ε : ∀ q, K.Simplex q × Fin r ≃ (Fin (m q) ⊕ Fin (k q)) ⊕ Fin (m (q + 1))}
  {D : ∀ q, Matrix (K.Simplex q × Fin r) (K.Simplex q × Fin r) ℝ}

/-- The coordinates of the cochains `b q j` of degree `q`, as columns of a matrix of degree `q + 1`.
In degree zero there are none. -/
private def lowerCoordinates (B : LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℂ))
    (v : Module.Basis (Fin r) ℝ (Submodule.span ℝ (lieAlgebra G)))
    (b : ∀ q, Fin (m (q + 1)) → K.Simplex q → Matrix (Fin n) (Fin n) ℂ) :
    ∀ q, Matrix (Face (faces K) (q - 1) × Fin r) (Fin (m q)) ℝ
  | 0 => 0
  | q + 1 => Matrix.of fun x j => B (v x.2) (b q j (faceEquivSimplex K q x.1))

/-- The signs of the de Rham isomorphism do not change the products of the harmonic cocycles. -/
private theorem sign_smul_mul_transpose {ι κ : ℕ → Type} [∀ q, Fintype (ι q)] [∀ q, Fintype (κ q)]
    (Z : ∀ q, Matrix (ι q) (κ q) ℝ) (q : ℕ) :
    ((-1 : ℝ) ^ (q * (q + 1) / 2) • Z q) * ((-1 : ℝ) ^ (q * (q + 1) / 2) • Z q)ᵀ = Z q * (Z q)ᵀ ∧
      ((-1 : ℝ) ^ (q * (q + 1) / 2) • Z q)ᵀ * ((-1 : ℝ) ^ (q * (q + 1) / 2) • Z q) =
        (Z q)ᵀ * Z q := by
  have hs : (-1 : ℝ) ^ (q * (q + 1) / 2) * (-1 : ℝ) ^ (q * (q + 1) / 2) = 1 := by
    simp only [← mul_pow, neg_one_mul, neg_neg, one_pow]
  simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs, one_smul,
    and_self]

omit [ConnectedSpace M] in
/-- The frames given by the lifted simplices, and in them the integrals of closed forms in the
classes `h q j` over the lifted simplices: up to a sign they are cocycles in the classes of the
harmonic cocycles. -/
private theorem exists_frames_of_lifts (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ)
    (hc : IsCompact (G : Set (Matrix (Fin n) (Fin n) ℂ))) (hB : IsInvariantInnerProduct G B)
    (hv : ∀ i j, B (v i) (v j) = if i = j then 1 else 0) (hA : A.IsFlat)
    (hK : K.IsOfClass (𝓡 3) 1) (hp : IsQuotientCoveringMap p Γ)
    (hσ : ∀ q s x, p (σ q s x) = s.toSingular x)
    (hP : ∀ c : C(ℝ, X), c 0 = x₁ → ContMDiffOn 𝓘(ℝ) (𝓡 3) ∞ (p ∘ c) (Icc 0 1) →
      A.HasHolonomyAlong (p ∘ c) (P (c 1)))
    (hη : ∀ q j, Submodule.Quotient.mk (η q j) = h q j)
    (hz : ∀ q j s, z q j s = coverIntegral (𝓡 3) p P (η q j).1.1 (σ q s)) :
    ∃ (Q : X → G.units) (e : Finset (Fin K.numVertices) → Fin r → M → Matrix (Fin n) (Fin n) ℂ)
      (g : Finset (Fin K.numVertices) → Finset (Fin K.numVertices) → Matrix (Fin r) (Fin r) ℝ)
      (Z : ∀ q, Matrix (Face (faces K) q × Fin r) (Fin (k q)) ℝ),
      P = (fun x => (Q x).1.1) ∧ IsFrameSystem A B K e g ∧ IsHarmonicBasis A K e g h Z ∧
      (∀ q, (laplacian (faces K) g q + Z q * (Z q)ᵀ).det ≠ 0 ∧ ((Z q)ᵀ * Z q).det ≠ 0) ∧
      (∀ q (s : K.Simplex (q + 1)) i (γ : Γ),
        (∀ x, σ (q + 1) s (stdFace i x) = γ • σ q (s.face i) x) →
          g (s.face i).1 s.1 = Matrix.of fun i j =>
            B (v i) ((Q (γ • x₁)).1.1 * v j * (Q (γ • x₁)).1⁻¹.1)) ∧
      ∀ q, ∃ u : Matrix (Face (faces K) (q - 1) × Fin r) (Fin (k q)) ℝ,
        (Matrix.of fun x j => B (v x.2) (z q j (faceEquivSimplex K q x.1))) =
          (-1 : ℝ) ^ (q * (q + 1) / 2) • Z q + coboundary (faces K) g q (q - 1) * u := by
  obtain ⟨τ, Q, hτ, h1, hQτ, hQA⟩ := exists_coverTransport hG hc hA hp.continuous x₁
  obtain rfl : P = fun x => (Q x).1.1 := eq_of_hasHolonomyAlong_map hp.isCoveringMap
    (fun x c hc => by
      have h2 := hP ⟨c.extend, c.continuous_extend⟩ c.extend_zero hc
      rwa [ContinuousMap.coe_mk, c.extend_one] at h2)
    fun b c hc => by
      have h2 := hQA c hc
      rwa [h1, inv_one, one_mul] at h2
  have hA' := hasLocalFrames_of_isFlat hG hc hB hv hA
  obtain ⟨e, g, hFS, he, hg⟩ := hτ.exists_isFrameSystem_lift hG hc hB hA hv hp h1 hQτ hσ
  obtain ⟨Z, hZ, hdetZ⟩ := exists_isHarmonicBasis_of_frames h hA' hFS
  refine ⟨Q, e, g, Z, rfl, hFS, hZ, hdetZ, hg, fun q => ?_⟩
  let s : ℕ → ℝ := fun q => (-1) ^ (q * (q + 1) / 2)
  have hs : s q * s q = 1 := by
    simp only [s, ← mul_pow, neg_one_mul, neg_neg, one_pow]
  let z' : Matrix (Face (faces K) q × Fin r) (Fin (k q)) ℝ :=
    Matrix.of fun x j => B (v x.2) (z q j (faceEquivSimplex K q x.1))
  obtain ⟨u, hu⟩ := hZ.exists_eq_add hA' hFS (Y := s q • z') fun j => by
    refine ⟨η q j, hη q j, (isDeRhamCocycle_integralCochain hK hA' hFS (η q j)).congr
      (fun _ _ _ _ => rfl) fun t ht htc => funext fun i => ?_⟩
    have ht' : t ∈ faces K ∧ t.card = q + 1 := ⟨ht, by omega⟩
    rw [cochainExt_of_mem _ ht']
    refine congrArg (s q * ·) ?_
    refine Eq.trans ?_ (congrArg (B (v i)) ((hz q j (faceEquivSimplex K q ⟨t, ht'⟩)).trans
      (coverIntegral_eq_sum hK hA' hFS hB hG hv (η q j).1.2 (hσ q _) (he q _)))).symm
    exact (bilin_sum_smul hv _ i).symm
  refine ⟨s q • u, ?_⟩
  have h3 := congrArg (s q • ·) hu
  simpa only [smul_smul, hs, one_smul, smul_add, Matrix.mul_smul] using h3

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace X] [SimplyConnectedSpace X] in
/-- The coordinates of the coboundaries, the cocycles and the further cochains, in the faces and in
the simplices of the triangulation. -/
private theorem fromCols_lowerCoordinates (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ)
    (hB : IsInvariantInnerProduct G B) (hv : ∀ i j, B (v i) (v j) = if i = j then 1 else 0)
    {Q : X → G.units} {g : Finset (Fin K.numVertices) → Finset (Fin K.numVertices) →
      Matrix (Fin r) (Fin r) ℝ}
    (hg : ∀ q (s : K.Simplex (q + 1)) i, g (s.face i).1 s.1 = Matrix.of fun j l =>
      B (v j) ((Q (γ q s i • x₁)).1.1 * v l * (Q (γ q s i • x₁)).1⁻¹.1))
    (hb : ∀ q j s, b q j s ∈ Submodule.span ℝ (lieAlgebra G)) (hm : m 0 = 0)
    (ha : ∀ q j s, a (q + 1) j s = ∑ i : Fin (q + 2), (-1 : ℝ) ^ (i : ℕ) •
      ((Q (γ q s i • x₁)).1.1 * b q j (s.face i) * star (Q (γ q s i • x₁)).1.1))
    (hD : ∀ q x y, D q x y = B (v x.2) (Sum.elim (Sum.elim (a q) (z q)) (b q) (ε q y) x.1))
    (q : ℕ) :
    (Matrix.fromCols (Matrix.fromCols (coboundary (faces K) g q (q - 1) * lowerCoordinates B v b q)
      (Matrix.of fun x j => B (v x.2) (z q j (faceEquivSimplex K q x.1))))
      (lowerCoordinates B v b (q + 1))).submatrix id
        (((faceEquivSimplex K q).prodCongr (Equiv.refl _)).trans (ε q)) =
      (D q).submatrix ((faceEquivSimplex K q).prodCongr (Equiv.refl _))
        ((faceEquivSimplex K q).prodCongr (Equiv.refl _)) := by
  ext x y
  rw [Matrix.submatrix_apply, Matrix.submatrix_apply, hD]
  change Matrix.fromCols _ _ x (ε q ((faceEquivSimplex K q).prodCongr (Equiv.refl _) y)) = _
  rcases ε q ((faceEquivSimplex K q).prodCongr (Equiv.refl _) y) with (j | j) | j
  · cases q with
    | zero => exact (Fin.cast hm j).elim0
    | succ q =>
      refine (coboundary_mulVec_conj hB hG hv (hb q j) x.1
        (fun l => hg q (faceEquivSimplex K (q + 1) x.1) l) x.2).trans ?_
      refine Eq.trans ?_ (congrArg (B (v x.2)) (ha q j (faceEquivSimplex K (q + 1) x.1))).symm
      simp only [star_coe_units hG]
  · rfl
  · rfl

/-- **The Reidemeister torsion of a flat connection as a product of determinants.**  Every simplex
`s` of `K` has a lift `σ s` to the universal covering `X`, and the `i`-th face of `σ s` is the lift
of the `i`-th face of `s`, moved by the covering transformation `γ s i`.  The parallel transport of
`A` from `x₁` to `x` is `P x`, so that `P (g • x₁)` is the holonomy of `g`.

* The cocycles `z q j` are the integrals of `P η P⁻¹` over the lifted simplices, for closed forms
  `η` in the classes `h q j`.
* The cochains `b q j` have the coboundaries `a (q + 1) j`.
* The matrix `D q` has the coordinates of the `a q j`, `z q j` and `b q j` in the basis of the
  cochains given by the simplices and the orthonormal basis `v` of the Lie algebra.

If these cochains are a basis in every degree, then `t` is the torsion of `A` in the bases `h`
exactly when it is Milnor's torsion: the product of the `|det (D q)|` with the exponents
`(-1) ^ (q + 1)`. -/
theorem isReidemeisterTorsion_iff_eq_prod_lifted (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ)
    (hc : IsCompact (G : Set (Matrix (Fin n) (Fin n) ℂ))) (hB : IsInvariantInnerProduct G B)
    (hv : ∀ i j, B (v i) (v j) = if i = j then 1 else 0) (hA : A.IsFlat)
    (hK : K.IsOfClass (𝓡 3) 1) (hp : IsQuotientCoveringMap p Γ)
    (hσ : ∀ q s x, p (σ q s x) = s.toSingular x)
    (hγ : ∀ q s i x, σ (q + 1) s (stdFace i x) = γ q s i • σ q (s.face i) x)
    (hP : ∀ c : C(ℝ, X), c 0 = x₁ → ContMDiffOn 𝓘(ℝ) (𝓡 3) ∞ (p ∘ c) (Icc 0 1) →
      A.HasHolonomyAlong (p ∘ c) (P (c 1)))
    (hη : ∀ q j, Submodule.Quotient.mk (η q j) = h q j)
    (hz : ∀ q j s, z q j s = coverIntegral (𝓡 3) p P (η q j).1.1 (σ q s))
    (hb : ∀ q j s, b q j s ∈ Submodule.span ℝ (lieAlgebra G)) (hm : m 0 = 0)
    (ha : ∀ q j s, a (q + 1) j s = ∑ i : Fin (q + 2), (-1 : ℝ) ^ (i : ℕ) •
      (P (γ q s i • x₁) * b q j (s.face i) * star (P (γ q s i • x₁))))
    (hD : ∀ q x y, D q x y = B (v x.2) (Sum.elim (Sum.elim (a q) (z q)) (b q) (ε q y) x.1))
    (hdet : ∀ q, (D q).det ≠ 0) (t : ℝ) :
    IsReidemeisterTorsion A B h t ↔
      t = ∏ q ∈ Finset.range 4, |(D q).det| ^ ((-1 : ℤ) ^ (q + 1)) := by
  obtain ⟨Q, e, g, Z, rfl, hFS, hZ, hdetZ, hg, hu⟩ :=
    exists_frames_of_lifts hG hc hB hv hA hK hp hσ hP hη hz
  have hW := fromCols_lowerCoordinates hG hB hv (fun q s i => hg q s i _ (hγ q s i)) hb hm ha hD
  have h4 := fun q => (congrArg Matrix.det (hW q)).trans (Matrix.det_submatrix_equiv_self _ _)
  have h3 := sign_smul_mul_transpose Z
  have key : value (faces K) g Z =
      ∏ q ∈ Finset.range 4, |(D q).det| ^ ((-1 : ℤ) ^ (q + 1)) := by
    have h5 : value (faces K) g Z =
        value (faces K) g fun q => (-1 : ℝ) ^ (q * (q + 1) / 2) • Z q := by
      simp only [value, h3]
    have h6 := value_eq_prod_abs_det_of_det_ne_zero hFS.coboundary_mul_coboundary
      (Z := fun q => (-1 : ℝ) ^ (q * (q + 1) / 2) • Z q) (b := lowerCoordinates B v b)
      (fun q l => ⟨by rw [Matrix.mul_smul, ((hZ q).1 l).1, smul_zero],
        by rw [Matrix.mul_smul, ((hZ q).1 l).2, smul_zero]⟩)
      (fun q => by rw [(h3 q).1, (h3 q).2]; exact hdetZ q) hu
      (fun q => ((faceEquivSimplex K q).prodCongr (Equiv.refl _)).trans (ε q))
      fun q => by rw [h4]; exact hdet q
    simp only [h4] at h6
    have h7 : ∀ q, IsEmpty (K.Simplex q) → |(D q).det| ^ ((-1 : ℤ) ^ (q + 1)) = 1 :=
      fun q hq => by rw [Matrix.det_isEmpty, abs_one, one_zpow]
    rw [h5, h6]
    refine (Finset.prod_subset (Finset.range_mono (le_max_left _ 4)) fun q _ hq => h7 q
      (K.isEmpty_simplex_of_numVertices_le (by simpa using hq))).trans
        (Finset.prod_subset (Finset.range_mono (le_max_right K.numVertices 4)) fun q _ hq => h7 q
          ⟨fun s => ?_⟩).symm
    have h8 := K.card_le_of_chartedSpace (n := 3) s.2.1
    have h9 := s.2.2
    simp only [Finset.mem_range, not_lt] at hq
    omega
  rw [isReidemeisterTorsion_iff_of_isFrameSystem hG hc hB hA h hFS]
  constructor
  · rintro ⟨Z', hZ', hdet', rfl⟩
    exact (hZ'.value_eq_of_closed (hasLocalFrames_of_isFlat hG hc hB hv hA) hFS hFS hdet' hZ
      hdetZ).trans key
  · rintro rfl
    exact ⟨Z, hZ, hdetZ, key.symm⟩

omit [ConnectedSpace M] in
/-- **Adapted cochains exist.**  For all lifts of the simplices and all closed forms in the classes
`h q j` there are cochains `b` with coboundaries `a` such that the `a q j`, `z q j` and `b q j` are
a basis of the cochains in every degree. -/
theorem exists_lifted_det_ne_zero (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ)
    (hc : IsCompact (G : Set (Matrix (Fin n) (Fin n) ℂ))) (hB : IsInvariantInnerProduct G B)
    (hv : ∀ i j, B (v i) (v j) = if i = j then 1 else 0) (hA : A.IsFlat)
    (hK : K.IsOfClass (𝓡 3) 1) (hp : IsQuotientCoveringMap p Γ)
    (hσ : ∀ q s x, p (σ q s x) = s.toSingular x)
    (hγ : ∀ q s i x, σ (q + 1) s (stdFace i x) = γ q s i • σ q (s.face i) x)
    (hP : ∀ c : C(ℝ, X), c 0 = x₁ → ContMDiffOn 𝓘(ℝ) (𝓡 3) ∞ (p ∘ c) (Icc 0 1) →
      A.HasHolonomyAlong (p ∘ c) (P (c 1)))
    (hη : ∀ q j, Submodule.Quotient.mk (η q j) = h q j)
    (hz : ∀ q j s, z q j s = coverIntegral (𝓡 3) p P (η q j).1.1 (σ q s)) :
    ∃ (m : ℕ → ℕ) (a : ∀ q, Fin (m q) → K.Simplex q → Matrix (Fin n) (Fin n) ℂ)
      (b : ∀ q, Fin (m (q + 1)) → K.Simplex q → Matrix (Fin n) (Fin n) ℂ)
      (ε : ∀ q, K.Simplex q × Fin r ≃ (Fin (m q) ⊕ Fin (k q)) ⊕ Fin (m (q + 1))),
      (∀ q j s, b q j s ∈ Submodule.span ℝ (lieAlgebra G)) ∧ m 0 = 0 ∧
      (∀ q j s, a (q + 1) j s = ∑ i : Fin (q + 2), (-1 : ℝ) ^ (i : ℕ) •
        (P (γ q s i • x₁) * b q j (s.face i) * star (P (γ q s i • x₁)))) ∧
      ∀ q, (Matrix.of fun x y : K.Simplex q × Fin r =>
        B (v x.2) (Sum.elim (Sum.elim (a q) (z q)) (b q) (ε q y) x.1)).det ≠ 0 := by
  obtain ⟨Q, e, g, Z, rfl, hFS, hZ, hdetZ, hg, hu⟩ :=
    exists_frames_of_lifts hG hc hB hv hA hK hp hσ hP hη hz
  have h3 := sign_smul_mul_transpose Z
  obtain ⟨β, b₀, e₀, hβ, hne⟩ := exists_adapted_det_ne_zero hFS.coboundary_mul_coboundary
    (Z := fun q => (-1 : ℝ) ^ (q * (q + 1) / 2) • Z q)
    (fun q l => ⟨by rw [Matrix.mul_smul, ((hZ q).1 l).1, smul_zero],
      by rw [Matrix.mul_smul, ((hZ q).1 l).2, smul_zero]⟩)
    (fun q => by rw [(h3 q).1, (h3 q).2]; exact hdetZ q)
  let b : ∀ q, Fin (β (q + 1)) → K.Simplex q → Matrix (Fin n) (Fin n) ℂ := fun q j s =>
    ∑ i, b₀ (q + 1) ((faceEquivSimplex K q).symm s, i) j • (v i : Matrix (Fin n) (Fin n) ℂ)
  have hb : ∀ q j s, b q j s ∈ Submodule.span ℝ (lieAlgebra G) := fun q j s =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (v i).2
  let a : ∀ q, Fin (β q) → K.Simplex q → Matrix (Fin n) (Fin n) ℂ
    | 0 => 0
    | q + 1 => fun j s => ∑ i : Fin (q + 2), (-1 : ℝ) ^ (i : ℕ) •
      ((Q (γ q s i • x₁)).1.1 * b q j (s.face i) * star (Q (γ q s i • x₁)).1.1)
  refine ⟨β, a, b, fun q => ((faceEquivSimplex K q).prodCongr (Equiv.refl _)).symm.trans (e₀ q), hb,
    hβ, fun _ _ _ => rfl, fun q => ?_⟩
  have h4 := congrArg Matrix.det (fromCols_lowerCoordinates hG hB hv
    (fun q s i => hg q s i _ (hγ q s i)) hb hβ (a := a) (fun _ _ _ => rfl)
    (ε := fun q => ((faceEquivSimplex K q).prodCongr (Equiv.refl _)).symm.trans (e₀ q)) (z := z)
    (D := fun q => Matrix.of fun x y =>
      B (v x.2) (Sum.elim (Sum.elim (a q) (z q)) (b q)
        (((faceEquivSimplex K q).prodCongr (Equiv.refl _)).symm.trans (e₀ q) y) x.1))
    (fun _ _ _ => rfl) q)
  rw [Matrix.det_submatrix_equiv_self, ← Equiv.trans_assoc, Equiv.self_trans_symm,
    Equiv.refl_trans] at h4
  have h5 : ∀ q, lowerCoordinates B v b q = b₀ q := fun
    | 0 => Matrix.ext fun _ j => (Fin.cast hβ j).elim0
    | q + 1 => Matrix.ext fun x j => bilin_sum_smul hv _ x.2
  rw [h5, h5] at h4
  exact fun h => hne _ hu q (h4.trans h)

end Gauge
