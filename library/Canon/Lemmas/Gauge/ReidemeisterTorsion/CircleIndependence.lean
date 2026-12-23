/-
The torsion of the circle on every triangulation.
-/
import Canon.Lemmas.Gauge.ReidemeisterTorsion.CircleOrder
import Canon.Lemmas.Gauge.ReidemeisterTorsion.CycleValue
import Canon.Lemmas.Gauge.ReidemeisterTorsion.CircleTorsion

/-!
# Independence of the triangulation on the circle

For the trivial connection on the circle `ℝ / ℤ`, in the bases of the cohomology given by the
constant functions `∑ i, a i j • u i` and the forms `(∑ i, b i j • u i) dt`, every triangulation,
with every system of frames and every choice of harmonic cocycles, gives the same torsion
`|det b| / |det a|` of the cochain complex.

* `Gauge.sum_cycleSign_smul_eq_neg`: the cocycle of the form `X dt` adds up to `-X` once round
  every polygon.
* `Gauge.isReidemeisterTorsion_circle_iff`: the torsion of the circle is unique.
-/

namespace Gauge

open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator

open Manifold IsReidemeisterTorsion

set_option maxSynthPendingDepth 3

/-- The alternating sum over the faces of an edge `{x, y}`: the difference of the values at `{y}`
and at `{x}`, with the sign of the order of `x` and `y`. -/
theorem sum_sign_smul_erase_pair {N : ℕ} {α : Type*} [AddCommGroup α] [Module ℝ α]
    (θ : Finset (Fin N) → α) {x y : Fin N} (hxy : x ≠ y) :
    ∑ v ∈ ({x, y} : Finset (Fin N)),
      (-1 : ℝ) ^ (({x, y} : Finset (Fin N)).filter (· < v)).card •
        θ (({x, y} : Finset (Fin N)).erase v) =
      (if x < y then (1 : ℝ) else -1) • (θ {y} - θ {x}) := by
  have e1 : ({x, y} : Finset (Fin N)).erase x = {y} := Finset.erase_insert (by simpa using hxy)
  have e2 : ({x, y} : Finset (Fin N)).erase y = {x} := by
    rw [Finset.pair_comm]
    exact Finset.erase_insert (by simpa using hxy.symm)
  rw [Finset.sum_pair hxy, e1, e2]
  rcases lt_or_gt_of_ne hxy with h | h
  · simp [Finset.filter_insert, Finset.filter_singleton, h, not_lt.2 h.le, sub_eq_add_neg]
  · simp [Finset.filter_insert, Finset.filter_singleton, h, not_lt.2 h.le, sub_eq_add_neg]

section Comparison

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} {r : ℕ}

/-- **The cocycle of `X dt` on a polygon.**  On a triangulation of the circle whose edges go from
`σ i` to the cyclic successor, with angles `c i` outside the open stars of the vertices that
change by `δ i` over the edges, one turn in all, a cochain that corresponds to the form `X dt`
for the trivial connection and constant frames `u` adds up to `-X` once round the polygon. -/
theorem sum_cycleSign_smul_eq_neg {T : TriangulationB (FlatTorus 1)}
    {σ : Equiv.Perm (Fin T.numVertices)} {ε : Fin T.numVertices ≃ Face (faces T) 1}
    {c δ : Fin T.numVertices → ℝ} (hε : ∀ i, (ε i).1 = {σ i, σ (finRotate _ i)})
    (hc : ∀ i, ∀ x ∈ openStarB T {σ i}, x ≠ FlatTorus.angle (c i)) (hδ : ∑ i, δ i = 1)
    (hlift : ∀ i, ∀ x ∈ openStarB T {σ i, σ (finRotate _ i)},
      circleLift (c (finRotate _ i)) x = circleLift (c i) x - δ i)
    {u : Fin r → 𝔸} {X : 𝔸} (hX : X ∈ Submodule.span ℝ (lieAlgebra G))
    {z : Finset (Fin T.numVertices) → Fin r → ℝ}
    (hz : IsDeRhamCocycle (Connection.trivial (𝓡 1) (FlatTorus 1) G) T
      (fun s j => (openStarB T s).indicator fun _ => u j) 1 0 (fun _ => circleForm X) z) :
    ∑ i, cycleSign σ i • ∑ j, z (ε i).1 j • u j = -X := by
  obtain ⟨θ, h1, h0⟩ := hz
  have key : ∀ i, ∃ C : 𝔸, ∀ x ∈ openStarB T {σ i},
      θ {σ i} x ![] = circleLift (c i) x • X + C := by
    intro i
    have hf : ({σ i} : Finset (Fin T.numVertices)) ∈ faces T :=
      mem_faces.2 (T.singleton_mem (σ i))
    obtain ⟨C, -, hC⟩ := exists_eq_circleLift_smul_add_of_function (G := G)
      (f := fun x => θ {σ i} x ![]) (isOpen_openStar T {σ i})
      (isPreconnected_openStar T hf) (c := c i) (hc i) hX (fun x hx => by
        obtain ⟨a1, a2, a3⟩ := h1 {σ i} hf (Finset.card_singleton _) x hx
        rw [← Manifold.eq_constOfIsEmpty (θ {σ i})]
        exact ⟨a1, a2 ![], a3⟩)
    exact ⟨C, hC⟩
  choose C hC using key
  have hedge : ∀ i, cycleSign σ i • ∑ j, z (ε i).1 j • u j =
      -(δ i • X) + (C (finRotate _ i) - C i) := by
    intro i
    have hne : σ i ≠ σ (finRotate _ i) := by
      intro h
      have h2 := (ε i).2.2
      rw [hε i, h, Finset.insert_eq_of_mem (Finset.mem_singleton_self _),
        Finset.card_singleton] at h2
      omega
    obtain ⟨x, hx⟩ := openStar_nonempty T (ε i).2.1
    have e := h0 (ε i).1 (ε i).2.1 (ε i).2.2 x hx
    simp only [Set.indicator_of_mem hx] at e
    simp only [Finset.sum_apply, Pi.smul_apply, ContinuousAlternatingMap.sum_apply,
      ContinuousAlternatingMap.smul_apply] at e
    have h00 : (0 : Fin 0 → TangentSpace (𝓡 1) x) = ![] := Subsingleton.elim _ _
    rw [← e, hε i, sum_sign_smul_erase_pair (fun t => θ t x 0) hne, h00]
    rw [hε i] at hx
    rw [hC _ x (openStar_anti T (by simp) hx), hC _ x (openStar_anti T (by simp) hx),
      hlift i x hx]
    change cycleSign σ i • (cycleSign σ i • _) = _
    rw [smul_smul, cycleSign_mul_self, one_smul, sub_smul]
    abel
  rw [Finset.sum_congr rfl fun i _ => hedge i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Equiv.sum_comp (finRotate _) C, sub_self, add_zero, Finset.sum_neg_distrib, ← Finset.sum_smul,
    hδ, one_smul]

/-- **On every triangulation the torsion of the circle is the same.**  For the trivial connection
on a triangulated circle with constant frames `u`, every family of harmonic cocycles of the
classes of the functions `∑ i, a i j • u i` and of the forms `(∑ i, b i j • u i) dt`, for
invertible matrices `a` and `b`, gives the torsion `|det b| / |det a|` of the cochain complex. -/
theorem IsReidemeisterTorsion.IsHarmonicBasis.value_circle_of_triangulation
    {T : TriangulationB (FlatTorus 1)} {u : Fin r → 𝔸}
    (hu : ∀ j, u j ∈ Submodule.span ℝ (lieAlgebra G)) (hli : LinearIndependent ℝ u)
    {h : ∀ q, Module.Basis (Fin (circleBetti r q)) ℝ
      ((Connection.trivial (𝓡 1) (FlatTorus 1) G).twistedCohomology q)}
    {a b : Matrix (Fin r) (Fin r) ℝ}
    (h0 : ∀ j : Fin r, ∃ η : LinearMap.ker
        ((Connection.trivial (𝓡 1) (FlatTorus 1) G).covariantExtDerivLinear 0),
      (Submodule.Quotient.mk η :
          (Connection.trivial (𝓡 1) (FlatTorus 1) G).twistedCohomology 0) = h 0 j ∧
        ∀ x, η.1.1 x 0 = ∑ i, a i j • u i)
    (h1 : ∀ j : Fin r, ∃ η : LinearMap.ker
        ((Connection.trivial (𝓡 1) (FlatTorus 1) G).covariantExtDerivLinear 1),
      (Submodule.Quotient.mk η :
          (Connection.trivial (𝓡 1) (FlatTorus 1) G).twistedCohomology 1) = h 1 j ∧
        η.1.1 = circleForm (∑ i, b i j • u i))
    (ha : a.det ≠ 0) (hb : b.det ≠ 0)
    {Z : ∀ q, Matrix (Face (faces T) q × Fin r) (Fin (circleBetti r q)) ℝ}
    (hZ : IsHarmonicBasis (Connection.trivial (𝓡 1) (FlatTorus 1) G) T
      (fun s j => (openStarB T s).indicator fun _ => u j) (fun _ _ => 1) h Z) :
    value (faces T) (fun _ _ => (1 : Matrix (Fin r) (Fin r) ℝ)) Z = |b.det| / |a.det| := by
  obtain ⟨hN, hcard, σ, ε, c, δ, hε, hc, hδ, hlift⟩ := exists_cyclic_order T
  have hsing : ∀ v, ({v} : Finset (Fin T.numVertices)) ∈ faces T :=
    fun v => mem_faces.2 (T.singleton_mem v)
  have hN0 : (0 : ℝ) < T.numVertices := by
    exact_mod_cast (show 0 < T.numVertices by omega)
  set w : Matrix (Fin r) (Fin r) ℝ := (-((T.numVertices : ℝ)⁻¹)) • b with hw
  have e0 : ∀ (f : Face (faces T) 0) (p j : Fin r), Z 0 (f, p) j = a p j := by
    intro f p j
    obtain ⟨η', hη', hcoc⟩ := (hZ 0).2 j
    obtain ⟨η, hη, hval⟩ := h0 j
    rw [Connection.eq_of_mk_eq_mk_zero _ (hη'.trans hη.symm)] at hcoc
    obtain ⟨x, hx⟩ := openStar_nonempty T f.2.1
    have e := hcoc f.1 f.2.1 f.2.2 x hx
    rw [hval x] at e
    simp only [Set.indicator_of_mem hx, dif_pos f.2] at e
    exact (hli.eq_coords_of_eq e p).symm
  have e1 : ∀ (i : Fin T.numVertices) (p j : Fin r),
      Z 1 (ε i, p) j = cycleSign σ i * w p j := by
    intro i p j
    obtain ⟨η', hη', hcoc⟩ := (hZ 1).2 j
    obtain ⟨η, hη, hval⟩ := h1 j
    obtain ⟨ζ, hζ, hζd⟩ := Connection.exists_eq_add_of_mk_eq_mk_one _ (hη'.trans hη.symm)
    have hX : ∑ i, b i j • u i ∈ Submodule.span ℝ (lieAlgebra G) :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hu i)
    have hcoc2 := hcoc.add ((isDeRhamCocycle_covariantExtDeriv _ T
      (fun s j => (openStarB T s).indicator fun _ => u j) hζ).smul (-1))
    have he : ((fun _ : Finset (Fin T.numVertices) => η'.1.1) +
        (-1 : ℝ) • fun _ => (Connection.trivial (𝓡 1) (FlatTorus 1) G).covariantExtDeriv ζ) =
        fun _ => circleForm (∑ i, b i j • u i) := by
      funext s
      rw [Pi.add_apply, Pi.smul_apply, hζd, hval]
      simp
    rw [he, smul_zero, add_zero] at hcoc2
    have hsum := sum_cycleSign_smul_eq_neg hε hc hδ hlift hX hcoc2
    simp only [dif_pos (ε _).2, Finset.smul_sum, smul_smul] at hsum
    rw [Finset.sum_comm] at hsum
    simp only [← Finset.sum_smul, ← Finset.sum_neg_distrib, ← neg_smul] at hsum
    have hp := hli.eq_coords_of_eq hsum p
    have hk : ∀ i', cycleSign σ i' * Z 1 (ε i', p) j = cycleSign σ i * Z 1 (ε i, p) j := fun i' =>
      exists_eq_cycleSign_mul σ ε hsing hε (Z 1) ((hZ 1).1 0).2 p j i' i
    have hp' : ∑ i', cycleSign σ i' * Z 1 (ε i', p) j = -b p j := hp
    rw [Finset.sum_congr rfl fun i' _ => hk i', Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hp'
    rw [hw, Matrix.smul_apply, smul_eq_mul, neg_mul, ← mul_neg, ← hp',
      inv_mul_cancel_left₀ hN0.ne', ← mul_assoc, cycleSign_mul_self, one_mul]
  have hZe : Z = cycleCochains σ ε a w := by
    funext q
    match q with
    | 0 =>
      ext ⟨f, p⟩ j
      exact e0 f p j
    | 1 =>
      ext ⟨f, p⟩ j
      obtain ⟨i, rfl⟩ := ε.surjective f
      rw [e1 i p j]
      simp [cycleCochains]
    | q + 2 =>
      ext p j
      exact Fin.elim0 j
  have hwd : |w.det| = |b.det| / (T.numVertices : ℝ) ^ r := by
    rw [hw, Matrix.det_smul, Fintype.card_fin, abs_mul, abs_pow, abs_neg,
      abs_of_pos (inv_pos.2 hN0), inv_pow, inv_mul_eq_div]
  have hwne : w.det ≠ 0 := by
    intro h
    rw [h, abs_zero, eq_comm, div_eq_zero_iff] at hwd
    exact hwd.elim (fun h => hb (abs_eq_zero.1 h)) (pow_ne_zero _ hN0.ne')
  rw [hZe, value_cycleCochains σ ε hsing hε hcard hN a w ha hwne, hwd,
    mul_div_cancel₀ _ (pow_ne_zero _ hN0.ne')]

end Comparison

section Torsion

variable {n r : ℕ} {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}

/-- **The torsion of the circle is unique.**  Let `G` be a compact group of unitary matrices with
an invariant inner product `B` of its Lie algebra and let constant frames `u`, orthonormal for
`B`, be systems of frames of the trivial connection on the triangulations of the circle.  In the
bases of the cohomology given by the functions `∑ i, a i j • u i` and the forms
`(∑ i, b i j • u i) dt`, for invertible matrices `a` and `b`, the torsions are the number
`|det b| / |det a|` and no other: it does not depend on the triangulation, the frames or the
cocycles. -/
theorem isReidemeisterTorsion_circle_iff (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ)
    (hcp : IsCompact (G : Set (Matrix (Fin n) (Fin n) ℂ)))
    {B : LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℂ)} (hB : IsInvariantInnerProduct G B)
    (hflat : (Connection.trivial (𝓡 1) (FlatTorus 1) G).IsFlat)
    {u : Fin r → Matrix (Fin n) (Fin n) ℂ}
    (hu : ∀ j, u j ∈ Submodule.span ℝ (lieAlgebra G)) (hli : LinearIndependent ℝ u)
    (hFS : ∀ T : TriangulationB (FlatTorus 1),
      IsFrameSystem (Connection.trivial (𝓡 1) (FlatTorus 1) G) B T
        (fun s j => (openStarB T s).indicator fun _ => u j) (fun _ _ => 1))
    {h : ∀ q, Module.Basis (Fin (circleBetti r q)) ℝ
      ((Connection.trivial (𝓡 1) (FlatTorus 1) G).twistedCohomology q)}
    {a b : Matrix (Fin r) (Fin r) ℝ}
    (h0 : ∀ j : Fin r, ∃ η : LinearMap.ker
        ((Connection.trivial (𝓡 1) (FlatTorus 1) G).covariantExtDerivLinear 0),
      (Submodule.Quotient.mk η :
          (Connection.trivial (𝓡 1) (FlatTorus 1) G).twistedCohomology 0) = h 0 j ∧
        ∀ x, η.1.1 x 0 = ∑ i, a i j • u i)
    (h1 : ∀ j : Fin r, ∃ η : LinearMap.ker
        ((Connection.trivial (𝓡 1) (FlatTorus 1) G).covariantExtDerivLinear 1),
      (Submodule.Quotient.mk η :
          (Connection.trivial (𝓡 1) (FlatTorus 1) G).twistedCohomology 1) = h 1 j ∧
        η.1.1 = circleForm (∑ i, b i j • u i))
    (ha : a.det ≠ 0) (hb : b.det ≠ 0) (t : ℝ) :
    IsReidemeisterTorsion (Connection.trivial (𝓡 1) (FlatTorus 1) G) B h t ↔
      t = |b.det| / |a.det| := by
  constructor
  · rintro ⟨-, -, -, -, r', T, e, g, Z, hFS', hZ, -, rfl⟩
    obtain ⟨v, -⟩ := exists_mem_openStar_singleton T (FlatTorus.angle 0)
    obtain rfl : r = r' := (hFS T).rank_eq hFS' (mem_faces.2 (T.singleton_mem v))
    obtain ⟨Z₀, hZ₀, -, hv⟩ := hFS'.exists_isHarmonicBasis (hFS T) hZ
    rw [← hv]
    exact hZ₀.value_circle_of_triangulation hu hli h0 h1 ha hb
  · rintro rfl
    exact isReidemeisterTorsion_circle hG hcp hB hflat hu (hFS circleTriangulation) h0 h1 ha hb

/-- **The torsion of the circle for `SU(2)` is unique.**  For the trivial `SU(2)`-connection on
the circle `ℝ / ℤ` and the inner product `-Re tr (X Y)`, in the bases given by the functions
`∑ i, a i j • suTwoFrame i` and the forms `(∑ i, b i j • suTwoFrame i) dt`, the torsions are
`|det b| / |det a|` and no other. -/
theorem isReidemeisterTorsion_circle_specialUnitaryGroup_iff
    (hflat : (Connection.trivial (𝓡 1) (FlatTorus 1)
      (Matrix.specialUnitaryGroup (Fin 2) ℂ)).IsFlat)
    {h : ∀ q, Module.Basis (Fin (circleBetti 3 q)) ℝ
      ((Connection.trivial (𝓡 1) (FlatTorus 1)
        (Matrix.specialUnitaryGroup (Fin 2) ℂ)).twistedCohomology q)}
    {a b : Matrix (Fin 3) (Fin 3) ℝ}
    (h0 : ∀ j : Fin 3, ∃ η : LinearMap.ker ((Connection.trivial (𝓡 1) (FlatTorus 1)
        (Matrix.specialUnitaryGroup (Fin 2) ℂ)).covariantExtDerivLinear 0),
      (Submodule.Quotient.mk η : (Connection.trivial (𝓡 1) (FlatTorus 1)
          (Matrix.specialUnitaryGroup (Fin 2) ℂ)).twistedCohomology 0) = h 0 j ∧
        ∀ x, η.1.1 x 0 = ∑ i, a i j • suTwoFrame i)
    (h1 : ∀ j : Fin 3, ∃ η : LinearMap.ker ((Connection.trivial (𝓡 1) (FlatTorus 1)
        (Matrix.specialUnitaryGroup (Fin 2) ℂ)).covariantExtDerivLinear 1),
      (Submodule.Quotient.mk η : (Connection.trivial (𝓡 1) (FlatTorus 1)
          (Matrix.specialUnitaryGroup (Fin 2) ℂ)).twistedCohomology 1) = h 1 j ∧
        η.1.1 = circleForm (∑ i, b i j • suTwoFrame i))
    (ha : a.det ≠ 0) (hb : b.det ≠ 0) (t : ℝ) :
    IsReidemeisterTorsion (Connection.trivial (𝓡 1) (FlatTorus 1)
      (Matrix.specialUnitaryGroup (Fin 2) ℂ)) (traceForm 2) h t ↔ t = |b.det| / |a.det| :=
  isReidemeisterTorsion_circle_iff (specialUnitaryGroup_le_unitaryGroup 2)
    (isCompact_specialUnitaryGroup 2)
    (isInvariantInnerProduct_traceForm (specialUnitaryGroup_le_unitaryGroup 2)) hflat
    (fun j => Submodule.subset_span (suTwoFrame_mem_lieAlgebra j)) linearIndependent_suTwoFrame
    (fun T => by
      have hFS := isFrameSystem_trivial (I := 𝓡 1) T (fun _ => 1) (fun _ => by simp)
      simp only [rotatedFrame_one, Matrix.transpose_one, mul_one] at hFS
      exact hFS)
    h0 h1 ha hb t

end Torsion

end Gauge
