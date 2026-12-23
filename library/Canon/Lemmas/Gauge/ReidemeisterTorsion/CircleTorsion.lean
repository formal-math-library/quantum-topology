/-
The torsion of the trivial connection on the triangulated circle.
-/
import Canon.Lemmas.Gauge.ReidemeisterTorsion.CircleComparison
import Canon.Lemmas.Gauge.ReidemeisterTorsion.CircleValue
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Point
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Torsion
import Canon.Lemmas.Gauge.ReidemeisterTorsion.FrameChange
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Compact
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Positivity
import Canon.Lemmas.Gauge.CircleCohomology
import Canon.Lemmas.Manifold.DifferentialForm.Pullback

/-!
# The torsion of the trivial connection on the circle

The trivial connection on the circle `ℝ / ℤ`, for a group whose Lie algebra has a basis `u` of
`r` elements, has cohomology of rank `r` in the degrees zero and one: the classes of the constant
functions and of the forms `X dt` with constant coefficients.  Take the bases of the classes of
the constant functions `∑ i, a i j • u i` and of the forms `(∑ i, b i j • u i) dt`.  On the
triangulation by the boundary of a triangle, with the constant frames `u`:

* `Gauge.IsReidemeisterTorsion.IsHarmonicBasis.eq_circleCochains`: the harmonic cocycles of
  these classes are the constant cochains with the coefficients `a` in degree zero and, in degree
  one, the cochains with the coefficients `-b / 3` on the edges `{0, 1}` and `{1, 2}` and
  `b / 3` on the edge `{0, 2}`;
* `Gauge.IsReidemeisterTorsion.isHarmonicBasis_circleCochains`: these cochains are harmonic
  cocycles of these classes;
* `Gauge.isReidemeisterTorsion_circle`: so `|det b| / |det a|` is a torsion of the trivial
  connection in these bases, for a compact group of unitary matrices;
* `Gauge.IsReidemeisterTorsion.IsHarmonicBasis.value_circle`: on this triangulation with these
  frames the torsion of the cochain complex is determined;
* `Gauge.IsReidemeisterTorsion.IsHarmonicBasis.value_circle_of_isFrameSystem`: and so it is
  with every system of frames on this triangulation;
* `Gauge.isReidemeisterTorsion_circle_specialUnitaryGroup`: the case of `SU(2)` with the basis
  `Gauge.suTwoFrame` of its Lie algebra;
* `Gauge.exists_basis_twistedCohomology_circle`: there are such bases, for all invertible
  matrices `a` and `b`;
* `Gauge.exists_basis_isReidemeisterTorsion_circle`: for `SU(2)` there are such bases, and in
  them `|det b| / |det a|` is a torsion of the trivial connection.
-/

namespace Gauge

open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator

open Manifold IsReidemeisterTorsion

set_option maxSynthPendingDepth 3

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} {r : ℕ}

/-- **Exact forms.**  The zero cochain corresponds to the covariant derivative of a smooth
function with values in the Lie algebra: the function is a primitive over every open star, and
the differences of these primitives over the edges vanish. -/
theorem IsReidemeisterTorsion.isDeRhamCocycle_covariantExtDeriv (A : Connection I M G)
    (T : TriangulationB M) (e : Finset (Fin T.numVertices) → Fin r → M → 𝔸)
    {ζ : (x : M) → TangentSpace I x [⋀^Fin 0]→L[ℝ] 𝔸} (hζ : ζ ∈ lieAlgebraForms I M G 0) :
    IsDeRhamCocycle A T e 1 0 (fun _ => A.covariantExtDeriv ζ) 0 := by
  refine ⟨fun _ => ζ, fun s _ _ x _ => ⟨hζ.1.contDiffWithinAt x, fun v => hζ.2 x v, rfl⟩, ?_⟩
  intro s _ hcard x _
  simp only [Finset.sum_apply, Pi.smul_apply, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply, Pi.zero_apply, zero_smul, Finset.sum_const_zero]
  rw [← Finset.sum_smul, sum_sign_of_card_eq_two s hcard, zero_smul]

/-- Two closed forms of degree zero with the same class are equal. -/
theorem Connection.eq_of_mk_eq_mk_zero (A : Connection I M G)
    {η η' : LinearMap.ker (A.covariantExtDerivLinear 0)}
    (h : (Submodule.Quotient.mk η : A.twistedCohomology 0) = Submodule.Quotient.mk η') :
    η = η' := by
  have h1 := (Submodule.Quotient.eq _).1 h
  have h2 : (η - η').1.1 = 0 := (Submodule.mem_bot ℝ).1 h1
  refine Subtype.ext (Subtype.ext ?_)
  have h3 : η.1.1 - η'.1.1 = 0 := h2
  exact sub_eq_zero.1 h3

/-- Two closed forms of degree one with the same class differ by the covariant derivative of a
smooth function with values in the Lie algebra. -/
theorem Connection.exists_eq_add_of_mk_eq_mk_one (A : Connection I M G)
    {η η' : LinearMap.ker (A.covariantExtDerivLinear 1)}
    (h : (Submodule.Quotient.mk η : A.twistedCohomology 1) = Submodule.Quotient.mk η') :
    ∃ ζ ∈ lieAlgebraForms I M G 0, A.covariantExtDeriv ζ = η.1.1 - η'.1.1 := by
  obtain ⟨ζ, hζ⟩ := (Submodule.Quotient.eq _).1 h
  exact ⟨ζ.1, ζ.2, hζ⟩

end General

section Circle

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} {r : ℕ}

/-- **The harmonic cocycles of the circle.**  On the circle triangulated by the boundary of a
triangle, with the trivial connection and the constant frames `u`, let the bases of the
cohomology be the classes of the constant functions `∑ i, a i j • u i` in degree zero and of the
forms `(∑ i, b i j • u i) dt` in degree one.  Then the matrices of harmonic cocycles are
determined: in degree zero the constant cochains with the coefficients `a`, and in degree one
the cochains with the coefficients `-b / 3` on the edges `{0, 1}` and `{1, 2}` and `b / 3` on
the edge `{0, 2}`. -/
theorem IsReidemeisterTorsion.IsHarmonicBasis.eq_circleCochains {u : Fin r → 𝔸}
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
    {Z : ∀ q, Matrix (Face (faces circleTriangulation) q × Fin r) (Fin (circleBetti r q)) ℝ}
    (hZ : IsHarmonicBasis (Connection.trivial (𝓡 1) (FlatTorus 1) G) circleTriangulation
      (fun s j => (openStarB circleTriangulation s).indicator fun _ => u j) (fun _ _ => 1) h Z) :
    Z = circleCochains (faces circleTriangulation) a (-(1 / 3 : ℝ) • b) := by
  have hF : faces circleTriangulation = circleFaces :=
    faces_circleTriangulation.trans polygonFaces_zero
  refine Gauge.IsReidemeisterTorsion.eq_circleCochains Z a _ ?_ ?_
  · intro s hs i j
    obtain ⟨-, hcoc⟩ := hZ 0
    obtain ⟨η', hη'cls, hη'coc⟩ := hcoc j
    obtain ⟨η, hηcls, hηval⟩ := h0 j
    have hηη' : η' = η := Connection.eq_of_mk_eq_mk_zero _ (hη'cls.trans hηcls.symm)
    obtain ⟨x, hx⟩ := openStar_nonempty circleTriangulation hs.1
    have e := hη'coc s hs.1 hs.2 x hx
    rw [hηη', hηval x] at e
    simp only [Set.indicator_of_mem hx, dif_pos hs] at e
    exact (hli.eq_coords_of_eq e i).symm
  · intro s hs i j
    obtain ⟨hharm, hcoc⟩ := hZ 1
    obtain ⟨η', hη'cls, hη'coc⟩ := hcoc j
    obtain ⟨η, hηcls, hηval⟩ := h1 j
    obtain ⟨ζ, hζ, hζd⟩ :=
      Connection.exists_eq_add_of_mk_eq_mk_one _ (hη'cls.trans hηcls.symm)
    have hX : ∑ i, b i j • u i ∈ Submodule.span ℝ (lieAlgebra G) :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hu i)
    have hcoc2 := hη'coc.add ((isDeRhamCocycle_covariantExtDeriv _ circleTriangulation
      (fun s j => (openStarB circleTriangulation s).indicator fun _ => u j) hζ).smul (-1))
    have e1 : ((fun _ : Finset (Fin circleTriangulation.numVertices) => η'.1.1) +
        (-1 : ℝ) • fun _ => (Connection.trivial (𝓡 1) (FlatTorus 1) G).covariantExtDeriv ζ) =
        fun _ => circleForm (∑ i, b i j • u i) := by
      funext s
      rw [Pi.add_apply, Pi.smul_apply, hζd, hηval]
      simp
    rw [e1, smul_zero, add_zero] at hcoc2
    have e2 := (isDeRhamCocycle_circleForm_iff hu hX _).1 hcoc2
    have h01 : ({0, 1} : Finset (Fin 3)) ∈ faces circleTriangulation ∧
        ({0, 1} : Finset (Fin 3)).card = 1 + 1 := ⟨mem_faces_circleTriangulation (by decide), rfl⟩
    have h12 : ({1, 2} : Finset (Fin 3)) ∈ faces circleTriangulation ∧
        ({1, 2} : Finset (Fin 3)).card = 1 + 1 := ⟨mem_faces_circleTriangulation (by decide), rfl⟩
    have h02 : ({0, 2} : Finset (Fin 3)) ∈ faces circleTriangulation ∧
        ({0, 2} : Finset (Fin 3)).card = 1 + 1 := ⟨mem_faces_circleTriangulation (by decide), rfl⟩
    simp only [dif_pos h01, dif_pos h12, dif_pos h02] at e2
    rw [← Finset.sum_neg_distrib] at e2
    simp only [← neg_smul] at e2
    have e3 := hli.eq_coords_of_eq e2 i
    obtain ⟨e4, e5⟩ := eq_of_transpose_coboundary_mul_eq_zero hF (Z 1) (hharm 0).2 h01 h12 h02 i j
    rcases eq_of_mem_faces_circleTriangulation_of_card hs.1 hs.2 with rfl | rfl | rfl
    · rw [if_neg (by decide), one_mul, Matrix.smul_apply, smul_eq_mul]
      linarith
    · rw [if_neg (by decide), one_mul, Matrix.smul_apply, smul_eq_mul]
      linarith
    · rw [if_pos rfl, Matrix.smul_apply, smul_eq_mul]
      linarith

/-- **The harmonic cocycles of the circle exist.**  On the circle triangulated by the boundary
of a triangle, with the trivial connection and the constant frames `u`, the constant cochains
with the coefficients `a` and the cochains of degree one with the coefficients `-b / 3` on the
edges `{0, 1}` and `{1, 2}` and `b / 3` on the edge `{0, 2}` are the harmonic cocycles of the
classes of the constant functions `∑ i, a i j • u i` and of the forms `(∑ i, b i j • u i) dt`. -/
theorem IsReidemeisterTorsion.isHarmonicBasis_circleCochains {u : Fin r → 𝔸}
    (hu : ∀ j, u j ∈ Submodule.span ℝ (lieAlgebra G))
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
        η.1.1 = circleForm (∑ i, b i j • u i)) :
    IsHarmonicBasis (Connection.trivial (𝓡 1) (FlatTorus 1) G) circleTriangulation
      (fun s j => (openStarB circleTriangulation s).indicator fun _ => u j) (fun _ _ => 1) h
      (circleCochains (faces circleTriangulation) a (-(1 / 3 : ℝ) • b)) := by
  have hF : faces circleTriangulation = circleFaces :=
    faces_circleTriangulation.trans polygonFaces_zero
  intro q
  refine ⟨fun p => ⟨coboundary_mul_circleCochains hF a _ p q,
    transpose_coboundary_mul_circleCochains hF a _ p q⟩, ?_⟩
  match q with
  | 0 =>
    intro j
    obtain ⟨η, hηcls, hηval⟩ := h0 j
    refine ⟨η, hηcls, ?_⟩
    intro s hs hcard x hx
    rw [hηval x]
    simp only [Set.indicator_of_mem hx, dif_pos (And.intro hs hcard)]
    rfl
  | 1 =>
    intro j
    obtain ⟨η, hηcls, hηval⟩ := h1 j
    refine ⟨η, hηcls, ?_⟩
    have hX : ∑ i, b i j • u i ∈ Submodule.span ℝ (lieAlgebra G) :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hu i)
    rw [hηval]
    refine (isDeRhamCocycle_circleForm_iff hu hX _).2 ?_
    have h01 : ({0, 1} : Finset (Fin 3)) ∈ faces circleTriangulation ∧
        ({0, 1} : Finset (Fin 3)).card = 1 + 1 := ⟨mem_faces_circleTriangulation (by decide), rfl⟩
    have h12 : ({1, 2} : Finset (Fin 3)) ∈ faces circleTriangulation ∧
        ({1, 2} : Finset (Fin 3)).card = 1 + 1 := ⟨mem_faces_circleTriangulation (by decide), rfl⟩
    have h02 : ({0, 2} : Finset (Fin 3)) ∈ faces circleTriangulation ∧
        ({0, 2} : Finset (Fin 3)).card = 1 + 1 := ⟨mem_faces_circleTriangulation (by decide), rfl⟩
    simp only [dif_pos h01, dif_pos h12, dif_pos h02]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← neg_smul]
    congr 1
    change (if ({0, 1} : Finset (Fin 3)) = {0, 2} then (-1 : ℝ) else 1) * (-(1 / 3 : ℝ) • b) i j +
      (if ({1, 2} : Finset (Fin 3)) = {0, 2} then (-1 : ℝ) else 1) * (-(1 / 3 : ℝ) • b) i j -
      (if ({0, 2} : Finset (Fin 3)) = {0, 2} then (-1 : ℝ) else 1) * (-(1 / 3 : ℝ) • b) i j =
        -b i j
    rw [if_neg (by decide), if_neg (by decide), if_pos rfl, Matrix.smul_apply, smul_eq_mul]
    ring
  | q + 2 =>
    intro j
    exact Fin.elim0 j

end Circle

section Bases

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} {r : ℕ}

/-- The form `X dt` on the circle is the form with the constant coefficient `X` on the flat
torus of dimension one. -/
theorem circleForm_eq_constForm (X : 𝔸) :
    circleForm X = FlatTorus.constForm (fun _ : Fin 1 => X) := by
  funext q
  refine ContinuousAlternatingMap.ext fun v => ?_
  have hv : v = ![v 0] := by
    funext j
    fin_cases j
    rfl
  rw [hv]
  refine (circleForm_apply X q (v 0)).trans ?_
  refine Eq.trans ?_ (FlatTorus.constForm_apply (fun _ : Fin 1 => X) q (v 0)).symm
  simp

/-- The family of bases of the cohomology of a connection on the circle made of a basis of `r`
elements in degree zero, a basis of `r` elements in degree one, and the empty bases above. -/
noncomputable def circleBasis (A : Connection (𝓡 1) (FlatTorus 1) G)
    (h0 : Module.Basis (Fin r) ℝ (A.twistedCohomology 0))
    (h1 : Module.Basis (Fin r) ℝ (A.twistedCohomology 1))
    (hs : ∀ q, Subsingleton (A.twistedCohomology (q + 2))) :
    ∀ q, Module.Basis (Fin (circleBetti r q)) ℝ (A.twistedCohomology q)
  | 0 => h0
  | 1 => h1
  | q + 2 => @Module.Basis.empty (Fin 0) ℝ (A.twistedCohomology (q + 2)) _ _ _ (hs q) inferInstance

/-- Bases of `r` elements of the cohomology of a connection on the circle in the degrees zero and
one are the members of a family of bases in all degrees. -/
theorem exists_basis_circleBetti (A : Connection (𝓡 1) (FlatTorus 1) G)
    (h0 : Module.Basis (Fin r) ℝ (A.twistedCohomology 0))
    (h1 : Module.Basis (Fin r) ℝ (A.twistedCohomology 1))
    (hs : ∀ q, Subsingleton (A.twistedCohomology (q + 2))) :
    ∃ h : ∀ q, Module.Basis (Fin (circleBetti r q)) ℝ (A.twistedCohomology q),
      (∀ j, h 0 j = h0 j) ∧ ∀ j, h 1 j = h1 j :=
  ⟨circleBasis A h0 h1 hs, fun _ => rfl, fun _ => rfl⟩

/-- **Bases of the cohomology of the circle.**  If `u` is a basis of the span of the Lie algebra
and `a` and `b` are invertible matrices, the cohomology of the trivial connection on the circle
`ℝ / ℤ` has bases made of the classes of the constant functions `∑ i, a i j • u i` in degree
zero and of the forms `(∑ i, b i j • u i) dt` in degree one. -/
theorem exists_basis_twistedCohomology_circle [FiniteDimensional ℝ 𝔸] {u : Fin r → 𝔸}
    (hli : LinearIndependent ℝ u)
    (hspan : Submodule.span ℝ (Set.range u) = Submodule.span ℝ (lieAlgebra G))
    (a b : Matrix (Fin r) (Fin r) ℝ) (ha : a.det ≠ 0) (hb : b.det ≠ 0) :
    ∃ h : ∀ q, Module.Basis (Fin (circleBetti r q)) ℝ
        ((Connection.trivial (𝓡 1) (FlatTorus 1) G).twistedCohomology q),
      (∀ j : Fin r, ∃ η : LinearMap.ker
          ((Connection.trivial (𝓡 1) (FlatTorus 1) G).covariantExtDerivLinear 0),
        (Submodule.Quotient.mk η :
            (Connection.trivial (𝓡 1) (FlatTorus 1) G).twistedCohomology 0) = h 0 j ∧
          ∀ x, η.1.1 x 0 = ∑ i, a i j • u i) ∧
      ∀ j : Fin r, ∃ η : LinearMap.ker
          ((Connection.trivial (𝓡 1) (FlatTorus 1) G).covariantExtDerivLinear 1),
        (Submodule.Quotient.mk η :
            (Connection.trivial (𝓡 1) (FlatTorus 1) G).twistedCohomology 1) = h 1 j ∧
          η.1.1 = circleForm (∑ i, b i j • u i) := by
  have H0 := exists_basis_twistedCohomology_zero_circle (G := G) hli hspan a ha
  have H1 := exists_basis_twistedCohomology_one_circle (G := G) hli hspan b hb
  cases H0 with | intro h0 hh0 =>
  cases H1 with | intro h1 hh1 =>
  have H := exists_basis_circleBetti _ h0 h1
    (subsingleton_twistedCohomology_circle (Connection.trivial (𝓡 1) (FlatTorus 1) G))
  cases H with | intro h e =>
  refine ⟨h, fun j => ?_, fun j => ?_⟩
  · cases hh0 j with | intro η hη =>
    exact ⟨η, hη.1.trans (e.1 j).symm, hη.2⟩
  · cases hh1 j with | intro η hη =>
    exact ⟨η, hη.1.trans (e.2 j).symm, hη.2.trans (circleForm_eq_constForm _).symm⟩

end Bases

section Torsion

variable {n r : ℕ} {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}

/-- **The torsion of the circle.**  Let `G` be a compact group of unitary matrices with an
invariant inner product `B` of its Lie algebra, let `u` be constant frames of the trivial
connection on the circle `ℝ / ℤ`, orthonormal for `B`, and let the bases of the cohomology be the
classes of the constant functions `∑ i, a i j • u i` in degree zero and of the forms
`(∑ i, b i j • u i) dt` in degree one, for invertible matrices `a` and `b`.  Then
`|det b| / |det a|` is a torsion of the trivial connection for `B` in these bases, computed on
the triangulation by the boundary of a triangle.  It
does not depend on the length of the circle: multiplying a basis of degree one by `λ`
multiplies the torsion by `|λ| ^ r`, and multiplying a basis of degree zero by `λ` divides it by
`|λ| ^ r`. -/
theorem isReidemeisterTorsion_circle (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ)
    (hcp : IsCompact (G : Set (Matrix (Fin n) (Fin n) ℂ)))
    {B : LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℂ)} (hB : IsInvariantInnerProduct G B)
    (hflat : (Connection.trivial (𝓡 1) (FlatTorus 1) G).IsFlat)
    {u : Fin r → Matrix (Fin n) (Fin n) ℂ}
    (hu : ∀ j, u j ∈ Submodule.span ℝ (lieAlgebra G))
    (hFS : IsFrameSystem (Connection.trivial (𝓡 1) (FlatTorus 1) G) B
      circleTriangulation (fun s j => (openStarB circleTriangulation s).indicator fun _ => u j)
      (fun _ _ => 1))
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
    (ha : a.det ≠ 0) (hb : b.det ≠ 0) :
    IsReidemeisterTorsion (Connection.trivial (𝓡 1) (FlatTorus 1) G) B h
      (|b.det| / |a.det|) := by
  have hF : faces circleTriangulation = circleFaces :=
    faces_circleTriangulation.trans polygonFaces_zero
  have hZ := isHarmonicBasis_circleCochains hu h0 h1
  have hc : (-(1 / 3 : ℝ) • b).det ≠ 0 := by
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hb
  have hval : value (faces circleTriangulation) (fun _ _ => (1 : Matrix (Fin r) (Fin r) ℝ))
      (circleCochains (faces circleTriangulation) a (-(1 / 3 : ℝ) • b)) =
        |b.det| / |a.det| := by
    rw [value_circleCochains hF a _ ha hc, Matrix.det_smul, Fintype.card_fin, abs_mul,
      abs_pow, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3), ← mul_assoc, ← mul_pow]
    norm_num
  rw [← hval]
  exact isReidemeisterTorsion_value hG hcp hB hflat hFS hZ
    (det_circleCochains_ne_zero hF a _ ha hc)

/-- **On the triangle the torsion of the circle is determined.**  On the circle triangulated by
the boundary of a triangle, with the trivial connection and the constant frames `u`, every
family of harmonic cocycles of the classes of the constant functions `∑ i, a i j • u i` and of
the forms `(∑ i, b i j • u i) dt`, for invertible matrices `a` and `b`, gives the torsion
`|det b| / |det a|` of the cochain complex. -/
theorem IsReidemeisterTorsion.IsHarmonicBasis.value_circle {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}
    {u : Fin r → Matrix (Fin n) (Fin n) ℂ}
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
    {Z : ∀ q, Matrix (Face (faces circleTriangulation) q × Fin r) (Fin (circleBetti r q)) ℝ}
    (hZ : IsHarmonicBasis (Connection.trivial (𝓡 1) (FlatTorus 1) G) circleTriangulation
      (fun s j => (openStarB circleTriangulation s).indicator fun _ => u j) (fun _ _ => 1) h Z) :
    value (faces circleTriangulation) (fun _ _ => (1 : Matrix (Fin r) (Fin r) ℝ)) Z =
      |b.det| / |a.det| := by
  have hF : faces circleTriangulation = circleFaces :=
    faces_circleTriangulation.trans polygonFaces_zero
  have hc : (-(1 / 3 : ℝ) • b).det ≠ 0 := by
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hb
  rw [hZ.eq_circleCochains hu hli h0 h1, value_circleCochains hF a _ ha hc, Matrix.det_smul,
    Fintype.card_fin, abs_mul, abs_pow, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3),
    ← mul_assoc, ← mul_pow]
  norm_num

/-- **On the triangle every system of frames gives the torsion of the circle.**  On the circle
triangulated by the boundary of a triangle, with the trivial connection, suppose that the
constant frames `u` are a system of frames.  Then every system of frames, with every family of
harmonic cocycles of the classes of the constant functions `∑ i, a i j • u i` and of the forms
`(∑ i, b i j • u i) dt`, for invertible matrices `a` and `b`, gives the torsion
`|det b| / |det a|` of the cochain complex. -/
theorem IsReidemeisterTorsion.IsHarmonicBasis.value_circle_of_isFrameSystem
    {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)} {B : LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℂ)}
    {u : Fin r → Matrix (Fin n) (Fin n) ℂ}
    (hu : ∀ j, u j ∈ Submodule.span ℝ (lieAlgebra G)) (hli : LinearIndependent ℝ u)
    (hFS : IsFrameSystem (Connection.trivial (𝓡 1) (FlatTorus 1) G) B circleTriangulation
      (fun s j => (openStarB circleTriangulation s).indicator fun _ => u j) (fun _ _ => 1))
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
    {e : Finset (Fin circleTriangulation.numVertices) → Fin r → FlatTorus 1 →
      Matrix (Fin n) (Fin n) ℂ}
    {g : Finset (Fin circleTriangulation.numVertices) →
      Finset (Fin circleTriangulation.numVertices) → Matrix (Fin r) (Fin r) ℝ}
    (hFS' : IsFrameSystem (Connection.trivial (𝓡 1) (FlatTorus 1) G) B circleTriangulation e g)
    {Z : ∀ q, Matrix (Face (faces circleTriangulation) q × Fin r) (Fin (circleBetti r q)) ℝ}
    (hZ : IsHarmonicBasis (Connection.trivial (𝓡 1) (FlatTorus 1) G) circleTriangulation e g h Z) :
    value (faces circleTriangulation) g Z = |b.det| / |a.det| := by
  obtain ⟨Z₀, hZ₀, -, hv⟩ := hFS'.exists_isHarmonicBasis hFS hZ
  rw [← hv]
  exact hZ₀.value_circle hu hli h0 h1 ha hb

/-- The constant frames `suTwoFrame` are a system of frames of the trivial `SU(2)`-connection
on the circle triangulated by the boundary of a triangle. -/
theorem isFrameSystem_circle_specialUnitaryGroup :
    IsFrameSystem (Connection.trivial (𝓡 1) (FlatTorus 1)
        (Matrix.specialUnitaryGroup (Fin 2) ℂ)) (traceForm 2) circleTriangulation
      (fun s j => (openStarB circleTriangulation s).indicator fun _ => suTwoFrame j)
      (fun _ _ => 1) := by
  have hFS := isFrameSystem_trivial (I := 𝓡 1) circleTriangulation (fun _ => 1)
    (fun _ => by simp)
  simp only [rotatedFrame_one, Matrix.transpose_one, mul_one] at hFS
  exact hFS

/-- **The torsion of the circle for `SU(2)`.**  For the trivial `SU(2)`-connection on the circle
`ℝ / ℤ` and the inner product `-Re tr (X Y)`, in the bases of the cohomology given by the
classes of the constant functions `∑ i, a i j • suTwoFrame i` and of the forms
`(∑ i, b i j • suTwoFrame i) dt`, for invertible matrices `a` and `b`, the number
`|det b| / |det a|` is a torsion. -/
theorem isReidemeisterTorsion_circle_specialUnitaryGroup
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
    (ha : a.det ≠ 0) (hb : b.det ≠ 0) :
    IsReidemeisterTorsion (Connection.trivial (𝓡 1) (FlatTorus 1)
      (Matrix.specialUnitaryGroup (Fin 2) ℂ)) (traceForm 2) h (|b.det| / |a.det|) :=
  isReidemeisterTorsion_circle (specialUnitaryGroup_le_unitaryGroup 2)
    (isCompact_specialUnitaryGroup 2)
    (isInvariantInnerProduct_traceForm (specialUnitaryGroup_le_unitaryGroup 2)) hflat
    (fun j => Submodule.subset_span (suTwoFrame_mem_lieAlgebra j))
    isFrameSystem_circle_specialUnitaryGroup h0 h1 ha hb

/-- The matrices `suTwoFrame` span the Lie algebra of `SU(2)`. -/
theorem span_range_suTwoFrame :
    Submodule.span ℝ (Set.range suTwoFrame) =
      Submodule.span ℝ (lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ)) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span (suTwoFrame_mem_lieAlgebra i)
  · intro Y hY
    obtain ⟨h1, h2⟩ := conjTranspose_eq_neg_of_mem_span_lieAlgebra hY
    obtain ⟨c, rfl⟩ := exists_coordinates_suTwoFrame h1 h2
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- **The torsion of the circle for `SU(2)`, with its bases.**  For all invertible matrices `a`
and `b` the cohomology of the trivial `SU(2)`-connection on the circle `ℝ / ℤ` has bases `h`
made of the classes of the constant functions `∑ i, a i j • suTwoFrame i` in degree zero and of
the forms `(∑ i, b i j • suTwoFrame i) dt` in degree one, and `|det b| / |det a|` is a torsion
of the trivial connection in these bases, for the inner product `-Re tr (X Y)`. -/
theorem exists_basis_isReidemeisterTorsion_circle
    (hflat : (Connection.trivial (𝓡 1) (FlatTorus 1)
      (Matrix.specialUnitaryGroup (Fin 2) ℂ)).IsFlat)
    (a b : Matrix (Fin 3) (Fin 3) ℝ) (ha : a.det ≠ 0) (hb : b.det ≠ 0) :
    ∃ h : ∀ q, Module.Basis (Fin (circleBetti 3 q)) ℝ
        ((Connection.trivial (𝓡 1) (FlatTorus 1)
          (Matrix.specialUnitaryGroup (Fin 2) ℂ)).twistedCohomology q),
      (∀ j : Fin 3, ∃ η : LinearMap.ker ((Connection.trivial (𝓡 1) (FlatTorus 1)
          (Matrix.specialUnitaryGroup (Fin 2) ℂ)).covariantExtDerivLinear 0),
        (Submodule.Quotient.mk η : (Connection.trivial (𝓡 1) (FlatTorus 1)
            (Matrix.specialUnitaryGroup (Fin 2) ℂ)).twistedCohomology 0) = h 0 j ∧
          ∀ x, η.1.1 x 0 = ∑ i, a i j • suTwoFrame i) ∧
      (∀ j : Fin 3, ∃ η : LinearMap.ker ((Connection.trivial (𝓡 1) (FlatTorus 1)
          (Matrix.specialUnitaryGroup (Fin 2) ℂ)).covariantExtDerivLinear 1),
        (Submodule.Quotient.mk η : (Connection.trivial (𝓡 1) (FlatTorus 1)
            (Matrix.specialUnitaryGroup (Fin 2) ℂ)).twistedCohomology 1) = h 1 j ∧
          η.1.1 = circleForm (∑ i, b i j • suTwoFrame i)) ∧
      IsReidemeisterTorsion (Connection.trivial (𝓡 1) (FlatTorus 1)
        (Matrix.specialUnitaryGroup (Fin 2) ℂ)) (traceForm 2) h (|b.det| / |a.det|) := by
  have H := exists_basis_twistedCohomology_circle
    (G := Matrix.specialUnitaryGroup (Fin 2) ℂ) linearIndependent_suTwoFrame
    span_range_suTwoFrame a b ha hb
  cases H with | intro h hh =>
  exact ⟨h, hh.1, hh.2, isReidemeisterTorsion_circle_specialUnitaryGroup hflat hh.1 hh.2 ha hb⟩

end Torsion

end Gauge
