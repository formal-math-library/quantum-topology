/-
Families over the triangle for which the tori of a multi-diagram are totally real.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.Regularity
import Canon.Lemmas.FloerAnalysis.TRI.TriangleBoundedCharts
import Canon.Lemmas.Manifold.ChartTransport

/-!
# Families for which the tori are totally real

Compactness of holomorphic triangles in the charts of the strip asks of a family of almost complex
structures over the triangle that the tori of the diagram be totally real and that the family equal
paths near the vertices.  This holds for the families that are nearly symmetric, and for those that
a diffeomorphism carries to such families for another complex structure of the surface.

## Main definitions

* `IsTorusFamily`: families of almost complex structures with totally real tori.

## Main results

* `isTorusFamily_of_isTriangleFamily`, `isTorusFamily_of_through`: nearly symmetric families.
* `exists_structureFamily_strip`, `exists_structureFamily_corner`: the families in the charts.
* `tendsto_chartCoeff_of_contDiffOn`: convergence of the coefficients.
-/

open scoped Manifold ContDiff Topology
open Complex Metric Set Filter FloerAnalysis HeegaardFloer HeegaardFloer.ModuliTransport

noncomputable section

namespace FurtherTheory.FloerNaturality

open FamilySpace (Family familyDomain familyCoefficients)

/-- In a chart carried over by a diffeomorphism, a structure that the diffeomorphism carries over
has the same coefficients. -/
theorem chartCoeff_chartMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X X' : Type*}
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [TopologicalSpace X']
    [ChartedSpace E X'] [IsManifold 𝓘(ℝ, E) ∞ X'] (Ψ : X ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ X')
    {φ : OpenPartialHomeomorph X E} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X)
    {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {J' : ∀ x : X', TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : ∀ x v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Ψ x (J x v) =
      J' (Ψ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Ψ x v)) {z : ℝ × ℝ} {y : E} (hy : y ∈ φ.target) :
    chartCoeff (Manifold.chartMap Ψ.toHomeomorph φ) (fun _ => J') (z, y) =
      chartCoeff φ (fun _ => J) (z, y) := by
  set φ' := Manifold.chartMap Ψ.toHomeomorph φ
  have hφ' := Manifold.chartMap_mem_maximalAtlas Ψ le_rfl hφ
  have hx : φ.symm y ∈ φ.source := φ.map_target hy
  have hx' : Ψ (φ.symm y) ∈ φ'.source := by
    rw [Manifold.chartMap_source]
    exact mem_image_of_mem _ hx
  have hΨ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) Ψ (φ.symm y) := Ψ.mdifferentiable (by simp) _
  have h₁ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm y :=
    ((contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt
      (φ.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  have h₂ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ' (Ψ (φ.symm y)) :=
    ((contMDiffOn_of_mem_maximalAtlas hφ').contMDiffAt
      (φ'.open_source.mem_nhds hx')).mdifferentiableAt (by simp)
  have hback : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (φ.symm y) =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ' (Ψ (φ.symm y))).comp
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Ψ (φ.symm y)) := by
    rw [← mfderiv_comp _ h₂ hΨ]
    congr 1
    exact funext fun x => congrArg φ (Ψ.symm_apply_apply x).symm
  have hforth : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ'.symm y =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Ψ (φ.symm y)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm y) :=
    mfderiv_comp _ hΨ h₁
  ext v
  show mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ' (Ψ (φ.symm y)) (J' (Ψ (φ.symm y))
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ'.symm y v)) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (φ.symm y)
      (J (φ.symm y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm y v))
  rw [hforth, hback]
  exact congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ' (Ψ (φ.symm y))) (hJ _ _).symm

variable {N : ℕ}

/-- `K` is a family over the triangle of almost complex structures for which the tori of the
diagram `D` are totally real, smooth off the vertices and with the paths `Jab`, `Jbc`, `Jac` there,
with corner size `R`. -/
structure IsTorusFamily (D : MultiDiagram N)
    (Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) (R : ℝ)
    (K : Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) : Prop where
  /-- The family is smooth off the vertices. -/
  contDiffOn : ∀ x, ContDiffOn ℝ ∞ (familyCoefficients K x) (familyDomain (Fin D.d → ℂ) x)
  /-- Its members are almost complex structures. -/
  sq_apply : ∀ z ∈ puncturedTriangle, ∀ (x : SymmetricProductSpace D.Surface D.d)
    (v : TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x), K z x (K z x v) = -v
  /-- The tori are totally real for them, in every chart that straightens one. -/
  totallyReal : ∀ (a : Fin N)
    (φ : OpenPartialHomeomorph (SymmetricProductSpace D.Surface D.d) (Fin D.d → ℂ))
    (L : Submodule ℝ (Fin D.d → ℂ)), IsStraightened φ L (torus (range ∘ D.curve a)) →
    ∀ z ∈ puncturedTriangle, ∀ y ∈ φ.target, y ∈ L → ∀ v ∈ L,
      chartCoeff φ (fun _ => K z) ((0, 0), y) v ∈ L → v = 0
  /-- At `-i` the family is the first path. -/
  incoming : ∀ z ∈ puncturedTriangle, z ∈ incomingEnd R → K z = Jab (stripCoordinate z)
  /-- At `-1` it is the second path. -/
  corner : ∀ z ∈ puncturedTriangle, I * z ∈ incomingEnd R → K z = Jbc (stripCoordinate (I * z))
  /-- At `i` it is the third path. -/
  outgoing : ∀ z ∈ puncturedTriangle, z ∈ outgoingEnd R → K z = Jac (stripCoordinate z)

variable {D : MultiDiagram N}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {R : ℝ}

/-- Nearly symmetric families. -/
theorem isTorusFamily_of_isTriangleFamily (Δ : MultiAnalyticData D) {i j l : Fin N}
    {K : Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hK : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric Jab Jbc Jac R K) : IsTorusFamily D Jab Jbc Jac R K where
  contDiffOn := contDiffOn_coefficients_family hK.1
  sq_apply z hz x v := (hK.2.1 z hz).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩ x v
  totallyReal a _ _ hφ z hz _ hy hyL _ hv hmem :=
    Δ.totallyReal_curve (hK.2.1 z hz).1.2 a hφ hy hyL hv hmem
  incoming := hK.2.2.1
  corner := hK.2.2.2.1
  outgoing := hK.2.2.2.2

/-- Families that are nearly symmetric for another complex structure of the surface. -/
theorem isTorusFamily_of_through {Δ : MultiAnalyticData D} {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {T : P → Type} [∀ a, TopologicalSpace (T a)] [∀ a, ChartedSpace ℂ (T a)]
    [∀ a, RiemannSurface (T a)] [∀ a, Nonempty (T a)]
    {h : ∀ a, D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T a}
    {Φ : ∀ a, SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯
      SymmetricProductSpace (T a) D.d}
    {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun x : T a => TangentSpace 𝓘(ℝ, ℂ) x}
    {U : Set P} {a₀ a : P} {W : Set (SymmetricProductSpace D.Surface D.d)}
    (hF : IsTrivialisedFamily h Φ Δ.metric g' U a₀ W) (ha : a ∈ U) (hWV : W ⊆ Δ.nearDiagonal)
    {K : Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hK : IsTriangleFamilyThrough (Φ a) Δ.nearDiagonal Δ.metric Jab Jbc Jac R K) :
    IsTorusFamily D Jab Jbc Jac R K where
  contDiffOn := contDiffOn_coefficients_family hK.contMDiffOn
  sq_apply z hz x v := (hK.isNearlySymmetricThrough z hz).isAlmostComplexPath.1 0
    ⟨le_rfl, zero_le_one⟩ x v
  totallyReal b φ L hφ z hz y hy hyL v hv hmem := by
    have htorus : torus (range ∘ (diagramAt hF ha).curve b) = Φ a '' torus (range ∘ D.curve b) := by
      refine Subset.antisymm ?_ (mapsTo_torus hF ha hWV b).image_subset
      rintro _ ⟨q, hq, rfl⟩
      choose s hs using hq
      have hp : SymmetricProductSpace.mk (fun k => D.curve b k (s k)) ∈ torus (range ∘ D.curve b) :=
        ⟨_, fun k => mem_range_self (s k), rfl⟩
      refine ⟨_, hp, ?_⟩
      rw [hF.apply_of_notMem a ha _ fun hW => disjoint_left.1 (Δ.disjoint_closure b)
        (subset_closure (hWV hW)) hp]
      exact congrArg SymmetricProductSpace.mk (funext hs)
    have hmem' : IsNearlySymmetricPathFor SymmetricProductSpace.mk
        (dataAt hF ha hWV).nearDiagonal (dataAt hF ha hWV).metric
        fun _ => pullbackFamily (Φ a).symm K z :=
      (isNearlySymmetricThrough_iff hF ha hWV
        (intertwines_pullbackPath (Φ a).symm fun _ => K z).symm).1 (hK.isNearlySymmetricThrough z hz)
    have hφ' : IsStraightened (Manifold.chartMap (Φ a).toHomeomorph φ) L
        (torus (range ∘ (diagramAt hF ha).curve b)) := by
      refine ⟨Manifold.chartMap_mem_maximalAtlas (Φ a) le_rfl hφ.1, fun q hq => ?_⟩
      rw [Manifold.chartMap_source] at hq
      obtain ⟨x, hx, rfl⟩ := hq
      rw [htorus, Manifold.chartMap_apply]
      refine ((Φ a).injective.mem_set_image).trans ((hφ.2 x hx).trans ?_)
      rw [show (Φ a).toHomeomorph.symm ((Φ a).toHomeomorph x) = x from
        (Φ a).toHomeomorph.symm_apply_apply x]
    exact (dataAt hF ha hWV).totallyReal_curve hmem' b hφ'
      (by rwa [Manifold.chartMap_target]) hyL hv
      ((congrArg (fun A : (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ) => A v ∈ L)
        (chartCoeff_chartMap (Φ a) hφ.1
          (fun x v => intertwines_pullbackPath (Φ a).symm (fun _ => K z) |>.symm 0 x v) hy)).mpr
        hmem)
  incoming := hK.incoming
  corner := hK.corner
  outgoing := hK.outgoing

/-- In the three charts a family is, beyond its corner size, the path of the vertex there. -/
theorem IsTorusFamily.eq_path {K : Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hK : IsTorusFamily D Jab Jbc Jac R K) {z : ℝ × ℝ} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    (z.2 < -R → z.2 < 0 → K (discChart 1 (z.1 + z.2 * I)) = Jab z.1) ∧
      (z.2 < -R → z.2 < 0 → K (discChart (-I) (z.1 + z.2 * I)) = Jbc z.1) ∧
      (R < z.2 → 0 < z.2 → K (discChart 1 (z.1 + z.2 * I)) = Jac z.1) := by
  have hw := re_coord_mem hz
  have hrot : I * discChart (-I) (z.1 + z.2 * I) = stripMap (z.1 + z.2 * I) := by
    rw [discChart]; linear_combination -stripMap ((z.1 : ℂ) + z.2 * I) * I_mul_I
  have hsc : stripCoordinate (discChart 1 (z.1 + z.2 * I)) = z.1 := by
    simpa using stripCoordinate_inv_mul_discChart (r := 1) norm_one hw
  have hne : z.2 ≠ 0 → discChart 1 (z.1 + z.2 * I) ∈ puncturedTriangle := fun h0 => by
    refine ⟨mem_closedBall_zero_iff.2 (norm_discChart_le norm_one hw), ?_⟩
    rw [discChart, one_mul]
    exact stripMap_notMem_vertices hw fun h => h0 (by simpa using congrArg Complex.im h)
  refine ⟨fun h h0 => ?_, fun h h0 => ?_, fun h h0 => ?_⟩
  · rw [hK.incoming _ (hne h0.ne) (by
      rw [discChart, one_mul]; exact stripMap_mem_incomingEnd hw (by rw [im_coord]; exact h)), hsc]
  · rw [hK.corner _ ⟨mem_closedBall_zero_iff.2 (norm_discChart_le (by simp) hw),
        discChart_notMem_vertices hw (by rw [im_coord]; exact h0)⟩ (by
      rw [hrot]; exact stripMap_mem_incomingEnd hw (by rw [im_coord]; exact h)), hrot]
    exact congrArg Jbc (by simpa [discChart] using hsc)
  · rw [hK.outgoing _ (hne h0.ne') (by
      rw [discChart, one_mul]; exact stripMap_mem_outgoingEnd hw (by rw [im_coord]; exact h)), hsc]

section Compact

variable {ι : Type*} [TopologicalSpace ι] [CompactSpace ι]
  {P₁ P₂ P₃ : ι → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {K : ι → Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} (hK : Continuous K)
  (hfam : ∀ o, IsTorusFamily D (P₁ o) (P₂ o) (P₃ o) R (K o))

include hK hfam

/-- In a turned chart of the strip in which they do not depend on the time beyond `a`, the members
of a compact family are, away from the punctures, a family for compactness for any two tori.  If `η`
is true there are two punctures, and only negative times matter. -/
theorem exists_structureFamily_of_steady (η : Bool) {r : ℂ} (hr : ‖r‖ = 1)
    (havoid : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), p ≠ (0, 0) → (η = true → p ≠ (1, 0)) →
      discChart r (p.1 + p.2 * I) ∉ triangleVertices) {a : ℝ} (ha : 1 ≤ a)
    (hsteady : ∀ o, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t u : ℝ,
      (η = false ∧ a ≤ t ∧ a ≤ u) ∨ (t ≤ -a ∧ u ≤ -a) →
      K o (discChart r (s + u * I)) = K o (discChart r (s + t * I))) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : ι → ℝ × ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
        TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x,
      (∀ i j, IsStructureFamily (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) F) ∧
        ∀ o, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ε < dist z (0, 0) →
          (η = true → ε < dist z (1, 0) ∧ z.2 ≤ 0) → F o z = K o (discChart r (z.1 + z.2 * I)) := by
  obtain ⟨n, par, hparm, hpar, hagree⟩ := exists_chartParameter ι η hr havoid
    (lt_min hε (by norm_num : (0 : ℝ) < 1 / 4)) (min_le_right _ _) ha
  refine ⟨fun o w => K o (par w), fun i j => ?_, fun o z hz h0 h1 => ?_⟩
  · refine isStructureFamily_comp_family hK (fun o => (hfam o).contDiffOn)
      (fun o => (hfam o).sq_apply) hpar hparm ?_
    rintro _ (rfl | rfl) φ L hφ o q hq y hy hyL v hv hmem
    exacts [(hfam o).totallyReal i φ L hφ q hq y hy hyL v hv hmem,
      (hfam o).totallyReal j φ L hφ q hq y hy hyL v hv hmem]
  · obtain ⟨u, hu, hmid, hhi, hlo⟩ := hagree z hz ((min_le_left _ _).trans_lt h0)
      fun hη => (min_le_left _ _).trans_lt (h1 hη).1
    show K o (par z) = _
    rw [hu]
    rcases le_or_gt |z.2| a with h | h
    · rw [hmid h]
    refine hsteady o z.1 hz.1 z.2 u ?_
    rcases lt_abs.1 h with hgt | hlt
    · refine Or.inl ⟨?_, hgt.le, hhi hgt.le⟩
      by_contra hη
      exact (h1 (by simpa using hη)).2.not_gt ((zero_le_one.trans ha).trans_lt hgt)
    · exact Or.inr ⟨by linarith, hlo (le_neg.2 hlt.le)⟩

/-- **The families in the chart of the strip** are, away from the puncture, families for
compactness. -/
theorem exists_structureFamily_strip {ε : ℝ} (hε : 0 < ε) :
    ∃ F : ι → ℝ × ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
        TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x,
      (∀ i j, IsStructureFamily (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) F) ∧
        ∀ o, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ε < dist z (0, 0) →
          F o z = K o (discChart 1 (z.1 + z.2 * I)) := by
  have hR := le_abs_self R
  have hR' := abs_nonneg R
  obtain ⟨F, hF, heq⟩ := exists_structureFamily_of_steady hK hfam false norm_one
    (fun p hp h0 _ => by
      rw [discChart, one_mul]
      exact stripMap_notMem_vertices (re_coord_mem hp) fun h => h0 (Prod.ext
        (by simpa using congrArg Complex.re h) (by simpa using congrArg Complex.im h)))
    (a := |R| + 2) (by linarith) (fun o s hs t u h => by
      have hp := fun w : ℝ => (hfam o).eq_path (z := (s, w)) ⟨hs, mem_univ _⟩
      rcases h with ⟨-, ht, hu⟩ | ⟨ht, hu⟩
      · exact ((hp u).2.2 (show R < u from (lt_add_of_le_of_pos hR zero_lt_two).trans_le hu)
          (show 0 < u from
          (add_pos_of_nonneg_of_pos hR' zero_lt_two).trans_le hu)).trans
          ((hp t).2.2 (show R < t from (lt_add_of_le_of_pos hR zero_lt_two).trans_le ht)
              (show 0 < t from
              (add_pos_of_nonneg_of_pos hR' zero_lt_two).trans_le ht)).symm
      · exact ((hp u).1 (show u < -R from hu.trans_lt
          (neg_lt_neg (lt_add_of_le_of_pos hR zero_lt_two))) (show u < 0 from hu.trans_lt
          (neg_lt_zero.2 (add_pos_of_nonneg_of_pos hR' zero_lt_two)))).trans
          ((hp t).1 (show t < -R from ht.trans_lt (neg_lt_neg (lt_add_of_le_of_pos hR zero_lt_two)))
              (show t < 0 from ht.trans_lt
              (neg_lt_zero.2 (add_pos_of_nonneg_of_pos hR' zero_lt_two)))).symm) hε
  exact ⟨F, hF, fun o z hz h0 => heq o z hz h0 fun h => absurd h (by simp)⟩

/-- **The families in the chart at `-1`.** -/
theorem exists_structureFamily_corner {ε : ℝ} (hε : 0 < ε) :
    ∃ F : ι → ℝ × ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
        TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x,
      (∀ i j, IsStructureFamily (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) F) ∧
        ∀ o, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ε < dist z (0, 0) → ε < dist z (1, 0) →
          z.2 ≤ 0 → F o z = K o (discChart (-I) (z.1 + z.2 * I)) := by
  have hR := le_abs_self R
  have hR' := abs_nonneg R
  obtain ⟨F, hF, heq⟩ := exists_structureFamily_of_steady hK hfam true (r := -I) (by simp)
    (fun p hp h0 h1 => cornerChart_notMem_vertices hp h0 (h1 rfl))
    (a := |R| + 2) (le_add_of_nonneg_of_le hR' one_le_two) (fun o s hs t u h => by
      have hp := fun w : ℝ => (hfam o).eq_path (z := (s, w)) ⟨hs, mem_univ _⟩
      rcases h with ⟨h, -⟩ | ⟨ht, hu⟩
      · exact absurd h (by simp)
      · exact ((hp u).2.1 (show u < -R from hu.trans_lt
          (neg_lt_neg (lt_add_of_le_of_pos hR zero_lt_two))) (show u < 0 from hu.trans_lt
          (neg_lt_zero.2 (add_pos_of_nonneg_of_pos hR' zero_lt_two)))).trans
          ((hp t).2.1 (show t < -R from ht.trans_lt
              (neg_lt_neg (lt_add_of_le_of_pos hR zero_lt_two))) (show t < 0 from ht.trans_lt
              (neg_lt_zero.2 (add_pos_of_nonneg_of_pos hR' zero_lt_two)))).symm) hε
  exact ⟨F, hF, fun o z hz h0 h1 h => heq o z hz h0 fun _ => ⟨h1, h⟩⟩

end Compact

/-- The coefficients of converging smooth families converge at every point of the punctured
triangle. -/
theorem tendsto_chartCoeff_of_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ, E) ∞ X] {ι : Type*} {𝔩 : Filter ι} {K : ι → Family E X} {K₀ : Family E X}
    (hK : ∀ n x, ContDiffOn ℝ ∞ (familyCoefficients (K n) x) (familyDomain E x))
    (hK₀ : ∀ x, ContDiffOn ℝ ∞ (familyCoefficients K₀ x) (familyDomain E x))
    (hlim : Tendsto K 𝔩 (𝓝 K₀)) (x : X) {g : ℝ × ℝ → ℂ} {z : ℝ × ℝ} (hz : g z ∈ puncturedTriangle)
    {y : E} (hy : y ∈ (chartAt E x).target) :
    Tendsto (fun p : ι × E => chartCoeff (chartAt E x) (fun q => K p.1 (g q)) (z, p.2))
      (𝔩 ×ˢ 𝓝 y) (𝓝 (chartCoeff (chartAt E x) (fun q => K₀ (g q)) (z, y))) := by
  set Q : Set (Family E X) := {F | ∀ p, ContDiffOn ℝ ∞ (familyCoefficients F p) (familyDomain E p)}
  simp only [chartCoeff_chartAt_family]
  have hy' : ((g z, y) : ℂ × E) ∈ familyDomain E x := ⟨hz, by simpa⟩
  have hev : ∀ᶠ p : ι × E in 𝔩 ×ˢ 𝓝 y, ((g z, p.2) : ℂ × E) ∈ familyDomain E x :=
    (tendsto_snd.eventually ((chartAt E x).open_target.eventually_mem hy)).mono
      fun p hp => ⟨hz, by simpa⟩
  refine ((FamilySpace.continuousOn_familyCoefficients (Q := Q) (fun F hF => hF) x)
    ((⟨K₀, hK₀⟩ : Q), (g z, y)) ⟨mem_univ _, hy'⟩).tendsto.comp
    (f := fun p : ι × E => ((⟨K p.1, hK p.1⟩ : Q), (g z, p.2))) ?_
  refine tendsto_nhdsWithin_iff.2 ⟨?_, hev.mono fun p hp => ⟨mem_univ _, hp⟩⟩
  exact ((tendsto_subtype_rng.2 hlim : Tendsto (fun n => (⟨K n, hK n⟩ : Q)) 𝔩
    (𝓝 ⟨K₀, hK₀⟩)).comp tendsto_fst).prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_snd)

end FurtherTheory.FloerNaturality
