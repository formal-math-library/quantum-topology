/-
Cubes about the barycentres of the top simplices of a smooth triangulation.
-/
import Canon.Lemmas.Manifold.ChartSign
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherTheorems.StableTheory.Bordism.CentredCube
import Canon.Lemmas.Triangulation.FundamentalOrientation

/-!
# Cubes about the barycentres of the top simplices of a smooth triangulation

The cube about the barycentre of a top simplex of a smooth triangulation is a system of
coordinates of the manifold.  It preserves the orientation exactly when the sign of the simplex is
positive.
-/

open Set Filter Topology Module AbstractSimplicialComplex
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.StableTheory

section Edges

variable {X : Type} [TopologicalSpace X] {T : TriangulationB X} {n : ℕ}

/-- The linear map that sends the standard basis to the edges of a simplex from its first
vertex. -/
def edgeMap (s : T.Simplex n) : (Fin n → ℝ) →L[ℝ] (Fin T.numVertices → ℝ) :=
  ∑ l, (ContinuousLinearMap.proj l : (Fin n → ℝ) →L[ℝ] ℝ).smulRight
    (Pi.single (s.vertex l.succ) 1 - Pi.single (s.vertex 0) 1)

/-- The map is given by the sum over the edges. -/
theorem edgeMap_apply (s : T.Simplex n) (v : Fin n → ℝ) : edgeMap s v =
    ∑ l, v l • (Pi.single (s.vertex l.succ) 1 - Pi.single (s.vertex 0) 1) := by
  simp [edgeMap]

/-- The values of the map on the standard basis are the edges. -/
theorem edgeMap_single (s : T.Simplex n) (l : Fin n) : edgeMap s (Pi.single l 1) =
    Pi.single (s.vertex l.succ) 1 - Pi.single (s.vertex 0) 1 := by
  rw [edgeMap_apply, Finset.sum_eq_single l (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_smul])
    fun h => absurd (Finset.mem_univ l) h, Pi.single_eq_same, one_smul]

/-- The coordinates at the other vertices. -/
theorem edgeMap_apply_succ (s : T.Simplex n) (v : Fin n → ℝ) (l : Fin n) :
    edgeMap s v (s.vertex l.succ) = v l := by
  rw [edgeMap_apply, Finset.sum_apply, Finset.sum_eq_single l (fun j _ hj => ?_)
    fun h => absurd (Finset.mem_univ l) h]
  · simp [s.vertex.injective.eq_iff, Fin.succ_ne_zero]
  · simp [s.vertex.injective.eq_iff, Fin.succ_ne_zero, Ne.symm hj]

/-- The coordinate at the first vertex. -/
theorem edgeMap_apply_zero (s : T.Simplex n) (v : Fin n → ℝ) :
    edgeMap s v (s.vertex 0) = -∑ l, v l := by
  rw [edgeMap_apply, Finset.sum_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun l _ => by
    simp [s.vertex.injective.eq_iff, (Fin.succ_ne_zero l).symm]

/-- The map has values in the directions of the simplex. -/
theorem edgeMap_eq_zero (s : T.Simplex n) (v : Fin n → ℝ) {i : Fin T.numVertices} (hi : i ∉ s.1) :
    edgeMap s v i = 0 := by
  have hne : ∀ k, i ≠ s.vertex k := fun k e => hi (e ▸ Finset.orderEmbOfFin_mem s.1 s.2.2 k)
  rw [edgeMap_apply, Finset.sum_apply]
  exact Finset.sum_eq_zero fun l _ => by simp [hne]

/-- The sum of the coordinates vanishes. -/
theorem sum_edgeMap (s : T.Simplex n) (v : Fin n → ℝ) : ∑ i, edgeMap s v i = 0 := by
  simp only [edgeMap_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply]
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum]

/-- The barycentric coordinates of a point of the cube about the barycentre of a simplex. -/
theorem map_vertex_centred (s : T.Simplex n) {w : Fin n → ℝ} (hw : ∀ l, |w l| ≤ cubeRadius n) :
    (stdSimplex.map s.vertex (centred n w) : Fin T.numVertices → ℝ) =
      (stdSimplex.map s.vertex (centred n 0) : Fin T.numVertices → ℝ) + edgeMap s w := by
  have h0 : ∀ l : Fin n, cutOff n ((0 : Fin n → ℝ) l) = 0 := fun _ =>
    cutOff_eq (by simpa using (cubeRadius_pos n).le)
  funext i
  rw [Pi.add_apply]
  by_cases hi : i ∈ s.1
  · obtain ⟨j, rfl⟩ := (Finset.range_orderEmbOfFin s.1 s.2.2) ▸ (Finset.mem_coe.2 hi)
    change (stdSimplex.map s.vertex (centred n w) : Fin T.numVertices → ℝ) (s.vertex j) =
      (stdSimplex.map s.vertex (centred n 0) : Fin T.numVertices → ℝ) (s.vertex j) +
        edgeMap s w (s.vertex j)
    rw [s.map_vertex_apply, s.map_vertex_apply]
    refine Fin.cases ?_ (fun l => ?_) j
    · rw [edgeMap_apply_zero]
      show 1 / ((n : ℝ) + 1) - ∑ l, cutOff n (w l) =
        1 / ((n : ℝ) + 1) - ∑ l, cutOff n ((0 : Fin n → ℝ) l) + -∑ l, w l
      simp only [h0, fun l => cutOff_eq (hw l), Finset.sum_const_zero]
      ring
    · rw [edgeMap_apply_succ]
      show 1 / ((n : ℝ) + 1) + cutOff n (w l) =
        1 / ((n : ℝ) + 1) + cutOff n ((0 : Fin n → ℝ) l) + w l
      rw [h0, cutOff_eq (hw l), add_zero]
  · have h : ∀ t, (stdSimplex.map s.vertex t : Fin T.numVertices → ℝ) i = 0 := fun t =>
      (map_mem_closedFace s.vertex (Finset.orderEmbOfFin_mem _ _) t).2 i hi
    rw [h, h, edgeMap_eq_zero s w hi, add_zero]

end Edges

section Smooth

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  {T : TriangulationB M} {n : ℕ}

omit [FiniteDimensional ℝ E] in
/-- A smooth triangulation is of class `C¹`. -/
theorem isOfClass_one [IsManifold I ∞ M] [IsManifold I 1 M] (hT : T.IsOfClass I ∞) :
    T.IsOfClass I 1 := by
  refine ⟨le_rfl, fun s hs => ?_⟩
  obtain ⟨g, hg, hC, hinj⟩ := hT.2 s hs
  exact ⟨g, hg, hC.of_le (by simp), hinj⟩

/-- The open cube is a neighbourhood of its points. -/
theorem eventually_abs_lt {w : Fin n → ℝ} {r : ℝ} (hw : ∀ l, |w l| < r) :
    ∀ᶠ v : Fin n → ℝ in 𝓝 w, ∀ l, |v l| < r :=
  eventually_all.2 fun l => ((continuous_apply l).abs.continuousAt).eventually_lt_const (hw l)

/-- The points of the cube have positive barycentric coordinates in the simplex only. -/
theorem map_vertex_centred_mem (s : T.Simplex n) (w : Fin n → ℝ) :
    (stdSimplex.map s.vertex (centred n w) : Fin T.numVertices → ℝ) ∈ closedFace s.1 :=
  map_mem_closedFace s.vertex (Finset.orderEmbOfFin_mem _ _) _

omit [FiniteDimensional ℝ E] in
/-- The cube about the barycentre of a simplex of a triangulation of class `C^r` is of class
`C^r`. -/
theorem contMDiffAt_cube {r : WithTop ℕ∞} [IsManifold I r M] (hT : T.IsOfClass I r)
    (s : T.Simplex n) {w : Fin n → ℝ} (hw : ∀ l, |w l| < cubeRadius n) :
    ContMDiffAt 𝓘(ℝ, Fin n → ℝ) I r (fun w => s.toSingular (centred n w)) w := by
  obtain ⟨g, hg, hsm, -⟩ := hT.2 s.1 s.2.1
  let P : (Fin n → ℝ) → Fin T.numVertices → ℝ := fun v =>
    (stdSimplex.map s.vertex (centred n 0) : Fin T.numVertices → ℝ) + edgeMap s v
  have hP : ∀ v : Fin n → ℝ, (∀ l, |v l| < cubeRadius n) →
      P v = (stdSimplex.map s.vertex (centred n v) : Fin T.numVertices → ℝ) := fun v hv =>
    (map_vertex_centred s fun l => (hv l).le).symm
  have h1 : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) I r (g ∘ P) {v | ∀ l, |v l| < cubeRadius n} :=
    hsm.comp (contDiff_const.add (edgeMap s).contDiff).contMDiff.contMDiffOn fun v hv => by
      rw [mem_preimage, hP v hv]
      exact map_vertex_centred_mem s v
  refine (h1.contMDiffAt (eventually_abs_lt hw)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_abs_lt hw] with v hv
  refine ((congrArg g (hP v hv)).trans (hg ⟨_, T.complex.map_mem_realization s.vertex s.2.1
    (Finset.orderEmbOfFin_mem _ _) _⟩ ?_)).symm
  exact map_vertex_centred_mem s v

omit [FiniteDimensional ℝ E] in
/-- The differential of the cube about the barycentre of a simplex, and the differential of the
simplex in a chart. -/
theorem exists_hasMFDerivAt_cube [IsManifold I 1 M] (hT : T.IsOfClass I 1) (s : T.Simplex n)
    {w : Fin n → ℝ} (hw : ∀ l, |w l| < cubeRadius n) :
    ∃ (G : (Fin T.numVertices → ℝ) → E) (L : (Fin T.numVertices → ℝ) →L[ℝ] E),
      (∀ y : T.complex.stdRealization, (y : Fin T.numVertices → ℝ) ∈ closedFace s.1 →
        G y = extChartAt I (s.toSingular (centred n w)) (T.toHomeomorph y)) ∧
      HasFDerivWithinAt G L (closedFace s.1)
        (stdSimplex.map s.vertex (centred n w) : Fin T.numVertices → ℝ) ∧
      Function.Injective (L.comp (edgeMap s)) ∧
      HasMFDerivAt 𝓘(ℝ, Fin n → ℝ) I (fun w => s.toSingular (centred n w)) w
        (L.comp (edgeMap s)) := by
  obtain ⟨G, L, -, -, -, hGeq, -, hGd, hLinj⟩ := hT.exists_chartFun
    ⟨stdSimplex.map s.vertex (centred n w), T.complex.map_mem_realization s.vertex s.2.1
      (Finset.orderEmbOfFin_mem _ _) _⟩ s.2.1 (map_vertex_centred_mem s w)
  refine ⟨G, L, hGeq, hGd, (injective_iff_map_eq_zero _).2 fun v hv => funext fun l => ?_,
    (s.toSingular.continuous.comp (continuous_centred n)).continuousAt, ?_⟩
  · have h := hLinj (edgeMap s v) (fun i hi => edgeMap_eq_zero s v hi) (sum_edgeMap s v) hv
    rw [← edgeMap_apply_succ s v l, h]
    rfl
  · have hP : ∀ v : Fin n → ℝ, (∀ l, |v l| < cubeRadius n) →
        (stdSimplex.map s.vertex (centred n 0) : Fin T.numVertices → ℝ) + edgeMap s v =
          (stdSimplex.map s.vertex (centred n v) : Fin T.numVertices → ℝ) := fun v hv =>
      (map_vertex_centred s fun l => (hv l).le).symm
    have h1 : HasFDerivWithinAt (fun v => G
        ((stdSimplex.map s.vertex (centred n 0) : Fin T.numVertices → ℝ) + edgeMap s v))
        (L.comp (edgeMap s)) {v | ∀ l, |v l| < cubeRadius n} w :=
      HasFDerivWithinAt.comp (t := closedFace s.1) w (by rw [hP w hw]; exact hGd)
        ((edgeMap s).hasFDerivAt.const_add _).hasFDerivWithinAt fun v hv => by
          rw [hP v hv]
          exact map_vertex_centred_mem s v
    refine ((h1.hasFDerivAt (eventually_abs_lt hw)).congr_of_eventuallyEq ?_).hasFDerivWithinAt
    filter_upwards [eventually_abs_lt hw] with v hv
    refine ((congrArg G (hP v hv)).trans (hGeq ⟨_, T.complex.map_mem_realization s.vertex s.2.1
      (Finset.orderEmbOfFin_mem _ _) _⟩ ?_)).symm
    exact map_vertex_centred_mem s v

/-- The differential of the cube about the barycentre of a top simplex is bijective. -/
theorem bijective_mfderiv_cube [IsManifold I 1 M] (hT : T.IsOfClass I 1) (hn : finrank ℝ E = n)
    (s : T.Simplex n) {w : Fin n → ℝ} (hw : ∀ l, |w l| < cubeRadius n) : Function.Bijective
      (mfderiv 𝓘(ℝ, Fin n → ℝ) I (fun w => s.toSingular (centred n w)) w) := by
  obtain ⟨-, L, -, -, hinj, hd⟩ := exists_hasMFDerivAt_cube hT s hw
  have hsurj : Function.Surjective (L.comp (edgeMap s)).toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hn])).1 hinj
  rw [hd.mfderiv]
  exact ⟨hinj, hsurj⟩

/-- The cube about the barycentre of a top simplex of a smooth triangulation is a system of
coordinates. -/
theorem isLocalDiffeomorphAt_cube [BoundarylessManifold I M] [IsManifold I ∞ M]
    [IsManifold I 1 M] (hT : T.IsOfClass I ∞) (hn : finrank ℝ E = n) (s : T.Simplex n)
    {w : Fin n → ℝ} (hw : ∀ l, |w l| < cubeRadius n) :
    IsLocalDiffeomorphAt 𝓘(ℝ, Fin n → ℝ) I ∞ (fun w => s.toSingular (centred n w)) w :=
  Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    ((eventually_abs_lt hw).mono fun v hv => contMDiffAt_cube hT s hv)
    (bijective_mfderiv_cube (isOfClass_one hT) hn s hw)

/-- The standard orientation of `ℝⁿ`. -/
def cubeOrientation (n : ℕ) : Manifold.Orientation 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ) :=
  Manifold.Orientation.ofModel 𝓘(ℝ, Fin n → ℝ)
    ((Pi.basisFun ℝ (Fin n)).reindex (finCongr (Module.finrank_fin_fun ℝ).symm)).orientation

omit [FiniteDimensional ℝ E] in
/-- A top simplex represents the orientation that the cube about its barycentre preserves. -/
theorem isLocalCycleAt_of_preservesAt_cube [BoundarylessManifold I M] [IsManifold I 1 M]
    (hT : T.IsOfClass I 1) (hn : finrank ℝ E = n) (o o' : Manifold.Orientation I M)
    (s : T.Simplex n) {w : Fin n → ℝ} (hw : ∀ l, |w l| < cubeRadius n)
    (h : (cubeOrientation n).PreservesAt o' (fun w => s.toSingular (centred n w)) w) {c : ℤ}
    (hc : o' = o ∧ c = 1 ∨ o' = -o ∧ c = -1) : Manifold.IsLocalCycleAt o
      (Finsupp.single s.toSSet c) (s.toSingular (centred n w)) := by
  obtain ⟨G, L, hGeq, hGd, -, hd⟩ := exists_hasMFDerivAt_cube hT s hw
  obtain ⟨A, hA, hor⟩ := h
  let b : Basis (Fin (finrank ℝ (Fin n → ℝ))) ℝ (Fin n → ℝ) :=
    (Pi.basisFun ℝ (Fin n)).reindex (finCongr (Module.finrank_fin_fun ℝ).symm)
  let bE : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I (s.toSingular (centred n w))) :=
    (Basis.map b A).reindex (finCongr A.finrank_eq)
  have hbo : bE.orientation = o'.toFun (s.toSingular (centred n w)) := by
    exact (Basis.orientation_reindex _ _).trans
      ((congrArg _ (Basis.orientation_map b A)).trans hor)
  refine s.isLocalCycleAt_single_of_frame o hn (centred_ne_zero n w)
    BoundarylessManifold.isInteriorPoint hGeq hGd bE (fun i k hk => ?_) c ?_
  · let j : Fin n := finCongr (A.finrank_eq.symm.trans (Module.finrank_fin_fun ℝ)) i
    have h1 : bE i = A (b ((finCongr A.finrank_eq).symm i)) :=
      (Basis.reindex_apply _ _ _).trans (Basis.map_apply b A _)
    have h2 : b ((finCongr A.finrank_eq).symm i) = Pi.single j 1 :=
      (Basis.reindex_apply _ _ _).trans (Pi.basisFun_apply ℝ (Fin n) j)
    obtain rfl : k = j.succ := Fin.ext hk
    exact h1.trans ((congrArg A h2).trans ((hA _).trans ((DFunLike.congr_fun hd.mfderiv _).trans
      (congrArg L (edgeMap_single s j)))))
  · rcases hc with ⟨rfl, hc⟩ | ⟨rfl, hc⟩
    · exact .inl ⟨hbo, hc⟩
    · exact .inr ⟨hbo, hc⟩

/-- A simplex represents an orientation with one sign only. -/
theorem not_isLocalCycleAt_neg [BoundarylessManifold I M] [IsManifold I 1 M] [T2Space M]
    (hn : finrank ℝ E = n + 1) {o : Manifold.Orientation I M} {s : T.Simplex (n + 1)} {x : M}
    (h : Manifold.IsLocalCycleAt o (Finsupp.single s.toSSet 1) x) :
    ¬ Manifold.IsLocalCycleAt o (Finsupp.single s.toSSet (-1)) x := fun h' => by
  have h1 := (h'.homologousRel hn BoundarylessManifold.isInteriorPoint h).sub_zero
  rw [← Finsupp.single_sub, show (1 : ℤ) - -1 = 2 • 1 by norm_num, ← Finsupp.smul_single] at h1
  exact h.zsmul_not_homologousRel_zero hn BoundarylessManifold.isInteriorPoint two_ne_zero h1

/-- **The cube about the barycentre of a top simplex** preserves the orientation if the simplex
represents it, and reverses the orientation if the simplex represents the opposite one. -/
theorem preservesAt_cube [BoundarylessManifold I M] [IsManifold I 1 M] [T2Space M]
    (hT : T.IsOfClass I 1) (hn : finrank ℝ E = n + 1) (o : Manifold.Orientation I M)
    (s : T.Simplex (n + 1)) {w : Fin (n + 1) → ℝ} (hw : ∀ l, |w l| < cubeRadius (n + 1)) {ε : ℤˣ}
    (h : Manifold.IsLocalCycleAt o (Finsupp.single s.toSSet (ε : ℤ))
      (s.toSingular (centred (n + 1) w))) :
    (cubeOrientation (n + 1)).PreservesAt (if ε = 1 then o else -o)
      (fun w => s.toSingular (centred (n + 1) w)) w := by
  rcases Manifold.Orientation.preservesAt_or_neg (cubeOrientation (n + 1)) o
    (bijective_mfderiv_cube hT hn s hw) with h1 | h1
  · have h2 := isLocalCycleAt_of_preservesAt_cube hT hn o o s hw h1 (.inl ⟨rfl, rfl⟩)
    rcases Int.units_eq_one_or ε with rfl | rfl
    · rwa [if_pos rfl]
    · exact (not_isLocalCycleAt_neg hn h2 h).elim
  · have h2 := isLocalCycleAt_of_preservesAt_cube hT hn o (-o) s hw h1 (.inr ⟨rfl, rfl⟩)
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact (not_isLocalCycleAt_neg hn h h2).elim
    · rwa [if_neg (by decide)]

end Smooth

end FurtherTheorems.StableTheory
