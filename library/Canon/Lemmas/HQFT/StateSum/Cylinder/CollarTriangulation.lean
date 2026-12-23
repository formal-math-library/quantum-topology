/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.Cylinder.Construct
import Canon.Lemmas.HQFT.StateSum.FrameSigns
import Canon.Lemmas.HQFT.StateSum.Relative.Collar
import Canon.Lemmas.SimplicialComplex.CollarProduct
import Canon.Lemmas.SimplicialComplex.CollarTetrahedra
import Canon.Lemmas.Triangulation.PositiveOrderings

/-!
# The collar of a marked surface triangulates its cylinder

The cone cylinder over the triangulation of a marked surface, realised linearly, is a `C¹`
triangulation of the product with the interval.  Its fundamental signs make a tetrahedron
negative exactly when its increasing order is one of `PreAbstractSimplicialComplex.collarOrderings`
for the negative triangles of the surface.

## Main definitions

* `HQFT.StateSum.Mark.collarTriangulation`: the triangulation of the cylinder.

## Main results

* `HQFT.StateSum.Mark.isOfClass_collarTriangulation`: it is of class `C¹`.
* `HQFT.StateSum.Mark.collarVertex_comp_mem_collarOrderings_iff`: its signs.
-/

open CategoryTheory MonoidalCategory TensorCat Set Module AbstractSimplicialComplex
open PreAbstractSimplicialComplex PreAbstractSimplicialComplex.CollarVertex
open Manifold Manifold.ProdOverHalfSpace InstantonFloer
open scoped Manifold ContDiff

universe u v'

noncomputable section

namespace AbstractSimplicialComplex

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Two differentials within a closed face agree on its directions. -/
theorem hasFDerivWithinAt_closedFace_unique {f : (ι → ℝ) → F} {L L' : (ι → ℝ) →L[ℝ] F}
    {s : Finset ι} {x : ι → ℝ} (h : HasFDerivWithinAt f L (closedFace s) x)
    (h' : HasFDerivWithinAt f L' (closedFace s) x) (hx : x ∈ closedFace s) {v : ι → ℝ}
    (hv : ∀ i, i ∉ s → v i = 0) (hsum : ∑ i, v i = 0) : L v = L' v := by
  have hdir : ∀ i ∈ s, L (Pi.single i 1 - x) = L' (Pi.single i 1 - x) := fun i hi =>
    h.unique_on h' (mem_tangentConeAt_of_segment_subset
      ((convex_closedFace s).segment_subset hx (single_mem_closedFace hi)))
  have hsum' : ∑ i ∈ s, v i = 0 :=
    (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hv i hi).trans hsum
  have hv' : v = ∑ i ∈ s, v i • (Pi.single i 1 - x) := by
    rw [Finset.sum_congr rfl fun i _ => smul_sub (v i) _ x, Finset.sum_sub_distrib,
      ← Finset.sum_smul, hsum', zero_smul, sub_zero]
    funext j
    by_cases hj : j ∈ s <;> simp [Finset.sum_apply, Pi.single_apply, hj, hv]
  rw [hv', map_sum, map_sum]
  exact Finset.sum_congr rfl fun i hi => by rw [map_smul, map_smul, hdir i hi]

end AbstractSimplicialComplex

namespace HQFT.StateSum

variable {X : Type v'} [TopologicalSpace X] {x : X} {M : XManifold.{u} X x 2} (m : Mark x M)

/-- The triangulation of the cylinder over a marked surface by the collar. -/
abbrev Mark.collarTriangulation : TriangulationB (OrientedCylinder.Space 2 M.M) :=
  TriangulationB.ofHomeomorph m.T.complex.collarProduct
    ((m.T.complex.collarHomeomorph.trans
      ((Homeomorph.refl (Icc (0 : ℝ) 1)).prodCongr m.T.toHomeomorph)).trans
        (ModelChange.homeomorph _ _ _))

/-- The map of the ambient space of the collar that realises it in a chart of the surface. -/
def Mark.collarExtension (g : (Fin m.T.numVertices → ℝ) → M.M)
    (z : Fin m.collarTriangulation.numVertices → ℝ) : OrientedCylinder.Space 2 M.M :=
  ofProd (projIcc 0 1 zero_le_one (m.T.complex.collarCoord z).1,
    g (m.T.complex.collarCoord z).2)

/-- The simplex of the surface below a simplex of the collar. -/
def Mark.collarBase (s : Finset (Fin m.collarTriangulation.numVertices)) :
    Finset (Fin m.T.numVertices) :=
  (s.image m.T.complex.collarVertex).biUnion carrier

theorem Mark.collarBase_mem {s : Finset (Fin m.collarTriangulation.numVertices)}
    (hs : s ∈ m.collarTriangulation.faces) : m.collarBase s ∈ m.T.complex.faces :=
  m.T.complex.biUnion_carrier_mem hs

theorem Mark.mapsTo_collarBase (s : Finset (Fin m.collarTriangulation.numVertices)) :
    MapsTo m.T.complex.collarCoord (closedFace s) (Icc 0 1 ×ˢ closedFace (m.collarBase s)) :=
  m.T.complex.mapsTo_collarCoord s

/-- The realisation of a point of the collar, read through any extension of the triangulation of
the surface on the simplex below it. -/
theorem Mark.collarExtension_eq {g : (Fin m.T.numVertices → ℝ) → M.M}
    {s : Finset (Fin m.collarTriangulation.numVertices)}
    (hg : ∀ y : m.T.complex.stdRealization,
      (y : Fin m.T.numVertices → ℝ) ∈ closedFace (m.collarBase s) → g y = m.T.toHomeomorph y)
    (z : m.collarTriangulation.complex.stdRealization)
    (hz : (z : Fin m.collarTriangulation.numVertices → ℝ) ∈ closedFace s) :
    m.collarExtension g z = m.collarTriangulation.toHomeomorph z := by
  have h2 := (m.mapsTo_collarBase s hz).2
  show ofProd _ = ofProd _
  refine congrArg ofProd (Prod.ext (Subtype.ext ?_) ?_)
  · exact congrArg Subtype.val (projIcc_of_mem zero_le_one (m.mapsTo_collarBase s hz).1)
  · exact hg (m.T.complex.collarHomeomorph z).2 h2

/-- The collar is of class `C¹`. -/
theorem Mark.isOfClass_collarTriangulation : m.collarTriangulation.IsOfClass (𝓡∂ 3) 1 := by
  refine ⟨le_rfl, fun s hs => ?_⟩
  obtain ⟨g, hg, hgc, hinj⟩ := m.isOfClass.2 _ (m.collarBase_mem hs)
  refine ⟨m.collarExtension g, fun z hz => m.collarExtension_eq hg z hz, ?_, ?_⟩
  · have hc : ContMDiff 𝓘(ℝ, Fin m.collarTriangulation.numVertices → ℝ)
        𝓘(ℝ, ℝ × (Fin m.T.numVertices → ℝ)) 1 m.T.complex.collarCoord :=
      m.T.complex.collarCoord.contMDiff
    exact ((ProdOverHalfSpace.diffeomorph 2 (Icc (0 : ℝ) 1 × M.M) ∞).contMDiff.of_le
      (by simp)).comp_contMDiffOn
      ((contMDiffOn_projIcc.comp (contDiff_fst.contMDiff.comp hc).contMDiffOn
        fun z hz => (m.mapsTo_collarBase s hz).1).prodMk
        (hgc.comp (contDiff_snd.contMDiff.comp hc).contMDiffOn
          fun z hz => (m.mapsTo_collarBase s hz).2))
  intro z hz L hL v hv hsum hLv
  -- the level and the point below it, as differentiable maps on the cylinder
  have hP : MDifferentiableAt (𝓡∂ 3) ((𝓡∂ 1).prod (𝓡 2))
      (toProd : OrientedCylinder.Space 2 M.M → Icc (0 : ℝ) 1 × M.M) (m.collarExtension g z) :=
    (ProdOverHalfSpace.diffeomorph 2 (Icc (0 : ℝ) 1 × M.M) ∞).symm.mdifferentiable (by simp) _
  have h1 : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ)
      (fun p : OrientedCylinder.Space 2 M.M => ((toProd p).1 : ℝ)) (m.collarExtension g z) :=
    (contMDiff_subtypeVal_Icc.mdifferentiable (one_ne_zero (α := WithTop ℕ∞)) _).comp _
      (mdifferentiableAt_fst.comp _ hP)
  have hd1 : HasFDerivWithinAt (fun w => (m.T.complex.collarCoord w).1)
      ((mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun p : OrientedCylinder.Space 2 M.M => ((toProd p).1 : ℝ))
        (m.collarExtension g z)).comp L) (closedFace s) z := by
    refine (hasMFDerivWithinAt_iff_hasFDerivWithinAt.1
      (h1.hasMFDerivAt.comp_hasMFDerivWithinAt z hL)).congr_of_eventuallyEq ?_ ?_
    · exact Filter.eventually_of_mem self_mem_nhdsWithin fun w hw =>
        (congrArg Subtype.val (projIcc_of_mem zero_le_one (m.mapsTo_collarBase s hw).1)).symm
    · exact (congrArg Subtype.val (projIcc_of_mem zero_le_one (m.mapsTo_collarBase s hz).1)).symm
  have hlev : (m.T.complex.collarCoord v).1 = 0 := by
    have h := hasFDerivWithinAt_closedFace_unique
      (((ContinuousLinearMap.fst ℝ ℝ (Fin m.T.numVertices → ℝ)).comp
        m.T.complex.collarCoord).hasFDerivWithinAt) hd1 hz hv hsum
    refine h.trans ?_
    show mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) _ _ (L v) = 0
    rw [hLv, map_zero]
  set y : Fin m.T.numVertices → ℝ := (m.T.complex.collarCoord z).2
  have hy := (m.mapsTo_collarBase s hz).2
  set L₂ := mfderivWithin 𝓘(ℝ, Fin m.T.numVertices → ℝ) (𝓡 2) g (closedFace (m.collarBase s)) y
  have hg₂ := ((hgc y hy).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt
  have hsrc : g y ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) (g y)).source := mem_chart_source _ _
  have hG₂ := hasMFDerivWithinAt_iff_hasFDerivWithinAt.1
    ((mdifferentiableAt_extChartAt (I := 𝓡 2) hsrc).hasMFDerivAt.comp_hasMFDerivWithinAt y hg₂)
  have h2 : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun p : OrientedCylinder.Space 2 M.M => extChartAt (𝓡 2) (g y) (toProd p).2)
      (m.collarExtension g z) :=
    MDifferentiableAt.comp (f := fun p : OrientedCylinder.Space 2 M.M => (toProd p).2) _
      (mdifferentiableAt_extChartAt (I := 𝓡 2) hsrc) (mdifferentiableAt_snd.comp _ hP)
  have hd2 := hasMFDerivWithinAt_iff_hasFDerivWithinAt.1
    (h2.hasMFDerivAt.comp_hasMFDerivWithinAt z hL)
  have hd2' := hG₂.comp z ((ContinuousLinearMap.snd ℝ ℝ (Fin m.T.numVertices → ℝ)).comp
    m.T.complex.collarCoord).hasFDerivWithinAt fun w hw => (m.mapsTo_collarBase s hw).2
  have hu := hasFDerivWithinAt_closedFace_unique hd2' hd2 hz hv hsum
  have hzero : L₂ (m.T.complex.collarCoord v).2 = 0 := by
    refine (isInvertible_mfderiv_extChartAt (mem_extChartAt_source (I := 𝓡 2) (g y))).injective ?_
    refine (hu.trans ?_).trans
      (map_zero (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (extChartAt (𝓡 2) (g y)) (g y))).symm
    show mfderiv (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) _ _ (L v) = 0
    rw [hLv, map_zero]
  refine m.T.complex.eq_zero_of_collarCoord_eq_zero hs hv (Prod.ext hlev ?_)
  refine hinj y hy L₂ hg₂ _ (fun i hi => ?_) ?_ hzero
  · show collarPoint (m.T.complex.collarExtend v) i = 0
    rw [collarPoint_apply]
    refine Finset.sum_eq_zero fun a _ => by_contra fun h => hi ?_
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
    obtain ⟨j, rfl, hj⟩ := m.T.complex.exists_of_collarExtend_ne_zero h1
    exact Finset.mem_biUnion.2 ⟨_, Finset.mem_image_of_mem _
      (by_contra fun h' => hj (hv j h')), not_not.1 fun h' => h2 (weight_eq_zero_iff.2 h')⟩
  · show ∑ i, collarPoint (m.T.complex.collarExtend v) i = 0
    rw [sum_collarPoint, ← hsum]
    refine (Finset.sum_of_injOn m.T.complex.collarVertex
      m.T.complex.collarVertex.injective.injOn (fun _ _ => Finset.mem_univ _) (fun a _ ha => ?_)
      fun i _ => (m.T.complex.collarExtend_apply v i).symm).symm
    by_contra h
    obtain ⟨j, rfl, -⟩ := m.T.complex.exists_of_collarExtend_ne_zero h
    exact ha ⟨j, Finset.mem_coe.2 (Finset.mem_univ j), rfl⟩

/-- The homogeneous determinant of a frame is the determinant of its differences. -/
theorem frameDet_eq_det_sub {n : ℕ} (b c : Fin n)
    (w : Fin 4 → CollarVertex (Fin n) (Fin n)) :
    frameDet b c w = (Matrix.of fun (i j : Fin 3) =>
      ![(w j.succ).level - (w 0).level, (w j.succ).weight b - (w 0).weight b,
        (w j.succ).weight c - (w 0).weight c] i).det := by
  simp [frameDet, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- Below a tetrahedron of the collar, an order of the triangle is negative exactly when the
frame of the surface there has the sign opposite to the chart sign. -/
theorem Mark.sign_mul_det_neg_of_negativeTriangle {a b c : Fin m.T.numVertices}
    (habc : ![a, b, c] ∈ m.negativeTriangles) {y : m.T.complex.stdRealization}
    (hy : (y : Fin m.T.numVertices → ℝ) ∈ closedFace ({a, b, c} : Finset (Fin m.T.numVertices)))
    (hpos : ∀ v ∈ ({a, b, c} : Finset (Fin m.T.numVertices)), (y : Fin m.T.numVertices → ℝ) v ≠ 0) :
    ∃ (G : (Fin m.T.numVertices → ℝ) → EuclideanSpace ℝ (Fin 2))
      (L : (Fin m.T.numVertices → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      (∀ y' : m.T.complex.stdRealization,
        (y' : Fin m.T.numVertices → ℝ) ∈ closedFace ({a, b, c} : Finset (Fin m.T.numVertices)) →
          G y' = extChartAt (𝓡 2) (m.T.toHomeomorph y) (m.T.toHomeomorph y')) ∧
      HasFDerivWithinAt G L (closedFace ({a, b, c} : Finset (Fin m.T.numVertices))) y ∧
      ((M.orientation.sign (m.T.toHomeomorph y) : ℤˣ) : ℝ) *
        ((L (Pi.single b 1 - Pi.single a 1)) 0 * (L (Pi.single c 1 - Pi.single a 1)) 1 -
          (L (Pi.single b 1 - Pi.single a 1)) 1 * (L (Pi.single c 1 - Pi.single a 1)) 0) < 0 := by
  obtain ⟨ε, hε, s, π, hp, hπ⟩ := habc
  have hs : s.1 = {a, b, c} := by
    rw [← s.image_vertex_comp π, ← hp]
    ext v
    simp [Fin.exists_fin_succ, eq_comm]
  rw [← hs] at hy hpos ⊢
  obtain ⟨G, L, -, -, -, hG, -, hGd, hLinj⟩ := m.isOfClass.exists_chartFun y s.2.1 hy
  refine ⟨G, L, hG, hGd, ?_⟩
  have hmemv : ∀ j, s.vertex j ∈ s.1 := Finset.orderEmbOfFin_mem s.1 s.2.2
  have hsum : ∑ j, (y : Fin m.T.numVertices → ℝ) (s.vertex j) = 1 := by
    rw [← hy.1.2]
    refine Finset.sum_of_injOn s.vertex s.vertex.injective.injOn (fun _ _ => Finset.mem_univ _)
      (fun v _ hv => hy.2 v fun h => hv ?_) fun _ _ => rfl
    obtain ⟨j, hj⟩ := (Finset.range_orderEmbOfFin s.1 s.2.2).symm ▸ Finset.mem_coe.2 h
    exact ⟨j, Finset.mem_coe.2 (Finset.mem_univ j), hj⟩
  let b₂ : stdSimplex ℝ (Fin 3) := ⟨fun j => y.1 (s.vertex j), fun j => hy.1.1 _, hsum⟩
  have hmap : (stdSimplex.map s.vertex b₂ : Fin m.T.numVertices → ℝ) = y.1 := by
    funext v
    by_cases hv : v ∈ s.1
    · obtain ⟨j, rfl⟩ := (Finset.range_orderEmbOfFin s.1 s.2.2).symm ▸ Finset.mem_coe.2 hv
      exact s.map_vertex_apply b₂ j
    · rw [hy.2 v hv]
      exact (map_mem_closedFace s.vertex hmemv b₂).2 v hv
  have hpt : s.toSingular b₂ = m.T.toHomeomorph y :=
    congrArg m.T.toHomeomorph (Subtype.ext hmap)
  -- the frame of the simplex has an invertible differential
  set A := Matrix.of fun i (j : Fin 2) =>
    L (Pi.single (s.vertex j.succ) 1 - Pi.single (s.vertex 0) 1) i with hA
  have hdet : A.det ≠ 0 := by
    intro h0
    obtain ⟨r, hr, hAr⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    refine hr ?_
    set w : Fin m.T.numVertices → ℝ :=
      ∑ j : Fin 2, r j • (Pi.single (s.vertex j.succ) 1 - Pi.single (s.vertex 0) 1) with hw
    have hLw : L w = 0 := by
      ext i
      have := congrFun hAr i
      simpa [hA, hw, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using this
    have hw0 := hLinj w (fun v hv => ?_) ?_ hLw
    · funext j
      have h1 := congrFun hw0 (s.vertex j.succ)
      fin_cases j <;>
        simpa [hw, Fin.sum_univ_two, Pi.single_apply, s.vertex.injective.eq_iff] using h1
    · have hne : ∀ k, v ≠ s.vertex k := fun k e => hv (e ▸ hmemv k)
      simp [hw, Fin.sum_univ_two, hne]
    · simp [hw, Fin.sum_univ_two, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_sub_distrib]
  have key := m.isOfClass.sign_mul_det_pos M.orientation hε s (b := b₂)
    (fun j => hpos _ (hmemv j)) (G := G) (L := L)
    (fun y' hy' => (hG y' hy').trans (by rw [hpt])) (hmap.symm ▸ hGd) hdet
  rw [hpt] at key
  -- the homogeneous determinant of the vertices changes by the sign of the permutation
  let D : (Fin 3 → Fin m.T.numVertices) → ℝ := fun q =>
    (Matrix.of fun i => ![1, L (Pi.single (q i) 1) 0, L (Pi.single (q i) 1) 1]).det
  have hD : ∀ q : Fin 3 → Fin m.T.numVertices, D q =
      L (Pi.single (q 1) 1 - Pi.single (q 0) 1) 0 * L (Pi.single (q 2) 1 - Pi.single (q 0) 1) 1 -
        L (Pi.single (q 1) 1 - Pi.single (q 0) 1) 1 *
          L (Pi.single (q 2) 1 - Pi.single (q 0) 1) 0 := by
    intro q
    simp [D, Matrix.det_fin_three]
    ring
  have hperm : D ![a, b, c] = ((Equiv.Perm.sign π : ℤ) : ℝ) * A.det := by
    rw [hp]
    have h1 : D (s.vertex ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℝ) * D s.vertex := by
      simp only [D]
      rw [← Matrix.det_permute π]
      rfl
    rw [h1, hD, Matrix.det_fin_two]
    simp [hA]
    ring
  have h := hD ![a, b, c]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at h
  rw [← h, hperm, hπ]
  push_cast [Units.val_neg] at key ⊢
  linarith

/-- Every order of a triangle of a marked surface, or the one with the first two vertices
exchanged, is negative. -/
theorem Mark.mem_negativeTriangles_or_swap {a b c : Fin m.T.numVertices} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (h : {a, b, c} ∈ m.T.complex.faces) :
    ![a, b, c] ∈ m.negativeTriangles ∨ ![b, a, c] ∈ m.negativeTriangles := by
  obtain ⟨ε, hε⟩ := m.isOfClass.exists_signedChain_isFundamentalCycle
    M.orientation.toOrientation (d := 1) finrank_euclideanSpace_fin
  have hinj : Function.Injective ![a, b, c] := fun i j e => by
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]
  obtain ⟨s, π, hp⟩ := TriangulationB.Simplex.exists_vertex_comp_eq hinj (by
    convert h using 1
    ext v
    simp [Fin.exists_fin_succ, eq_comm])
  by_cases hsign : Equiv.Perm.sign π = -ε s
  · exact Or.inl ⟨ε, hε, s, π, hp, hsign⟩
  · refine Or.inr ⟨ε, hε, s, π * Equiv.swap 0 1, ?_, ?_⟩
    · funext i
      rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, ← hp]
      fin_cases i <;> rfl
    · rw [map_mul, Equiv.Perm.sign_swap (by decide)]
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h1 | h1 <;>
        rcases Int.units_eq_one_or (ε s) with h2 | h2 <;> simp_all

/-- The negative orders list three distinct vertices. -/
theorem Mark.injective_of_mem_negativeTriangles {p : Fin 3 → Fin m.T.numVertices}
    (hp : p ∈ m.negativeTriangles) : Function.Injective p := by
  obtain ⟨ε, -, s, π, rfl, -⟩ := hp
  exact s.vertex.injective.comp π.injective

/-- **The signs of the collar.**  For fundamental signs, a tetrahedron of the collar is negative
exactly when its increasing order is one of the orders of the collar. -/
theorem Mark.collarVertex_comp_mem_collarOrderings_iff
    {ε : m.collarTriangulation.Simplex 3 → ℤˣ}
    (hε : Manifold.IsFundamentalCycle (OrientedCylinder.orientation M.orientation).toOrientation
      (m.collarTriangulation.signedChain ε)) (σ : m.collarTriangulation.Simplex 3) :
    m.T.complex.collarVertex ∘ σ.vertex ∈ collarOrderings id m.negativeTriangles ↔ ε σ = -1 := by
  classical
  set K := m.T.complex
  set v := K.collarVertex ∘ σ.vertex with hv
  have hvinj : Function.Injective v := K.collarVertex.injective.comp σ.vertex.injective
  have himg : Finset.univ.image v = σ.1.image K.collarVertex := by
    rw [hv, ← Finset.image_image]
    exact congrArg _ (Finset.image_orderEmbOfFin_univ _ _)
  have hdim : ∀ s ∈ K.toPreAbstractSimplicialComplex.faces, s.card ≤ 3 := fun s hs => by
    have := m.isOfClass.card_le (fun _ => BoundarylessManifold.isInteriorPoint) hs
    rw [finrank_euclideanSpace_fin] at this
    omega
  obtain ⟨a, b, c, habc, hun, hframe, hiff⟩ := exists_collarOrderings_iff_frameDet_pos
    (L := K.toPreAbstractSimplicialComplex) hdim
    (pos := m.negativeTriangles) (fun _ _ _ => m.mem_negativeTriangles_or_swap)
    (fun _ => m.injective_of_mem_negativeTriangles) hvinj (himg ▸ σ.2.1)
  rw [hiff]
  have habc' := m.injective_of_mem_negativeTriangles habc
  have hab : a ≠ b := habc'.ne (a₁ := 0) (a₂ := 1) (by decide)
  have hac : a ≠ c := habc'.ne (a₁ := 0) (a₂ := 2) (by decide)
  have hbc : b ≠ c := habc'.ne (a₁ := 1) (a₂ := 2) (by decide)
  have hbase : m.collarBase σ.1 = {a, b, c} := by rw [← hun, himg]; rfl
  -- the barycentre of the tetrahedron and the point of the surface below it
  set β : stdSimplex ℝ (Fin 4) := stdSimplex.barycenter
  have hβ : ∀ i, β i ≠ 0 := fun i => inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  let z : m.collarTriangulation.complex.stdRealization := ⟨stdSimplex.map σ.vertex β,
    m.collarTriangulation.complex.map_mem_realization σ.vertex σ.2.1
      (Finset.orderEmbOfFin_mem _ _) β⟩
  have hz : (z : Fin m.collarTriangulation.numVertices → ℝ) ∈ closedFace σ.1 :=
    map_mem_closedFace σ.vertex (Finset.orderEmbOfFin_mem _ _) β
  have hzv : ∀ i, K.collarExtend z.1 (v i) = β i := fun i =>
    (K.collarExtend_apply _ _).trans (σ.map_vertex_apply β i)
  have hzn : ∀ u, 0 ≤ K.collarExtend z.1 u := K.collarExtend_nonneg hz.1.1
  set y : K.stdRealization := (K.collarHomeomorph z).2 with hy
  have hyv : (y : Fin m.T.numVertices → ℝ) ∈ closedFace ({a, b, c} : Finset _) :=
    hbase ▸ (m.mapsTo_collarBase σ.1 hz).2
  have hypos : ∀ u ∈ ({a, b, c} : Finset (Fin m.T.numVertices)),
      (y : Fin m.T.numVertices → ℝ) u ≠ 0 := fun u hu => by
    rw [← hun] at hu
    obtain ⟨w, hw, huw⟩ := Finset.mem_biUnion.1 hu
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw
    exact (collarPoint_ne_zero_iff hzn u).2
      (Finset.mem_biUnion.2 ⟨v i, mem_collarSupport.2 ((hzv i).symm ▸ hβ i), huw⟩)
  obtain ⟨G, L, hG, hGd, hneg⟩ := m.sign_mul_det_neg_of_negativeTriangle habc hyv hypos
  -- the barycentre is below the top
  obtain ⟨i₀, hi₀⟩ : ∃ i, (v i).level < 1 := by
    by_contra hall
    push Not at hall
    have htop : ∀ i, ∃ u, v i = top u := fun i => by
      rcases h : v i with u | u | τ
      · exact ⟨u, rfl⟩
      · exact absurd (hall i) (by simp [h, level])
      · exact absurd (hall i) (by norm_num [h, level])
    choose u hu using htop
    have huinj : Function.Injective u := fun i j e => hvinj (by rw [hu i, hu j, e])
    have h4 : (Finset.univ.image u).card ≤ ({a, b, c} : Finset (Fin m.T.numVertices)).card :=
      Finset.card_le_card fun w hw => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw
        rw [← hun]
        exact Finset.mem_biUnion.2 ⟨v i, Finset.mem_image_of_mem v (Finset.mem_univ i), by
          rw [hu i]; exact Finset.mem_singleton_self _⟩
    rw [Finset.card_image_of_injective _ huinj, Finset.card_fin] at h4
    exact absurd (h4.trans Finset.card_le_three) (by norm_num)
  have hlt : (K.collarCoord z.1).1 < 1 := by
    have hsum : ∑ u, K.collarExtend z.1 u = 1 :=
      (sum_collarPoint _).symm.trans (m.mapsTo_collarBase σ.1 hz).2.1.2
    show collarHeight (K.collarExtend z.1) < 1
    rw [collarHeight_apply]
    refine lt_of_lt_of_eq ?_ hsum
    refine Finset.sum_lt_sum (fun u _ => mul_le_of_le_one_right (hzn u) u.level_mem_Icc.2)
      ⟨v i₀, Finset.mem_univ _, ?_⟩
    exact mul_lt_of_lt_one_right ((hzn _).lt_of_ne' ((hzv i₀).symm ▸ hβ i₀)) hi₀
  set p := m.collarTriangulation.toHomeomorph z
  have hpt : σ.toSingular β = p := rfl
  have hp2 : (toProd p).2 = m.T.toHomeomorph y := rfl
  have hp1' : ((toProd p).1 : ℝ) < 1 := hlt
  -- the chart at the barycentre
  let G₃ : (Fin m.collarTriangulation.numVertices → ℝ) → EuclideanSpace ℝ (Fin 3) := fun w =>
    modelEquiv 2 (EuclideanSpace.single 0 (K.collarCoord w).1, G (K.collarCoord w).2)
  let L₃ : (Fin m.collarTriangulation.numVertices → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (modelEquiv 2).toContinuousLinearMap.comp
      (((ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).comp
        ((ContinuousLinearMap.fst ℝ ℝ (Fin m.T.numVertices → ℝ)).comp K.collarCoord)).prod
        (L.comp ((ContinuousLinearMap.snd ℝ ℝ (Fin m.T.numVertices → ℝ)).comp K.collarCoord)))
  have hG₃ : ∀ w : m.collarTriangulation.complex.stdRealization,
      (w : Fin m.collarTriangulation.numVertices → ℝ) ∈ closedFace σ.1 →
        G₃ w = extChartAt (𝓡∂ 3) (σ.toSingular β) (m.collarTriangulation.toHomeomorph w) := by
    intro w hw
    rw [hpt, ProdOverHalfSpace.extChartAt_apply, extChartAt_prod]
    refine congrArg (modelEquiv 2) (Prod.ext ?_ ?_)
    · rw [PartialEquiv.prod_coe]
      simp only [extChartAt, OpenPartialHomeomorph.extend_coe, Function.comp_apply]
      rw [Icc_chartedSpaceChartAt_of_le_top hp1']
      ext i
      fin_cases i
      simp [IccLeftChart, modelWithCornersEuclideanHalfSpace]
      rfl
    · show G (K.collarCoord w.1).2 = extChartAt (𝓡 2) (toProd p).2 _
      rw [hp2]
      exact hG (K.collarHomeomorph w).2 (hbase ▸ (m.mapsTo_collarBase σ.1 hw).2)
  have hG₃d : HasFDerivWithinAt G₃ L₃ (closedFace σ.1)
      (stdSimplex.map σ.vertex β : Fin m.collarTriangulation.numVertices → ℝ) := by
    refine (modelEquiv 2).toContinuousLinearMap.hasFDerivAt.comp_hasFDerivWithinAt _
      (HasFDerivWithinAt.prodMk ?_ ?_)
    · refine HasFDerivWithinAt.congr' (ContinuousLinearMap.hasFDerivWithinAt _) (fun w _ => ?_) hz
      ext i
      fin_cases i
      simp [ContinuousLinearMap.toSpanSingleton_apply]
    · exact hGd.comp (z : Fin m.collarTriangulation.numVertices → ℝ)
        ((ContinuousLinearMap.snd ℝ ℝ (Fin m.T.numVertices → ℝ)).comp
          K.collarCoord).hasFDerivWithinAt
        fun w hw => hbase ▸ (m.mapsTo_collarBase σ.1 hw).2
  -- the frame factors through that of the triangle below
  set e₁ : Fin m.T.numVertices → ℝ := Pi.single b 1 - Pi.single a 1
  set e₂ : Fin m.T.numVertices → ℝ := Pi.single c 1 - Pi.single a 1
  have hw : ∀ j : Fin 3, (v j.succ).weight - (v 0).weight =
      ((v j.succ).weight b - (v 0).weight b) • e₁ +
        ((v j.succ).weight c - (v 0).weight c) • e₂ := by
    intro j
    have hout : ∀ i u, u ∉ ({a, b, c} : Finset (Fin m.T.numVertices)) → (v i).weight u = 0 :=
      fun i u hu => weight_eq_zero_iff.2 fun h => hu (hun ▸ Finset.mem_biUnion.2
        ⟨v i, Finset.mem_image_of_mem v (Finset.mem_univ i), h⟩)
    have hsum : ∀ i, (v i).weight a + (v i).weight b + (v i).weight c = 1 := fun i => by
      rw [← (v i).sum_weight, ← Finset.sum_subset (Finset.subset_univ {a, b, c})
        fun u _ hu => hout i u hu]
      simp [hab, hac, hbc, add_assoc]
    funext u
    by_cases hu : u ∈ ({a, b, c} : Finset (Fin m.T.numVertices))
    · rcases Finset.mem_insert.1 hu with rfl | hu
      · simp [e₁, e₂, hab, hac]
        linarith [hsum j.succ, hsum 0]
      · rcases Finset.mem_insert.1 hu with rfl | hu
        · simp [e₁, e₂, hab.symm, hbc]
        · obtain rfl := Finset.mem_singleton.1 hu
          simp [e₁, e₂, hac.symm, hbc.symm]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      simp [e₁, e₂, hu, hout _ u (by simp [hu])]
  have hcol : ∀ i (j : Fin 3), L₃ (Pi.single (σ.vertex j.succ) 1 - Pi.single (σ.vertex 0) 1) i =
      ![(v j.succ).level - (v 0).level,
        ((v j.succ).weight b - (v 0).weight b) * L e₁ 0 +
          ((v j.succ).weight c - (v 0).weight c) * L e₂ 0,
        ((v j.succ).weight b - (v 0).weight b) * L e₁ 1 +
          ((v j.succ).weight c - (v 0).weight c) * L e₂ 1] i := by
    intro i j
    have hc : K.collarCoord (Pi.single (σ.vertex j.succ) 1 - Pi.single (σ.vertex 0) 1) =
        ((v j.succ).level - (v 0).level, (v j.succ).weight - (v 0).weight) := by
      rw [map_sub]
      exact congrArg₂ (· - ·) (K.collarCoord_single _) (K.collarCoord_single _)
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [L₃, ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe,
        Function.comp_apply, ContinuousLinearMap.prod_apply, modelEquiv_apply_zero, hc]
      simp [ContinuousLinearMap.toSpanSingleton_apply]
    · simp only [L₃, ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe,
        Function.comp_apply, ContinuousLinearMap.prod_apply, modelEquiv_apply_succ, hc,
        ContinuousLinearMap.coe_snd', hw j]
      fin_cases i <;> simp
  have hdet : (Matrix.of fun i (j : Fin 3) =>
      L₃ (Pi.single (σ.vertex j.succ) 1 - Pi.single (σ.vertex 0) 1) i).det =
      (L e₁ 0 * L e₂ 1 - L e₁ 1 * L e₂ 0) * frameDet b c v := by
    rw [frameDet_eq_det_sub, Matrix.det_fin_three, Matrix.det_fin_three]
    simp only [Matrix.of_apply, hcol]
    simp
    ring
  have hsign : ((OrientedCylinder.orientation M.orientation).sign (σ.toSingular β)) =
      M.orientation.sign (m.T.toHomeomorph y) := by
    rw [hpt]
    exact (OrientedCylinder.sign_of_lt _ hp1').trans (by rw [hp2])
  have key := m.isOfClass_collarTriangulation.sign_mul_det_pos
    (OrientedCylinder.orientation M.orientation) hε σ hβ hG₃ hG₃d
    (by rw [hdet]; exact mul_ne_zero (fun h => by
      rw [h, mul_zero] at hneg
      exact lt_irrefl _ hneg) hframe)
  rw [hdet, hsign] at key
  rcases Int.units_eq_one_or (ε σ) with h | h
  · refine iff_of_false (fun hp => ?_) (by rw [h]; decide)
    rw [h, one_mul] at key
    nlinarith
  · refine iff_of_true ?_ h
    rw [h, neg_one_mul, Units.val_neg, Int.cast_neg] at key
    nlinarith

end HQFT.StateSum

end
