/-
The signature of the complex projective plane.
-/
import Canon.Lemmas.AlgebraicTopology.BoxChain
import Canon.Lemmas.AlgebraicTopology.CupLocal
import Canon.Lemmas.AlgebraicTopology.RankOneCupForm
import Canon.Lemmas.Kirby.ProjectivePlaneCycles
import Canon.Lemmas.Manifold.LocalCyclePush
import Canon.Lemmas.Manifold.SignatureExistsUnique
import Canon.Lemmas.Manifold.SphereProductCupSquare

/-!
# The signature of the projective plane is one

Two cocycles dual to the line vanish off the coordinate lines `x = 0` and `y = 0`, which meet at
`[0 : 0 : 1]` only.  Their cup product on a fundamental cycle is computed on a cube around that
point, where it is the product of their values on two triangles in complex lines, `1 · 1`.  So
the intersection form, of rank one, is positive.

## Main result

* `Kirby.ProjectivePlane.isSignature_orientation`: the signature is `1` for the complex
  orientation.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open CategoryTheory Simplicial Opposite Set Function Module AlgebraicTopology

noncomputable section

namespace Kirby

namespace ProjectivePlane

/-- The plane. -/
private abbrev R2 := EuclideanSpace ℝ (Fin 2)
/-- Euclidean four-space. -/
private abbrev R4 := EuclideanSpace ℝ (Fin 4)
/-- The two-sphere. -/
private abbrev S2 := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-! ### The cube at the origin -/

open Manifold.FlatTorus (cubeVertex cubeCentre)

/-- The affine chart around the origin, with the barycentre of the cube at the origin. -/
def boxMap : C(R4, ProjectivePlane) :=
  ⟨fun q => chartInv 2 (q - cubeCentre 4),
    (continuous_chartInv 2).comp (continuous_id.sub continuous_const)⟩

/-- The cube in homogeneous coordinates. -/
theorem boxMap_apply (q : R4) : ∃ h,
    boxMap q = mk ⟨![⟨q 0 - 4 / 5, q 1 - 3 / 5⟩, ⟨q 2 - 2 / 5, q 3 - 1 / 5⟩, 1], h⟩ := by
  have e : vec 2 (toR4.symm (q - cubeCentre 4)) =
      ![⟨q 0 - 4 / 5, q 1 - 3 / 5⟩, ⟨q 2 - 2 / 5, q 3 - 1 / 5⟩, 1] := by
    funext k
    fin_cases k <;> simp [vec_two_zero, vec_two_one, vec_self, toR4_symm_apply,
      Manifold.FlatTorus.cubeCentre_apply] <;> norm_num
  exact ⟨e ▸ vec_ne_zero 2 _, congrArg mk (Subtype.ext e)⟩

/-- The cube meets the first coordinate line only over its point `(4/5, 3/5)`. -/
theorem boxMap_notMem_affine_zero {q : R4} (h : boxMap q ∉ affine 0) :
    q 0 = 4 / 5 ∧ q 1 = 3 / 5 := by
  obtain ⟨hne, hq⟩ := boxMap_apply q
  rw [hq, mk_mem_affine, not_not] at h
  simp [Complex.ext_iff] at h
  constructor <;> linarith [h.1, h.2]

/-- The cube meets the second coordinate line only over its point `(2/5, 1/5)`. -/
theorem boxMap_notMem_affine_one {q : R4} (h : boxMap q ∉ affine 1) :
    q 2 = 2 / 5 ∧ q 3 = 1 / 5 := by
  obtain ⟨hne, hq⟩ := boxMap_apply q
  rw [hq, mk_mem_affine, not_not] at h
  simp [Complex.ext_iff] at h
  constructor <;> linarith [h.1, h.2]

/-- Only the barycentre is sent to `[0 : 0 : 1]`. -/
theorem eq_cubeCentre_of_boxMap_eq_origin {q : R4} (h : boxMap q = origin) :
    q = cubeCentre 4 := by
  have h' := congrArg (chartFun 2) h
  rw [origin, chartFun_chartInv] at h'
  change chartFun 2 (chartInv 2 (q - cubeCentre 4)) = 0 at h'
  rwa [chartFun_chartInv, sub_eq_zero] at h'

/-- The barycentre is sent to `[0 : 0 : 1]`. -/
theorem boxMap_cubeCentre : boxMap (cubeCentre 4) = origin := by
  show chartInv 2 (cubeCentre 4 - cubeCentre 4) = origin
  rw [sub_self]
  rfl

/-- Two vectors with last coordinates `0` and `1`, the first one nonzero, span a line. -/
theorem isLinePair_of_third {P Q : Fin 3 → ℂ} {i : Fin 3} (hP : P 2 = 0) (hQ : Q 2 = 1)
    (hi : P i ≠ 0) : IsLinePair P Q := fun u v h => by
  have hv : v = 0 := by simpa [hP, hQ] using congrFun h 2
  exact ⟨(mul_eq_zero.1 (by simpa [hv] using congrFun h i)).resolve_right hi, hv⟩

/-- The first complex coordinate of the barycentre. -/
def boxFst : ℂ := ⟨4 / 5, 3 / 5⟩

/-- The second complex coordinate of the barycentre. -/
def boxSnd : ℂ := ⟨2 / 5, 1 / 5⟩

/-- The line through the front triangle of the cube. -/
theorem isLinePair_front : IsLinePair ![1, 0, 0] ![-boxFst, -boxSnd, 1] :=
  isLinePair_of_third (i := 0) rfl rfl one_ne_zero

/-- The line through the back triangle of the cube. -/
theorem isLinePair_back : IsLinePair ![0, 1, 0] ![1 + Complex.I - boxFst, -boxSnd, 1] :=
  isLinePair_of_third (i := 1) rfl rfl one_ne_zero

/-- The line through the front triangle is homologous to the line at infinity. -/
theorem exists_boundary_eq_front {μ : singularChain S2 2}
    (hμ : singularChainBoundary S2 2 μ = 0) :
    ∃ w : singularChain ProjectivePlane 3, singularChainBoundary ProjectivePlane 3 w =
      singularChainPush 2 (line isLinePair_front) μ -
        singularChainPush 2 (line isLinePair_infinity) μ := by
  let Q : unitInterval → Fin 3 → ℂ := fun t =>
    ![-boxFst * ((t : ℝ) : ℂ), 1 - ((t : ℝ) : ℂ) - boxSnd * ((t : ℝ) : ℂ), ((t : ℝ) : ℂ)]
  have hQ : Continuous Q := by
    refine continuous_pi fun k => ?_
    fin_cases k <;> simp [Q] <;> fun_prop
  have h : ∀ t, IsLinePair ![1, 0, 0] (Q t) := fun t u v e => by
    have e1 := congrFun e 1
    have e2 := congrFun e 2
    have e0 := congrFun e 0
    simp [Q] at e0 e1 e2
    have hv : v = 0 := by
      rcases e2 with h | h
      · exact h
      · simpa [h] using e1
    exact ⟨by simpa [hv] using e0, hv⟩
  have hQ1 : Q 1 = ![-boxFst, -boxSnd, 1] := by
    funext k; fin_cases k <;> simp [Q]
  have hQ0 : Q 0 = ![0, 1, 0] := by
    funext k; fin_cases k <;> simp [Q]
  obtain ⟨w, hw⟩ := exists_boundary_eq_line (P := fun _ => ![1, 0, 0]) continuous_const hQ h hμ
  have e1 : line (h 1) = line isLinePair_front := by congr 1
  have e0 : line (h 0) = line isLinePair_infinity := by congr 1
  exact ⟨w, by rw [hw, e1, e0]⟩

/-- The line through the back triangle is homologous to the line through the front triangle. -/
theorem exists_boundary_eq_back {μ : singularChain S2 2}
    (hμ : singularChainBoundary S2 2 μ = 0) :
    ∃ w : singularChain ProjectivePlane 3, singularChainBoundary ProjectivePlane 3 w =
      singularChainPush 2 (line isLinePair_back) μ -
        singularChainPush 2 (line isLinePair_front) μ := by
  let P : unitInterval → Fin 3 → ℂ := fun t => ![1 - ((t : ℝ) : ℂ), ((t : ℝ) : ℂ), 0]
  let Q : unitInterval → Fin 3 → ℂ := fun t =>
    ![(1 + Complex.I) * ((t : ℝ) : ℂ) - boxFst, -boxSnd, 1]
  have hP : Continuous P := by
    refine continuous_pi fun k => ?_
    fin_cases k <;> simp [P] <;> fun_prop
  have hQ : Continuous Q := by
    refine continuous_pi fun k => ?_
    fin_cases k <;> simp [Q] <;> fun_prop
  have h : ∀ t, IsLinePair (P t) (Q t) := fun t => by
    by_cases ht : ((t : ℝ) : ℂ) = 0
    · exact isLinePair_of_third (i := 0) rfl rfl (by simp [P, ht])
    · exact isLinePair_of_third (i := 1) rfl rfl (by simpa [P] using ht)
  have eP1 : P 1 = ![0, 1, 0] := by funext k; fin_cases k <;> simp [P]
  have eP0 : P 0 = ![1, 0, 0] := by funext k; fin_cases k <;> simp [P]
  have eQ1 : Q 1 = ![1 + Complex.I - boxFst, -boxSnd, 1] := by funext k; fin_cases k <;> simp [Q]
  have eQ0 : Q 0 = ![-boxFst, -boxSnd, 1] := by funext k; fin_cases k <;> simp [Q]
  obtain ⟨w, hw⟩ := exists_boundary_eq_line hP hQ h hμ
  have e1 : line (h 1) = line isLinePair_back := by congr 1
  have e0 : line (h 0) = line isLinePair_front := by congr 1
  exact ⟨w, by rw [hw, e1, e0]⟩

/-- A line leaves an affine chart at one point only. -/
theorem line_mem_affine {i : Fin 3} {P Q : Fin 3 → ℂ} (h : IsLinePair P Q) (hP : P i = 1)
    {c : R2} (hQ : Q i = -⟨c 0, c 1⟩) {n : S2} (hn : n ≠ planeParam c) :
    line h n ∈ affine i := by
  show lineFun h n ∈ affine i
  by_cases h1 : n.1 2 = 1
  · rw [lineFun_eq h (by rw [h1]; norm_num), mk_mem_affine]
    have h' := n.2
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one,
      Fin.sum_univ_three] at h'
    simp only [Real.norm_eq_abs, sq_abs] at h'
    have h0 : n.1 0 = 0 := by nlinarith
    have h2 : n.1 1 = 0 := by nlinarith
    simp [hP, hQ, h0, h2, h1, Complex.ext_iff]
  · have hn' : n = planeParam (planeProj n.1) := Subtype.ext (planeVec_planeProj h1).symm
    rw [hn', lineFun_planeParam, mk_mem_affine]
    intro e
    simp [hP, hQ, Complex.ext_iff] at e
    refine hn (hn'.trans (congrArg planeParam ?_))
    ext j
    fin_cases j <;> simp <;> linarith [e.1, e.2]

/-- The triangle `(0, 0), (1, 0), (1, 1)` read through a line. -/
theorem value_line_triangle {o : Manifold.Orientation (𝓡 2) S2} {μ : singularChain S2 2}
    (hμ : Manifold.IsFundamentalCycle o μ)
    (ho : ∀ c, (Manifold.Orientation.euclidean 2).PreservesAt o planeParam c)
    {P Q : Fin 3 → ℂ} (h : IsLinePair P Q) {i : Fin 3}
    {a : singularCochain ProjectivePlane ℝ 2}
    (ha : singularCoboundary ℝ ProjectivePlane ℝ 2 a = 0) (hav : IsVanishingOn a (affine i))
    (haμ : Finsupp.linearCombination ℤ a (singularChainPush 2 (line h) μ) = 1)
    (hP : P i = 1) {c : R2} (hQ : Q i = -⟨c 0, c 1⟩) (hc : 0 < c 1) (hc' : c 1 < c 0)
    (hc'' : c 0 < 1) :
    a (SingularSimplex.affineSimplex ((line h).comp planeParam)
      ![!₂[0, 0], !₂[1, 0], !₂[1, 1]]) = 1 := by
  obtain ⟨L, hL⟩ := exists_hasFDerivAt_planeParam c
  obtain ⟨t, ht, ht'⟩ := exists_pos_affine_triangle_eq hc hc' hc''
  have hdet : 0 < (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
      ![(![!₂[0, 0], !₂[1, 0], !₂[1, 1]] : Fin 3 → R2) 1 -
          (![!₂[0, 0], !₂[1, 0], !₂[1, 1]] : Fin 3 → R2) 0,
        (![!₂[0, 0], !₂[1, 0], !₂[1, 1]] : Fin 3 → R2) 2 -
          (![!₂[0, 0], !₂[1, 0], !₂[1, 1]] : Fin 3 → R2) 0] := by
    rw [Basis.det_apply, Matrix.det_fin_two]
    simp [Basis.toMatrix_apply]
  have hρ : singularCoboundary ℝ S2 ℝ 2 (singularCochainMap ℝ ℝ 2 (line h) a) = 0 := by
    rw [← singularCochainMap_singularCoboundary, ha, map_zero]
  have hρμ : Finsupp.linearCombination ℤ (singularCochainMap ℝ ℝ 2 (line h) a) μ = 1 := by
    rw [linearCombination_singularCochainMap_eq]
    exact haμ
  have hρx : IsVanishingOn (singularCochainMap ℝ ℝ 2 (line h) a) {planeParam c}ᶜ :=
    (hav.singularCochainMap ℝ (line h)).mono fun n hn => line_mem_affine h hP hQ hn
  have hT := Manifold.apply_affineSimplex_eq_one hμ hρ hρx hρμ planeParam rfl
    (fun u hu => by
      have := congrArg (fun n : S2 => planeProj n.1) hu
      simpa [planeParam, planeProj_planeVec] using this) L hL (ho c) _ hdet t ht ht'
  rw [singularCochainMap_apply] at hT
  have e : (TopCat.toSSet.map (TopCat.ofHom (line h))).app (op ⦋2⦌)
      (SingularSimplex.affineSimplex planeParam ![!₂[0, 0], !₂[1, 0], !₂[1, 1]]) =
      SingularSimplex.affineSimplex ((line h).comp planeParam)
        ![!₂[0, 0], !₂[1, 0], !₂[1, 1]] :=
    SingularSimplex.ext_toMap fun s => rfl
  rwa [e] at hT

/-- The cup product of the two cocycles on the cube is the product of their values on two triangles, one. -/
theorem linearCombination_cochainCup_boxMap {o : Manifold.Orientation (𝓡 2) S2}
    {μ : singularChain S2 2} (hμ : Manifold.IsFundamentalCycle o μ)
    (ho : ∀ c, (Manifold.Orientation.euclidean 2).PreservesAt o planeParam c)
    {a b : singularCochain ProjectivePlane ℝ 2}
    (ha : singularCoboundary ℝ ProjectivePlane ℝ 2 a = 0)
    (hb : singularCoboundary ℝ ProjectivePlane ℝ 2 b = 0)
    (hav : IsVanishingOn a (affine 0)) (hbv : IsVanishingOn b (affine 1))
    (haμ : Finsupp.linearCombination ℤ a (singularChainPush 2 (line isLinePair_front) μ) = 1)
    (hbμ : Finsupp.linearCombination ℤ b (singularChainPush 2 (line isLinePair_back) μ) = 1) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 a b) (boxChain boxMap) = 1 := by
  have hfront : ∀ π : Equiv.Perm (Fin 4), ¬(π.symm 0 = 0 ∧ π.symm 1 = 1) →
      a (SingularSimplex.affineSimplex boxMap ![cubeVertex π 0, cubeVertex π 1, cubeVertex π 2]) =
        0 := by
    intro π hπ
    refine hav _ fun s => ?_
    rw [SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap]
    by_contra hs
    obtain ⟨h0, h1⟩ := boxMap_notMem_affine_zero hs
    exact hπ (symm_eq_of_affine_cubeVertex_front π (by norm_num) (by norm_num) h0 h1)
  have hback : ∀ π : Equiv.Perm (Fin 4), ¬(π.symm 2 = 2 ∧ π.symm 3 = 3) →
      b (SingularSimplex.affineSimplex boxMap ![cubeVertex π 2, cubeVertex π 3, cubeVertex π 4]) =
        0 := by
    intro π hπ
    refine hbv _ fun s => ?_
    rw [SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap]
    by_contra hs
    obtain ⟨h0, h1⟩ := boxMap_notMem_affine_one hs
    exact hπ (symm_eq_of_affine_cubeVertex_back π (by norm_num) (by norm_num) h0 h1)
  have hf : SingularSimplex.affineSimplex boxMap
      ![cubeVertex (1 : Equiv.Perm (Fin 4)) 0, cubeVertex 1 1, cubeVertex 1 2] =
      SingularSimplex.affineSimplex ((line isLinePair_front).comp planeParam)
        ![!₂[0, 0], !₂[1, 0], !₂[1, 1]] := by
    refine SingularSimplex.ext_toMap fun s => ?_
    rw [SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap, SingularSimplex.affineSimplex,
      SingularSimplex.toMap_ofMap]
    change boxMap _ = lineFun isLinePair_front (planeParam _)
    obtain ⟨hne, hq⟩ := boxMap_apply (SingularSimplex.affine
      ![cubeVertex (1 : Equiv.Perm (Fin 4)) 0, cubeVertex 1 1, cubeVertex 1 2] s)
    rw [hq, lineFun_planeParam]
    refine congrArg mk (Subtype.ext (funext fun k => ?_))
    have hs : s 0 + s 1 + s 2 = 1 := by
      have := s.2.2
      rwa [Fin.sum_univ_three] at this
    have h1 : ∀ x : Fin 4, (1 : Equiv.Perm (Fin 4)).symm x = x := fun _ => rfl
    fin_cases k <;> simp [h1, Manifold.FlatTorus.affine_apply_coord, Fin.sum_univ_three,
      Manifold.FlatTorus.cubeVertex_apply, boxFst, boxSnd, Complex.ext_iff, sub_eq_add_neg]
  have hbk : SingularSimplex.affineSimplex boxMap
      ![cubeVertex (1 : Equiv.Perm (Fin 4)) 2, cubeVertex 1 3, cubeVertex 1 4] =
      SingularSimplex.affineSimplex ((line isLinePair_back).comp planeParam)
        ![!₂[0, 0], !₂[1, 0], !₂[1, 1]] := by
    refine SingularSimplex.ext_toMap fun s => ?_
    rw [SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap, SingularSimplex.affineSimplex,
      SingularSimplex.toMap_ofMap]
    change boxMap _ = lineFun isLinePair_back (planeParam _)
    obtain ⟨hne, hq⟩ := boxMap_apply (SingularSimplex.affine
      ![cubeVertex (1 : Equiv.Perm (Fin 4)) 2, cubeVertex 1 3, cubeVertex 1 4] s)
    rw [hq, lineFun_planeParam]
    refine congrArg mk (Subtype.ext (funext fun k => ?_))
    have hs : s 0 + s 1 + s 2 = 1 := by
      have := s.2.2
      rwa [Fin.sum_univ_three] at this
    have h1 : ∀ x : Fin 4, (1 : Equiv.Perm (Fin 4)).symm x = x := fun _ => rfl
    fin_cases k <;> simp [h1, Manifold.FlatTorus.affine_apply_coord, Fin.sum_univ_three,
      Manifold.FlatTorus.cubeVertex_apply, boxFst, boxSnd, Complex.ext_iff, sub_eq_add_neg]
    exact hs
  have hA := value_line_triangle hμ ho isLinePair_front ha hav haμ (by simp)
    (c := !₂[4 / 5, 3 / 5]) (by simp [boxFst]) (by norm_num) (by norm_num) (by norm_num)
  have hB := value_line_triangle hμ ho isLinePair_back hb hbv hbμ (by simp)
    (c := !₂[2 / 5, 1 / 5]) (by simp [boxSnd]) (by norm_num) (by norm_num) (by norm_num)
  rw [linearCombination_boxChain, Finset.sum_eq_single (1 : Equiv.Perm (Fin 4))]
  · rw [Manifold.FlatTorus.cochainCup_two_two_affineSimplex, hf, hbk, hA, hB]
    simp
  · intro π _ hπ
    rw [Manifold.FlatTorus.cochainCup_two_two_affineSimplex]
    by_cases h1 : π.symm 0 = 0 ∧ π.symm 1 = 1
    · rw [hback π fun h2 => hπ (Equiv.ext fun x => ?_), mul_zero, smul_zero]
      have e : ∀ y : Fin 4, π.symm y = y → π y = y := fun y hy =>
        ((Equiv.symm_apply_eq π).1 hy).symm
      fin_cases x
      exacts [e 0 h1.1, e 1 h1.2, e 2 h2.1, e 3 h2.2]
    · rw [hfront π h1, zero_mul, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The preferred chart at `[0 : 0 : 1]` is the chart `2`. -/
theorem index_origin : index origin = 2 := by
  have h : origin ∈ affine (index origin) := (exists_mem_affine origin).choose_spec
  revert h
  generalize index origin = i
  intro h
  have h' : vec 2 (toR4.symm 0) i ≠ 0 := mk_mem_affine.1 h
  fin_cases i
  · exact absurd (by simp [vec_two_zero]) h'
  · exact absurd (by simp [vec_two_one]) h'
  · rfl

/-- Near `[0 : 0 : 1]` a fundamental cycle of the complex orientation is the cube. -/
theorem homologousRel_fundamentalCycle_boxChain
    {z : singularChain ProjectivePlane 4}
    (hz : Manifold.IsFundamentalCycle orientation (n := 4) z) :
    HomologousRel {origin}ᶜ z (boxChain boxMap) := by
  refine HomologousRel.trans ?_
    (homologousRel_boxChain boxMap fun q hq => eq_cubeCentre_of_boxMap_eq_origin hq).symm
  have hfin : finrank ℝ R4 = 4 := finrank_euclideanSpace_fin
  have hint : (𝓡 4).IsInteriorPoint origin := BoundarylessManifold.isInteriorPoint
  have hL : HasFDerivAt (fun q => extChartAt (𝓡 4) origin (boxMap q))
      ((ContinuousLinearEquiv.refl ℝ R4 : R4 ≃L[ℝ] R4) : R4 →L[ℝ] R4) (cubeCentre 4) := by
    have e : (fun q => extChartAt (𝓡 4) origin (boxMap q)) = fun q => q - cubeCentre 4 := by
      funext q
      show chartFun (index origin) (chartInv 2 (q - cubeCentre 4)) = _
      rw [index_origin, chartFun_chartInv]
    rw [e]
    exact (hasFDerivAt_id _).sub_const _
  obtain ⟨B, hB1, hB2⟩ := Manifold.FlatTorus.exists_basis_cubeVertex (d := 4) one_pos
  have hloc := Manifold.isLocalCycleAt_single_affineSimplexOn_of_eq (o := orientation) hfin
    (g := boxMap) (D := Set.univ) boxMap.continuous.continuousOn Filter.univ_mem
    boxMap_cubeCentre hint (fun q _ h => eq_cubeCentre_of_boxMap_eq_origin h)
    (ContinuousLinearEquiv.refl ℝ R4) hL (cubeVertex 1) (fun _ => Set.mem_univ _)
    stdSimplex.barycenter (fun k => lt_of_lt_of_eq (by positivity)
      (stdSimplex.barycenter_apply (𝕜 := ℝ) (X := Fin (4 + 1)) k).symm)
    Manifold.FlatTorus.affine_cubeVertex_one_barycenter
    (B : Basis _ ℝ (TangentSpace (𝓡 4) origin))
    (fun i k hk => by
      have h := hB1 i k hk
      rw [one_smul] at h
      exact h)
    1 (Or.inl ⟨hB2.trans (orientation_toFun origin).symm, rfl⟩)
  exact Manifold.IsLocalCycleAt.homologousRel hfin hint (hz.2.2 origin hint) hloc

/-- **The signature of the complex projective plane is `1`.** -/
theorem isSignature_orientation : Manifold.IsSignature 1 orientation 1 := by
  have hfin : finrank ℝ R4 = 2 * 1 + 2 * 1 := finrank_euclideanSpace_fin
  obtain ⟨z, hz⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace orientation hfin
  obtain ⟨o, ho⟩ := exists_preservesAt_planeParam
  obtain ⟨μ, hμ⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace o (n := 2)
    finrank_euclideanSpace_fin
  obtain ⟨a, ha, hav, haμ⟩ := exists_cocycle_isVanishingOn_affine hμ 0
  obtain ⟨b, hb, hbv, hbμ⟩ := exists_cocycle_isVanishingOn_affine hμ 1
  have hval : ∀ {φ : singularCochain ProjectivePlane ℝ 2} {c c' : singularChain ProjectivePlane 2}
      {w : singularChain ProjectivePlane 3}, singularCoboundary ℝ ProjectivePlane ℝ 2 φ = 0 →
      singularChainBoundary ProjectivePlane 3 w = c - c' →
      Finsupp.linearCombination ℤ φ c = Finsupp.linearCombination ℤ φ c' := by
    intro φ c c' w hφ hw
    have h1 : Finsupp.linearCombination ℤ φ (singularChainBoundary ProjectivePlane 3 w) = 0 := by
      rw [← linearCombination_singularCoboundary_eq (R := ℝ), hφ, Finsupp.linearCombination_zero,
        LinearMap.zero_apply]
    rwa [hw, map_sub, sub_eq_zero] at h1
  obtain ⟨w₁, hw₁⟩ := exists_boundary_eq_front hμ.boundary_eq_zero
  obtain ⟨w₂, hw₂⟩ := exists_boundary_eq_back hμ.boundary_eq_zero
  have haf := (hval ha hw₁).trans haμ
  have hbb := (hval hb hw₂).trans ((hval hb hw₁).trans hbμ)
  obtain ⟨η, hη⟩ := exists_coboundary_eq_sub hμ ha hb (haμ.trans hbμ.symm)
  have hz4 : Manifold.IsFundamentalCycle orientation (n := 4) z := hz
  have hzc : singularChainBoundary ProjectivePlane 4 z = 0 := hz4.boundary_eq_zero
  have hbox := singularChainBoundary_boxChain_mem boxMap (A := affine 0) (B := affine 1)
    (fun q hq => by
      by_contra h
      obtain ⟨h0, h1⟩ := boxMap_notMem_affine_zero h
      rw [h0, h1] at hq
      norm_num at hq)
    (fun q hq => by
      by_contra h
      obtain ⟨h0, h1⟩ := boxMap_notMem_affine_one h
      rw [h0, h1] at hq
      norm_num at hq)
  have hab : Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 a b) z = 1 := by
    rw [(linearCombination_cochainCup_eq_of_homologousRel (isOpen_affine 0) (isOpen_affine 1)
      compl_origin_subset ha hb hav hbv (by rw [hzc]; exact Submodule.zero_mem _) hbox
      (homologousRel_fundamentalCycle_boxChain hz4)).1]
    exact linearCombination_cochainCup_boxMap hμ ho ha hb hav hbv haf hbb
  have haa : Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 a a) z = 1 := by
    have e : cochainCup (LinearMap.mul ℝ ℝ) 2 2 a a =
        cochainCup (LinearMap.mul ℝ ℝ) 2 2 a b +
          cochainCup (LinearMap.mul ℝ ℝ) 2 2 a (singularCoboundary ℝ ProjectivePlane ℝ 1 η) := by
      rw [← map_add, hη, add_sub_cancel]
    have h0 : Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℝ ℝ) 2 2 4 a
        (singularCoboundary ℝ ProjectivePlane ℝ 1 η)) z = 0 :=
      linearCombination_cochainCupAux_coboundary_right_of_cycle (by omega) hzc η ha
    rw [e, linearCombination_add_cochain, hab]
    exact add_eq_left.2 h0
  have hS : (𝓡 4).boundary ProjectivePlane = ∅ := ModelWithCorners.Boundaryless.boundary_eq_empty
  obtain ⟨Q, hQ⟩ := Manifold.IntersectionForm.exists_quadraticForm_of_boundary_mem
    (X := ProjectivePlane) (S := (𝓡 4).boundary ProjectivePlane) (m := 2 * 1) (z := z) hz.2.1
  have hmem : a ∈ relativeCocycles ℝ ProjectivePlane ℝ ((𝓡 4).boundary ProjectivePlane) 2 := by
    refine Submodule.mem_inf.2 ⟨mem_relativeCochains_iff_isVanishingOn.2 ?_,
      mem_singularCocycles_iff.2 ha⟩
    rw [hS]
    exact isVanishingOn_empty a
  have hgc : singularChainBoundary ProjectivePlane 2
      (singularChainPush 2 (line isLinePair_infinity) μ) = 0 := by
    rw [singularChainBoundary_singularChainPush, hμ.boundary_eq_zero, map_zero]
  have hQ' : ∀ φ : relativeCocycles ℝ ProjectivePlane ℝ ((𝓡 4).boundary ProjectivePlane) 2,
      (-Q) (Submodule.Quotient.mk φ) = Finsupp.linearCombination ℤ
        (cochainCup (LinearMap.mul ℝ ℝ) 2 2 φ.1 φ.1) (-z) := fun φ => by
    rw [map_neg]
    exact congrArg Neg.neg (hQ φ)
  have hsig := sigPos_sub_sigNeg_eq_neg_one (m := 2) (z := -z) (-Q) hQ' _ hgc
    (fun c hc => by
      have hc0 : singularChainBoundary ProjectivePlane 2 c = 0 := by
        obtain ⟨v, hv⟩ : singularChainBoundary ProjectivePlane 2 c ∈
            singularChainsIn ProjectivePlane ∅ 1 := by rw [← hS]; exact hc
        have hs := isEmpty_singularSimplex (X := ↥(∅ : Set ProjectivePlane)) 1
        have hv0 : v = 0 := Finsupp.ext fun σ => (hs.false σ).elim
        rw [← hv, hv0, map_zero]
      obtain ⟨n, k, w, hn, hw⟩ := exists_boundary_eq_zsmul_line hμ hc0
      exact ⟨n, k, hn, -w, 0, Submodule.zero_mem _, by rw [map_neg, hw]; abel⟩)
    ⟨a, hmem⟩ (by
      show Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 a a) (-z) < 0
      rw [map_neg, haa]
      norm_num)
  refine Manifold.isSignature_iff_exists_sigPos_sub_sigNeg.2 ⟨z, Q, hz, hQ, ?_⟩
  rw [sigPos_neg, sigNeg_neg] at hsig
  linarith

end ProjectivePlane

end Kirby
