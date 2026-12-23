/-
The two-cycles of the complex projective plane.
-/
import Canon.Lemmas.AlgebraicTopology.LocalDetectionConvex
import Canon.Lemmas.AlgebraicTopology.LocalDetectionExcision
import Canon.Lemmas.Duality.CupPairing
import Canon.Lemmas.Duality.UniversalCoefficient
import Canon.Lemmas.Kirby.ProjectiveLine

/-!
# The second homology of the projective plane

The plane without `[0 : 0 : 1]` retracts onto the line at infinity by deformation, and no cycle
of degree two or three sees a point of a 4-manifold.  So the line generates the `2`-cycles
rationally and is not a torsion class; hence for every coordinate line there is a cocycle with
value one on the line that vanishes off the coordinate line, and it is unique up to a coboundary.

## Main results

* `Kirby.ProjectivePlane.exists_boundary_eq_zsmul_line`,
  `Kirby.ProjectivePlane.zsmul_line_ne_boundary`.
* `Kirby.ProjectivePlane.exists_cocycle_isVanishingOn_affine`,
  `Kirby.ProjectivePlane.exists_coboundary_eq_sub`.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open CategoryTheory Simplicial Opposite Set Function Module AlgebraicTopology

noncomputable section

namespace Kirby

namespace ProjectivePlane

/-- Euclidean three-space. -/
private abbrev R3 := EuclideanSpace ℝ (Fin 3)
/-- Euclidean four-space. -/
private abbrev R4 := EuclideanSpace ℝ (Fin 4)
/-- The two-sphere. -/
private abbrev S2 := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-! ### Homology -/

/-- A chain of degree `j + 2`, with `j + 1` other than the dimension of the sphere, whose boundary misses a point of Euclidean space, is homologous to zero relative to the complement of the point. -/
theorem homologousRel_compl_singleton_euclidean {d j : ℕ} (hj : j + 1 ≠ d)
    (z : singularChain (EuclideanSpace ℝ (Fin (d + 1))) (j + 2))
    (x : EuclideanSpace ℝ (Fin (d + 1)))
    (hz : singularChainBoundary (EuclideanSpace ℝ (Fin (d + 1))) (j + 2) z ∈
      singularChainsIn (EuclideanSpace ℝ (Fin (d + 1))) {x}ᶜ (j + 1)) :
    HomologousRel {x}ᶜ z 0 := by
  obtain ⟨v, hv⟩ := hz
  let ι : C(↥({x}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))), EuclideanSpace ℝ (Fin (d + 1))) :=
    (ContinuousMap.id _).restrict {x}ᶜ
  have hinj : Function.Injective ι := fun y y' h => Subtype.ext h
  change singularChainPush (j + 1) ι v = singularChainBoundary _ (j + 2) z at hv
  have hcyc : singularChainBoundary _ (j + 1) v = 0 := by
    apply singularChainPush_injective j hinj
    have h1 := singularChainBoundary_singularChainPush (j + 1) ι v
    rw [hv] at h1
    rw [map_zero]
    exact h1.symm.trans (singularChainBoundary_singularChainBoundary j z)
  obtain ⟨b, hb⟩ := exists_boundary_eq_of_subsingleton_homology j
    (subsingleton_singularHomology_compl_singleton (k := j + 1) (by omega) hj x) hcyc
  have hez : singularChainBoundary _ (j + 2) (z - singularChainPush (j + 2) ι b) = 0 := by
    rw [map_sub, singularChainBoundary_singularChainPush, ← hv]
    exact sub_eq_zero.2 (congrArg (singularChainPush (j + 1) ι) hb.symm)
  have : ContractibleSpace (EuclideanSpace ℝ (Fin (d + 1))) :=
    RealTopologicalVectorSpace.contractibleSpace
  obtain ⟨w, hw⟩ := exists_boundary_eq_of_subsingleton_homology (j + 1)
    (subsingleton_singularHomology_of_contractibleSpace (ModuleCat.of ℤ (ULift.{0} ℤ))
      (n := j + 2) (by omega) (EuclideanSpace ℝ (Fin (d + 1)))) hez
  exact ⟨-w, -singularChainPush (j + 2) ι b, Submodule.neg_mem _ ⟨b, rfl⟩,
    by rw [map_neg, hw]; abel⟩

/-- The point `[0 : 0 : 1]`. -/
def origin : ProjectivePlane :=
  chartInv 2 0

/-- The affine parametrisations are open embeddings. -/
theorem isOpenEmbedding_chartInv (i : Fin 3) : Topology.IsOpenEmbedding (chartInv i) :=
  (chart i).symm.isOpenEmbedding rfl

/-- A chain of degree two or three whose boundary misses `[0 : 0 : 1]` is homologous to zero relative to the complement of that point. -/
theorem homologousRel_compl_origin {j : ℕ} (hj : j ≤ 1) (z : singularChain ProjectivePlane (j + 2))
    (hz : singularChainBoundary ProjectivePlane (j + 2) z ∈
      singularChainsIn ProjectivePlane {origin}ᶜ (j + 1)) :
    HomologousRel {origin}ᶜ z 0 := by
  let f : C(R4, ProjectivePlane) := ⟨chartInv 2, continuous_chartInv 2⟩
  have hf : Topology.IsOpenEmbedding f := isOpenEmbedding_chartInv 2
  have himg : f '' {0} = {origin} := Set.image_singleton
  obtain ⟨c, hc, hzc⟩ := exists_homologousRel_singularChainPush hf (K := {0})
    (himg ▸ isClosed_singleton) z (himg ▸ hz)
  have h1 := HomologousRel.singularChainPush_compl hf.injective
    (homologousRel_compl_singleton_euclidean (d := 3) (j := j) (by omega) c 0 hc)
  rw [map_zero] at h1
  rw [← himg]
  exact hzc.trans h1

/-- The first affine coordinate in the chart `2`. -/
theorem vec_two_zero (q : ℂ × ℂ) : vec 2 q 0 = q.1 :=
  vec_succAbove 2 q 0

/-- The second affine coordinate in the chart `2`. -/
theorem vec_two_one (q : ℂ × ℂ) : vec 2 q 1 = q.2 :=
  vec_succAbove 2 q 1

/-- A point is not `[0 : 0 : 1]` when one of its first two coordinates is not zero. -/
theorem mem_compl_origin {v : { v : Fin 3 → ℂ // v ≠ 0 }} :
    mk v ≠ origin ↔ v.1 0 ≠ 0 ∨ v.1 1 ≠ 0 := by
  constructor
  · intro h
    by_contra! h'
    refine h ?_
    rw [origin, chartInv]
    refine mk_eq_mk_iff.2 ⟨v.1 2, funext fun k => ?_⟩
    fin_cases k <;> simp [vec_two_zero, vec_two_one, vec_self, h'.1, h'.2]
  · intro h e
    obtain ⟨a, ha⟩ := mk_eq_mk_iff.1 e
    rcases h with h | h <;> refine h ?_
    · simpa [vec_two_zero] using (congrFun ha 0).symm
    · simpa [vec_two_one] using (congrFun ha 1).symm

/-- The complement of `[0 : 0 : 1]` is covered by the first two affine charts. -/
theorem compl_origin_subset : ({origin}ᶜ : Set ProjectivePlane) ⊆ affine 0 ∪ affine 1 := by
  intro p hp
  obtain ⟨v, rfl⟩ := surjective_mk p
  exact (mem_compl_origin.1 hp).imp mk_mem_affine.2 mk_mem_affine.2

/-- The map of the plane without the origin to the sphere: `[x : y : z] ↦ [x : y]`. -/
def projVec (p : ProjectivePlane) : R3 :=
  !₂[2 * (pairing p (0, 1)).re / ((pairing p (0, 0)).re + (pairing p (1, 1)).re),
    2 * (pairing p (0, 1)).im / ((pairing p (0, 0)).re + (pairing p (1, 1)).re),
    ((pairing p (0, 0)).re - (pairing p (1, 1)).re) /
      ((pairing p (0, 0)).re + (pairing p (1, 1)).re)]

/-- The normalised products in homogeneous coordinates. -/
theorem pairing_mk (v : { v : Fin 3 → ℂ // v ≠ 0 }) (i j : Fin 3) :
    pairing (mk v) (i, j) = v.1 i * conj (v.1 j) /
      ((∑ l, Complex.normSq (v.1 l) : ℝ) : ℂ) := by
  show v.1 i * conj (v.1 j) / ∑ l, v.1 l * conj (v.1 l) = _
  simp [Complex.mul_conj]

/-- The projection in homogeneous coordinates. -/
theorem projVec_mk (v : { v : Fin 3 → ℂ // v ≠ 0 }) :
    projVec (mk v) =
      !₂[2 * (v.1 0 * conj (v.1 1)).re / (Complex.normSq (v.1 0) + Complex.normSq (v.1 1)),
        2 * (v.1 0 * conj (v.1 1)).im / (Complex.normSq (v.1 0) + Complex.normSq (v.1 1)),
        (Complex.normSq (v.1 0) - Complex.normSq (v.1 1)) /
          (Complex.normSq (v.1 0) + Complex.normSq (v.1 1))] := by
  have hs : (∑ l, Complex.normSq (v.1 l)) ≠ 0 := fun h => v.2 (funext fun l =>
    Complex.normSq_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg
      fun l _ => Complex.normSq_nonneg _).1 h l (Finset.mem_univ l)))
  ext i
  simp only [projVec, pairing_mk, Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.mul_conj,
    Complex.ofReal_re]
  fin_cases i <;> simp <;> field_simp

/-- The normalised products are continuous. -/
theorem continuous_pairing : Continuous pairing := by
  refine continuous_coinduced_dom.2 (continuous_pi fun k => ?_)
  have hc : ∀ j, Continuous fun v : { v : Fin 3 → ℂ // v ≠ 0 } => v.1 j := fun j =>
    (continuous_apply j).comp continuous_subtype_val
  exact ((hc k.1).mul (Complex.continuous_conj.comp (hc k.2))).div
    (continuous_finsetSum _ fun l _ => (hc l).mul (Complex.continuous_conj.comp (hc l)))
    fun v => sum_mul_conj_ne_zero v

/-- Away from `[0 : 0 : 1]` the first two coordinates are not both zero. -/
theorem normSq_add_pos {v : { v : Fin 3 → ℂ // v ≠ 0 }} (hp : mk v ≠ origin) :
    0 < Complex.normSq (v.1 0) + Complex.normSq (v.1 1) := by
  rcases mem_compl_origin.1 hp with h | h
  · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.2 h) (Complex.normSq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (Complex.normSq_pos.2 h)

/-- The identity behind the Hopf map. -/
theorem sq_div_add_sq_div_add_sq_div {A B p q : ℝ} (h : p ^ 2 + q ^ 2 = A * B)
    (hN : A + B ≠ 0) :
    (2 * p / (A + B)) ^ 2 + (2 * q / (A + B)) ^ 2 + ((A - B) / (A + B)) ^ 2 = 1 := by
  field_simp
  linear_combination 4 * h

/-- The projection takes its values on the sphere. -/
theorem projVec_mem (p : ↥({origin}ᶜ : Set ProjectivePlane)) :
    projVec p.1 ∈ Metric.sphere (0 : R3) 1 := by
  obtain ⟨p, hp⟩ := p
  obtain ⟨v, rfl⟩ := surjective_mk p
  rw [projVec_mk, mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one,
    Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  exact sq_div_add_sq_div_add_sq_div (by
    rw [← Complex.normSq_conj (v.1 1), ← Complex.normSq_mul, Complex.normSq_apply]
    ring) (normSq_add_pos hp).ne'

/-- The projection is continuous. -/
theorem continuous_projVec :
    Continuous fun p : ↥({origin}ᶜ : Set ProjectivePlane) => projVec p.1 := by
  have hne : ∀ p : ↥({origin}ᶜ : Set ProjectivePlane),
      (pairing p.1 (0, 0)).re + (pairing p.1 (1, 1)).re ≠ 0 := by
    rintro ⟨p, hp⟩
    obtain ⟨v, rfl⟩ := surjective_mk p
    simp only [pairing_mk, Complex.div_ofReal_re, Complex.mul_conj, Complex.ofReal_re, ← add_div]
    exact div_ne_zero (normSq_add_pos hp).ne' fun h => v.2 (funext fun l =>
      Complex.normSq_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg
        fun l _ => Complex.normSq_nonneg _).1 h l (Finset.mem_univ l)))
  have hc : ∀ k, Continuous fun p : ↥({origin}ᶜ : Set ProjectivePlane) => pairing p.1 k :=
    fun k => (continuous_apply k).comp (continuous_pairing.comp continuous_subtype_val)
  have hd := ((Complex.continuous_re.comp (hc (0, 0))).add
    (Complex.continuous_re.comp (hc (1, 1))))
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp
  · exact (continuous_const.mul (Complex.continuous_re.comp (hc (0, 1)))).div hd hne
  · exact (continuous_const.mul (Complex.continuous_im.comp (hc (0, 1)))).div hd hne
  · exact ((Complex.continuous_re.comp (hc (0, 0))).sub
      (Complex.continuous_re.comp (hc (1, 1)))).div hd hne

/-- The projection away from the origin, to the sphere. -/
def sphereProj : C(↥({origin}ᶜ : Set ProjectivePlane), S2) :=
  ⟨fun p => ⟨projVec p.1, projVec_mem p⟩, continuous_projVec.subtype_mk _⟩

/-- The line at infinity. -/
theorem isLinePair_infinity : IsLinePair ![1, 0, 0] ![0, 1, 0] := fun u v h =>
  ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩

/-- The line at infinity misses `[0 : 0 : 1]`. -/
theorem line_infinity_ne_origin (n : S2) : line isLinePair_infinity n ≠ origin := by
  show lineFun isLinePair_infinity n ≠ origin
  rw [lineFun]
  split_ifs with hn
  · exact mem_compl_origin.2 (Or.inl (by simp [hn]))
  · exact mem_compl_origin.2 (Or.inr (by simpa using line_coords_ne_zero hn))

/-- The line at infinity in the complement of the origin. -/
def infinityLine : C(S2, ↥({origin}ᶜ : Set ProjectivePlane)) :=
  ⟨fun n => ⟨line isLinePair_infinity n, line_infinity_ne_origin n⟩,
    (line isLinePair_infinity).continuous.subtype_mk _⟩

/-- The line at infinity is a section of the projection. -/
theorem sphereProj_infinityLine : sphereProj.comp infinityLine = ContinuousMap.id S2 := by
  refine ContinuousMap.ext fun n => Subtype.ext ?_
  show projVec (lineFun isLinePair_infinity n) = n.1
  have h := n.2
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  rw [lineFun]
  split_ifs with hn
  · have h0 : n.1 0 = 0 := by nlinarith
    have h1 : n.1 1 = 0 := by nlinarith
    rw [projVec_mk]
    ext i
    fin_cases i <;> simp [hn, h0, h1, Complex.normSq_apply]
  · have hne : 1 - n.1 2 ≠ 0 := sub_ne_zero.2 (Ne.symm hn)
    have e : n.1 0 * n.1 0 + n.1 1 * n.1 1 + (1 - n.1 2) * (1 - n.1 2) = 2 * (1 - n.1 2) := by
      linear_combination h
    have e' : n.1 0 * n.1 0 + n.1 1 * n.1 1 - (1 - n.1 2) * (1 - n.1 2) =
        2 * (1 - n.1 2) * n.1 2 := by linear_combination h
    rw [projVec_mk]
    ext i
    fin_cases i <;> simp [Complex.normSq_apply, e, e'] <;> field_simp

/-- The complement of `[0 : 0 : 1]` retracts by deformation onto the line at infinity. -/
theorem homotopic_infinityLine_sphereProj :
    (infinityLine.comp sphereProj).Homotopic (ContinuousMap.id _) := by
  classical
  let G : Fin 3 → unitInterval × ↥({origin}ᶜ : Set ProjectivePlane) → Fin 3 → ℂ := fun j tp =>
    ![coord j 0 tp.2.1, coord j 1 tp.2.1, ((tp.1 : ℝ) : ℂ) * coord j 2 tp.2.1]
  have hG0 : ∀ tp : unitInterval × ↥({origin}ᶜ : Set ProjectivePlane),
      tp.2.1 ∈ affine 0 → G 0 tp ≠ 0 := fun tp h e => h (by simpa [G] using congrFun e 0)
  have hG1 : ∀ tp : unitInterval × ↥({origin}ᶜ : Set ProjectivePlane),
      tp.2.1 ∈ affine 1 → G 1 tp ≠ 0 := fun tp h e => h (by simpa [G] using congrFun e 1)
  let F : unitInterval × ↥({origin}ᶜ : Set ProjectivePlane) → ProjectivePlane := fun tp =>
    if h : tp.2.1 ∈ affine 0 then mk ⟨G 0 tp, hG0 tp h⟩
    else mk ⟨G 1 tp, hG1 tp ((compl_origin_subset tp.2.2).resolve_left h)⟩
  have hFmk : ∀ t v (hv : mk v ≠ origin), ∃ hne,
      F (t, ⟨mk v, hv⟩) = mk ⟨![v.1 0, v.1 1, ((t : ℝ) : ℂ) * v.1 2], hne⟩ := by
    intro t v hv
    refine ⟨fun e => ?_, ?_⟩
    · rcases mem_compl_origin.1 hv with h | h
      · exact h (by simpa using congrFun e 0)
      · exact h (by simpa using congrFun e 1)
    simp only [F]
    split_ifs with h <;> refine mk_eq_mk_iff.2 ?_
    · refine ⟨(v.1 0)⁻¹, funext fun k => ?_⟩
      fin_cases k <;> simp [G, coord_mk] <;> ring
    · refine ⟨(v.1 1)⁻¹, funext fun k => ?_⟩
      fin_cases k <;> simp [G, coord_mk] <;> ring
  have hFne : ∀ tp, F tp ≠ origin := by
    rintro ⟨t, ⟨p, hp⟩⟩
    obtain ⟨v, rfl⟩ := surjective_mk p
    obtain ⟨hne, h⟩ := hFmk t v hp
    rw [h]
    exact mem_compl_origin.2 (by simpa using mem_compl_origin.1 hp)
  have hFc : Continuous F := by
    have hs : ∀ j : Fin 3, IsOpen
        (({tp | tp.2.1 ∈ affine j}) : Set (unitInterval × ↥({origin}ᶜ : Set ProjectivePlane))) := fun j =>
      (isOpen_affine j).preimage (continuous_subtype_val.comp continuous_snd)
    have hGc : ∀ j, ContinuousOn (G j)
        (({tp | tp.2.1 ∈ affine j}) : Set (unitInterval × ↥({origin}ᶜ : Set ProjectivePlane))) := by
      intro j
      have hk : ∀ k, ContinuousOn
          (fun tp : unitInterval × ↥({origin}ᶜ : Set ProjectivePlane) => coord j k tp.2.1)
          {tp | tp.2.1 ∈ affine j} := fun k =>
        (continuousOn_coord j k).comp
          (continuous_subtype_val.comp continuous_snd).continuousOn fun _ h => h
      refine continuousOn_pi.2 fun k => ?_
      fin_cases k <;> simp [G]
      · exact hk 0
      · exact hk 1
      · exact (Complex.continuous_ofReal.comp
          (continuous_subtype_val.comp continuous_fst)).continuousOn.mul (hk 2)
    refine continuous_iff_continuousAt.2 fun tp => ?_
    rcases compl_origin_subset tp.2.2 with h | h
    · refine ContinuousOn.continuousAt ?_ ((hs 0).mem_nhds h)
      rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_mk.comp (Continuous.subtype_mk (hGc 0).domRestrict fun q =>
        hG0 q.1 q.2)).congr fun q => by
        show mk _ = F q.1
        simp only [F]
        rw [dif_pos (show q.1.2.1 ∈ affine 0 from q.2)]
        rfl
    · refine ContinuousOn.continuousAt ?_ ((hs 1).mem_nhds h)
      rw [continuousOn_iff_continuous_domRestrict]
      refine (continuous_mk.comp (Continuous.subtype_mk (hGc 1).domRestrict fun q =>
        hG1 q.1 q.2)).congr fun q => ?_
      obtain ⟨⟨t, ⟨p, hp⟩⟩, hq⟩ := q
      obtain ⟨v, rfl⟩ := surjective_mk p
      obtain ⟨hne, hv⟩ := hFmk t v hp
      show mk _ = F (t, ⟨mk v, hp⟩)
      rw [hv]
      refine mk_eq_mk_iff.2 ⟨(v.1 1)⁻¹, funext fun k => ?_⟩
      fin_cases k <;> simp [G, coord_mk] <;> ring
  refine ⟨{ toFun := fun tp => ⟨F tp, hFne tp⟩
            continuous_toFun := hFc.subtype_mk _
            map_zero_left := fun p => Subtype.ext ?_
            map_one_left := fun p => Subtype.ext ?_ }⟩
  · obtain ⟨p, hp⟩ := p
    obtain ⟨v, rfl⟩ := surjective_mk p
    obtain ⟨hne, hv⟩ := hFmk 0 v hp
    show F _ = lineFun isLinePair_infinity _
    rw [hv, lineFun]
    have hproj : (sphereProj ⟨mk v, hp⟩).1 = _ := projVec_mk v
    set N := Complex.normSq (v.1 0) + Complex.normSq (v.1 1) with hN
    have hN0 : N ≠ 0 := by
      rcases mem_compl_origin.1 hp with h | h
      · have := Complex.normSq_pos.2 h
        have := Complex.normSq_nonneg (v.1 1)
        linarith
      · have := Complex.normSq_pos.2 h
        have := Complex.normSq_nonneg (v.1 0)
        linarith
    set n := sphereProj ⟨mk v, hp⟩
    have h0 : n.1 0 = 2 * (v.1 0 * conj (v.1 1)).re / N := by rw [hproj]; rfl
    have h1 : n.1 1 = 2 * (v.1 0 * conj (v.1 1)).im / N := by rw [hproj]; rfl
    have h2 : n.1 2 = (Complex.normSq (v.1 0) - Complex.normSq (v.1 1)) / N := by rw [hproj]; rfl
    have hu : (⟨n.1 0, n.1 1⟩ : ℂ) = ((2 / N : ℝ) : ℂ) * (v.1 0 * conj (v.1 1)) := by
      apply Complex.ext
      · rw [Complex.re_ofReal_mul]
        exact h0.trans (by ring)
      · rw [Complex.im_ofReal_mul]
        exact h1.trans (by ring)
    have hw : ((1 - n.1 2 : ℝ) : ℂ) = ((2 / N : ℝ) : ℂ) * (v.1 1 * conj (v.1 1)) := by
      rw [Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_inj, h2]
      field_simp
      rw [hN]
      ring
    split_ifs with hn
    · have hv1 : v.1 1 = 0 := by
        rw [h2, div_eq_one_iff_eq hN0, hN] at hn
        exact Complex.normSq_eq_zero.1 (by linarith)
      refine mk_eq_mk_iff.2 ⟨v.1 0 / 2, funext fun k => ?_⟩
      fin_cases k
      · simp [hn]; ring
      · simp [hn, hv1, h0, h1, Complex.ext_iff]
      · simp
    · have hne0 := line_coords_ne_zero hn
      refine mk_eq_mk_iff.2 ⟨v.1 1 / ((1 - n.1 2 : ℝ) : ℂ), funext fun k => ?_⟩
      have hkey : (⟨n.1 0, n.1 1⟩ : ℂ) * v.1 1 = ((1 - n.1 2 : ℝ) : ℂ) * v.1 0 := by
        rw [hu, hw]; ring
      fin_cases k
      · simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Fin.zero_eta, Matrix.cons_val_zero,
          mul_one, mul_zero, add_zero]
        rw [div_mul_eq_mul_div, div_eq_iff hne0]
        linear_combination hkey
      · simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Fin.mk_one, Matrix.cons_val_one,
          Matrix.cons_val_zero, mul_one, mul_zero, zero_add]
        exact div_mul_cancel₀ _ hne0
      · simp
  · obtain ⟨p, hp⟩ := p
    obtain ⟨v, rfl⟩ := surjective_mk p
    obtain ⟨hne, hv⟩ := hFmk 1 v hp
    show F _ = mk v
    rw [hv]
    congr 1
    refine Subtype.ext (funext fun k => ?_)
    fin_cases k <;> simp

/-- Every `2`-cycle is rationally a multiple of the line at infinity, which does not bound. -/
theorem exists_boundary_eq_zsmul_line {o : Manifold.Orientation (𝓡 2) S2} {μ : singularChain S2 2}
    (hμ : Manifold.IsFundamentalCycle o μ) {c : singularChain ProjectivePlane 2}
    (hc : singularChainBoundary ProjectivePlane 2 c = 0) :
    ∃ (n k : ℤ) (w : singularChain ProjectivePlane 3), n ≠ 0 ∧
      singularChainBoundary ProjectivePlane 3 w =
        n • c - k • singularChainPush 2 (line isLinePair_infinity) μ := by
  obtain ⟨e, u, hu, he⟩ := homologousRel_compl_origin (j := 0) zero_le_one c
    (by rw [hc]; exact Submodule.zero_mem _)
  obtain ⟨v, rfl⟩ := hu
  let ι : C(↥({origin}ᶜ : Set ProjectivePlane), ProjectivePlane) :=
    (ContinuousMap.id _).restrict {origin}ᶜ
  change singularChainBoundary ProjectivePlane 3 e = 0 - c - singularChainPush 2 ι v at he
  have hv : singularChainBoundary _ 2 v = 0 := by
    apply singularChainPush_injective 1 (f := ι) fun _ _ h => Subtype.ext h
    have h0 := congrArg (singularChainBoundary ProjectivePlane 2) he
    have hdd : singularChainBoundary ProjectivePlane 2
        (singularChainBoundary ProjectivePlane 3 e) = 0 :=
      singularChainBoundary_singularChainBoundary 1 e
    rw [hdd, map_sub, map_sub, hc, map_zero, sub_zero, zero_sub, eq_comm, neg_eq_zero,
      singularChainBoundary_singularChainPush] at h0
    rw [map_zero]
    exact h0
  obtain ⟨H⟩ := homotopic_infinityLine_sphereProj
  obtain ⟨b, hb⟩ := exists_boundary_eq_mapDomain_sub_of_homotopy
    ((ContinuousMap.Homotopy.refl ι).comp H) v hv
  have hr : singularChainBoundary S2 2 (singularChainPush 2 sphereProj v) = 0 := by
    rw [singularChainBoundary_singularChainPush, hv, map_zero]
  obtain ⟨n, k, w, hn, hw⟩ := Manifold.exists_boundary_eq_zsmul_sub_zsmul_sphere hμ hr
  have hline : ι.comp infinityLine = line isLinePair_infinity := rfl
  have hb' : singularChainBoundary ProjectivePlane 3 b = singularChainPush 2 ι v -
      singularChainPush 2 (line isLinePair_infinity) (singularChainPush 2 sphereProj v) := by
    rw [← singularChainPush_comp, ← hline]
    exact hb
  refine ⟨n, -k, -(n • e) - n • b - singularChainPush 3 (line isLinePair_infinity) w, hn, ?_⟩
  rw [map_sub, map_sub, map_neg, map_zsmul, map_zsmul, he, hb',
    singularChainBoundary_singularChainPush, hw, map_sub, map_zsmul, map_zsmul]
  module

/-- No nonzero multiple of the line is a boundary. -/
theorem zsmul_line_ne_boundary {o : Manifold.Orientation (𝓡 2) S2} {μ : singularChain S2 2}
    (hμ : Manifold.IsFundamentalCycle o μ) {n : ℤ} (hn : n ≠ 0)
    (w : singularChain ProjectivePlane 3) :
    singularChainBoundary ProjectivePlane 3 w ≠
      n • singularChainPush 2 (line isLinePair_infinity) μ := by
  intro hw
  let ι : C(↥({origin}ᶜ : Set ProjectivePlane), ProjectivePlane) :=
    (ContinuousMap.id _).restrict {origin}ᶜ
  have hline : line isLinePair_infinity = ι.comp infinityLine := rfl
  have hmem : singularChainBoundary ProjectivePlane 3 w ∈
      singularChainsIn ProjectivePlane {origin}ᶜ 2 := by
    rw [hw, hline, singularChainPush_comp]
    exact Submodule.smul_mem _ _ ⟨singularChainPush 2 infinityLine μ, rfl⟩
  obtain ⟨e, u, hu, he⟩ := homologousRel_compl_origin (j := 1) le_rfl w hmem
  obtain ⟨v, rfl⟩ := hu
  change singularChainBoundary ProjectivePlane 4 e = 0 - w - singularChainPush 3 ι v at he
  have h0 := congrArg (singularChainBoundary ProjectivePlane 3) he
  have hdd : singularChainBoundary ProjectivePlane 3
      (singularChainBoundary ProjectivePlane 4 e) = 0 :=
    singularChainBoundary_singularChainBoundary 2 e
  rw [hdd, map_sub, map_sub, map_zero, zero_sub, hw, hline, singularChainPush_comp,
    singularChainBoundary_singularChainPush, ← map_zsmul, ← map_neg, ← map_sub] at h0
  have hinj : Function.Injective (singularChainPush 2 ι) :=
    singularChainPush_injective 2 fun _ _ h => Subtype.ext h
  have hv := (hinj (h0.symm.trans (map_zero _).symm))
  have h1 := congrArg (singularChainPush 2 sphereProj) hv
  have hid : singularChainPush 2 sphereProj (singularChainPush 2 infinityLine μ) = μ := by
    rw [← singularChainPush_comp, sphereProj_infinityLine]
    have h : singularSimplexMap 2 (ContinuousMap.id S2) = id :=
      funext fun σ => SingularSimplex.ext_toMap fun _ => rfl
    rw [singularChainPush, Finsupp.lmapDomain_apply, h, Finsupp.mapDomain_id]
  have hcomm := singularChainBoundary_singularChainPush 3 sphereProj v
  rw [map_sub, map_neg, map_zsmul, map_zero, hid, sub_eq_zero] at h1
  have hne : Nonempty S2 := ⟨planeParam 0⟩
  exact hμ.zsmul_ne_boundary (d := 1) (neg_ne_zero.2 hn) (singularChainPush 3 sphereProj v)
    (by rw [neg_smul]; exact hcomm.trans h1.symm)

/-! ### Two cocycles -/

/-- A cocycle with value one on the line that vanishes in a given affine chart, that is, off a coordinate line. -/
theorem exists_cocycle_isVanishingOn_affine {o : Manifold.Orientation (𝓡 2) S2}
    {μ : singularChain S2 2} (hμ : Manifold.IsFundamentalCycle o μ) (i : Fin 3) :
    ∃ a : singularCochain ProjectivePlane ℝ 2,
      singularCoboundary ℝ ProjectivePlane ℝ 2 a = 0 ∧ IsVanishingOn a (affine i) ∧
        Finsupp.linearCombination ℤ a (singularChainPush 2 (line isLinePair_infinity) μ) = 1 := by
  set g := singularChainPush 2 (line isLinePair_infinity) μ with hg_def
  have hgc : singularChainBoundary ProjectivePlane 2 g = 0 := by
    rw [hg_def, singularChainBoundary_singularChainPush, hμ.boundary_eq_zero, map_zero]
  have : ContractibleSpace ↥(affine i) :=
    ((chart i).toHomeomorphSourceTarget.trans
      (Homeomorph.Set.univ R4)).contractibleSpace
  let D : singularChain ProjectivePlane 3 →ₗ[ℤ] singularChain ProjectivePlane 2 :=
    singularChainBoundary ProjectivePlane 3
  let G : ℤ × singularChain ProjectivePlane 3 × singularChainsIn ProjectivePlane (affine i) 2 →ₗ[ℤ]
      singularChain ProjectivePlane 2 :=
    (LinearMap.toSpanSingleton ℤ (singularChain ProjectivePlane 2) g).coprod
      (D.coprod (singularChainsIn ProjectivePlane (affine i) 2).subtype)
  let f : ℤ × singularChain ProjectivePlane 3 × singularChainsIn ProjectivePlane (affine i) 2 →ₗ[ℤ]
      ℝ :=
    (Int.castAddHom ℝ).toIntLinearMap.comp (LinearMap.fst ℤ _ _)
  have hG : ∀ n w (s : singularChainsIn ProjectivePlane (affine i) 2),
      G (n, w, s) = n • g + (D w + s) := fun n w s => rfl
  obtain ⟨e, he⟩ := exists_linearMap_comp_eq_of_ker_le (Module.Baer.of_divisible ℝ) G f (by
    rintro ⟨n, w, s⟩ hk
    rw [LinearMap.mem_ker, hG] at hk
    change (n : ℝ) = 0
    by_contra hn
    have hn0 : n ≠ 0 := fun h => hn (by rw [h, Int.cast_zero])
    have hs : singularChainBoundary ProjectivePlane 2 s.1 = 0 := by
      have h := congrArg (singularChainBoundary ProjectivePlane 2) hk
      have hdd : singularChainBoundary ProjectivePlane 2 (D w) = 0 :=
        singularChainBoundary_singularChainBoundary 1 w
      rwa [map_add, map_add, map_zsmul, hgc, hdd, smul_zero, zero_add, zero_add, map_zero] at h
    obtain ⟨b, -, hb⟩ := exists_boundary_eq_of_contractibleSpace (k := 1) s.2 hs
    refine zsmul_line_ne_boundary hμ hn0 (-w - b) ?_
    rw [map_sub, map_neg, hb, ← hg_def, ← sub_eq_zero, ← neg_eq_zero, ← hk]
    show _ = n • g + (singularChainBoundary ProjectivePlane 3 w + (s : singularChain _ 2))
    abel)
  have he' : ∀ (n : ℤ) w (s : singularChainsIn ProjectivePlane (affine i) 2),
      e (n • g + (D w + s)) = ((n : ℤ) : ℝ) :=
    fun n w s => (congrArg e (hG n w s).symm).trans (LinearMap.congr_fun he (n, w, s))
  refine ⟨cochainOfLinearMap e, funext fun τ => ?_, fun σ hσ => ?_, ?_⟩
  · rw [singularCoboundary_cochainOfLinearMap_apply]
    have h1 := he' 0 (Finsupp.single τ 1) 0
    rw [zero_smul, zero_add, Submodule.coe_zero, add_zero, Int.cast_zero] at h1
    exact h1
  · have h1 := he' 0 0 ⟨Finsupp.single σ 1, single_mem_singularChainsIn_of_forall_mem σ hσ 1⟩
    rw [zero_smul, zero_add, map_zero, zero_add, Int.cast_zero] at h1
    exact h1
  · rw [linearCombination_cochainOfLinearMap]
    have h1 := he' 1 0 0
    rw [one_smul, map_zero, Submodule.coe_zero, add_zero, add_zero, Int.cast_one] at h1
    exact h1

/-- Two cocycles with the same value on the line differ by a coboundary. -/
theorem exists_coboundary_eq_sub {o : Manifold.Orientation (𝓡 2) S2}
    {μ : singularChain S2 2} (hμ : Manifold.IsFundamentalCycle o μ)
    {a b : singularCochain ProjectivePlane ℝ 2}
    (ha : singularCoboundary ℝ ProjectivePlane ℝ 2 a = 0)
    (hb : singularCoboundary ℝ ProjectivePlane ℝ 2 b = 0)
    (hab : Finsupp.linearCombination ℤ a (singularChainPush 2 (line isLinePair_infinity) μ) =
      Finsupp.linearCombination ℤ b (singularChainPush 2 (line isLinePair_infinity) μ)) :
    ∃ η : singularCochain ProjectivePlane ℝ 1,
      singularCoboundary ℝ ProjectivePlane ℝ 1 η = a - b := by
  have hd : singularCoboundary ℝ ProjectivePlane ℝ 2 (a - b) = 0 := by
    rw [map_sub, ha, hb, sub_zero]
  obtain ⟨η, -, hη⟩ := exists_isVanishingOn_coboundary_eq (R := ℝ) (S := (∅ : Set ProjectivePlane))
    (Module.Baer.of_divisible ℝ) (φ := a - b) (by
    intro c hc
    have hc0 : singularChainBoundary ProjectivePlane 2 c = 0 := by
      obtain ⟨v, hv⟩ : singularChainBoundary ProjectivePlane 2 c ∈
          singularChainsIn ProjectivePlane ∅ 1 := by simpa [relativeCycles] using hc
      have hs := isEmpty_singularSimplex (X := ↥(∅ : Set ProjectivePlane)) 1
      have hv0 : v = 0 := Finsupp.ext fun σ => (hs.false σ).elim
      rw [← hv, hv0, map_zero]
    obtain ⟨n, k, w, hn, hw⟩ := exists_boundary_eq_zsmul_line hμ hc0
    have h1 : Finsupp.linearCombination ℤ (a - b) (singularChainBoundary ProjectivePlane 3 w) =
        0 := by
      rw [← linearCombination_singularCoboundary_eq (R := ℝ), hd, Finsupp.linearCombination_zero,
        LinearMap.zero_apply]
    rw [hw, map_sub, map_zsmul, map_zsmul, linearCombination_sub_cochain,
      linearCombination_sub_cochain, hab, sub_self, smul_zero, sub_zero] at h1
    rw [linearCombination_sub_cochain]
    exact (smul_eq_zero.1 h1).resolve_left hn)
  exact ⟨η, hη⟩

end ProjectivePlane

end Kirby
