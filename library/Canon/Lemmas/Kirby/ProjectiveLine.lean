/-
Projective lines of the complex projective plane, parametrised by the two-sphere.
-/
import Canon.Lemmas.Kirby.ProjectivePlane
import Canon.Lemmas.Manifold.SpherePointCocycle
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Lines of the projective plane

The sphere `S²` is the projective line: a point `(x, y, t)` has the homogeneous coordinates
`(x + i y : 1 - t)`.  So two independent vectors `P`, `Q` of `ℂ³` give a map of `S²` onto the
line through them, and the stereographic parametrisation of the sphere by the plane gives the
affine parametrisation `ζ ↦ ζ P + Q` of that line.

## Main definitions

* `Kirby.ProjectivePlane.planeParam`: the parametrisation of the sphere minus the north pole.
* `Kirby.ProjectivePlane.line`: the line through two independent vectors.

## Main results

* `Kirby.ProjectivePlane.exists_preservesAt_planeParam`: the parametrisation preserves one
  orientation of the sphere at every point.
* `Kirby.ProjectivePlane.exists_boundary_eq_line`: lines joined by a family are homologous.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open CategoryTheory Simplicial Opposite Set Function Module AlgebraicTopology

noncomputable section

namespace Kirby

namespace ProjectivePlane

/-- The plane. -/
private abbrev R2 := EuclideanSpace ℝ (Fin 2)
/-- Euclidean three-space. -/
private abbrev R3 := EuclideanSpace ℝ (Fin 3)
/-- The two-sphere. -/
private abbrev S2 := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-! ### The plane in the two-sphere -/

/-- The point of the sphere over a point of the plane, seen from the north pole. -/
def planeVec (u : R2) : R3 :=
  !₂[2 * u 0 / (1 + (u 0 ^ 2 + u 1 ^ 2)), 2 * u 1 / (1 + (u 0 ^ 2 + u 1 ^ 2)),
    (u 0 ^ 2 + u 1 ^ 2 - 1) / (1 + (u 0 ^ 2 + u 1 ^ 2))]

/-- The projection of the sphere from the north pole. -/
def planeProj (n : R3) : R2 :=
  !₂[n 0 / (1 - n 2), n 1 / (1 - n 2)]

/-- The point over a point of the plane depends smoothly on it. -/
theorem contDiff_planeVec : ContDiff ℝ ∞ planeVec := by
  have hc : ∀ i : Fin 2, ContDiff ℝ ∞ fun u : R2 => u i := fun i =>
    (EuclideanSpace.proj i : R2 →L[ℝ] ℝ).contDiff
  refine contDiff_euclidean.2 fun i => ?_
  have hd : ContDiff ℝ ∞ fun u : R2 => 1 + (u 0 ^ 2 + u 1 ^ 2) :=
    contDiff_const.add (((hc 0).pow 2).add ((hc 1).pow 2))
  have hne : ∀ u : R2, 1 + (u 0 ^ 2 + u 1 ^ 2) ≠ 0 := fun u => by positivity
  fin_cases i <;> simp only [planeVec] <;> simp
  · exact ((contDiff_const.mul (hc 0)).div hd hne)
  · exact ((contDiff_const.mul (hc 1)).div hd hne)
  · exact (((((hc 0).pow 2).add ((hc 1).pow 2)).sub contDiff_const).div hd hne)

/-- The point over a point of the plane has norm one. -/
theorem planeVec_mem (u : R2) : planeVec u ∈ Metric.sphere (0 : R3) 1 := by
  have hne : 1 + (u 0 ^ 2 + u 1 ^ 2) ≠ 0 := by positivity
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  simp [planeVec]
  field_simp
  ring

/-- The parametrisation of the sphere without its north pole by the plane. -/
def planeParam : C(R2, S2) :=
  ⟨fun u => ⟨planeVec u, planeVec_mem u⟩, contDiff_planeVec.continuous.subtype_mk _⟩

/-- The parametrisation misses the north pole. -/
theorem planeVec_two_ne_one (u : R2) : planeVec u 2 ≠ 1 := by
  have hne : 1 + (u 0 ^ 2 + u 1 ^ 2) ≠ 0 := by positivity
  simp [planeVec]
  rw [div_eq_one_iff_eq hne]
  intro h
  linarith

/-- The projection is a left inverse of the parametrisation. -/
theorem planeProj_planeVec (u : R2) : planeProj (planeVec u) = u := by
  have hne : 1 + (u 0 ^ 2 + u 1 ^ 2) ≠ 0 := by positivity
  ext i
  fin_cases i <;> simp [planeProj, planeVec] <;> field_simp <;> ring

/-- Away from the north pole the parametrisation is a left inverse of the projection. -/
theorem planeVec_planeProj {n : S2} (hn : n.1 2 ≠ 1) : planeVec (planeProj n.1) = n.1 := by
  have h := n.2
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  have h1 : 1 - n.1 2 ≠ 0 := sub_ne_zero.2 (Ne.symm hn)
  have key : 1 + ((n.1 0 / (1 - n.1 2)) ^ 2 + (n.1 1 / (1 - n.1 2)) ^ 2) =
      2 / (1 - n.1 2) := by
    field_simp
    linear_combination h
  have key' : (n.1 0 / (1 - n.1 2)) ^ 2 + (n.1 1 / (1 - n.1 2)) ^ 2 - 1 =
      2 / (1 - n.1 2) - 2 := by linarith
  ext i
  fin_cases i <;> simp [planeVec, planeProj, key, key'] <;> field_simp
  ring

/-- The parametrisation is smooth. -/
theorem contMDiff_planeParam : ContMDiff (𝓡 2) (𝓡 2) ∞ planeParam := by
  have : Fact (finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact ContMDiff.codRestrict_sphere contDiff_planeVec.contMDiff planeVec_mem

/-- The differential of the parametrisation is bijective everywhere. -/
theorem bijective_mfderiv_planeParam (c : R2) :
    Function.Bijective (mfderiv (𝓡 2) (𝓡 2) planeParam c) := by
  have : Fact (finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hp : MDifferentiableAt 𝓘(ℝ, R3) 𝓘(ℝ, R2) planeProj (planeVec c) := by
    rw [mdifferentiableAt_iff_differentiableAt]
    refine differentiableAt_euclidean.2 fun i => ?_
    have hc : ∀ i : Fin 3, DifferentiableAt ℝ (fun n : R3 => n i) (planeVec c) := fun i =>
      (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).differentiableAt
    have hne : 1 - planeVec c 2 ≠ 0 := sub_ne_zero.2 (planeVec_two_ne_one c).symm
    have hd : ∀ i, DifferentiableAt ℝ (fun n : R3 => n i / (1 - n 2)) (planeVec c) := fun i => by
      simp only [div_eq_mul_inv]
      exact (hc i).fun_mul (((hc 2).const_sub 1).fun_inv hne)
    fin_cases i <;> simp only [planeProj] <;> simp
    · exact hd 0
    · exact hd 1
  have hv : MDifferentiableAt (𝓡 2) 𝓘(ℝ, R3) (Subtype.val : S2 → R3) (planeParam c) :=
    (contMDiff_coe_sphere (m := ∞)).mdifferentiableAt (by simp)
  have hf : MDifferentiableAt (𝓡 2) (𝓡 2) planeParam c :=
    contMDiff_planeParam.mdifferentiableAt (by simp)
  have hcomp : (planeProj ∘ Subtype.val) ∘ (planeParam : R2 → S2) = id :=
    funext planeProj_planeVec
  have h2 := mfderiv_comp c (hp.comp (planeParam c) hv) hf
  rw [hcomp, mfderiv_id] at h2
  have hinj : Function.Injective (mfderiv (𝓡 2) (𝓡 2) planeParam c) := by
    intro v w hvw
    have e := fun x => congrArg (fun L => L x) h2
    have ev := e v
    have ew := e w
    simp only [ContinuousLinearMap.id_apply] at ev ew
    exact ev.trans ((congrArg
      (mfderiv (𝓡 2) 𝓘(ℝ, R2) (planeProj ∘ Subtype.val) (planeParam c)) hvw).trans ew.symm)
  let D : R2 →L[ℝ] R2 := mfderiv (𝓡 2) (𝓡 2) planeParam c
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := D.toLinearMap)).1 hinj⟩

/-- One orientation of the sphere is preserved by the parametrisation at every point: the plane is connected. -/
theorem exists_preservesAt_planeParam :
    ∃ o : Manifold.Orientation (𝓡 2) S2,
      ∀ c, (Manifold.Orientation.euclidean 2).PreservesAt o planeParam c := by
  have hsm : ∀ c : R2, ContMDiffAt (𝓡 2) (𝓡 2) 1 planeParam c := fun c =>
    (contMDiff_planeParam c).of_le (by simp)
  set o := Manifold.sphereOrientation 2
  set A : Set R2 := {c | (Manifold.Orientation.euclidean 2).PreservesAt o planeParam c}
  set B : Set R2 := {c | (Manifold.Orientation.euclidean 2).PreservesAt (-o) planeParam c}
  have hA : IsOpen A := isOpen_iff_mem_nhds.2 fun c hc => hc.eventually (hsm c)
  have hB : IsOpen B := isOpen_iff_mem_nhds.2 fun c hc => hc.eventually (hsm c)
  have hAB : univ ⊆ A ∪ B := fun c _ =>
    Manifold.Orientation.preservesAt_or_neg _ o (bijective_mfderiv_planeParam c)
  rcases isPreconnected_univ.subset_or_subset hA hB
    (Set.disjoint_left.2 fun c h h' => h.not_neg h') hAB with h | h
  · exact ⟨o, fun c => h (mem_univ c)⟩
  · exact ⟨-o, fun c => h (mem_univ c)⟩

/-- Read in the chart at the image, the parametrisation has an invertible derivative. -/
theorem exists_hasFDerivAt_planeParam (c : R2) :
    ∃ L : R2 ≃L[ℝ] R2, HasFDerivAt (fun u => extChartAt (𝓡 2) (planeParam c) (planeParam u))
      (L : R2 →L[ℝ] R2) c := by
  have hd := (contMDiff_planeParam.mdifferentiableAt (x := c) (by simp)).hasMFDerivAt
  let D : R2 →L[ℝ] R2 := mfderiv (𝓡 2) (𝓡 2) planeParam c
  refine ⟨(LinearEquiv.ofBijective D.toLinearMap
    (bijective_mfderiv_planeParam c)).toContinuousLinearEquiv, ?_⟩
  have h2 := hd.2
  have e : (fun u => extChartAt (𝓡 2) (planeParam c) (planeParam u)) =
      writtenInExtChartAt (𝓡 2) (𝓡 2) c planeParam := by
    funext u
    simp [writtenInExtChartAt, chartAt_self_eq]
  rw [e]
  simp [chartAt_self_eq] at h2 ⊢
  exact h2.hasFDerivAt Filter.univ_mem

/-! ### Lines -/

/-- Away from the north pole the second homogeneous coordinate is not zero. -/
theorem line_coords_ne_zero {n : S2} (hn : n.1 2 ≠ 1) :
    ((1 - n.1 2 : ℝ) : ℂ) ≠ 0 := by
  exact Complex.ofReal_ne_zero.2 (sub_ne_zero.2 (Ne.symm hn))

/-- Away from the south pole the first homogeneous coordinate is not zero. -/
theorem line_coords_ne_zero' {n : S2} (hn : n.1 2 ≠ -1) :
    ((1 + n.1 2 : ℝ) : ℂ) ≠ 0 := by
  exact Complex.ofReal_ne_zero.2 fun h => hn (by linarith)

/-- Two vectors of `ℂ³` span a projective line when they are linearly independent. -/
def IsLinePair (P Q : Fin 3 → ℂ) : Prop :=
  ∀ u v : ℂ, u • P + v • Q = 0 → u = 0 ∧ v = 0

/-- The point of the line through `P` and `Q` over a point of the sphere `ℂP¹`: the sphere carries the homogeneous coordinates `(x + i y : 1 - t)`, or `(1 + t : x - i y)` at the north pole. -/
def lineFun {P Q : Fin 3 → ℂ} (h : IsLinePair P Q) (n : S2) : ProjectivePlane :=
  if hn : n.1 2 = 1 then
    mk ⟨((1 + n.1 2 : ℝ) : ℂ) • P + (⟨n.1 0, -n.1 1⟩ : ℂ) • Q, fun e =>
      line_coords_ne_zero' (n := n) (by rw [hn]; norm_num) (h _ _ e).1⟩
  else
    mk ⟨(⟨n.1 0, n.1 1⟩ : ℂ) • P + ((1 - n.1 2 : ℝ) : ℂ) • Q, fun e =>
      line_coords_ne_zero hn (h _ _ e).2⟩

/-- On the sphere `x² + y² = (1 - t) (1 + t)`, as complex numbers. -/
theorem mul_conj_coords (n : S2) : (⟨n.1 0, n.1 1⟩ : ℂ) * ⟨n.1 0, -n.1 1⟩ =
    ((1 - n.1 2 : ℝ) : ℂ) * ((1 + n.1 2 : ℝ) : ℂ) := by
  have h := n.2
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  apply Complex.ext <;> simp
  · linear_combination h
  · ring

/-- Away from the south pole both pairs of homogeneous coordinates give the same point. -/
theorem lineFun_eq {P Q : Fin 3 → ℂ} (h : IsLinePair P Q) {n : S2} (hn : n.1 2 ≠ -1) :
    lineFun h n = mk ⟨((1 + n.1 2 : ℝ) : ℂ) • P + (⟨n.1 0, -n.1 1⟩ : ℂ) • Q, fun e =>
      line_coords_ne_zero' hn (h _ _ e).1⟩ := by
  rw [lineFun]
  split_ifs with h1
  · rfl
  · refine mk_eq_mk_iff.2 ⟨(⟨n.1 0, n.1 1⟩ : ℂ) / ((1 + n.1 2 : ℝ) : ℂ), ?_⟩
    show _ • (_ • P + _ • Q) = _ • P + _ • Q
    rw [smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ (line_coords_ne_zero' hn),
      div_mul_eq_mul_div, mul_conj_coords, mul_div_assoc,
      div_self (line_coords_ne_zero' hn), mul_one]

/-- Over the point `ζ` of the plane lies the point `ζ P + Q` of the line. -/
theorem lineFun_planeParam {P Q : Fin 3 → ℂ} (h : IsLinePair P Q) (u : R2) :
    lineFun h (planeParam u) = mk ⟨(⟨u 0, u 1⟩ : ℂ) • P + Q, fun e => by
      exact one_ne_zero (h ⟨u 0, u 1⟩ 1 (by rw [one_smul]; exact e)).2⟩ := by
  have hne : 1 + (u 0 ^ 2 + u 1 ^ 2) ≠ 0 := by positivity
  rw [lineFun, dif_neg (show (planeParam u).1 2 ≠ 1 from planeVec_two_ne_one u)]
  refine mk_eq_mk_iff.2 ⟨((2 / (1 + (u 0 ^ 2 + u 1 ^ 2)) : ℝ) : ℂ), ?_⟩
  show _ • (_ • P + Q) = _ • P + _ • Q
  rw [smul_add, smul_smul]
  congr 2
  · apply Complex.ext <;> simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul] <;>
      simp [planeParam, planeVec] <;> field_simp
  · apply Complex.ext <;> simp only [Complex.ofReal_re, Complex.ofReal_im]
    simp [planeParam, planeVec]
    field_simp
    ring

/-- A continuous family of pairs gives a continuous family of lines. -/
theorem continuous_lineFun {T : Type} [TopologicalSpace T] (P Q : T → Fin 3 → ℂ)
    (hP : Continuous P) (hQ : Continuous Q) (h : ∀ t, IsLinePair (P t) (Q t)) :
    Continuous fun p : T × S2 => lineFun (h p.1) p.2 := by
  have hc : ∀ i, Continuous fun p : T × S2 => p.2.1 i := fun i =>
    (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).continuous.comp
      (continuous_subtype_val.comp continuous_snd)
  have hx : ∀ f g : T × S2 → ℝ, Continuous f → Continuous g →
      Continuous fun p => (⟨f p, g p⟩ : ℂ) := fun f g hf hg => by
    have : (fun p => (⟨f p, g p⟩ : ℂ)) = fun p => Complex.equivRealProdCLM.symm (f p, g p) := by
      funext p
      apply Complex.ext <;> simp
    rw [this]
    exact Complex.equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)
  have hU : IsOpen (({p | p.2.1 2 ≠ 1}) : Set (T × S2)) := isOpen_ne_fun (hc 2) continuous_const
  have hW : IsOpen (({p | p.2.1 2 ≠ -1}) : Set (T × S2)) := isOpen_ne_fun (hc 2) continuous_const
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases hp : p.2.1 2 = 1
  · have hmem : p ∈ (({p | p.2.1 2 ≠ -1}) : Set (T × S2)) := by
      show p.2.1 2 ≠ -1
      rw [hp]; norm_num
    refine (ContinuousOn.continuousAt ?_ (hW.mem_nhds hmem))
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_mk.comp (Continuous.subtype_mk ?_ fun q : (({p | p.2.1 2 ≠ -1}) : Set (T × S2)) =>
      fun e => line_coords_ne_zero' q.2 (h q.1.1 _ _ e).1)).congr fun q => (lineFun_eq (h q.1.1) q.2).symm
    exact (((Complex.continuous_ofReal.comp (continuous_const.add (hc 2))).smul
      (hP.comp continuous_fst)).add ((hx _ _ (hc 0) (hc 1).neg).smul
      (hQ.comp continuous_fst))).comp continuous_subtype_val
  · refine (ContinuousOn.continuousAt ?_ (hU.mem_nhds hp))
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_mk.comp (Continuous.subtype_mk ?_ fun q : (({p | p.2.1 2 ≠ 1}) : Set (T × S2)) =>
      fun e => line_coords_ne_zero q.2 (h q.1.1 _ _ e).2)).congr fun q => by
        show mk _ = lineFun (h q.1.1) q.1.2
        rw [lineFun, dif_neg q.2]
    exact (((hx _ _ (hc 0) (hc 1)).smul
      (hP.comp continuous_fst)).add ((Complex.continuous_ofReal.comp
        (continuous_const.sub (hc 2))).smul
      (hQ.comp continuous_fst))).comp continuous_subtype_val

/-- The sphere as a projective line. -/
def line {P Q : Fin 3 → ℂ} (h : IsLinePair P Q) : C(S2, ProjectivePlane) :=
  ⟨lineFun h, (continuous_lineFun (T := Unit) (fun _ => P) (fun _ => Q) continuous_const
    continuous_const fun _ => h).comp (continuous_const.prodMk continuous_id : Continuous
      fun n : S2 => (((), n) : Unit × S2))⟩

/-- The two ends of a family of lines carry homologous images of a cycle. -/
theorem exists_boundary_eq_line {P Q : unitInterval → Fin 3 → ℂ} (hP : Continuous P)
    (hQ : Continuous Q) (h : ∀ t, IsLinePair (P t) (Q t)) {μ : singularChain S2 2}
    (hμ : singularChainBoundary S2 2 μ = 0) :
    ∃ w : singularChain ProjectivePlane 3, singularChainBoundary ProjectivePlane 3 w =
      singularChainPush 2 (line (h 1)) μ - singularChainPush 2 (line (h 0)) μ := by
  have H : (line (h 0)).Homotopy (line (h 1)) :=
    { toFun := fun p => lineFun (h p.1) p.2
      continuous_toFun := continuous_lineFun P Q hP hQ h
      map_zero_left := fun _ => rfl
      map_one_left := fun _ => rfl }
  exact exists_boundary_eq_mapDomain_sub_of_homotopy H μ hμ

end ProjectivePlane

end Kirby
