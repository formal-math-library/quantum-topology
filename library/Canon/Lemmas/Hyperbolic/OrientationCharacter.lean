/-
Complete hyperbolic structures on oriented spaces have groups of Möbius transformations.
-/
import Canon.Hyperbolic.Manifold
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.Hyperbolic.DevelopingMapExistence
import Canon.Lemmas.Hyperbolic.GlideReflection
import Canon.Lemmas.Hyperbolic.HalfSpaceIsometry
import Canon.Lemmas.Hyperbolic.IsometryClassification
import Canon.Lemmas.Hyperbolic.SpecialLinearConnected
import Canon.Lemmas.Hyperbolic.StructureTransport
import Canon.Lemmas.Topology.LocalDegreeConj
import Canon.Lemmas.Topology.LocalDegreeNormed
import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# The orientation character of a complete hyperbolic structure

An isometry of hyperbolic 3-space outside the image of `SL(2, ℂ)` is a Möbius transformation
composed with a reflection. The reflection is not isotopic to the identity, as the local degree
shows, while every Möbius transformation is. Two consequences for a complete hyperbolic
structure `H³/Γ ≅ X`:

* `Hyperbolic.CompleteStructure.Γ_le_orientationPreserving_of_le`: if the group of one structure
  on `X` consists of Möbius transformations, so do the groups of all of them.
* `Hyperbolic.CompleteStructure.Γ_le_orientationPreserving_of_oriented`: if `X` is an oriented
  3-manifold, given by charts into `ℂ × ℝ` whose changes have local degree one, the group of every
  structure consists of Möbius transformations.
* `Hyperbolic.CompleteStructure.Γ_le_orientationPreserving_of_isOpenEmbedding`: in particular this
  holds for the spaces that embed as open sets into `ℂ × ℝ`, such as complements of knots.

The tools are `Hyperbolic.continuous_moebius_apply`, `Hyperbolic.exists_path_to_one` and
`Hyperbolic.not_exists_family_reflection_id`.
-/

open Set Filter Topology Metric Matrix ComplexConjugate

noncomputable section

namespace Hyperbolic

open UpperHalfSpace

/-- The Poincaré extension depends continuously on the matrix and the point together. -/
theorem continuous_moebius_apply :
    Continuous fun q : SpecialLinearGroup (Fin 2) ℂ × UpperHalfSpace => moebius q.1 q.2 := by
  have hz : Continuous fun p : UpperHalfSpace => p.z :=
    continuous_fst.comp UpperHalfSpace.continuous_coords
  have ht : Continuous fun p : UpperHalfSpace => p.t :=
    continuous_snd.comp UpperHalfSpace.continuous_coords
  have hg : ∀ i j : Fin 2, Continuous fun g : SpecialLinearGroup (Fin 2) ℂ => g i j := fun i j =>
    (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  rw [UpperHalfSpace.isOpenEmbedding_coords.isInducing.continuous_iff]
  have h00 := (hg 0 0).comp (continuous_fst (Y := UpperHalfSpace))
  have h01 := (hg 0 1).comp (continuous_fst (Y := UpperHalfSpace))
  have h10 := (hg 1 0).comp (continuous_fst (Y := UpperHalfSpace))
  have h11 := (hg 1 1).comp (continuous_fst (Y := UpperHalfSpace))
  have hZ := hz.comp (continuous_snd (X := SpecialLinearGroup (Fin 2) ℂ))
  have hT := ht.comp (continuous_snd (X := SpecialLinearGroup (Fin 2) ℂ))
  have hN := ((Complex.continuous_normSq.comp ((h10.mul hZ).add h11)).add
    ((Complex.continuous_normSq.comp h10).mul (hT.pow 2)))
  have hne : ∀ q : SpecialLinearGroup (Fin 2) ℂ × UpperHalfSpace,
      Complex.normSq (q.1 1 0 * q.2.z + q.1 1 1) + Complex.normSq (q.1 1 0) * q.2.t ^ 2 ≠ 0 :=
    fun q => (HalfSpaceAux.den_pos (HalfSpaceAux.det_entries q.1) q.2.z q.2.t_pos).ne'
  refine Continuous.prodMk ?_ (hT.div hN hne)
  exact ((((h00.mul hZ).add h01).mul (Complex.continuous_conj.comp ((h10.mul hZ).add h11))).add
    ((h00.mul (Complex.continuous_conj.comp h10)).mul
      ((Complex.continuous_ofReal.comp hT).pow 2))).div
    (Complex.continuous_ofReal.comp hN) fun q => Complex.ofReal_ne_zero.2 (hne q)

/-- Every matrix of `SL(2, ℂ)` is joined to the identity by a continuous family of matrices. -/
theorem exists_path_to_one (A : SpecialLinearGroup (Fin 2) ℂ) :
    ∃ a : ℝ → SpecialLinearGroup (Fin 2) ℂ, Continuous a ∧ a 0 = A ∧ a 1 = 1 := by
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    have := A.det_coe
    rwa [Matrix.det_fin_two] at this
  have h1 : upperTriangularSL 0 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upperTriangularSL]
  have h2 : lowerTriangularSL 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lowerTriangularSL]
  by_cases hc : A 1 0 = 0
  · have ha : A 0 0 ≠ 0 := by
      intro h
      rw [h, hc] at hdet
      simp at hdet
    refine ⟨fun s : ℝ => upperTriangularSL ((1 - (s : ℂ)) * Complex.log (A 0 0))
      ((1 - (s : ℂ)) * A 0 1), continuous_upperTriangularSL.comp (show Continuous fun s : ℝ =>
        ((1 - (s : ℂ)) * Complex.log (A 0 0), (1 - (s : ℂ)) * A 0 1) by fun_prop), ?_,
      by simp [h1]⟩
    ext i j
    fin_cases i <;> fin_cases j
    · simp [upperTriangularSL, Complex.exp_log ha]
    · simp [upperTriangularSL]
    · simp [upperTriangularSL, hc]
    · rw [hc, mul_zero, sub_zero] at hdet
      simp [upperTriangularSL, Complex.exp_neg, Complex.exp_log ha]
      exact (eq_inv_of_mul_eq_one_right hdet).symm
  · have hu : ∀ w : ℂ, Continuous fun s : ℝ => upperTriangularSL 0 ((1 - (s : ℂ)) * w) :=
      fun w => continuous_upperTriangularSL.comp
        (show Continuous fun s : ℝ => ((0 : ℂ), (1 - (s : ℂ)) * w) by fun_prop)
    have hl : Continuous fun s : ℝ => lowerTriangularSL ((1 - (s : ℂ)) * A 1 0) :=
      continuous_lowerTriangularSL.comp
        (show Continuous fun s : ℝ => (1 - (s : ℂ)) * A 1 0 by fun_prop)
    refine ⟨fun s : ℝ => upperTriangularSL 0 ((1 - (s : ℂ)) * ((A 0 0 - 1) / A 1 0)) *
      lowerTriangularSL ((1 - (s : ℂ)) * A 1 0) *
      upperTriangularSL 0 ((1 - (s : ℂ)) * ((A 1 1 - 1) / A 1 0)),
      ((hu _).mul hl).mul (hu _), ?_, by simp [h1, h2]⟩
    apply Subtype.ext
    simp only [Complex.ofReal_zero, sub_zero, one_mul]
    show !![Complex.exp 0, (A 0 0 - 1) / A 1 0; 0, Complex.exp (-0)] * !![1, 0; A 1 0, 1] *
      !![Complex.exp 0, (A 1 1 - 1) / A 1 0; 0, Complex.exp (-0)] =
        (A : Matrix (Fin 2) (Fin 2) ℂ)
    rw [Matrix.mul_fin_two, Matrix.mul_fin_two, neg_zero, Complex.exp_zero]
    ext i j
    fin_cases i <;> fin_cases j
    · show (1 * 1 + (A 0 0 - 1) / A 1 0 * A 1 0) * 1 +
        (1 * 0 + (A 0 0 - 1) / A 1 0 * 1) * 0 = A 0 0
      field_simp
      ring
    · show (1 * 1 + (A 0 0 - 1) / A 1 0 * A 1 0) * ((A 1 1 - 1) / A 1 0) +
        (1 * 0 + (A 0 0 - 1) / A 1 0 * 1) * 1 = A 0 1
      field_simp
      linear_combination hdet
    · show (0 * 1 + 1 * A 1 0) * 1 + (0 * 0 + 1 * 1) * 0 = A 1 0
      ring
    · show (0 * 1 + 1 * A 1 0) * ((A 1 1 - 1) / A 1 0) + (0 * 0 + 1 * 1) * 1 = A 1 1
      field_simp
      ring

/-- A map of the coordinate half-space into `ℂ × ℝ` given by a map of hyperbolic 3-space, with the
value of the identity outside the half-space. -/
def coordinateMap (f : UpperHalfSpace → UpperHalfSpace) (y : ℂ × ℝ) : ℂ × ℝ :=
  if h : 0 < y.2 then coords (f (UpperHalfSpace.mk y.1 y.2 h)) else y

/-- The inclusion of the coordinate half-space into hyperbolic 3-space is continuous. -/
theorem continuous_mk_coordinates {Z : Type*} [TopologicalSpace Z] {f : Z → ℂ × ℝ}
    (hf : Continuous f) (hpos : ∀ z, 0 < (f z).2) :
    Continuous fun z => UpperHalfSpace.mk (f z).1 (f z).2 (hpos z) :=
  UpperHalfSpace.isOpenEmbedding_coords.isInducing.continuous_iff.2 hf

/-- A map of hyperbolic 3-space read in coordinates, on the coordinates of a point. -/
theorem coordinateMap_coords (f : UpperHalfSpace → UpperHalfSpace) (p : UpperHalfSpace) :
    coordinateMap f (coords p) = coords (f p) :=
  dif_pos p.t_pos

/-- A continuous map of hyperbolic 3-space is continuous in coordinates on the half-space. -/
theorem continuousAt_coordinateMap {f : UpperHalfSpace → UpperHalfSpace} (hf : Continuous f)
    {x : ℂ × ℝ} (hx : 0 < x.2) : ContinuousAt (coordinateMap f) x := by
  have hU : IsOpen {y : ℂ × ℝ | 0 < y.2} := isOpen_lt continuous_const continuous_snd
  refine ContinuousOn.continuousAt ?_ (hU.mem_nhds hx)
  rw [continuousOn_iff_continuous_domRestrict]
  refine (UpperHalfSpace.continuous_coords.comp (hf.comp (continuous_mk_coordinates
    (f := fun y : {y : ℂ × ℝ | 0 < y.2} => (y : ℂ × ℝ)) continuous_subtype_val
      fun y => y.2))).congr fun y => ?_
  rw [Set.domRestrict_apply, coordinateMap, dif_pos (show 0 < (y : ℂ × ℝ).2 from y.2)]
  rfl

/-- A map that can be deformed without zeros, on a punctured ball, to a map that preserves
orientation at the centre preserves orientation there. -/
theorem isOrientationPreservingAt_of_deformation {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {g g' : E → E} {x : E}
    (hg : IsOrientationPreservingAt g x) (hg' : ContinuousAt g' x) {ε : ℝ} (hε : 0 < ε)
    (H : ℝ → E → E)
    (hH : ContinuousOn (fun p : ℝ × E => H p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ (ball x ε \ {x})))
    (h0 : ∀ y ∈ ball x ε \ {x}, H 0 y = g' y - g' x)
    (h1 : ∀ y ∈ ball x ε \ {x}, H 1 y = g y - g x)
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ ball x ε \ {x}, H t y ≠ 0) :
    IsOrientationPreservingAt g' x := by
  obtain ⟨-, δ, hδ, φ, ψ, hφ, hψ, hom⟩ := hg
  obtain ⟨φ₁, ψ₁, hφ₁, hψ₁, hom₁⟩ :=
    IsOrientationPreservingAt.exists_homotopic_of_le hφ hψ hom (min_le_right ε δ)
  have hsub : ball x (min ε δ) \ {x} ⊆ ball x ε \ {x} :=
    sdiff_subset_sdiff_left (ball_subset_ball (min_le_left _ _))
  obtain ⟨φ₂, ψ₂, hφ₂, hψ₂, hom₂⟩ := NonvanishingHomotopy.exists_homotopic H
    (hH.mono (Set.prod_mono subset_rfl hsub)) (fun y hy => h0 y (hsub hy))
    (fun y hy => h1 y (hsub hy)) (fun t ht y hy => hne t ht y (hsub hy))
  have : ψ₂ = φ₁ := ContinuousMap.ext fun y => Subtype.ext ((hψ₂ y).trans (hφ₁ y).symm)
  exact ⟨hg', min ε δ, lt_min hε hδ, φ₂, ψ₁, hφ₂, hψ₁, (this ▸ hom₂).trans hom₁⟩

/-- In coordinates a Möbius transformation has local degree one at every point of the half-space:
it is isotopic to the identity. -/
theorem isOrientationPreservingAt_moebius (A : SpecialLinearGroup (Fin 2) ℂ) {x : ℂ × ℝ}
    (hx : 0 < x.2) : IsOrientationPreservingAt (coordinateMap (moebius A)) x := by
  obtain ⟨a, hac, ha0, ha1⟩ := exists_path_to_one A
  obtain ⟨ε, hε, hball'⟩ := Metric.isOpen_iff.1
    (isOpen_lt (continuous_const (y := (0 : ℝ))) (continuous_snd (X := ℂ) (Y := ℝ))) x hx
  have hball : ∀ {y : ℂ × ℝ}, y ∈ ball x ε → 0 < y.2 := fun hy => hball' hy
  have hK : ContinuousOn (fun q : ℝ × (ℂ × ℝ) => coordinateMap (moebius (a q.1)) q.2)
      (Icc (0 : ℝ) 1 ×ˢ ball x ε) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hmk := continuous_mk_coordinates
      (f := fun q : ↥(Icc (0 : ℝ) 1 ×ˢ ball x ε) => (q : ℝ × (ℂ × ℝ)).2)
      (continuous_snd.comp continuous_subtype_val) fun q => hball q.2.2
    refine (UpperHalfSpace.continuous_coords.comp (continuous_moebius_apply.comp
      ((hac.comp (continuous_fst.comp continuous_subtype_val)).prodMk hmk))).congr fun q => ?_
    rw [Set.domRestrict_apply, coordinateMap, dif_pos (hball q.2.2)]
    rfl
  have hKx : ContinuousOn (fun q : ℝ × (ℂ × ℝ) => coordinateMap (moebius (a q.1)) x)
      (Icc (0 : ℝ) 1 ×ˢ ball x ε) :=
    hK.comp (continuousOn_fst.prodMk continuousOn_const) fun q hq => ⟨hq.1, mem_ball_self hε⟩
  refine isOrientationPreservingAt_of_homotopy (continuousAt_coordinateMap (moebius A).continuous hx)
    hε (fun s y => coordinateMap (moebius (a s)) y - coordinateMap (moebius (a s)) x)
    ((hK.sub hKx).mono (Set.prod_mono subset_rfl sdiff_subset)) (fun y _ => by rw [ha0])
    (fun y hy => ?_) fun s _ y hy h => ?_
  · rw [coordinateMap, coordinateMap, dif_pos (hball hy.1), dif_pos hx, ha1, map_one]
    rfl
  · rw [sub_eq_zero, coordinateMap, coordinateMap, dif_pos (hball hy.1), dif_pos hx] at h
    have := (moebius (a s)).injective (UpperHalfSpace.coords_injective h)
    exact hy.2 (Prod.ext (congrArg UpperHalfSpace.z this) (congrArg UpperHalfSpace.t this))

/-- In coordinates the reflection `(z, t) ↦ (conj z, t)` has local degree different from one at
every point of the half-space. -/
theorem not_isOrientationPreservingAt_reflection {x : ℂ × ℝ} (hx : 0 < x.2) :
    ¬ IsOrientationPreservingAt (coordinateMap reflection) x := by
  let L : (ℂ × ℝ) →L[ℝ] ℂ × ℝ :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).prodMap (ContinuousLinearMap.id ℝ ℝ)
  have heq : coordinateMap reflection =ᶠ[𝓝 x] L := by
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds
      (show x ∈ {y : ℂ × ℝ | (0 : ℝ) < y.2} from hx)] with y hy
    rw [coordinateMap, dif_pos hy]
    rfl
  intro h
  refine not_isOrientationPreservingAt_of_hasFDerivAt_of_det_neg L.hasFDerivAt ?_ (h.congr heq)
  show LinearMap.det (LinearMap.prodMap (Complex.conjAe.toLinearEquiv : ℂ →ₗ[ℝ] ℂ)
    (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) < 0
  rw [LinearMap.det_prodMap, LinearMap.det_id, mul_one]
  have : LinearMap.det (Complex.conjAe.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) = -1 := Complex.det_conjAe
  rw [this]
  norm_num

/-- The reflection is not joined to the identity by a jointly continuous family of injective maps
of hyperbolic 3-space. -/
theorem not_exists_family_reflection_id :
    ¬ ∃ H : ℝ → UpperHalfSpace → UpperHalfSpace,
      Continuous (fun q : ℝ × UpperHalfSpace => H q.1 q.2) ∧ (∀ s, Function.Injective (H s)) ∧
        H 0 = reflection ∧ H 1 = id := by
  rintro ⟨H, hH, hinj, h0, h1⟩
  let o : UpperHalfSpace := UpperHalfSpace.mk 0 1 one_pos
  let v : ℝ → ℂ × ℝ := fun s => coords (H s o)
  have hv : Continuous v :=
    UpperHalfSpace.continuous_coords.comp (hH.comp (continuous_id.prodMk continuous_const))
  have hpos : ∀ s, 0 < (v s).2 := fun s => (H s o).t_pos
  have hball : ∀ y ∈ ball ((0 : ℂ), (1 : ℝ)) 1, 0 < y.2 := by
    intro y hy
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt] at hy
    linarith [hy.2.1]
  -- the family, read in coordinates and normalised to fix `(0, 1)`
  let K : ℝ → ℂ × ℝ → ℂ × ℝ := fun s y =>
    (((v s).2)⁻¹ • ((coordinateMap (H s) y).1 - (v s).1),
      ((v s).2)⁻¹ * ((coordinateMap (H s) y).2 - (v s).2))
  have hK : ContinuousOn (fun q : ℝ × (ℂ × ℝ) => K q.1 q.2)
      (Icc (0 : ℝ) 1 ×ˢ (ball ((0 : ℂ), (1 : ℝ)) 1 \ {((0 : ℂ), (1 : ℝ))})) := by
    have hc : ContinuousOn (fun q : ℝ × (ℂ × ℝ) => coordinateMap (H q.1) q.2)
        {q : ℝ × (ℂ × ℝ) | 0 < q.2.2} := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hmk : Continuous fun q : {q : ℝ × (ℂ × ℝ) | 0 < q.2.2} =>
          UpperHalfSpace.mk q.1.2.1 q.1.2.2 q.2 :=
        UpperHalfSpace.isOpenEmbedding_coords.isInducing.continuous_iff.2
          (continuous_snd.comp continuous_subtype_val)
      refine (UpperHalfSpace.continuous_coords.comp (hH.comp
        ((continuous_fst.comp continuous_subtype_val).prodMk hmk))).congr fun q => ?_
      rw [Set.domRestrict_apply, coordinateMap, dif_pos (show 0 < q.1.2.2 from q.2)]
      rfl
    have hc' : ContinuousOn (fun q : ℝ × (ℂ × ℝ) => coordinateMap (H q.1) q.2)
        (Icc (0 : ℝ) 1 ×ˢ (ball ((0 : ℂ), (1 : ℝ)) 1 \ {((0 : ℂ), (1 : ℝ))})) :=
      hc.mono fun q hq => hball q.2 hq.2.1
    have hv2 : ContinuousOn (fun q : ℝ × (ℂ × ℝ) => ((v q.1).2)⁻¹) univ :=
      (((continuous_snd.comp hv).comp continuous_fst).inv₀ fun q => (hpos _).ne').continuousOn
    exact ((hv2.mono (subset_univ _)).smul ((continuous_fst.comp_continuousOn hc').sub
      ((continuous_fst.comp hv).comp continuous_fst).continuousOn)).prodMk
      ((hv2.mono (subset_univ _)).mul ((continuous_snd.comp_continuousOn hc').sub
        ((continuous_snd.comp hv).comp continuous_fst).continuousOn))
  have hval : coordinateMap reflection ((0 : ℂ), (1 : ℝ)) = (0, 1) := by
    rw [coordinateMap, dif_pos one_pos]
    refine Prod.ext ?_ rfl
    exact (reflection_apply_z o).trans (map_zero _)
  have hv0 : v 0 = (0, 1) := by
    have h : v 0 = coordinateMap reflection ((0 : ℂ), (1 : ℝ)) := by
      rw [coordinateMap, dif_pos one_pos]
      show coords (H 0 o) = _
      rw [h0]
    rw [h, hval]
  refine not_isOrientationPreservingAt_reflection (x := ((0 : ℂ), (1 : ℝ))) one_pos
    (isOrientationPreservingAt_of_homotopy ?_ one_pos K hK (fun y hy => ?_) (fun y hy => ?_)
      fun s _ y hy hzero => ?_)
  · have : coordinateMap reflection =ᶠ[𝓝 ((0 : ℂ), (1 : ℝ))] fun y => (conj y.1, y.2) := by
      filter_upwards [ball_mem_nhds _ one_pos] with y hy
      rw [coordinateMap, dif_pos (hball y hy)]
      rfl
    exact ContinuousAt.congr (by fun_prop) this.symm
  · show (_, _) = _
    rw [hv0, hval, show H 0 = ⇑reflection from h0]
    simp only [inv_one, one_smul, one_mul]
    rfl
  · show (_, _) = _
    have hid : coordinateMap (H 1) y = y := by
      rw [coordinateMap, dif_pos (hball y hy.1), h1]
      rfl
    have hv1 : v 1 = (0, 1) := by
      show coords (H 1 o) = _
      rw [h1]
      rfl
    rw [hid, hv1]
    simp only [inv_one, one_smul, one_mul]
    rfl
  · obtain ⟨hz1, hz2⟩ := Prod.mk.inj hzero
    have e1 := sub_eq_zero.1 ((smul_eq_zero.1 hz1).resolve_left (inv_ne_zero (hpos s).ne'))
    have e2 := sub_eq_zero.1 ((mul_eq_zero.1 hz2).resolve_left (inv_ne_zero (hpos s).ne'))
    rw [coordinateMap, dif_pos (hball y hy.1)] at e1 e2
    have := hinj s (UpperHalfSpace.coords_injective
      (Prod.ext e1 e2 : coords (H s (UpperHalfSpace.mk y.1 y.2 (hball y hy.1))) = coords (H s o)))
    exact hy.2 (Prod.ext (congrArg UpperHalfSpace.z this) (congrArg UpperHalfSpace.t this))

/-- A Möbius transformation is conjugate by no homeomorphism of hyperbolic 3-space to an isometry
that reverses the orientation. -/
theorem mem_orientationPreserving_of_conj {F : UpperHalfSpace ≃ₜ UpperHalfSpace}
    {f g : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hf : f ∈ orientationPreserving)
    (hconj : ∀ p, g (F p) = F (f p)) : g ∈ orientationPreserving := by
  obtain ⟨B, rfl⟩ := hf
  obtain ⟨A, hA | hA⟩ := exists_moebius_eq_or_eq_mul_reflection g
  · exact ⟨A, hA.symm⟩
  exfalso
  obtain ⟨a, hac, ha0, ha1⟩ := exists_path_to_one A⁻¹
  obtain ⟨b, hbc, hb0, hb1⟩ := exists_path_to_one B
  let H : ℝ → UpperHalfSpace → UpperHalfSpace :=
    fun s p => moebius (a s) (F (moebius (b s) (F.symm p)))
  have hin : Continuous fun q : ℝ × UpperHalfSpace => moebius (b q.1) (F.symm q.2) :=
    continuous_moebius_apply.comp
      (f := fun q : ℝ × UpperHalfSpace => (b q.1, F.symm q.2))
      ((hbc.comp continuous_fst).prodMk (F.symm.continuous.comp continuous_snd))
  have hHc : Continuous fun q : ℝ × UpperHalfSpace => H q.1 q.2 :=
    continuous_moebius_apply.comp
      (f := fun q : ℝ × UpperHalfSpace => (a q.1, F (moebius (b q.1) (F.symm q.2))))
      ((hac.comp continuous_fst).prodMk (F.continuous.comp hin))
  have hHi : ∀ s, Function.Injective (H s) := fun s _ _ h =>
    F.symm.injective ((moebius (b s)).injective (F.injective ((moebius (a s)).injective h)))
  have hH0 : H 0 = reflection := funext fun p => by
    have h1 : F (moebius B (F.symm p)) = g p := by rw [← hconj, F.apply_symm_apply]
    show moebius (a 0) (F (moebius (b 0) (F.symm p))) = _
    rw [ha0, hb0, h1, hA, map_inv, IsometryEquiv.mul_apply, IsometryEquiv.inv_apply_self]
  have hH1 : H 1 = id := funext fun p => by
    show moebius (a 1) (F (moebius (b 1) (F.symm p))) = p
    rw [ha1, hb1, map_one]
    exact F.apply_symm_apply p
  exact not_exists_family_reflection_id ⟨H, hHc, hHi, hH0, hH1⟩

namespace CompleteStructure

variable {X : Type*} [TopologicalSpace X]

/-- If the group of one complete hyperbolic structure on a space consists of Möbius
transformations, then so does the group of every complete hyperbolic structure on it. -/
theorem Γ_le_orientationPreserving_of_le {S₀ : CompleteStructure X}
    (h : S₀.Γ ≤ orientationPreserving) (S : CompleteStructure X) :
    S.Γ ≤ orientationPreserving := by
  intro g hg
  have hc₀ := S₀.proj_isQuotientCoveringMap
  have hc := S.proj_isQuotientCoveringMap
  let o : UpperHalfSpace := UpperHalfSpace.mk 0 1 one_pos
  obtain ⟨q, hq⟩ := hc.surjective (S₀.proj o)
  obtain ⟨F, hF, -⟩ :=
    hc₀.isCoveringMap.exists_homeomorph_of_simplyConnected hc.isCoveringMap o q hq.symm
  have hF' : ∀ p, S.proj (F p) = S₀.proj p := congrFun hF
  have hdeck : ∀ p, S₀.proj (F.symm (g (F p))) = S₀.proj p := fun p => by
    rw [← hF', F.apply_symm_apply, ← hF' p]
    exact hc.apply_eq_iff_mem_orbit.2 ⟨⟨g, hg⟩, rfl⟩
  obtain ⟨f, hf⟩ := hc₀.apply_eq_iff_mem_orbit.1 (hdeck o)
  refine mem_orientationPreserving_of_conj (F := F) (h f.2) fun p => ?_
  have heq : (fun p => F.symm (g (F p))) = fun p => (f : UpperHalfSpace ≃ᵢ UpperHalfSpace) p :=
    hc₀.isCoveringMap.eq_of_comp_eq (F.symm.continuous.comp (g.continuous.comp F.continuous))
      f.1.continuous (funext fun p => (hdeck p).trans
        (hc₀.apply_eq_iff_mem_orbit.2 ⟨f, rfl⟩).symm) o hf.symm
  rw [← congrFun heq p, F.apply_symm_apply]

/-- On a space with an oriented atlas, charts into `ℂ × ℝ` whose changes have local degree one,
the group of every complete hyperbolic structure consists of Möbius transformations. -/
theorem Γ_le_orientationPreserving_of_oriented [ChartedSpace (ℂ × ℝ) X]
    (hX : ∀ e ∈ atlas (ℂ × ℝ) X, ∀ e' ∈ atlas (ℂ × ℝ) X, ∀ x ∈ e.source ∩ e'.source,
      IsOrientationPreservingAt (fun w => e' (e.symm w)) (e x))
    (S : CompleteStructure X) : S.Γ ≤ orientationPreserving := by
  intro g hg
  obtain ⟨A, hA | hA⟩ := exists_moebius_eq_or_eq_mul_reflection g
  · exact ⟨A, hA.symm⟩
  exfalso
  have hp := S.proj_isQuotientCoveringMap
  have hloc := hp.isCoveringMap.isLocalHomeomorph
  let o : UpperHalfSpace := UpperHalfSpace.mk 0 1 one_pos
  -- the projection in coordinates
  let ψ : ℂ × ℝ → X := fun y =>
    if h : 0 < y.2 then S.proj (UpperHalfSpace.mk y.1 y.2 h) else S.proj o
  have hψ : ∀ p, ψ (coords p) = S.proj p := fun p => dif_pos p.t_pos
  have hU : IsOpen {y : ℂ × ℝ | 0 < y.2} := isOpen_lt continuous_const continuous_snd
  have hmk : ∀ y : ℂ × ℝ, 0 < y.2 → ∃ p, coords p = y := fun y hy =>
    ⟨UpperHalfSpace.mk y.1 y.2 hy, rfl⟩
  have hψc : ∀ y : ℂ × ℝ, 0 < y.2 → ContinuousAt ψ y := by
    intro y hy
    obtain ⟨p, rfl⟩ := hmk y hy
    rw [← UpperHalfSpace.isOpenEmbedding_coords.continuousAt_iff,
      show ψ ∘ coords = S.proj from funext hψ]
    exact hp.continuous.continuousAt
  have hinj : ∀ y : ℂ × ℝ, 0 < y.2 → ∃ W ∈ 𝓝 y, W ⊆ {y | 0 < y.2} ∧ InjOn ψ W := by
    intro y hy
    obtain ⟨p, rfl⟩ := hmk y hy
    obtain ⟨e, hpe, he⟩ := hloc p
    refine ⟨coords '' e.source, UpperHalfSpace.isOpenEmbedding_coords.isOpenMap.image_mem_nhds
      (e.open_source.mem_nhds hpe), ?_, ?_⟩
    · rintro _ ⟨q, -, rfl⟩
      exact q.t_pos
    · rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ h
      rw [hψ, hψ, he] at h
      rw [e.injOn hq hq' h]
  obtain ⟨e, hoe, he⟩ := hloc o
  let e₀ := chartAt (ℂ × ℝ) (S.proj o)
  have hq0 : S.proj o ∈ e₀.source := mem_chart_source _ _
  let x₀ := coords o
  let σ : ℂ × ℝ → ℂ × ℝ := fun w => coords (e.symm (e₀.symm w))
  let q := e₀ (S.proj o)
  have hot : e o = S.proj o := (congrFun he o).symm
  have hq' : e₀.symm q = S.proj o := e₀.left_inv hq0
  have hσq : σ q = x₀ := by
    show coords (e.symm (e₀.symm q)) = coords o
    rw [hq', ← hot, e.left_inv hoe]
  have hnear : ∀ᶠ w in 𝓝 q, w ∈ e₀.target ∧ e₀.symm w ∈ e.target := by
    refine (e₀.open_target.eventually_mem (e₀.map_source hq0)).and
      ((e₀.continuousAt_symm (e₀.map_source hq0)).eventually ?_)
    rw [hq', ← hot]
    exact e.open_target.eventually_mem (e.map_source hoe)
  have hσc : ∀ᶠ w in 𝓝 q, ContinuousAt σ w := by
    filter_upwards [hnear] with w hw
    exact UpperHalfSpace.continuous_coords.continuousAt.comp
      ((e.continuousAt_symm hw.2).comp (e₀.continuousAt_symm hw.1))
  have hr : ∀ᶠ w in 𝓝 q, e₀ (ψ (σ w)) = w := by
    filter_upwards [hnear] with w hw
    show e₀ (ψ (coords _)) = w
    rw [hψ, he, e.right_inv hw.2, e₀.right_inv hw.1]
  have hl : ∀ᶠ y in 𝓝 x₀, σ (e₀ (ψ y)) = y ∧ 0 < y.2 ∧ ψ y ∈ e₀.source := by
    have hs : ∀ᶠ y in 𝓝 x₀, ψ y ∈ e₀.source := (hψc x₀ o.t_pos).eventually
      (e₀.open_source.eventually_mem (show ψ (coords o) ∈ _ by rwa [hψ]))
    filter_upwards [hs, UpperHalfSpace.isOpenEmbedding_coords.isOpenMap.image_mem_nhds
      (e.open_source.mem_nhds hoe)] with y hy hy'
    obtain ⟨p, hp', rfl⟩ := hy'
    refine ⟨?_, p.t_pos, hy⟩
    show coords (e.symm (e₀.symm (e₀ (ψ (coords p))))) = coords p
    rw [hψ] at hy
    rw [hψ, e₀.left_inv hy, he, e.left_inv hp']
  -- the germ at `y` of the projection, compared with the germ at `x₀`
  let germ : OpenPartialHomeomorph X (ℂ × ℝ) → ℂ × ℝ → ℂ × ℝ → ℂ × ℝ :=
    fun c y w => c (ψ (y + (σ w - x₀)))
  have hgermq : ∀ c y, germ c y q = c (ψ y) := fun c y => by
    show c (ψ (y + (σ q - x₀))) = _
    rw [hσq, sub_self, add_zero]
  have hshift : ∀ y, ∀ᶠ w in 𝓝 q, ContinuousAt (fun w => y + (σ w - x₀)) w := fun y =>
    hσc.mono fun w hw => continuousAt_const.add (hw.sub continuousAt_const)
  have hchange : ∀ y : ℂ × ℝ, 0 < y.2 → ∀ c ∈ atlas (ℂ × ℝ) X, ∀ c' ∈ atlas (ℂ × ℝ) X,
      ψ y ∈ c.source → ψ y ∈ c'.source → IsOrientationPreservingAt (germ c y) q →
        IsOrientationPreservingAt (germ c' y) q := by
    intro y hy c hc c' hc' hyc hyc' h
    have h1 : IsOrientationPreservingAt (fun w => c' (c.symm w)) (germ c y q) := by
      rw [hgermq]
      exact hX c hc c' hc' _ ⟨hyc, hyc'⟩
    refine (h1.comp h).congr ?_
    have h2 : ContinuousAt (fun w => ψ (y + (σ w - x₀))) q := by
      refine ContinuousAt.comp (g := ψ) ?_ (hshift y).self_of_nhds
      rw [hσq, sub_self, add_zero]
      exact hψc y hy
    have h3 : ψ (y + (σ q - x₀)) ∈ c.source := by rwa [hσq, sub_self, add_zero]
    filter_upwards [h2 (c.open_source.mem_nhds h3)] with w hw
    show c' (c.symm (c (ψ (y + (σ w - x₀))))) = c' (ψ (y + (σ w - x₀)))
    rw [c.left_inv hw]
  -- the comparison is locally constant along a segment
  let γ : unitInterval → ℂ × ℝ := fun s => (1 - (s : ℝ)) • x₀ + (s : ℝ) • coords (g o)
  have hγc : Continuous γ := by fun_prop
  have hγU : ∀ s, 0 < (γ s).2 := fun s => by
    have hconv : Convex ℝ {y : ℂ × ℝ | 0 < y.2} :=
      convex_halfSpace_gt (LinearMap.snd ℝ ℂ ℝ).isLinear 0
    exact hconv (show x₀ ∈ _ from o.t_pos) (show coords (g o) ∈ _ from (g o).t_pos)
      (sub_nonneg.2 s.2.2) s.2.1 (by ring)
  let T : unitInterval → Prop := fun s =>
    IsOrientationPreservingAt (germ (chartAt (ℂ × ℝ) (ψ (γ s))) (γ s)) q
  have hT : IsLocallyConstant T := by
    refine (IsLocallyConstant.iff_eventually_eq T).2 fun s₀ => ?_
    let c := chartAt (ℂ × ℝ) (ψ (γ s₀))
    obtain ⟨W, hW, hWU, hWi⟩ := hinj _ (hγU s₀)
    obtain ⟨r, hr0, hrW⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hW
      ((hψc _ (hγU s₀)) (c.open_source.mem_nhds (mem_chart_source _ _))))
    -- moving the centre inside the ball does not change the comparison
    have hmove : ∀ y ∈ ball (γ s₀) (r / 2), ∀ y' ∈ ball (γ s₀) (r / 2),
        IsOrientationPreservingAt (germ c y) q → IsOrientationPreservingAt (germ c y') q := by
      intro y hy y' hy' h
      have hev : ∀ᶠ w in 𝓝 q, ContinuousAt σ w ∧ ‖σ w - x₀‖ < r / 2 ∧ e₀ (ψ (σ w)) = w := by
        refine hσc.and (Filter.Eventually.and ?_ hr)
        have : Tendsto (fun w => ‖σ w - x₀‖) (𝓝 q) (𝓝 0) := by
          have := ((hσc.self_of_nhds).sub (continuousAt_const (y := x₀))).norm
          simpa [ContinuousAt, hσq] using this
        exact this.eventually (gt_mem_nhds (by linarith))
      obtain ⟨ε, hε, hεb⟩ := Metric.eventually_nhds_iff.1 hev
      have hmem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v : ℂ × ℝ, ‖v‖ < r / 2 →
          (1 - s) • y' + s • y + v ∈ ball (γ s₀) r := by
        intro s hs v hv
        have := (convex_ball (γ s₀) (r / 2)) hy' hy (sub_nonneg.2 hs.2) hs.1 (by ring)
        rw [mem_ball, dist_eq_norm] at this ⊢
        calc ‖(1 - s) • y' + s • y + v - γ s₀‖
            = ‖((1 - s) • y' + s • y - γ s₀) + v‖ := by congr 1; abel
          _ ≤ ‖(1 - s) • y' + s • y - γ s₀‖ + ‖v‖ := norm_add_le _ _
          _ < r := by linarith
      have hcψ : ContinuousOn (fun z => c (ψ z)) (ball (γ s₀) r) := fun z hz =>
        (ContinuousAt.comp (c.continuousAt (hrW hz).2)
          (hψc z (hWU (hrW hz).1))).continuousWithinAt
      refine isOrientationPreservingAt_of_deformation h ?_ hε
        (fun s w => c (ψ ((1 - s) • y' + s • y + (σ w - x₀))) -
          c (ψ ((1 - s) • y' + s • y))) ?_ (fun w _ => by simp [germ, hσq])
        (fun w _ => by simp [germ, hσq]) fun s hs w hw hzero => ?_
      · have h2 : y' + (σ q - x₀) ∈ ball (γ s₀) r := by
          rw [hσq, sub_self, add_zero]
          exact ball_subset_ball (by linarith) hy'
        exact (hcψ.continuousAt (isOpen_ball.mem_nhds h2)).comp (f := fun w => y' + (σ w - x₀))
          (hshift y').self_of_nhds
      · have hσon : ContinuousOn σ (ball q ε) := fun w hw =>
          (hεb (mem_ball.1 hw)).1.continuousWithinAt
        have hline : Continuous fun z : ℝ × (ℂ × ℝ) => (1 - z.1) • y' + z.1 • y := by fun_prop
        refine ContinuousOn.sub (hcψ.comp (hline.continuousOn.add
          ((hσon.comp continuousOn_snd fun z hz => hz.2.1).sub continuousOn_const)) ?_)
          (hcψ.comp hline.continuousOn ?_)
        · exact fun z hz => hmem z.1 hz.1 _ (hεb (mem_ball.1 hz.2.1)).2.1
        · intro z hz
          have := hmem z.1 hz.1 0 (by rw [norm_zero]; linarith)
          rwa [add_zero] at this
      · have hm0 := hmem s hs 0 (by rw [norm_zero]; linarith)
        rw [add_zero] at hm0
        have hm1 := hmem s hs _ (hεb (mem_ball.1 hw.1)).2.1
        have h2 := hWi (hrW hm1).1 (hrW hm0).1
          (c.injOn (hrW hm1).2 (hrW hm0).2 (sub_eq_zero.1 hzero))
        rw [add_eq_left, sub_eq_zero] at h2
        refine hw.2 ?_
        rw [mem_singleton_iff, ← (hεb (mem_ball.1 hw.1)).2.2, h2]
        show e₀ (ψ (coords o)) = q
        rw [hψ]
    filter_upwards [hγc.continuousAt.preimage_mem_nhds
      (ball_mem_nhds (γ s₀) (by linarith : (0 : ℝ) < r / 2))] with s hs
    have hsW := hrW (ball_subset_ball (by linarith) hs)
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · exact hmove _ hs _ (mem_ball_self (by linarith)) (hchange _ (hγU s) _
        (chart_mem_atlas _ _) _ (chart_mem_atlas _ _) (mem_chart_source _ _) hsW.2 h)
    · exact hchange _ (hγU s) _ (chart_mem_atlas _ _) _ (chart_mem_atlas _ _) hsW.2
        (mem_chart_source _ _) (hmove _ (mem_ball_self (by linarith)) _ hs h)
  have hT0 : T 0 := by
    have hγ0 : γ 0 = x₀ := by simp [γ]
    show IsOrientationPreservingAt (germ (chartAt (ℂ × ℝ) (ψ (γ 0))) (γ 0)) q
    rw [hγ0, hψ]
    refine (isOrientationPreservingAt_id q).congr ?_
    filter_upwards [hr] with w hw
    show w = e₀ (ψ (x₀ + (σ w - x₀)))
    rw [add_sub_cancel, hw]
  have hT1 : T 1 := hT.apply_eq_of_preconnectedSpace 0 1 ▸ hT0
  -- the covering transformation `g⁻¹` at the end of the segment, read in coordinates
  have hgp : ∀ p, S.proj (g⁻¹ p) = S.proj p := fun p =>
    hp.apply_eq_iff_mem_orbit.2 ⟨⟨g⁻¹, inv_mem hg⟩, rfl⟩
  let x₁ := coords (g o)
  let k : ℂ × ℝ → ℂ × ℝ := fun y => coordinateMap ⇑g⁻¹ (x₁ + (y - x₀))
  have hk0 : k x₀ = x₀ := by
    show coordinateMap _ (x₁ + (x₀ - x₀)) = _
    rw [sub_self, add_zero, coordinateMap_coords, IsometryEquiv.inv_apply_self]
  have hkc : ContinuousAt k x₀ := by
    refine ContinuousAt.comp (g := coordinateMap ⇑g⁻¹) ?_ (by fun_prop)
    rw [sub_self, add_zero]
    exact continuousAt_coordinateMap g⁻¹.continuous (g o).t_pos
  have hψk : ∀ᶠ y in 𝓝 x₀, ψ (k y) = ψ (x₁ + (y - x₀)) := by
    have h1 : ContinuousAt (fun y => x₁ + (y - x₀)) x₀ := by fun_prop
    filter_upwards [h1 (hU.mem_nhds (show x₁ + (x₀ - x₀) ∈ _ by
      rw [sub_self, add_zero]; exact (g o).t_pos))] with y hy
    obtain ⟨p, hp'⟩ := hmk _ hy
    change coords p = x₁ + (y - x₀) at hp'
    show ψ (coordinateMap _ (x₁ + (y - x₀))) = _
    rw [← hp', coordinateMap_coords, hψ, hψ, hgp]
  have hf : IsOrientationPreservingAt (fun w => e₀ (ψ (k (σ w)))) q := by
    have hγ1 : γ 1 = x₁ := by simp [γ, x₁]
    have h1 : IsOrientationPreservingAt (germ (chartAt (ℂ × ℝ) (ψ (γ 1))) (γ 1)) q := hT1
    rw [hγ1, show ψ x₁ = S.proj o by
      show ψ (coords (g o)) = _
      rw [hψ, ← hgp, IsometryEquiv.inv_apply_self]] at h1
    refine h1.congr ?_
    have h2 : Tendsto σ (𝓝 q) (𝓝 x₀) := hσq ▸ hσc.self_of_nhds
    filter_upwards [h2.eventually hψk] with w hw
    show e₀ (ψ (x₁ + (σ w - x₀))) = _
    rw [hw]
  have hk : IsOrientationPreservingAt k x₀ := by
    have h1 := hf.conj_of_leftInverse (h := σ) (h' := fun y => e₀ (ψ y))
      (by show e₀ (ψ (k (σ q))) = q; rw [hσq, hk0]; show e₀ (ψ (coords o)) = q; rw [hψ])
      hr (by rw [hσq]; exact hl.mono fun y hy => hy.1) hσc
      (by
        rw [hσq]
        filter_upwards [hl] with y hy
        exact (e₀.continuousAt hy.2.2).comp (hψc y hy.2.1))
    rw [hσq] at h1
    refine h1.congr ?_
    have h2 : Tendsto k (𝓝 x₀) (𝓝 x₀) := by
      have := hkc.tendsto
      rwa [hk0] at this
    filter_upwards [hl, h2.eventually hl] with y hy hky
    show σ (e₀ (ψ (k (σ (e₀ (ψ y)))))) = k y
    rw [hy.1, hky.1]
  have hG : IsOrientationPreservingAt (coordinateMap ⇑g⁻¹) x₁ := by
    have h1 : IsOrientationPreservingAt k ((fun z => z + (x₀ - x₁)) x₁) := by
      simpa using hk
    refine (IsOrientationPreservingAt.comp (g := fun z => z + (x₀ - x₁)) h1
      (isOrientationPreservingAt_add_right (x₀ - x₁) x₁)).congr (.of_forall fun z => ?_)
    show coordinateMap _ (x₁ + (z + (x₀ - x₁) - x₀)) = _
    congr 1
    abel
  -- so the reflection would have local degree one
  obtain ⟨u, hu⟩ : ∃ u, moebius A u = g o := ⟨_, IsometryEquiv.apply_symm_apply _ _⟩
  have hM := isOrientationPreservingAt_moebius A (x := coords u) u.t_pos
  refine not_isOrientationPreservingAt_reflection (x := coords u) u.t_pos
    ((IsOrientationPreservingAt.comp (k := coordinateMap ⇑g⁻¹) (g := coordinateMap (moebius A))
      ?_ hM).congr ?_)
  · exact (show coordinateMap (moebius A) (coords u) = x₁ by
      rw [coordinateMap_coords, hu]) ▸ hG
  · filter_upwards [hU.mem_nhds (show coords u ∈ {y : ℂ × ℝ | 0 < y.2} from u.t_pos)] with y hy
    obtain ⟨p, rfl⟩ := hmk y hy
    show coordinateMap _ (coordinateMap _ (coords p)) = _
    rw [coordinateMap_coords, coordinateMap_coords, coordinateMap_coords]
    congr 1
    have hinv : reflection⁻¹ = reflection := inv_eq_of_mul_eq_one_right reflection_mul_reflection
    rw [hA, _root_.mul_inv_rev, IsometryEquiv.mul_apply, IsometryEquiv.inv_apply_self, hinv]

/-- If a space embeds as an open subset into `ℂ × ℝ`, as the complement of a knot in the 3-sphere
does, then the group of every complete hyperbolic structure on it consists of Möbius
transformations. -/
theorem Γ_le_orientationPreserving_of_isOpenEmbedding {j : X → ℂ × ℝ}
    (hj : Topology.IsOpenEmbedding j) (S : CompleteStructure X) :
    S.Γ ≤ orientationPreserving := by
  have : Nonempty X := ⟨S.proj (UpperHalfSpace.mk 0 1 one_pos)⟩
  let _ : ChartedSpace (ℂ × ℝ) X := hj.singletonChartedSpace
  refine Γ_le_orientationPreserving_of_oriented (fun c hc c' hc' x hx => ?_) S
  have hcc : c' = c := (show c' = hj.toOpenPartialHomeomorph j from hc').trans
    (show c = hj.toOpenPartialHomeomorph j from hc).symm
  subst hcc
  refine (isOrientationPreservingAt_id (c' x)).congr ?_
  filter_upwards [c'.open_target.mem_nhds (c'.map_source hx.1)] with w hw
  exact (c'.right_inv hw).symm

end CompleteStructure

end Hyperbolic
