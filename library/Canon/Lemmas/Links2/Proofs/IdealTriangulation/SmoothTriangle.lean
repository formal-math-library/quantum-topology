/-
The disc with three marked points as a smooth ideal triangle.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Links2.Proofs.IdealTriangulation.Punctured
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Canon.Lemmas.QuantumTrace.Components.Restrict
import Canon.Other.Proofs.Lemmas.Manifold.DiscTriangulation.Polygons
import Canon.Other.Proofs.Lemmas.Manifold.OpensOrientation
import Canon.Other.Proofs.Lemmas.Manifold.SmoothDisc.Curves
import Canon.Surface.IdealTriangulation.Smooth

/-!
# The disc with three marked points is a smooth ideal triangle

The closed disc with three marked points on its boundary is triangulated by one triangle
(`Canon.triangleTriangulation`).  Its characteristic map is smooth with positive Jacobian on the
whole closed triangle without its vertices, the sides included.  So the disc without the marked
points has a smooth ideal triangulation in the official sense, with this triangle as its only face.

## Main results

* `Published2.Links.SmoothTriangle.isSmooth_of_plane`: a triangulation of a marked disc is smooth
  when its faces are given by smooth maps of the plane with positive Jacobian.
* `Published2.Links.SmoothTriangle.exists_isSmooth_triangle`: the triangulation with one face.
-/

open Canon Canon.SmoothDisc Set
open Surface (idealTriangle planeToTriangle)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Links.SmoothTriangle

/-! ### Maps of the plane into the disc -/

section Disc

variable {γ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
  {s : Set (EuclideanSpace ℝ (Fin 2))} {t : EuclideanSpace ℝ (Fin 2)}

/-- A smooth map of the plane is smooth as a map into the disc on every set that it sends into the
disc. -/
theorem contMDiffWithinAt_clamp (hγ : ContDiffAt ℝ ∞ γ t) (hb : ∀ u ∈ s, ‖γ u‖ ≤ 1) (ht : t ∈ s) :
    ContMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ (clamp ∘ γ) s t := by
  have he := clamp_comp_eventuallyEq hb ht hγ.continuousAt.continuousWithinAt
  have h := contDiffAt_chartFun (n := ∞) (mem_chartDomain_chartIndex (clamp (γ t)))
  rw [val_clamp (hb t ht)] at h
  exact contMDiffWithinAt_iff_target.2 ⟨(continuous_clamp.continuousAt.comp
    hγ.continuousAt).continuousWithinAt, (h.comp t hγ).contDiffWithinAt.contMDiffWithinAt
      |>.congr_of_eventuallyEq he (he.self_of_nhdsWithin ht)⟩

/-- The differential of a map of the plane into the disc is read in the chart. -/
theorem hasMFDerivWithinAt_clamp (hγ : DifferentiableAt ℝ γ t) (hb : ∀ u ∈ s, ‖γ u‖ ≤ 1)
    (ht : t ∈ s) : HasMFDerivWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) (clamp ∘ γ) s t
      ((chartJac (clamp (γ t))).comp (fderiv ℝ γ t)) := by
  have he := clamp_comp_eventuallyEq hb ht hγ.continuousAt.continuousWithinAt
  have h := (hasUnitJacobian_chartFun (mem_chartDomain_chartIndex (clamp (γ t)))).1.hasFDerivAt
  rw [val_clamp (hb t ht)] at h
  refine ⟨(continuous_clamp.continuousAt.comp hγ.continuousAt).continuousWithinAt, ?_⟩
  have h' := ((h.comp t hγ.hasFDerivAt).hasFDerivWithinAt (s := s)).congr_of_eventuallyEq he
    (he.self_of_nhdsWithin ht)
  simp only [writtenInExtChartAt, chartJac, val_clamp (hb t ht), Function.comp_def,
    mfld_simps] at h' ⊢
  exact h'

/-- A map into an open subset of a surface has a differential exactly when it has it as a map into
the surface. -/
theorem hasMFDerivWithinAt_opens {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] {U : TopologicalSpace.Opens M}
    {g : EuclideanSpace ℝ (Fin 2) → U}
    {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)} :
    HasMFDerivWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) g s t L ↔
      HasMFDerivWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) (fun p => (g p : M)) s t L :=
  and_congr Topology.IsInducing.subtypeVal.continuousWithinAt_iff Iff.rfl

/-- Two vectors of the plane with positive determinant are a basis that gives the standard
orientation. -/
theorem exists_basis {v w : EuclideanSpace ℝ (Fin 2)} (h : 0 < cross v w) :
    ∃ b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)), (∀ i, b i = ![v, w] i) ∧
      (b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)).orientation =
        euclideanOrientation 2 := by
  let b := basisOfLinearIndependentOfCardEqFinrank (linearIndependent_of_cross h.ne') (by simp)
  have hb : ⇑b = ![v, w] := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  refine ⟨b, congrFun hb, ((isPositiveFrame_basis_iff _ _).1 ?_).symm⟩
  rw [Module.Basis.coe_reindex, hb]
  exact (isPositiveFrame_euclideanOrientation v w).2 h

/-- An ideal triangulation of a marked disc is smooth when its faces are given by maps of the plane
that are smooth with positive Jacobian on the closed triangle without its vertices. -/
theorem isSmooth_of_plane {P : Finset SmoothDisc} {F E : Type*}
    (τ : Surface.IdealTriangulation (discSurface P).punctured F E)
    (γ : F → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hb : ∀ f, ∀ p ∈ planeToTriangle ⁻¹' idealTriangle, ‖γ f p‖ ≤ 1)
    (hτ : ∀ f p (hp : planeToTriangle p ∈ idealTriangle),
      (τ.faceMap f ⟨planeToTriangle p, hp⟩ : (discSurface P).carrier) = clamp (γ f p))
    (hγ : ∀ f, ∀ p ∈ planeToTriangle ⁻¹' idealTriangle, ContDiffAt ℝ ∞ (γ f) p)
    (hJ : ∀ f, ∀ p ∈ planeToTriangle ⁻¹' idealTriangle,
      0 < cross (fderiv ℝ (γ f) p (EuclideanSpace.single 0 1))
        (fderiv ℝ (γ f) p (EuclideanSpace.single 1 1))) :
    τ.IsSmooth (𝓡∂ 2) (Manifold.Orientation.ofOther (discSurface P).puncturedOrientation) := by
  classical
  refine ⟨finrank_euclideanSpace_fin, fun f => ?_⟩
  let g (p : EuclideanSpace ℝ (Fin 2)) : (discSurface P).punctured :=
    if hp : planeToTriangle p ∈ idealTriangle then τ.faceMap f ⟨_, hp⟩ else
      τ.faceMap f ⟨_, Surface.sideAt_mem 0 (one_half_pos (α := ℝ)) one_half_lt_one⟩
  have hg p (hp : planeToTriangle p ∈ idealTriangle) : g p = τ.faceMap f ⟨_, hp⟩ := dif_pos hp
  have he : EqOn (fun p => (g p : (discSurface P).carrier)) (clamp ∘ γ f)
      (planeToTriangle ⁻¹' idealTriangle) :=
    fun p hp => (congrArg Subtype.val (hg p hp)).trans (hτ f p hp)
  refine ⟨g, hg, fun p hp => Manifold.contMDiffWithinAt_opens_iff.2
    ((contMDiffWithinAt_clamp (hγ f p hp) (hb f) hp).congr he (he hp)), fun p hp => ?_⟩
  have hd := (hasMFDerivWithinAt_opens (U := (discSurface P).punctured)).2
    ((hasMFDerivWithinAt_clamp ((hγ f p hp).differentiableAt (by simp)) (hb f) hp)
      |>.congr_of_eventuallyEq (he.eventuallyEq_of_mem self_mem_nhdsWithin) (he hp))
  obtain ⟨b, hb, ho⟩ := exists_basis
    ((hJ f p hp).trans_eq (cross_chartJac (clamp (γ f p)) _ _).symm)
  refine ⟨b, fun i => ?_, ho.trans ?_⟩
  · rw [hd.mfderivWithin (Surface.uniqueDiffOn_planeTriangle.uniqueMDiffOn p hp)]
    fin_cases i <;> exact hb _
  · exact ((discSurface P).orientation.orient_restrict (discSurface P).punctured (g p)).symm

end Disc

/-! ### The characteristic map up to the sides -/

section Face

variable {v : EuclideanSpace ℝ (Fin 2)}

/-- The denominator in the characteristic map is positive away from the vertices. -/
theorem height_denom_pos (hv : planeToTriangle v ∈ idealTriangle) :
    0 < v 1 + 4 * v 0 * (1 - v 0 - v 1) := by
  have h0 : 0 ≤ v 0 := hv.1.1 1
  have h1 : 0 ≤ v 1 := hv.1.1 2
  have h2 : 0 ≤ 1 - v 0 - v 1 := hv.1.1 0
  rcases h1.lt_or_eq with h | h
  · positivity
  · have h3 : 0 < v 0 := h0.lt_of_ne fun e => hv.2 0 (show 1 - v 0 - v 1 = 1 by linarith)
    have h4 : 0 < 1 - v 0 - v 1 := h2.lt_of_ne fun e => hv.2 1 (show v 0 = 1 by linarith)
    positivity

/-- Away from the vertices the abscissa of the characteristic map is not at an end. -/
theorem abscissa_sq_lt (hv : planeToTriangle v ∈ idealTriangle) : faceX v ^ 2 < 1 := by
  have h1 : 0 ≤ v 1 := hv.1.1 2
  have h2 : 0 ≤ 1 - v 0 - v 1 := hv.1.1 0
  have h3 : v 0 < 1 := Surface.idealTriangle_lt_one hv 1
  have h4 : 1 - v 0 - v 1 < 1 := Surface.idealTriangle_lt_one hv 0
  have h5 : 0 ≤ v 0 := hv.1.1 1
  rw [sq_lt_one_iff_abs_lt_one, abs_lt, faceX]
  constructor <;> linarith

/-- The characteristic map is smooth away from the vertices. -/
theorem contDiffAt_face (hv : planeToTriangle v ∈ idealTriangle) {n : ℕ∞ω} :
    ContDiffAt ℝ n (faceCore 2 (-1)) v := by
  have h₀ : ContDiffAt ℝ n (fun v : EuclideanSpace ℝ (Fin 2) => v 0) v :=
    (contDiff_piLp_apply 2 (i := 0)).contDiffAt
  have h₁ : ContDiffAt ℝ n (fun v : EuclideanSpace ℝ (Fin 2) => v 1) v :=
    (contDiff_piLp_apply 2 (i := 1)).contDiffAt
  have hX : ContDiffAt ℝ n faceX v := ((contDiffAt_const.mul h₀).add h₁).sub contDiffAt_const
  exact contDiffAt_planePoint hX (((contDiffAt_const.sub (hX.pow 2)).sqrt
    (by linarith [abscissa_sq_lt hv])).mul ((contDiffAt_const.mul (h₁.div (h₁.add
      ((contDiffAt_const.mul h₀).mul ((contDiffAt_const.sub h₀).sub h₁)))
        (height_denom_pos hv).ne')).add contDiffAt_const))

/-- The characteristic map has a positive Jacobian away from the vertices. -/
theorem jacobian_face_pos (hv : planeToTriangle v ∈ idealTriangle) :
    0 < cross (fderiv ℝ (faceCore 2 (-1)) v (EuclideanSpace.single 0 1))
      (fderiv ℝ (faceCore 2 (-1)) v (EuclideanSpace.single 1 1)) := by
  have hL := ((contDiffAt_face hv (n := 1)).differentiableAt one_ne_zero).hasFDerivAt
  set L := fderiv ℝ (faceCore 2 (-1)) v
  let P (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hx (i : Fin 2) : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) => v i) (P i) v :=
    (P i).hasFDerivAt
  have hD := height_denom_pos hv
  have hs := abscissa_sq_lt hv
  have hX : HasFDerivAt faceX _ v := (((hx 0).const_mul 2).add (hx 1)).sub_const 1
  have hU : HasFDerivAt faceParam _ v := ((hx 1).mul ((hasDerivAt_inv hD.ne').comp_hasFDerivAt v
    ((hx 1).add (((hx 0).const_mul 4).mul (((hx 0).const_sub 1).sub (hx 1))))))
      |>.congr_of_eventuallyEq (.of_forall fun _ => div_eq_mul_inv _ _)
  have hY := (((hX.pow 2).const_sub 1).sqrt (by linarith)).mul ((hU.const_mul 2).add_const (-1))
  have e0 w : L w 0 = _ := DFunLike.congr_fun (((P 0).hasFDerivAt.comp v hL).unique hX) w
  have e1 w : L w 1 = _ := DFunLike.congr_fun (((P 1).hasFDerivAt.comp v hL).unique hY) w
  have h0 : 0 ≤ v 0 := hv.1.1 1
  have h1 : 0 ≤ v 1 := hv.1.1 2
  have h2 : 0 ≤ 1 - v 0 - v 1 := hv.1.1 0
  have h3 : 0 < 2 * (v 0 * (1 - v 0 - v 1)) + v 1 * (1 - v 1) := by
    rcases h1.lt_or_eq with h | h
    · have h1' : v 1 < 1 := Surface.idealTriangle_lt_one hv 2
      exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos h (by linarith))
    · rw [← h] at hD ⊢
      linarith
  rw [cross, e0, e0, e1, e1]
  simp [P]
  rw [← sub_pos]
  have hr : 0 < √(1 - faceX v ^ 2) := Real.sqrt_pos.2 (by linarith)
  generalize √(1 - faceX v ^ 2) = r at hr ⊢
  set D := v 1 + 4 * v 0 * (1 - v 0 - v 1) with hDe
  refine lt_of_lt_of_eq
    (b := 8 * r * (2 * (v 0 * (1 - v 0 - v 1)) + v 1 * (1 - v 1)) / D ^ 2) ?_ ?_
  · positivity
  · field_simp
    rw [hDe]
    ring

/-- For the turn by zero the map of the plane is the map before the turn. -/
theorem facePath_zero (α β : ℝ) : facePath 0 α β = faceCore α β := funext fun v =>
  plane_ext (by simp [facePath, turn, planeTurn_apply, turnCos_zero, turnSin_zero])
    (by simp [facePath, turn, planeTurn_apply, turnCos_zero, turnSin_zero])

end Face

/-! ### The triangulation -/

/-- The side `k` of the standard triangle in coordinates. -/
theorem sidePath_eq (k : Fin 3) (s : ℝ) :
    sidePath k s = ![planePoint s 0, planePoint (1 - s) s, planePoint 0 (1 - s)] k := by
  fin_cases k <;> exact plane_ext (by simp [sidePath, stdTriangleVertex])
    (by simp [sidePath, stdTriangleVertex])

/-- The face of the disc with three marked points follows the parameters of the edges. -/
theorem face_sidePath {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ∀ k : Fin 3,
    triangleTriangulation.face (0 : Fin 1) (sidePath k s) = triangleEdge k s
  | 0 => congrArg (fun w => clamp (turn 0 w)) (plane_ext
      (by simp [faceCore, faceX, sidePath_eq]; ring)
      (by simp [faceCore, faceX, faceParam, sidePath_eq]; ring_nf))
  | 1 => congrArg (fun w => clamp (turn 0 w)) (plane_ext
      (by simp [faceCore, faceX, sidePath_eq]; ring)
      (by
        rcases hs.1.eq_or_lt with rfl | h
        · norm_num [faceCore, faceX, faceParam, sidePath_eq]
        · simp [faceCore, faceX, faceParam, sidePath_eq, div_self h.ne']; ring_nf))
  | 2 => congrArg (fun w => clamp (turn 0 w)) (plane_ext
      (by simp [faceCore, faceX, sidePath_eq])
      (by
        rcases hs.2.eq_or_lt with rfl | h
        · simp [faceCore, faceX, faceParam, sidePath_eq]
        · simp [faceCore, faceX, faceParam, sidePath_eq, div_self (sub_pos.2 h).ne']; ring_nf))

/-- Every side of the face starts at the start of its edge. -/
theorem sense_eq_true (k : Fin 3) : triangleTriangulation.sense (0 : Fin 1) k = true := by
  by_contra h
  obtain ⟨ψ, -, -, hψ, h0, h1, he⟩ := triangleTriangulation.exists_sideReparam (0 : Fin 1) k
  have hI {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : ψ s ∈ Ioo (0 : ℝ) 1 :=
    ⟨h0 ▸ hψ (left_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self hs) hs.1,
      h1 ▸ hψ (Ioo_subset_Icc_self hs) (right_mem_Icc.2 zero_le_one) hs.2⟩
  have key {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : ψ s = 1 - s :=
    (triangleEdge k).injOn (hI hs) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      ((face_sidePath (Ioo_subset_Icc_self (hI hs)) k).symm.trans
        ((he s (Ioo_subset_Icc_self hs)).trans (congrArg (triangleEdge k) (if_neg h))))
  have h2 := key (s := 1 / 4) (by norm_num)
  have h3 := key (s := 3 / 4) (by norm_num)
  linarith [hψ (a := 1 / 4) (b := 3 / 4) (by norm_num) (by norm_num) (by norm_num)]

/-- **The disc with three marked points is a smooth ideal triangle**: it has a smooth ideal
triangulation with one face, given by the characteristic map of `Canon.triangleTriangulation`, whose
sides are the three arcs of the boundary circle in their order. -/
theorem exists_isSmooth_triangle :
    ∃ τ : Surface.IdealTriangulation (discSurface trianglePoints).punctured Unit (Fin 3),
      τ.IsSmooth (𝓡∂ 2)
        (Manifold.Orientation.ofOther (discSurface trianglePoints).puncturedOrientation) ∧
      (∀ k, τ.side () k = k) ∧ (∀ k, Subtype.val '' τ.edgeSet k = (triangleEdge k).inner) ∧
      ∀ x, (τ.faceMap () x : (discSurface trianglePoints).carrier) =
        clamp (facePath 0 2 (-1) (IdealTriangulation.planePoint x)) := by
  obtain ⟨U, hU, hφ⟩ := IdealTriangulation.exists_official_of_faces triangleTriangulation
    triangleTriangulation.face triangleTriangulation.face_continuousOn
    (fun f => (triangleTriangulation.face_injOn f).bijOn_image) (fun f k s hs => by
      obtain rfl : f = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact (face_sidePath hs k).trans (congrArg (triangleEdge k) (if_pos (sense_eq_true k)).symm))
  have hside (f : Unit) (k : Fin 3) : (U.reindexBoth (Equiv.ofUnique Unit (Fin 1))
      (Equiv.refl (Fin 3))).side f k = k := congrFun (congrFun hU _) k
  have hface (x : idealTriangle) :
      (U.faceMap (0 : Fin 1) x : (discSurface trianglePoints).carrier) =
        clamp (facePath 0 2 (-1) (IdealTriangulation.planePoint x)) := by
    have hx := IdealTriangulation.planeToTriangle_planePoint x.2.1
    have h := hφ (0 : Fin 1) (IdealTriangulation.planePoint x) (hx.symm ▸ x.2)
    simp only [hx] at h
    exact h
  refine ⟨U.reindexBoth (Equiv.ofUnique Unit (Fin 1)) (Equiv.refl (Fin 3)), isSmooth_of_plane _
    (fun _ => facePath 0 2 (-1)) (fun _ p hp => norm_facePath_le (by norm_num) le_rfl (by norm_num)
      ⟨hp.1.1 1, hp.1.1 2, by linarith [show 0 ≤ 1 - p 0 - p 1 from hp.1.1 0]⟩)
    (fun _ p hp => hφ _ p hp) (fun _ p hp => facePath_zero 2 (-1) ▸ contDiffAt_face hp)
    (fun _ p hp => facePath_zero 2 (-1) ▸ jacobian_face_pos hp), hside (),
    fun k => Subset.antisymm ?_ ?_, hface⟩
  · rintro _ ⟨_, ⟨f, l, x, hl, hx, rfl⟩, rfl⟩
    obtain rfl : l = k := (hside f l).symm.trans hl
    have h := (hface x).trans (congrArg (fun y => clamp (facePath 0 2 (-1)
      (IdealTriangulation.planePoint y))) (Surface.eq_sideAt x.2 hx))
    rw [IdealTriangulation.planePoint_sideAt] at h
    have h1 : (x : Fin 3 → ℝ) (l + 1) ∈ Ioo (0 : ℝ) 1 :=
      ⟨(Surface.idealTriangle_pos_of_side x.2 hx).2, Surface.idealTriangle_lt_one x.2 (l + 1)⟩
    exact ⟨_, h1, (h.trans (face_sidePath (Ioo_subset_Icc_self h1) l)).symm⟩
  · rintro _ ⟨s, h, rfl⟩
    refine ⟨_, ⟨(), k, ⟨_, Surface.sideAt_mem k h.1 h.2⟩, hside () k, Surface.sideAt_add_two k s,
      rfl⟩, (hface _).trans ?_⟩
    rw [IdealTriangulation.planePoint_sideAt]
    exact face_sidePath (Ioo_subset_Icc_self h) k

end Published2.Links.SmoothTriangle
