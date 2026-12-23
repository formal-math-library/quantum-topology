/-
The surface of a model with the complex structure of another torus.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Stabilisation.Proofs.Twist
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.ThetaSets
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.ShortNeck
import Canon.Lemmas.FurtherProofs.FloerNaturality.Summand.Proofs.TorusDiffeomorph
import Canon.Lemmas.FurtherProofs.LightFloer.FloerAnalysis.Grid.TorusDiagram
import Canon.Lemmas.FurtherProofs.NeckTriangles.ThinCircle

/-!
# The marking of a model by a diffeomorphism of the torus

Two circles near the cross of the torus that meet once are the images of the coordinate circles
under a diffeomorphism that fixes the disc at the puncture.  Continued by the identity it marks the
surface of the model: on the torus this has the complex structure pulled back by the diffeomorphism.

## Main definitions

* `FurtherProofs.FloerNaturality.pulledStructure`: the structure pulled back by a diffeomorphism.
* `FurtherProofs.FloerNaturality.torusMarking`: the marked surface.

## Main results

* `FurtherProofs.FloerNaturality.exists_diffeomorph_of_isTorusSystem`: the diffeomorphism.
* `FurtherProofs.FloerNaturality.isTorusStructure_pulledStructure`: the structure of the torus.
* `FurtherProofs.FloerNaturality.isNeckMarking_torusMarking`: the structure of the surface.
-/

open Set Metric Function FloerAnalysis FloerAnalysis.Stab HeegaardFloer Filter
open FloerAnalysis.PairBlend FloerTheory.AbsoluteGrading FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FurtherProofs.FloerNaturality

open NeckTriangles

/-- The velocity of a closed curve run backwards. -/
theorem velocity_comp_inv {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] (c : Circle → S)
    (s : Circle) : velocity (fun t => c t⁻¹) s = -velocity c s⁻¹ := by
  have h := deriv_comp_neg (fun θ : ℝ => chartAt ℂ (c s⁻¹) (c (s⁻¹ * Circle.exp θ))) 0
  rw [neg_zero] at h
  rw [velocity, velocity, ← h]
  simp only [mul_inv, Circle.exp_neg]

/-- **Circles in standard position**: a diffeomorphism of the torus that fixes the disc at the
puncture carries the coordinate circles to two circles near the cross that meet once. -/
theorem exists_diffeomorph_of_isTorusSystem {n : ℕ} {δ : Fin n → Circle → AngleTorus}
    (hδ : IsTorusSystem δ) (hcross : ∀ i, range (δ i) ⊆ crossNbhd 1) {i j : Fin n} (hij : i ≠ j)
    {e : AngleTorus} (he : range (δ i) ∩ range (δ j) = {e}) :
    ∃ φ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus, φ '' range torusLower = range (δ i) ∧
      φ '' range torusUpper = range (δ j) ∧ ∀ y, ‖centredLift y‖ ≤ 1 → φ y = y := by
  have hemb : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (δ k) := fun k =>
    Grid.isSmoothEmbedding_of_velocity' (hδ.injective k) (hδ.contMDiff k) (hδ.velocity_ne_zero k)
  -- one of the two orientations of the second circle gives a positive crossing
  obtain ⟨⟨s, hs⟩, t, ht⟩ : e ∈ range (δ i) ∩ range (δ j) := he.symm ▸ rfl
  obtain ⟨b, hb, hbr, hpos⟩ : ∃ b : Circle → AngleTorus,
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ b ∧ range b = range (δ j) ∧
      ∀ s t, δ i s = b t → 0 < (conj (velocity (δ i) s) * velocity b t).im := by
    have huniq : ∀ s' t', δ i s' = δ j t' → s' = s ∧ t' = t := fun s' t' h => by
      have h1 : δ i s' = e := by
        have : δ i s' ∈ range (δ i) ∩ range (δ j) := ⟨⟨s', rfl⟩, t', h.symm⟩
        rwa [he] at this
      exact ⟨hδ.injective i (h1.trans hs.symm), hδ.injective j (h.symm.trans (h1.trans ht.symm))⟩
    rcases (hδ.transverse i j hij s t (hs.trans ht.symm)).lt_or_gt with h | h
    · refine ⟨fun t => δ j t⁻¹, Grid.isSmoothEmbedding_of_velocity'
        ((hδ.injective j).comp inv_injective) ?_ fun s => ?_, ?_, fun s' t' h' => ?_⟩
      · simp only [← Circle.exp_neg]
        exact (hδ.contMDiff j).comp contDiff_neg.contMDiff
      · rw [velocity_comp_inv]
        exact neg_ne_zero.2 (hδ.velocity_ne_zero j _)
      · exact inv_surjective.range_comp (δ j)
      · obtain ⟨rfl, h2⟩ := huniq _ _ h'
        rw [velocity_comp_inv, h2, mul_neg, Complex.neg_im]
        exact neg_pos.2 h
    · refine ⟨δ j, hemb j, rfl, fun s' t' h' => ?_⟩
      obtain ⟨rfl, rfl⟩ := huniq _ _ h'
      exact h
  have hball : closedBall (0 : ℂ) 1 ⊆ (chartAt ℂ torusCenter).target := fun z hz => by
    have hz := mem_closedBall_zero_iff.1 hz
    exact ⟨abs_lt.1 ((Complex.abs_re_le_norm z).trans_lt (hz.trans_lt (by
        linarith [Real.pi_gt_three]))),
      abs_lt.1 ((Complex.abs_im_le_norm z).trans_lt (hz.trans_lt (by linarith [Real.pi_gt_three])))⟩
  have hlift : ∀ z ∈ closedBall (0 : ℂ) 1, (chartAt ℂ torusCenter).symm z = centredProj z :=
    fun z hz => by
      rw [← centredProj_centredLift ((chartAt ℂ torusCenter).symm z)]
      exact congrArg centredProj ((chartAt ℂ torusCenter).right_inv (hball hz))
  have hdisj : Disjoint ((chartAt ℂ torusCenter).symm '' closedBall 0 1)
      (range (δ i) ∪ range b) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ h
    rw [hbr] at h
    have h1 := centredLift_mem_offLattice_crossNbhd (union_subset (hcross i) (hcross j) h)
    have h2 : centredLift ((chartAt ℂ torusCenter).symm z) = z :=
      (chartAt ℂ torusCenter).right_inv (hball hz)
    have h3 := mem_offLattice.1 h1 0 (zero_mem _)
    rw [h2, sub_zero] at h3
    linarith [mem_closedBall_zero_iff.1 hz]
  obtain ⟨φ, -, h1, h2, h3⟩ := exists_torus_diffeomorph Grid.isOfType_angleTorus' (hemb i) hb
    (x := e) (by rw [hbr, he]) hpos (IsManifold.chart_mem_maximalAtlas torusCenter) hball hdisj
    one_pos (by linarith [Real.pi_gt_three])
  refine ⟨φ, h1, h2.trans hbr, fun y hy => ?_⟩
  have hy' := mem_closedBall_zero_iff.2 hy
  have h4 := h3 _ hy'
  rwa [Complex.ofReal_one, one_mul, hlift _ hy', centredProj_centredLift] at h4

section Pulled

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]
  [ChartedSpace ℂ Y] (φ : X ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Y)

/-- The complex structure of a surface pulled back by a diffeomorphism. -/
def pulledStructure : EndomorphismField 𝓘(ℝ, ℂ) X := fun x =>
  let L : ℂ ≃L[ℝ] ℂ := φ.mfderivToContinuousLinearEquiv (by simp) x
  (L.symm : ℂ →L[ℝ] ℂ).comp (((Complex.I • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).comp
    (L : ℂ →L[ℝ] ℂ))

/-- The diffeomorphism turns it into the complex structure. -/
theorem mfderiv_pulledStructure (x : X) (u : ℂ) :
    (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ x (pulledStructure φ x u)) =
      Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ x u) :=
  (φ.mfderivToContinuousLinearEquiv (by simp) x).apply_symm_apply _

/-- Where the diffeomorphism is the identity, it is the complex structure. -/
theorem pulledStructure_eq_of_eventuallyEq {φ : X ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ X} {x : X}
    (h : φ =ᶠ[𝓝 x] id) (u : ℂ) : pulledStructure φ x u = (Complex.I * u : ℂ) := by
  have hd : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ x = ContinuousLinearMap.id ℝ ℂ := by
    rw [h.mfderiv_eq, mfderiv_id]
    rfl
  have := mfderiv_pulledStructure φ x u
  rw [hd] at this
  exact this

/-- It is a smooth almost complex structure. -/
theorem isAlmostComplexPath_pulledStructure [IsManifold 𝓘(ℝ, ℂ) ∞ X] [IsManifold 𝓘(ℝ, ℂ) ∞ Y]
    [IsManifold 𝓘(ℂ) ω Y] :
    IsAlmostComplexPath 𝓘(ℝ, ℂ) fun _ => pulledStructure φ :=
  have h : ModuliTransport.Intertwines φ (fun _ => pulledStructure φ) fun _ _ =>
      (Complex.I • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ := fun _ =>
    mfderiv_pulledStructure φ
  (ModuliTransport.isAlmostComplexPath_iff h).1 ComplexStructurePath.isAlmostComplexPath_smul_I

/-- It is compatible with the orientation when the diffeomorphism is. -/
theorem im_conj_mul_pulledStructure_pos {x : X}
    (h : 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ x : ℂ →L[ℝ] ℂ).det) {u : ℂ} (hu : u ≠ 0) :
    0 < (conj u * (show ℂ from pulledStructure φ x u)).im := by
  set L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ x
  have h1 := MOV.im_conj_mul_apply L u (pulledStructure φ x u)
  rw [show L (pulledStructure φ x u) = Complex.I * L u from mfderiv_pulledStructure φ x u,
    mul_left_comm, ← Complex.normSq_eq_conj_mul_self, Complex.im_mul_ofReal, Complex.I_im,
    one_mul] at h1
  have hL : L u ≠ 0 := fun h0 => hu (MOV.injective_mfderiv φ x (h0.trans (map_zero L).symm))
  exact pos_of_mul_pos_right (h1 ▸ Complex.normSq_pos.2 hL) h.le

end Pulled

section Torus

variable {φ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus}
  (hφ : ∀ y ∈ (torusCoordinates.coord 0).source, φ y = y)

include hφ

/-- The derivative of a diffeomorphism that fixes the disc at the puncture is positive. -/
theorem det_mfderiv_pos_of_fixed (y : AngleTorus) :
    0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ y : ℂ →L[ℝ] ℂ).det :=
  det_mfderiv_pos_of_eventuallyEq_id (w := torusCenter)
    (eventually_of_mem ((torusCoordinates.coord 0).open_source.mem_nhds
      (torusCoordinates.point_mem 0)) hφ) y

/-- The complex structure pulled back by such a diffeomorphism is a structure of the torus. -/
theorem isTorusStructure_pulledStructure : IsTorusStructure (pulledStructure φ) where
  isAlmostComplexPath := isAlmostComplexPath_pulledStructure φ
  pos y _ hu := im_conj_mul_pulledStructure_pos φ (det_mfderiv_pos_of_fixed hφ y) hu
  eq_I y hy u := pulledStructure_eq_of_eventuallyEq
    (eventually_of_mem ((torusCoordinates.coord 0).open_source.mem_nhds
      ((mem_torusCoordinates_source y).2 (by linarith))) hφ) u

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  {c : BoundaryCoordinates X 1} (hc : (c.coord 0).target = ball 0 4)

/-- Such a diffeomorphism, continued by the identity to the surface sewn to the torus. -/
def extendTorusDiffeomorph : ModelSurface c ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ModelSurface c :=
  have hφ' : ∀ y ∈ (torusCoordinates.coord 0).source, φ.symm y = y := fun y hy =>
    φ.toEquiv.symm_apply_eq.2 (hφ y hy).symm
  { toFun := extendTorusMap c φ
    invFun := extendTorusMap c φ.symm
    left_inv := extendTorusMap_leftInverse hc φ.symm_apply_apply hφ
    right_inv := extendTorusMap_leftInverse hc φ.apply_symm_apply hφ'
    contMDiff_toFun := contMDiff_extendTorusMap hc φ.injective hφ φ.contMDiff
    contMDiff_invFun := contMDiff_extendTorusMap hc φ.symm.injective hφ' φ.symm.contMDiff }

/-- It fixes the old piece. -/
theorem extendTorusDiffeomorph_oldMap {x : X} (hx : x ∈ (oldMap c).source) :
    extendTorusDiffeomorph hφ hc (oldMap c x) = oldMap c x :=
  extendTorusMap_oldMap hφ ((oldMap c).map_source hx)

/-- On the torus it is the diffeomorphism. -/
theorem extendTorusDiffeomorph_newMap {y : AngleTorus} (hy : y ∈ (newMap c).source) :
    extendTorusDiffeomorph hφ hc (newMap c y) = newMap c (φ y) :=
  extendTorusMap_newMap c φ hy

/-- It preserves the orientation. -/
theorem isOrientationPreservingOn_extendTorusDiffeomorph [ConnectedSpace (ModelSurface c)] :
    IsOrientationPreservingOn (extendTorusDiffeomorph hφ hc) univ := fun y _ => by
  obtain ⟨x, hx⟩ : ∃ x, x ∈ (oldMap c).source := by
    refine ⟨(c.coord 0).symm 1, ?_⟩
    rw [oldMap_source]
    rintro ⟨v, hv, he⟩
    rw [(c.coord 0).symm.injOn
      (hc ▸ closedBall_subset_ball (by norm_num) hv : v ∈ (c.coord 0).target)
      (show (1 : ℂ) ∈ (c.coord 0).target by rw [hc]; simp) he, mem_closedBall_zero_iff] at hv
    norm_num at hv
  exact det_mfderiv_pos_of_eventuallyEq_id (eventually_of_mem
    ((oldMap c).open_target.mem_nhds ((oldMap c).map_source hx))
    fun _ => extendTorusMap_oldMap hφ) y

end Torus

section Marking

variable {D : PointedDiagram} {c : BoundaryCoordinates D.Surface 1}
  (hc : (c.coord 0).target = ball 0 4) {φ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus}
  (hφ : ∀ y ∈ (torusCoordinates.coord 0).source, φ y = y)

/-- The surface of the model, marked by such a diffeomorphism. -/
abbrev torusMarking : MarkedSurface (ModelSurface c) where
  Carrier := ModelSurface c
  map := extendTorusDiffeomorph hφ hc
  isOrientationPreservingOn :=
    have := (isOfType_modelSurface c D.isOfType).connectedSpace
    isOrientationPreservingOn_extendTorusDiffeomorph hφ hc

/-- It has the pulled back structure on the torus. -/
theorem isNeckMarking_torusMarking :
    IsNeckMarking c (pulledStructure φ) (torusMarking hc hφ) where
  old x hx u := by
    have h : (torusMarking hc hφ).map ∘ oldMap c =ᶠ[𝓝 x] oldMap c :=
      eventually_of_mem ((oldMap c).open_source.mem_nhds hx) fun z hz =>
        extendTorusDiffeomorph_oldMap hφ hc hz
    rw [h.mfderiv_eq]
    exact mfderiv_mul_I (oldMap c) (contMDiffOn_oldMap c).1 hx u
  new y hy u := by
    have h : (torusMarking hc hφ).map ∘ newMap c =ᶠ[𝓝 y] newMap c ∘ φ :=
      eventually_of_mem ((newMap c).open_source.mem_nhds hy) fun z hz =>
        extendTorusDiffeomorph_newMap hφ hc hz
    have hφy : φ y ∈ (newMap c).source := mapsTo_newMap_source hc φ.injective hφ hy
    set A : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (newMap c) (φ y)
    set B : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ y
    have key : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((torusMarking hc hφ).map ∘ newMap c) y : ℂ →L[ℝ] ℂ) =
        A.comp B := h.mfderiv_eq.trans (mfderiv_comp y
      (((contMDiffOn_real (contMDiffOn_newMap c).1).contMDiffAt
        ((newMap c).open_source.mem_nhds hφy)).mdifferentiableAt (by simp))
      (φ.mdifferentiable (by simp) y))
    refine (DFunLike.congr_fun key _).trans (Eq.trans ?_
      (congrArg (Complex.I * ·) (DFunLike.congr_fun key u).symm))
    exact (congrArg A (mfderiv_pulledStructure φ y u)).trans
      (mfderiv_mul_I (newMap c) (contMDiffOn_newMap c).1 hφy _)

end Marking

end FurtherProofs.FloerNaturality

end
