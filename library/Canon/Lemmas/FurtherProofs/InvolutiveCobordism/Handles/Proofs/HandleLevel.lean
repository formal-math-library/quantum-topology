/-
Diagrams of one-handles on level diagrams.
-/
import Canon.Lemmas.FloerAnalysis.ISO.StepIsotopy
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.TorusBlend
import Canon.Lemmas.FurtherProofs.InvolutiveCobordism.Handles.NearHandle
import Canon.Lemmas.FurtherProofs.RibbonDiagrams.Proofs.NearStabilisation

/-!
# One-handles on level diagrams

On the connected sum with a torus the upper circle of a one-handle moves through graphs to the
lower one.  So the connected sums at two discs next to the basepoint, which a diffeomorphism
identifies so that the lower circle of the torus is kept, have level diagrams, and isotopies and
handleslides of the old circles stay such off a common disc.

## Main definitions

* `FurtherProofs.InvolutiveCobordism.handleGraph`: the graphs between the two circles.

## Main results

* `FurtherProofs.InvolutiveCobordism.systemsJoined_handleUpper`: the upper circle is joined with
  the lower one.
* `FurtherProofs.InvolutiveCobordism.exists_isNearHandle`: diagrams of one-handles exist.
* `FurtherProofs.InvolutiveCobordism.IsNearHandle.areLevel`: one-handles on level diagrams are
  level.
-/

noncomputable section

open Set Metric Function
open scoped Manifold ContDiff Real

namespace FurtherProofs.InvolutiveCobordism

open FloerAnalysis FloerAnalysis.MOV FloerAnalysis.Stab FloerAnalysis.OneHandle RibbonDiagrams
open HeegaardFloer (AngleTorus)

/-- The graph over the lower circle of a one-handle at the time `t`: it moves from the lower circle
at the time zero to the upper one at the time one. -/
def handleGraph (t : ℝ) (u : Circle) : AngleTorus :=
  AngleTorus.mk u (Circle.exp (t * profile (u : ℂ).im))

/-- The graph along an angle is the projection of the graph of a multiple of the height. -/
theorem handleGraph_exp (t θ : ℝ) :
    handleGraph t (Circle.exp θ) =
      AngleTorus.proj ((θ : ℂ) + ((t * lensHeight θ : ℝ) : ℂ) * Complex.I) := by
  rw [AngleTorus.proj_ofReal_add, handleGraph, lensHeight, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_im]

/-- The graph at the time zero. -/
theorem handleGraph_zero : handleGraph 0 = torusLower := by
  funext u
  simp [handleGraph, torusLower]

/-- The graph at the time one. -/
theorem handleGraph_one : handleGraph 1 = handleUpper := by
  funext u
  simp [handleGraph, handleUpper]

/-- The graphs are circles of the torus which do not cut it. -/
theorem isTorusCircle_handleGraph {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsTorusCircle (handleGraph t) where
  notMem u := notMem_torusCoord_source_of_mem_core ⟨t * profile (u : ℂ).im, abs_le.1 (by
    rw [← sin_arg_eq_im, abs_mul, abs_of_nonneg ht.1]
    exact mul_le_one₀ ht.2 (abs_nonneg _) (abs_lensHeight_le_one _)), rfl⟩
  injective _ _ h := congrArg Prod.fst h
  contMDiff := AngleTorus.contMDiff_of_eq_proj (handleGraph_exp t)
    (Complex.ofRealCLM.contDiff.add ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul contDiff_lensHeight)).mul contDiff_const))
  velocity_ne_zero s h0 := by
    have h1 : HasDerivAt (fun θ : ℝ => (((s : ℂ).arg + θ : ℝ) : ℂ)) (1 : ℝ) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add _).ofReal_comp
    have h2 : DifferentiableAt ℝ (fun θ : ℝ => t * lensHeight ((s : ℂ).arg + θ)) 0 :=
      ((contDiff_const.mul (contDiff_lensHeight.comp
        (contDiff_const.add contDiff_id))).differentiable (by simp)) 0
    have h := AngleTorus.deriv_chartAt_of_eq_proj (c := handleGraph t) (s := s)
      (fun θ => by rw [← Circle.exp_arg s, ← Circle.exp_add, handleGraph_exp, Circle.exp_arg])
      (h1.fun_add (h2.hasDerivAt.ofReal_comp.mul_const Complex.I))
    simpa using congrArg Complex.re (h.symm.trans h0)
  isPreconnected_compl := by
    have hc : Continuous fun q : AngleTorus =>
        AngleTorus.mk q.1 (q.2 * Circle.exp (t * profile (q.1 : ℂ).im)) :=
      AngleTorus.continuous_mk AngleTorus.continuous_fst (AngleTorus.continuous_snd.mul
        (Circle.exp.continuous.comp (continuous_const.mul (contDiff_profile.continuous.comp
          (Complex.continuous_im.comp (continuous_subtype_val.comp AngleTorus.continuous_fst))))))
    have h : (range (handleGraph t))ᶜ = (fun q : AngleTorus => AngleTorus.mk q.1
        (q.2 * Circle.exp (t * profile (q.1 : ℂ).im))) '' (range torusLower)ᶜ := by
      ext q
      constructor
      · refine fun h => ⟨AngleTorus.mk q.1 (q.2 / Circle.exp (t * profile (q.1 : ℂ).im)),
          fun ⟨u, hu⟩ => h ⟨u, ?_⟩, Prod.ext rfl (div_mul_cancel _ _)⟩
        obtain rfl : u = q.1 := congrArg Prod.fst hu
        exact Prod.ext rfl (div_eq_one.1 (congrArg Prod.snd hu).symm).symm
      · rintro ⟨p, hp, rfl⟩ ⟨u, hu⟩
        obtain rfl : u = p.1 := congrArg Prod.fst hu
        exact hp ⟨p.1, Prod.ext rfl (mul_eq_right.1 (congrArg Prod.snd hu).symm).symm⟩
    rw [h]
    exact isPreconnected_compl_torusLower.1.image _ hc.continuousOn

/-- The graphs move smoothly. -/
theorem contMDiff_handleGraph {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
      fun p : ℝ × Circle => handleGraph (τ p.1) p.2 := by
  have hφ : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      (q.2 : ℂ) + ((τ q.1 * lensHeight q.2 : ℝ) : ℂ) * Complex.I - (π + π * Complex.I) :=
    ((Complex.ofRealCLM.contDiff.comp contDiff_snd).add ((Complex.ofRealCLM.contDiff.comp
      ((hτ.comp contDiff_fst).mul (contDiff_lensHeight.comp contDiff_snd))).mul
        contDiff_const)).sub contDiff_const
  have he : (fun q : ℝ × ℝ => handleGraph (τ q.1) (Circle.exp q.2)) =
      fun q => PairBlend.centredProj (q.2 + ((τ q.1 * lensHeight q.2 : ℝ) : ℂ) * Complex.I -
        (π + π * Complex.I)) := funext fun q => by
    rw [PairBlend.centredProj, sub_add_cancel, handleGraph_exp]
  have := Isotopy.contMDiff_circleDescent_family
    (c := fun q => handleGraph (τ q.1) (Circle.exp q.2))
    (he ▸ PairBlend.contMDiff_centredProj.comp hφ.contMDiff) fun t θ => by simp [Circle.exp_add]
  exact this.congr fun p => (congrFun (Manifold.circleDescent_comp_exp _) p.2).symm

/-- On the connected sum the upper circle of a one-handle is joined with the lower one. -/
theorem systemsJoined_handleUpper {D : PointedDiagram} {c : BoundaryCoordinates D.Surface 1}
    (hk : D.k = 1) (hc : (c.coord 0).target = ball 0 4)
    (hw : Disjoint (range D.w) (c.coord 0).source) {γ : Fin D.d → Circle → D.Surface}
    (h : IsSystem (range D.w ∪ (c.coord 0).source) γ) :
    SystemsJoined (oldMap c '' range D.w) (modelCircles D c γ torusLower)
      (modelCircles D c γ handleUpper) := by
  have hs : ∀ t, Real.smoothTransition t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hsys : ∀ t, IsSystem (oldMap c '' range D.w)
      (modelCircles D c γ (handleGraph (Real.smoothTransition t))) := fun t =>
    isSystem_modelCircles hk hc (isTorusCircle_handleGraph (hs t)) hw h
  have h0 := hsys 0
  have h1 := hsys 1
  rw [Real.smoothTransition.zero, handleGraph_zero] at h0
  rw [Real.smoothTransition.one, handleGraph_one] at h1
  refine .single ⟨h0, h1, .inl ⟨fun i p =>
    modelCircles D c γ (handleGraph (Real.smoothTransition p.1)) i p.2, fun i => ?_, ?_, ?_,
    fun t _ => ⟨fun i => ⟨(hsys t).isSmoothEmbedding i, (hsys t).disjoint_avoid i⟩,
      (hsys t).disjoint⟩⟩⟩
  · induction i using Fin.lastCases with
    | last =>
      simp only [modelCircles, Fin.snoc_last]
      refine (contMDiffOn_real (contMDiffOn_newMap c).1).comp_contMDiff
        (contMDiff_handleGraph Real.smoothTransition.contDiff) fun p => ?_
      rw [newMap_source c hc]
      exact notMem_small_disc torusCoordinates ((isTorusCircle_handleGraph (hs p.1)).notMem p.2)
    | cast i =>
      have := ((hsys 0).isSmoothEmbedding i.castSucc).contMDiff
      simp only [modelCircles, Fin.snoc_castSucc] at this ⊢
      exact this.comp contMDiff_snd
  · simp only [Real.smoothTransition.zero, handleGraph_zero]
    rfl
  · simp only [Real.smoothTransition.one, handleGraph_one]
    rfl

section Handles

variable {D E : PointedDiagram} {φ : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E.Surface}
  {c : BoundaryCoordinates D.Surface 1} {c' : BoundaryCoordinates E.Surface 1}

/-- Next to the basepoints of diffeomorphic diagrams the connected sums with a torus are
diffeomorphic, and both families keep the lower circle of the torus as their new circle. -/
theorem exists_sumDiffeomorph (hk : D.k = 1) (hφ : D.IsPointedDiffeomorphism E φ)
    (hc : (c.coord 0).target = ball 0 4)
    (hdis : Disjoint (c.coord 0).source
      (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)) {m : Fin D.k}
    (hm : c.point 0 ∈ connectedComponentIn (⋃ j, range (D.lower j) ∪ range (D.upper j))ᶜ (D.w m))
    (hc' : (c'.coord 0).target = ball 0 4)
    (hdis' : Disjoint (c'.coord 0).source
      (Manifold3.circleSet E.lower ∪ Manifold3.circleSet E.upper ∪ range E.w)) {m' : Fin E.k}
    (hm' : c'.point 0 ∈
      connectedComponentIn (⋃ j, range (E.lower j) ∪ range (E.upper j))ᶜ (E.w m')) :
    ∃ Φ : ModelSurface c ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ModelSurface c', IsOrientationPreservingOn Φ univ ∧
      Φ '' range (oldMap c ∘ D.w) = range (oldMap c' ∘ E.w) ∧
      range (fun i => range (Φ ∘ modelCircles D c D.lower torusLower i)) =
        range (range ∘ modelCircles E c' E.lower torusLower) ∧
      range (fun i => range (Φ ∘ modelCircles D c D.upper torusLower i)) =
        range (range ∘ modelCircles E c' E.upper torusLower) := by
  have hs : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  obtain ⟨f, hf, hold⟩ := exists_isStabilisationMap_modelDiagram E c' hc' hdis'
  obtain ⟨m₁, hm₁⟩ := exists_symm_mem_component hφ hm'
  obtain rfl := hs.elim m m₁
  have hout : ∀ x ∈ ⋃ j, range (D.lower j) ∪ range (D.upper j), φ x ∉ (c'.coord 0).source := by
    refine fun x hx h => disjoint_left.1 hdis' h (.inl ?_)
    rw [Manifold3.circleSet, Manifold3.circleSet, iUnion_range_eq_image hφ.2.1,
      iUnion_range_eq_image hφ.2.2.1, ← image_union, ← iUnion_union_distrib]
    exact ⟨x, hx, rfl⟩
  obtain ⟨Φ, ho, hl, hw, hval⟩ : ∃ Φ : ModelSurface c ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ModelSurface c',
      IsOrientationPreservingOn Φ univ ∧
      range (fun i => range (Φ ∘ modelCircles D c D.lower torusLower i)) =
        range (range ∘ modelCircles E c' E.lower torusLower) ∧
      Φ '' range (oldMap c ∘ D.w) = range (oldMap c' ∘ E.w) ∧
      ∀ x ∈ ⋃ j, range (D.lower j) ∪ range (D.upper j), Φ (oldMap c x) = oldMap c' (φ x) := by
    obtain ⟨Φ, hΦ, hval⟩ := exists_isPointedDiffeomorphism_modelDiagram (hc := hc) (hdis := hdis)
      (isStabilisationMap_trans hφ hf) (by
        refine Eq.trans (b := f '' range E.w) ?_ ?_
        · rw [← hφ.2.2.2, image_image]
          rfl
        · refine Eq.trans ?_ (range_comp (oldMap c') E.w).symm
          exact image_congr fun x ⟨j, hj⟩ =>
            hold (hj ▸ (notMem_coord_source E c' hdis').2.2 j)) m hm₁ hm
    exact ⟨Φ, hΦ.1, hΦ.2.1, hΦ.2.2.2, fun x hx =>
      (hval x fun h => connectedComponentIn_subset _ _ h.1 hx).trans (hold (hout x hx))⟩
  -- the old circles go to the old ones
  have hΦold : ∀ {β : Fin D.d → Circle → D.Surface} {β' : Fin E.d → Circle → E.Surface},
      (∀ i, range (β i) ⊆ ⋃ j, range (D.lower j) ∪ range (D.upper j)) →
      range (fun i => range (φ ∘ β i)) = range (range ∘ β') →
      range (fun i => range (Φ ∘ oldMap c ∘ β i)) = range fun i => range (oldMap c' ∘ β' i) := by
    intro β β' hβ h
    have h1 : (fun i => range (Φ ∘ oldMap c ∘ β i)) =
        image (oldMap c') ∘ fun i => range (φ ∘ β i) := by
      funext i
      rw [comp_apply, ← range_comp]
      exact congrArg range (funext fun t => hval _ (hβ i ⟨t, rfl⟩))
    rw [h1, range_comp, h, ← range_comp]
    exact congrArg range (funext fun i => (range_comp _ _).symm)
  have hlow := hΦold (β := D.lower) (fun j => subset_union_left.trans (subset_iUnion
    (fun j => range (D.lower j) ∪ range (D.upper j)) j)) hφ.2.1
  have hupp := hΦold (β := D.upper) (fun j => subset_union_right.trans (subset_iUnion
    (fun j => range (D.lower j) ∪ range (D.upper j)) j)) hφ.2.2.1
  have hsnoc : ∀ (β : Fin D.d → Circle → D.Surface),
      range (fun i => range (Φ ∘ modelCircles D c β torusLower i)) =
        insert (range (Φ ∘ newMap c ∘ torusLower)) (range fun i => range (Φ ∘ oldMap c ∘ β i)) :=
    fun β => by
      show range ((fun γ : Circle → ModelSurface c => range (Φ ∘ γ)) ∘ modelCircles D c β _) = _
      rw [modelCircles, Fin.comp_snoc, Fin.range_snoc]
      rfl
  have hsnoc' : ∀ (β : Fin E.d → Circle → E.Surface),
      range (range ∘ modelCircles E c' β torusLower) =
        insert (range (newMap c' ∘ torusLower)) (range fun i => range (oldMap c' ∘ β i)) :=
    fun β => by
      rw [modelCircles, Fin.comp_snoc, Fin.range_snoc]
      rfl
  refine ⟨Φ, ho, hw, hl, ?_⟩
  rw [hsnoc, hsnoc', hlow] at hl
  rw [hsnoc, hsnoc', hupp]
  refine congrArg (insert · _) ((hl.le (mem_insert _ _)).resolve_right fun h => ?_)
  rw [← hlow] at h
  obtain ⟨i, hi⟩ := h
  obtain ⟨t, ht⟩ := hi.ge ⟨1, rfl⟩
  refine oldMap_notMem_newMap_image c ?_ disjoint_torusCoord_source.1 hc
    ⟨_, ⟨1, rfl⟩, (Φ.injective ht).symm⟩
  rw [oldMap_source]
  exact notMem_small_disc c ((notMem_coord_source D c hdis).1 i t)

/-- **One-handles next to the basepoint of diffeomorphic diagrams are level.** -/
theorem areLevel_oneHandleDiagram (hk : D.k = 1) (hkE : E.k = 1)
    (hφ : D.IsPointedDiffeomorphism E φ) (hc : (c.coord 0).target = ball 0 4)
    (hdis : Disjoint (c.coord 0).source
      (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)) {m : Fin D.k}
    (hm : c.point 0 ∈ connectedComponentIn (⋃ j, range (D.lower j) ∪ range (D.upper j))ᶜ (D.w m))
    (hc' : (c'.coord 0).target = ball 0 4)
    (hdis' : Disjoint (c'.coord 0).source
      (Manifold3.circleSet E.lower ∪ Manifold3.circleSet E.upper ∪ range E.w)) {m' : Fin E.k}
    (hm' : c'.point 0 ∈
      connectedComponentIn (⋃ j, range (E.lower j) ∪ range (E.upper j))ᶜ (E.w m')) :
    AreLevel (oneHandleDiagram D c hc hdis) (oneHandleDiagram E c' hc' hdis') := by
  obtain ⟨Φ, ho, hw, hl, hu⟩ := exists_sumDiffeomorph hk hφ hc hdis hm hc' hdis' hm'
  have hd : D.d + 1 = E.d + 1 := congrArg (· + 1) (d_eq_of_equiv φ.toHomeomorph hφ.2.2.2)
  obtain ⟨hcl, hcu, hcw⟩ := notMem_coord_source D c hdis
  obtain ⟨hcl', hcu', hcw'⟩ := notMem_coord_source E c' hdis'
  have hD := disjoint_left.2 (forall_mem_range.2 hcw)
  have hE := disjoint_left.2 (forall_mem_range.2 hcw')
  have sl := isSystem_lower hk fun i => disjoint_left.2 (forall_mem_range.2 (hcl i))
  have su := isSystem_upper hk fun i => disjoint_left.2 (forall_mem_range.2 (hcu i))
  have sl' := isSystem_lower hkE fun i => disjoint_left.2 (forall_mem_range.2 (hcl' i))
  have su' := isSystem_upper hkE fun i => disjoint_left.2 (forall_mem_range.2 (hcu' i))
  have key : ∀ {β : Fin D.d → Circle → D.Surface} {β' : Fin E.d → Circle → E.Surface},
      IsSystem (range D.w ∪ (c.coord 0).source) β → IsSystem (range E.w ∪ (c'.coord 0).source) β' →
      range (fun i => range (Φ ∘ modelCircles D c β torusLower i)) =
        range (range ∘ modelCircles E c' β' torusLower) →
      SystemsJoined (range (oldMap c' ∘ E.w)) (fun i => Φ ∘ modelCircles D c β torusLower i)
        fun i => modelCircles E c' β' torusLower (Fin.cast hd i) := by
    intro β β' hβ hβ' h
    have h1 := (isSystem_modelCircles hk hc isTorusCircle_torusLower hD hβ).map Φ
    have h2 := (isSystem_modelCircles hkE hc' isTorusCircle_torusLower hE hβ').reindex (finCongr hd)
    rw [← range_comp, hw] at h1
    rw [← range_comp] at h2
    exact systemsJoined_of_range_eq h1 h2 ((range_range_cast hd _).trans h.symm)
  refine ⟨hd, Φ, ho, hw, key sl sl' hl, ?_⟩
  have h1 := ((systemsJoined_handleUpper hk hc hD su).map Φ).symm
  have h2 := systemsJoined_cast hd (systemsJoined_handleUpper hkE hc' hE su')
  rw [← range_comp, hw] at h1
  rw [← range_comp] at h2
  exact (h1.trans (key su su' hu)).trans h2

end Handles

variable {D D' D₁ D₁' : PointedDiagram}

/-- A diagram with one basepoint has a diagram of a one-handle. -/
theorem exists_isNearHandle (hk : D.k = 1) : ∃ E, IsNearHandle D E := by
  obtain ⟨c, hc, hdis, -, hm⟩ := exists_nearCoordinates D (⟨0, by omega⟩ : Fin D.k)
    isClosed_empty (empty_disjoint _)
  rw [union_empty] at hm
  exact ⟨_, c, hc, hdis, _, hm, .refl _⟩

/-- **One-handles on level diagrams are level.** -/
theorem IsNearHandle.areLevel (hk : D.k = 1) (h : AreLevel D D') (h₁ : IsNearHandle D D₁)
    (h₁' : IsNearHandle D' D₁') : AreLevel D₁ D₁' := by
  obtain ⟨hd, φ, hφ, hw, hl, hu⟩ := h
  obtain ⟨c₁, hc₁, hdis₁, m₁, hm₁, h₁⟩ := h₁
  obtain ⟨c₂, hc₂, hdis₂, m₂, hm₂, h₂⟩ := h₁'
  have hk' : D'.k = 1 := (k_eq_of_image φ.injective.injOn hw).symm.trans hk
  set E : PointedDiagram := carriedDiagram hk hk' hd φ hw
  set E' : PointedDiagram := renamedDiagram hk' hd
  obtain ⟨Tl, hTl, hTlw, hjl⟩ := exists_systemsJoined_modelCircles (D := E) hk' hl
  obtain ⟨Tu, hTu, hTuw, hju⟩ := exists_systemsJoined_modelCircles (D := E) hk' hu
  obtain ⟨c, m, hc, hE, hE', hT, hm, hm'⟩ := exists_common_coordinates hk hk' hd hw (hTl.union hTu)
    (hTlw.union_left hTuw)
  obtain ⟨hTl', hTu'⟩ := disjoint_union_right.1 hT
  have hsw : Disjoint (c.coord 0).source (range D'.w) := hE.mono_right subset_union_right
  have h3 : AreLevel (oneHandleDiagram D c₁ hc₁ hdis₁) (oneHandleDiagram E c hc hE) :=
    areLevel_oneHandleDiagram (E := E) hk hk' ⟨hφ, rfl, rfl, hw⟩ hc₁ hdis₁ hm₁ hc hE hm
  have h4 : AreLevel (oneHandleDiagram E' c hc hE') (oneHandleDiagram D' c₂ hc₂ hdis₂) :=
    areLevel_oneHandleDiagram (D := E') hk' hk' (isPointedDiffeomorphism_renamedDiagram hk' hd)
      hc hE' hm' hc₂ hdis₂ hm₂
  refine (h₁.symm.trans h3).trans (AreLevel.trans ?_ (h4.trans h₂))
  refine ⟨rfl, Diffeomorph.refl 𝓘(ℝ, ℂ) (ModelSurface c) ∞,
    isOrientationPreservingOn_refl (oneHandleDiagram E c hc hE), image_id _, ?_, ?_⟩
  · have := hjl c hc (disjoint_union_right.2 ⟨hTl', hsw⟩) torusLower isTorusCircle_torusLower
    rw [← range_comp] at this
    exact this
  · have := hju c hc (disjoint_union_right.2 ⟨hTu', hsw⟩) handleUpper
      (handleGraph_one ▸ isTorusCircle_handleGraph ⟨zero_le_one, le_rfl⟩)
    rw [← range_comp] at this
    exact this

end FurtherProofs.InvolutiveCobordism

end
