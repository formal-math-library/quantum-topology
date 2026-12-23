/-
Levels for which a cylinder on top of a cylinder stacks the strips over banded points.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.CylinderPictures
import Canon.Lemmas.Analysis.IncreasingExtend
import Canon.Lemmas.Analysis.RescalingAdjust
import Canon.Lemmas.CGP.CylinderPoint
import Canon.Lemmas.Manifold.Orientation.SupportedDiffeomorph
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.StackedPictures
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.CylinderCollars

/-!
# Stacked cylinders

The cylinder over a surface is the gluing of two cylinders over it.  In the strips over the banded
points the two parts are the lower and the upper part of the strip, and the levels in the middle of
the parts are squeezed by affine maps.

## Main results

* `GilmerMasbaum.exists_isGluing_stacking`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

/-- An increasing smooth function on an interval is one of the line with a smooth inverse. -/
theorem Real.exists_bijective_extend {f : ℝ → ℝ} {p q a b : ℝ} (hf : ContDiffOn ℝ ∞ f (Ioo p q))
    (hf' : ∀ t ∈ Ioo p q, 0 < deriv f t) (hpa : p < a) (hab : a ≤ b) (hbq : b < q) :
    ∃ F G : ℝ → ℝ, (ContDiff ℝ ∞ F ∧ ∀ t, 0 < deriv F t) ∧ (ContDiff ℝ ∞ G ∧ ∀ t, 0 < deriv G t) ∧
      (∀ t, G (F t) = t) ∧ (∀ t, F (G t) = t) ∧ ∀ t ∈ Icc a b, F t = f t := by
  obtain ⟨h, hh, hh', hhf⟩ := exists_increasing_extend hf hf' hpa hab hbq
  obtain ⟨F₁, h1, h1', h1f, -, h1t⟩ := RescalingAdjust.exists_adjust_left hh hh'
    (show a - 1 < a by linarith) (show h a - 1 < h a by linarith)
  obtain ⟨F, h2, h2', h2f, -, h2t⟩ := RescalingAdjust.exists_adjust_right h1 h1'
    (show b < b + 1 by linarith) (show F₁ b < F₁ b + 1 by linarith)
  obtain ⟨G, hG, hG', hGF, hFG⟩ := RescalingAdjust.exists_inverse h2 h2'
    (h1t.congr' ((eventually_le_atBot b).mono fun x hx => (h2f (mem_Iic.2 hx)).symm)) h2t
  exact ⟨F, G, ⟨h2, h2'⟩, ⟨hG, hG'⟩, hGF, hFG, fun t ht =>
    (h2f (mem_Iic.2 ht.2)).trans ((h1f (mem_Ici.2 ht.1)).trans (hhf t ht))⟩

/-- A composite of increasing smooth functions is one. -/
theorem Real.increasing_comp {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f ∧ ∀ t, 0 < deriv f t)
    (hg : ContDiff ℝ ∞ g ∧ ∀ t, 0 < deriv g t) :
    ContDiff ℝ ∞ (fun t => f (g t)) ∧ ∀ t, 0 < deriv (fun t => f (g t)) t := by
  refine ⟨hf.1.comp hg.1, fun t => ?_⟩
  have h : HasDerivAt (fun t => f (g t)) _ t :=
    (hf.1.differentiable (by simp) (g t)).hasDerivAt.comp t
      (hg.1.differentiable (by simp) t).hasDerivAt
  rw [h.deriv]
  exact mul_pos (hf.2 _) (hg.2 t)

/-- An increasing smooth function turned over is one. -/
theorem Real.increasing_neg {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f ∧ ∀ t, 0 < deriv f t) :
    ContDiff ℝ ∞ (fun t => -f (-t)) ∧ ∀ t, 0 < deriv (fun t => -f (-t)) t := by
  refine ⟨(hf.1.comp contDiff_neg).neg, fun t => ?_⟩
  have h : HasDerivAt (fun t => -f (-t)) _ t :=
    ((hf.1.differentiable (by simp) (-t)).hasDerivAt.comp t (hasDerivAt_neg t)).neg
  rw [h.deriv]
  simpa using hf.2 (-t)

namespace GilmerMasbaum

open BordismB SmoothReparam
open CGP (cylinderPoint cylinderDiffeomorph_cylinderPoint cylinderPoint_inj cylinder_inCollar_eq
  cylinder_outCollar_eq)

/-- The levels of the strips, turned over, make a map of the line with a smooth inverse. -/
theorem IsPictureLevels.exists_heights {θ : ℝ → ℝ} {κ : ℝ} (hθ : IsPictureLevels θ κ) :
    ∃ T Ti : ℝ → ℝ, (ContDiff ℝ ∞ T ∧ ∀ t, 0 < deriv T t) ∧
      (ContDiff ℝ ∞ Ti ∧ ∀ t, 0 < deriv Ti t) ∧ (∀ v, Ti (T v) = v) ∧ (∀ t, T (Ti t) = t) ∧
      (∀ v ∈ Icc (-24 : ℝ) 24, -T v = θ v) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, Ti (-t) ∈ Icc (-24 : ℝ) 24 ∧ θ (Ti (-t)) = t := by
  obtain ⟨l, u, hl, hu, hlu⟩ : ∃ l u : ℝ, l < -24 ∧ 24 < u ∧ ∀ v ∈ Ioo l u, deriv θ v < 0 := by
    have hc : Continuous (deriv θ) := hθ.smooth.continuous_deriv (by simp)
    have hn : ∀ v ∈ Icc (-24 : ℝ) 24, {v | deriv θ v < 0} ∈ 𝓝 v := fun v hv =>
      (isOpen_lt hc continuous_const).mem_nhds (hθ.deriv_neg v hv)
    obtain ⟨l, u', hl, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hn (-24) (by simp))
    obtain ⟨l', u, hu, hsub'⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hn 24 (by simp))
    refine ⟨l, u, hl.1, hu.2, fun v hv => ?_⟩
    rcases lt_or_ge v (-24) with h | h
    · exact hsub ⟨hv.1, h.trans hl.2⟩
    rcases lt_or_ge 24 v with h' | h'
    · exact hsub' ⟨hu.1.trans h', hv.2⟩
    · exact hθ.deriv_neg v ⟨h, h'⟩
  obtain ⟨T, Ti, hT, hTi, hTiT, hTTi, hTθ⟩ := Real.exists_bijective_extend (f := fun v => -θ v)
    hθ.smooth.neg.contDiffOn (fun v hv => by
      rw [deriv.fun_neg]
      exact neg_pos.2 (hlu v hv)) hl (show (-24 : ℝ) ≤ 24 by norm_num) hu
  have hθT : ∀ v ∈ Icc (-24 : ℝ) 24, -T v = θ v := fun v hv => by rw [hTθ v hv, neg_neg]
  have hTim := (strictMono_of_deriv_pos hTi.2).monotone
  refine ⟨T, Ti, hT, hTi, hTiT, hTTi, hθT, fun t ht => ?_⟩
  have h : Ti (-t) ∈ Icc (-24 : ℝ) 24 := by
    constructor
    · rw [← hTiT (-24), hTθ _ (by simp), hθ.bounds.1]
      exact hTim (neg_le_neg ht.2)
    · rw [← hTiT 24, hTθ _ (by simp), hθ.bounds.2.1, neg_zero]
      exact hTim (neg_nonpos.2 ht.1)
  exact ⟨h, by rw [← hθT _ h, hTTi, neg_neg]⟩

/-- **Levels of the strips replaced by other ones** make a change of the cylinder. -/
theorem exists_levelExchange (M : ClosedOrientedManifold 2) {θ θ' : ℝ → ℝ}
    (hθ : IsPictureLevels θ 1) (hθ' : IsPictureLevels θ' 1) :
    ∃ (η : ℝ → ℝ) (Ψ : (BordismB.cylinder M).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯
        (BordismB.cylinder M).carrier),
      (ContDiff ℝ ∞ η ∧ ∀ t, 0 < deriv η t) ∧ (∀ v ∈ Icc (-24 : ℝ) 24, η (θ v) = θ' v) ∧
      (BordismB.cylinder M).orientation.Preserves (BordismB.cylinder M).orientation Ψ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ y, Ψ (cylinderPoint M t y) = cylinderPoint M (η t) y) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × M.carrier, q.1.1 0 < ε →
        Ψ ((BordismB.cylinder M).inCollar q) = (BordismB.cylinder M).inCollar q ∧
        Ψ ((BordismB.cylinder M).outCollar q) = (BordismB.cylinder M).outCollar q := by
  obtain ⟨T, Ti, hT, hTi, hTiT, hTTi, hθT, hI⟩ := hθ.exists_heights
  obtain ⟨T', Ti', hT', hTi', hTiT', hTTi', hθT', hI'⟩ := hθ'.exists_heights
  -- the change of the heights
  let η : ℝ → ℝ := fun t => -T' (Ti (-t))
  let η' : ℝ → ℝ := fun t => -T (Ti' (-t))
  have hη := Real.increasing_neg (Real.increasing_comp hT' hTi)
  have hη' := Real.increasing_neg (Real.increasing_comp hT hTi')
  have hηη : ∀ t, η' (η t) = t := fun t => by simp [η, η', hTiT', hTTi]
  have hηη' : ∀ t, η (η' t) = t := fun t => by simp [η, η', hTiT, hTTi']
  have hηθ : ∀ v ∈ Icc (-24 : ℝ) 24, η (θ v) = θ' v := fun v hv => by
    simp only [η]
    rw [← hθT v hv, neg_neg, hTiT, hθT' v hv]
  obtain ⟨e0, e1, hanti, hb⟩ := hθ.bounds
  obtain ⟨δ₁, hδ₁, hed⟩ := hθ.edges
  obtain ⟨δ₂, hδ₂, hed'⟩ := hθ'.edges
  obtain ⟨δ, hδ, hδ₁', hδ₂', hδ1⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₁ ∧ δ ≤ δ₂ ∧ δ ≤ 1 :=
    ⟨min δ₁ (min δ₂ 1), lt_min hδ₁ (lt_min hδ₂ one_pos), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hfix : ∀ t ∈ Icc (0 : ℝ) 1, t ≤ θ (24 - δ) ∨ θ (-24 + δ) ≤ t → η t = t := fun t ht h => by
    obtain ⟨hv, hvt⟩ := hI t ht
    rw [← hvt, hηθ _ hv]
    rw [← hvt] at h
    obtain h | h := h
    · have hs : Ti (-t) ∈ Icc (24 - δ) 24 :=
        ⟨hanti.le_iff_ge hv ⟨by linarith, by linarith⟩ |>.1 h, hv.2⟩
      have h1 := (hed (24 - Ti (-t)) ⟨by linarith [hs.2], by linarith [hs.1]⟩).2
      have h2 := (hed' (24 - Ti (-t)) ⟨by linarith [hs.2], by linarith [hs.1]⟩).2
      rw [sub_sub_cancel] at h1 h2
      rw [h1, h2]
    · have hs : Ti (-t) ∈ Icc (-24) (-24 + δ) :=
        ⟨hv.1, hanti.le_iff_ge ⟨by linarith, by linarith⟩ hv |>.1 h⟩
      have h1 := (hed (Ti (-t) + 24) ⟨by linarith [hs.1], by linarith [hs.2]⟩).1
      have h2 := (hed' (Ti (-t) + 24) ⟨by linarith [hs.1], by linarith [hs.2]⟩).1
      rw [neg_add_cancel_comm_assoc] at h1 h2
      rw [h1, h2]
  have h0 : 0 < θ (24 - δ) :=
    e1 ▸ hanti ⟨by linarith, by linarith⟩ ⟨by norm_num, le_rfl⟩ (by linarith)
  have h1 : θ (-24 + δ) < 1 :=
    e0 ▸ hanti ⟨le_rfl, by norm_num⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hη0 : η 0 = 0 := hfix 0 ⟨le_rfl, zero_le_one⟩ (Or.inl h0.le)
  have hη1 : η 1 = 1 := hfix 1 ⟨zero_le_one, le_rfl⟩ (Or.inr h1.le)
  have hmem : ∀ {f : ℝ → ℝ}, (∀ t, 0 < deriv f t) → f 0 = 0 → f 1 = 1 → ∀ t : Icc (0 : ℝ) 1,
      f t ∈ Icc (0 : ℝ) 1 := fun {f} hf f0 f1 t => by
    have hmono := (strictMono_of_deriv_pos hf).monotone
    exact ⟨f0.symm.trans_le (hmono t.2.1), (hmono t.2.2).trans_eq f1⟩
  have hI₁ := hmem hη.2 hη0 hη1
  have hI₂ := hmem hη'.2 ((congrArg η' hη0).symm.trans (hηη 0))
    ((congrArg η' hη1).symm.trans (hηη 1))
  have hsm : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → (∀ t : Icc (0 : ℝ) 1, f t ∈ Icc (0 : ℝ) 1) →
      ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ fun t : Icc (0 : ℝ) 1 => projIcc 0 1 zero_le_one (f t) :=
    fun hf hI => contMDiffOn_projIcc.comp_contMDiff (hf.contMDiff.comp contMDiff_subtypeVal_Icc) hI
  let D : Icc (0 : ℝ) 1 ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Icc (0 : ℝ) 1 :=
    { toFun := fun t => projIcc 0 1 zero_le_one (η t)
      invFun := fun t => projIcc 0 1 zero_le_one (η' t)
      left_inv := fun t => by
        dsimp only
        rw [projIcc_of_mem _ (hI₁ t), hηη, projIcc_val]
      right_inv := fun t => by
        dsimp only
        rw [projIcc_of_mem _ (hI₂ t), hηη', projIcc_val]
      contMDiff_toFun := hsm hη.1 hI₁
      contMDiff_invFun := hsm hη'.1 hI₂ }
  have hD : (Manifold.Orientation.icc 0 1).Preserves (Manifold.Orientation.icc 0 1) D := by
    refine Manifold.Orientation.preserves_diffeomorph_of_eq_off (n := ∞) (by simp) _ D
      (D := univ) (C := {u : Icc (0 : ℝ) 1 | θ (24 - δ) ≤ (u : ℝ)}) isPreconnected_univ
      (isClosed_le continuous_const continuous_subtype_val) (subset_univ _) (fun u hu => ?_)
      (x₀ := 0) (mem_univ _) (not_le.2 h0)
    exact (congrArg (projIcc 0 1 zero_le_one) (hfix u u.2 (Or.inl (not_le.1 hu).le))).trans
      (projIcc_val _ u)
  let G := D.prodCongr (Diffeomorph.refl (𝓡 2) M.carrier ∞)
  have hG : ((Manifold.Orientation.icc 0 1).prod M.orientation).Preserves
      ((Manifold.Orientation.icc 0 1).prod M.orientation) G :=
    Manifold.Orientation.Preserves.prodMap hD (Manifold.Orientation.Preserves.id _)
      (D.mdifferentiable (by simp)) mdifferentiable_id
  have key : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, ((cylinderDiffeomorph M).trans
      (G.trans (cylinderDiffeomorph M).symm)) (cylinderPoint M t y) = cylinderPoint M (η t) y :=
    fun t ht y => by
      show (cylinderDiffeomorph M).symm (Prod.map D id (cylinderDiffeomorph M _)) = _
      rw [cylinderDiffeomorph_cylinderPoint, projIcc_of_mem _ ht]
      rfl
  refine ⟨η, _, hη, hηθ, (preserves_cylinderDiffeomorph M).diffeomorph_trans
    (hG.diffeomorph_trans (preserves_cylinderDiffeomorph_symm M)), key,
    min (θ (24 - δ)) (min 1 (1 - θ (-24 + δ))), lt_min h0 (lt_min one_pos (by linarith)),
    fun q hq => ?_⟩
  obtain ⟨r, y⟩ := q
  have h0 := Manifold.halfLineCoord_nonneg r
  have h3 : Manifold.halfLineCoord r < min (θ (24 - δ)) (min 1 (1 - θ (-24 + δ))) := hq
  have h4 := collarProfile_nonneg h0
  have h5 : collarProfile (Manifold.halfLineCoord r) ≤ Manifold.halfLineCoord r :=
    div_le_self h0 (by linarith)
  have h6 := h3.trans_le (min_le_left _ _)
  have h7 := h3.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have h8 := h3.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  rw [← Manifold.halfLineMk_coord r, cylinder_inCollar_eq M h0, cylinder_outCollar_eq M h0,
    key _ ⟨h4, by linarith⟩, key _ ⟨by linarith, by linarith⟩,
    hfix _ ⟨h4, by linarith⟩ (Or.inl (by linarith)),
    hfix _ ⟨by linarith, by linarith⟩ (Or.inr (by linarith))]
  exact ⟨rfl, rfl⟩

/-- **A change of the levels** of the strips away from their edges is one of the cylinder. -/
theorem exists_levelChange (M : ClosedOrientedManifold 2) {θ ψ : ℝ → ℝ} (hθ : IsPictureLevels θ 1)
    (hψ : ContDiff ℝ ∞ ψ ∧ ∀ v, 0 < deriv ψ v) (hl : ∀ v, v ≤ -20 → ψ v = v)
    (hr : ∀ v, 20 ≤ v → ψ v = v) :
    ∃ Ψ : (BordismB.cylinder M).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯
        (BordismB.cylinder M).carrier,
      (BordismB.cylinder M).orientation.Preserves (BordismB.cylinder M).orientation Ψ ∧
      (∀ v ∈ Icc (-24 : ℝ) 24, ∀ y,
        Ψ (cylinderPoint M (θ v) y) = cylinderPoint M (θ (ψ v)) y) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × M.carrier, q.1.1 0 < ε →
        Ψ ((BordismB.cylinder M).inCollar q) = (BordismB.cylinder M).inCollar q ∧
        Ψ ((BordismB.cylinder M).outCollar q) = (BordismB.cylinder M).outCollar q := by
  have hθψ : IsPictureLevels (fun v => θ (ψ v)) 1 := by
    refine ⟨hθ.smooth.comp hψ.1, fun v hv => ?_, hθ.pos, ?_⟩
    · have hm := (strictMono_of_deriv_pos hψ.2).monotone
      have h := (hθ.smooth.differentiable (by simp) (ψ v)).hasDerivAt.comp v
        (hψ.1.differentiable (by simp) v).hasDerivAt
      rw [show (fun v => θ (ψ v)) = θ ∘ ψ from rfl, h.deriv]
      exact mul_neg_of_neg_of_pos (hθ.deriv_neg _ ⟨(hl (-24) (by norm_num)).symm.trans_le
        (hm hv.1), (hm hv.2).trans_eq (hr 24 (by norm_num))⟩) (hψ.2 v)
    · obtain ⟨δ, hδ, he⟩ := hθ.edges
      refine ⟨min δ 4, lt_min hδ (by norm_num), fun s hs => ?_⟩
      have hs4 := hs.2.trans (min_le_right _ _)
      rw [hl _ (by linarith), hr _ (by linarith)]
      exact he s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
  obtain ⟨η, Ψ, -, hηθ, hΨ, hΨη, h⟩ := exists_levelExchange M hθ hθψ
  exact ⟨Ψ, hΨ, fun v hv y => by rw [hΨη _ (hθ.bounds.2.2.2 v hv), hηθ v hv], h⟩

/-- The height in the cylinder of the point at the place `x` of the shrunk collar. -/
def shrunkHeight (x : ℝ) : ℝ := collarProfile (shrink (1 / 2) x)

/-- The height in the shrunk collar is a smooth increasing function. -/
theorem shrunkHeight_smooth : ContDiffOn ℝ ∞ shrunkHeight (Ioi (-(1 / 2))) ∧
    ∀ x ∈ Ioi (-(1 / 2) : ℝ), 0 < deriv shrunkHeight x := by
  have h0 : ∀ x ∈ Ioi (-(1 / 2) : ℝ), -(1 / 2) < shrink (1 / 2) x := fun x hx => by
    have h1 := strictMono_shrink (show (0 : ℝ) < 1 / 2 by norm_num) hx
    rwa [shrink_of_le (by norm_num) (by norm_num)] at h1
  refine ⟨contDiffOn_collarProfile.comp (contDiff_shrink _).contDiffOn h0, fun x hx => ?_⟩
  have h1 := h0 x hx
  have h2 : 1 + 2 * shrink (1 / 2) x ≠ 0 := by linarith
  have h3 : HasDerivAt (fun u : ℝ => u / (1 + 2 * u)) _ (shrink (1 / 2) x) :=
    (hasDerivAt_id _).div (((hasDerivAt_id _).const_mul 2).const_add 1) h2
  have h4 : HasDerivAt shrunkHeight _ x :=
    h3.comp x ((contDiff_shrink (1 / 2)).differentiable (by simp) x).hasDerivAt
  rw [h4.deriv]
  refine mul_pos (div_pos ?_ (by positivity)) (deriv_shrink_pos (by norm_num) x)
  linarith

/-- Near the edge the collar is not shrunk. -/
theorem shrunkHeight_of_le {x : ℝ} (hx : x ≤ 1 / 8) : shrunkHeight x = collarProfile x := by
  rw [shrunkHeight, shrink_of_le (by norm_num) (by linarith)]

/-- The shrunk collar lies in the lowest quarter. -/
theorem shrunkHeight_lt {x : ℝ} (hx : 0 ≤ x) : shrunkHeight x < 1 / 4 := by
  have h1 := shrink_lt (show (0 : ℝ) < 1 / 2 by norm_num) x
  have h2 := shrink_nonneg (show (0 : ℝ) < 1 / 2 by norm_num) hx
  rw [shrunkHeight, collarProfile, div_lt_iff₀ (by linarith)]
  linarith

/-- The heights in the shrunk collar. -/
theorem shrunkHeight_mem {x : ℝ} (hx : 0 ≤ x) : shrunkHeight x ∈ Icc (0 : ℝ) 1 :=
  ⟨collarProfile_nonneg (shrink_nonneg (by norm_num) hx),
    (shrunkHeight_lt hx).le.trans (by norm_num)⟩

open FurtherNotions.QuantumAction (cylinder collarChart)

variable {M : ClosedOrientedManifold 2}

/-- A point of the shrunk collar. -/
theorem shrunkCollar_eq {x : ℝ} (hx : 0 ≤ x) (y : M.carrier) :
    Manifold.shrunkCollar (BordismB.cylinder M).inCollar (1 / 2) (Manifold.halfLineMk x, y) =
      cylinderPoint M (shrunkHeight x) y := by
  rw [shrunkHeight, ← cylinder_inCollar_eq M (shrink_nonneg (by norm_num) hx),
    ← Manifold.halfLineMap_mk _ hx]
  rfl

/-- The cylinder in the shrunk collar. -/
theorem collarChart_cylinderPoint {β : ℝ → ℝ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hβ : 0 ≤ β t)
    (y : M.carrier) :
    collarChart (BordismB.cylinder M) (1 / 2) β (cylinderPoint M t y) =
      cylinderPoint M (shrunkHeight (β t)) y := by
  rw [← shrunkCollar_eq hβ, collarChart, cylinderDiffeomorph_cylinderPoint, projIcc_of_mem _ ht]
  rfl

/-- The twist along the shrunk collar. -/
theorem collarTwist_cylinderPoint (Φ : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) (hΦ : 0 ≤ Φ x)
    (y : M.carrier) :
    Manifold.collarTwist (Manifold.shrunkCollar (BordismB.cylinder M).inCollar (1 / 2)) Φ
      (cylinderPoint M (shrunkHeight x) y) = cylinderPoint M (shrunkHeight (Φ x)) y := by
  rw [← shrunkCollar_eq hx, ← shrunkCollar_eq hΦ,
    Manifold.collarTwist_apply (Manifold.injective_shrunkCollar
      (BordismB.cylinder M).injective_inCollar (by norm_num)), Manifold.halfLineMap_mk _ hx]

/-- The twist along the shrunk collar fixes the points above its support. -/
theorem collarTwist_cylinderPoint_of_ne {Φ : ℝ → ℝ} (hΦ : ∀ t, 3 ≤ t → Φ t = t) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (h : ∀ x ∈ Icc (0 : ℝ) 3, shrunkHeight x ≠ t) (y : M.carrier) :
    Manifold.collarTwist (Manifold.shrunkCollar (BordismB.cylinder M).inCollar (1 / 2)) Φ
      (cylinderPoint M t y) = cylinderPoint M t y := by
  refine Manifold.collarTwist_of_notMem_image (Manifold.injective_shrunkCollar
    (BordismB.cylinder M).injective_inCollar (by norm_num)) hΦ ?_
  rintro ⟨⟨q, y'⟩, hq, e⟩
  have h0 := Manifold.halfLineCoord_nonneg q
  rw [← Manifold.halfLineMk_coord q, shrunkCollar_eq h0] at e
  exact h _ ⟨h0, hq⟩ (cylinderPoint_inj M (shrunkHeight_mem h0) ht e).1

/-- The cylinder in the collar stacks the strips. -/
theorem exists_isGluing_levels (S : ExtendedSurface) {θ : ℝ → ℝ} (hθ : IsPictureLevels θ 1)
    (h1 : 1 / 4 ≤ θ (-20)) (h2 : θ 20 ≤ 1 / 16) :
    ∃ (g₁ g₂ : ℝ → ℝ) (κ κ' : (BordismB.cylinder S.surface).carrier →
        (BordismB.cylinder S.surface).carrier), IsStacking g₁ g₂ ∧
      (cylinder S).IsGluing (cylinder S) (cylinder S) κ κ' ∧
      ∀ v ∈ Icc (-24 : ℝ) 24, ∀ y,
        κ (cylinderPoint S.surface (θ v) y) = cylinderPoint S.surface (θ (g₂ v)) y ∧
        κ' (cylinderPoint S.surface (θ v) y) = cylinderPoint S.surface (θ (g₁ v)) y := by
  have hε : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨β, hβ⟩ := exists_isCylinderReparam
  obtain ⟨Φ, hmono, hΦd, hΦ0, hΦ3, -, -⟩ := SmoothReparam.exists_diffeomorph_eq_affine (a := 1)
    (b := 3) (α₀ := 1) (β₀ := 1) (α₁ := 1) (β₁ := 0) (by norm_num) one_pos one_pos (by norm_num)
  have hΦ0' : ∀ t, t ≤ 1 → Φ t = t + 1 := fun t ht => by rw [hΦ0 t ht, one_mul]
  have hΦ3' : ∀ t, 3 ≤ t → Φ t = t := fun t ht => by rw [hΦ3 t ht, one_mul, add_zero]
  have hg := FurtherNotions.QuantumAction.isGluing_cylinder_collar (cylinder S) hε hβ Φ hmono hΦ0' hΦ3'
  -- the levels and the heights as diffeomorphisms of the line
  obtain ⟨T, Ti, hT, hTi, hTiT, hTTi, hθT, hTI⟩ := hθ.exists_heights
  obtain ⟨F, Fi, hF, hFi, hFiF, hFFi, hFσ⟩ := Real.exists_bijective_extend
    (p := -(1 / 2)) (q := 5) (a := 0) (b := 4) (shrunkHeight_smooth.1.mono fun x hx => hx.1)
    (fun x hx => shrunkHeight_smooth.2 x hx.1) (by norm_num) (by norm_num) (by norm_num)
  have hFm := strictMono_of_deriv_pos hF.2
  have hFim := strictMono_of_deriv_pos hFi.2
  have hA := Real.increasing_comp hF ⟨hβ.contDiff, hβ.deriv_pos⟩
  have hB := Real.increasing_comp hF (Real.increasing_comp ⟨Φ.contMDiff.contDiff, hΦd⟩ hFi)
  obtain ⟨δ, hδ, hedge⟩ := hθ.edges
  obtain ⟨-, -, hanti, hθI⟩ := hθ.bounds
  have hF0 : F 0 = 0 := by
    rw [hFσ 0 (by simp), shrunkHeight_of_le (by norm_num), collarProfile_zero]
  have hβ4 : ∀ t ∈ Icc (0 : ℝ) 1, β t ∈ Icc (0 : ℝ) 4 := fun t ht =>
    ⟨hβ.nonneg ht.1, (hβ.le_one ht.2).trans (by norm_num)⟩
  have hfar : ∀ t, 1 / 4 ≤ t → 4 < Fi t := fun t ht => by
    rw [← hFiF 4]
    refine hFim (lt_of_lt_of_le ?_ ht)
    rw [hFσ 4 (by simp)]
    exact shrunkHeight_lt (by norm_num)
  refine ⟨fun v => Ti (-F (Φ (Fi (-T v)))), fun v => Ti (-F (β (-T v))), _, _, ⟨?_, ?_, ?_, ?_,
    fun v hv => ?_, fun v hv => ?_, ?_⟩, hg, fun v hv y => ⟨?_, ?_⟩⟩
  · exact (Real.increasing_comp hTi (Real.increasing_comp (Real.increasing_neg hB) hT)).1
  · exact (Real.increasing_comp hTi (Real.increasing_comp (Real.increasing_neg hA) hT)).1
  · exact (Real.increasing_comp hTi (Real.increasing_comp (Real.increasing_neg hB) hT)).2
  · exact (Real.increasing_comp hTi (Real.increasing_comp (Real.increasing_neg hA) hT)).2
  · have h0 := hθT v ⟨hv.1, hv.2.trans (by norm_num)⟩
    have h3 := hfar _ (h1.trans (hanti.antitoneOn ⟨hv.1, hv.2.trans (by norm_num)⟩
      (by constructor <;> norm_num) hv.2))
    rw [h0, hΦ3' _ (by linarith), hFFi, ← h0, neg_neg, hTiT]
  · have hv' : v ∈ Icc (-24 : ℝ) 24 := ⟨le_trans (by norm_num) hv.1, hv.2⟩
    have h0 := hθT v hv'
    have h3 := (hanti.antitoneOn (by constructor <;> norm_num) hv' hv.1).trans h2
    have h4 := (hθI v hv').1
    have h5 : 0 ≤ collarProfileInv (θ v) := collarProfileInv_nonneg h4 (by linarith)
    have h6 : collarProfileInv (θ v) ≤ 1 / 8 := by
      rw [collarProfileInv, div_le_iff₀ (by linarith)]
      linarith
    rw [h0, hβ.eq_left _ (by rwa [abs_of_nonneg h4]), hFσ _ ⟨h5, by linarith⟩,
      shrunkHeight_of_le h6, collarProfile_collarProfileInv (by linarith), ← h0, neg_neg, hTiT]
  · refine ⟨fun x => Ti (-F (1 - x)), min δ (1 / 16), hTi.1.comp (hF.1.comp
      (contDiff_const.sub contDiff_id)).neg, lt_min hδ (by norm_num), fun s hs => ?_⟩
    have hs1 := hs.2.trans (min_le_right _ _)
    obtain ⟨e1, e2⟩ := hedge s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
    rw [one_mul] at e1 e2
    have h3 := collarProfile_nonneg hs.1
    have h4 : collarProfile s ≤ s := div_le_self hs.1 (by linarith [hs.1])
    dsimp only
    rw [hθT _ ⟨by linarith [hs.1], by linarith⟩, hθT _ ⟨by linarith, by linarith [hs.1]⟩, e1, e2]
    constructor
    · rw [hβ.eq_right _ (by rw [sub_sub_cancel, abs_of_nonneg h3]; linarith), sub_sub_cancel,
        collarProfileInv_collarProfile (by linarith [hs.1])]
    · have h5 : Fi (collarProfile s) = s := by
        rw [← shrunkHeight_of_le (by linarith), ← hFσ s ⟨hs.1, by linarith⟩, hFiF]
      rw [h5, hΦ0' s (by linarith), sub_neg_eq_add, add_comm]
  · have h3 := hβ4 _ (hθI v hv)
    have h4 := hFσ _ h3
    have h5 := shrunkHeight_lt h3.1
    have h6 : 0 ≤ F (β (θ v)) := hF0.symm.trans_le (hFm.monotone h3.1)
    have h7 : θ (Ti (-F (β (-T v)))) = shrunkHeight (β (θ v)) := by
      rw [hθT v hv, (hTI _ ⟨h6, by linarith⟩).2, h4]
    exact (collarChart_cylinderPoint (hθI v hv) h3.1 y).trans
      (congrArg (fun t => cylinderPoint S.surface t y) h7.symm)
  · have ht := hθI v hv
    have hx0 : 0 ≤ Fi (θ v) := by
      rw [← hFiF 0, hF0]
      exact hFim.monotone ht.1
    have h1Φ : 1 ≤ Φ (Fi (θ v)) := by
      have := hmono.monotone hx0
      rwa [hΦ0' 0 zero_le_one, zero_add] at this
    rcases le_or_gt (Fi (θ v)) 4 with hx | hx
    · have h3 : Φ (Fi (θ v)) ≤ 4 := by
        have := hmono.monotone hx
        rwa [hΦ3' 4 (by norm_num)] at this
      have h4 := hFσ _ ⟨by linarith, h3⟩
      have h5 := shrunkHeight_lt (x := Φ (Fi (θ v))) (by linarith)
      have h6 : 0 ≤ F (Φ (Fi (θ v))) := hF0.symm.trans_le (hFm.monotone (by linarith))
      have h7 : θ (Ti (-F (Φ (Fi (-T v))))) = shrunkHeight (Φ (Fi (θ v))) := by
        rw [hθT v hv, (hTI _ ⟨h6, by linarith⟩).2, h4]
      have h8 : shrunkHeight (Fi (θ v)) = θ v := by rw [← hFσ _ ⟨hx0, hx⟩, hFFi]
      exact (congrArg (fun t => Manifold.collarTwist _ Φ (cylinderPoint S.surface t y))
        h8.symm).trans ((collarTwist_cylinderPoint Φ hx0 (by linarith) y).trans
          (congrArg (fun t => cylinderPoint S.surface t y) h7.symm))
    · have h7 : θ (Ti (-F (Φ (Fi (-T v))))) = θ v := by
        rw [hθT v hv, hΦ3' _ (by linarith), hFFi, (hTI _ ht).2]
      refine (collarTwist_cylinderPoint_of_ne hΦ3' ht (fun x hx' e => ?_) y).trans
          (congrArg (fun t => cylinderPoint S.surface t y) h7.symm)
      rw [← e, ← hFσ x ⟨hx'.1, by linarith [hx'.2]⟩, hFiF] at hx
      linarith [hx'.2]

/-- The levels in the middle of two stacked strips can be moved to affine ones. -/
theorem IsStacking.exists_adjust {g₁ g₂ : ℝ → ℝ} (hg : IsStacking g₁ g₂) :
    ∃ ψ : ℝ → ℝ, (ContDiff ℝ ∞ ψ ∧ ∀ v, 0 < deriv ψ v) ∧ (∀ v, v ≤ -20 → ψ v = v) ∧
      (∀ v, 20 ≤ v → ψ v = v) ∧ ∀ v ∈ Icc (-2 : ℝ) 9,
        ψ (g₁ v) = -2 + 5 / 11 * (v + 2) ∧ ψ (g₂ v) = 4 + 5 / 11 * (v + 2) := by
  have aux : ∀ {g : ℝ → ℝ}, ContDiff ℝ ∞ g → (∀ v, 0 < deriv g v) → ∀ u : ℝ,
      ∃ P : ℝ → ℝ, ContDiff ℝ ∞ P ∧ (∀ t, 0 < deriv P t) ∧
        ∀ v ∈ Icc (-24 : ℝ) 24, P (g v) = u + 5 / 11 * (v + 2) := fun {g} h h' u => by
    obtain ⟨F, G, -, hG, hGF, -, hF⟩ := Real.exists_bijective_extend (p := -25) (q := 25)
      (a := -24) (b := 24) h.contDiffOn (fun t _ => h' t) (by norm_num) (by norm_num) (by norm_num)
    have ha : ContDiff ℝ ∞ (fun v : ℝ => u + 5 / 11 * (v + 2)) ∧
        ∀ v, 0 < deriv (fun v : ℝ => u + 5 / 11 * (v + 2)) v := by
      refine ⟨by fun_prop, fun v => ?_⟩
      have : HasDerivAt (fun v : ℝ => u + 5 / 11 * (v + 2)) (5 / 11 * 1) v :=
        (((hasDerivAt_id v).add_const 2).const_mul _).const_add _
      rw [this.deriv]
      norm_num
    obtain ⟨h1, h2⟩ := Real.increasing_comp ha hG
    exact ⟨_, h1, h2, fun v hv => by rw [← hF v hv, hGF]⟩
  obtain ⟨P, hP, hP', hPg⟩ := aux hg.contDiff_lower hg.deriv_lower (-2)
  obtain ⟨Q, hQ, hQ', hQg⟩ := aux hg.contDiff_upper hg.deriv_upper 4
  have m1 := hg.strictMono_lower
  have m2 := hg.strictMono_upper
  have e1 := hg.lower_eq (-20) (by norm_num)
  have e2 := hg.upper_eq 20 (by norm_num)
  have i1 : -20 < g₁ (-2) := e1 ▸ m1 (by norm_num)
  have i2 : g₁ (-2) < g₁ 9 := m1 (by norm_num)
  have i3 : g₁ 9 < g₂ (-2) := (m1 (show (9 : ℝ) < 24 by norm_num)).trans
    (hg.edge_eq ▸ m2 (show (-24 : ℝ) < -2 by norm_num))
  have i4 : g₂ (-2) < g₂ 9 := m2 (by norm_num)
  have i5 : g₂ 9 < 20 := e2 ▸ m2 (by norm_num)
  have p1 := hPg (-2) (by norm_num)
  have p2 := hPg 9 (by norm_num)
  have q1 := hQg (-2) (by norm_num)
  have q2 := hQg 9 (by norm_num)
  norm_num at p1 p2 q1 q2
  obtain ⟨h₁, s1, d1, l1, r1⟩ := RibbonGraphB.exists_smooth_increasing_glue (f := id) (g := P)
    contDiff_id hP (by simp) hP' i1 (by rw [p1]; norm_num)
  obtain ⟨h₂, s2, d2, l2, r2⟩ := RibbonGraphB.exists_smooth_increasing_glue s1 hQ d1 hQ' i3
    (by rw [r1 _ i2.le, p2, q1]; norm_num)
  obtain ⟨ψ, s3, d3, l3, r3⟩ := RibbonGraphB.exists_smooth_increasing_glue s2 (g := id)
    contDiff_id d2 (by simp) i5 (by rw [r2 _ i4.le, q2]; norm_num)
  refine ⟨ψ, ⟨s3, d3⟩, fun v hv => ?_, r3, fun v hv => ⟨?_, ?_⟩⟩
  · rw [l3 v (by linarith), l2 v (by linarith), l1 v hv, id]
  · have h1 := m1.monotone hv.1
    have h2 := m1.monotone hv.2
    rw [l3 _ (by linarith), l2 _ h2, r1 _ h1, hPg v ⟨by linarith [hv.1], by linarith [hv.2]⟩]
  · have h1 := m2.monotone hv.1
    have h2 := m2.monotone hv.2
    rw [l3 _ h2, r2 _ h1, hQg v ⟨by linarith [hv.1], by linarith [hv.2]⟩]

/-- **The cylinder as a gluing of two cylinders** in which the strips are stacked: the first part is
the upper one, and the levels from `-2` to `9` of both parts are squeezed. -/
theorem exists_isGluing_stacking (S : ExtendedSurface) {θ : ℝ → ℝ} (hθ : IsPictureLevels θ 1)
    (h1 : 1 / 4 ≤ θ (-20)) (h2 : θ 20 ≤ 1 / 16) :
    ∃ (g₁ g₂ : ℝ → ℝ) (κ κ' : (BordismB.cylinder S.surface).carrier →
        (BordismB.cylinder S.surface).carrier), IsStacking g₁ g₂ ∧
      (∀ v ∈ Icc (-2 : ℝ) 9, g₁ v = -2 + 5 / 11 * (v + 2) ∧ g₂ v = 4 + 5 / 11 * (v + 2)) ∧
      (cylinder S).IsGluing (cylinder S) (cylinder S) κ κ' ∧
      ∀ v ∈ Icc (-24 : ℝ) 24, ∀ y,
        κ (cylinderPoint S.surface (θ v) y) = cylinderPoint S.surface (θ (g₂ v)) y ∧
        κ' (cylinderPoint S.surface (θ v) y) = cylinderPoint S.surface (θ (g₁ v)) y := by
  obtain ⟨g₁, g₂, κ, κ', hg, hk, hlev⟩ := exists_isGluing_levels S hθ h1 h2
  obtain ⟨ψ, hψ, hl, hr, hmid⟩ := hg.exists_adjust
  obtain ⟨Ψ, hΨ, hΨθ, ε, hε, hΨc⟩ := exists_levelChange S.surface hθ hψ hl hr
  obtain ⟨B, hB, hw⟩ := hk.2
  refine ⟨fun v => ψ (g₁ v), fun v => ψ (g₂ v), Ψ ∘ κ, Ψ ∘ κ', ?_, hmid,
    ⟨hk.1.of_equiv_target Ψ hΨ ⟨ε, hε, fun q hq => (hΨc q hq).1⟩
      ⟨ε, hε, fun q hq => (hΨc q hq).2⟩, B, hB, hw⟩, fun v hv y => ?_⟩
  · obtain ⟨h, ρ, hh, hρ, he⟩ := hg.seam
    obtain ⟨a1, a2⟩ := Real.increasing_comp hψ ⟨hg.contDiff_lower, hg.deriv_lower⟩
    obtain ⟨b1, b2⟩ := Real.increasing_comp hψ ⟨hg.contDiff_upper, hg.deriv_upper⟩
    exact ⟨a1, b1, a2, b2, fun v hv => by rw [hg.lower_eq v hv, hl v hv.2],
      fun v hv => by rw [hg.upper_eq v hv, hr v hv.1],
      ⟨fun x => ψ (h x), ρ, hψ.1.comp hh, hρ, fun s hs =>
        ⟨congrArg ψ (he s hs).1, congrArg ψ (he s hs).2⟩⟩⟩
  · obtain ⟨e1, e2⟩ := hlev v hv y
    obtain ⟨m1, m2⟩ := hg.edge_mem
    exact ⟨(congrArg Ψ e1).trans (hΨθ _ (Icc_subset_Icc (by linarith) le_rfl (hg.upper_mem hv)) y),
      (congrArg Ψ e2).trans (hΨθ _ (Icc_subset_Icc le_rfl (by linarith) (hg.lower_mem hv)) y)⟩

end GilmerMasbaum
