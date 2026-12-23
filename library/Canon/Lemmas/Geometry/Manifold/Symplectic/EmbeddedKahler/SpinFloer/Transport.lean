/-
Signs of strips from spin structures under complex linear diffeomorphisms.
-/
import Canon.Lemmas.FloerApplications.Sutured.OrientationPullback
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeBasic
import Canon.Lemmas.Geometry.Manifold.Symplectic.EmbeddedKahler.SpinFloer.Count
import Canon.Lemmas.Geometry.Manifold.Symplectic.EmbeddedKahler.SpinFloer.Frames
import Canon.Lemmas.Manifold.ConnectedSum.BallChart

/-!
# Diffeomorphisms and the signs of strips

A diffeomorphism with complex linear derivatives carries the spin structures of two submanifolds,
the choices at their common points, the spin frames along strips and the signs of framings.

## Main definitions and results

* `SpinFloer.SpinSubmanifold.pullback`, `SpinFloer.Caps.pullback`.
* `SpinFloer.hasConstantRatio_of_pullback`: ratios of signs are carried.
* `SpinFloer.exists_hasConstantRatio_of_pullback`: systems with the signs of the spin structures.
-/

open Set Filter Function HeegaardFloer FloerAnalysis FloerAnalysis.Orientation SingularInstanton
open HeegaardFloer.Conjugation HeegaardFloer.ModuliTransport FarFloer.Sutured
open scoped Manifold ContDiff

noncomputable section

namespace SpinFloer

variable {d : ℕ} {X X' : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [TopologicalSpace X'] [ChartedSpace (Fin d → ℂ) X']
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X']
  (Φ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X')

section Ends

variable {Φ} {Tα Tβ : Set X} {Tα' Tβ' : Set X'} {x y : X} {φ : WhitneyClass Tα Tβ x y}
  {r : StripRep d X} {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {z : X} {σ : ℤˣ}
  {l : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- Limits of changed frames are carried. -/
theorem convergesAtEnd_pushRep (hα : Φ '' Tα = Tα') (hβ : Φ '' Tβ = Tβ') (hr : r.IsOver φ)
    (hz : r.HasEnd z σ) (hz' : (pushRep Φ r).HasEnd (Φ z) σ)
    (hG : ContDiffOn ℝ ∞ G HeegaardFloer.strip) (hl : ContDiffOn ℝ ∞ l (Icc 0 1))
    (h : ConvergesAtEnd (fun p => (r.frameInChart z p).comp (G p)) l σ) :
    ConvergesAtEnd (fun p => ((pushRep Φ r).frameInChart (Φ z) p).comp (G p))
      (fun s => (diffeoDeriv Φ z).comp (l s)) σ := by
  obtain ⟨R, -, hR, -, hm, -⟩ := exists_rep_end hr hz
  obtain ⟨R', -, hR', -⟩ := exists_rep_end (isOver_pushRep hα hβ rfl rfl hr) hz'
  have hF : EndLimit (fun p => (r.frameInChart z p).comp (G p)) l σ :=
    endLimit_of_convergesAtEnd (R := R) (fun p hp => (((contDiffWithinAt_frameInChart hr hp.1
      (hR p hp.1 hp.2.le)).1.clm_comp (hG p hp.1))).mono inter_subset_left) hl h
  have hz₀ : extChartAt 𝓘(ℝ, Fin d → ℂ) z z ∈ chartMapDomain (E := Fin d → ℂ) Φ z (Φ z) := by
    refine ⟨mem_extChartAt_target z, ?_⟩
    show Φ ((extChartAt 𝓘(ℝ, Fin d → ℂ) z).symm (extChartAt 𝓘(ℝ, Fin d → ℂ) z z)) ∈
      (chartAt (Fin d → ℂ) (Φ z)).source
    rw [extChartAt_to_inv]
    exact mem_chart_source _ _
  have hD : EndLimit (fun p => fderiv ℝ (chartMap (E := Fin d → ℂ) Φ z (Φ z))
      (extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map p))) (fun _ => diffeoDeriv Φ z) σ :=
    (hm.comp (Φ := fun a => fderiv ℝ (chartMap (E := Fin d → ℂ) Φ z (Φ z)) a.2)
      ((isOpen_chartMapDomain Φ.continuous z (Φ z)).preimage continuous_snd)
      (((contDiffOn_chartMap Φ.contMDiff z (Φ z)).fderiv_of_isOpen
        (isOpen_chartMapDomain Φ.continuous z (Φ z)) le_rfl).comp contDiff_snd.contDiffOn
          fun a ha => ha.2) fun _ _ => hz₀).congr_limit fun _ _ =>
      ContinuousLinearMap.ext fun v => (fderiv_chartMap_self Φ.contMDiff z v).symm
  refine ((hD.mul hF).congr (T₀ := max R R') fun p hp hpR => ?_).convergesAtEnd
  refine ContinuousLinearMap.ext fun v => ?_
  exact (fderiv_chartMap_extChartAt Φ.contMDiff (hR p hp ((le_max_left _ _).trans hpR))
    (hR' p hp ((le_max_right _ _).trans hpR)) (r.frame p (G p v))).symm

/-- Limits of changed frames correspond. -/
theorem convergesAtEnd_pushRep_iff (hα : Φ '' Tα = Tα') (hβ : Φ '' Tβ = Tβ') (hr : r.IsOver φ)
    (hz : r.HasEnd z σ) (hz' : (pushRep Φ r).HasEnd (Φ z) σ)
    (hG : ContDiffOn ℝ ∞ G HeegaardFloer.strip) (hl : ContDiffOn ℝ ∞ l (Icc 0 1)) :
    ConvergesAtEnd (fun p => (r.frameInChart z p).comp (G p)) l σ ↔
      ConvergesAtEnd (fun p => ((pushRep Φ r).frameInChart (Φ z) p).comp (G p))
        (fun s => (diffeoDeriv Φ z).comp (l s)) σ := by
  refine ⟨convergesAtEnd_pushRep hα hβ hr hz hz' hG hl, fun h => ?_⟩
  have hr₀ : pushRep Φ.symm (pushRep Φ r) = r := pushRep_pushRep_symm (Φ := Φ.symm) r
  have h1 := convergesAtEnd_pushRep (Φ := Φ.symm) (image_symm_eq hα) (image_symm_eq hβ)
    (isOver_pushRep hα hβ rfl rfl hr) hz' (by rwa [hr₀, Φ.symm_apply_apply]) hG
    (contDiffOn_const.clm_comp hl) h
  rw [hr₀, Φ.symm_apply_apply] at h1
  convert h1 using 2 with s
  exact ContinuousLinearMap.ext fun v => (diffeoDeriv_symm_diffeoDeriv Φ z _).symm

end Ends

namespace SpinSubmanifold

variable {T : Set X'} (A : SpinSubmanifold d T)

/-- The spin structure of the preimage of a submanifold. -/
abbrev pullback : SpinSubmanifold d (Φ ⁻¹' T) where
  S := A.S
  incl := Φ.symm ∘ A.incl
  isSmoothEmbedding := A.isSmoothEmbedding.diffeomorph_comp Φ.symm
  range_eq := by
    rw [range_comp, A.range_eq]
    exact Φ.toEquiv.symm.image_eq_preimage_symm T
  orientation := A.orientation
  spin := A.spin

variable {Φ} (hΦ : Intertwines Φ (complexPath d X) (complexPath d X'))
include hΦ

/-- The complex frames of the preimage. -/
theorem complexFrame_pullback (f : A.Frame) (v : Fin d → ℂ) :
    (A.pullback Φ).complexFrame f v = diffeoDeriv Φ.symm (A.incl f.1.1) (A.complexFrame f v) := by
  have hc (q : X') (c : ℂ) (w : Fin d → ℂ) :
      diffeoDeriv Φ.symm q (c • w) = c • diffeoDeriv Φ.symm q w := by
    have h (u : Fin d → ℂ) : c • u = c.re • u + c.im • (Complex.I • u) := by
      ext k
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.real_smul]
      rw [← mul_assoc, ← add_mul, Complex.re_add_im]
    rw [h, h, map_add, map_smul, map_smul]
    exact congrArg (fun u => _ + c.im • u) (hΦ.symm 0 q w)
  refine ((A.pullback Φ).complexFrame_apply f v).trans ?_
  rw [complexFrame_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hc]
  refine congrArg (v k • ·) ?_
  exact DFunLike.congr_fun (mfderiv_comp f.1.1
    ((Φ.symm.contMDiff _).mdifferentiableAt (by simp))
    ((A.isSmoothEmbedding.contMDiff _).mdifferentiableAt (by simp))) _

/-- Edges of spin frames are carried. -/
theorem isSpinEdge_pullback_iff {f g : A.Frame} {m : ℝ → X} {F : ℝ → (Fin d → ℂ) → Fin d → ℂ} :
    (A.pullback Φ).IsSpinEdge f g m F ↔
      A.IsSpinEdge f g (fun t => Φ (m t)) fun t v => diffeoDeriv Φ (m t) (F t v) := by
  refine exists_congr fun γ => and_congr Iff.rfl (forall_congr' fun t => ?_)
  have h1 : (A.pullback Φ).incl (γ (unitInterval.sigmoid t)).1.1 = m t ↔
      A.incl (γ (unitInterval.sigmoid t)).1.1 = Φ (m t) := Φ.toEquiv.symm_apply_eq
  refine (and_congr_left' h1).trans (and_congr_right fun h => forall_congr' fun v => ?_)
  rw [A.complexFrame_pullback hΦ, h]
  exact ⟨fun e => (congrArg _ e).trans (diffeoDeriv_diffeoDeriv_symm Φ (m t) _),
    fun e => (diffeoDeriv_symm_diffeoDeriv Φ (m t) _).symm.trans (congrArg _ e)⟩

end SpinSubmanifold

variable {Φ} {T₀ T₁ : Set X'} {A₀ : SpinSubmanifold d T₀} {A₁ : SpinSubmanifold d T₁}
  (hΦ : Intertwines Φ (complexPath d X) (complexPath d X')) (c : Caps A₀ A₁)

/-- The image of a common point. -/
abbrev imagePoint (x : ↥(Φ ⁻¹' T₀ ∩ Φ ⁻¹' T₁)) : ↥(T₀ ∩ T₁) := ⟨Φ x, x.2⟩

/-- The choices at the common points of the preimages. -/
abbrev Caps.pullback : Caps (A₀.pullback Φ) (A₁.pullback Φ) where
  fst x := c.fst (imagePoint x)
  snd x := c.snd (imagePoint x)
  angle x := c.angle (imagePoint x)
  incl_fst x := (congrArg Φ.symm (c.incl_fst _)).trans (Φ.symm_apply_apply _)
  incl_snd x := (congrArg Φ.symm (c.incl_snd _)).trans (Φ.symm_apply_apply _)
  isGeneric _ := c.isGeneric _
  rotation x v := by
    rw [A₀.complexFrame_pullback hΦ, A₁.complexFrame_pullback hΦ, c.rotation, c.incl_fst,
      c.incl_snd]
  exists_fst _ _ := c.exists_fst _ _
  exists_snd _ _ := c.exists_snd _ _

variable {x y : ↥(Φ ⁻¹' T₀ ∩ Φ ⁻¹' T₁)} {φ : WhitneyClass (Φ ⁻¹' T₀) (Φ ⁻¹' T₁) (x : X) y}
  {r : StripRep d X} {k : ℤ} {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- **Spin frames are carried.** -/
theorem isSpinFrame_pullback_iff (hr : r.IsOver φ) : IsSpinFrame (c.pullback hΦ) r x y k G ↔
    IsSpinFrame c (pushRep Φ r) (imagePoint x) (imagePoint y) k G := by
  have hα : Φ '' (Φ ⁻¹' T₀) = T₀ := Φ.surjective.image_preimage _
  have hβ : Φ '' (Φ ⁻¹' T₁) = T₁ := Φ.surjective.image_preimage _
  have hr' := isOver_pushRep hα hβ rfl rfl hr
  have hI (p : ℝ × ℝ) (v w : Fin d → ℂ) : r.frame p v = Complex.I • r.frame p w ↔
      (pushRep Φ r).frame p v = Complex.I • (pushRep Φ r).frame p w := by
    have h1 : diffeoDeriv Φ (r.map p) (Complex.I • r.frame p w) =
        Complex.I • diffeoDeriv Φ (r.map p) (r.frame p w) := hΦ 0 _ _
    exact ⟨fun e => (congrArg _ e).trans h1, fun e =>
      ModuliTransport.mfderiv_injective Φ _ (e.trans h1.symm)⟩
  have hB (x : ↥(Φ ⁻¹' T₀ ∩ Φ ⁻¹' T₁)) (a : Fin d → ℝ) : (fun s : ℝ => (diffeoDeriv Φ (x : X)).comp
      ((((A₁.pullback Φ).complexFrame ((c.pullback hΦ).snd x)).restrictScalars ℝ).comp
        (TR.endRotation a s))) = fun s : ℝ =>
      ((A₁.complexFrame (c.snd (imagePoint x))).restrictScalars ℝ).comp (TR.endRotation a s) := by
    refine funext fun s => ContinuousLinearMap.ext fun v => ?_
    show diffeoDeriv Φ (x : X) ((A₁.pullback Φ).complexFrame _ _) = _
    rw [A₁.complexFrame_pullback hΦ, c.incl_snd, diffeoDeriv_diffeoDeriv_symm]
    rfl
  have hl (x : ↥(Φ ⁻¹' T₀ ∩ Φ ⁻¹' T₁)) (a : Fin d → ℝ) : ContDiffOn ℝ ∞ (fun s : ℝ =>
      (((A₁.pullback Φ).complexFrame ((c.pullback hΦ).snd x)).restrictScalars ℝ).comp
        (TR.endRotation a s)) (Icc 0 1) :=
    contDiffOn_const.clm_comp (TR.contDiff_endRotation a).contDiffOn
  constructor
  · intro h
    exact ⟨h.contDiffOn, h.bijective, fun p hp v => (hI p _ _).1 (h.map_smul_I p hp v),
      (A₀.isSpinEdge_pullback_iff hΦ).1 h.edge_fst, (A₁.isSpinEdge_pullback_iff hΦ).1 h.edge_snd,
      hB x _ ▸ (convergesAtEnd_pushRep_iff hα hβ hr hr.2.2.2.2.2.1 hr'.2.2.2.2.2.1 h.contDiffOn
        (hl x _)).1 h.left,
      hB y _ ▸ (convergesAtEnd_pushRep_iff hα hβ hr hr.2.2.2.2.2.2 hr'.2.2.2.2.2.2 h.contDiffOn
        (hl y _)).1 h.right⟩
  · intro h
    exact ⟨h.contDiffOn, h.bijective, fun p hp v => (hI p _ _).2 (h.map_smul_I p hp v),
      (A₀.isSpinEdge_pullback_iff hΦ).2 h.edge_fst, (A₁.isSpinEdge_pullback_iff hΦ).2 h.edge_snd,
      (convergesAtEnd_pushRep_iff hα hβ hr hr.2.2.2.2.2.1 hr'.2.2.2.2.2.1 h.contDiffOn
        (hl x _)).2 (hB x _ ▸ h.left),
      (convergesAtEnd_pushRep_iff hα hβ hr hr.2.2.2.2.2.2 hr'.2.2.2.2.2.2 h.contDiffOn
        (hl y _)).2 (hB y _ ▸ h.right)⟩

/-- What a unit intertwines it intertwines with the inverses too, of units or not. -/
theorem semiconjBy_inverse {R : Type*} [MonoidWithZero R] {u a b : R} (hu : IsUnit u)
    (h : SemiconjBy u a b) : SemiconjBy u (Ring.inverse a) (Ring.inverse b) := by
  obtain ⟨u, rfl⟩ := hu
  obtain rfl : b = u * a * ↑u⁻¹ := (Units.eq_mul_inv_iff_mul_eq u).2 h.eq.symm
  by_cases ha : IsUnit a
  · obtain ⟨v, rfl⟩ := ha
    rw [← Units.val_mul, ← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit, SemiconjBy,
      ← Units.val_mul, ← Units.val_mul]
    exact congrArg _ (by group)
  · rw [Ring.inverse_non_unit _ ha, Ring.inverse_non_unit _ (by simpa using ha)]
    exact SemiconjBy.zero_right _

/-- Scaling commutes with complex linear isomorphisms. -/
theorem semiconjBy_scaleToI {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {L J J' : E →L[ℝ] E} (hL : IsUnit L) (hI : SemiconjBy L (Scaling.mulI E) (Scaling.mulI E))
    (hJ : SemiconjBy L J J') (t : ℝ) :
    SemiconjBy L (Scaling.scaleToI t J) (Scaling.scaleToI t J') := by
  have h1 : SemiconjBy L (Scaling.deviation J) (Scaling.deviation J') :=
    (semiconjBy_inverse hL (hJ.add_right hI)).mul_right (hI.sub_right hJ)
  have h2 : SemiconjBy L (1 + t • Scaling.deviation J) (1 + t • Scaling.deviation J') :=
    (SemiconjBy.one_right L).add_right (by
      rw [SemiconjBy, mul_smul_comm, h1.eq, smul_mul_assoc])
  exact (h2.mul_right hI).mul_right (semiconjBy_inverse hL h2)

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] in
include hΦ in
/-- Scaled paths are carried. -/
theorem intertwines_scaledPath {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X'} (hJ : Intertwines Φ J J') (t : ℝ) :
    Intertwines Φ (Scaling.scaledPath (fun _ _ => t) J) (Scaling.scaledPath (fun _ _ => t) J') := by
  intro s p v
  have hL : IsUnit (diffeoDeriv Φ p) := ContinuousLinearMap.isUnit_iff_bijective.2
    ⟨ModuliTransport.mfderiv_injective Φ p, ModuliTransport.mfderiv_surjective Φ p⟩
  have h (K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (K' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X')
      (hK : Intertwines Φ K K') : SemiconjBy (diffeoDeriv Φ p)
        (K s p : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (K' s (Φ p) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :=
    ContinuousLinearMap.ext fun v => hK s p v
  exact DFunLike.congr_fun (semiconjBy_scaleToI hL (h _ _ hΦ) (h _ _ hJ) t).eq v

variable {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X'}
  (hJ : Intertwines Φ J J') {b : StripBorder d} {ε : ℤ}
  {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
include hJ

/-- **The signs of framings are carried.** -/
theorem hasFramingSign_pullback_iff (hr : r.IsOver φ) :
    HasFramingSign (c.pullback hΦ) sgn J x y r b ε ↔
      HasFramingSign c sgn J' (imagePoint x) (imagePoint y) (pushRep Φ r) b ε := by
  have h1 : scalingOperator (pushRep Φ r) J' = scalingOperator r J := funext fun t =>
    operator_pushRep (intertwines_scaledPath hΦ hJ t) r
  have h2 (G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
      gaugePotential (pushRep Φ r) G = gaugePotential r G := by
    refine funext fun p => ContinuousLinearMap.ext fun v => ?_
    have h3 (w : Fin d → ℂ) : (pushRep Φ r).coframe p (Gauge.mulI d ((pushRep Φ r).frame p w)) =
        r.coframe p (Gauge.mulI d (r.frame p w)) :=
      congrArg (r.coframe p) ((congrArg _ (hΦ 0 (r.map p) (r.frame p w)).symm).trans
        (diffeoDeriv_symm_diffeoDeriv Φ (r.map p) _))
    exact congrArg (fun w => Ring.inverse (G p) (_ + w + _)) (h3 _)
  simp only [HasFramingSign, isSpinFrame_pullback_iff hΦ c hr, h1, h2, operator_pushRep hΦ]

/-- **Constant ratios of signs are carried.** -/
theorem hasConstantRatio_of_pullback {e : ℤˣ}
    (o : CoherentOrientation ({J'} : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X')) T₀ T₁)
    (h : HasConstantRatio (c.pullback hΦ) sgn (pullbackOrientation
      (Φ.surjective.image_preimage T₀) (Φ.surjective.image_preimage T₁) (𝒥 := {J})
      (𝒥' := {J'}) (P := fun _ => J') (fun _ _ => rfl) continuousOn_const (fun _ hK => hK ▸ hJ) o)
      x y e) :
    HasConstantRatio c sgn o (imagePoint x) (imagePoint y) e := by
  intro φ' r' b hr' hb ε
  have hα := Φ.surjective.image_preimage T₀
  have hβ := Φ.surjective.image_preimage T₁
  set φ := classImage (image_symm_eq hα) (image_symm_eq hβ) (Φ.symm_apply_apply (x : X))
    (Φ.symm_apply_apply (y : X)) φ'
  have hr : (pushRep Φ.symm r').IsOver φ := isOver_pushRep _ _ _ _ hr'
  have hφ : classImage hα hβ rfl rfl φ = φ' := by
    induction φ' using Quot.ind with
    | _ w => exact congrArg _ (Subtype.ext (ContinuousMap.ext fun z => Φ.apply_symm_apply (w.1 z)))
  have h1 := h φ (pushRep Φ.symm r') b hr (by
    rwa [← operator_pushRep hJ, pushRep_pushRep_symm]) ε
  rw [hasFramingSign_pullback_iff hΦ c hJ hr, pushRep_pushRep_symm] at h1
  refine h1.trans ?_
  show o.sign (x := imagePoint x) (y := imagePoint y) (classImage hα hβ rfl rfl φ) J'
    (pushRep Φ (pushRep Φ.symm r')) b = _ ↔ _
  rw [hφ, pushRep_pushRep_symm]

/-- **A system with the signs of the spin structures is carried.** -/
theorem exists_hasConstantRatio_of_pullback
    (o : CoherentOrientation ({J} : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)) (Φ ⁻¹' T₀) (Φ ⁻¹' T₁))
    (h : ∀ x y, HasConstantRatio (c.pullback hΦ) sgn o x y 1) :
    ∃ o' : CoherentOrientation ({J'} : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X')) T₀ T₁,
      ∀ x y, HasConstantRatio c sgn o' x y 1 := by
  have hα := image_symm_eq (Φ.surjective.image_preimage T₀)
  have hβ := image_symm_eq (Φ.surjective.image_preimage T₁)
  refine ⟨pullbackOrientation (Φ := Φ.symm) hα hβ (𝒥' := {J}) (P := fun _ => J) (fun _ _ => rfl)
    continuousOn_const (fun _ hK => hK ▸ hJ.symm) o, fun x y φ r b hr hb ε => ?_⟩
  have hr' := isOver_pushRep (Φ := Φ.symm) hα hβ rfl rfl hr
  have h1 := h (intersectionImage hα hβ x) (intersectionImage hα hβ y)
    (classImage hα hβ rfl rfl φ) (pushRep Φ.symm r) b hr' (by
      rwa [← operator_pushRep hJ, pushRep_pushRep_symm]) ε
  rw [hasFramingSign_pullback_iff hΦ c hJ hr', pushRep_pushRep_symm] at h1
  have hx (x : ↥(T₀ ∩ T₁)) : imagePoint (intersectionImage hα hβ x) = x :=
    Subtype.ext (Φ.apply_symm_apply _)
  rwa [hx, hx] at h1

end SpinFloer
