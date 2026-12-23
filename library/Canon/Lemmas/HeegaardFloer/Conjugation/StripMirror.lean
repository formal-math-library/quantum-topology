/-
The reflection of the strip that exchanges its edges, on sections and on the equation of a strip.
-/
import Canon.Lemmas.FloerAnalysis.TR.StripEquation
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The strip reflected in its middle line

The reflection `(s, t) ↦ (1 - s, t)` exchanges the edges of the strip, fixes the ends and keeps
the area.  On sections of class `W^{1,p}` with real values on both edges it changes the sign of
the derivative in `s` only.  If both coefficients of an equation are the reflected coefficients
with the opposite sign, its left hand side at a reflected section is minus the reflected left
hand side, so the regular zeros correspond.

## Main definitions

* `HeegaardFloer.Conjugation.mirror`: the reflection of the plane.
* `HeegaardFloer.Conjugation.mirrorSection`: the reflected sections.

## Main results

* `HeegaardFloer.Conjugation.rep_mirrorSection`: their representatives.
* `HeegaardFloer.Conjugation.isRegularZero_mirror`: regular zeros go to regular zeros.
-/

open scoped ENNReal ContDiff
open MeasureTheory Set FloerAnalysis

noncomputable section

namespace HeegaardFloer.Conjugation

/-- The linear part `(s, t) ↦ (-s, t)` of the reflection. -/
def mirrorLinear : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (-ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.id ℝ ℝ)

/-- The reflection `(s, t) ↦ (1 - s, t)`. -/
def mirror (q : ℝ × ℝ) : ℝ × ℝ := (1 - q.1, q.2)

/-- The coordinates of a reflected point. -/
theorem mirror_apply (q : ℝ × ℝ) : mirror q = (1 - q.1, q.2) := rfl

/-- Two reflections are the identity. -/
theorem mirror_mirror (q : ℝ × ℝ) : mirror (mirror q) = q :=
  Prod.ext (sub_sub_cancel _ _) rfl

/-- The reflection is smooth. -/
theorem contDiff_mirror {n : WithTop ℕ∞} : ContDiff ℝ n mirror :=
  (contDiff_const.sub contDiff_fst).prodMk contDiff_snd

/-- The derivative of the reflection is its linear part. -/
theorem hasFDerivAt_mirror (q : ℝ × ℝ) : HasFDerivAt mirror mirrorLinear q := by
  refine ((hasFDerivAt_fst.const_sub (1 : ℝ)).prodMk hasFDerivAt_snd).congr_fderiv ?_
  exact ContinuousLinearMap.ext fun v => rfl

/-- The reflection as a homeomorphism. -/
def mirrorHomeomorph : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun := mirror
  invFun := mirror
  left_inv := mirror_mirror
  right_inv := mirror_mirror
  continuous_toFun := contDiff_mirror.continuous (n := 0)
  continuous_invFun := contDiff_mirror.continuous (n := 0)

/-- The reflection keeps the strip. -/
theorem mirror_mem_strip_iff {q : ℝ × ℝ} : mirror q ∈ strip ↔ q ∈ strip := by
  show (1 - q.1, q.2) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ↔ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)
  simp only [mem_prod, mem_Icc, mem_univ, and_true]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- The reflection keeps the area of the strip. -/
theorem measurePreserving_mirror :
    MeasurePreserving mirror (volume.restrict strip) (volume.restrict strip) := by
  have h : MeasurePreserving mirror (volume : Measure (ℝ × ℝ)) volume := by
    rw [Measure.volume_eq_prod, show mirror = Prod.map ((1 : ℝ) - ·) id from rfl]
    exact (Measure.measurePreserving_sub_left _ _).prod (MeasurePreserving.id _)
  have := h.restrict_preimage CR.measurableSet_strip
  rw [show mirror ⁻¹' (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) = strip from
    ext fun q => mirror_mem_strip_iff] at this
  exact this

section WeakPartial

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- Reflecting a map with a weak partial derivative in a direction that the reflection keeps or
reverses reflects the derivative, with the sign of that direction. -/
theorem hasWeakPartial_mirror {v : ℝ × ℝ} {ε : ℝ} (hε : ε * ε = 1) (hv : mirrorLinear v = ε • v)
    {f g : ℝ × ℝ → V} (h : HasWeakPartial strip v f g) :
    HasWeakPartial strip v (f ∘ mirror) fun x => ε • g (mirror x) := by
  intro w hw hc hs
  set w' : ℝ × ℝ → ℝ := w ∘ mirror with hw'
  have hsup : tsupport w' ⊆ interior strip := by
    intro x hx
    have h1 : mirror x ∈ tsupport w :=
      tsupport_comp_subset_preimage w mirrorHomeomorph.continuous hx
    have h2 : x ∈ mirrorHomeomorph ⁻¹' interior strip := hs h1
    rwa [mirrorHomeomorph.preimage_interior, show mirrorHomeomorph ⁻¹' strip = strip from
      ext fun q => mirror_mem_strip_iff] at h2
  obtain ⟨hg, hf, he⟩ :=
    h w' (hw.comp contDiff_mirror) (hc.comp_homeomorph mirrorHomeomorph) hsup
  have hd : ∀ x, fderiv ℝ w' (mirror x) v = ε * fderiv ℝ w x v := fun x => by
    have h1 : HasFDerivAt w' _ (mirror x) :=
      ((hw.differentiable (by simp)) (mirror (mirror x))).hasFDerivAt.comp (mirror x)
        (hasFDerivAt_mirror (mirror x))
    rw [h1.fderiv, ContinuousLinearMap.comp_apply, hv, map_smul, mirror_mirror, smul_eq_mul]
  have e₁ : (fun x => w x • ε • g (mirror x)) =
      fun x => ε • ((fun x => w' x • g x) (mirror x)) := by
    funext x
    simp only [hw', Function.comp_apply, mirror_mirror]
    exact smul_comm _ _ _
  have e₂ : (fun x => fderiv ℝ w x v • (f ∘ mirror) x) =
      fun x => ε • ((fun x => fderiv ℝ w' x v • f x) (mirror x)) := by
    funext x
    simp only [Function.comp_apply, hd, smul_smul, ← mul_assoc, hε, one_mul]
  have hemb : MeasurableEmbedding mirror := mirrorHomeomorph.measurableEmbedding
  refine ⟨?_, ?_, ?_⟩
  · rw [e₁]
    exact ((measurePreserving_mirror.integrable_comp_emb hemb).2 hg).smul ε
  · rw [e₂]
    exact ((measurePreserving_mirror.integrable_comp_emb hemb).2 hf).smul ε
  · rw [e₁, e₂, integral_smul, integral_smul,
      measurePreserving_mirror.integral_comp hemb fun x => w' x • g x,
      measurePreserving_mirror.integral_comp hemb fun x => fderiv ℝ w' x v • f x, he, smul_neg]

end WeakPartial

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The action of the reflection on a jet: the derivative in `s` changes sign. -/
def mirrorJet (d : ℕ) : TR.Jet d →L[ℝ] TR.Jet d :=
  (ContinuousLinearMap.id ℝ (Fin d → ℂ)).prodMap
    ((-ContinuousLinearMap.id ℝ (Fin d → ℂ)).prodMap (ContinuousLinearMap.id ℝ (Fin d → ℂ)))

/-- The value of the action on a jet. -/
theorem mirrorJet_apply (z : TR.Jet d) : mirrorJet d z = (z.1, -z.2.1, z.2.2) := rfl

/-- Reflected jets in `L^p`. -/
def mirrorLp (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp (TR.Jet d) p (volume.restrict strip) →L[ℝ] Lp (TR.Jet d) p (volume.restrict strip) :=
  ((mirrorJet d).compLpL p (volume.restrict strip)).comp
    (Lp.compMeasurePreservingₗᵢ ℝ mirror measurePreserving_mirror).toContinuousLinearMap

/-- The values of reflected jets. -/
theorem mirrorLp_ae_eq (ξ : Lp (TR.Jet d) p (volume.restrict strip)) :
    ⇑(mirrorLp d p ξ) =ᵐ[volume.restrict strip] fun x => mirrorJet d (ξ (mirror x)) := by
  refine ((mirrorJet d).coeFn_compLpL
    (Lp.compMeasurePreservingₗᵢ ℝ mirror measurePreserving_mirror ξ)).trans ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving ξ measurePreserving_mirror] with x hx
  exact congrArg (mirrorJet d) hx

/-- Reflected jets of sections are sections. -/
theorem mirrorLp_mem (ξ : TR.StripSections d p) :
    mirrorLp d p (CR.jet ξ) ∈
      stripBoundarySpace (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d) p := by
  obtain ⟨⟨h₁, h₂⟩, -⟩ := ξ.2
  have hjet := mirrorLp_ae_eq (CR.jet ξ)
  refine ⟨⟨(hasWeakPartial_mirror (ε := -1) (by norm_num) (by simp [mirrorLinear]) h₁).congr
      ?_ ?_,
    (hasWeakPartial_mirror (ε := 1) (by norm_num) (by simp [mirrorLinear]) h₂).congr ?_ ?_⟩,
    CR.rep ξ ∘ mirror, (CR.continuousOn_rep ξ).comp mirrorHomeomorph.continuous.continuousOn
      fun x hx => mirror_mem_strip_iff.2 hx, ?_, fun t => ?_⟩
  · filter_upwards [hjet] with x hx
    exact (congrArg (fun z : TR.Jet d => z.1) hx).symm
  · filter_upwards [hjet] with x hx
    rw [neg_one_smul]
    exact (congrArg (fun z : TR.Jet d => z.2.1) hx).symm
  · filter_upwards [hjet] with x hx
    exact (congrArg (fun z : TR.Jet d => z.1) hx).symm
  · filter_upwards [hjet] with x hx
    rw [one_smul]
    exact (congrArg (fun z : TR.Jet d => z.2.2) hx).symm
  · filter_upwards [hjet, measurePreserving_mirror.quasiMeasurePreserving.ae_eq_comp
      (CR.rep_ae_eq ξ)] with x hx hx'
    exact (congrArg (fun z : TR.Jet d => z.1) hx).trans hx'
  · simp only [Function.comp_apply, mirror_apply, sub_zero, sub_self]
    exact ⟨CR.rep_mem_right ξ t, CR.rep_mem_left ξ t⟩

/-- The reflection on sections. -/
def mirrorSection (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    TR.StripSections d p →L[ℝ] TR.StripSections d p :=
  ((mirrorLp d p).comp (stripBoundarySpace (fun _ => CR.realSubspace d)
    (fun _ => CR.realSubspace d) p).subtypeL).codRestrict _ mirrorLp_mem

/-- The jets of reflected sections. -/
theorem jet_mirrorSection_ae_eq (ξ : TR.StripSections d p) :
    ⇑(CR.jet (mirrorSection d p ξ)) =ᵐ[volume.restrict strip]
      fun x => mirrorJet d (CR.jet ξ (mirror x)) :=
  mirrorLp_ae_eq (CR.jet ξ)

/-- A section reflected twice is the section. -/
theorem mirrorSection_mirrorSection (ξ : TR.StripSections d p) :
    mirrorSection d p (mirrorSection d p ξ) = ξ := by
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [jet_mirrorSection_ae_eq (mirrorSection d p ξ),
    measurePreserving_mirror.quasiMeasurePreserving.ae_eq_comp (jet_mirrorSection_ae_eq ξ)]
    with x h₁ h₂
  refine h₁.trans ((congrArg (mirrorJet d) h₂).trans ?_)
  simp [Function.comp_apply, mirror_mirror, mirrorJet_apply]

/-- The reflection on sections is an isomorphism. -/
def mirrorEquiv (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    TR.StripSections d p ≃L[ℝ] TR.StripSections d p :=
  .equivOfInverse (mirrorSection d p) (mirrorSection d p) mirrorSection_mirrorSection
    mirrorSection_mirrorSection

/-- The representative of a reflected section is the reflected representative. -/
theorem rep_mirrorSection (ξ : TR.StripSections d p) (x : ℝ × ℝ) :
    CR.rep (mirrorSection d p ξ) x = CR.rep ξ (mirror x) := by
  by_cases hx : x ∈ strip
  · refine CR.rep_eqOn (mirrorSection d p ξ) ((CR.continuousOn_rep ξ).comp
      mirrorHomeomorph.continuous.continuousOn fun x hx => mirror_mem_strip_iff.2 hx) ?_ hx
    filter_upwards [jet_mirrorSection_ae_eq ξ,
      measurePreserving_mirror.quasiMeasurePreserving.ae_eq_comp (CR.rep_ae_eq ξ)] with x h₁ h₂
    rw [h₁]
    exact h₂
  · rw [CR.rep_of_notMem _ hx, CR.rep_of_notMem _ fun h => hx (mirror_mem_strip_iff.1 h)]

/-- The reflected values in `L^p` with the opposite sign. -/
def negMirrorValue (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp (Fin d → ℂ) p (volume.restrict strip) →L[ℝ] Lp (Fin d → ℂ) p (volume.restrict strip) :=
  -(Lp.compMeasurePreservingₗᵢ ℝ mirror measurePreserving_mirror).toContinuousLinearMap

/-- The values of reflected classes. -/
theorem negMirrorValue_ae_eq (f : Lp (Fin d → ℂ) p (volume.restrict strip)) :
    ⇑(negMirrorValue d p f) =ᵐ[volume.restrict strip] fun x => -f (mirror x) := by
  filter_upwards [Lp.coeFn_neg (Lp.compMeasurePreserving mirror measurePreserving_mirror f),
    Lp.coeFn_compMeasurePreserving f measurePreserving_mirror] with x h₁ h₂
  exact h₁.trans (congrArg Neg.neg h₂)

/-- A class reflected twice with two signs is the class. -/
theorem negMirrorValue_negMirrorValue (f : Lp (Fin d → ℂ) p (volume.restrict strip)) :
    negMirrorValue d p (negMirrorValue d p f) = f := by
  refine Lp.ext ?_
  filter_upwards [negMirrorValue_ae_eq (negMirrorValue d p f),
    measurePreserving_mirror.quasiMeasurePreserving.ae_eq_comp (negMirrorValue_ae_eq f)]
    with x h₁ h₂
  refine h₁.trans ((congrArg Neg.neg h₂).trans ?_)
  simp [mirror_mirror]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {a a' : TR.LeadCoeff d P}
  {b b' : TR.ZeroCoeff d P}

omit [Fact (1 ≤ p)] [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The expression with reflected coefficients at reflected jets. -/
theorem jetExpr_mirror (ha : ∀ x z, a' x z = -a (mirror x) z)
    (hb : ∀ x z, b' x z = -b (mirror x) z) (x : ℝ × ℝ) (c : P) (z : TR.Jet d) :
    TR.jetExpr a' b' x (c, mirrorJet d z) = -TR.jetExpr a b (mirror x) (c, z) := by
  simp only [TR.jetExpr, mirrorJet_apply, ha, hb, _root_.neg_apply]
  abel

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The equation with reflected coefficients is the reflected equation. -/
theorem stripMap_mirror (ha : ∀ x z, a' x z = -a (mirror x) z)
    (hb : ∀ x z, b' x z = -b (mirror x) z) (c : P) (ξ : TR.StripSections d p) :
    TR.stripMap a' b' (c, mirrorSection d p ξ) =
      negMirrorValue d p (TR.stripMap a b (c, ξ)) := by
  set f : ℝ × ℝ → Fin d → ℂ := fun x => TR.jetExpr a b x (c, CR.jet ξ x) with hf
  set f' : ℝ × ℝ → Fin d → ℂ :=
    fun x => TR.jetExpr a' b' x (c, CR.jet (mirrorSection d p ξ) x) with hf'
  have he : f' =ᵐ[volume.restrict strip] fun x => -f (mirror x) := by
    filter_upwards [jet_mirrorSection_ae_eq ξ] with x hx
    rw [hf', hf]
    simp only [hx, jetExpr_mirror ha hb]
  unfold TR.stripMap
  by_cases h : MemLp f p (volume.restrict strip)
  · have h' : MemLp f' p (volume.restrict strip) :=
      (h.comp_measurePreserving measurePreserving_mirror).neg.ae_eq he.symm
    rw [dif_pos h, dif_pos h']
    refine Lp.ext ?_
    filter_upwards [h'.coeFn_toLp, negMirrorValue_ae_eq (h.toLp f),
      measurePreserving_mirror.quasiMeasurePreserving.ae_eq_comp h.coeFn_toLp, he]
      with x h₁ h₂ h₃ h₄
    rw [h₁, h₂, h₄]
    exact congrArg Neg.neg h₃.symm
  · have h' : ¬MemLp f' p (volume.restrict strip) := fun h' => h <| by
      have h2 := ((h'.ae_eq he).comp_measurePreserving measurePreserving_mirror).neg
      refine h2.ae_eq (Filter.Eventually.of_forall fun x => ?_)
      simp [mirror_mirror]
    rw [dif_neg h, dif_neg h', map_zero]

/-- **Regular zeros go to regular zeros under the reflection.** -/
theorem isRegularZero_mirror (ha : ∀ x z, a' x z = -a (mirror x) z)
    (hb : ∀ x z, b' x z = -b (mirror x) z) {c : P} {ξ : TR.StripSections d p}
    (h : TR.IsRegularZero a b (c, ξ)) :
    TR.IsRegularZero a' b' (c, mirrorSection d p ξ) := by
  set e : (P × TR.StripSections d p) ≃L[ℝ] (P × TR.StripSections d p) :=
    (ContinuousLinearEquiv.refl ℝ P).prodCongr (mirrorEquiv d p) with he
  set n : Lp (Fin d → ℂ) p (volume.restrict strip) ≃L[ℝ]
      Lp (Fin d → ℂ) p (volume.restrict strip) :=
    .equivOfInverse (negMirrorValue d p) (negMirrorValue d p) negMirrorValue_negMirrorValue
      negMirrorValue_negMirrorValue with hn
  have hmap : TR.stripMap a' b' = n ∘ (TR.stripMap a b ∘ e) := funext fun z => by
    show _ = negMirrorValue d p (TR.stripMap a b (z.1, mirrorSection d p z.2))
    rw [← stripMap_mirror ha hb, mirrorSection_mirrorSection]
  refine ⟨?_, fun g => ?_⟩
  · rw [stripMap_mirror ha hb, h.1, map_zero]
  · obtain ⟨δ, hδ⟩ := h.2 (n.symm g)
    refine ⟨mirrorSection d p δ, ?_⟩
    have hz : e (c, mirrorSection d p ξ) = (c, ξ) :=
      Prod.ext rfl (mirrorSection_mirrorSection ξ)
    have hδ' : e (0, mirrorSection d p δ) = (0, δ) :=
      Prod.ext rfl (mirrorSection_mirrorSection δ)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at hδ ⊢
    rw [hmap, n.comp_fderiv, e.comp_right_fderiv, hz]
    show n (fderiv ℝ (TR.stripMap a b) (c, ξ) (e (0, mirrorSection d p δ))) = g
    rw [hδ', hδ, n.apply_symm_apply]

end HeegaardFloer.Conjugation
