/-
The linearised equation in two chart families at the height of a rectangle.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Coordinates.Setting
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.Readings
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.PointwiseEquiv
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedValues

/-!
# The conjugation by a change of chart

At a zero of the equation the derivatives of the fibres of the change between two chart families
give isomorphisms of the sections and of the right-hand sides that carry the derivative in the
height and the section in one family to that in the other, the height column included.

## Main results

* `FloerTheory.RectangleSigns.eq_of_rep_eqOn_interior`: sections with the same values are one.
* `FloerTheory.RectangleSigns.exists_changeSections`: the change of the sections.
* `FloerTheory.RectangleSigns.exists_chartConjugation`: **the conjugation**.
-/

open Set Metric Filter MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {h : ℝ} {hh : 1 / 5 ≤ h}

/-- Sections with the same values inside the strip are one. -/
theorem eq_of_rep_eqOn_interior {u w : RectangleW d hh}
    (he : EqOn (Punctured.rep u) (Punctured.rep w) (interior strip)) : u = w := by
  refine sub_eq_zero.1 (Punctured.eq_zero_of_rep_ae (by norm_num) (by norm_num) ?_)
  filter_upwards [Punctured.ae_mem_interior ({0, h} : Finset ℝ)] with p hp
  simp [he hp]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Φ Φ' : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ Ψ' : (ℝ × ℝ) × X → Fin d → ℂ}
  {V V' : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W W' : Set ((ℝ × ℝ) × X)} {ξ ξ' : RectangleW d hh}
  (hf : GLUA.IsChartFamily Φ Ψ V W) (hf' : GLUA.IsChartFamily Φ' Ψ' V' W')
  (hT : Punctured.IsBoundedChange Φ Ψ' V W' ξ ξ') (hT' : Punctured.IsBoundedChange Φ' Ψ V' W ξ' ξ)
  (hsm : ContDiffOn ℝ ∞ (Punctured.rep ξ) (interior strip))
  (hsm' : ContDiffOn ℝ ∞ (Punctured.rep ξ') (interior strip))

include hf hf' hT hsm in
/-- The change of the sections is a continuous map with the changed values. -/
theorem exists_changeSectionsMap
    (hinj : ∀ x ∈ interior strip, Function.Injective
      (Punctured.fibreField (GLUA.transition Φ Ψ') (x, Punctured.rep ξ x))) :
    ∃ G : RectangleW d hh →L[ℝ] RectangleW d hh,
      (∀ η, ∀ᵐ x ∂puncturedMeasure ({0, h} : Finset ℝ),
        (G η : Lp (TR.Jet d) 4 (puncturedMeasure ({0, h} : Finset ℝ))) x =
          Punctured.fieldJet (Punctured.fibreField (GLUA.transition Φ Ψ') (x, Punctured.rep ξ x))
            (Punctured.scale ({0, h} : Finset ℝ) x • fderiv ℝ (fun y =>
              Punctured.fibreField (GLUA.transition Φ Ψ') (y, Punctured.rep ξ y)) x)
            ((η : Lp (TR.Jet d) 4 (puncturedMeasure ({0, h} : Finset ℝ))) x)) ∧
      ∀ η, ∀ x ∈ interior strip, Punctured.rep (G η) x =
        Punctured.fibreField (GLUA.transition Φ Ψ') (x, Punctured.rep ξ x) (Punctured.rep η x) := by
  obtain ⟨G, -, hG⟩ := Punctured.exists_changeMap (p := 4) (by norm_num) (by norm_num) hf hf' hT
    hsm hinj
  have hGc : Continuous G := continuous_of_ae_apply (by norm_num) (by norm_num) G
    (L := fun x => Punctured.fieldJet
      (Punctured.fibreField (GLUA.transition Φ Ψ') (x, Punctured.rep ξ x))
      (Punctured.scale ({0, h} : Finset ℝ) x •
        fderiv ℝ (fun y => Punctured.fibreField (GLUA.transition Φ Ψ') (y, Punctured.rep ξ y)) x))
    (fun x => by unfold Punctured.fieldJet; fun_prop) hG
  refine ⟨⟨G, hGc⟩, hG, fun η x hx => ?_⟩
  have hFs : ContDiffOn ℝ ∞ (Punctured.fibreField (GLUA.transition Φ Ψ'))
      (GLUA.transitionDomain Φ V W') :=
    ((GLUA.contDiffOn_transition hf hf').fderiv_of_isOpen
      (GLUA.isOpen_transitionDomain hf hf') le_rfl).clm_comp contDiffOn_const
  refine Measure.eqOn_open_of_ae_eq (μ := volume) (f := Punctured.rep (G η))
    (g := fun y => Punctured.fibreField (GLUA.transition Φ Ψ') (y, Punctured.rep ξ y)
      (Punctured.rep η y)) ?_ isOpen_interior
    ((Punctured.continuousOn_rep _).mono Punctured.interior_strip_subset)
    ((hFs.continuousOn.comp (continuousOn_id.prodMk hsm.continuousOn) fun y hy =>
      hT.mem y (Punctured.interior_strip_subset hy)).clm_apply
      ((Punctured.continuousOn_rep _).mono Punctured.interior_strip_subset)) hx
  refine ae_restrict_of_ae_restrict_of_subset interior_subset
    ((Punctured.absolutelyContinuous_puncturedMeasure (C := ({0, h} : Finset ℝ))).ae_le ?_)
  filter_upwards [Punctured.rep_ae_eq (G η), Punctured.rep_ae_eq η, hG η] with y h₁ h₂ h₃
  rw [← h₁, ← h₂]
  exact congrArg Prod.fst h₃

include hf hf' hT hT' hsm hsm' in
/-- **The change of the sections and of the right-hand sides** are isomorphisms. -/
theorem exists_changeSections :
    ∃ (P : RectangleW d hh ≃L[ℝ] RectangleW d hh) (Q : RectangleE d h ≃L[ℝ] RectangleE d h),
      (∀ η, ∀ᵐ x ∂puncturedMeasure ({0, h} : Finset ℝ),
        (P η : Lp (TR.Jet d) 4 (puncturedMeasure ({0, h} : Finset ℝ))) x =
          Punctured.fieldJet (Punctured.fibreField (GLUA.transition Φ Ψ') (x, Punctured.rep ξ x))
            (Punctured.scale ({0, h} : Finset ℝ) x • fderiv ℝ (fun y =>
              Punctured.fibreField (GLUA.transition Φ Ψ') (y, Punctured.rep ξ y)) x)
            ((η : Lp (TR.Jet d) 4 (puncturedMeasure ({0, h} : Finset ℝ))) x)) ∧
      (∀ η, ∀ x ∈ interior strip, Punctured.rep (P η) x =
        Punctured.fibreField (GLUA.transition Φ Ψ') (x, Punctured.rep ξ x) (Punctured.rep η x)) ∧
      ∀ f, ⇑(Q f) =ᵐ[puncturedMeasure ({0, h} : Finset ℝ)] fun x =>
        Punctured.fibreField (GLUA.transition Φ Ψ') (x, Punctured.rep ξ x) (f x) := by
  have hmem : ∀ {x}, x ∈ interior strip → x ∈ Punctured.puncturedStrip ({0, h} : Finset ℝ) :=
    fun hx => Punctured.interior_strip_subset hx
  have hl : ∀ x ∈ interior strip, Function.LeftInverse
      (Punctured.fibreField (GLUA.transition Φ' Ψ) (x, Punctured.rep ξ' x))
      (Punctured.fibreField (GLUA.transition Φ Ψ') (x, Punctured.rep ξ x)) :=
    fun x hx => hT.fibreField_inverse hf hf' (hmem hx)
  have hl' : ∀ x ∈ interior strip, Function.LeftInverse
      (Punctured.fibreField (GLUA.transition Φ Ψ') (x, Punctured.rep ξ x))
      (Punctured.fibreField (GLUA.transition Φ' Ψ) (x, Punctured.rep ξ' x)) :=
    fun x hx => hT'.fibreField_inverse hf' hf (hmem hx)
  obtain ⟨G, hG, hGr⟩ := exists_changeSectionsMap hf hf' hT hsm fun x hx => (hl x hx).injective
  obtain ⟨G', -, hG'r⟩ :=
    exists_changeSectionsMap hf' hf hT' hsm' fun x hx => (hl' x hx).injective
  obtain ⟨M, hM⟩ := hT.exists_fieldMap hf hf' hsm
  obtain ⟨M', hM'⟩ := hT'.exists_fieldMap hf' hf hsm'
  refine ⟨ContinuousLinearEquiv.equivOfInverse G G'
      (fun η => eq_of_rep_eqOn_interior fun x hx => by rw [hG'r _ x hx, hGr _ x hx, hl x hx])
      (fun η => eq_of_rep_eqOn_interior fun x hx => by rw [hGr _ x hx, hG'r _ x hx, hl' x hx]),
    ContinuousLinearEquiv.equivOfInverse M M' (fun f => Lp.ext ?_) (fun f => Lp.ext ?_),
    hG, hGr, hM⟩
  · filter_upwards [hM' (M f), hM f, Punctured.ae_mem_interior ({0, h} : Finset ℝ)]
      with x h₁ h₂ hx
    rw [h₁, h₂, hl x hx]
  · filter_upwards [hM (M' f), hM' f, Punctured.ae_mem_interior ({0, h} : Finset ℝ)]
      with x h₁ h₂ hx
    rw [h₁, h₂, hl' x hx]

section Equation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {J : RectangleFields S d} {Ta Tb Tc Td : Set (SymmetricProductSpace S d)}
  {x y z v : SymmetricProductSpace S d}
  {Φ Φ' : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
  {Ψ Ψ' : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ}
  {V V' : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W W' : Set ((ℝ × ℝ) × SymmetricProductSpace S d)}
  {U : Set (EuclideanSpace ℝ (Fin 0) × ℝ)} {ρ ρ' R R' S₁ S₂ δ : ℝ}

/-- **The conjugation.**  At a zero read in two chart families the change of charts carries the
derivative in the height and the section in one family into that in the other. -/
theorem exists_chartConjugation
    (hc : IsRectangleChart Ta Tb Tc Td h x y z v Φ Ψ V W ρ R)
    (hc' : IsRectangleChart Ta Tb Tc Td h x y z v Φ' Ψ' V' W' ρ' R')
    (hab : Punctured.IsPuncturedCoeff ({0, h} : Finset ℝ) U ρ S₁
      (rectangleLead h Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
      (rectangleZero h Φ fun _ : EuclideanSpace ℝ (Fin 0) => J))
    (hab' : Punctured.IsPuncturedCoeff ({0, h} : Finset ℝ) U ρ' S₂
      (rectangleLead h Φ' fun _ : EuclideanSpace ℝ (Fin 0) => J)
      (rectangleZero h Φ' fun _ : EuclideanSpace ℝ (Fin 0) => J))
    (hU : (0, δ) ∈ U) {ξ ξ' : RectangleW d hh} (hξ : IsDecayingSection hh ρ ξ)
    (hξ' : IsDecayingSection hh ρ' ξ')
    (he : ∀ p ∈ rectangleStrip h, Φ (p, Punctured.rep ξ p) = Φ' (p, Punctured.rep ξ' p))
    (h0 : rectangleEquation h Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J) ((0, δ), ξ) = 0) :
    ∃ (P : RectangleW d hh ≃L[ℝ] RectangleW d hh) (Q : RectangleE d h ≃L[ℝ] RectangleE d h),
      (∀ t η, Q (heightLinearization J hh Φ δ ξ (t, η)) =
        heightLinearization J hh Φ' δ ξ' (t, P η)) ∧
      (∀ η, ∀ p ∈ interior strip, Punctured.rep (P η) p =
        Punctured.fibreField (GLUA.transition Φ Ψ') (p, Punctured.rep ξ p)
          (Punctured.rep η p)) ∧
      ∀ f, ⇑(Q f) =ᵐ[puncturedMeasure ({0, h} : Finset ℝ)] fun p =>
        Punctured.fibreField (GLUA.transition Φ Ψ') (p, Punctured.rep ξ p) (f p) := by
  have hf := hc.isChartFamily
  have hf' := hc'.isChartFamily
  have hsub : interior strip ⊆ rectangleStrip h := fun p hp =>
    openStrip_subset_rectangleStrip h (Punctured.interior_strip_eq_openStrip ▸ hp)
  have hsm := hξ.smooth.mono hsub
  have hsm' := hξ'.smooth.mono hsub
  have hT := hc.isBoundedChange hc' (by norm_num) (by norm_num) hξ.norm_le hξ'.norm_le he
  have hT' := hc'.isBoundedChange hc (by norm_num) (by norm_num) hξ'.norm_le hξ.norm_le
    fun p hp => (he p hp).symm
  obtain ⟨P, Q, hP, hPr, hQ⟩ := exists_changeSections hf hf' hT hT' hsm hsm'
  obtain ⟨hval, hder⟩ := fderiv_rectangleEquation_ae (hC := isSpaced_pair hh) (p := 4)
    (by norm_num) (by norm_num) hc.height_pos hab hU hξ.norm_le
  obtain ⟨-, hder'⟩ := fderiv_rectangleEquation_ae (hC := isSpaced_pair hh) (p := 4)
    (by norm_num) (by norm_num) hc.height_pos hab' hU hξ'.norm_le
  refine ⟨P, Q, fun t η => Lp.ext ?_, hPr, hQ⟩
  rw [h0] at hval
  filter_upwards [hQ (heightLinearization J hh Φ δ ξ (t, η)), hder (0, t) η, hder' (0, t) (P η),
    hval, Lp.coeFn_zero (Fin d → ℂ) 4 (puncturedMeasure ({0, h} : Finset ℝ)),
    hT.jet_ae_eq hf hf' hsm hsm', hP η] with p h₁ h₂ h₃ h₄ h₅ h₆ h₇
  obtain ⟨hp, e, e'⟩ := h₆
  have hps := Punctured.interior_strip_subset (C := ({0, h} : Finset ℝ)) hp
  obtain ⟨η₀, eη⟩ : ∃ η₀, (η : Lp (TR.Jet d) 4 (puncturedMeasure ({0, h} : Finset ℝ))) p =
      Punctured.scaleJet (Punctured.scale ({0, h} : Finset ℝ) p) η₀ :=
    ⟨_, (Punctured.scaleJet_inv (Punctured.scale_spec _ p).1.ne' _).symm⟩
  have eP := (h₇.trans (congrArg (Punctured.fieldJet _ _) eη)).trans
    (Punctured.fieldJet_scaleJet (GLUA.isOpen_transitionDomain hf hf')
      (GLUA.contDiffOn_transition hf hf')
      ((hsm.contDiffAt (isOpen_interior.mem_nhds hp)).differentiableAt (by simp))
      (hT.mem p hps) (Punctured.scale ({0, h} : Finset ℝ) p) η₀)
  have h0' := h₄.symm.trans h₅
  rw [e, bandExpr_scaleJet, Pi.zero_apply, smul_eq_zero] at h0'
  have hb : Punctured.rep ξ p ∈ ball (0 : Fin d → ℂ) ρ :=
    let ⟨_, hr, hle⟩ := hξ.norm_le
    mem_ball_zero_iff.2 ((hle p).trans_lt hr)
  have hb' : GLUA.transition Φ Ψ' (p, Punctured.rep ξ p) ∈ ball (0 : Fin d → ℂ) ρ' :=
    let ⟨_, hr, hle⟩ := hξ'.norm_le
    mem_ball_zero_iff.2 (((congrArg norm (hT.eq_rep p hps)).trans_le (hle p)).trans_lt hr)
  refine h₁.trans (Eq.trans ?_ (show _ = _ from h₃).symm)
  rw [show heightLinearization J hh Φ δ ξ (t, η) p = _ from h₂, e, e', eP, eη]
  exact (fderiv_bandExpr_change hf hf' hab hab' hU hps
    (j := (Punctured.rep ξ p, fderiv ℝ (Punctured.rep ξ) p (1, 0),
      fderiv ℝ (Punctured.rep ξ) p (0, 1)))
    (hT.mem p hps) hb hb' (h0'.resolve_left (Punctured.scale_spec _ p).1.ne') (0, t) η₀).symm

end Equation

end FloerTheory.RectangleSigns

end
