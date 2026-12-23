/-
The orientation of rectangles that gauges along their readings define.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Coordinates.Setting
import Canon.Lemmas.FloerTheory.RectangleSigns.Gauge.Setting
import Canon.Lemmas.FloerTheory.RectangleSigns.Model.HeightSign
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.MovedChart
import Canon.Lemmas.FloerAnalysis.TRI.GaugeTransfer
import Canon.Lemmas.FloerAnalysis.TRI.StripFramedEnds

/-!
# The orientation of rectangles

The band move carries a reading at the height `h` with the translation `δ` to a section at the
height `H = h + δ`.  A gauge along it turns the linearisation into the operator of a framed strip
with the ends of the framed quadruple, so an orientation of the potentials with these ends at the
height `H` signs its borders, moved and conjugated.  The value is zero where there is no gauge.

## Main definitions

* `FloerTheory.RectangleSigns.gaugeBorder`: a border in a frame of the sections.
* `FloerTheory.RectangleSigns.IsGaugedReading`: a gauge along the moved section of a reading.
* `FloerTheory.RectangleSigns.gaugedBandSign`: the sign that a gauge gives.
* `FloerTheory.RectangleSigns.rectangleOrientation`: the orientation.
-/

open Set Metric Filter MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open FloerAnalysis.Orientation
open FarTopology.InstantonClosed (BorderEquiv)
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace FloerTheory.RectangleSigns

section Gauge

variable {d : ℕ} {H : ℝ} {G : ℝ × ℝ → RealLinearMaps d}

/-- The field `G` and its pointwise inverse change frames of sections at the height `H`. -/
structure IsInvertibleGauge (H : ℝ) (G : ℝ × ℝ → RealLinearMaps d) : Prop where
  gauge : Punctured.IsScaledGauge ({0, H} : Finset ℝ) G
  inverse : Punctured.IsScaledGauge ({0, H} : Finset ℝ) fun x => Ring.inverse (G x)
  isUnit : ∀ x ∈ openStrip, IsUnit (G x)

variable (hH : 1 / 5 ≤ H) (hG : IsInvertibleGauge H G)
include hG

/-- An invertible gauge gives isomorphisms of the sections and of the right-hand sides. -/
theorem IsInvertibleGauge.exists_equiv :
    ∃ (e : RectangleW d hH ≃L[ℝ] RectangleW d hH) (e' : RectangleE d H ≃L[ℝ] RectangleE d H),
      (∀ η : RectangleW d hH,
        ⇑(e η : Lp (TR.Jet d) 4 (puncturedMeasure ({0, H} : Finset ℝ)))
          =ᵐ[puncturedMeasure ({0, H} : Finset ℝ)] fun x =>
          Punctured.gaugeField ({0, H} : Finset ℝ) G x
            ((η : Lp (TR.Jet d) 4 (puncturedMeasure ({0, H} : Finset ℝ))) x)) ∧
      ∀ f, e' f =ᵐ[puncturedMeasure ({0, H} : Finset ℝ)] fun x => G x (f x) :=
  Punctured.exists_gaugeEquiv hG.gauge hG.inverse fun x hx v =>
    ⟨DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hG.isUnit x hx)) v,
      DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hG.isUnit x hx)) v⟩

/-- The sections in the frame `G`. -/
def gaugeSections : RectangleW d hH ≃L[ℝ] RectangleW d hH :=
  (hG.exists_equiv hH).choose

/-- The right-hand sides in the frame `G`. -/
def gaugeFields : RectangleE d H ≃L[ℝ] RectangleE d H :=
  (hG.exists_equiv hH).choose_spec.choose

/-- The stored jet in the frame. -/
theorem coeFn_gaugeSections (η : RectangleW d hH) :
    ⇑(gaugeSections hH hG η : Lp (TR.Jet d) 4 (puncturedMeasure ({0, H} : Finset ℝ)))
      =ᵐ[puncturedMeasure ({0, H} : Finset ℝ)] fun x =>
      Punctured.gaugeField ({0, H} : Finset ℝ) G x
        ((η : Lp (TR.Jet d) 4 (puncturedMeasure ({0, H} : Finset ℝ))) x) :=
  (hG.exists_equiv hH).choose_spec.choose_spec.1 η

/-- The right-hand side in the frame. -/
theorem coeFn_gaugeFields (f : RectangleE d H) :
    gaugeFields hH hG f =ᵐ[puncturedMeasure ({0, H} : Finset ℝ)] fun x => G x (f x) :=
  (hG.exists_equiv hH).choose_spec.choose_spec.2 f

/-- The isomorphisms of a gauge, for borders, into the frame. -/
def gaugeBorderEquiv : BorderEquiv ((⊤ : Submodule ℝ (RectangleW d hH)) : Set (RectangleW d hH))
    ((⊤ : Submodule ℝ (RectangleE d H)) : Set (RectangleE d H))
    (boundedForms (RectangleW d hH))
    ((⊤ : Submodule ℝ (RectangleW d hH)) : Set (RectangleW d hH))
    ((⊤ : Submodule ℝ (RectangleE d H)) : Set (RectangleE d H))
    (boundedForms (RectangleW d hH)) where
  unknown := (gaugeSections hH hG).symm.toLinearEquiv
  rhs := (gaugeFields hH hG).symm.toLinearEquiv
  mem_unknown _ := ⟨fun _ => trivial, fun _ => trivial⟩
  mem_rhs _ := ⟨fun _ => trivial, fun _ => trivial⟩
  mem_form := comp_mem_boundedForms_iff (gaugeSections hH hG).symm

/-- The border read in the frame. -/
def gaugeBorder (b : RectangleBorder d hH) : RectangleBorder d hH :=
  (gaugeBorderEquiv hH hG).push b

/-- The operator read in the frame. -/
def gaugeOperator (D : RectangleW d hH →L[ℝ] RectangleE d H) :
    RectangleW d hH →L[ℝ] RectangleE d H :=
  ((gaugeFields hH hG).symm : RectangleE d H →L[ℝ] RectangleE d H) ∘L D ∘L
    (gaugeSections hH hG : RectangleW d hH →L[ℝ] RectangleW d hH)

/-- The isomorphisms intertwine an operator with that in the frame. -/
theorem gaugeOperator_intertwines (D : RectangleW d hH →L[ℝ] RectangleE d H)
    (u : RectangleW d hH) :
    gaugeOperator hH hG D ((gaugeBorderEquiv hH hG).unknown u) =
      (gaugeBorderEquiv hH hG).rhs (D u) :=
  congrArg (fun η => (gaugeFields hH hG).symm (D η)) ((gaugeSections hH hG).apply_symm_apply u)

/-- Framings read in the frame are framings. -/
theorem isRectangleFraming_gaugeBorder {D : RectangleW d hH →L[ℝ] RectangleE d H}
    {b : RectangleBorder d hH} :
    IsRectangleFraming (gaugeBorder hH hG b) (gaugeOperator hH hG D) ↔ IsRectangleFraming b D :=
  (gaugeBorderEquiv hH hG).isFraming_push_iff (gaugeOperator_intertwines hH hG D) b

/-- The frame keeps relative signs. -/
theorem relSign_gaugeBorder (D : RectangleW d hH →L[ℝ] RectangleE d H)
    (b b' : RectangleBorder d hH) :
    relSign (gaugeOperator hH hG D) ((⊤ : Submodule ℝ (RectangleW d hH)) : Set _)
        (⊤ : Submodule ℝ (RectangleE d H)) (boundedForms (RectangleW d hH))
        (gaugeBorder hH hG b) (gaugeBorder hH hG b') =
      relSign D ((⊤ : Submodule ℝ (RectangleW d hH)) : Set _)
        (⊤ : Submodule ℝ (RectangleE d H)) (boundedForms (RectangleW d hH)) b b' :=
  (gaugeBorderEquiv hH hG).relSign_push (gaugeOperator_intertwines hH hG D)
    (fun _ _ _ _ => trivial) trivial b b'

end Gauge

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- The structures of the family at the height `H` along `f`, scaled towards `i`, in the frame
`G`. -/
def gaugedStructure (J : RectangleFields S d) (H : ℝ)
    (Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d) (f : ℝ × ℝ → Fin d → ℂ)
    (G : ℝ × ℝ → RealLinearMaps d) : ℝ × ℝ × ℝ → RealLinearMaps d :=
  stripStructure (rectangleStrip H) Φ (fun q => G q.1) (fun p => J (H, trianglePoint p)) f

/-- The term of order zero of the linearisation at `f` in the frame `G`. -/
def gaugedTerm (J : RectangleFields S d) (H : ℝ)
    (Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d) (f : ℝ × ℝ → Fin d → ℂ)
    (G : ℝ × ℝ → RealLinearMaps d) : ℝ × ℝ → RealLinearMaps d :=
  stripTerm Φ (fun q => G q.1) (fun p => J (H, trianglePoint p)) f

/-- The sign of a border at the height `H` that the gauge `G` along `f` gives, for an orientation
`s` of the potentials there. -/
def gaugedSign (J : RectangleFields S d) {H : ℝ} (hH : 1 / 5 ≤ H)
    (s : (ℝ × ℝ → RealLinearMaps d) → RectangleBorder d hH → ℤ)
    (Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d) (f : ℝ × ℝ → Fin d → ℂ)
    {G : ℝ × ℝ → RealLinearMaps d} (hG : IsInvertibleGauge H G) (b : RectangleBorder d hH) : ℤ :=
  rectangleFramedSign hH s (gaugedStructure J H Φ f G) (gaugedTerm J H Φ f G) (gaugeBorder hH hG b)

variable {Ta Tb Tc Td : Set (SymmetricProductSpace S d)}

/-- A gauge of the framed quadruple with the shift `k` along the section that the band move makes
of `(δ, ξ)` at the height `h + δ`. -/
structure IsGaugedReading (F : FramedQuadruple (d := d) Ta Tb Tc Td)
    (x y z v : SymmetricProductSpace S d) {h : ℝ} (hh : 1 / 5 ≤ h)
    (Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d) (δ : ℝ) (ξ : RectangleW d hh) (k : ℤ)
    (G : ℝ × ℝ → RealLinearMaps d) : Prop where
  abs_lt : |δ| < bandRadius h
  le_height : 1 / 5 ≤ h + δ
  gauge : IsRectangleGauge F (h + δ) (moveChart (bandBack h δ) Φ) x y z v k
    (Punctured.rep ξ ∘ movePoint (bandBack h δ)) G
  invertible : IsInvertibleGauge (h + δ) G

/-- The value at a border that one gauge along a reading gives. -/
def gaugedBandSign (J : RectangleFields S d) {F : FramedQuadruple (d := d) Ta Tb Tc Td}
    (sgn : (Fin 4 → Fin d → ℝ) → ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
      (ℝ × ℝ → RealLinearMaps d) → RectangleBorder d hH → ℤ)
    {x y z v : SymmetricProductSpace S d} {h : ℝ} {hh : 1 / 5 ≤ h}
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d} {δ : ℝ} {ξ : RectangleW d hh} {k : ℤ}
    {G : ℝ × ℝ → RealLinearMaps d} (hr : IsGaugedReading F x y z v hh Φ δ ξ k G)
    (b : RectangleBorder d hh) : ℤ :=
  gaugedSign J hr.le_height (sgn (F.angles x y z v k) (h + δ) hr.le_height)
    (moveChart (bandBack h δ) Φ) (Punctured.rep ξ ∘ movePoint (bandBack h δ)) hr.invertible
    (moveBorder (isHeightMove_bandBack hh hr.abs_lt) hr.le_height hh b)

open Classical in
/-- The orientation of the rectangles with the vertices `x`, `y`, `z`, `v`: the value of a gauge,
zero where there is none. -/
def rectangleOrientation (J : RectangleFields S d) (F : FramedQuadruple (d := d) Ta Tb Tc Td)
    (sgn : (Fin 4 → Fin d → ℝ) → ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
      (ℝ × ℝ → RealLinearMaps d) → RectangleBorder d hH → ℤ)
    (x y z v : SymmetricProductSpace S d) : RectangleSignFunction S d :=
  fun _ hh Φ δ ξ b =>
    if hr : ∃ kG : ℤ × (ℝ × ℝ → RealLinearMaps d), IsGaugedReading F x y z v hh Φ δ ξ kG.1 kG.2
    then gaugedBandSign J sgn hr.choose_spec b
    else 0

/-- Where there is a gauge, the orientation is the value of one. -/
theorem exists_rectangleOrientation_eq (J : RectangleFields S d)
    {F : FramedQuadruple (d := d) Ta Tb Tc Td}
    (sgn : (Fin 4 → Fin d → ℝ) → ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
      (ℝ × ℝ → RealLinearMaps d) → RectangleBorder d hH → ℤ)
    {x y z v : SymmetricProductSpace S d} {h : ℝ} {hh : 1 / 5 ≤ h}
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d} {δ : ℝ} {ξ : RectangleW d hh} {k : ℤ}
    {G : ℝ × ℝ → RealLinearMaps d} (hr : IsGaugedReading F x y z v hh Φ δ ξ k G) :
    ∃ (k' : ℤ) (G' : ℝ × ℝ → RealLinearMaps d)
      (hr' : IsGaugedReading F x y z v hh Φ δ ξ k' G'),
      ∀ b, rectangleOrientation J F sgn x y z v h hh Φ δ ξ b = gaugedBandSign J sgn hr' b := by
  have he : ∃ kG : ℤ × (ℝ × ℝ → RealLinearMaps d),
      IsGaugedReading F x y z v hh Φ δ ξ kG.1 kG.2 := ⟨(k, G), hr⟩
  exact ⟨_, _, he.choose_spec, fun b => dif_pos he⟩

end FloerTheory.RectangleSigns

end
