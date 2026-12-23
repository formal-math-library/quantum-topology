/-
The sign of the border by the height column and a form is constant near a spliced section.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.GluedCut
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.Transport
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexLaw.ColumnSegment
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexLaw.UniformFraming

/-!
# Constancy near a section spliced at an infinite end

Where one column and a form complete the linearisations along a segment of decaying sections and
translations, and with the height column at one end all columns between the two, the border by
the height column and the form at that end has the sign of the border by the one column and the
form at the other (Ozsváth and Szabó, proof of Theorem 8.16, with signs).

## Main results

* `FloerTheory.RectangleSigns.rectangleOrientation_coordinateBorder_eq`: the comparison.
-/

open Set Metric Filter MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open FloerAnalysis.Orientation
open FloerAnalysis.Punctured (IsPuncturedCoeff puncturedDomain)
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace FloerTheory.RectangleSigns

section Multi

open FloerAnalysis.MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
  {ς : Fin 4 → ℝ → ℝ} {J : RectangleFields D.Surface D.d}
  (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P ς J)
  {x y z v : SymmetricProductSpace D.Surface D.d}
  {M : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))}
  (hS : IsRectangleSpace (D.curve i) (D.curve j) (D.curve l) (D.curve o) J x y z v M)
  {F : FramedQuadruple (d := D.d) (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))} (hF : F.ExtendsLocally)
  {sgn : (Fin 4 → Fin D.d → ℝ) → ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
    (ℝ × ℝ → RealLinearMaps D.d) → RectangleBorder D.d hH → ℤ}
  (hsgn : ∀ k, IsRectangleSignSystem (F.angles x y z v k) (sgn (F.angles x y z v k)))
  (hφ : ∀ k, IsGenericEnds (F.angles x y z v k))
  {h : ℝ} {hh : 1 / 5 ≤ h} {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R r : ℝ}
  (hc : IsRectangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) h x y z v Φ Ψ V W ρ R)

include hS hc in
/-- The slice is continuous along a continuous path of translations and small sections. -/
theorem continuous_sliceLinearization_path {δ : ℝ → ℝ} {ξ : ℝ → RectangleW D.d hh}
    (hδ : Continuous δ) (hξ : Continuous ξ) (hr : r < ρ)
    (hmem : ∀ τ, |δ τ| < bandRadius h ∧ ∀ p, ‖Punctured.rep (ξ τ) p‖ ≤ r) :
    Continuous fun τ => sliceLinearization J hh Φ (δ τ) (ξ τ) := by
  obtain ⟨R₀, hab⟩ := hS.coeff x y z v h hh Φ Ψ V W ρ R hc
  refine continuous_iff_continuousAt.2 fun τ => ?_
  have hz : (((0, δ τ), ξ τ) : (EuclideanSpace ℝ (Fin 0) × ℝ) × RectangleW D.d hh) ∈
      puncturedDomain (p := 4)
        ((univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Ioo (-bandRadius h) (bandRadius h)) ρ :=
    ⟨mk_mem_prod (mem_univ _) (_root_.abs_lt.1 (hmem τ).1), r, hr, (hmem τ).2⟩
  have hd := contDiffAt_rectangleEquation (p := 4) (by norm_num) (by norm_num) hab hz
  have hl : Continuous fun τ =>
      (((0 : EuclideanSpace ℝ (Fin 0)), δ τ), ξ τ) := (continuous_const.prodMk hδ).prodMk hξ
  exact (((hd.continuousAt_fderiv (by simp)).comp (x := τ) hl.continuousAt).clm_comp
    continuousAt_const).clm_comp continuousAt_const

include Δ hP hJ hS hF hsgn hφ hc in
/-- **The sign near a spliced section.**  If on the segment between two readings below one radius
the columns between a fixed one and the height column, with a form, all complete the linearisation,
then the border by the height column and the form at the second has the sign of that by the fixed
column and the form at the first. -/
theorem rectangleOrientation_coordinateBorder_eq (hr : r < ρ) {δ δ' : ℝ}
    {ξ η : RectangleW D.d hh} (hξ : IsDecayingSection hh ρ ξ) (hη : IsDecayingSection hh ρ η)
    (hξr : ∀ p, ‖Punctured.rep ξ p‖ ≤ r) (hηr : ∀ p, ‖Punctured.rep η p‖ ≤ r)
    (hδ : |δ| < bandRadius h ∧ 1 / 5 ≤ h + δ) (hδ' : |δ'| < bandRadius h ∧ 1 / 5 ≤ h + δ')
    {colb : RectangleE D.d h} {γ : RectangleW D.d hh →L[ℝ] ℝ}
    (hbij : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ Icc (0 : ℝ) 1,
      Function.Bijective fun u : RectangleW D.d hh × ℝ =>
        (sliceLinearization J hh Φ ((1 - s) * δ' + s * δ) ((1 - s) • η + s • ξ) u.1 +
          u.2 • ((1 - a) • colb + a • heightLinearization J hh Φ ((1 - s) * δ' + s * δ)
            ((1 - s) • η + s • ξ) (1, 0)), γ u.1)) :
    IsRectangleFraming (coordinateBorder (heightLinearization J hh Φ δ ξ) 0 γ)
        (sliceLinearization J hh Φ δ ξ) ∧
      IsRectangleFraming ⟨1, 1, fun _ => colb, fun w _ => γ w, fun _ _ => 0⟩
        (sliceLinearization J hh Φ δ' η) ∧
      rectangleOrientation J F sgn x y z v h hh Φ δ ξ
          (coordinateBorder (heightLinearization J hh Φ δ ξ) 0 γ) =
        rectangleOrientation J F sgn x y z v h hh Φ δ' η
          ⟨1, 1, fun _ => colb, fun w _ => γ w, fun _ _ => 0⟩ := by
  set b : RectangleBorder D.d hh := ⟨1, 1, fun _ => colb, fun w _ => γ w, fun _ _ => 0⟩ with hb
  set g : RectangleBorder D.d hh := coordinateBorder (heightLinearization J hh Φ δ ξ) 0 γ with hg
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- the fixed column frames along the segment
  have hb₀ : ∀ s ∈ Icc (0 : ℝ) 1, IsRectangleFraming b
      (sliceLinearization J hh Φ ((1 - s) * δ' + s * δ) ((1 - s) • η + s • ξ)) := fun s hs =>
    isFraming_column_form _ colb γ (by simpa using hbij s hs 0 i0)
  have hend : ∀ a ∈ Icc (0 : ℝ) 1, Function.Bijective fun u : RectangleW D.d hh × ℝ =>
      (sliceLinearization J hh Φ δ ξ u.1 +
        u.2 • ((1 - a) • colb + a • heightLinearization J hh Φ δ ξ (1, 0)), γ u.1) := fun a ha => by
    simpa using hbij 1 i1 a ha
  have hgf : IsRectangleFraming g (sliceLinearization J hh Φ δ ξ) :=
    isFraming_column_form _ _ γ (by simpa using hend 1 i1)
  have hbf : IsRectangleFraming b (sliceLinearization J hh Φ δ ξ) := by simpa using hb₀ 1 i1
  refine ⟨hgf, by simpa using hb₀ 0 i0, ?_⟩
  -- one frame for the segment
  obtain ⟨r₁, hr₁, hr₁ρ⟩ := exists_between hr
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hξr 0)
  obtain ⟨k, Q, hQ⟩ := exists_commonFrame hF hh hc (r := r₁) (hr0.trans_lt hr₁) hr₁ρ
  set c : ℝ → ℝ := fun τ => (projIcc (0 : ℝ) 1 zero_le_one τ : ℝ)
  have hcI : ∀ τ, c τ ∈ Icc (0 : ℝ) 1 := fun τ => (projIcc (0 : ℝ) 1 zero_le_one τ).2
  have hcc : Continuous c := continuous_subtype_val.comp continuous_projIcc
  set δ₁ : ℝ → ℝ := fun τ => (1 - c τ) * δ' + c τ * δ
  set ξ₁ : ℝ → RectangleW D.d hh := fun τ => (1 - c τ) • η + c τ • ξ
  have hδc : Continuous δ₁ := ((continuous_const.sub hcc).mul continuous_const).add
    (hcc.mul continuous_const)
  have hξc : Continuous ξ₁ := ((continuous_const.sub hcc).smul continuous_const).add
    (hcc.smul continuous_const)
  have hset : ∀ τ, |δ₁ τ| < bandRadius h ∧ 1 / 5 ≤ h + δ₁ τ ∧ IsDecayingSection hh ρ (ξ₁ τ) ∧
      ∀ p, ‖Punctured.rep (ξ₁ τ) p‖ ≤ r := fun τ => by
    obtain ⟨hs₀, hs₁⟩ := hcI τ
    have hball : δ₁ τ ∈ Ioo (-bandRadius h) (bandRadius h) := by
      refine (convex_Ioo _ _) (_root_.abs_lt.1 hδ'.1) (_root_.abs_lt.1 hδ.1) ?_ hs₀ (by ring)
      linarith
    refine ⟨_root_.abs_lt.2 hball, ?_, hη.combination hξ (hcI τ), fun p => ?_⟩
    · have e₁ := mul_le_mul_of_nonneg_left hδ.2 hs₀
      have e₂ := mul_le_mul_of_nonneg_left hδ'.2 (show 0 ≤ 1 - c τ by linarith)
      show 1 / 5 ≤ h + ((1 - c τ) * δ' + c τ * δ)
      linarith
    · have e := (convex_closedBall (0 : Fin D.d → ℂ) r) (mem_closedBall_zero_iff.2 (hηr p))
        (mem_closedBall_zero_iff.2 (hξr p)) (show 0 ≤ 1 - c τ by linarith) hs₀ (by ring)
      simpa [ξ₁, map_add, map_smul] using e
  have hDc : Continuous fun τ => sliceLinearization J hh Φ (δ₁ τ) (ξ₁ τ) :=
    continuous_sliceLinearization_path hS hc hδc hξc hr fun τ => ⟨(hset τ).1, (hset τ).2.2.2⟩
  have key := hQ.rectangleOrientation_eq Δ hP hJ hS hF hsgn hφ hc hr₁ hr₁ρ hset hδc hξc hDc
    (f := b) fun τ => hb₀ _ (hcI τ)
  simp only [δ₁, ξ₁, c, projIcc_right, projIcc_left, sub_zero, sub_self, one_mul, zero_mul,
    one_smul, zero_smul, zero_add, add_zero] at key
  -- the two columns at the second end
  have hG := hQ.isGaugedReading Δ hP hJ hF hc hr₁ hset 1
  simp only [δ₁, ξ₁, c, projIcc_right, sub_self, one_mul, zero_mul, one_smul, zero_smul,
    zero_add] at hG
  rw [hG.rectangleOrientation_eq Δ hP hJ hS hF hc hξ hsgn hφ hgf, ← key,
    hG.rectangleOrientation_eq Δ hP hJ hS hF hc hξ hsgn hφ hbf,
    hG.mul_relSign Δ hP hJ hS hc hξ (hsgn k) (hφ k) hF hgf hbf]
  have hrel : relSign (sliceLinearization J hh Φ δ ξ)
      ((⊤ : Submodule ℝ (RectangleW D.d hh)) : Set (RectangleW D.d hh))
      (⊤ : Submodule ℝ (RectangleE D.d h)) (boundedForms (RectangleW D.d hh)) g b = 1 :=
    relSign_coordinateBorder_of_segment _ _ colb γ hend
  rw [hrel, mul_one]

end Multi

end FloerTheory.RectangleSigns

end
