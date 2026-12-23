/-
The residue of two maps with given periods.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Degree.Pairing
import Canon.Lemmas.FurtherProofs.LaszloSection.Mirror
import Canon.Lemmas.FurtherProofs.LaszloSection.Residue

/-!
# Residues and periods

On the conjugate of the curve of a point of Teichmüller space two vector functions are holomorphic
off the marked point and have the periods of two cocycles of a unitary representation of the surface
group.  For an invariant bilinear form, the residue at the marked point of the first function paired
with the differential of the second is the pairing of the cocycles on the relator.

## Main results

* `FurtherProofs.LaszloSection.eq_of_mk_eq`: a cocycle that vanishes on the relators.
* `FurtherProofs.LaszloSection.circleIntegral_eq_sum_relatorPrefix`: the residue.
-/

open Complex MeasureTheory Metric Set Filter Topology FlatConnection QuantumRep.SUn
open FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ContDiff MatrixGroups

noncomputable section

namespace FurtherProofs.LaszloSection

/-- The half-plane without the orbit of `i` is invariant. -/
theorem moebius_mem_offMarked {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {z : ℂ} (γ : Γ)
    (hz : z ∈ offMarked ι) : moebius (ι γ) z ∈ offMarked ι :=
  ⟨moebius_mem _ hz.1, fun δ hδ => hz.2 (δ * γ) (by rwa [map_mul, moebius_mul _ _ hz.1])⟩

section Presented

variable {X V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {S : Set (FreeGroup X)}
  {R : PresentedGroup S →* (V ≃ₗᵢ[ℂ] V)}

/-- A cocycle of the free group that vanishes on the relators is a function on the group. -/
theorem eq_of_mk_eq {c : FreeGroup X → V}
    (hc : ∀ v w, c (v * w) = c v + R (PresentedGroup.mk S v) (c w)) (hr : ∀ r ∈ S, c r = 0)
    {v w : FreeGroup X} (h : PresentedGroup.mk S v = PresentedGroup.mk S w) : c v = c w := by
  have h0 : c 1 = 0 := by simpa using hc 1 1
  let A : FreeGroup X →* Function.End V :=
    { toFun := fun w x => c w + R (PresentedGroup.mk S w) x
      map_one' := funext fun x => by
        simp only [h0, map_one, zero_add]
        rfl
      map_mul' := fun v w => funext fun x => by
        simp only [hc, map_mul, add_assoc]
        exact congrArg _ (map_add _ _ _).symm }
  have h1 : S ⊆ A.ker := fun r hr' => funext fun x => by
    change c r + R (PresentedGroup.mk S r) x = x
    simp [hr r hr', PresentedGroup.one_of_mem hr']
  have h2 : c v + R (PresentedGroup.mk S v) 0 = c w + R (PresentedGroup.mk S w) 0 :=
    congrFun (A.eq_iff.2 (Subgroup.normalClosure_le_normal h1 (QuotientGroup.eq.1 h.symm))) 0
  simpa using h2

/-- A map that changes by a cocycle under the generators does so under the group. -/
theorem apply_moebius_of_generators {ι : PresentedGroup S →* SL(2, ℝ)} {c : PresentedGroup S → V}
    (hc : ∀ γ δ, c (γ * δ) = c γ + R γ (c δ)) {α : ℂ → V}
    (hα : ∀ x, ∀ z ∈ offMarked ι, α (moebius (ι (PresentedGroup.of x)) z) =
      c (PresentedGroup.of x) + R (PresentedGroup.of x) (α z)) (γ : PresentedGroup S) :
    ∀ z ∈ offMarked ι, α (moebius (ι γ) z) = c γ + R γ (α z) := by
  have h1 : c 1 = 0 := by simpa using hc 1 1
  let H : Subgroup (PresentedGroup S) :=
    { carrier := {γ | ∀ z ∈ offMarked ι, α (moebius (ι γ) z) = c γ + R γ (α z)}
      one_mem' := fun z hz => by simp [moebius_one hz.1, h1]
      mul_mem' := fun {γ δ} hγ hδ z hz => by
        rw [map_mul, moebius_mul _ _ hz.1, hγ _ (moebius_mem_offMarked δ hz), hδ z hz, hc]
        simp [add_assoc]
      inv_mem' := fun {γ} hγ z hz => by
        have h2 := hγ _ (moebius_mem_offMarked γ⁻¹ hz)
        have h3 := hc γ⁻¹ γ
        rw [map_inv, moebius_moebius_inv _ hz.1] at h2
        rw [inv_mul_cancel, h1] at h3
        rw [h2, map_add, ← add_assoc, ← h3, map_inv ι, map_inv R, zero_add]
        exact ((R γ).symm_apply_apply _).symm }
  exact PresentedGroup.generated_by _ H hα γ

end Presented

variable {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] {R : RelatorGroup g →* (V ≃ₗᵢ[ℂ] V)} {c c' : RelatorGroup g → V}
  {P Q α β : ℂ → V} {b : V →L[ℂ] V →L[ℂ] ℂ} {χ : ℂ → ℝ}

/-- A map that changes by a cocycle under the reflected action does so under the action after a
reflection. -/
theorem isAffineEquivariant_comp_mirror (hP : IsAffineEquivariant (mirrorHom h) R c P) :
    IsAffineEquivariant (markingHom h) R c (P ∘ mirror) := fun γ z hz ↦ by
  have h₁ := hP γ _ (mirror_mem.2 hz)
  rw [mirrorHom, MonoidHom.comp_apply, moebius_reflectConj, mirror_mirror] at h₁
  exact h₁

/-- The pairing of the periods of two smooth maps on the conjugate curve is an integral. -/
theorem sum_relatorPrefix_eq_integral (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hχ : IsCutoff (mirrorHom h) χ) (hP : IsAffineEquivariant (mirrorHom h) R c P)
    (hPd : ContDiffOn ℝ 2 P upperHalfPlaneSet) (hQ : IsAffineEquivariant (mirrorHom h) R c' Q)
    (hQd : ContDiffOn ℝ 2 Q upperHalfPlaneSet) {B : V →L[ℝ] V →L[ℝ] ℝ}
    (hB : ∀ γ x y, B (R γ x) (R γ y) = B x y) :
    ∑ l : Fin (surfaceWord g).length,
      (B (c (relatorPrefix g l)) (c' (relatorPrefix g (l + 1))) -
        B (c (relatorPrefix g (l + 1))) (c' (relatorPrefix g l))) =
      -2 * ∫ z, χ z * crossDensity B P Q z := by
  have hm {P : ℂ → V} (hPd : ContDiffOn ℝ 2 P upperHalfPlaneSet) :
      ContDiffOn ℝ 2 (P ∘ mirror) upperHalfPlaneSet :=
    hPd.comp mirror.contDiff.contDiffOn fun z hz ↦ mirror_mem.2 hz
  rw [sum_period_eq_sum_corner (isAffineEquivariant_comp_mirror hP)
    (isAffineEquivariant_comp_mirror hQ) hB, sum_corner_eq_integral hg hh (markingHom_of hg hh)
      (isProperCocompact_markingHom hg hh) (isCutoff_mirror hχ) (isAffineEquivariant_comp_mirror hP)
        (isAffineEquivariant_comp_mirror hQ) (hm hPd) (hm hQd) hB]
  have h₁ (P : ℂ → V) (z v : ℂ) : fderiv ℝ (P ∘ mirror) z v = fderiv ℝ P (mirror z) (mirror v) :=
    congrArg (· v) (mirror.toContinuousLinearEquiv.comp_right_fderiv (f := P) (x := z))
  have h₂ (z : ℂ) : (χ ∘ mirror) z * crossDensity B (P ∘ mirror) (Q ∘ mirror) z =
      -(χ (mirror z) * crossDensity B P Q (mirror z)) := by
    have h₃ : mirror 1 = -1 := by simp [mirror_apply]
    simp only [crossDensity, h₁, mirror_I, h₃, map_neg, neg_apply, Function.comp_apply]
    ring
  simp only [h₂, integral_neg]
  rw [mirror.measurePreserving.integral_comp mirror.toHomeomorph.measurableEmbedding
    fun z ↦ χ z * crossDensity B P Q z]
  ring

/-- **The residue of two maps with the periods of two cocycles**, for any invariant pairing, is the
pairing of the cocycles on the relator. -/
theorem circleIntegral_eq_sum_relatorPrefix [CompleteSpace V] (hg : 2 ≤ g)
    (hh : IsTeichmullerPoint h) (hc : ∀ γ δ, c (γ * δ) = c γ + R γ (c δ))
    (hc' : ∀ γ δ, c' (γ * δ) = c' γ + R γ (c' δ))
    (hα : ∀ γ, ∀ z ∈ offMarked (mirrorHom h), α (moebius (mirrorHom h γ) z) = c γ + R γ (α z))
    (hβ : ∀ γ, ∀ z ∈ offMarked (mirrorHom h), β (moebius (mirrorHom h γ) z) = c' γ + R γ (β z))
    (hαd : DifferentiableOn ℂ α (offMarked (mirrorHom h)))
    (hβd : DifferentiableOn ℂ β (offMarked (mirrorHom h)))
    (hb : ∀ γ x y, b (R γ x) (R γ y) = b x y) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∮ z in C(I, ε), b (α z) (deriv β z) =
      -(1 / 2) * ∑ l : Fin (surfaceWord g).length,
        (b (c (relatorPrefix g l)) (c' (relatorPrefix g (l + 1))) -
          b (c (relatorPrefix g (l + 1))) (c' (relatorPrefix g l))) := by
  have hp := isProperCocompact_mirrorHom hg hh
  obtain ⟨r, hr⟩ := (eventually_isMarkedDisc_mirrorHom hg hh).exists
  obtain ⟨χ, h1, h2, h3, h4, h5⟩ := hp.exists_cutoff
  have hχ : IsCutoff (mirrorHom h) χ := ⟨h1, h2, h3, h4, h5⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hr.pos)] with ε hε hεr
  obtain ⟨P, Q, hP, hPd, hQ, hQd, hPQ⟩ :=
    hr.exists_integral_pairDensity hp hχ hc hc' hα hβ hαd hβd hb hε hεr
  have hd {P : ℂ → V} (hPd : ContDiffOn ℝ ∞ P upperHalfPlaneSet) (v : ℂ) :
      ContinuousOn (fun z ↦ fderiv ℝ P z v) upperHalfPlaneSet :=
    (hPd.continuousOn_fderiv_of_isOpen isOpen_upperHalfPlaneSet (by simp)).clm_apply
      continuousOn_const
  have hi : Integrable fun z ↦ χ z • pairDensity b P Q z := integrable_cutoff hχ
    (((b.continuous.comp_continuousOn (hd hPd 1)).clm_apply (hd hQd I)).sub
      ((b.continuous.comp_continuousOn (hd hPd I)).clm_apply (hd hQd 1)))
  have key (f : ℂ →L[ℝ] ℝ) : f (∮ z in C(I, ε), b (α z) (deriv β z)) =
      f (-(1 / 2) * ∑ l : Fin (surfaceWord g).length,
        (b (c (relatorPrefix g l)) (c' (relatorPrefix g (l + 1))) -
          b (c (relatorPrefix g (l + 1))) (c' (relatorPrefix g l)))) := by
    let B : V →L[ℝ] V →L[ℝ] ℝ := (ContinuousLinearMap.compL ℝ V ℂ ℝ f).comp
      ((ContinuousLinearMap.restrictScalarsL ℂ V ℂ ℝ ℝ).comp (b.restrictScalars ℝ))
    have h₁ := sum_relatorPrefix_eq_integral hg hh hχ hP (hPd.of_le ENat.LEInfty.out) hQ
      (hQd.of_le ENat.LEInfty.out) (B := B) fun γ x y ↦ congrArg f (hb γ x y)
    have h₂ (z : ℂ) : f (χ z • pairDensity b P Q z) = χ z * crossDensity B P Q z := by
      rw [map_smul, pairDensity, map_sub]
      rfl
    have h₃ (S : ℂ) : f (-(1 / 2) * S) = -(1 / 2) * f S := by
      rw [← smul_eq_mul (-(1 / 2)) (f S), ← map_smul]
      simp
    have h₄ : f (∑ l : Fin (surfaceWord g).length,
        (b (c (relatorPrefix g l)) (c' (relatorPrefix g (l + 1))) -
          b (c (relatorPrefix g (l + 1))) (c' (relatorPrefix g l)))) =
        -2 * ∫ z, χ z * crossDensity B P Q z := by
      simp only [map_sum, map_sub]
      exact h₁
    rw [← hPQ, ← f.integral_comp_comm hi, h₃, h₄]
    simp only [h₂]
    ring
  exact Complex.ext (key reCLM) (key imCLM)

end FurtherProofs.LaszloSection
