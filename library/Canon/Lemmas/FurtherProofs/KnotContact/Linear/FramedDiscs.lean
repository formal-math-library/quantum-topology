/-
Regular discs as framed pieces.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CobordismWeight
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CylindricalFamily
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.PulledBackFamily
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.CobordismIndex
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.DiscIndex
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.EndSpeeds
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.FramedPieces
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.MarkedPieces
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Unique
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.TameTargets

/-!
# Regular discs as framed pieces

The linearised equation of a regular disc is framed by equations that read values away from the
punctures.  With these equations the disc is a framed piece of gluing, both with the motions of its
finite punctures and with those of all punctures.

## Main results

* `KnotContact.IsDisc.exists_markedDisc`: regular discs of a tame target are framed.
* `KnotContact.LinkDisc.exists_markedDisc`, `KnotContact.Cobordism.Disc.exists_markedDisc`: regular
  discs of a link and of a cobordism are framed.
-/

open Set Filter Topology

noncomputable section

namespace KnotContact

open Compactness (Target IsFamily isFamily_cylindricalTargets punctured)
open Gluing (MarkedDisc endWeight)

/-- Small radii of the motions of the punctures. -/
private theorem exists_radius {k : ℕ} {x : Fin k → ℝ} (hx : Function.Injective x) (R : ℝ) :
    ∃ ρ > 0, ρ ≤ FramedTarget.cutoffRadius x ∧ R < ρ⁻¹ ∧ ∀ i, |x i| + 2 * ρ < ρ⁻¹ := by
  have hc := FramedTarget.cutoffRadius_pos hx
  have h1 : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ i, |x i| + 2 * FramedTarget.cutoffRadius x < ρ⁻¹ :=
    eventually_all.2 fun i => tendsto_inv_nhdsGT_zero.eventually_gt_atTop _
  have h2 : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ρ ∈ Ioc 0 (FramedTarget.cutoffRadius x) := Ioc_mem_nhdsGT hc
  obtain ⟨ρ, h3, h4, h5⟩ :=
    (h1.and ((tendsto_inv_nhdsGT_zero.eventually_gt_atTop R).and h2)).exists
  exact ⟨ρ, h5.1, h5.2, h4, fun i => by linarith [h3 i, h5.2]⟩

variable {k : ℕ} {x : Fin k → ℝ} {F : FramedTarget} {L : Set Phase} {u top : ℂ → Phase} {r : Vec}
  {ends : Fin k → ℂ → Phase} {κ : Option (Fin k) → ℝ} {d : ℤ} {N : Phase → Phase}
  {𝒯 𝒯' : Set Target} {S T : Target}

/-- **Regular discs are framed**: equations that read values away from the punctures make both
operators of gluing invertible, and they frame the official problem. -/
theorem IsDisc.exists_markedDisc (hu : IsDisc L F.acs x u top ends) (hF : F.IsTame L)
    (he : F.HasInvariantEnds x u top ends r κ) (hP : (F.problem x u r).HasIndex d)
    (hreg : (F.problem x u r).IsRegular) (hN : IsRetraction L N)
    (hL : ∀ y ∈ L, (fderiv ℝ N y).ker = (F.boundary y).range) (h𝒯' : IsFamily 𝒯') (hS : S ∈ 𝒯')
    (hSF : S.acs = F.acs) (hT : T ∈ 𝒯) (hTF : EqOn T.acs F.acs punctured) :
    ∃ (n : ℕ) (ρ : ℝ) (f : Fin n → ℂ →₀ (Vec →L[ℝ] ℝ)), (n : ℤ) = d ∧
      (∀ j, ∀ z ∈ (f j).support, ∀ i, 2 * FramedTarget.cutoffRadius x < ‖z - x i‖) ∧
      (F.problem x u r).IsFramedBy (fun j ξ => (f j).sum fun z ℓ =>
        ℓ ((complexFrame F.acs (u z)).inverse (F.frame (u z) (ξ z)))) ∧
      let E : MarkedDisc k n := ⟨T, x, u, ρ, f⟩
      E.IsSpread ∧ ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀,
        (∃ m C M, E.closedPiece.IsFramed 𝒯 L N m C M (endWeight E.marks δ δ)) ∧
          ∃ m C M, E.openPiece.IsFramed 𝒯 L N m C M (endWeight E.marks δ 0) := by
  have hx := hu.strictMono.injective
  have hFc := hF.toIsComplex
  have hJ (y : Phase) (hy : y.2 ≠ 0) : IsTamed (F.acs y) :=
    hSF ▸ ⟨h𝒯'.apply_apply S hS y hy, h𝒯'.liouvillePairing_pos S hS y hy⟩
  obtain ⟨ρ, hρ, hρc, hρR, hρx⟩ := exists_radius hx (2 * FramedTarget.cutoffRadius x + 1)
  let O : Set ℂ := {z | 0 < z.im ∧ ‖z‖ < ρ⁻¹ ∧ ∀ i, 2 * FramedTarget.cutoffRadius x < ‖z - x i‖}
  have hO : IsOpen O := by
    have h1 : IsOpen {z : ℂ | ∀ i, 2 * FramedTarget.cutoffRadius x < ‖z - x i‖} := by
      rw [ofPred_forall]
      exact isOpen_iInter_of_finite fun i =>
        isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
    exact (isOpen_lt continuous_const Complex.continuous_im).inter
      ((isOpen_lt continuous_norm continuous_const).inter h1)
  have hc := FramedTarget.cutoffRadius_pos hx
  have hOx : O ⊆ puncturedHalf x := fun z hz => ⟨hz.1.le, fun i h => by
    have h1 := hz.2.2 i
    rw [h, sub_self, norm_zero] at h1
    linarith⟩
  have hne : (O ∩ upperHalf).Nonempty := by
    set b := 2 * FramedTarget.cutoffRadius x + 1 with hb
    have hb0 : 0 < b := by linarith
    refine ⟨b * Complex.I, ⟨by simpa using hb0, by simpa [abs_of_pos hb0] using hρR, fun i => ?_⟩,
      show 0 ≤ Complex.im _ by simpa using hb0.le⟩
    have h1 := Complex.abs_im_le_norm (b * Complex.I - x i)
    simp only [Complex.sub_im, Complex.im_ofReal_mul, Complex.I_im, mul_one,
      Complex.ofReal_im, sub_zero, abs_of_pos hb0] at h1
    linarith
  obtain ⟨n, f, hf, hfr⟩ := hP.exists_isFramedBy hreg (S := O) hOx
    fun ξ hξ v hv h0 => hu.eq_zero_of_eqOn_of_isInvariantFrame hFc (fun i => ⟨he.ne_zero _,
      he.isCylinderMap i, he.exists_frame i⟩) hO hne (fun z hz => hz.2.2) hξ hv
        fun z hz => h0 z hz.1
  obtain ⟨f', hf₁, hf₂, hf₃⟩ := exists_forms_comp f (FramedTarget.change F F.standard u)
  have hfr' : (F.problem x u r).IsFramedBy fun j ξ => (f' j).sum fun z ℓ =>
      ℓ ((complexFrame F.acs (u z)).inverse (F.frame (u z) (ξ z))) := by
    refine Eq.mp (congrArg _ (funext fun j => funext fun ξ => Eq.symm ?_)) hfr
    refine (hf₃ j _).trans (Finset.sum_congr rfl fun z hz => congrArg (f j z) ?_)
    exact DFunLike.congr_fun (hFc.change_change
      (FramedTarget.isComplex_standard hF.contDiffOn_acs hJ)
        (hu.fibre_ne_zero z (hOx (hf j z hz)))) (ξ z)
  let E : MarkedDisc k n := ⟨T, x, u, ρ, f'⟩
  have hE : E.IsSpread := ⟨hρ, fun i j h => by
    linarith [FramedTarget.four_mul_cutoffRadius_lt hx i j h], hρx, fun j z hz => by
      obtain ⟨h1, h2, h3⟩ := hf j z (hf₂ j z hz)
      exact ⟨h1, h2, fun i => by linarith [h3 i]⟩⟩
  have hfar (j) (z) (hz : z ∈ (f' j).support) := (hf j z (hf₂ j z hz)).2.2
  refine ⟨n, ρ, f', hP.eq_of_isFramedBy hfr, hfar, hfr', hE, ?_⟩
  let U (e : Option (Fin k)) : ℂ → Phase := e.elim top ends
  have hU (e) : IsCylinderMap (U e) (κ e) := by
    cases e
    exacts [he.isCylinderMap_top, he.isCylinderMap _]
  obtain ⟨δ₀, hδ₀, h1⟩ := IsDisc.exists_isInvertible_iff (E := E) (U := U) hu hU he.ne_zero hF hJ hN
    hL hTF (hu.hasEndSpeeds hFc he) hP hE hfar
  refine ⟨δ₀, hδ₀, fun δ hδ => ?_⟩
  obtain ⟨h2, h3⟩ := h1 δ hδ
  have h4 := IsDisc.exists_isFramed (E := E) (U := U) hN h𝒯' hS hT (hSF ▸ hTF) (hSF ▸ hu) hU hE δ
  obtain ⟨M, hM⟩ := h2.1 hfr'
  obtain ⟨M', hM'⟩ := h3.1 hfr'
  obtain ⟨m, C, h5⟩ := (h4 0).2 M hM
  obtain ⟨m', C', h6⟩ := (h4 δ).1 M' hM'
  exact ⟨⟨m', C', M', h6⟩, m, C, M, h5⟩

/-- **Regular discs of a link are framed**: equations that read values away from the punctures make
both problems of gluing invertible, and they frame the official one. -/
theorem LinkDisc.exists_markedDisc {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}
    (D : LinkDisc K p J) (h : HasMorseLinkChords K p) (hreg : D.IsRegular)
    {N : Phase → Phase} (hN : IsRetraction (conormalCone K ∪ fibreCone p) N) {𝒯 : Set Target}
    {T : Target} (hT : T ∈ 𝒯) (hJ : EqOn T.acs J punctured) :
    ∃ (n : ℕ) (ρ : ℝ) (f : Fin n → ℂ →₀ (Vec →L[ℝ] ℝ)), (n : ℤ) = D.dimension + 2 ∧
      (∀ j, ∀ z ∈ (f j).support, ∀ i, 2 * D.cutoffRadius < ‖z - D.puncture i‖) ∧
      ((linkTarget K p J).problem D.puncture D.toFun (D.top.radial J)).IsFramedBy
        (fun j ξ => (f j).sum fun z ℓ => ℓ (ξ z)) ∧
      let E : MarkedDisc D.arity n := ⟨T, D.puncture, D.toFun, ρ, f⟩
      let L := conormalCone K ∪ fibreCone p
      E.IsSpread ∧ ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀,
        (∃ m C M, E.closedPiece.IsFramed 𝒯 L N m C M (endWeight E.marks δ δ)) ∧
          ∃ m C M, E.openPiece.IsFramed 𝒯 L N m C M (endWeight E.marks δ 0) := by
  have hp := h.notMem
  obtain ⟨n, ρ, f, hn, hf, hfr, h1⟩ := IsDisc.exists_markedDisc (F := linkTarget K p J) D.isDisc
    (isTame_linkTarget D.cylindrical hp) (D.hasInvariantEnds hp) (D.hasIndex h)
    (D.isRegular_iff.1 hreg) hN (fun y hy => hN.ker_fderiv_eq hp hy)
    (isFamily_cylindricalTargets D.cylindrical) (S := ⟨J, fun x => ‖x.2‖⁻¹⟩)
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩ rfl hT hJ
  refine ⟨n, ρ, f, hn, hf, ?_, h1⟩
  refine Eq.mp (congrArg _ (funext fun j => funext fun ξ => Finset.sum_congr rfl fun z hz =>
    congrArg (f j z) ?_)) hfr
  have hc := FramedTarget.cutoffRadius_pos D.isDisc.strictMono.injective
  have hz' : z ∈ puncturedHalf D.puncture := ⟨(h1.1.form_mem j z hz).1.le, fun i h => by
    have h2 := hf j z hz i
    rw [h, sub_self, norm_zero] at h2
    linarith⟩
  exact ((isComplex_linkTarget D.cylindrical).isInvertible
    (D.isDisc.fibre_ne_zero z hz')).inverse_apply_self _

/-- Regular discs of a cobordism with chords of any kind at the punctures. -/
theorem Cobordism.exists_markedDisc {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space}
    {J₀ J₁ : Phase → Phase →L[ℝ] Phase} {C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁} (hC : C.IsShort)
    (hJ₀ : IsCylindrical J₀) (hJ₁ : IsCylindrical J₁) (hp : ∀ s, K₀ 0 s ≠ p₀)
    (hu : IsDisc (conormalCone K₀ ∪ fibreCone p₀) C.target.acs x u top ends)
    (he : C.target.HasInvariantEnds x u top ends r κ) (hP : (C.target.problem x u r).HasIndex d)
    (hreg : (C.target.problem x u r).IsRegular)
    (hN : IsRetraction (conormalCone K₀ ∪ fibreCone p₀) N) (hT : T ∈ 𝒯)
    (hJ : EqOn T.acs C.acs punctured) :
    ∃ (n : ℕ) (ρ : ℝ) (f : Fin n → ℂ →₀ (Vec →L[ℝ] ℝ)), (n : ℤ) = d ∧
      (∀ j, ∀ z ∈ (f j).support, ∀ i, 2 * FramedTarget.cutoffRadius x < ‖z - x i‖) ∧
      (C.target.problem x u r).IsFramedBy (fun j ξ => (f j).sum fun z ℓ =>
        ℓ ((complexFrame C.acs (u z)).inverse (C.target.frame (u z) (ξ z)))) ∧
      let E : MarkedDisc k n := ⟨T, x, u, ρ, f⟩
      let L := conormalCone K₀ ∪ fibreCone p₀
      E.IsSpread ∧ ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀,
        (∃ m C M, E.closedPiece.IsFramed 𝒯 L N m C M (endWeight E.marks δ δ)) ∧
          ∃ m C M, E.openPiece.IsFramed 𝒯 L N m C M (endWeight E.marks δ 0) := by
  obtain ⟨w, A₀, A₁, hw⟩ := Compactness.exists_isTwoEnded C hJ₀ hJ₁ (lt_add_one C.ratio)
  have hfam := hw.isFamily (isFamily_cylindricalTargets hJ₀)
    (IsFamily.pullBack _ (isFamily_cylindricalTargets hJ₁) (by linarith [C.ratio_pos]))
  obtain ⟨V₀⟩ := nonempty_linkField hp
  exact IsDisc.exists_markedDisc (F := C.target) hu (C.isTame_target hC hJ₀ hJ₁ hp) he hP hreg hN
    (fun y hy => (hN.ker_fderiv_eq hp hy).trans (SetLike.coe_injective
      ((V₀.range_linkFrame hy).trans (C.range_boundary V₀ hC hy).symm)))
    hfam (S := ⟨C.acs, w⟩) (.inr (.inr ⟨1, one_pos, Target.scale_one _ ▸ .refl _⟩)) rfl hT hJ

/-- **Regular discs of a cobordism are framed.** -/
theorem Cobordism.Disc.exists_markedDisc {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space}
    {J₀ J₁ : Phase → Phase →L[ℝ] Phase} {C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁} (D : C.Disc)
    (hC : C.IsShort) (hJ₀ : IsCylindrical J₀) (hJ₁ : IsCylindrical J₁)
    (h₀ : HasMorseLinkChords K₀ p₀) (h₁ : HasMorseLinkChords K₁ p₁)
    (hreg : D.problem.IsRegular) {N : Phase → Phase}
    (hN : IsRetraction (conormalCone K₀ ∪ fibreCone p₀) N) {𝒯 : Set Target} {T : Target}
    (hT : T ∈ 𝒯) (hJ : EqOn T.acs C.acs punctured) :
    ∃ (n : ℕ) (ρ : ℝ) (f : Fin n → ℂ →₀ (Vec →L[ℝ] ℝ)),
      (∀ j, ∀ z ∈ (f j).support, ∀ i,
        2 * FramedTarget.cutoffRadius D.puncture < ‖z - D.puncture i‖) ∧
      D.problem.IsFramedBy (fun j ξ => (f j).sum fun z ℓ =>
        ℓ ((complexFrame C.acs (D.toFun z)).inverse (C.target.frame (D.toFun z) (ξ z)))) ∧
      let E : MarkedDisc D.arity n := ⟨T, D.puncture, D.toFun, ρ, f⟩
      let L := conormalCone K₀ ∪ fibreCone p₀
      E.IsSpread ∧ ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀,
        (∃ m C M, E.closedPiece.IsFramed 𝒯 L N m C M (endWeight E.marks δ δ)) ∧
          ∃ m C M, E.openPiece.IsFramed 𝒯 L N m C M (endWeight E.marks δ 0) := by
  have hp := h₀.notMem
  obtain ⟨n, ρ, f, -, h1⟩ := Cobordism.exists_markedDisc hC hJ₀ hJ₁ hp D.isDisc
    (D.hasInvariantEnds hC hJ₀ hJ₁ hp) (D.hasIndex hC hJ₀ hJ₁ h₀ h₁) hreg hN hT hJ
  exact ⟨n, ρ, f, h1⟩

end KnotContact

end
