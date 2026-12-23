/-
The flip and its homotopies as counts.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.EquivariantCounts
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Flavours.Equivalence
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.ClassModel
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.SweepFlip

/-!
# The flip as counts

The flip equivalence commutes with `U`, so in the models of a copy read at `z` and at `w` it is
given by counts.  After them the coefficients at `z` of a class map are counts into the copy that
commute with the differentials and are, in the model, the flip itself; a homotopy from the flip to
other counts of the class is then a homotopy of counts.

## Main results

* `KnotFloer.SurgeryFormula.exists_flipCounts`: the counts of the flip.
* `KnotFloer.SurgeryFormula.convolve_coeffCounts_comm`: the coefficients at `w` commute.
* `KnotFloer.SurgeryFormula.copyModel_levelMap_flipCounts`,
  `KnotFloer.SurgeryFormula.convolve_flipCounts_comm`: the flip after the coefficients at `z`.
* `KnotFloer.SurgeryFormula.exists_homotopyCounts`: a homotopy to the flip as counts.
-/

noncomputable section

open Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels
  FurtherProofs.RationalSurgery.FloerAnalysis.FlavourLevels

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer _root_.KnotFloer.SurgeryFormula

variable {G G₀ X : Type*} {C : KnotComplex G}

/-- The coefficient ring, polynomials in one variable over the field with two elements. -/
@[reducible] private def FU : Type := MvPolynomial (Fin 1) (ZMod 2)

variable [Finite G₀]

/-- **The counts of the flip** from a copy read at `z` to it read at `w`. -/
theorem exists_flipCounts (hC : HasFlipEquivalence C) (e₀ : G₀ ≃ G) :
    ∃ T : G₀ → G₀ → ℤ → ZMod 2, (∀ x y n, n < 0 → T x y n = 0) ∧
      (∀ u, copyModel e₀ (fun _ => 0) (mem_bRegion_iff C.alexander) (levelMap T plusLevels u) =
        (flipEquivalence C hC).1
          (copyModel e₀ (fun v => -C.alexander v) (mem_bRegion'_iff C.alexander) u)) ∧
      ∀ x y n, T x y n ≠ 0 →
        C.maslov (e₀ y) = C.maslov (e₀ x) - 2 * C.alexander (e₀ x) + 2 * n := by
  set Φc := copyModel e₀ (fun _ => 0) (mem_bRegion_iff C.alexander) with hΦc
  set Φr := copyModel e₀ (fun v => -C.alexander v) (mem_bRegion'_iff C.alexander) with hΦr
  have hflip := (flipEquivalence C hC).2.1.1
  have hU : ∀ u, (Φc.symm.toLinearMap ∘ₗ (flipEquivalence C hC).1 ∘ₗ Φr.toLinearMap)
      (lowerLevel (ZMod 2) G₀ plusLevels u) = lowerLevel (ZMod 2) G₀ plusLevels
        ((Φc.symm.toLinearMap ∘ₗ (flipEquivalence C hC).1 ∘ₗ Φr.toLinearMap) u) := fun u => by
    refine Φc.injective ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hΦc,
      copyModel_lowerLevel, hΦr, copyModel_lowerLevel_row, LinearEquiv.apply_symm_apply]
    exact LinearMap.congr_fun hflip.2.1 _
  obtain ⟨T, hneg, hT, hdeg⟩ := exists_levelMap_eq _ hU
  refine ⟨T, hneg, fun u => ?_, fun x y n hn => ?_⟩
  · rw [hT]
    exact Φc.apply_symm_apply _
  have := hdeg (fun x => C.maslov (e₀ x) - 2 * C.alexander (e₀ x)) (fun y => C.maslov (e₀ y)) 0
    ?_ x y n hn
  · omega
  rintro ⟨x, i⟩ ⟨y, j⟩ hp
  set q := copyIndex e₀ (fun v => -C.alexander v) (mem_bRegion'_iff C.alexander) (x, i)
  set q' := copyIndex e₀ (fun _ => 0) (mem_bRegion_iff C.alexander) (y, j)
  have hq : q' ∈ ((flipEquivalence C hC).1 (single q 1)).support := by
    rw [mem_support_iff] at hp ⊢
    have e : (y, j) = (copyIndex e₀ (fun _ => 0) (mem_bRegion_iff C.alexander)).symm q' :=
      (Equiv.symm_apply_apply _ _).symm
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
      hΦr, copyModel, Finsupp.domLCongr_single, hΦc, copyModel, Finsupp.domLCongr_symm,
      Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply] at hp
    simpa using hp
  have := hflip.2.2 q q' hq
  change infinityGrading C.maslov q'.1 = infinityGrading C.maslov q.1 + 0 at this
  rw [grading_copyIndex, grading_copyIndex] at this
  simp only [levelDegree] at this ⊢
  omega

variable {e₀ : G₀ ≃ G} {c₀ : G₀ → G₀ → ℤ → ZMod 2} {s : ℤ}
  {f : (X →₀ FU) →ₗ[FU] (G →₀ FU)} {δ : (X →₀ FU) →ₗ[FU] (X →₀ FU)}
  {c : X → X → ℤ → ZMod 2} [Finite X]
  (hneg₀ : ∀ x y j, j < 0 → c₀ x y j = 0)
  (hc₀ : ∀ x y (j : ℕ), c₀ x y j = (C.differential (single (e₀ x) 1) (e₀ y)).coeff (single 0 j))
  (hneg : ∀ x y j, j < 0 → c x y j = 0)
  (hδ : ∀ x y (j : ℕ), c x y j = (δ (single x 1) y).coeff (single 0 j))
  (hfd : f ∘ₗ δ = C.differential ∘ₗ f)

include hneg₀ hc₀ hneg hδ hfd

/-- **The coefficients at `w`** commute with the differentials. -/
theorem convolve_coeffCounts_comm (x : X) (y : G₀) (n : ℤ) :
    convolve c (coeffCounts f e₀ fun _ => 0) x y n =
      convolve (coeffCounts f e₀ fun _ => 0) c₀ x y n := by
  have := Finite.of_equiv G₀ e₀
  have hc : c = coeffCounts δ (Equiv.refl X) fun _ => 0 := funext₃ fun x y k => by
    simp only [coeffCounts, Equiv.refl_apply, add_zero]
    split_ifs with h
    · conv_lhs => rw [← Int.toNat_of_nonneg h]
      exact hδ x y _
    · exact hneg x y k (by omega)
  have hc₀' : ∀ z k, c₀ z y k =
      coeffCounts C.differential (Equiv.refl G) (fun _ => 0) (e₀ z) (e₀ y) k := fun z k => by
    simp only [coeffCounts, Equiv.refl_apply, add_zero]
    split_ifs with h
    · conv_lhs => rw [← Int.toNat_of_nonneg h]
      exact hc₀ z y _
    · exact hneg₀ z y k (by omega)
  have h := coeffCounts_comp f δ x (e₀ y) n
  rw [hfd, coeffCounts_comp C.differential f x (e₀ y) n] at h
  rw [hc]
  refine h.symm.trans (Eq.symm ?_)
  refine finsum_eq_of_bijective e₀ e₀.bijective fun z => Finset.sum_congr rfl fun k _ => ?_
  rw [hc₀']
  rfl

variable (hlev : HasLevelLE f C.alexander s) {hC : HasFlipEquivalence C}
  {T : G₀ → G₀ → ℤ → ZMod 2} (hTneg : ∀ x y n, n < 0 → T x y n = 0)
  (hT : ∀ u, copyModel e₀ (fun _ => 0) (mem_bRegion_iff C.alexander) (levelMap T plusLevels u) =
    (flipEquivalence C hC).1
      (copyModel e₀ (fun v => -C.alexander v) (mem_bRegion'_iff C.alexander) u))

include hlev hTneg hT

omit hneg₀ hc₀ hneg hδ hfd [Finite X] in
/-- **The flip after the coefficients at `z`**, in the model. -/
theorem copyModel_levelMap_flipCounts (u : X × plusLevels →₀ ZMod 2) :
    copyModel e₀ (fun _ => 0) (mem_bRegion_iff C.alexander)
        (levelMap (convolve (coeffCounts f e₀ fun v => C.alexander v - s) T) plusLevels u) =
      (flipEquivalence C hC).1 (copyModel e₀ (fun v => -C.alexander v)
        (mem_bRegion'_iff C.alexander)
          (levelMap (coeffCounts f e₀ fun v => C.alexander v - s) plusLevels u)) := by
  rw [← hT]
  exact congrArg _ (LinearMap.congr_fun
    (levelMap_comp_hat_plus (coeffCounts_shift_neg hlev e₀) hTneg).2 u).symm

/-- It commutes with the differentials. -/
theorem convolve_flipCounts_comm (x : X) (y : G₀) (n : ℤ) :
    convolve c (convolve (coeffCounts f e₀ fun v => C.alexander v - s) T) x y n =
      convolve (convolve (coeffCounts f e₀ fun v => C.alexander v - s) T) c₀ x y n := by
  set F := convolve (coeffCounts f e₀ fun v => C.alexander v - s) T
  have hF : ∀ x y n, n < 0 → F x y n = 0 := fun x y n hn => convolve_of_neg _ _ _ _ hn
  refine congrFun (congrFun (congrFun (eq_of_levelMap_plus_eq (fun x y n => convolve_of_neg _ _ x y)
    (fun x y n => convolve_of_neg _ _ x y) ?_) x) y) n
  refine ((levelMap_comp_hat_plus hneg hF).2.symm.trans ?_).trans
    (levelMap_comp_hat_plus hF hneg₀).2
  refine LinearMap.ext fun u =>
    (copyModel e₀ (fun _ => 0) (mem_bRegion_iff C.alexander)).injective ?_
  simp only [LinearMap.comp_apply]
  have hs := isGradedChainMap_projection_shift C s
  have hd := fun v => copyModel_levelDifferential (C := C) e₀ hneg₀ hc₀ v
  have hF' := fun v => copyModel_levelMap_flipCounts (f := f) hlev (hC := hC) hTneg hT v
  rw [show copyModel e₀ (fun _ => 0) (mem_bRegion_iff C.alexander)
      (levelMap c₀ Flavour.plus.levels (levelMap F Flavour.plus.levels u)) = _ from hd _]
  refine (hF' _).trans (((congrArg (flipEquivalence C hC).1 ?_).trans
    (LinearMap.congr_fun (flipEquivalence C hC).2.1.1.1 _)).trans
      (congrArg (bComplex C).differential (hF' _).symm))
  refine (shift_regionMap_eq hlev e₀ _).symm.trans
    (Eq.trans ?_ (congrArg (bComplex' C).differential (shift_regionMap_eq hlev e₀ u)))
  exact (congrArg _ (LinearMap.congr_fun (regionMap_comp_levelDifferential
      (isUpperSet_aRegion s).ordConnected mem_aRegion_diagonal hlev hδ hneg hfd) u)).trans
    (LinearMap.congr_fun hs.1 (regionMap f C.alexander (aRegion s) u))

omit hfd hδ in
/-- **A homotopy to the flip as counts.**  An equivariant homotopy of one degree from the flip
after the coefficients at `z` to other counts is one of counts. -/
theorem exists_homotopyCounts {F : X → G₀ → ℤ → ZMod 2}
    (hF : ∀ x y n, n < 0 → F x y n = 0) {gr : X → ℤ} {k : ℤ}
    {H : (X × plusLevels →₀ ZMod 2) →ₗ[ZMod 2] (bComplex C).Chain}
    (hHU : ∀ u, H (lowerLevel (ZMod 2) X plusLevels u) = (bComplex C).U (H u))
    (hHh : IsHomogeneous (levelDegree gr) (bComplex C).grading k H)
    (hH : ∀ u, (flipEquivalence C hC).1 (copyModel e₀ (fun v => -C.alexander v)
        (mem_bRegion'_iff C.alexander)
          (levelMap (coeffCounts f e₀ fun v => C.alexander v - s) plusLevels u)) +
        copyModel e₀ (fun _ => 0) (mem_bRegion_iff C.alexander) (levelMap F plusLevels u) =
      H (levelDifferential c plusLevels u) + (bComplex C).differential (H u)) :
    ∃ K : X → G₀ → ℤ → ZMod 2, (∀ x y n, n < 0 → K x y n = 0) ∧
      (∀ x y n, K x y n ≠ 0 → C.maslov (e₀ y) = gr x + 2 * n + k) ∧
      ∀ x y n, convolve (coeffCounts f e₀ fun v => C.alexander v - s) T x y n + F x y n =
        convolve c K x y n + convolve K c₀ x y n := by
  set Φc := copyModel e₀ (fun _ => 0) (mem_bRegion_iff C.alexander) with hΦc
  obtain ⟨K, hK, hKH, hdeg⟩ := exists_levelMap_eq (Φc.symm.toLinearMap ∘ₗ H) fun u =>
    Φc.injective (by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hΦc, copyModel_lowerLevel,
        LinearEquiv.apply_symm_apply]
      exact hHU u)
  refine ⟨K, hK, fun x y n hn => ?_, fun x y n => ?_⟩
  · refine hdeg gr (fun y => C.maslov (e₀ y)) k ?_ x y n hn
    rintro ⟨x, i⟩ ⟨y, j⟩ hp
    set q' := copyIndex e₀ (fun _ => 0) (mem_bRegion_iff C.alexander) (y, j)
    have hq : q' ∈ (H (single (x, i) 1)).support := by
      rw [mem_support_iff] at hp ⊢
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, hΦc, copyModel, Finsupp.domLCongr_symm,
        Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply] at hp
      simpa using hp
    have := hHh (x, i) q' hq
    change infinityGrading C.maslov q'.1 = _ at this
    rw [grading_copyIndex] at this
    simp only [levelDegree] at this ⊢
    omega
  set A := convolve (coeffCounts f e₀ fun v => C.alexander v - s) T
  have hA : ∀ x y n, n < 0 → A x y n = 0 := fun x y n hn => convolve_of_neg _ _ _ _ hn
  refine congrFun (congrFun (congrFun (eq_of_levelMap_plus_eq (a := A + F)
    (b := convolve c K + convolve K c₀) (fun x y n hn => ?_) (fun x y n hn => ?_) ?_) x) y) n
  · simp [hA x y n hn, hF x y n hn]
  · simp [convolve_of_neg (hn := hn)]
  have hsum := fun {a : X → G₀ → ℤ → ZMod 2} (ha : ∀ x y n, n < 0 → a x y n = 0) =>
    (isSummable_hat_plus ha).2
  rw [levelMap_add (hsum hA) (hsum hF),
    levelMap_add (hsum fun x y n hn => convolve_of_neg _ _ x y hn)
      (hsum fun x y n hn => convolve_of_neg _ _ x y hn),
    ← (levelMap_comp_hat_plus hneg hK).2, ← (levelMap_comp_hat_plus hK hneg₀).2]
  refine LinearMap.ext fun u => Φc.injective ?_
  have hKu : ∀ v, Φc (levelMap K plusLevels v) = H v := fun v => by
    rw [hKH]
    exact Φc.apply_symm_apply _
  simp only [LinearMap.add_apply, LinearMap.comp_apply]
  refine (map_add Φc _ _).trans (Eq.trans ?_ (map_add Φc _ _).symm)
  refine (congrArg₂ (· + ·) (copyModel_levelMap_flipCounts hlev hTneg hT u) rfl).trans
    ((hH u).trans (congrArg₂ (· + ·) (hKu _).symm ?_))
  exact (congrArg _ (hKu u)).symm.trans (copyModel_levelDifferential e₀ hneg₀ hc₀ _).symm

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
