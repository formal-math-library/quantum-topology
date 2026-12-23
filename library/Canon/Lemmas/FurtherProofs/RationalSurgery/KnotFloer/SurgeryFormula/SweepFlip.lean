/-
The homotopy from the flip to the counted map `h` on one label, from the counts of a sweep.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.TowerSweep
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.ClassComparison
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.LevelTower

/-!
# The flip from the counts of a sweep

The levels `i ≥ 0` of a copy read at `z` are `C{j ≥ 0}`, its differential moved by the difference
of the Alexander gradings.  So when two chain maps given by counts, from the copy read at `w` and
from the copy read at `z` to one complex with the homology of the sphere, see the two classes, and
carry the counts of a label into the first copy and its coefficients at `z` to homotopic maps,
then the counts of the label are, in the model of `B⁺`, the flip after the coefficients at `z` up
to a homotopy.

## Main results

* `KnotFloer.SurgeryFormula.copyModel_levelDifferential_row`: the copy read at `z` is `C{j ≥ 0}`.
* `KnotFloer.SurgeryFormula.exists_flip_homotopy_of_counts`: the homotopy of one label.
-/

noncomputable section

open Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels
  FurtherProofs.RationalSurgery.FloerAnalysis.GradedTower FloerAnalysis.Surgery

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer _root_.KnotFloer.SurgeryFormula

/-- A coordinate of the differential on a generator. -/
private theorem levelDifferential_single_apply {R : Type*} [CommRing R] {G : Type*} {L : Set ℤ}
    {c : G → G → ℤ → R} [Finite G]
    (hfin : ∀ x y, ∀ i ∈ L, {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite) (x : G) (i : L) (r : R)
    (y : G) (k : L) :
    levelDifferential c L (Finsupp.single (x, i) r) (y, k) = r * c x y ((i : ℤ) - k) := by
  have hs : (Function.support fun p : G × L =>
      Finsupp.single p (c x p.1 ((i : ℤ) - p.2))).Finite := by
    refine Set.Finite.subset ((((Set.finite_univ (α := G)).prod
      (Set.finite_iUnion fun y => hfin x y i i.2))).preimage
        (f := fun p : G × L => (p.1, (p.2 : ℤ))) ?_) fun p hp =>
      ⟨trivial, Set.mem_iUnion.2 ⟨p.1, p.2.2, fun e => hp (by simp [e])⟩⟩
    exact fun p _ q _ e => Prod.ext (congrArg Prod.fst e :) (Subtype.ext (congrArg Prod.snd e :))
  simp only [levelDifferential, Finsupp.linearCombination_single, Finsupp.smul_apply, smul_eq_mul]
  congr 1
  have := (Finsupp.applyAddHom (y, k)).map_finsum hs
  simp only [Finsupp.applyAddHom_apply] at this
  rw [this, finsum_eq_single _ (y, k) fun p hp => Finsupp.single_eq_of_ne hp.symm,
    Finsupp.single_eq_same]

variable {G G₀ X : Type*} {C : KnotComplex G} (e₀ : G₀ ≃ G)

/-- The coefficient ring, polynomials in one variable over the field with two elements. -/
@[reducible] private def FU : Type := MvPolynomial (Fin 1) (ZMod 2)

/-- The differential of a copy read at `z` becomes that of `C{j ≥ 0}`. -/
theorem copyModel_levelDifferential_row [Finite G₀] {c : G₀ → G₀ → ℤ → ZMod 2}
    (hneg : ∀ x y j, j < 0 → c x y j = 0)
    (hc : ∀ x y j, c x y j = coeffCounts C.differential e₀
      (fun v => C.alexander v - C.alexander (e₀ x)) (e₀ x) y j)
    (u : G₀ × plusLevels →₀ ZMod 2) :
    copyModel e₀ (fun v => -C.alexander v) (mem_bRegion'_iff C.alexander)
        (levelDifferential c plusLevels u) =
      (bComplex' C).differential
        (copyModel e₀ (fun v => -C.alexander v) (mem_bRegion'_iff C.alexander) u) := by
  refine LinearMap.congr_fun
    (f := (copyModel e₀ (fun v => -C.alexander v) (mem_bRegion'_iff C.alexander)).toLinearMap ∘ₗ
      levelDifferential c _)
    (g := (bComplex' C).differential ∘ₗ
      (copyModel e₀ (fun v => -C.alexander v) (mem_bRegion'_iff C.alexander)).toLinearMap)
    (Counts.ext_entries fun ⟨x, i⟩ q => ?_) u
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, copyModel_apply,
    show copyModel e₀ (fun v => -C.alexander v) (mem_bRegion'_iff C.alexander) (single (x, i) 1) =
      single (copyIndex e₀ (fun v => -C.alexander v) (mem_bRegion'_iff C.alexander) (x, i)) 1 from
        Finsupp.domLCongr_single _ _ _,
    show (copyIndex e₀ _ _).symm q = (e₀.symm q.1.1, ⟨q.1.2 - -C.alexander q.1.1, _⟩) from rfl,
    levelDifferential_single_apply (c := c) (L := plusLevels)
      (fun x y i _ => (Set.finite_Icc (0 : ℤ) i).subset fun k hk =>
        ⟨hk.1, not_lt.1 fun h => hk.2 (hneg x y _ (sub_neg.2 h))⟩),
    one_mul, projection_apply_single, ← infinityMap_eq_infinityDifferential, infinityMap_apply,
    hc, coeffCounts, e₀.apply_symm_apply]
  simp only [copyIndex, Equiv.coe_fn_mk]
  refine if_congr (by omega) ?_ rfl
  congr 3
  omega

/-- The variable of a copy becomes that of `C{j ≥ 0}`. -/
theorem copyModel_lowerLevel_row (u : G₀ × plusLevels →₀ ZMod 2) :
    copyModel e₀ (fun v => -C.alexander v) (mem_bRegion'_iff C.alexander)
        (lowerLevel (ZMod 2) G₀ plusLevels u) =
      (bComplex' C).U
        (copyModel e₀ (fun v => -C.alexander v) (mem_bRegion'_iff C.alexander) u) := by
  classical
  refine LinearMap.congr_fun
    (f := (copyModel e₀ (fun v => -C.alexander v) (mem_bRegion'_iff C.alexander)).toLinearMap ∘ₗ
      lowerLevel (ZMod 2) G₀ _)
    (g := (bComplex' C).U ∘ₗ
      (copyModel e₀ (fun v => -C.alexander v) (mem_bRegion'_iff C.alexander)).toLinearMap)
    (Counts.ext_entries fun ⟨x, i⟩ q => ?_) u
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, copyModel_apply,
    show copyModel e₀ (fun v => -C.alexander v) (mem_bRegion'_iff C.alexander) (single (x, i) 1) =
      single (copyIndex e₀ (fun v => -C.alexander v) (mem_bRegion'_iff C.alexander) (x, i)) 1 from
        Finsupp.domLCongr_single _ _ _,
    projection_apply_single]
  obtain ⟨⟨y, k⟩, rfl⟩ :=
    (copyIndex e₀ (fun v => -C.alexander v) (mem_bRegion'_iff C.alexander)).surjective q
  rw [Equiv.symm_apply_apply]
  simp only [copyIndex, Equiv.coe_fn_mk, infinityShift, lmapDomain_apply, mapDomain_single,
    lowerLevel, linearCombination_single, one_smul]
  by_cases h : (i : ℤ) - 1 ∈ plusLevels
  · rw [dif_pos h]
    simp only [single_apply, Prod.mk.injEq, Subtype.ext_iff, e₀.apply_eq_iff_eq]
    refine if_congr (and_congr_right fun e => ?_) rfl rfl
    subst e
    constructor <;> intro e <;> omega
  · rw [dif_neg h, Finsupp.zero_apply, single_eq_of_ne]
    intro e
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    have hk : (0 : ℤ) ≤ k := k.2
    obtain rfl := e₀.injective e₁
    exact h (show (0 : ℤ) ≤ i - 1 by omega)

/-- The degrees of the place of a level of a copy in a region that begins at `r`. -/
theorem grading_copyIndex {S : Set (ℤ × ℤ)} (r : G → ℤ)
    (hS : ∀ v a, (v, a) ∈ regionBasis C.alexander S ↔ r v ≤ a) (p : G₀ × plusLevels) :
    infinityGrading C.maslov (copyIndex e₀ r hS p).1 =
      C.maslov (e₀ p.1) + 2 * r (e₀ p.1) + 2 * (p.2 : ℤ) := by
  simp only [copyIndex, Equiv.coe_fn_mk, infinityGrading]
  ring

/-- The inverse of a model, read on the basis. -/
theorem support_copyModel_symm {S : Set (ℤ × ℤ)} (r : G → ℤ)
    (hS : ∀ v a, (v, a) ∈ regionBasis C.alexander S ↔ r v ≤ a) (q : regionBasis C.alexander S) :
    (copyModel e₀ r hS).symm (single q 1) = single ((copyIndex e₀ r hS).symm q) 1 :=
  Finsupp.domLCongr_single (e := (copyIndex e₀ r hS).symm) q 1

/-- Maps by counts commute with `U` on the levels `i ≥ 0`. -/
private theorem levelMap_lowerLevel_plus {Y Z : Type*} [Finite Z] {b : Y → Z → ℤ → ZMod 2}
    (hb : ∀ x y j, j < 0 → b x y j = 0) (u : Y × plusLevels →₀ ZMod 2) :
    levelMap b plusLevels (lowerLevel (ZMod 2) Y plusLevels u) =
      lowerLevel (ZMod 2) Z plusLevels (levelMap b plusLevels u) :=
  (lowerLevel_levelMap Flavour.plus (isSummable_of_bddBelow hb
    (show BddBelow Flavour.plus.levels from bddBelow_Ici)) hb u).symm

variable [Finite G₀] [Finite X] {G'' : Type*} [Finite G''] {hC : HasFlipEquivalence C}

/-- **The homotopy of one label from the counts of a sweep.**  The label has a chain map over
`F₂[U]` of level at most `s` and of one degree; its counts into the copy read at `w` are a chain
map of that degree.  Two chain maps by counts of degree zero, from the copies read at `w` and at
`z` to one complex with a class of the sphere, see the classes and make the counts of the label
and its coefficients at `z` homotopic.  Then in the model of `B⁺` the counts are the flip after
those coefficients, up to an equivariant homotopy. -/
theorem exists_flip_homotopy_of_counts {s : ℤ} {c₀ c₀' : G₀ → G₀ → ℤ → ZMod 2}
    (hneg₀ : ∀ x y j, j < 0 → c₀ x y j = 0)
    (hc₀ : ∀ x y (j : ℕ), c₀ x y j = (C.differential (single (e₀ x) 1) (e₀ y)).coeff (single 0 j))
    (hneg₀' : ∀ x y j, j < 0 → c₀' x y j = 0)
    (hc₀' : ∀ x y j, c₀' x y j = coeffCounts C.differential e₀
      (fun v => C.alexander v - C.alexander (e₀ x)) (e₀ x) y j)
    {f : (X →₀ FU) →ₗ[FU] (G →₀ FU)} {δ : (X →₀ FU) →ₗ[FU] (X →₀ FU)}
    {c : X → X → ℤ → ZMod 2} (hneg : ∀ x y j, j < 0 → c x y j = 0)
    (hlev : HasLevelLE f C.alexander s)
    (hδ : ∀ x y (j : ℕ), c x y j = (δ (single x 1) y).coeff (single 0 j))
    (hfd : f ∘ₗ δ = C.differential ∘ₗ f) {gr : X → ℤ} {k : ℤ}
    (hdeg : ∀ x v, ∀ μ ∈ (f (single x 1) v).support,
      C.maslov v - 2 * (μ 0 : ℤ) = gr x + k + 2 * s)
    {fh : X → G₀ → ℤ → ZMod 2} (hnegh : ∀ x y j, j < 0 → fh x y j = 0)
    (hfhd : ∀ u, levelMap fh plusLevels (levelDifferential c plusLevels u) =
      levelDifferential c₀ plusLevels (levelMap fh plusLevels u))
    (hfhdeg : ∀ x y j, fh x y j ≠ 0 → C.maslov (e₀ y) = gr x + k + 2 * j)
    {cl : (bComplex C).Chain} {cl' : (bComplex' C).Chain} {cl'' : G'' × plusLevels →₀ ZMod 2}
    (hcl : (columnTower C).IsSphereClass cl) (hcl' : (rowTower C).IsSphereClass cl')
    {c'' : G'' → G'' → ℤ → ZMod 2} {M'' : G'' → ℤ} (H'' : IsGradedBy c'' M'')
    (hsq'' : ∀ v, levelDifferential c'' Flavour.plus.levels
      (levelDifferential c'' Flavour.plus.levels v) = 0)
    (hcl'' : (levelTower H'' hsq'').IsSphereClass cl'')
    {kw kz : G₀ → G'' → ℤ → ZMod 2} (hnegw : ∀ x y j, j < 0 → kw x y j = 0)
    (hnegz : ∀ x y j, j < 0 → kz x y j = 0)
    (hkw : ∀ u, levelMap kw plusLevels (levelDifferential c₀ plusLevels u) =
      levelDifferential c'' plusLevels (levelMap kw plusLevels u))
    (hkz : ∀ u, levelMap kz plusLevels (levelDifferential c₀' plusLevels u) =
      levelDifferential c'' plusLevels (levelMap kz plusLevels u))
    (hwdeg : ∀ x y j, kw x y j ≠ 0 → M'' y = C.maslov (e₀ x) + 2 * j)
    (hzdeg : ∀ x y j, kz x y j ≠ 0 →
      M'' y = C.maslov (e₀ x) - 2 * C.alexander (e₀ x) + 2 * j)
    (hwne : ∀ v, levelDifferential c'' plusLevels v ≠ levelMap kw plusLevels
      ((copyModel e₀ (fun _ => 0) (mem_bRegion_iff C.alexander)).symm cl))
    (hzne : ∀ v, levelDifferential c'' plusLevels v ≠ levelMap kz plusLevels
      ((copyModel e₀ (fun v => -C.alexander v) (mem_bRegion'_iff C.alexander)).symm cl'))
    {K : (X × plusLevels →₀ ZMod 2) →ₗ[ZMod 2] (G'' × plusLevels →₀ ZMod 2)}
    (hKU : ∀ u, K (lowerLevel (ZMod 2) X plusLevels u) =
      lowerLevel (ZMod 2) G'' plusLevels (K u))
    (hKh : IsHomogeneous (levelDegree gr) (levelDegree M'') (k + 1) K)
    (hK : ∀ u, levelMap kw plusLevels (levelMap fh plusLevels u) + levelMap kz plusLevels
        (levelMap (coeffCounts f e₀ fun v => C.alexander v - s) plusLevels u) =
      K (levelDifferential c plusLevels u) + levelDifferential c'' plusLevels (K u)) :
    ∃ H : (X × plusLevels →₀ ZMod 2) →ₗ[ZMod 2] (bComplex C).Chain,
      (∀ u, H (lowerLevel (ZMod 2) X plusLevels u) = (bComplex C).U (H u)) ∧
      IsHomogeneous (levelDegree gr) (bComplex C).grading (k + 1) H ∧
      ∀ u, (flipEquivalence C hC).1 (copyModel e₀ (fun v => -C.alexander v)
          (mem_bRegion'_iff C.alexander)
            (levelMap (coeffCounts f e₀ fun v => C.alexander v - s) plusLevels u)) +
          copyModel e₀ (fun _ => 0) (mem_bRegion_iff C.alexander) (levelMap fh plusLevels u) =
        H (levelDifferential c plusLevels u) + (bComplex C).differential (H u) := by
  set Φc := copyModel e₀ (fun _ => 0) (mem_bRegion_iff C.alexander) with hΦc
  set Φr := copyModel e₀ (fun v => -C.alexander v) (mem_bRegion'_iff C.alexander) with hΦr
  set fz := coeffCounts f e₀ fun v => C.alexander v - s with hfz
  -- the maps out of the models
  have ha : (columnTower C).IsChainMap (levelTower H'' hsq'') 0
      (levelMap kw plusLevels ∘ₗ Φc.symm.toLinearMap) := by
    refine ⟨fun v => ?_, fun v => ?_, fun q p hp => ?_⟩
    · obtain ⟨u, rfl⟩ := Φc.surjective v
      show levelMap kw plusLevels (Φc.symm ((bComplex C).differential (Φc u))) =
        levelDifferential c'' plusLevels (levelMap kw plusLevels (Φc.symm (Φc u)))
      rw [← copyModel_levelDifferential e₀ hneg₀ hc₀, Φc.symm_apply_apply, Φc.symm_apply_apply]
      exact hkw u
    · obtain ⟨u, rfl⟩ := Φc.surjective v
      show levelMap kw plusLevels (Φc.symm ((bComplex C).U (Φc u))) =
        lowerLevel (ZMod 2) G'' plusLevels (levelMap kw plusLevels (Φc.symm (Φc u)))
      rw [← copyModel_lowerLevel, Φc.symm_apply_apply, Φc.symm_apply_apply]
      exact (levelMap_lowerLevel_plus hnegw u)
    · change p ∈ (levelMap kw plusLevels (Φc.symm (single q 1))).support at hp
      rw [hΦc, support_copyModel_symm] at hp
      obtain ⟨⟨x, i⟩, rfl⟩ :=
        (copyIndex e₀ (fun _ => 0) (mem_bRegion_iff C.alexander)).surjective q
      rw [Equiv.symm_apply_apply] at hp
      have hp : levelMap kw plusLevels (single (x, i) 1) p ≠ 0 := Finsupp.mem_support_iff.1 hp
      obtain ⟨y, j⟩ := p
      replace hp : kw x y ((i : ℤ) - j) ≠ 0 := fun h => hp
        ((levelMap_single_apply (L := plusLevels) (isSummable_of_bddBelow hnegw bddBelow_Ici)
          x i 1 y j).trans ((one_mul _).trans h))
      have := hwdeg x y _ hp
      show levelDegree M'' (y, j) = infinityGrading C.maslov
        (copyIndex e₀ (fun _ => 0) (mem_bRegion_iff C.alexander) (x, i)).1 + 0
      rw [grading_copyIndex]
      simp only [levelDegree]
      omega
  have hb : (rowTower C).IsChainMap (levelTower H'' hsq'') 0
      (levelMap kz plusLevels ∘ₗ Φr.symm.toLinearMap) := by
    refine ⟨fun v => ?_, fun v => ?_, fun q p hp => ?_⟩
    · obtain ⟨u, rfl⟩ := Φr.surjective v
      show levelMap kz plusLevels (Φr.symm ((bComplex' C).differential (Φr u))) =
        levelDifferential c'' plusLevels (levelMap kz plusLevels (Φr.symm (Φr u)))
      rw [← copyModel_levelDifferential_row e₀ hneg₀' hc₀', Φr.symm_apply_apply,
        Φr.symm_apply_apply]
      exact hkz u
    · obtain ⟨u, rfl⟩ := Φr.surjective v
      show levelMap kz plusLevels (Φr.symm ((bComplex' C).U (Φr u))) =
        lowerLevel (ZMod 2) G'' plusLevels (levelMap kz plusLevels (Φr.symm (Φr u)))
      rw [← copyModel_lowerLevel_row, Φr.symm_apply_apply, Φr.symm_apply_apply]
      exact (levelMap_lowerLevel_plus hnegz u)
    · change p ∈ (levelMap kz plusLevels (Φr.symm (single q 1))).support at hp
      rw [hΦr, support_copyModel_symm] at hp
      obtain ⟨⟨x, i⟩, rfl⟩ := (copyIndex e₀ (fun v => -C.alexander v)
        (mem_bRegion'_iff C.alexander)).surjective q
      rw [Equiv.symm_apply_apply] at hp
      have hp : levelMap kz plusLevels (single (x, i) 1) p ≠ 0 := Finsupp.mem_support_iff.1 hp
      obtain ⟨y, j⟩ := p
      replace hp : kz x y ((i : ℤ) - j) ≠ 0 := fun h => hp
        ((levelMap_single_apply (L := plusLevels) (isSummable_of_bddBelow hnegz bddBelow_Ici)
          x i 1 y j).trans ((one_mul _).trans h))
      have := hzdeg x y _ hp
      show levelDegree M'' (y, j) = infinityGrading C.maslov
        (copyIndex e₀ (fun v => -C.alexander v) (mem_bRegion'_iff C.alexander) (x, i)).1 + 0
      rw [grading_copyIndex]
      simp only [levelDegree]
      omega
  -- the coefficients at `z` factor through `A⁺`
  have hq : ∀ u, Φr (levelMap fz plusLevels u) = projection (infinityShift G s)
      (regionBasis C.alexander (aRegion s)) (regionBasis C.alexander bRegion')
      (regionMap f C.alexander (aRegion s) u) := fun u => (shift_regionMap_eq hlev e₀ u).symm
  have hs := isGradedChainMap_projection_shift C s
  have hreg := regionMap_comp_lowerLevel (isUpperSet_aRegion s).ordConnected
    mem_aRegion_diagonal hlev
  refine exists_flip_homotopy_of_sweep hC hcl hcl' hcl'' ha hwne hb hzne
    (p := Φc.toLinearMap ∘ₗ levelMap fh plusLevels)
    (q := Φr.toLinearMap ∘ₗ levelMap fz plusLevels) (K := K) (fun u => ?_) (fun u => ?_) ?_
    (fun u => ?_) (fun u => ?_) ?_ hKU hKh (fun u => ?_)
  · show Φc (levelMap fh plusLevels (levelDifferential c plusLevels u)) = _
    rw [hfhd]
    exact copyModel_levelDifferential e₀ hneg₀ hc₀ _
  · exact (congrArg Φc (levelMap_lowerLevel_plus hnegh u)).trans (copyModel_lowerLevel e₀ _)
  · have h₀ := isHomogeneous_copyModel (C := C) (e₀ := e₀) (g := fun y => C.maslov (e₀ y))
      (c := 0) (t := 0) fun y => rfl
    simp only [add_zero] at h₀
    refine IsHomogeneous.comp' h₀ ?_ (add_zero k)
    rintro ⟨x, i⟩ ⟨y, j⟩ hp
    rw [mem_support_iff, levelMap_single_apply (isSummable_of_bddBelow hnegh bddBelow_Ici),
      one_mul] at hp
    have := hfhdeg x y _ hp
    simp only [levelDegree]
    omega
  · show Φr (levelMap fz plusLevels (levelDifferential c plusLevels u)) =
      (bComplex' C).differential (Φr (levelMap fz plusLevels u))
    rw [hq, hq]
    exact (congrArg _ (LinearMap.congr_fun (regionMap_comp_levelDifferential
      (isUpperSet_aRegion s).ordConnected mem_aRegion_diagonal hlev hδ hneg hfd) u)).trans
      (LinearMap.congr_fun hs.1 (regionMap f C.alexander (aRegion s) u))
  · show Φr (levelMap fz plusLevels (lowerLevel (ZMod 2) X plusLevels u)) =
      (bComplex' C).U (Φr (levelMap fz plusLevels u))
    rw [hq, hq]
    exact (congrArg _ (LinearMap.congr_fun hreg u)).trans
      (LinearMap.congr_fun hs.2.1 (regionMap f C.alexander (aRegion s) u))
  · rw [show Φr.toLinearMap ∘ₗ levelMap fz plusLevels = projection (infinityShift G s)
        (regionBasis C.alexander (aRegion s)) (regionBasis C.alexander bRegion') ∘ₗ
        regionMap f C.alexander (aRegion s) from LinearMap.ext hq]
    exact IsHomogeneous.comp' hs.2.2 (isHomogeneous_regionMap (M := gr) (e := k + 2 * s)
      fun x v μ hμ => by
        have := hdeg x v μ hμ
        omega) (by ring)
  · show levelMap kw plusLevels (Φc.symm (Φc (levelMap fh plusLevels u))) +
        levelMap kz plusLevels (Φr.symm (Φr (levelMap fz plusLevels u))) = _
    rw [Φc.symm_apply_apply, Φr.symm_apply_apply]
    exact hK u

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
