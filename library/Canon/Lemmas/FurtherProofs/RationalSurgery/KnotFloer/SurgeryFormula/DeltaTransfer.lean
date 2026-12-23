/-
Isomorphisms of the homologies of the kernels of the powers of the variable along equivalences.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.Truncated
import Canon.Lemmas.KnotFloer.SurgeryFormula.ConeDelta
import Canon.Lemmas.KnotFloer.SurgeryFormula.Transfer
import Canon.Lemmas.KnotFloer.SurgeryFormula.TwistedAlgebra
import Canon.Lemmas.FurtherProofs.RationalSurgery.HeegaardFloer.Involutive.CoefficientMap
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.DeltaTruncation

/-!
# Transfer of the homologies of the kernels

Each level of a comparison may have its own path for the surgery and its own complex of the knot.
An equivalence of counts up to `N` of degree zero gives isomorphisms of the graded homologies of
the kernels of `U ^ n` for `n ≤ N + 1`, as only the multiplicities below `n` occur there.  An
equivalence of knot complexes gives them for the surgery cones of every step and every compatible
grading, as a map of cones bijective on homology is so on the kernels.

## Main results

* `FloerAnalysis.FlavourLevels.IsEquivUpTo.hasRelativelyGradedEquiv_deltaPiece`: for counts.
* `KnotFloer.SurgeryFormula.KnotEquivalence.hasRelativelyGradedEquiv_deltaPiece`: for cones.
-/

noncomputable section

open Finsupp HeegaardFloer FurtherProofs.RationalSurgery.HeegaardFloer FloerAnalysis
  FloerAnalysis.ConeTails FloerAnalysis.FlavourLevels
  FurtherProofs.RationalSurgery.FloerAnalysis.GradedTower
open KnotFloer KnotFloer.SurgeryFormula FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

namespace FurtherProofs.RationalSurgery.FloerAnalysis.FlavourLevels

open FurtherProofs.RationalSurgery

variable {G G' : Type*} [Finite G] [Finite G'] {c : G → G → ℤ → ZMod 2}
  {c' : G' → G' → ℤ → ZMod 2} {M : G → ℤ} {M' : G' → ℤ}

/-- **An equivalence up to `N` of degree zero** gives isomorphisms of the homologies of the
kernels of `U ^ n` for `n ≤ N + 1`. -/
theorem IsEquivUpTo.hasRelativelyGradedEquiv_deltaPiece {N : ℕ} {f : G → G' → ℤ → ZMod 2}
    (hf : IsEquivUpTo N c c' f) (hdeg : ∀ x y k, f x y k ≠ 0 → M' y = M x + 2 * k)
    (H : IsGradedBy c M) (H' : IsGradedBy c' M')
    (hsq : ∀ v, levelDifferential c Flavour.plus.levels
      (levelDifferential c Flavour.plus.levels v) = 0)
    (hsq' : ∀ v, levelDifferential c' Flavour.plus.levels
      (levelDifferential c' Flavour.plus.levels v) = 0) {n : ℕ} (hn : n ≤ N + 1) :
    HasRelativelyGradedEquiv (R := ZMod 2)
      (deltaPiece (isPlusComplex_levels H hsq).commute (levelDegree M) n)
      (deltaPiece (isPlusComplex_levels H' hsq').commute (levelDegree M') n) := by
  have := ordConnected_levels Flavour.plus
  set L := Set.Ico (0 : ℤ) n
  have hL : BddBelow L := bddBelow_Ico
  have hD : ∀ i ∈ L, ∀ j ∈ L, i - j ∈ {k : ℤ | k ≤ N} := fun i hi j hj => by
    simp only [L, Set.mem_Ico] at hi hj
    show i - j ≤ N
    omega
  have hneg := hf.eq_zero_of_neg
  have hchain : ∀ u, levelMap c' L (levelMap f L u) = levelMap f L (levelMap c L u) := fun u =>
    LinearMap.congr_fun ((levelMap_comp_of_bddBelow hL hneg H'.eq_zero_of_neg).trans
      ((levelMap_congr hD fun x y k hk => hf.comm x y k hk).trans
        (levelMap_comp_of_bddBelow hL H.eq_zero_of_neg hneg).symm)) u
  have hI : ∀ u, levelMap f Flavour.plus.levels (levelIncl G n u) =
      levelIncl G' n (levelMap f L u) := fun u => (levelIncl_levelMap hneg n u).symm
  have hIc : ∀ u, levelDifferential c Flavour.plus.levels (levelIncl G n u) =
      levelIncl G n (levelMap c L u) := fun u => (levelIncl_levelMap H.eq_zero_of_neg n u).symm
  have hIc' : ∀ u, levelDifferential c' Flavour.plus.levels (levelIncl G' n u) =
      levelIncl G' n (levelMap c' L u) := fun u =>
    (levelIncl_levelMap H'.eq_zero_of_neg n u).symm
  have hinj : Function.Injective (levelIncl G n) := mapDomain_injective (levelPlace_injective n)
  have hinj' : Function.Injective (levelIncl G' n) :=
    mapDomain_injective (levelPlace_injective n)
  have hmem : ∀ v, ((lowerLevel (ZMod 2) G Flavour.plus.levels) ^ n) v = 0 →
      ∃ u, levelIncl G n u = v := fun v hv => by
    obtain ⟨u, hu⟩ := (pow_eq_zero_iff_levelIncl (LinearEquiv.refl _ _) (fun _ => rfl) n v).1 hv
    exact ⟨u, hu⟩
  have hmem' : ∀ v, ((lowerLevel (ZMod 2) G' Flavour.plus.levels) ^ n) v = 0 →
      ∃ u, levelIncl G' n u = v := fun v hv => by
    obtain ⟨u, hu⟩ := (pow_eq_zero_iff_levelIncl (LinearEquiv.refl _ _) (fun _ => rfl) n v).1 hv
    exact ⟨u, hu⟩
  have hker : ∀ u, ((lowerLevel (ZMod 2) G Flavour.plus.levels) ^ n) (levelIncl G n u) = 0 :=
    fun u => (pow_eq_zero_iff_levelIncl (LinearEquiv.refl _ _) (fun _ => rfl) n _).2 ⟨u, rfl⟩
  have hker' : ∀ u, ((lowerLevel (ZMod 2) G' Flavour.plus.levels) ^ n) (levelIncl G' n u) = 0 :=
    fun u => (pow_eq_zero_iff_levelIncl (LinearEquiv.refl _ _) (fun _ => rfl) n _).2 ⟨u, rfl⟩
  obtain ⟨hi, hs⟩ := quasiIso_of_hat hL H.eq_zero_of_neg H'.eq_zero_of_neg hneg
    (fun u => hinj (by rw [← hIc, ← hIc, hsq, map_zero]))
    (fun u => hinj' (by rw [← hIc', ← hIc', hsq', map_zero])) hchain hf.hat_comm
    hf.isHatBijective.1 hf.isHatBijective.2
  refine SurgeryFormula.hasRelativelyGradedEquiv_deltaPiece (isPlusComplex_levels H hsq)
    (isPlusComplex_levels H' hsq') n 0 (levelMap f Flavour.plus.levels)
    (fun v hv => ?_) (fun v hv => ?_) (fun v _ => ?_) (fun k v _ hv => ?_)
    (fun v hv hdv ⟨w, hw, hdw⟩ => ?_) fun w hw hdw => ?_
  · obtain ⟨u, rfl⟩ := hmem v hv
    rw [hI]
    exact hker' _
  · obtain ⟨u, rfl⟩ := hmem v hv
    rw [hIc, hI, hI, hIc', hchain]
  · exact (lowerLevel_levelMap _ (isSummable_hat_plus hneg).2 hneg v).symm
  · exact apply_mem_supported (Involutive.LocalMap.isHomogeneous_levelMap
      (isSummable_hat_plus hneg).2 fun x y j hne => by rw [hdeg x y j hne]; ring) hv
  · obtain ⟨u, rfl⟩ := hmem v hv
    obtain ⟨w', rfl⟩ := hmem' w hw
    rw [hIc', hI] at hdw
    obtain ⟨e, he⟩ := hi u (hinj (by rw [← hIc, hdv, map_zero])) ⟨w', hinj' hdw⟩
    exact ⟨levelIncl G n e, hker _, by rw [hIc, he]⟩
  · obtain ⟨u, rfl⟩ := hmem' w hw
    obtain ⟨e, hde, r, hr⟩ := hs u (hinj' (by rw [← hIc', hdw, map_zero]))
    exact ⟨levelIncl G n e, hker _, by rw [hIc, hde, map_zero], levelIncl G' n r, hker' _,
      by rw [hIc', hr, map_sub, hI]⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.FlavourLevels

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

variable {G G' : Type*} {C : KnotComplex G} {C' : KnotComplex G'}

namespace CopyMaps

open _root_.KnotFloer.SurgeryFormula.CopyMaps

variable {e : FlipEquivalence C} {e' : FlipEquivalence C'} {s : ℤ → ℤ}

/-- A map of cones keeps every grading compatible with the step. -/
theorem isHomogeneous_coneMap_shiftGrading (M : CopyMaps C e C' e' s) {step : ℤ} {sh : ℤ → ℤ}
    (hsh : ∀ n, sh (n + step) = sh n + 2 * s n) :
    IsHomogeneous (shiftGrading C s sh) (shiftGrading C' s sh) 0 (M.coneMap step) := by
  classical
  rintro (⟨n, p⟩ | ⟨n, p⟩) r hr
  · rw [show single (Sum.inl ⟨n, p⟩ : ConeBasis C s) (1 : ZMod 2) =
      coneInclA C s n (single p 1) by simp [coneInclA], coneMap_inclA] at hr
    rcases Finset.mem_union.1 (support_add hr) with h | h
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (mapDomain_support h)
      have h1 := (M.isRegionMap_onA n).hom p q hq
      simp only [shiftGrading, Sum.elim_inl] at h1 ⊢
      omega
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (mapDomain_support h)
      have h1 := (M.horizontal n).hom p q hq
      simp only [shiftGrading, Sum.elim_inl, Sum.elim_inr, hsh] at h1 ⊢
      omega
  · rw [show single (Sum.inr (n, p) : ConeBasis C s) (1 : ZMod 2) =
      coneInclB C s n (single p 1) by simp [coneInclB], coneMap_inclB] at hr
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (mapDomain_support hr)
    have h1 := M.isRegionMap_onB.hom p q hq
    simp only [shiftGrading, Sum.elim_inr] at h1 ⊢
    omega

/-- The flip of the target may be changed in its homotopy class. -/
theorem exists_changeFlip (M : CopyMaps C e C' e' s) (e'' : FlipEquivalence C')
    (h : IsHomotopic (bComplex' C') (bComplex C') 0 e''.1 e'.1) :
    ∃ M' : CopyMaps C e C' e'' s, M'.onA = M.onA ∧ M'.onB = M.onB := by
  obtain ⟨H, hH⟩ := isHomotopic_iff.1 h
  refine ⟨{
    onA := M.onA
    onB := M.onB
    corr := fun n => H ∘ₗ regionShift C' (s n) (aRegion (s n)) bRegion' ∘ₗ M.onA n + M.corr n
    isRegionMap_onA := M.isRegionMap_onA
    isRegionMap_onB := M.isRegionMap_onB
    vertical := M.vertical
    horizontal := fun n => ?_ }, rfl, rfl⟩
  have hshift := (isRegionMap_regionShift C' (s n)).comp (M.isRegionMap_onA n) (zero_add _)
  have h1 := hH.comp_right hshift (add_zero _)
  rw [← LinearMap.comp_assoc, ← LinearMap.comp_assoc, ← horizontalMap_eq_regionShift,
    ← horizontalMap_eq_regionShift] at h1
  exact h1.trans (M.horizontal n)

end CopyMaps

/-- **An equivalence of knot complexes** gives isomorphisms of the homologies of the kernels of
the powers of `U` in the surgery cones. -/
theorem KnotEquivalence.hasRelativelyGradedEquiv_deltaPiece (E : KnotEquivalence C C')
    (hC : HasFlipEquivalence C) (hC' : HasFlipEquivalence C') {s : ℤ → ℤ} {step : ℤ}
    {sh : ℤ → ℤ} (hsh : ∀ n, sh (n + step) = sh n + 2 * s n) (n : ℕ) :
    HasRelativelyGradedEquiv (R := ZMod 2)
      (deltaPiece (isPlusComplex_cone hC hsh).commute (shiftGrading C s sh) n)
      (deltaPiece (isPlusComplex_cone hC' hsh).commute (shiftGrading C' s sh) n) := by
  set e := flipEquivalence C hC
  obtain ⟨M, hMA, hMB⟩ := (E.copyMaps e s).exists_changeFlip (flipEquivalence C' hC')
    (isHomotopic_flipEquivalence C' hC' (E.mapFlip e))
  obtain ⟨M₀, hM₀A, hM₀B⟩ := (E.symm.copyMaps (flipEquivalence C' hC') s).exists_changeFlip e
    (isHomotopic_flipEquivalence C hC _)
  have hA : ∀ k, IsRegionHomotopic (aComplex C (s k)) (aComplex C (s k)) 0
      (M₀.onA k ∘ₗ M.onA k) LinearMap.id := fun k => by
    rw [hMA, hM₀A]
    exact ⟨_, E.isRegionHomotopy (isUpperSet_aRegion (s k))⟩
  have hA' : ∀ k, IsRegionHomotopic (aComplex C' (s k)) (aComplex C' (s k)) 0
      (M.onA k ∘ₗ M₀.onA k) LinearMap.id := fun k => by
    rw [hMA, hM₀A]
    exact ⟨_, E.symm.isRegionHomotopy (isUpperSet_aRegion (s k))⟩
  obtain ⟨H, hH⟩ := M.exists_homotopy_squareZero step M₀ hA (by
    rw [hMB, hM₀B]; exact ⟨_, E.isRegionHomotopy isUpperSet_bRegion⟩)
  obtain ⟨H', hH'⟩ := M₀.exists_homotopy_squareZero step M hA' (by
    rw [hMB, hM₀B]; exact ⟨_, E.symm.isRegionHomotopy isUpperSet_bRegion⟩)
  have hd : ∀ v, M.coneMap step (coneDifferential C hC s step v) =
      coneDifferential C' hC' s step (M.coneMap step v) :=
    M.coneMap_differential step
  obtain ⟨hinj, hsurj⟩ := bijective_homology_of_squareZero (M.coneMap_differential step)
    (M₀.coneMap_differential step) (coneDifferential_coneDifferential C e s step)
    (coneDifferential_coneDifferential C' (flipEquivalence C' hC') s step) hH hH'
  have P := isPlusComplex_cone (C := C) hC hsh
  have P' := isPlusComplex_cone (C := C') hC' hsh
  obtain ⟨hi, hs⟩ := delta_quasiIso P P' (M.coneMap step) hd
    (M.coneMap_U step) hinj hsurj n
  have hpow : ∀ (j : ℕ) v,
      (coneU C' s ^ j) (M.coneMap step v) = M.coneMap step ((coneU C s ^ j) v) := by
    intro j
    induction j with
    | zero => exact fun v => rfl
    | succ m ih =>
      intro v
      rw [pow_succ, Module.End.mul_apply, ← M.coneMap_U, ih, pow_succ, Module.End.mul_apply]
  exact SurgeryFormula.hasRelativelyGradedEquiv_deltaPiece P P' n 0 (M.coneMap step)
    (fun v hv => by rw [hpow, hv, map_zero]) (fun v _ => hd v)
    (fun v _ => M.coneMap_U step v)
    (fun k v _ hv => apply_mem_supported (M.isHomogeneous_coneMap_shiftGrading hsh) hv) hi hs

/-- A window of the cone of an equivalent complex may be used instead: its kernels are those of a
window of the complex itself when the labels are unbounded. -/
theorem KnotEquivalence.exists_window_equiv (E : KnotEquivalence C C')
    (hC : HasFlipEquivalence C) (hC' : HasFlipEquivalence C') {s : ℤ → ℤ} {step : ℤ}
    {sh : ℤ → ℤ} (hsh : ∀ n, sh (n + step) = sh n + 2 * s n)
    (htop : ∀ r, ∃ N, ∀ n ≥ N, r ≤ s n) (hbot : ∀ r, ∃ M, ∀ n ≤ M, s n ≤ r) {B : Type*}
    {U δ : Module.End (ZMod 2) (B →₀ ZMod 2)} {gr : B → ℤ} (P : IsPlusComplex U δ gr) {n : ℕ}
    (h : ∃ M N, IsWindow C s step M N ∧
      ∃ PW : IsPlusComplex (windowEnd (coneU C s) (window C s step M N))
        (windowEnd (coneDifferential C hC s step) (window C s step M N))
        (fun x : window C s step M N => shiftGrading C s sh x),
        HasRelativelyGradedEquiv (R := ZMod 2) (deltaPiece P.commute gr n)
          (deltaPiece PW.commute (fun x : window C s step M N => shiftGrading C s sh x) n)) :
    ∃ M N, IsWindow C' s step M N ∧
      ∃ PW : IsPlusComplex (windowEnd (coneU C' s) (window C' s step M N))
        (windowEnd (coneDifferential C' hC' s step) (window C' s step M N))
        (fun x : window C' s step M N => shiftGrading C' s sh x),
        HasRelativelyGradedEquiv (R := ZMod 2) (deltaPiece P.commute gr n)
          (deltaPiece PW.commute (fun x : window C' s step M N => shiftGrading C' s sh x) n) := by
  obtain ⟨M, N, ⟨h₁, hMN, hup, hdown⟩, PW, he⟩ := h
  obtain ⟨M', N', -, -, hwin⟩ := exists_isWindow C' s step htop hbot 0 0
  obtain ⟨h₁', hMN', hup', hdown'⟩ := hwin
  have W' := hasPlusWindow_cone hC' hsh h₁' hMN' hup' hdown'
  exact ⟨M', N', ⟨h₁', hMN', hup', hdown'⟩, W'.isPlusComplex, hasRelativelyGradedEquiv_trans he
    (hasRelativelyGradedEquiv_trans
      (hasRelativelyGradedEquiv_symm ((hasPlusWindow_cone hC hsh h₁ hMN hup hdown).equiv_delta n))
      (hasRelativelyGradedEquiv_trans (E.hasRelativelyGradedEquiv_deltaPiece hC hC' hsh n)
        (W'.equiv_delta n)))⟩

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
