import Canon.CobordismSingularities.Structured.Proofs.Extend.Formula.Doubles
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.FibreDouble
import Canon.Lemmas.FurtherNotions.LinkBundle.CollarMaps

/-!
# Strata moved by collar maps

A stratum with corners along hyperplanes is the part in the orthant of a symmetric double.  A collar
map that is injective and immersive on the stratum extends symmetrically to the double, so it
carries the stratum to a stratum.

## Main definitions

* `FurtherNotions.LinkBundle.familyMap T`: the map of the vectors of a family given by a map of the
  points and vectors of `ℝ^∞`.

## Main results

* `FurtherNotions.LinkBundle.isBundleStratum_familyMap`: the moved stratum.
-/

open Bundle CobordismSingularities Filter HigherBord Set

open CobordismSingularities.Extend (flipFst flipFst_eq_update flipFst_flipFst
  flipFst_mem_verticalSpace forall_of_isWallSymmetric isBundleStratum_move moveGraph_apply movePoint
  moveVec moveVec_apply)

open CobordismSingularities.StrataSmoothing (extendZero_padTo extendZero_zero_vector padTo
  padTo_apply)

open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.LinkBundle

variable {n m l R k c j : ℕ} {ε : ℝ}

/-- The map of the vectors of a family in `ℝ^∞ × ℝ^n` given by a map of the points and vectors of
`ℝ^∞`: the times, their vectors and the parameter stay. -/
def familyMap (T : PointVector → PointVector) (s : FamilyVector n l) : FamilyVector n l :=
  (((T (s.1.1, s.2.1)).1, s.1.2), ((T (s.1.1, s.2.1)).2, s.2.2))

/-- There is a smooth even function that agrees with the absolute value away from zero. -/
theorem exists_contDiff_even_abs (hε : 0 < ε) :
    ∃ a : ℝ → ℝ, ContDiff ℝ ∞ a ∧ (∀ s, a (-s) = a s) ∧ (∀ s, ε ≤ |s| → a s = |s|) ∧
      ∀ s, |a s| ≤ |s| := by
  let χ : ℝ → ℝ := fun s => Real.smoothTransition (s / ε) - Real.smoothTransition (-s / ε)
  have hχ : ContDiff ℝ ∞ χ :=
    (Real.smoothTransition.contDiff.comp (contDiff_id.div_const ε)).sub
      (Real.smoothTransition.contDiff.comp (contDiff_neg.div_const ε))
  have hneg : ∀ s, χ (-s) = -χ s := fun s => by simp [χ]
  have hpos : ∀ s, ε ≤ s → χ s = 1 := fun s hs => by
    simp only [χ]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hε).2 hs),
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le),
      sub_zero]
  refine ⟨fun s => s * χ s, contDiff_id.mul hχ, fun s => ?_, fun s hs => ?_, fun s => ?_⟩
  · simp only [hneg]
    ring
  · rcases abs_cases s with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h] at hs
      simp only [hpos s hs, h, mul_one]
    · rw [h] at hs
      have := hneg s
      rw [hpos _ hs] at this
      have h1 : χ s = -1 := by linarith
      simp only [h1, h]
      ring
  · rw [abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg s) (abs_le.2 ⟨?_, ?_⟩)
    · have h1 := Real.smoothTransition.nonneg (s / ε)
      have h2 := Real.smoothTransition.le_one (-s / ε)
      simp only [χ]
      linarith
    · have h1 := Real.smoothTransition.le_one (s / ε)
      have h2 := Real.smoothTransition.nonneg (-s / ε)
      simp only [χ]
      linarith

variable {B : Type} {E : B → Type} [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (n - j))) E)] {K : Fin n → ℕ}
  {I : ∀ d : Fin n, IntSimplex (K d) l}
  {G : Fin m → Set (GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l)}

/-- **A stratum moved by a collar map is a stratum**, when another smooth map inverts it on the
stratum and its vectors. -/
theorem isBundleStratum_familyMap (h : IsBundleStratum c I G) (hc : c ≤ k) (hR : k ≤ R)
    (hε : 0 < ε) {ψ ψ' : (Fin R → ℝ) → Fin R → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hcol : IsCollarMap k ε ψ)
    (hinv : ∀ β, ∀ z ∈ G β, vectorMap ψ' (vectorMap ψ (z.1.1.1, z.1.2.1)) =
      (z.1.1.1, z.1.2.1)) :
    IsBundleStratum c I fun β => (fun z => (familyMap (vectorMap ψ) z.1, z.2)) '' G β := by
  obtain ⟨r, σ, hdisj, hσ⟩ := h
  obtain ⟨a, ha, haneg, habs, hale⟩ := exists_contDiff_even_abs (half_pos hε)
  have ha0 : a 0 = 0 := abs_eq_zero.1 (le_antisymm ((hale 0).trans_eq abs_zero) (abs_nonneg _))
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by simp)
  let P := padTo r R
  have hP : ∀ e (d : Fin R), P e d = extendZero r e d := fun e d => padTo_apply e d
  let A : (Fin R → ℝ) → Fin R → ℝ := fun p d => if (d : ℕ) < c then a (p d) else p d
  let f₀ : (Fin r → ℝ) → Fin R → ℝ := fun e d => if (d : ℕ) < c then P e d else ψ (A (P e)) d
  let f : Ambient r n l → Fin R → ℝ := fun u => f₀ u.1
  let fold : (Fin r → ℝ) → Fin r → ℝ := fun e d => if (d : ℕ) < c then |e d| else e d
  have hA : ContDiff ℝ ∞ A := contDiff_pi.2 fun d => by
    by_cases hd : (d : ℕ) < c
    · simp only [A, if_pos hd]
      exact ha.comp (contDiff_apply ℝ ℝ d)
    · simp only [A, if_neg hd]
      exact contDiff_apply ℝ ℝ d
  have hf₀ : ContDiff ℝ ∞ f₀ := contDiff_pi.2 fun d => by
    by_cases hd : (d : ℕ) < c
    · simp only [f₀, if_pos hd]
      exact (contDiff_apply ℝ ℝ d).comp P.contDiff
    · simp only [f₀, if_neg hd]
      exact (contDiff_apply ℝ ℝ d).comp (hψ.comp (hA.comp P.contDiff))
  have hsmall : ∀ (p : Fin R → ℝ) (d : Fin R), A p d ≠ (fun d : Fin R => if (d : ℕ) < c then |p d|
      else p d) d → (d : ℕ) < k ∧ |A p d| < ε ∧
        |(fun d : Fin R => if (d : ℕ) < c then |p d| else p d) d| < ε := by
    intro p d hd
    by_cases hdc : (d : ℕ) < c
    · simp only [A, if_pos hdc] at hd ⊢
      have hlt : |p d| < ε / 2 := not_le.1 fun h0 => hd (habs _ h0)
      exact ⟨hdc.trans_le hc, ((hale _).trans_lt hlt).trans (by linarith), by
        rw [abs_abs]
        linarith⟩
    · simp only [A, if_neg hdc] at hd
      exact absurd rfl hd
  have hPfold : ∀ e, P (fold e) = fun d : Fin R => if (d : ℕ) < c then |P e d| else P e d := by
    intro e
    funext d
    simp only [hP, extendZero, fold]
    split_ifs <;> simp
  have hflip0 : ∀ (p : Fin r) (u : Fin r → ℝ), u p = 0 → flipFst p u = u := fun p u h0 => by
    rw [flipFst_eq_update, h0, neg_zero]
    exact Function.update_eq_self_iff.2 h0.symm
  have hfold_flip : ∀ (p : Fin r) (e : Fin r → ℝ), fold (flipFst p e) = fold e ∨ c ≤ (p : ℕ) := by
    intro p e
    rcases lt_or_ge (p : ℕ) c with hp | hp
    · left
      funext d
      simp only [fold, flipFst_eq_update]
      rcases eq_or_ne d p with rfl | hne
      · simp [hp]
      · simp [hne]
    · exact Or.inr hp
  have hrestr : ∀ e : Fin r → ℝ, (fun d : Fin R => extendZero r e d) = P e := fun e =>
    funext fun d => (hP e d).symm
  -- the inverse on the points of the doubles
  have hpt : ∀ β, ∀ x ∈ (σ β).M, (∀ d, R ≤ d → extendZero r x.1 d = 0) ∧
      ψ' (ψ (P (fold x.1))) = P (fold x.1) := by
    intro β x hx
    refine forall_of_isWallSymmetric (hσ β).2.1
      (P := fun x => (∀ d, R ≤ d → extendZero r x.1 d = 0) ∧
        ψ' (ψ (P (fold x.1))) = P (fold x.1)) (fun x hx hpos => ?_) (fun x _ p hp hPx => ?_) hx
    · obtain ⟨F, -, -, hG⟩ := (hσ β).2.2
      have hz : ((x.toInf, (extendZero r (0 : Fin r → ℝ), (0 : Fin n → ℝ))),
          F ⟨(x, 0), ⟨hx, zero_mem _⟩, hpos⟩) ∈ G β := hG ▸ ⟨⟨(x, 0), ⟨hx, zero_mem _⟩, hpos⟩, rfl⟩
      have h1 : extendZero R (ψ' (ψ (P x.1))) = extendZero r x.1 := by
        have := congrArg Prod.fst (hinv β _ hz)
        simpa only [vectorMap, extendZero_coe, Total.toInf, hrestr] using this
      have hfx : fold x.1 = x.1 := funext fun d => by
        simp only [fold]
        split_ifs with hd
        · exact abs_of_nonneg (hpos d hd)
        · rfl
      rw [hfx]
      refine ⟨fun d hd => ?_, funext fun d => ?_⟩
      · rw [← h1]
        simp [extendZero, hd.not_gt]
      · rw [hP, ← h1]
        simp [extendZero]
    · refine ⟨fun d hd => ?_, ?_⟩
      · have := hPx.1 d hd
        simp only [extendZero, flipFst_eq_update] at this ⊢
        split_ifs with hdr
        · rw [dif_pos hdr] at this
          rcases eq_or_ne (⟨d, hdr⟩ : Fin r) p with rfl | hne
          · simp [this]
          · simp [hne, this]
        · rfl
      · rw [show fold (flipFst p x.1, x.2).1 = fold x.1 from
          (hfold_flip p x.1).resolve_right hp.not_ge]
        exact hPx.2
  -- the inverse on the vertical vectors without components across the walls
  have hvec : ∀ β, ∀ x ∈ (σ β).M, ∀ u ∈ verticalSpace (σ β).M x,
      (∀ d : Fin r, (d : ℕ) < c → u.1 d = 0) → (∀ d, R ≤ d → extendZero r u.1 d = 0) ∧
        fderiv ℝ ψ' (ψ (P (fold x.1))) (fderiv ℝ ψ (P (fold x.1)) (P u.1)) = P u.1 := by
    intro β x hx
    refine forall_of_isWallSymmetric (hσ β).2.1
      (P := fun x => ∀ u ∈ verticalSpace (σ β).M x,
        (∀ d : Fin r, (d : ℕ) < c → u.1 d = 0) → (∀ d, R ≤ d → extendZero r u.1 d = 0) ∧
          fderiv ℝ ψ' (ψ (P (fold x.1))) (fderiv ℝ ψ (P (fold x.1)) (P u.1)) = P u.1)
      (fun x hx hpos u hu hu0 => ?_) (fun x hx p hp hPx u hu hu0 => ?_) hx
    · obtain ⟨F, -, -, hG⟩ := (hσ β).2.2
      have hz : ((x.toInf, (extendZero r u.1, u.2)), F ⟨(x, u), ⟨hx, hu⟩, hpos⟩) ∈ G β :=
        hG ▸ ⟨⟨(x, u), ⟨hx, hu⟩, hpos⟩, rfl⟩
      have h1 : extendZero R (fderiv ℝ ψ' (ψ (P x.1)) (fderiv ℝ ψ (P x.1) (P u.1))) =
          extendZero r u.1 := by
        have := congrArg Prod.snd (hinv β _ hz)
        simpa only [vectorMap, extendZero_coe, Total.toInf, hrestr] using this
      have hfx : fold x.1 = x.1 := funext fun d => by
        simp only [fold]
        split_ifs with hd
        · exact abs_of_nonneg (hpos d hd)
        · rfl
      rw [hfx]
      refine ⟨fun d hd => ?_, funext fun d => ?_⟩
      · rw [← h1]
        simp [extendZero, hd.not_gt]
      · rw [hP, ← h1]
        simp [extendZero]
    · have hu' := flipFst_mem_verticalSpace (σ β) (hσ β).2.1
        (x := (flipFst p x.1, x.2)) (Extend.flipFst_mem (hσ β).2.1 hx hp) hp hu
      rw [hflip0 p u.1 (hu0 p hp)] at hu'
      simp only [flipFst_flipFst] at hu'
      rw [show fold (flipFst p x.1, x.2).1 = fold x.1 from
        (hfold_flip p x.1).resolve_right hp.not_ge]
      exact hPx u hu' hu0
  have hcmp : ∀ e w : Fin r → ℝ, ∀ d : Fin R, k ≤ (d : ℕ) →
      ψ (A (P e)) d = ψ (P (fold e)) d ∧
        fderiv ℝ ψ (A (P e)) (P w) d = fderiv ℝ ψ (P (fold e)) (P w) d := by
    intro e w d hd
    rw [hPfold]
    exact ⟨hcol.const _ _ (hsmall (P e)) d hd,
      hcol.fderiv_const hψd (fun d h0 => hsmall (P e) d (h0.resolve_right (not_not.2 rfl))) hd⟩
  have hnear : ∀ e : Fin r → ℝ, (∀ d : Fin r, (d : ℕ) < c → -(ε / 2) < e d) → f₀ e = ψ (P e) := by
    intro e he
    funext d
    by_cases hdc : (d : ℕ) < c
    · simp only [f₀, if_pos hdc]
      exact (hcol.keep _ _ (hdc.trans_le hc)).symm
    simp only [f₀, if_neg hdc]
    rcases lt_or_ge (d : ℕ) k with hdk | hdk
    · rw [hcol.keep _ _ hdk, hcol.keep _ _ hdk]
      simp only [A, if_neg hdc]
    · refine hcol.const _ _ (fun d' hd' => ?_) d hdk
      by_cases hdc' : (d' : ℕ) < c
      · simp only [A, if_pos hdc'] at hd' ⊢
        have hgt : -(ε / 2) < P e d' := by
          rw [hP]
          simp only [extendZero]
          split_ifs with h0
          · exact he _ hdc'
          · linarith
        have hlt : |P e d'| < ε / 2 := by
          by_contra h0
          rw [not_lt] at h0
          refine hd' ((habs _ h0).trans (abs_of_nonneg ?_))
          by_contra h1
          rw [abs_of_neg (not_le.1 h1)] at h0
          linarith
        exact ⟨hdc'.trans_le hc, ((hale _).trans_lt hlt).trans (by linarith), by linarith⟩
      · simp only [A, if_neg hdc'] at hd'
        exact absurd rfl hd'
  have hdf : ∀ (z e : Ambient r n l), fderiv ℝ f z e = fderiv ℝ f₀ z.1 e.1 := fun z e => by
    have h1 : HasFDerivAt f ((fderiv ℝ f₀ z.1).comp (ContinuousLinearMap.fst ℝ _ _)) z :=
      ((hf₀.differentiable (by simp)) z.1).hasFDerivAt.comp z hasFDerivAt_fst
    rw [h1.fderiv]
    rfl
  have hdf₀ : ∀ (e w : Fin r → ℝ) (d : Fin R), fderiv ℝ f₀ e w d =
      if (d : ℕ) < c then P w d else fderiv ℝ ψ (A (P e)) (fderiv ℝ A (P e) (P w)) d := by
    intro e w d
    have h1 := hasFDerivAt_pi'.1 ((hf₀.differentiable (by simp)) e).hasFDerivAt d
    split_ifs with hd
    · have h2 : (fun e => f₀ e d) = fun e => P e d := funext fun e => if_pos hd
      rw [h2] at h1
      exact congrArg (fun L : (Fin r → ℝ) →L[ℝ] ℝ => L w)
        (h1.unique (hasFDerivAt_pi'.1 P.hasFDerivAt d))
    · have h2 : (fun e => f₀ e d) = fun e => ψ (A (P e)) d := funext fun e => if_neg hd
      rw [h2] at h1
      exact congrArg (fun L : (Fin r → ℝ) →L[ℝ] ℝ => L w)
        (h1.unique (hasFDerivAt_pi'.1 ((hψd _).hasFDerivAt.comp e
          (((hA.differentiable (by simp)) _).hasFDerivAt.comp e P.hasFDerivAt)) d))
  have hdA : ∀ p w : Fin R → ℝ, (∀ d : Fin R, (d : ℕ) < c → w d = 0) → fderiv ℝ A p w = w := by
    intro p w hw
    funext d
    have h1 := hasFDerivAt_pi'.1 ((hA.differentiable (by simp)) p).hasFDerivAt d
    have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin R => ℝ) d).hasFDerivAt
      (x := p)
    by_cases hd : (d : ℕ) < c
    · have h2 : (fun p => A p d) = fun p => a (p d) := funext fun e => if_pos hd
      rw [h2] at h1
      have h3 := ((ha.differentiable (by simp)) (p d)).hasFDerivAt.comp p hproj
      refine (congrArg (fun L : (Fin R → ℝ) →L[ℝ] ℝ => L w) (h1.unique h3)).trans ?_
      show fderiv ℝ a (p d) (w d) = w d
      rw [hw d hd, map_zero]
    · have h2 : (fun p => A p d) = fun p => p d := funext fun e => if_neg hd
      rw [h2] at h1
      exact congrArg (fun L : (Fin R → ℝ) →L[ℝ] ℝ => L w) (h1.unique hproj)
  have hker : ∀ β, ∀ x ∈ (σ β).M, ∀ u ∈ verticalSpace (σ β).M x, moveVec f x u = 0 → u = 0 := by
    intro β x hx u hu h0
    rw [moveVec_apply, hdf] at h0
    have h2 : u.2 = 0 := congrArg Prod.snd h0
    have h1 : fderiv ℝ f₀ x.1 u.1 = 0 := congrArg Prod.fst h0
    have hPu : ∀ d : Fin R, (d : ℕ) < c → P u.1 d = 0 := fun d hd => by
      have := congrFun h1 d
      rwa [hdf₀, if_pos hd] at this
    have hu0 : ∀ d : Fin r, (d : ℕ) < c → u.1 d = 0 := fun d hd => by
      have := hPu ⟨d, hd.trans_le (hc.trans hR)⟩ hd
      rw [hP] at this
      simpa [extendZero] using this
    obtain ⟨hsupp, hinv'⟩ := hvec β x hx u hu hu0
    have hz : fderiv ℝ ψ (P (fold x.1)) (P u.1) = 0 := by
      funext d
      rcases lt_or_ge (d : ℕ) c with hdc | hdc
      · rw [hcol.fderiv_keep hψd _ _ (hdc.trans_le hc)]
        exact hPu d hdc
      have h3 := congrFun h1 d
      rw [hdf₀, if_neg hdc.not_gt, hdA _ _ hPu] at h3
      rcases lt_or_ge (d : ℕ) k with hdk | hdk
      · rw [hcol.fderiv_keep hψd _ _ hdk] at h3 ⊢
        exact h3
      · rw [← (hcmp x.1 u.1 d hdk).2]
        exact h3
    rw [hz, map_zero] at hinv'
    refine Prod.ext (extendZero_injective r (funext fun d => ?_)) h2
    show extendZero r u.1 d = extendZero r (0 : Fin r → ℝ) d
    rw [extendZero_zero_vector]
    rcases lt_or_ge d R with hd | hd
    · have := congrFun hinv'.symm ⟨d, hd⟩
      rw [hP] at this
      exact this
    · exact hsupp d hd
  have hinjf : InjOn (movePoint f) (⋃ β, (σ β).M) := by
    intro x hx x' hx' he
    obtain ⟨β, hβ⟩ := mem_iUnion.1 hx
    obtain ⟨β', hβ'⟩ := mem_iUnion.1 hx'
    have h1 : f₀ x.1 = f₀ x'.1 := congrArg Prod.fst he
    have hlow : ∀ d : Fin R, (d : ℕ) < c → P x.1 d = P x'.1 d := fun d hd => by
      have := congrFun h1 d
      simpa only [f₀, if_pos hd] using this
    have hhigh : ∀ d : Fin R, c ≤ (d : ℕ) → ψ (A (P x.1)) d = ψ (A (P x'.1)) d := fun d hd => by
      have := congrFun h1 d
      simpa only [f₀, if_neg hd.not_gt] using this
    have h2 : ψ (P (fold x.1)) = ψ (P (fold x'.1)) := by
      funext d
      rcases lt_or_ge (d : ℕ) k with hdk | hdk
      · rw [hcol.keep _ _ hdk, hcol.keep _ _ hdk, hPfold, hPfold]
        rcases lt_or_ge (d : ℕ) c with hdc | hdc
        · simp only [if_pos hdc, hlow d hdc]
        · have := hhigh d hdc
          rw [hcol.keep _ _ hdk, hcol.keep _ _ hdk] at this
          simpa only [A, if_neg hdc.not_gt] using this
      · rw [← (hcmp x.1 0 d hdk).1, ← (hcmp x'.1 0 d hdk).1]
        exact hhigh d (hc.trans hdk)
    have h3 : P (fold x.1) = P (fold x'.1) := by
      rw [← (hpt β x hβ).2, ← (hpt β' x' hβ').2, h2]
    refine Prod.ext (extendZero_injective r (funext fun d => ?_)) (congrArg Prod.snd he :)
    rcases lt_or_ge d R with hd | hd
    · rcases lt_or_ge d c with hdc | hdc
      · simpa only [hP] using hlow ⟨d, hd⟩ hdc
      · have := congrFun h3 ⟨d, hd⟩
        rw [hPfold, hPfold] at this
        simpa only [if_neg hdc.not_gt, hP] using this
    · rw [(hpt β x hβ).1 d hd, (hpt β' x' hβ').1 d hd]
  have hd : ∀ β, ∀ x ∈ (σ β).M, InjOn (moveVec f x) (verticalSpace (σ β).M x) := by
    intro β x hx u hu v hv huv
    exact sub_eq_zero.1 (hker β x hx (u - v) (sub_mem hu hv) (by rw [map_sub, huv, sub_self]))
  have hbdd : ∀ β, Bornology.IsBounded (Prod.fst '' (movePoint f '' (σ β).M)) := by
    intro β
    refine ((σ β).isBounded.isCompact_closure.image hf₀.continuous).isBounded.subset ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x.1, subset_closure ⟨x, hx, rfl⟩, rfl⟩
  have hsym : ∀ β, IsWallSymmetric (movePoint f '' (σ β).M) c := by
    rintro β _ ⟨x, hx, rfl⟩ p hp
    have hval : f₀ x.1 p = extendZero r x.1 p := by simp only [f₀, if_pos hp, hP]
    by_cases hpr : (p : ℕ) < r
    · refine ⟨_, Extend.flipFst_mem (hσ β).2.1 hx (p := ⟨p, hpr⟩) hp, Prod.ext ?_ rfl⟩
      have hPf : ∀ d : Fin R,
          P (flipFst ⟨p, hpr⟩ x.1) d = if d = p then -(P x.1 d) else P x.1 d := by
        intro d
        simp only [hP, extendZero, flipFst_eq_update]
        split_ifs with h1 h2 h2
        · subst h2
          simp
        · rw [Function.update_of_ne fun h0 => h2 (Fin.ext (Fin.mk.inj_iff.1 h0))]
        · simp
        · rfl
      have hAf : A (P (flipFst ⟨p, hpr⟩ x.1)) = A (P x.1) := by
        funext d
        simp only [A, hPf]
        rcases eq_or_ne d p with rfl | hne
        · simp [hp, haneg]
        · simp [hne]
      funext d
      show f₀ (flipFst ⟨p, hpr⟩ x.1) d = Function.update (f₀ x.1) p (-(f₀ x.1 p)) d
      rcases eq_or_ne d p with rfl | hne
      · rw [Function.update_self]
        simp only [f₀, if_pos hp, hPf, if_true]
      · rw [Function.update_of_ne hne]
        simp only [f₀, hAf, hPf, if_neg hne]
    · refine ⟨x, hx, Prod.ext ?_ rfl⟩
      have h0 : f₀ x.1 p = 0 := by simp [hval, extendZero, hpr]
      show f₀ x.1 = Function.update (f₀ x.1) p (-(f₀ x.1 p))
      rw [h0, neg_zero]
      exact (Function.update_eq_self_iff.2 h0.symm).symm
  have hpos : ∀ β, ∀ x ∈ (σ β).M, (∀ p : Fin R, (p : ℕ) < c → 0 ≤ f x.toAmbient p) ↔
      ∀ p : Fin r, (p : ℕ) < c → 0 ≤ x.1 p := by
    intro β x hx
    have hval : ∀ p : Fin R, (p : ℕ) < c → f x.toAmbient p = extendZero r x.1 p := fun p hp => by
      show f₀ x.1 p = _
      simp only [f₀, if_pos hp, hP]
    constructor
    · intro h p hp
      have := h ⟨p, hp.trans_le (hc.trans hR)⟩ hp
      rw [hval _ hp] at this
      simpa [extendZero] using this
    · intro h p hp
      rw [hval p hp]
      simp only [extendZero]
      split_ifs with hpr
      · exact h _ hp
      · exact le_rfl
  have key := isBundleStratum_move (f := f) (O := univ) σ hdisj
    (fun β => ⟨(hσ β).1, (hσ β).2.2⟩) isOpen_univ (fun _ _ _ => mem_univ _)
    (hf₀.comp contDiff_fst).contDiffOn hinjf hd hbdd hsym hpos
  refine (congrArg (IsBundleStratum c I) (funext fun β => image_congr fun z hz => ?_)).mp key
  obtain ⟨F, -, -, hG⟩ := (hσ β).2.2
  rw [hG] at hz
  obtain ⟨q, rfl⟩ := hz
  have hq : ∀ d : Fin r, (d : ℕ) < c → -(ε / 2) < q.1.1.1 d := fun d hd => by
    have := q.2.2 d hd
    linarith
  have h1 : f₀ q.1.1.1 = ψ (P q.1.1.1) := hnear _ hq
  have h2 : fderiv ℝ f₀ q.1.1.1 q.1.2.1 = fderiv ℝ ψ (P q.1.1.1) (P q.1.2.1) := by
    have hopen : ∀ᶠ e in 𝓝 q.1.1.1, ∀ d : Fin r, (d : ℕ) < c → -(ε / 2) < e d := by
      refine eventually_all.2 fun d => ?_
      by_cases hd : (d : ℕ) < c
      · filter_upwards [(continuous_apply d).continuousAt.eventually (lt_mem_nhds (hq d hd))]
          with e he _ using he
      · exact Eventually.of_forall fun _ h0 => absurd h0 hd
    have hev : f₀ =ᶠ[𝓝 q.1.1.1] ψ ∘ P := hopen.mono fun e he => hnear e he
    rw [hev.fderiv_eq, ((hψd _).hasFDerivAt.comp q.1.1.1 P.hasFDerivAt).fderiv]
    rfl
  rw [moveGraph_apply]
  refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)) rfl
  · show extendZero R (f₀ q.1.1.1) = extendZero R (ψ fun d : Fin R => extendZero r q.1.1.1 d)
    rw [h1, hrestr]
  · show extendZero R (fderiv ℝ f q.1.1.toAmbient (q.1.2.1, q.1.2.2, 0)) =
      extendZero R (fderiv ℝ ψ (fun d : Fin R => extendZero r q.1.1.1 d)
        fun d : Fin R => extendZero r q.1.2.1 d)
    rw [hdf, hrestr, hrestr]
    exact congrArg (extendZero R) h2

end FurtherNotions.LinkBundle
