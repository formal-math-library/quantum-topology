/-
The involutive correction terms differ from the correction term by even integers.
-/
import Canon.Lemmas.HeegaardFloer.Involutive.Levels
import Canon.Lemmas.HeegaardFloer.Involutive.LocalMap
import Canon.Lemmas.HeegaardFloer.TowerKernel

/-!
# The parity of the correction terms

The variable `U` has degree `-2`.  If the homology localises at `U` to one tower, the homogeneous
classes that no power of `U` kills therefore have degrees of one parity, and the three correction
terms of a homotopy involution agree modulo two.

## Main results

* `HeegaardFloer.InvolutiveCone.even_sub_of_smul_eq_smul`: the degrees of two homogeneous classes
  with a common multiple differ by an even number.
* `HeegaardFloer.InvolutiveCone.exists_correctionTerms_sub_eq`,
  `HeegaardFloer.InvolutiveCone.exists_levelTerms_sub_eq`: the congruences.
-/

open Polynomial
open scoped LaurentPolynomial

namespace HeegaardFloer.InvolutiveCone

open Involutive PolynomialHomology
open KnotFloer (IsHomogeneous)

variable {B : Type*} {U δ ι : Module.End (ZMod 2) (B →₀ ZMod 2)} {gr : B → ℤ}

/-- A homogeneous map carries the part with degrees in a set to the part with shifted degrees. -/
theorem map_filter {f : Module.End (ZMod 2) (B →₀ ZMod 2)} {d : ℤ} (hf : IsHomogeneous gr gr d f)
    (p : ℤ → Prop) [DecidablePred p] (v : B →₀ ZMod 2) :
    f (v.filter fun b => p (gr b)) = (f v).filter fun b => p (gr b - d) := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp [Finsupp.filter_zero]
  | add a b ha hb => simp only [Finsupp.filter_add, map_add, ha, hb]
  | single b r =>
    rw [show Finsupp.single b r = r • Finsupp.single b (1 : ZMod 2) by simp, Finsupp.filter_smul,
      map_smul, map_smul, Finsupp.filter_smul]
    congr 1
    by_cases hb : p (gr b)
    · rw [Finsupp.filter_single_of_pos (fun b => p (gr b)) hb, (Finsupp.filter_eq_self_iff _ _).2]
      intro q hq
      rwa [hf b q (Finsupp.mem_support_iff.2 hq), add_sub_cancel_right]
    · rw [Finsupp.filter_single_of_neg (fun b => p (gr b)) hb, map_zero, eq_comm,
        Finsupp.filter_eq_zero_iff]
      intro q hq
      by_contra hne
      rw [hf b q (Finsupp.mem_support_iff.2 hne), add_sub_cancel_right] at hq
      exact hb hq

/-- Polynomials in `U` keep the parity of the degree. -/
theorem aeval_mem_supported (hU : IsHomogeneous gr gr (-2) U) {k : ℤ} {v : B →₀ ZMod 2}
    (hv : v ∈ Finsupp.supported (ZMod 2) (ZMod 2) {b | gr b = k}) (P : (ZMod 2)[X]) :
    aeval U P v ∈ Finsupp.supported (ZMod 2) (ZMod 2) {b | Even (gr b - k)} := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | monomial n r =>
    rw [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply]
    refine Submodule.smul_mem _ _ (Finsupp.supported_mono (fun b hb => ?_)
      (pow_mem_supported hU hv n))
    rw [Set.mem_ofPred_eq, hb]
    exact ⟨-n, by ring⟩

/-- **Homogeneous classes with a common multiple have degrees of one parity.** -/
theorem even_sub_of_smul_eq_smul (hδ : Commute U δ) (hd : IsHomogeneous gr gr (-1) δ)
    (hU : IsHomogeneous gr gr (-2) U) {k l : ℤ} {v w : polynomialHomology U δ}
    (hv : v ∈ homologyPiece U δ gr k) (hw : w ∈ homologyPiece U δ gr l) {P Q : (ZMod 2)[X]}
    (h : Q • v = P • w) (hne : Q • v ≠ 0) : Even (k - l) := by
  obtain ⟨x, hx, hxs, rfl⟩ := exists_of_mem_piece hδ hv
  obtain ⟨y, hy, hys, rfl⟩ := exists_of_mem_piece hδ hw
  have hcyc : ∀ (R : (ZMod 2)[X]) (u : B →₀ ZMod 2), δ u = 0 → δ (aeval U R u) = 0 :=
    fun R u hu => by
      rw [← Module.End.mul_apply, ← (aeval_commute hδ R).eq, Module.End.mul_apply, hu, map_zero]
  have hsmul : ∀ (R : (ZMod 2)[X]) (u : B →₀ ZMod 2) (hu : δ u = 0),
      R • cycleClass hδ u hu = cycleClass hδ (aeval U R u) (hcyc R u hu) := fun R u hu =>
    congrArg Submodule.Quotient.mk (Subtype.ext (Module.AEval.of_aeval_smul U R u).symm)
  by_contra hodd
  rw [hsmul] at hne
  rw [hsmul, hsmul, ← sub_eq_zero] at h
  have h' : cycleClass hδ (aeval U Q x - aeval U P y)
      (by rw [map_sub, hcyc Q x hx, hcyc P y hy, sub_zero]) = 0 := h
  obtain ⟨z, hz⟩ := (cycleClass_eq_zero hδ).1 h'
  refine hne ((cycleClass_eq_zero hδ).2 ⟨z.filter fun b => Even (gr b - (k + 1)), ?_⟩)
  rw [map_filter hd (fun a => Even (a - (k + 1))), hz]
  ext b
  have hQ := (Finsupp.mem_supported' _ _).1 (aeval_mem_supported hU hxs Q) b
  have hP := (Finsupp.mem_supported' _ _).1 (aeval_mem_supported hU hys P) b
  simp only [Set.mem_ofPred_eq] at hQ hP
  rw [Finsupp.filter_apply, show gr b - -1 - (k + 1) = gr b - k by ring]
  split_ifs with hb
  · rw [Finsupp.sub_apply, hP fun hl => hodd ?_, sub_zero]
    simpa using hl.sub hb
  · exact (hQ hb).symm

/-- Two classes of a module that localises to one tower have a common multiple, if the second one
survives the localisation. -/
theorem exists_smul_eq_smul {A : Type*} [AddCommGroup A] [Module (ZMod 2)[X] A]
    (e : LocalizedModule (Submonoid.powers (X : (ZMod 2)[X])) A ≃ₗ[(ZMod 2)[X]] (ZMod 2)[T;T⁻¹])
    (a : A) {b : A}
    (hb : LocalizedModule.mkLinearMap (Submonoid.powers (X : (ZMod 2)[X])) A b ≠ 0) :
    ∃ P Q : (ZMod 2)[X], Q ≠ 0 ∧ Q • a = P • b := by
  obtain ⟨Q, P, hQ, h⟩ := FloerAnalysis.GradedTower.exists_smul_eq_smul e
    (x := LocalizedModule.mkLinearMap (Submonoid.powers (X : (ZMod 2)[X])) A a) hb
  obtain ⟨n, hn⟩ := (mk_eq_zero_iff (Q • a - P • b)).1 (by
    rw [map_sub, map_smul, map_smul, h, sub_self])
  refine ⟨X ^ n * P, X ^ n * Q, mul_ne_zero (pow_ne_zero _ X_ne_zero) hQ, ?_⟩
  rwa [smul_sub, sub_eq_zero, smul_smul, smul_smul] at hn

/-- **The three correction terms agree modulo two.**  The homology of the complex localises at `U`
to one tower, and `ι` is a homotopy involution. -/
theorem exists_correctionTerms_sub_eq (hδ : Commute U δ) (hd : IsHomogeneous gr gr (-1) δ)
    (hU : IsHomogeneous gr gr (-2) U)
    (he : Nonempty (LocalizedModule (Submonoid.powers (X : (ZMod 2)[X])) (polynomialHomology U δ)
      ≃ₗ[Localization (Submonoid.powers (X : (ZMod 2)[X]))]
        Localization (Submonoid.powers (X : (ZMod 2)[X]))))
    (hi : IsHomotopyInvolution U δ gr ι) {c dl d du : ℚ}
    (hdl : IsLowerCorrectionTerm U δ gr ι c dl) (h : IsCorrectionTerm U δ gr c d)
    (hdu : IsUpperCorrectionTerm U δ gr ι c du) :
    ∃ a b : ℤ, d - dl = 2 * a ∧ du - d = 2 * b := by
  obtain ⟨e⟩ := he
  have e' := (e.restrictScalars (ZMod 2)[X]).trans (IsLocalization.algEquiv
    (Submonoid.powers (X : (ZMod 2)[X])) _ (ZMod 2)[T;T⁻¹]).toLinearEquiv
  obtain ⟨⟨hιU, hιδ, hι₀⟩, H, -, -, hH⟩ := hi
  have hUι : Commute U ι := (hιU : Commute ι U).symm
  have hC := Cone.commute hδ hUι
  obtain ⟨T, i, p, h₁, h₂, h₃, hq, hT, hi', hp⟩ := exists_sequence hδ hUι hιδ
  have hTT := map_map_eq_self hδ hH hT
  obtain ⟨m, a, ha, hne, rfl⟩ := h.1
  have hmk : LocalizedModule.mkLinearMap (Submonoid.powers (X : (ZMod 2)[X]))
      (polynomialHomology U δ) a ≠ 0 := fun h0 => by
    obtain ⟨n, hn⟩ := (mk_eq_zero_iff _).1 h0
    exact hne n hn
  obtain ⟨k, v, hv, hvL, rfl⟩ := hdl.1
  obtain ⟨l, w, hw, hwL, hwQ, rfl⟩ := hdu.1
  have hlow : Even (k - m) := by
    have hpv : p v ∈ homologyPiece U δ gr k := by
      obtain ⟨z, hz, hs, rfl⟩ := exists_of_mem_piece hC hv
      obtain ⟨x, y, rfl⟩ := Cone.exists_eq_add z
      obtain ⟨hx, ep⟩ := hp x y hz
      rw [ep]
      exact cycleClass_mem_piece hδ (fst_mem_supported hs)
    rw [qLocalized, hq] at hvL
    have hpv0 := mt (mem_qRange_iff hTT h₂ h₃ e v).2 hvL
    obtain ⟨P, Q, hQ, hPQ⟩ := exists_smul_eq_smul e' (p v) hmk
    exact even_sub_of_smul_eq_smul hδ hd hU hpv ha hPQ fun h0 =>
      FloerAnalysis.GradedTower.smul_ne_zero_of_equiv e' hQ hpv0 (by rw [← map_smul, h0, map_zero])
  have hupp : Even (l - (m - 1)) := by
    have hia : i a ∈ homologyPiece (coneU U) (differential δ ι) (grading gr) (m - 1) := by
      obtain ⟨x, hx, hxs, rfl⟩ := exists_of_mem_piece hδ ha
      obtain ⟨hv', ei⟩ := hi' x hx
      rw [ei]
      refine cycleClass_mem_piece hC ?_
      have := pair_mem_supported (gr := gr) (k := m - 1) (x := 0) (zero_mem _)
        (show x ∈ Finsupp.supported (ZMod 2) (ZMod 2) {b | gr b = m - 1 + 1} by
          rwa [sub_add_cancel])
      simpa using this
    obtain ⟨n, u, hu⟩ := (Cone.mem_qLocalized w).1 hwQ
    rw [hq, LinearMap.comp_apply] at hu
    obtain ⟨P, Q, hQ, hPQ⟩ := exists_smul_eq_smul e' (p u) hmk
    have hdU : IsHomogeneous (grading gr) (grading gr) (-2) (coneU U) := by
      convert LocalMap.isHomogeneous_coneMap hU (K := 0) (by simp [IsHomogeneous]) using 1
      refine LinearMap.ext fun z => ?_
      obtain ⟨x, y, rfl⟩ := Cone.exists_eq_add z
      rw [map_add, Cone.coneU_inclFirst, coneU_inclSecond, LocalMap.coneMap_apply,
        LinearMap.zero_apply, add_zero]
    have hdd : IsHomogeneous (grading gr) (grading gr) (-1) (differential δ ι) := by
      convert LocalMap.isHomogeneous_coneMap hd (K := LinearMap.id + ι) ?_ using 1
      · refine LinearMap.ext fun z => ?_
        obtain ⟨x, y, rfl⟩ := Cone.exists_eq_add z
        rw [Cone.differential_apply, LocalMap.coneMap_apply, LinearMap.add_apply,
          LinearMap.id_apply, add_comm (δ y)]
      · classical
        intro b q hq
        rcases Finset.mem_union.1 (Finsupp.support_add hq) with h | h
        · rw [LinearMap.id_apply] at h
          rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h)]
          simp
        · simpa using hι₀ b q h
    refine even_sub_of_smul_eq_smul hC hdd hdU hw hia (P := P) (Q := Q * X ^ n) ?_ fun h0 => ?_
    · rw [mul_smul, hu, ← map_smul, hPQ, map_smul]
    · have hpu : LocalizedModule.mkLinearMap (Submonoid.powers (X : (ZMod 2)[X]))
          (polynomialHomology U δ) (p u) ≠ 0 := fun h1 => hwL ?_
      · refine FloerAnalysis.GradedTower.smul_ne_zero_of_equiv e' hQ hpu ?_
        rw [← map_smul, ← mk_map_eq_zero_iff hTT h₁ e, map_smul, ← hu, smul_smul, h0, map_zero]
      · obtain ⟨j, hj⟩ := (mk_eq_zero_iff _).1 h1
        refine (Cone.toLocalized_eq_zero w).2 ⟨j + n, ?_⟩
        rw [pow_add, mul_smul, hu, ← map_smul, hj, map_zero]
  obtain ⟨r, hr⟩ := hlow
  obtain ⟨s, hs⟩ := hupp
  refine ⟨-r, s, ?_, ?_⟩
  · have : (k : ℚ) - m = r + r := by exact_mod_cast hr
    push_cast
    linarith
  · have : (l : ℚ) - (m - 1) = s + s := by exact_mod_cast hs
    linarith

/-- **The three correction terms of a minus complex agree modulo two**, if the counts have a
relative grading and `HF^∞` is one tower. -/
theorem exists_levelTerms_sub_eq {G : Type*} [Finite G] {c : G → G → ℤ → ZMod 2}
    (hsq : levelDifferential c Flavour.infinity.levels ∘ₗ
      levelDifferential c Flavour.infinity.levels = 0)
    {M : G → ℤ} (H : FloerAnalysis.GradedTower.IsGradedBy c M)
    (he : Nonempty (levelHomology c Flavour.infinity.levels ≃ₗ[(ZMod 2)[X]]
      Localization (Submonoid.powers (X : (ZMod 2)[X]))))
    {ι : Module.End (ZMod 2) (G × Flavour.minus.levels →₀ ZMod 2)}
    (hι : IsHomotopyInvolution (lowerLevel (ZMod 2) G Flavour.minus.levels)
      (levelDifferential c Flavour.minus.levels) (levelResidue 0 M) ι) {a dl d du : ℚ}
    (hdl : IsLowerCorrectionTerm (lowerLevel (ZMod 2) G Flavour.minus.levels)
      (levelDifferential c Flavour.minus.levels) (levelResidue 0 M) ι a dl)
    (h : IsCorrectionTerm (lowerLevel (ZMod 2) G Flavour.minus.levels)
      (levelDifferential c Flavour.minus.levels) (levelResidue 0 M) a d)
    (hdu : IsUpperCorrectionTerm (lowerLevel (ZMod 2) G Flavour.minus.levels)
      (levelDifferential c Flavour.minus.levels) (levelResidue 0 M) ι a du) :
    ∃ r s : ℤ, d - dl = 2 * r ∧ du - d = 2 * s := by
  have hd : IsHomogeneous (levelDegree (L := Flavour.minus.levels) M) (levelDegree M) (-1)
      (levelDifferential c Flavour.minus.levels) := fun p q hq => by
    have := H.lowersByOne Flavour.minus.levels p q (Finsupp.mem_support_iff.1 hq)
    omega
  obtain ⟨e₁⟩ := localized_minus_equiv H.finite H.eq_zero_of_neg hsq
  obtain ⟨e₂⟩ := he
  rw [levelResidue_zero] at hι hdl h hdu
  exact exists_correctionTerms_sub_eq (H.commute Flavour.minus) hd (isHomogeneous_U M)
    ⟨(e₁.trans e₂).extendScalarsOfIsLocalization (Submonoid.powers (X : (ZMod 2)[X]))
      (Localization (Submonoid.powers (X : (ZMod 2)[X])))⟩ hι hdl h hdu

end HeegaardFloer.InvolutiveCone
