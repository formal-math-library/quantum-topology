/-
The involutive correction terms from the minus and from the plus flavour.
-/
import Canon.Lemmas.HeegaardFloer.Involutive.GradedTerms
import Canon.Lemmas.HeegaardFloer.Involutive.LevelTriangle
import Canon.Lemmas.HeegaardFloer.TowerKernel

/-!
# The involutive correction terms from the plus flavour

Hendricks and Manolescu read the involutive correction terms of a rational homology sphere in the
plus flavour: the lower one from the least degree of a class of the involutive homology `HFI⁺` that
lies in the image of `U ^ n` but not in that of `U ^ n Q` for all large `n`, the upper one from the
least degree of a class other than zero in the image of `U ^ n Q` for all large `n`.  The library
reads them from the tops of the corresponding towers in the minus flavour.  Both give the same
numbers, for every complex given by counts on finitely many generators whose `HF^∞` is one tower.

## Main results

* `HeegaardFloer.InvolutiveCone.isLowerCorrectionTerm_iff_plus`: **the lower term is one less than
  the least degree of a class of the first tower of `HFI⁺`**.
* `HeegaardFloer.InvolutiveCone.isUpperCorrectionTerm_iff_plus`: **the upper term is the least
  degree of a class of the second tower of `HFI⁺`**.
-/

open scoped Polynomial LaurentPolynomial
open Polynomial Filter

namespace HeegaardFloer.InvolutiveCone

open Involutive PolynomialHomology FloerAnalysis.PolynomialHomology LocalMap
open KnotFloer (IsHomogeneous)
open FloerAnalysis.GradedTower (smul_ne_zero_of_equiv exists_smul_eq_smul exists_monomial_smul_eq)

/-- Modules over the polynomials over the field with two elements have characteristic two. -/
theorem add_self_eq_zero {N : Type*} [AddCommGroup N] [Module (ZMod 2)[X] N] (a : N) :
    a + a = 0 := by
  rw [← two_smul (ZMod 2)[X] a, show (2 : (ZMod 2)[X]) = 0 from CharTwo.two_eq_zero, zero_smul]

/-- One tower over the field with two elements has no involution but the identity. -/
theorem apply_eq_self_of_tower {N : Type*} [AddCommGroup N] [Module (ZMod 2)[X] N]
    (e : N ≃ₗ[(ZMod 2)[X]] (ZMod 2)[T;T⁻¹]) {T : N →ₗ[(ZMod 2)[X]] N} (hT : ∀ a, T (T a) = a)
    (a : N) : T a = a := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact map_zero T
  obtain ⟨P, Q, hP, h⟩ := exists_smul_eq_smul e (x := T a) ha
  have h' : P • a = Q • T a := by simpa [hT] using congrArg T h
  by_contra hne
  have hne' : T a - a ≠ 0 := sub_ne_zero.2 hne
  refine smul_ne_zero_of_equiv e (P := P + Q) (fun h0 => ?_) hne' ?_
  · rw [CharTwo.add_eq_zero] at h0
    subst h0
    exact smul_ne_zero_of_equiv e hP hne' (by rw [smul_sub, h, sub_self])
  · rw [add_smul, smul_sub, smul_sub, h, h']
    abel

variable {B : Type*} {U δ ι : Module.End (ZMod 2) (B →₀ ZMod 2)} {gr : B → ℤ}

/-- Multiplication by `Q` lowers the degree by one. -/
theorem qMap_mem_piece (h : Commute U δ) (hι : Commute U ι) {k : ℤ} {v : homology U δ ι}
    (hv : v ∈ homologyPiece (coneU U) (differential δ ι) (grading gr) k) :
    qMap U δ ι v ∈ homologyPiece (coneU U) (differential δ ι) (grading gr) (k - 1) := by
  have hC := Cone.commute h hι
  obtain ⟨z, hz, hs, rfl⟩ := exists_of_mem_piece hC hv
  obtain ⟨x, y, rfl⟩ := Cone.exists_eq_add z
  rw [Cone.qMap_cycleClass]
  refine cycleClass_mem_piece hC ?_
  rw [map_add, coneQ_apply_inclFirst, coneQ_apply_inclSecond, add_zero]
  simpa using pair_mem_supported (gr := gr) (k := k - 1) (x := 0) (zero_mem _)
    (by simpa using fst_mem_supported hs)

/-- The involutive homology of a complex whose homology is one tower. -/
theorem exists_tower (h : Commute U δ) (hι : Commute U ι) (hc : Commute ι δ)
    (hA : DirectSum.IsInternal (homologyPiece U δ gr))
    (hm : ∀ (r : ZMod 2) (i : ℕ) {k : ℤ} {x : polynomialHomology U δ}, x ∈ homologyPiece U δ gr k →
      (C r * X ^ i : (ZMod 2)[X]) • x ∈ homologyPiece U δ gr (k - 2 * i))
    {H : Module.End (ZMod 2) (B →₀ ZMod 2)} (hH : ι * ι + 1 = δ * H + H * δ)
    (e : polynomialHomology U δ ≃ₗ[(ZMod 2)[X]] (ZMod 2)[T;T⁻¹]) :
    Function.Exact (qMap U δ ι) (qMap U δ ι) ∧
      (∀ k, ∀ b ∈ homologyPiece (coneU U) (differential δ ι) (grading gr) k,
        ∀ b' ∈ homologyPiece (coneU U) (differential δ ι) (grading gr) k,
        qMap U δ ι b ≠ 0 → qMap U δ ι b' ≠ 0 → qMap U δ ι b = qMap U δ ι b') ∧
      ∀ k l, ∀ b ∈ homologyPiece (coneU U) (differential δ ι) (grading gr) k,
        ∀ b' ∈ homologyPiece (coneU U) (differential δ ι) (grading gr) l,
        qMap U δ ι b ≠ 0 → qMap U δ ι b' ≠ 0 → 2 ∣ l - k := by
  obtain ⟨T, t, s, h₁, h₂, h₃, hq, hT, -, hs⟩ := exists_sequence h hι hc
  have hT' : ∀ a, T a = a := apply_eq_self_of_tower e (map_map_eq_self h hH hT)
  have h0 : ∀ a, (LinearMap.id + T :) a = 0 := fun a => by
    rw [LinearMap.add_apply, LinearMap.id_apply, hT', add_self_eq_zero]
  have hti : ∀ a, t a = 0 → a = 0 := fun a ha => by
    obtain ⟨b, rfl⟩ := (h₁ a).1 ha
    exact h0 b
  have hss : Function.Surjective s := fun a => (h₃ a).1 (h0 a)
  have hsp : ∀ {k : ℤ} {v : homology U δ ι},
      v ∈ homologyPiece (coneU U) (differential δ ι) (grading gr) k →
      s v ∈ homologyPiece U δ gr k := fun {k v} hv => by
    obtain ⟨z, hz, hs', rfl⟩ := exists_of_mem_piece (Cone.commute h hι) hv
    obtain ⟨x, y, rfl⟩ := Cone.exists_eq_add z
    obtain ⟨hx, ep⟩ := hs x y hz
    rw [ep]
    exact cycleClass_mem_piece h (fst_mem_supported hs')
  have hq' : ∀ b, qMap U δ ι b = t (s b) := fun b => by rw [hq]; rfl
  have key : ∀ {k l : ℤ} {b b' : homology U δ ι},
      b ∈ homologyPiece (coneU U) (differential δ ι) (grading gr) k →
      b' ∈ homologyPiece (coneU U) (differential δ ι) (grading gr) l →
      qMap U δ ι b ≠ 0 → qMap U δ ι b' ≠ 0 → k ≤ l →
      ∃ n : ℕ, k = l - 2 * n ∧ (X ^ n : (ZMod 2)[X]) • s b' = s b := fun hb hb' h1 h2 hkl => by
    rw [hq'] at h1 h2
    obtain ⟨n, r, r', hr', hn, hr⟩ := exists_monomial_smul_eq e hA hm (hsp hb) (hsp hb')
      (fun h => h1 (by rw [h, map_zero])) (fun h => h2 (by rw [h, map_zero])) hkl
    have h2' : ∀ r : ZMod 2, r ≠ 0 → r = 1 := by decide
    have hr1 : r ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_mul, zero_smul, h2' r' hr', map_one, one_smul] at hr
      exact h1 (by rw [← hr, map_zero])
    rw [h2' r hr1, h2' r' hr', map_one, one_mul, one_smul] at hr
    exact ⟨n, hn, hr⟩
  refine ⟨fun b => ⟨fun hb => ?_, ?_⟩, fun k b hb b' hb' h1 h2 => ?_,
    fun k l b hb b' hb' h1 h2 => ?_⟩
  · rw [hq'] at hb
    obtain ⟨a, rfl⟩ := (h₂ b).1 (hti _ hb)
    obtain ⟨b', rfl⟩ := hss a
    exact ⟨b', hq' b'⟩
  · rintro ⟨b', rfl⟩
    rw [hq', hq', h₂.apply_apply_eq_zero, map_zero]
  · obtain ⟨n, hn, h⟩ := key hb hb' h1 h2 le_rfl
    obtain rfl : n = 0 := by omega
    rw [hq', hq', ← h, pow_zero, one_smul]
  · rcases le_total k l with hkl | hkl
    · obtain ⟨n, hn, -⟩ := key hb hb' h1 h2 hkl
      omega
    · obtain ⟨n, hn, -⟩ := key hb' hb h2 h1 hkl
      omega

/-- The differential of the cone lowers degrees by one. -/
theorem lowersByOne_differential (hδ : IsHomogeneous gr gr (-1) δ) (hι : IsHomogeneous gr gr 0 ι) :
    LowersByOne (differential δ ι) (grading gr) := by
  intro p p' hne
  suffices h : differential δ ι (Finsupp.single p 1) ∈
      Finsupp.supported (ZMod 2) (ZMod 2) {b | grading gr b = grading gr p - 1} from
    h (Finsupp.mem_support_iff.2 hne)
  have hs : ∀ b : B, Finsupp.single b (1 : ZMod 2) ∈
      Finsupp.supported (ZMod 2) (ZMod 2) {x | gr x = gr b} := fun b =>
    Finsupp.single_mem_supported _ _ rfl
  rcases p with b | b
  · rw [show Finsupp.single (Sum.inl b) (1 : ZMod 2) = inclFirst B (Finsupp.single b 1) by
      simp [inclFirst], Cone.differential_inclFirst]
    refine pair_mem_supported (Cone.map_mem_supported hδ (hs b)) ?_
    have := add_mem (hs b) (by simpa using Cone.map_mem_supported hι (hs b))
    simpa [grading] using this
  · rw [show Finsupp.single (Sum.inr b) (1 : ZMod 2) = inclSecond B (Finsupp.single b 1) by
      simp [inclSecond], differential_inclSecond]
    have := pair_mem_supported (gr := gr) (k := gr b - 1 - 1) (x := 0) (zero_mem _)
      (by rw [sub_add_cancel]; exact Cone.map_mem_supported hδ (hs b))
    simpa [grading] using this

/-- The variable lowers the degree of an involutive class by two. -/
theorem X_smul_mem_piece_cone (h : Commute U δ) (hι : Commute U ι) (hU : IsHomogeneous gr gr (-2) U)
    {k : ℤ} {v : homology U δ ι}
    (hv : v ∈ homologyPiece (coneU U) (differential δ ι) (grading gr) k) :
    (X : (ZMod 2)[X]) • v ∈ homologyPiece (coneU U) (differential δ ι) (grading gr) (k - 2) := by
  have hC := Cone.commute h hι
  obtain ⟨z, hz, hs, rfl⟩ := exists_of_mem_piece hC hv
  rw [X_smul_cycleClass hC]
  refine cycleClass_mem_piece hC ?_
  have := Cone.map_mem_supported (isHomogeneous_coneMap hU (K := 0)
    fun _ _ h => absurd h (by simp)) hs
  obtain ⟨x, y, rfl⟩ := Cone.exists_eq_add z
  rwa [coneMap_apply, LinearMap.zero_apply, add_zero, ← coneU_pair] at this

open FloerAnalysis FloerAnalysis.FlavourLevels FloerAnalysis.GradedTower
open FurtherProofs.FloerNaturality

section Levels

variable {G : Type*} [Finite G] {c : G → G → ℤ → ZMod 2} {M : G → ℤ}

/-- A map of minus complexes of degree zero gives maps of degree zero in every flavour. -/
theorem isHomogeneous_inFlavour {ι : Module.End (ZMod 2) (G × Flavour.minus.levels →₀ ZMod 2)}
    (hι : IsHomogeneous (levelDegree M) (levelDegree M) 0 ι) (f : Flavour) :
    IsHomogeneous (levelDegree M) (levelDegree M) 0 (inFlavour f ι) :=
  isHomogeneous_levelMap ((hasFiniteSupport_topCoefficient ι).isSummable _) fun x y n hn => by
    unfold topCoefficient at hn
    split_ifs at hn with h
    · have := hι _ _ (Finsupp.mem_support_iff.2 hn)
      simp only [levelDegree, topLevel] at this
      omega
    · exact absurd rfl hn

/-- Both involutive correction terms from the plus flavour, with integral degrees. -/
private theorem isCorrectionTerm_iff_plus (H : IsGradedBy c M)
    (hsq : ∀ v, levelDifferential c Flavour.infinity.levels
      (levelDifferential c Flavour.infinity.levels v) = 0)
    (e : levelHomology c Flavour.infinity.levels ≃ₗ[(ZMod 2)[X]] (ZMod 2)[T;T⁻¹])
    {ι : Module.End (ZMod 2) (G × Flavour.minus.levels →₀ ZMod 2)}
    (hι : IsHomotopyInvolution (lowerLevel (ZMod 2) G Flavour.minus.levels)
      (levelDifferential c Flavour.minus.levels) (levelDegree M) ι) (a d : ℚ) :
    (IsLowerCorrectionTerm (lowerLevel (ZMod 2) G Flavour.minus.levels)
        (levelDifferential c Flavour.minus.levels) (levelDegree M) ι (a + 2) d ↔
      IsLeast {q : ℚ | ∃ (k : ℤ) (v : homology (lowerLevel (ZMod 2) G Flavour.plus.levels)
          (levelDifferential c Flavour.plus.levels) (inFlavour Flavour.plus ι)),
        v ∈ homologyPiece (coneU (lowerLevel (ZMod 2) G Flavour.plus.levels)) (differential
          (levelDifferential c Flavour.plus.levels) (inFlavour Flavour.plus ι))
          (grading (levelDegree M)) k ∧
        (∀ᶠ n : ℕ in atTop, (∃ w, v = (X ^ n : (ZMod 2)[X]) • w) ∧
          ¬ ∃ w, v = (X ^ n : (ZMod 2)[X]) • qMap _ _ _ w) ∧ q = k + (a + 1)} (d + 1)) ∧
    (IsUpperCorrectionTerm (lowerLevel (ZMod 2) G Flavour.minus.levels)
        (levelDifferential c Flavour.minus.levels) (levelDegree M) ι (a + 2) d ↔
      IsLeast {q : ℚ | ∃ (k : ℤ) (v : homology (lowerLevel (ZMod 2) G Flavour.plus.levels)
          (levelDifferential c Flavour.plus.levels) (inFlavour Flavour.plus ι)),
        v ∈ homologyPiece (coneU (lowerLevel (ZMod 2) G Flavour.plus.levels)) (differential
          (levelDifferential c Flavour.plus.levels) (inFlavour Flavour.plus ι))
          (grading (levelDegree M)) k ∧
        (v ≠ 0 ∧ ∀ᶠ n : ℕ in atTop, ∃ w, v = (X ^ n : (ZMod 2)[X]) • qMap _ _ _ w) ∧
          q = k + (a + 1)} d) := by
  obtain ⟨⟨hιU, hιδ, hι0⟩, h, hhU, -, hh⟩ := hι
  have hc : HasFiniteSupport c := ⟨H.eq_zero_of_neg, H.finite⟩
  have hιh := isHomogeneous_inFlavour hι0
  have hδh : ∀ f : Flavour, IsHomogeneous (levelDegree M) (levelDegree M) (-1)
      (levelDifferential c f.levels) := fun f p q hq => by
    have := H.lowersByOne f.levels p q (Finsupp.mem_support_iff.1 hq)
    omega
  have hιc := fun f : Flavour => isEquivariantChainMap_inFlavour (f := f) hc hc ⟨hιU, hιδ⟩
  have hUι : ∀ f : Flavour, Commute (lowerLevel (ZMod 2) G f.levels) (inFlavour f ι) :=
    fun f => (hιc f).1.symm
  have hUι' : Commute (lowerLevel (ZMod 2) G Flavour.minus.levels) ι := hιU.symm
  -- the involution on `∞`
  obtain ⟨-, -, h', -, hh'⟩ := areEquivariantlyHomotopic_inFlavour (f := Flavour.infinity) hc hc
    (φ := ι ∘ₗ ι) (ψ := LinearMap.id) ⟨⟨(hUι'.mul_right hUι').eq.symm,
      ((show Commute ι _ from hιδ).mul_left hιδ).eq⟩, ⟨rfl, rfl⟩, h, hhU,
        (ZModModule.sub_eq_add (ι ∘ₗ ι) LinearMap.id).trans hh⟩
  rw [inFlavour_comp hιU hιU, inFlavour_id] at hh'
  replace hh' := (ZModModule.sub_eq_add (inFlavour Flavour.infinity ι ∘ₗ inFlavour _ ι)
    LinearMap.id).symm.trans hh'
  obtain ⟨hqq, hone, hpar⟩ := exists_tower (H.commute Flavour.infinity) (hUι _) (hιc _).2
    (isInternal_piece H Flavour.infinity) (monomial_smul_mem_piece H) hh' e
  obtain ⟨i, p, k, h₁, h₂, h₃, hi, hp, hiA, hpB, -⟩ := exists_exact_levels hc ⟨hιU, hιδ⟩ hsq M
  have hX := bijective_X_smul_infinity hc ⟨hιU, hιδ⟩
  have hC := exists_pow_smul_plus_eq_zero hc ⟨hιU, hιδ⟩
  have hN : IsNoetherian (ZMod 2)[X] (homology (lowerLevel (ZMod 2) G Flavour.minus.levels)
      (levelDifferential c Flavour.minus.levels) ι) := by
    obtain ⟨-, t, s, -, hts, -⟩ := exists_sequence (H.commute Flavour.minus) hUι' hιδ
    have := finite_levelHomology_minus (c := c)
    have : IsNoetherian (ZMod 2)[X] (polynomialHomology
        (lowerLevel (ZMod 2) G Flavour.minus.levels)
        (levelDifferential c Flavour.minus.levels)) :=
      isNoetherian_of_isNoetherianRing_of_finite (ZMod 2)[X]
        (levelHomology c Flavour.minus.levels)
    exact isNoetherian_of_range_eq_ker t s (LinearMap.exact_iff.1 hts).symm
  have gA := isInternal_homologyPiece (Cone.commute (H.commute Flavour.minus) hUι')
    (lowersByOne_differential (hδh _) hι0)
  have gB := isInternal_homologyPiece (Cone.commute (H.commute Flavour.infinity) (hUι _))
    (lowersByOne_differential (hδh _) (hιh _))
  have gC := isInternal_homologyPiece (Cone.commute (H.commute Flavour.plus) (hUι _))
    (lowersByOne_differential (hδh _) (hιh _))
  obtain ⟨N, hN⟩ := exists_forall_ge h₂ hX hC hp
  have hL₁ := fun v => (Cone.toLocalized_eq_zero v).trans
    (exists_pow_smul_eq_zero_iff h₃ hX hC v)
  have hL₂ := fun v => (Cone.mem_qLocalized v).trans (exists_pow_smul_eq_iff h₁ h₃ hX hC hi v)
  have hqB := fun k b hb => qMap_mem_piece (gr := levelDegree M) (k := k) (v := b)
    (H.commute Flavour.infinity) (hUι _) hb
  have hXA := fun k b hb => X_smul_mem_piece_cone (k := k) (v := b) (H.commute Flavour.minus) hUι'
    (isHomogeneous_lowerLevel _ M) hb
  have hXB := fun k b hb => X_smul_mem_piece_cone (k := k) (v := b) (H.commute Flavour.infinity)
    (hUι _) (isHomogeneous_lowerLevel _ M) hb
  constructor
  · refine Iff.trans (iff_of_eq (congrArg (IsGreatest · d) ?_)) ((isGreatest_iff_isLeast_lower h₁
      hqq gA gB gC hiA hpB hqB hone hX hXA hXB hpar (a := a + 2) (b := a + 1) (by ring)).trans
        (iff_of_eq (congrArg (IsLeast · (d + 1)) ?_)))
    · simp only [hL₂]
    · refine Set.ext fun q => exists_congr fun k => exists_congr fun v => and_congr_right fun _ =>
        and_congr_left fun _ => ((eventually_congr (eventually_atTop.2 ⟨N, fun n hn =>
          and_congr (hN n hn v).1 (hN n hn v).2.not⟩)).trans eventually_const).symm
  · refine Iff.trans (iff_of_eq (congrArg (IsGreatest · d) ?_)) ((isGreatest_iff_isLeast_upper h₁
      gA gB gC hiA hpB hqB hone hX hXA hXB hpar (a := a + 2 + 1) (b := a + 1) (by ring)).trans
        (iff_of_eq (congrArg (IsLeast · d) ?_)))
    · simp only [hL₁, hL₂, ne_eq, add_assoc]
    · refine Set.ext fun q => exists_congr fun k => exists_congr fun v => and_congr_right fun _ =>
        (and_assoc.symm.trans (and_congr_left fun _ => and_congr_right fun _ =>
          ((eventually_congr (eventually_atTop.2 ⟨N, fun n hn =>
            (hN n hn v).2⟩)).trans eventually_const).symm))

end Levels

/-- **The lower involutive correction term is that of Hendricks and Manolescu**, read in the plus
flavour.  Let a complex be given by counts on finitely many generators, let `levelDegree M + a` be
its absolute grading and let its `HF^∞` be one tower.  Then `d` is the lower term of a homotopy
involution `ι` exactly when `d + 1` is the least degree of a class of `HFI⁺` that lies in the image
of `U ^ n`, but not in that of `U ^ n Q`, for all large `n`.  As in the source, `Q x` has in the
cone the degree that `x` has in the complex, and `x` has one degree more. -/
theorem isLowerCorrectionTerm_iff_plus {G : Type*} [Finite G] {c : G → G → ℤ → ZMod 2} {M : G → ℤ}
    (H : IsGradedBy c M)
    (hsq : ∀ v, levelDifferential c Flavour.infinity.levels
      (levelDifferential c Flavour.infinity.levels v) = 0)
    (e : levelHomology c Flavour.infinity.levels ≃ₗ[(ZMod 2)[X]] (ZMod 2)[T;T⁻¹])
    {ι : Module.End (ZMod 2) (G × Flavour.minus.levels →₀ ZMod 2)}
    (hι : IsHomotopyInvolution (lowerLevel (ZMod 2) G Flavour.minus.levels)
      (levelDifferential c Flavour.minus.levels) (levelDegree M) ι) (a d : ℚ) :
    IsLowerCorrectionTerm (lowerLevel (ZMod 2) G Flavour.minus.levels)
        (levelDifferential c Flavour.minus.levels) (levelDegree M) ι (a + 2) d ↔
      IsLeast {r : ℚ | ∃ v ∈ degreePiece (lowerLevel (ZMod 2) G Flavour.plus.levels)
          (levelDifferential c Flavour.plus.levels) (inFlavour Flavour.plus ι) (levelDegree M)
          (a + 1) r,
        ∀ᶠ n : ℕ in atTop, (∃ w, v = (X ^ n : (ZMod 2)[X]) • w) ∧
          ¬ ∃ w, v = (X ^ n : (ZMod 2)[X]) • qMap _ _ _ w} (d + 1) := by
  refine (isCorrectionTerm_iff_plus H hsq e hι a d).1.trans (iff_of_eq (congrArg (IsLeast · (d + 1))
    (Set.ext fun _ => (exists_degreePiece_iff fun h => ?_).symm)))
  obtain ⟨n, -, hn⟩ := h.exists
  exact hn ⟨0, by rw [map_zero, smul_zero]⟩

/-- **The upper involutive correction term is that of Hendricks and Manolescu**, read in the plus
flavour.  Let a complex be given by counts on finitely many generators, let `levelDegree M + a` be
its absolute grading and let its `HF^∞` be one tower.  Then `d` is the upper term of a homotopy
involution `ι` exactly when it is the least degree of a class of `HFI⁺` other than zero that lies in
the image of `U ^ n Q` for all large `n`, in the grading of the source, where `Q x` has in the cone
the degree of `x` in the complex. -/
theorem isUpperCorrectionTerm_iff_plus {G : Type*} [Finite G] {c : G → G → ℤ → ZMod 2} {M : G → ℤ}
    (H : IsGradedBy c M)
    (hsq : ∀ v, levelDifferential c Flavour.infinity.levels
      (levelDifferential c Flavour.infinity.levels v) = 0)
    (e : levelHomology c Flavour.infinity.levels ≃ₗ[(ZMod 2)[X]] (ZMod 2)[T;T⁻¹])
    {ι : Module.End (ZMod 2) (G × Flavour.minus.levels →₀ ZMod 2)}
    (hι : IsHomotopyInvolution (lowerLevel (ZMod 2) G Flavour.minus.levels)
      (levelDifferential c Flavour.minus.levels) (levelDegree M) ι) (a d : ℚ) :
    IsUpperCorrectionTerm (lowerLevel (ZMod 2) G Flavour.minus.levels)
        (levelDifferential c Flavour.minus.levels) (levelDegree M) ι (a + 2) d ↔
      IsLeast {r : ℚ | ∃ v ∈ degreePiece (lowerLevel (ZMod 2) G Flavour.plus.levels)
          (levelDifferential c Flavour.plus.levels) (inFlavour Flavour.plus ι) (levelDegree M)
          (a + 1) r,
        v ≠ 0 ∧ ∀ᶠ n : ℕ in atTop, ∃ w, v = (X ^ n : (ZMod 2)[X]) • qMap _ _ _ w} d :=
  (isCorrectionTerm_iff_plus H hsq e hι a d).2.trans (iff_of_eq (congrArg (IsLeast · d)
    (Set.ext fun _ => (exists_degreePiece_iff fun h => h.1 rfl).symm)))

end HeegaardFloer.InvolutiveCone
