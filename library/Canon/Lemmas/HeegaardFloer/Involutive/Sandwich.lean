/-
The correction terms of an involutive cone sandwich that of the complex.
-/
import Canon.Lemmas.HeegaardFloer.Involutive.Localized

/-!
# The sandwich of the correction terms

A complex over `F[U]` on a graded basis, bounded above in degree, whose homology localises at `U`
to one tower, has three correction terms for each homotopy involution, with `d̲ ≤ d ≤ d̄`: a
class outside `Q L` projects to one that no power of `U` kills, and such a class of degree `d`
gives one in the second tower of degree `d - 1`.

## Main results

* `HeegaardFloer.InvolutiveCone.exists_homogeneous_nontorsion`: some homogeneous class survives
  every power of `U`.
* `HeegaardFloer.InvolutiveCone.sandwich`: the ranks of the towers and the inequalities.
-/

open scoped Polynomial
open Polynomial

namespace HeegaardFloer.InvolutiveCone

open Involutive PolynomialHomology FloerAnalysis.PolynomialHomology
open KnotFloer (IsHomogeneous)

variable {B : Type*} {U δ ι : Module.End (ZMod 2) (B →₀ ZMod 2)} {gr : B → ℤ}

/-- A homogeneous map carries the part of one degree to the part of the shifted degree. -/
theorem filter_map {f : Module.End (ZMod 2) (B →₀ ZMod 2)} {d : ℤ}
    (hf : IsHomogeneous gr gr d f) (k : ℤ) (v : B →₀ ZMod 2) :
    f (v.filter fun b => gr b = k) = (f v).filter fun b => gr b = k + d := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp [Finsupp.filter_zero]
  | add a b ha hb => simp only [Finsupp.filter_add, map_add, ha, hb]
  | single b r =>
    rw [show Finsupp.single b r = r • Finsupp.single b (1 : ZMod 2) by simp, Finsupp.filter_smul,
      map_smul, map_smul, Finsupp.filter_smul]
    congr 1
    by_cases hb : gr b = k
    · rw [Finsupp.filter_single_of_pos (fun b => gr b = k) hb,
        (Finsupp.filter_eq_self_iff _ _).2]
      intro q hq
      rw [hf b q (Finsupp.mem_support_iff.2 hq), hb]
    · rw [Finsupp.filter_single_of_neg (fun b => gr b = k) hb, map_zero, eq_comm,
        Finsupp.filter_eq_zero_iff]
      intro q hq
      by_contra hne
      have := hf b q (Finsupp.mem_support_iff.2 hne)
      omega

/-- A power of `U` lowers degrees by twice the exponent. -/
theorem pow_mem_supported (hU : IsHomogeneous gr gr (-2) U) {k : ℤ} {v : B →₀ ZMod 2}
    (hv : v ∈ Finsupp.supported (ZMod 2) (ZMod 2) {b | gr b = k}) (n : ℕ) :
    (U ^ n) v ∈ Finsupp.supported (ZMod 2) (ZMod 2) {b | gr b = k - 2 * n} := by
  induction n with
  | zero => simpa using hv
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    have := Cone.map_mem_supported hU ih
    rwa [show k - 2 * ((n + 1 : ℕ) : ℤ) = k - 2 * n + -2 by push_cast; ring]

/-- The first summand keeps degrees and the second lowers them by one. -/
theorem pair_mem_supported {k : ℤ} {x y : B →₀ ZMod 2}
    (hx : x ∈ Finsupp.supported (ZMod 2) (ZMod 2) {b | gr b = k})
    (hy : y ∈ Finsupp.supported (ZMod 2) (ZMod 2) {b | gr b = k + 1}) :
    inclFirst B x + inclSecond B y ∈
      Finsupp.supported (ZMod 2) (ZMod 2) {b | grading gr b = k} := by
  rw [Finsupp.mem_supported']
  rintro (b | b) hb <;>
    simp only [inclFirst, inclSecond, Finsupp.lmapDomain_apply, Finsupp.add_apply]
  · rw [Finsupp.mapDomain_apply Sum.inl_injective, Finsupp.mapDomain_of_notMem_range _ _ (by simp),
      add_zero]
    exact (Finsupp.mem_supported' _ x).1 hx b hb
  · rw [Finsupp.mapDomain_apply Sum.inr_injective, Finsupp.mapDomain_of_notMem_range _ _ (by simp),
      zero_add]
    exact (Finsupp.mem_supported' _ y).1 hy b fun e => hb (by
      simp only [Set.mem_ofPred_eq, grading, Sum.elim_inr] at e ⊢; omega)

/-- The projection to the first summand keeps degrees. -/
theorem fst_mem_supported {k : ℤ} {x y : B →₀ ZMod 2}
    (h : inclFirst B x + inclSecond B y ∈
      Finsupp.supported (ZMod 2) (ZMod 2) {b | grading gr b = k}) :
    x ∈ Finsupp.supported (ZMod 2) (ZMod 2) {b | gr b = k} := by
  rw [Finsupp.mem_supported']
  intro b hb
  rw [← lcomapDomain_pair x y]
  exact (Finsupp.mem_supported' _ _).1 h (Sum.inl b) hb

/-- If the homology does not vanish after localisation, some homogeneous class survives every
power of the variable. -/
theorem exists_homogeneous_nontorsion (hδ : Commute U δ) (hd : IsHomogeneous gr gr (-1) δ)
    (hnt : Nontrivial (LocalizedModule (Submonoid.powers (Polynomial.X : (ZMod 2)[X]))
        (polynomialHomology U δ))) :
    ∃ k, ∃ a ∈ homologyPiece U δ gr k, LocalizedModule.mkLinearMap (Submonoid.powers (Polynomial.X
        : (ZMod 2)[X])) _ a ≠ 0 := by
  classical
  by_contra hno
  push Not at hno
  have key : ∀ (s : Finset ℤ) (v : B →₀ ZMod 2) (hv : δ v = 0), (∀ b ∈ v.support, gr b ∈ s) →
      LocalizedModule.mkLinearMap (Submonoid.powers (Polynomial.X : (ZMod 2)[X])) _ (cycleClass hδ
          v hv) = 0 := by
    intro s
    induction s using Finset.induction with
    | empty =>
      intro v hv hs
      obtain rfl : v = 0 := Finsupp.support_eq_empty.1
        (Finset.eq_empty_of_forall_notMem fun b hb => by simpa using hs b hb)
      rw [(cycleClass_eq_zero hδ).2 (zero_mem _), map_zero]
    | insert k s _ ih =>
      intro v hv hs
      have h₁ : δ (v.filter fun b => gr b = k) = 0 := by
        rw [filter_map hd, hv, Finsupp.filter_zero]
      have h₂ : δ (v.filter fun b => gr b ≠ k) = 0 := by
        have := congrArg δ (Finsupp.filter_add_filter_not v fun b => gr b = k)
        rwa [map_add, h₁, zero_add, hv] at this
      have : cycleClass hδ v hv = cycleClass hδ _ h₁ + cycleClass hδ _ h₂ :=
        (cycleClass_eq hδ ⟨0, by rw [Finsupp.filter_add_filter_not]; simp⟩).trans
          (cycleClass_add hδ _ _ h₁ h₂)
      rw [this, map_add, ih _ h₂ fun b hb => ?_, add_zero]
      · refine hno k _ (cycleClass_mem_piece hδ ((Finsupp.mem_supported' _ _).2 fun b hb => ?_))
        exact Finsupp.filter_apply_neg _ _ hb
      · rw [Finsupp.support_filter, Finset.mem_filter] at hb
        exact (Finset.mem_insert.1 (hs b hb.1)).resolve_left hb.2
  obtain ⟨a, ha⟩ := exists_ne (0 : LocalizedModule (Submonoid.powers (Polynomial.X : (ZMod 2)[X]))
      (polynomialHomology U δ))
  induction a using LocalizedModule.induction_on with
  | h a s =>
    obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq hδ a
    obtain ⟨m, hm⟩ := (mk_eq_zero_iff _).1
      (key (v.support.image gr) v hv fun b hb => Finset.mem_image_of_mem gr hb)
    refine ha ?_
    rw [← LocalizedModule.zero_mk (1 : (Submonoid.powers (Polynomial.X : (ZMod 2)[X]))),
        LocalizedModule.mk_eq]
    exact ⟨⟨_, m, rfl⟩, by simp [Submonoid.smul_def, hm]⟩

/-- **The sandwich.**  For a complex bounded above in degree whose homology localises at `U` to
one tower and a homotopy involution of it, the involutive homology localises to two towers, one
of them `Q L`, and the three correction terms exist, `d̲ ≤ d ≤ d̄`. -/
theorem sandwich (hδ : Commute U δ) (hd : IsHomogeneous gr gr (-1) δ)
    (hU : IsHomogeneous gr gr (-2) U) {N : ℤ} (hN : ∀ b, gr b ≤ N)
    (he : Nonempty (LocalizedModule (Submonoid.powers (Polynomial.X : (ZMod 2)[X]))
        (polynomialHomology U δ) ≃ₗ[(Localization (Submonoid.powers (Polynomial.X : (ZMod
            2)[X])))] (Localization (Submonoid.powers (Polynomial.X : (ZMod 2)[X])))))
    (hi : IsHomotopyInvolution U δ gr ι) (c : ℚ) :
    (Module.Free (Localization (Submonoid.powers (Polynomial.X : (ZMod 2)[X]))) (Localized U δ ι) ∧
        Module.finrank (Localization (Submonoid.powers (Polynomial.X : (ZMod 2)[X]))) (Localized U
            δ ι) = 2 ∧
      Module.Free (Localization (Submonoid.powers (Polynomial.X : (ZMod 2)[X]))) ↥(qLocalized U δ
          ι) ∧ Module.finrank (Localization (Submonoid.powers (Polynomial.X : (ZMod
              2)[X]))) ↥(qLocalized U δ ι) = 1 ∧
      Module.Free (Localization (Submonoid.powers (Polynomial.X : (ZMod 2)[X]))) (Localized U δ ι ⧸
          qLocalized U δ ι) ∧
      Module.finrank (Localization (Submonoid.powers (Polynomial.X : (ZMod 2)[X]))) (Localized U δ
          ι ⧸ qLocalized U δ ι) = 1) ∧
    ∃ dl d du : ℚ, IsLowerCorrectionTerm U δ gr ι c dl ∧ IsCorrectionTerm U δ gr c d ∧
      IsUpperCorrectionTerm U δ gr ι c du ∧ dl ≤ d ∧ d ≤ du := by
  obtain ⟨e⟩ := he
  obtain ⟨⟨hιU, hιδ, hι₀⟩, H, -, -, hH⟩ := hi
  have hUι : Commute U ι := (hιU : Commute ι U).symm
  have hC := Cone.commute hδ hUι
  obtain ⟨T, i, p, h₁, h₂, h₃, hq, hT, hi', hp⟩ := exists_sequence hδ hUι hιδ
  have hTT := map_map_eq_self hδ hH hT
  obtain ⟨⟨r1, r2⟩, ⟨r3, r4⟩, r5, r6⟩ := localized_rank hTT h₁ h₂ h₃ e
  unfold qLocalized
  rw [hq]
  refine ⟨⟨r1, r2, r3, r4, r5, r6⟩, ?_⟩
  have hmem : ∀ v : homology U δ ι, toLocalized U δ ι v ∈ qLocalized U δ ι ↔
      LocalizedModule.mkLinearMap (Submonoid.powers (Polynomial.X : (ZMod 2)[X])) _ (p
          v) = 0 := fun v => by
    rw [qLocalized, hq]
    exact mem_qRange_iff hTT h₂ h₃ e v
  have hbound : ∀ {k : ℤ} {a : polynomialHomology U δ}, a ∈ homologyPiece U δ gr k →
      LocalizedModule.mkLinearMap (Submonoid.powers (Polynomial.X : (ZMod
          2)[X])) _ a ≠ 0 → k ≤ N := fun {k a} ha hne => by
    by_contra hk
    exact hne (by rw [eq_zero_of_mem_piece hδ (fun b hb => hk ((le_of_eq hb.symm).trans (hN b))) ha, map_zero])
  have hpk : ∀ {k : ℤ} {v : homology U δ ι},
      v ∈ homologyPiece (coneU U) (differential δ ι) (grading gr) k →
      p v ∈ homologyPiece U δ gr k := fun {k v} hv => by
    obtain ⟨z, hz, hs, rfl⟩ := exists_of_mem_piece hC hv
    obtain ⟨x, y, rfl⟩ := Cone.exists_eq_add z
    obtain ⟨hx, ep⟩ := hp x y hz
    rw [ep]
    exact cycleClass_mem_piece hδ (fst_mem_supported hs)
  have : _root_.IsDomain (Localization (Submonoid.powers (Polynomial.X : (ZMod
      2)[X]))) := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors X_ne_zero)
  have : Nontrivial (LocalizedModule (Submonoid.powers (Polynomial.X : (ZMod 2)[X]))
      (polynomialHomology U δ)) := e.toEquiv.nontrivial
  obtain ⟨k₀, a₀, ha₀, hne₀⟩ := exists_homogeneous_nontorsion hδ hd this
  obtain ⟨m, ⟨a, ha, hne⟩, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun k => ∃ a ∈ homologyPiece U δ gr k, LocalizedModule.mkLinearMap (Submonoid.powers
        (Polynomial.X : (ZMod 2)[X])) _ a ≠ 0)
    ⟨N, fun k ⟨a, ha, hne⟩ => hbound ha hne⟩ ⟨k₀, a₀, ha₀, hne₀⟩
  obtain ⟨x, hx, hxs, rfl⟩ := exists_of_mem_piece hδ ha
  -- a class of the cone above a power of the top one
  have hlow : ∃ k, ∃ v ∈ homologyPiece (coneU U) (differential δ ι) (grading gr) k,
      LocalizedModule.mkLinearMap (Submonoid.powers (Polynomial.X : (ZMod 2)[X])) _ (p v) ≠ 0 := by
    classical
    obtain ⟨n, hn⟩ := (mk_eq_zero_iff ((LinearMap.id + T :) (cycleClass hδ x hx))).1 (by
      have := LinearMap.congr_fun (localized_id_add_eq_zero hTT e)
        (LocalizedModule.mk (cycleClass hδ x hx) 1)
      simpa [LocalizedModule.map_mk] using this)
    obtain ⟨hx', hTx⟩ := hT x hx
    rw [LinearMap.add_apply, LinearMap.id_apply, hTx, ← cycleClass_add hδ,
      pow_smul_cycleClass] at hn
    obtain ⟨y, hy⟩ := (cycleClass_eq_zero hδ).1 hn
    have hxs' := pow_mem_supported hU hxs n
    have hιn : (U ^ n) (x + ι x) = (U ^ n) x + ι ((U ^ n) x) := by
      rw [map_add, ← Module.End.mul_apply, (hUι.pow_left n).eq, Module.End.mul_apply]
    have hy' : δ (y.filter fun b => gr b = m - 2 * n + 1) = (U ^ n) x + ι ((U ^ n) x) := by
      rw [filter_map hd, hy, hιn, Finsupp.filter_eq_self_iff]
      intro b hb
      rw [add_neg_cancel_right]
      have hι0 : ι ((U ^ n) x) ∈
          Finsupp.supported (ZMod 2) (ZMod 2) {b | gr b = m - 2 * n + 0} :=
        Cone.map_mem_supported hι₀ hxs'
      rw [add_zero] at hι0
      exact (add_mem hxs' hι0) (Finsupp.mem_support_iff.2 hb)
    have hx'' : δ ((U ^ n) x) = 0 := pow_apply_cycle hδ hx n
    have hz := Cone.differential_eq_zero_iff.2
      ⟨hx'', by rw [hy', ZModModule.add_self]⟩
    obtain ⟨hp0, hpe⟩ := hp _ _ hz
    refine ⟨m - 2 * n, cycleClass hC _ hz, cycleClass_mem_piece hC (pair_mem_supported hxs'
      ((Finsupp.mem_supported' _ _).2 fun b hb =>
        Finsupp.filter_apply_neg (fun b => gr b = m - 2 * n + 1) y hb)), ?_⟩
    rw [hpe, ← pow_smul_cycleClass hδ x hx n, Ne, mk_eq_zero_iff]
    rintro ⟨j, hj⟩
    rw [smul_smul, ← pow_add] at hj
    exact hne ((mk_eq_zero_iff _).2 ⟨_, hj⟩)
  obtain ⟨ml, ⟨vl, hvl, hnel⟩, hmaxl⟩ := Int.exists_greatest_of_bdd
    (P := fun k => ∃ v ∈ homologyPiece (coneU U) (differential δ ι) (grading gr) k,
      LocalizedModule.mkLinearMap (Submonoid.powers (Polynomial.X : (ZMod 2)[X])) _ (p v) ≠ 0)
    ⟨N, fun k ⟨v, hv, hne⟩ => hbound (hpk hv) hne⟩ hlow
  -- the top class included in the second tower
  have hup : ∃ v ∈ homologyPiece (coneU U) (differential δ ι) (grading gr) (m - 1),
      toLocalized U δ ι v ≠ 0 ∧ toLocalized U δ ι v ∈ qLocalized U δ ι := by
    refine ⟨i (cycleClass hδ x hx), ?_, ?_, (hmem _).2 ?_⟩
    · obtain ⟨hv', ei⟩ := hi' x hx
      rw [ei]
      refine cycleClass_mem_piece hC ?_
      have := pair_mem_supported (gr := gr) (k := m - 1) (x := 0) (zero_mem _)
        (show x ∈ Finsupp.supported (ZMod 2) (ZMod 2) {b | gr b = m - 1 + 1} by
          rwa [sub_add_cancel])
      simpa using this
    · exact fun h => hne ((mk_map_eq_zero_iff hTT h₁ e _).1 h)
    · rw [h₂.apply_apply_eq_zero, map_zero]
  obtain ⟨mu, ⟨vu, hvu, hneu⟩, hmaxu⟩ := Int.exists_greatest_of_bdd
    (P := fun k => ∃ v ∈ homologyPiece (coneU U) (differential δ ι) (grading gr) k,
      toLocalized U δ ι v ≠ 0 ∧ toLocalized U δ ι v ∈ qLocalized U δ ι)
    ⟨N, fun k ⟨v, hv, hne, _⟩ => by
      by_contra hk
      refine hne ?_
      rw [eq_zero_of_mem_piece hC (fun b hb => hk ?_) hv, map_zero]
      rcases b with b | b <;> simp only [grading, Sum.elim_inl, Sum.elim_inr] at hb <;>
        linarith [hN b]⟩
    ⟨_, hup⟩
  refine ⟨ml + c, m + c, mu + c + 1, ⟨⟨ml, vl, hvl, fun h => hnel ((hmem vl).1 h), rfl⟩, ?_⟩,
    ⟨⟨m, _, cycleClass_mem_piece hδ hxs, fun n h => hne ((mk_eq_zero_iff _).2 ⟨n, h⟩), rfl⟩, ?_⟩,
    ⟨⟨mu, vu, hvu, hneu.1, hneu.2, rfl⟩, ?_⟩, ?_, ?_⟩
  · rintro q ⟨k, v, hv, hne', rfl⟩
    have := hmaxl k ⟨v, hv, fun h => hne' ((hmem v).2 h)⟩
    gcongr
  · rintro q ⟨k, v, hv, hne', rfl⟩
    have := hmax k ⟨v, hv, fun h => by
      obtain ⟨n, hn⟩ := (mk_eq_zero_iff v).1 h
      exact hne' n hn⟩
    gcongr
  · rintro q ⟨k, v, hv, h, h', rfl⟩
    have := hmaxu k ⟨v, hv, h, h'⟩
    gcongr
  · have := hmax ml ⟨_, hpk hvl, hnel⟩
    gcongr
  · have : ((m - 1 : ℤ) : ℚ) ≤ mu := by exact_mod_cast hmaxu (m - 1) hup
    push_cast at this
    linarith

end HeegaardFloer.InvolutiveCone
