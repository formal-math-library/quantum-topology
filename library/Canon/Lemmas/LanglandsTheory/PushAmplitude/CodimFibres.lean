import Canon.Lemmas.LanglandsTheory.PushAmplitude.FibreDetection
import Canon.Lemmas.RingTheory.CohenMacaulay.Regular
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Localization.Finiteness

/-!
# Residue fields bound homology with the codimension

A complex of free modules over a regular ring has no homology above `m` as soon as at every prime
`Q` its reduction at the residue field has none above `m + height Q`.  At a prime the homology
above `m` is torsion by induction on the height, and along a regular system of parameters of the
local ring torsion above a degree with exactness one degree higher modulo a parameter is
exactness.

## Main results

* `LanglandsTheory.exactAbove_of_regular_sequence`: the descent along a regular sequence.
* `LanglandsTheory.exactAbove_of_residueField_height`: the bound.
-/

universe u w

namespace LanglandsTheory

variable {A : Type u} [CommRing A] {ι : Type w} {c : ι → ι →₀ A} {deg : ι → ℤ}

section Sequence

variable {R : Type u} [CommRing R] [Algebra A R] {N : Type u} [AddCommGroup N] [Module A N]
  [Module R N] [IsScalarTower A R N]

/-- The endomorphism of a matrix commutes with scalars of a tower. -/
theorem coeffDiff_smul (r : R) (z : ι →₀ N) : coeffDiff c N (r • z) = r • coeffDiff c N z := by
  have h : ∀ x : ι →₀ N,
      Finsupp.mapRange.linearMap ((LinearMap.lsmul R N r).restrictScalars A) x = r • x :=
    fun x => Finsupp.ext fun i => rfl
  rw [← h, coeffDiff_mapRange, h]

omit [Algebra A R] [IsScalarTower A R N] in
/-- Scalars of a tower keep degrees. -/
theorem smul_mem_degPart (r : R) {n : ℤ} {z : ι →₀ N} (hz : z ∈ degPart (A := A) deg N n) :
    r • z ∈ degPart (A := A) deg N n :=
  (Finsupp.mem_supported A _).2
    ((Finset.coe_subset.2 Finsupp.support_smul).trans ((Finsupp.mem_supported A z).1 hz))

variable (hd : ∀ i, coeffDiff c A (c i) = 0) (hdeg : ∀ i j, c i j ≠ 0 → deg j = deg i - 1)

include hd hdeg in
/-- **Torsion with exactness modulo a regular sequence is exactness.**  If the homology above `b`
is torsion at every element of `J` and the quotient by a regular sequence of `r` elements of `J`
is exact above `b + r`, the module is exact above `b`. -/
theorem exactAbove_of_regular_sequence {J : Set R} (l : List R) (hl : ∀ x ∈ l, x ∈ J) {b : ℤ}
    (hreg : RingTheory.Sequence.IsWeaklyRegular N l)
    (htor : ∀ n, b < n → ∀ z ∈ degPart (A := A) deg N n, coeffDiff c N z = 0 → ∀ x ∈ J,
      ∃ j : ℕ, ∃ w ∈ degPart (A := A) deg N (n + 1), coeffDiff c N w = x ^ j • z)
    (h : ExactAbove c deg (b + l.length) (N ⧸ Ideal.ofList l • (⊤ : Submodule R N))) :
    ExactAbove c deg b N := by
  induction l generalizing b N with
  | nil =>
    have e : Ideal.ofList ([] : List R) • (⊤ : Submodule R N) = ⊥ := by
      rw [Ideal.ofList_nil, Submodule.bot_smul]
    have h' : ExactAbove c deg b (N ⧸ Ideal.ofList ([] : List R) • (⊤ : Submodule R N)) := by
      simpa only [List.length_nil, Nat.cast_zero, add_zero] using h
    exact ExactAbove.of_linearEquiv
      ((Submodule.quotEquivOfEqBot _ e).restrictScalars A) h'
  | cons x l ih =>
    obtain ⟨hx, hreg'⟩ := (RingTheory.Sequence.isWeaklyRegular_cons_iff N x l).1 hreg
    let f : N →ₗ[A] N := (LinearMap.lsmul R N x).restrictScalars A
    let g : N →ₗ[A] QuotSMulTop x N := (Submodule.mkQ _).restrictScalars A
    have hg : Function.Surjective g := fun y => Submodule.Quotient.mk_surjective _ y
    have hfg : Function.Exact f g := fun y => by
      refine (Submodule.Quotient.mk_eq_zero _).trans ⟨fun hy => ?_, ?_⟩
      · obtain ⟨t, -, ht⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hy
        exact ⟨t, ht⟩
      · rintro ⟨t, rfl⟩
        exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).2 ⟨t, trivial, rfl⟩
    have hx' : ∀ z : ι →₀ N, Finsupp.mapRange.linearMap f z = x • z := fun z => Finsupp.ext fun i => rfl
    have hker : ∀ z : ι →₀ N, (∀ i, g (z i) = 0) → ∀ {n : ℤ}, z ∈ degPart (A := A) deg N n →
        ∃ v ∈ degPart (A := A) deg N n, x • v = z := fun z hz n hn => by
      obtain ⟨v, hv, e⟩ := exists_mapRange_eq f hn fun i => (hfg _).1 (hz i)
      exact ⟨v, hv, (hx' v).symm.trans e⟩
    have h' : ExactAbove c deg (b + 1) (QuotSMulTop x N) := by
      refine ih (fun y hy => hl y (List.mem_cons_of_mem x hy)) hreg' (fun n hn z hz hdz a ha => ?_) ?_
      · obtain ⟨y, hy, rfl⟩ := exists_mapRange_eq g hz fun i => hg _
        rw [coeffDiff_mapRange] at hdz
        obtain ⟨v, hv, hxv⟩ := hker _ (DFunLike.congr_fun hdz) (coeffDiff_mem hdeg hy)
        have hdv : coeffDiff c N v = 0 := by
          ext i
          refine hx (Eq.trans ?_ (smul_zero x).symm)
          show x • coeffDiff c N v i = 0
          rw [← Finsupp.smul_apply, ← coeffDiff_smul, hxv, coeffDiff_coeffDiff hd,
            Finsupp.zero_apply]
        obtain ⟨j, u, hu, hdu⟩ := htor (n - 1) (by omega) v hv hdv a ha
        rw [sub_add_cancel] at hu
        obtain ⟨l, w, hw, hdw⟩ := htor n (by omega) (a ^ j • y - x • u)
          (sub_mem (smul_mem_degPart _ hy) (smul_mem_degPart _ hu)) (by
            rw [map_sub, coeffDiff_smul, coeffDiff_smul, hdu, ← hxv, smul_comm, sub_self]) a ha
        refine ⟨l + j, Finsupp.mapRange.linearMap g w, mapRange_mem hw, ?_⟩
        rw [coeffDiff_mapRange, hdw]
        ext i
        have hgx : ∀ t, g (x • t) = 0 := fun t => (hfg _).2 ⟨t, rfl⟩
        have hgs : ∀ (r : R) t, g (r • t) = r • g t := fun r t => rfl
        simp [hgx, hgs, pow_add, mul_smul]
      · rw [List.length_cons] at h
        rw [add_assoc, add_comm (1 : ℤ)]
        push_cast at h
        exact .of_linearEquiv
          ((Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner N x l).restrictScalars A) h
    intro n hn z hz hdz
    obtain ⟨j, hj⟩ := htor n hn z hz hdz x (hl x List.mem_cons_self)
    induction j with
    | zero => simpa using hj
    | succ j ihj =>
      obtain ⟨w, hw, hdw⟩ := hj
      refine ihj (ExactAbove.exists_of_mapRange hd hdeg (f := f) (g := g) hx hg hfg h' (by omega)
        hw ?_)
      rw [hdw, hx', pow_succ', mul_smul]

end Sequence

section Localisation

variable (M : Submonoid A) {R : Type u} [CommRing R] [Algebra A R] [IsLocalization M R]

/-- Chains over a localisation come from chains, up to a denominator. -/
theorem exists_mapRange_eq_smul {n : ℤ} {z : ι →₀ R} (hz : z ∈ degPart (A := A) deg R n) :
    ∃ s ∈ M, ∃ y ∈ degPart (A := A) deg A n,
      Finsupp.mapRange.linearMap (Algebra.linearMap A R) y = s • z := by
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples M z.support fun i => z i
  refine ⟨s, s.2, exists_mapRange_eq _ (smul_mem_degPart (s : A) hz) fun i => ?_⟩
  by_cases hi : i ∈ z.support
  · exact hs i hi
  · refine ⟨0, ?_⟩
    rw [map_zero, Finsupp.smul_apply, Finsupp.notMem_support_iff.1 hi, smul_zero]

/-- A chain that is zero in a localisation is killed by a denominator. -/
theorem exists_smul_eq_zero {y : ι →₀ A}
    (hy : Finsupp.mapRange.linearMap (Algebra.linearMap A R) y = 0) : ∃ t ∈ M, t • y = 0 := by
  classical
  have h : ∀ i, ∃ t : M, (t : A) * y i = 0 := fun i =>
    (IsLocalization.map_eq_zero_iff M R _).1 (DFunLike.congr_fun hy i)
  choose t ht using h
  refine ⟨∏ i ∈ y.support, (t i : A), prod_mem fun i _ => (t i).2, Finsupp.ext fun i => ?_⟩
  by_cases hi : i ∈ y.support
  · obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun i => (t i : A)) hi
    rw [Finsupp.smul_apply, smul_eq_mul, hq, mul_right_comm, ht, zero_mul, Finsupp.zero_apply]
  · simp [Finsupp.notMem_support_iff.1 hi]

/-- Where a localisation is exact above a degree, a multiple by a denominator of each chain above
it without differential bounds. -/
theorem exists_smul_eq_coeffDiff {m : ℤ} (h : ExactAbove c deg m R) {n : ℤ} (hn : m < n)
    {y : ι →₀ A} (hy : y ∈ degPart (A := A) deg A n) (hdy : coeffDiff c A y = 0) :
    ∃ s ∈ M, ∃ w ∈ degPart (A := A) deg A (n + 1), coeffDiff c A w = s • y := by
  obtain ⟨w, hw, hdw⟩ := h n hn (Finsupp.mapRange.linearMap (Algebra.linearMap A R) y)
    (mapRange_mem hy) (by rw [coeffDiff_mapRange, hdy, map_zero])
  obtain ⟨s, hs, v, hv, hvw⟩ := exists_mapRange_eq_smul M hw
  obtain ⟨t, ht, h0⟩ := exists_smul_eq_zero M (R := R) (y := coeffDiff c A v - s • y) (by
    rw [map_sub, map_smul, ← coeffDiff_mapRange, hvw, coeffDiff_smul, hdw, sub_self])
  refine ⟨t * s, mul_mem ht hs, t • v, smul_mem_degPart t hv, ?_⟩
  rw [coeffDiff_smul, mul_smul]
  exact sub_eq_zero.1 ((smul_sub t _ _).symm.trans h0)

end Localisation

variable [IsNoetherianRing A] {m : ℤ} (hd : ∀ i, coeffDiff c A (c i) = 0)
  (hdeg : ∀ i j, c i j ≠ 0 → deg j = deg i - 1)

include hd hdeg in
/-- The local rings are exact above the degree. -/
theorem exactAbove_localization
    (hreg : ∀ Q : PrimeSpectrum A, IsRegularLocalRing (Localization.AtPrime Q.asIdeal))
    (h : ∀ (Q : PrimeSpectrum A) (d : ℕ), Q.asIdeal.height = d →
      ExactAbove c deg (m + d) Q.asIdeal.ResidueField)
    (d : ℕ) (Q : PrimeSpectrum A) (hQ : Q.asIdeal.height = d) :
    ExactAbove c deg m (Localization.AtPrime Q.asIdeal) := by
  induction d using Nat.strong_induction_on generalizing Q with
  | _ d ih =>
  let R := Localization.AtPrime Q.asIdeal
  have := hreg Q
  have hdim : ringKrullDim R = (d : ℕ) := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q.asIdeal R, hQ]
    rfl
  obtain ⟨l, hlen, hspan⟩ : ∃ l : List R, l.length = d ∧
      Ideal.ofList l = IsLocalRing.maximalIdeal R := by
    obtain ⟨s, hcard, hs⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
      (IsNoetherian.noetherian (IsLocalRing.maximalIdeal R))
    refine ⟨s.toList, ?_, (congrArg Ideal.span (by simp)).trans hs⟩
    have := (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).trans hdim
    rw [Finset.length_toList, hcard]
    exact_mod_cast this
  have hw : RingTheory.Sequence.IsWeaklyRegular R l :=
    IsRegularLocalRing.isWeaklyRegular_of_span_union l ∅ (by simpa using hspan) (by
      rw [hdim, hlen]; simp)
  refine exactAbove_of_regular_sequence hd hdeg l
    (J := (IsLocalRing.maximalIdeal R : Set R)) (fun x hx => hspan ▸ Ideal.subset_span hx) hw
    (fun n hn z hz hdz x hx => ?_) ?_
  · obtain ⟨s, hs, y, hy, hyz⟩ := exists_mapRange_eq_smul Q.asIdeal.primeCompl hz
    obtain ⟨t, ht, h0⟩ := exists_smul_eq_zero Q.asIdeal.primeCompl (R := R)
      (y := coeffDiff c A y) (by rw [← coeffDiff_mapRange, hyz, coeffDiff_smul, hdz, smul_zero])
    let J : Ideal R :=
      { carrier := {r | ∃ w ∈ degPart (A := A) deg R (n + 1), coeffDiff c R w = r • z}
        zero_mem' := ⟨0, zero_mem _, by simp⟩
        add_mem' := fun {a b} ⟨u, hu, hdu⟩ ⟨v, hv, hdv⟩ =>
          ⟨u + v, add_mem hu hv, by rw [map_add, hdu, hdv, add_smul]⟩
        smul_mem' := fun a b ⟨u, hu, hdu⟩ =>
          ⟨a • u, smul_mem_degPart a hu, by rw [coeffDiff_smul, hdu, smul_eq_mul, mul_smul]⟩ }
    have key : x ∈ J.radical := by
      rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
      rintro (q : Ideal R) ⟨hJq, hq⟩
      by_contra hxq
      have hlt : q.comap (algebraMap A R) < Q.asIdeal := by
        refine lt_of_le_of_ne ?_ fun e => hxq ?_
        · exact (Ideal.comap_mono (f := algebraMap A R) (IsLocalRing.le_maximalIdeal hq.ne_top)).trans
            (Localization.AtPrime.under_maximalIdeal (I := Q.asIdeal)).le
        · rw [← IsLocalization.map_under Q.asIdeal.primeCompl R q,
            show Ideal.under A q = Q.asIdeal from e,
            Localization.AtPrime.map_eq_maximalIdeal]
          exact hx
      let Q' : PrimeSpectrum A := ⟨q.comap (algebraMap A R), q.comap_isPrime _⟩
      obtain ⟨d', hd'⟩ := ENat.ne_top_iff_exists.1 (Q'.asIdeal.height_ne_top Q'.isPrime.ne_top)
      have hlt' : d' < d := by
        have := Ideal.height_strict_mono_of_isPrime (I := Q'.asIdeal) hlt
        rw [← hd', hQ] at this
        exact_mod_cast this
      obtain ⟨r, hr, w, hw, hdw⟩ := exists_smul_eq_coeffDiff Q'.asIdeal.primeCompl
        (ih d' hlt' Q' hd'.symm) hn (smul_mem_degPart t hy) (by rw [coeffDiff_smul, h0])
      have hmem : algebraMap A R (r * t * s) ∈ J := by
        refine ⟨Finsupp.mapRange.linearMap (Algebra.linearMap A R) w, mapRange_mem hw, ?_⟩
        rw [coeffDiff_mapRange, hdw, map_smul, map_smul, hyz, algebraMap_smul, mul_smul, mul_smul]
      rcases hq.mem_or_mem (by simpa [map_mul] using hJq hmem) with h1 | h1
      · rcases hq.mem_or_mem h1 with h2 | h2
        · exact hr h2
        · exact ht (hlt.le (show t ∈ q.comap (algebraMap A R) from h2))
      · exact hs (hlt.le (show s ∈ q.comap (algebraMap A R) from h1))
    obtain ⟨j, hj⟩ := key
    exact ⟨j, hj⟩
  · rw [hlen]
    let e := Submodule.quotEquivOfEq (IsLocalRing.maximalIdeal R) (Ideal.ofList l • (⊤ : Submodule R R))
      (by rw [hspan, smul_eq_mul, Ideal.mul_top])
    exact ExactAbove.of_linearEquiv
      (e.toAddEquiv.toLinearEquiv fun a x => by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        rfl) (h Q d hQ)

include hd hdeg in
/-- **Residue fields bound homology with the codimension**, over a regular ring. -/
theorem exactAbove_of_residueField_height
    (hreg : ∀ Q : PrimeSpectrum A, IsRegularLocalRing (Localization.AtPrime Q.asIdeal))
    (h : ∀ (Q : PrimeSpectrum A) (d : ℕ), Q.asIdeal.height = d →
      ExactAbove c deg (m + d) Q.asIdeal.ResidueField) :
    ExactAbove c deg m A := by
  intro n hn y hy hdy
  let J : Ideal A :=
    { carrier := {r | ∃ w ∈ degPart (A := A) deg A (n + 1), coeffDiff c A w = r • y}
      zero_mem' := ⟨0, zero_mem _, by simp⟩
      add_mem' := fun {a b} ⟨u, hu, hdu⟩ ⟨v, hv, hdv⟩ =>
        ⟨u + v, add_mem hu hv, by rw [map_add, hdu, hdv, add_smul]⟩
      smul_mem' := fun a b ⟨u, hu, hdu⟩ =>
        ⟨a • u, smul_mem_degPart a hu, by rw [coeffDiff_smul, hdu, smul_eq_mul, mul_smul]⟩ }
  suffices hJ : J = ⊤ by
    obtain ⟨w, hw, hdw⟩ : (1 : A) ∈ J := hJ ▸ Submodule.mem_top
    exact ⟨w, hw, by rwa [one_smul] at hdw⟩
  by_contra hJ
  obtain ⟨P, hP, hJP⟩ := Ideal.exists_le_maximal J hJ
  let Q : PrimeSpectrum A := ⟨P, hP.isPrime⟩
  obtain ⟨d, hd'⟩ := ENat.ne_top_iff_exists.1 (P.height_ne_top hP.ne_top)
  obtain ⟨s, hs, hmem⟩ := exists_smul_eq_coeffDiff Q.asIdeal.primeCompl
    (exactAbove_localization hd hdeg hreg h d Q hd'.symm) hn hy hdy
  exact hs (hJP hmem)

end LanglandsTheory
