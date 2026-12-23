import Canon.Lemmas.Homology.PageComputation
import Canon.Lemmas.Homology.StepFiltration
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# Filtrations of finite length and the limit page

Over a field, a vector space with a decreasing filtration of finite length is isomorphic to the
direct sum of the quotients of consecutive steps. For a filtered complex whose filtrations are
constant below some index and vanish above another, this identifies the direct sum of the limit
terms `E_∞^p` of the spectral sequence with the homology of the union of the filtration. A
filtration that jumps only at the indices of one parity has equal pages in pairs.

## Main results

* `Submodule.nonempty_directSum_quotient_equiv`: a finite filtration splits.
* `FilteredComplex.nonempty_directSum_pageInfty_equiv`: the limit page of a filtration of finite
  length is the homology.
* `FilteredComplex.nonempty_page_pred_equiv_of_even`: the pages `r - 1` and `r` agree for even
  `r` when the filtrations jump at every other index.
* `FilteredComplex.nonempty_page_equiv_pageInfty_of_le`: the spectral sequence of a filtration
  of finite length stops.
-/

namespace Submodule

open DirectSum

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- A vector space with a decreasing filtration of finite length is isomorphic to the direct sum
of the quotients of consecutive steps: if the subspaces `S p` decrease, are equal to `S p₀` for
`p ≤ p₀` and vanish at `p₁`, then the direct sum of the `S p / S (p + 1)` is isomorphic to
`S p₀`. The isomorphism depends on the choice of a complement of `S (p + 1)` in each `S p`. -/
theorem nonempty_directSum_quotient_equiv (S : ℤ → Submodule K W) (hS : Antitone S) (p₀ p₁ : ℤ)
    (h₀ : ∀ p ≤ p₀, S p = S p₀) (h₁ : S p₁ = ⊥) :
    Nonempty ((⨁ p : ℤ, ↥(S p) ⧸ (S (p + 1)).submoduleOf (S p)) ≃ₗ[K] ↥(S p₀)) := by
  classical
  have hsec : ∀ p : ℤ, ∃ σ : (↥(S p) ⧸ (S (p + 1)).submoduleOf (S p)) →ₗ[K] ↥(S p),
      ((S (p + 1)).submoduleOf (S p)).mkQ ∘ₗ σ = LinearMap.id := fun p =>
    LinearMap.exists_rightInverse_of_surjective _
      (LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _))
  choose σ hσ using hsec
  let Φ : (⨁ p : ℤ, ↥(S p) ⧸ (S (p + 1)).submoduleOf (S p)) →ₗ[K] W :=
    DirectSum.toModule K ℤ W fun p => (S p).subtype ∘ₗ σ p
  have hΦof : ∀ (p : ℤ) (y : ↥(S p) ⧸ (S (p + 1)).submoduleOf (S p)),
      Φ (DirectSum.of _ p y) = (σ p y : W) := fun p y => by
    change DirectSum.toModule K ℤ W _
      (DirectSum.lof K ℤ (fun p => ↥(S p) ⧸ (S (p + 1)).submoduleOf (S p)) p y) = _
    rw [DirectSum.toModule_lof]
    rfl
  have hle : ∀ p, S p ≤ S p₀ := fun p => by
    rcases le_total p p₀ with h | h
    · exact (h₀ p h).le
    · exact hS h
  have hmk : ∀ (p : ℤ) (y : ↥(S p) ⧸ (S (p + 1)).submoduleOf (S p)),
      (σ p y : W) ∈ S (p + 1) → y = 0 := fun p y hy => by
    have h1 : ((S (p + 1)).submoduleOf (S p)).mkQ (σ p y) = y := LinearMap.congr_fun (hσ p) y
    rw [← h1]
    exact (Submodule.Quotient.mk_eq_zero _).mpr hy
  have hΦ : ∀ x : ⨁ p : ℤ, ↥(S p) ⧸ (S (p + 1)).submoduleOf (S p),
      Φ x = ∑ q ∈ DFinsupp.support x, (σ q (x q) : W) := fun x => by
    conv_lhs => rw [← DirectSum.sum_support_of x]
    rw [map_sum]
    exact Finset.sum_congr rfl fun q _ => hΦof q (x q)
  have key : ∀ (x : ⨁ p : ℤ, ↥(S p) ⧸ (S (p + 1)).submoduleOf (S p)) (p : ℤ),
      (∀ q < p, x q = 0) → Φ x - (σ p (x p) : W) ∈ S (p + 1) := by
    intro x p hx
    have hgt : ∀ q ∈ DFinsupp.support x, q ≠ p → (σ q (x q) : W) ∈ S (p + 1) := by
      intro q hq hqp
      have hlt : p < q := by
        by_contra hlt
        exact (DFinsupp.mem_support_iff.mp hq) (hx q (lt_of_le_of_ne (not_lt.mp hlt) hqp))
      exact hS (by omega) (σ q (x q)).2
    rw [hΦ]
    by_cases hp : p ∈ DFinsupp.support x
    · rw [← Finset.add_sum_erase _ _ hp, add_sub_cancel_left]
      exact Submodule.sum_mem _ fun q hq =>
        hgt q (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq)
    · have hxp : x p = 0 := DFinsupp.notMem_support_iff.mp hp
      rw [hxp, map_zero, Submodule.coe_zero, sub_zero]
      exact Submodule.sum_mem _ fun q hq => hgt q hq fun h => hp (h ▸ hq)
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, ha⟩ : ∃ a : ℤ, ∀ q < a, x q = 0 := by
      by_cases hne : (DFinsupp.support x).Nonempty
      · refine ⟨(DFinsupp.support x).min' hne, fun q hq => ?_⟩
        by_contra h
        exact absurd (Finset.min'_le _ q (DFinsupp.mem_support_iff.mpr h)) (not_le.mpr hq)
      · exact ⟨0, fun q _ => DFinsupp.notMem_support_iff.mp fun h => hne ⟨q, h⟩⟩
    have hall : ∀ k : ℕ, ∀ q < a + k, x q = 0 := by
      intro k
      induction k with
      | zero => simpa using ha
      | succ k ih =>
        intro q hq
        rcases lt_or_eq_of_le (show q ≤ a + k by push_cast at hq; omega) with h | h
        · exact ih q h
        · subst h
          have h1 := key x (a + k) ih
          rw [hx, zero_sub] at h1
          exact hmk _ _ ((Submodule.neg_mem_iff _).mp h1)
    refine DFinsupp.ext fun q => ?_
    exact hall (q - a + 1).toNat q (by omega)
  have hrange : LinearMap.range Φ = S p₀ := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      rw [hΦ]
      exact Submodule.sum_mem _ fun q _ => hle q (σ q (x q)).2
    · have hstep : ∀ k : ℕ, ∀ y ∈ S (p₁ - k), y ∈ LinearMap.range Φ := by
        intro k
        induction k with
        | zero =>
          intro y hy
          rw [Nat.cast_zero, sub_zero, h₁, Submodule.mem_bot] at hy
          rw [hy]
          exact Submodule.zero_mem _
        | succ k ih =>
          intro y hy
          set p := p₁ - ((k + 1 : ℕ) : ℤ) with hp
          have hp1 : p + 1 = p₁ - k := by rw [hp]; push_cast; ring
          set c : ↥(S p) ⧸ (S (p + 1)).submoduleOf (S p) :=
            ((S (p + 1)).submoduleOf (S p)).mkQ ⟨y, hy⟩ with hc
          have h1 : ((S (p + 1)).submoduleOf (S p)).mkQ (σ p c) = c := LinearMap.congr_fun (hσ p) c
          have h2 : (⟨y, hy⟩ : ↥(S p)) - σ p c ∈ (S (p + 1)).submoduleOf (S p) := by
            rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub]
            change ((S (p + 1)).submoduleOf (S p)).mkQ ⟨y, hy⟩ -
              ((S (p + 1)).submoduleOf (S p)).mkQ (σ p c) = 0
            rw [h1, sub_self]
          have h3 : y - (σ p c : W) ∈ S (p₁ - k) := hp1 ▸ h2
          have h4 : y = (y - (σ p c : W)) + (σ p c : W) := by abel
          rw [h4]
          exact Submodule.add_mem _ (ih _ h3) ⟨DirectSum.of _ p c, hΦof p c⟩
      intro y hy
      have hk : p₀ = p₁ - ((p₁ - p₀).toNat : ℤ) ∨ p₁ ≤ p₀ := by omega
      rcases hk with hk | hk
      · exact hstep (p₁ - p₀).toNat y (hk ▸ hy)
      · have : S p₀ = ⊥ := eq_bot_iff.mpr (h₁ ▸ hS hk)
        rw [this, Submodule.mem_bot] at hy
        rw [hy]
        exact Submodule.zero_mem _
  exact ⟨(LinearEquiv.ofInjective Φ hinj).trans (LinearEquiv.ofEq _ _ hrange)⟩

end Submodule

namespace FilteredComplex

open DirectSum

section Steps

variable {R : Type*} [Ring R]
variable {A B C : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C]

/-- When the three filtrations jump only at the indices of the parity of `c`, the terms
`E_(r-1)^p` and `E_r^p` are isomorphic for every even `r`: they are the same quotient where `p`
has the parity of `c`, and both vanish elsewhere. -/
theorem nonempty_page_pred_equiv_of_even (dIn : A →ₗ[R] B) (dOut : B →ₗ[R] C)
    (FA : ℤ → Submodule R A) (FB : ℤ → Submodule R B) (FC : ℤ → Submodule R C) (c : ℤ)
    (hA : ∀ q, Odd (q - c) → FA q = FA (q + 1)) (hB : ∀ q, Odd (q - c) → FB q = FB (q + 1))
    (hC : ∀ q, Odd (q - c) → FC q = FC (q + 1)) (r : ℤ) (hr : Even r) (p : ℤ) :
    Nonempty (page dIn dOut FA FB FC (r - 1) p ≃ₗ[R] page dIn dOut FA FB FC r p) := by
  by_cases hp : Odd (p - c)
  · have h1 := subsingleton_page_of_eq_succ dIn dOut FA FB FC (r - 1) p (hB p hp)
    have h2 := subsingleton_page_of_eq_succ dIn dOut FA FB FC r p (hB p hp)
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩
  · obtain ⟨a, ha⟩ := Int.not_odd_iff_even.mp hp
    obtain ⟨b, hb⟩ := hr
    have hC1 : FC (p + (r - 1)) = FC (p + r) := by
      rw [hC (p + (r - 1)) ⟨a + b - 1, by omega⟩]
      congr 1
      ring
    have hA1 : FA (p - (r - 1) + 1) = FA (p - r + 1) := by
      rw [hA (p - r + 1) ⟨a - b, by omega⟩]
      congr 1
      ring
    refine Submodule.nonempty_subquotient_congr ?_ ?_
    · ext z
      rw [mem_cycles, mem_cycles, hC1]
    · ext y
      rw [mem_boundaries, mem_boundaries, hC1, hA1]

/-- When the filtration of the target decreases and reaches zero, the elements that are cycles
up to every filtration are the cycles. -/
theorem iInf_cycles_eq_inf_ker (d : B →ₗ[R] C) (FB : ℤ → Submodule R B) (FC : ℤ → Submodule R C)
    (hC : Antitone FC) {s : ℤ} (hs : FC s = ⊥) (p : ℤ) :
    (⨅ r : ℕ, cycles d FB FC r p) = FB p ⊓ LinearMap.ker d := by
  ext z
  simp only [Submodule.mem_iInf, Submodule.mem_inf, LinearMap.mem_ker, mem_cycles]
  constructor
  · intro h
    have h1 := h (s - p).toNat
    have h2 : d z ∈ FC s := hC (by omega) h1.2
    rw [hs] at h2
    exact ⟨h1.1, (Submodule.mem_bot R).1 h2⟩
  · rintro ⟨h1, h2⟩ r
    exact ⟨h1, by rw [h2]; exact zero_mem _⟩

/-- When the filtration of the target decreases and reaches zero, the elements that are, up to the
next step, cycles up to every filtration are the sums of a cycle and an element of the next step. -/
theorem iInf_cycles_sup_eq (d : B →ₗ[R] C) (FB : ℤ → Submodule R B) (FC : ℤ → Submodule R C)
    (hC : Antitone FC) {s : ℤ} (hs : FC s = ⊥) (p : ℤ) :
    (⨅ r : ℕ, (cycles d FB FC r p ⊔ FB (p + 1))) = (FB p ⊓ LinearMap.ker d) ⊔ FB (p + 1) := by
  refine le_antisymm ((iInf_le _ (s - p).toNat).trans (sup_le_sup_right (fun z hz => ?_) _)) ?_
  · obtain ⟨h1, h2⟩ := mem_cycles.mp hz
    have h3 : d z ∈ FC s := hC (by omega) h2
    rw [hs] at h3
    exact ⟨h1, (Submodule.mem_bot R).1 h3⟩
  · rw [← iInf_cycles_eq_inf_ker d FB FC hC hs p]
    exact le_iInf fun r => sup_le_sup_right (iInf_le _ r) _

/-- When the filtration of the source decreases and is constant below `p₀`, the images of the
cycles up to filtration, taken over all `r`, are the images of the step `p₀` that have
filtration degree `p`. -/
theorem iSup_map_cycles_eq_inf_map (d : A →ₗ[R] B) (FA : ℤ → Submodule R A)
    (FB : ℤ → Submodule R B) (hA : Antitone FA) {p₀ : ℤ} (hA₀ : ∀ p ≤ p₀, FA p = FA p₀) (p : ℤ) :
    (⨆ r : ℕ, (cycles d FA FB (r - 1) (p - r + 1)).map d) = FB p ⊓ (FA p₀).map d := by
  have hle : ∀ q, FA q ≤ FA p₀ := fun q => by
    rcases le_total q p₀ with h | h
    · exact (hA₀ q h).le
    · exact hA h
  apply le_antisymm
  · refine iSup_le fun r => ?_
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨ha1, ha2⟩ := mem_cycles.mp ha
    rw [show p - (r : ℤ) + 1 + ((r : ℤ) - 1) = p from eq_sub_iff_add_eq.1 (sub_add _ _ _)] at ha2
    exact ⟨ha2, a, hle _ ha1, rfl⟩
  · rintro _ ⟨hz, a, ha, rfl⟩
    refine Submodule.mem_iSup_of_mem (p + 1 - p₀).toNat ⟨a, mem_cycles.mpr ⟨?_, ?_⟩, rfl⟩
    · rw [hA₀ _ (by omega)]
      exact ha
    · rw [show p - ((p + 1 - p₀).toNat : ℤ) + 1 + (((p + 1 - p₀).toNat : ℤ) - 1) = p from
        eq_sub_iff_add_eq.1 (sub_add _ _ _)]
      exact hz

/-- The second isomorphism theorem in the form used for the limit terms: if `I ≤ Z`, then
`(Z + F) / (I + F)` is isomorphic to `Z / ((Z ∩ F) + I)`, by an isomorphism under which the classes
of one element correspond. -/
theorem exists_subquotient_sup_equiv {Z I F M N N' : Submodule R B} (hI : I ≤ Z) (hM : M = Z ⊔ F)
    (hN : N = I ⊔ F) (hN' : N' = (Z ⊓ F) ⊔ I) :
    ∃ e : (↥M ⧸ N.submoduleOf M) ≃ₗ[R] (↥Z ⧸ N'.submoduleOf Z),
      ∀ (x : ↥M) (y : ↥Z), (x : B) = y →
        e (Submodule.Quotient.mk x) = Submodule.Quotient.mk y := by
  subst hM hN hN'
  let φ : ↥Z →ₗ[R] (↥(Z ⊔ F) ⧸ (I ⊔ F).submoduleOf (Z ⊔ F)) :=
    (Submodule.mkQ _).comp (Submodule.inclusion le_sup_left)
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨z, hz, f, hf, rfl⟩ := Submodule.mem_sup.1 hy
    refine ⟨⟨z, hz⟩, (Submodule.Quotient.eq _).2 (Submodule.mem_sup_right ?_)⟩
    change z - (z + f) ∈ F
    rw [sub_add_cancel_left]
    exact neg_mem hf
  have hker : LinearMap.ker φ = ((Z ⊓ F) ⊔ I).submoduleOf Z := by
    ext z
    refine (Submodule.Quotient.mk_eq_zero _).trans ?_
    change (z : B) ∈ I ⊔ F ↔ (z : B) ∈ (Z ⊓ F) ⊔ I
    refine ⟨fun h => ?_, fun h => sup_comm F I ▸ sup_le_sup_right inf_le_right I h⟩
    obtain ⟨v, hv, f, hf, hz⟩ := Submodule.mem_sup.1 h
    have hfZ : f ∈ Z := by
      rw [← add_sub_cancel_left v f, hz]
      exact sub_mem z.2 (hI hv)
    exact Submodule.mem_sup.2 ⟨f, ⟨hfZ, hf⟩, v, hv, by rw [add_comm, hz]⟩
  refine ⟨((Submodule.quotEquivOfEq _ _ hker.symm).trans
    (φ.quotKerEquivOfSurjective hsurj)).symm, fun x y hxy => ?_⟩
  rw [LinearEquiv.symm_apply_eq, show x = Submodule.inclusion le_sup_left y from Subtype.ext hxy]
  rfl

/-- **The limit terms for filtrations of finite length.**  For terms of a filtered complex whose
filtrations decrease, that of the source being constant below `p₀` and that of the target reaching
zero, the limit term `E_∞^p` consists of the cycles of the step `p`, modulo those of the next step
and the boundaries that lie in the step `p`; the classes of one element correspond. -/
theorem exists_pageInfty_equiv_cycles (dIn : A →ₗ[R] B) (dOut : B →ₗ[R] C)
    (FA : ℤ → Submodule R A) (FB : ℤ → Submodule R B) (FC : ℤ → Submodule R C)
    (hd : dOut ∘ₗ dIn = 0) (hA : Antitone FA) (hB : Antitone FB) (hC : Antitone FC) {p₀ p₁ : ℤ}
    (hA₀ : ∀ p ≤ p₀, FA p = FA p₀) (hC₁ : FC p₁ = ⊥) (p : ℤ) :
    ∃ e : pageInfty dIn dOut FA FB FC p ≃ₗ[R]
        (↥(FB p ⊓ LinearMap.ker dOut) ⧸ ((FB (p + 1) ⊓ LinearMap.ker dOut) ⊔
          (FB p ⊓ (FA p₀).map dIn)).submoduleOf (FB p ⊓ LinearMap.ker dOut)),
      ∀ (x : ↥(⨅ r : ℕ, (cycles dOut FB FC r p ⊔ FB (p + 1)))) (y : ↥(FB p ⊓ LinearMap.ker dOut)),
        (x : B) = y → e (Submodule.Quotient.mk x) = Submodule.Quotient.mk y := by
  have hI : FB p ⊓ (FA p₀).map dIn ≤ FB p ⊓ LinearMap.ker dOut := by
    refine inf_le_inf_left _ ?_
    rintro _ ⟨a, -, rfl⟩
    exact LinearMap.congr_fun hd a
  refine exists_subquotient_sup_equiv hI (iInf_cycles_sup_eq dOut FB FC hC hC₁ p) ?_ ?_
  · rw [iSup_map_cycles_eq_inf_map dIn FA FB hA hA₀ p]
  · rw [inf_right_comm, inf_eq_right.2 (hB (le_add_of_nonneg_right zero_le_one))]

/-- For filtrations of finite length the spectral sequence stops: if the filtrations of a complex
decrease, are constant below `p₀` and vanish at `p₁`, then for `r ≥ p₁ - p₀` every term `E_r^p` is
isomorphic to the limit term `E_∞^p`. -/
theorem nonempty_page_equiv_pageInfty_of_le (dIn : A →ₗ[R] B) (dOut : B →ₗ[R] C)
    (FA : ℤ → Submodule R A) (FB : ℤ → Submodule R B) (FC : ℤ → Submodule R C)
    (hd : dOut ∘ₗ dIn = 0) (hA : Antitone FA) (hB : Antitone FB) (hC : Antitone FC) {p₀ p₁ : ℤ}
    (hA₀ : ∀ p ≤ p₀, FA p = FA p₀) (hB₀ : ∀ p ≤ p₀, FB p = FB p₀)
    (hB₁ : FB p₁ = ⊥) (hC₁ : FC p₁ = ⊥) (r : ℤ) (hr : p₁ - p₀ ≤ r) (p : ℤ) :
    Nonempty (page dIn dOut FA FB FC r p ≃ₗ[R] pageInfty dIn dOut FA FB FC p) := by
  rcases lt_or_ge p p₀ with hp | hp
  · have h : FB p = FB (p + 1) := by rw [hB₀ p hp.le, hB₀ (p + 1) (by omega)]
    have h1 := subsingleton_page_of_eq_succ dIn dOut FA FB FC r p h
    have h2 := subsingleton_pageInfty_of_eq_succ dIn dOut FA FB FC p h
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩
  rcases le_or_gt p₁ p with hp1 | hp1
  · have h : FB p = ⊥ := eq_bot_iff.mpr (hB₁ ▸ hB hp1)
    have h1 := subsingleton_page_of_eq_bot dIn dOut FA FB FC r p h
    have h2 := subsingleton_pageInfty_of_eq_bot dIn dOut FA FB FC p h
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩
  have hCbot : FC (p + r) = ⊥ := eq_bot_iff.mpr (hC₁ ▸ hC (by omega))
  have hAeq : FA (p - r + 1) = FA p₀ := hA₀ _ (by omega)
  obtain ⟨e, -⟩ := exists_pageInfty_equiv_cycles dIn dOut FA FB FC hd hA hB hC hA₀ hC₁ p
  obtain ⟨e'⟩ : Nonempty (page dIn dOut FA FB FC r p ≃ₗ[R]
      (↥(FB p ⊓ LinearMap.ker dOut) ⧸ ((FB (p + 1) ⊓ LinearMap.ker dOut) ⊔
        (FB p ⊓ (FA p₀).map dIn)).submoduleOf (FB p ⊓ LinearMap.ker dOut))) := by
    refine Submodule.nonempty_subquotient_congr ?_ ?_
    · ext z
      rw [mem_cycles, hCbot, Submodule.mem_bot, Submodule.mem_inf, LinearMap.mem_ker]
    · ext y
      rw [mem_boundaries, hCbot, hAeq]
      constructor
      · rintro ⟨a, b, h1, h2, h3, h4, rfl⟩
        exact Submodule.add_mem_sup ⟨h1, LinearMap.mem_ker.mpr ((Submodule.mem_bot R).mp h2)⟩
          ⟨h4, b, h3, rfl⟩
      · intro h
        obtain ⟨a, ha, c, ⟨hc, b, hb, rfl⟩, rfl⟩ := Submodule.mem_sup.mp h
        exact ⟨a, b, ha.1, (Submodule.mem_bot R).mpr (LinearMap.mem_ker.mp ha.2), hb, hc, rfl⟩
  exact ⟨e'.trans e.symm⟩

end Steps

section Bounded

variable {K : Type*} [Field K]
variable {A B C : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
  [AddCommGroup C] [Module K C]

/-- The limit page of a filtered complex of vector spaces whose filtrations have finite length:
if the filtrations decrease, are constant below `p₀` and vanish at `p₁`, then the direct sum
over `p` of the limit terms `E_∞^p` is isomorphic to the homology of the union of the
filtration, the cycles of the union of the middle filtration modulo the image of the union of
the first one. -/
theorem nonempty_directSum_pageInfty_equiv (dIn : A →ₗ[K] B) (dOut : B →ₗ[K] C)
    (FA : ℤ → Submodule K A) (FB : ℤ → Submodule K B) (FC : ℤ → Submodule K C)
    (hd : dOut ∘ₗ dIn = 0) (hA : Antitone FA) (hB : Antitone FB) (hC : Antitone FC) {p₀ p₁ : ℤ}
    (hA₀ : ∀ p ≤ p₀, FA p = FA p₀) (hB₀ : ∀ p ≤ p₀, FB p = FB p₀)
    (hB₁ : FB p₁ = ⊥) (hC₁ : FC p₁ = ⊥) :
    Nonempty ((⨁ p : ℤ, pageInfty dIn dOut FA FB FC p) ≃ₗ[K]
      (↥((⨆ p : ℤ, FB p) ⊓ LinearMap.ker dOut) ⧸
        ((⨆ p : ℤ, FA p).map dIn).submoduleOf ((⨆ p : ℤ, FB p) ⊓ LinearMap.ker dOut))) := by
  classical
  have hAle : ∀ q, FA q ≤ FA p₀ := fun q => by
    rcases le_total q p₀ with h | h
    · exact (hA₀ q h).le
    · exact hA h
  have hBle : ∀ q, FB q ≤ FB p₀ := fun q => by
    rcases le_total q p₀ with h | h
    · exact (hB₀ q h).le
    · exact hB h
  have hAsup : (⨆ p : ℤ, FA p) = FA p₀ := le_antisymm (iSup_le hAle) (le_iSup FA p₀)
  have hBsup : (⨆ p : ℤ, FB p) = FB p₀ := le_antisymm (iSup_le hBle) (le_iSup FB p₀)
  rw [hAsup, hBsup]
  set T : Submodule K B := FB p₀ ⊓ LinearMap.ker dOut with hT
  set D : Submodule K B := (FA p₀).map dIn with hD
  have hZT : ∀ q, FB q ⊓ LinearMap.ker dOut ≤ T := fun q z hz => ⟨hBle q hz.1, hz.2⟩
  let S : ℤ → Submodule K (↥T ⧸ D.submoduleOf T) := fun p =>
    ((FB p ⊓ LinearMap.ker dOut).submoduleOf T).map (D.submoduleOf T).mkQ
  have hS : Antitone S := fun p q hpq =>
    Submodule.map_mono fun z (hz : (z : B) ∈ FB q ⊓ LinearMap.ker dOut) =>
      (⟨hB hpq hz.1, hz.2⟩ : (z : B) ∈ FB p ⊓ LinearMap.ker dOut)
  have hS₀ : ∀ p ≤ p₀, S p = S p₀ := fun p hp => by
    change ((FB p ⊓ LinearMap.ker dOut).submoduleOf T).map (D.submoduleOf T).mkQ =
      ((FB p₀ ⊓ LinearMap.ker dOut).submoduleOf T).map (D.submoduleOf T).mkQ
    rw [hB₀ p hp]
  have hS₁ : S p₁ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro _ ⟨z, hz, rfl⟩
    have hz' : (z : B) ∈ FB p₁ := hz.1
    rw [hB₁, Submodule.mem_bot] at hz'
    have : z = 0 := Subtype.ext hz'
    rw [this, map_zero]
  have hStop : S p₀ = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro y
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ y
    exact ⟨z, z.2, rfl⟩
  obtain ⟨e1⟩ := Submodule.nonempty_directSum_quotient_equiv S hS p₀ p₁ hS₀ hS₁
  have e2 : ↥(S p₀) ≃ₗ[K] (↥T ⧸ D.submoduleOf T) :=
    (LinearEquiv.ofEq _ _ hStop).trans Submodule.topEquiv
  have hgr : ∀ p : ℤ, Nonempty (pageInfty dIn dOut FA FB FC p ≃ₗ[K]
      (↥(S p) ⧸ (S (p + 1)).submoduleOf (S p))) := by
    intro p
    obtain ⟨e3, -⟩ := exists_pageInfty_equiv_cycles dIn dOut FA FB FC hd hA hB hC hA₀ hC₁ p
    let ψ : ↥(FB p ⊓ LinearMap.ker dOut) →ₗ[K] ↥(S p) :=
      ((D.submoduleOf T).mkQ.comp (Submodule.inclusion (hZT p))).codRestrict (S p) (fun z =>
        ⟨Submodule.inclusion (hZT p) z, z.2, rfl⟩)
    let φ : ↥(FB p ⊓ LinearMap.ker dOut) →ₗ[K] (↥(S p) ⧸ (S (p + 1)).submoduleOf (S p)) :=
      (Submodule.mkQ _).comp ψ
    have hsurj : Function.Surjective φ := by
      intro y
      obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      obtain ⟨t, ht, rfl⟩ := hx
      exact ⟨⟨(t : B), ht⟩, rfl⟩
    have hker : LinearMap.ker φ = ((FB (p + 1) ⊓ LinearMap.ker dOut) ⊔
        (FB p ⊓ D)).submoduleOf (FB p ⊓ LinearMap.ker dOut) := by
      ext z
      rw [LinearMap.mem_ker]
      change Submodule.Quotient.mk (ψ z) = 0 ↔
        (z : B) ∈ (FB (p + 1) ⊓ LinearMap.ker dOut) ⊔ (FB p ⊓ D)
      rw [Submodule.Quotient.mk_eq_zero]
      change (D.submoduleOf T).mkQ (Submodule.inclusion (hZT p) z) ∈ S (p + 1) ↔ _
      constructor
      · rintro ⟨t, ht, htz⟩
        have h1 : t - Submodule.inclusion (hZT p) z ∈ D.submoduleOf T := by
          rw [← Submodule.Quotient.eq]
          exact htz
        have h2 : (t : B) - (z : B) ∈ D := h1
        have ht' : (t : B) ∈ FB (p + 1) ⊓ LinearMap.ker dOut := ht
        have h3 : (z : B) = (t : B) + ((z : B) - (t : B)) := by abel
        rw [h3]
        refine Submodule.add_mem_sup ht' ⟨sub_mem z.2.1 (hB (by omega) ht'.1), ?_⟩
        have h4 : (z : B) - (t : B) = -((t : B) - (z : B)) := by abel
        rw [h4]
        exact neg_mem h2
      · intro h
        obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 h
        refine ⟨⟨u, hZT (p + 1) hu⟩, hu, ?_⟩
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
        rw [Submodule.Quotient.eq]
        change u - (z : B) ∈ D
        have h5 : u - (z : B) = -v := by rw [← huv]; abel
        rw [h5]
        exact neg_mem hv.2
    exact ⟨e3.trans ((Submodule.quotEquivOfEq _ _ hker.symm).trans
      (φ.quotKerEquivOfSurjective hsurj))⟩
  exact ⟨(DFinsupp.mapRange.linearEquiv fun p => (hgr p).some).trans (e1.trans e2)⟩

end Bounded

end FilteredComplex
