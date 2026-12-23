/-
Classes in category O and their q-characters.
-/
import Canon.GarsideBaxter.GrothendieckRing
import Canon.Lemmas.GarsideBaxter.QChar.RationalLWeight
import Canon.Lemmas.GarsideBaxter.QChar.StepCharacter

/-!
# Classes and q-characters

The multiplicity of each `L(Ψ)` in an object of category `O` is finite, and the q-character of the
object is the locally finite sum of those of the `L(Ψ)` times the multiplicities.  As the
q-characters of the `L(Ψ)` are unitriangular the class is determined by the q-character, so classes
are additive on exact sequences and the class map is an injective map to `ℰ_ℓ`.

## Main statements

* `GarsideBaxter.QChar.compositionMultiplicity_ne_top`
* `GarsideBaxter.QChar.expansion_grothendieckClass`
* `GarsideBaxter.QChar.grothendieckClass_add_of_exact`
* `GarsideBaxter.QChar.qCharacterHom_injective`
-/

open Module QuantumGroup
open QuantumGroup.QuantumAffine.Borel hiding grothendieckClass
open QuantumGroup.QuantumAffine (borel toLoop phi)
open GarsideBaxter.Borel
open scoped ModuleCat

namespace GarsideBaxter.QChar

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

variable (C q) in
/-- The sum `∑ c Ψ χ_q(L(Ψ))`. -/
noncomputable def expansion (c : (I → PowerSeries ℂ) → ℤ) : (I → PowerSeries ℂ) → ℤ :=
  fun Φ => ∑ᶠ Ψ : I → PowerSeries ℂ, c Ψ * simpleCharacter C q Ψ Φ

variable (C q) in
/-- The functions on ℓ-weights that can be expanded: supported on the ℓ-weights of simple objects,
with finitely many of weight `≥ ω` for each `ω`. -/
noncomputable def admissible : AddSubgroup ((I → PowerSeries ℂ) → ℤ) where
  carrier := {c | (∀ Ψ, c Ψ ≠ 0 →
      ∃ L : ModuleCat.{0} (borel C q), IsCategoryO C q L ∧ IsSimpleOfLWeight C q L Ψ) ∧
    ∀ ω, {Ψ | c Ψ ≠ 0 ∧ AboveAt C q ω Ψ}.Finite}
  zero_mem' := ⟨fun _ h => absurd rfl h, fun _ => Set.finite_empty.subset fun _ h => absurd rfl h.1⟩
  add_mem' := by
    rintro c d ⟨hc, hcf⟩ ⟨hd, hdf⟩
    have key : ∀ Ψ, (c + d) Ψ ≠ 0 → c Ψ ≠ 0 ∨ d Ψ ≠ 0 := fun Ψ h => by
      by_contra hn
      push Not at hn
      exact h (by simp [hn.1, hn.2])
    exact ⟨fun Ψ h => (key Ψ h).elim (hc Ψ) (hd Ψ), fun ω => ((hcf ω).union (hdf ω)).subset
      fun Ψ h => (key Ψ h.1).imp (fun h' => ⟨h', h.2⟩) fun h' => ⟨h', h.2⟩⟩
  neg_mem' := by
    rintro c ⟨hc, hcf⟩
    exact ⟨fun Ψ h => hc Ψ (by simpa using h),
      fun ω => (hcf ω).subset fun Ψ h => ⟨by simpa using h.1, h.2⟩⟩

/-- A finitely supported function on the ℓ-weights of simple objects is admissible. -/
theorem mem_admissible_of_finset {c : (I → PowerSeries ℂ) → ℤ}
    {F : Finset (I → PowerSeries ℂ)} (hF : ∀ Ψ, c Ψ ≠ 0 → Ψ ∈ F)
    (hex : ∀ Ψ ∈ F, ∃ L : ModuleCat.{0} (borel C q), IsCategoryO C q L ∧
      IsSimpleOfLWeight C q L Ψ) : c ∈ admissible C q :=
  ⟨fun Ψ h => hex Ψ (hF Ψ h), fun _ => F.finite_toSet.subset fun Ψ h => hF Ψ h.1⟩

variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
include hC hind hq

/-- An `L(Ψ)` whose q-character is nonzero at `Φ` has weight `≥` that of `Φ`. -/
theorem aboveAt_of_simpleCharacter_ne_zero {Ψ Φ : I → PowerSeries ℂ}
    (h : simpleCharacter C q Ψ Φ ≠ 0) :
    ∃ ω : I → ℂˣ, (∀ i, PowerSeries.constantCoeff (Φ i) = (ω i : ℂ)) ∧ AboveAt C q ω Ψ := by
  obtain ⟨μ, ν, hμ, hν, hle, -⟩ := simpleCharacter_ne_zero hC hind hq h
  exact ⟨ν, hν, μ, hle, hμ⟩

/-- The sum defining `expansion` is finite. -/
theorem finite_support_expansion {c : (I → PowerSeries ℂ) → ℤ} (hc : c ∈ admissible C q)
    (Φ : I → PowerSeries ℂ) :
    (Function.support fun Ψ => c Ψ * simpleCharacter C q Ψ Φ).Finite := by
  by_cases h : ∃ ω : I → ℂˣ, ∀ i, PowerSeries.constantCoeff (Φ i) = (ω i : ℂ)
  · obtain ⟨ω, hω⟩ := h
    refine (hc.2 ω).subset fun Ψ hΨ => ?_
    rw [Function.mem_support, mul_ne_zero_iff] at hΨ
    obtain ⟨ω', hω', hab⟩ := aboveAt_of_simpleCharacter_ne_zero hC hind hq hΨ.2
    obtain rfl := weight_unique hω hω'
    exact ⟨hΨ.1, hab⟩
  · refine Set.finite_empty.subset fun Ψ hΨ => h ?_
    rw [Function.mem_support, mul_ne_zero_iff] at hΨ
    obtain ⟨ω, hω, -⟩ := aboveAt_of_simpleCharacter_ne_zero hC hind hq hΨ.2
    exact ⟨ω, hω⟩

/-- The expansion is additive. -/
theorem expansion_add {c d : (I → PowerSeries ℂ) → ℤ} (hc : c ∈ admissible C q)
    (hd : d ∈ admissible C q) : expansion C q (c + d) = expansion C q c + expansion C q d := by
  funext Φ
  simp only [expansion, Pi.add_apply, add_mul]
  exact finsum_add_distrib (finite_support_expansion hC hind hq hc Φ)
    (finite_support_expansion hC hind hq hd Φ)

omit hC hind hq in
/-- The expansion of the opposite function. -/
theorem expansion_neg (c : (I → PowerSeries ℂ) → ℤ) :
    expansion C q (-c) = -expansion C q c := by
  funext Φ
  simp only [expansion, Pi.neg_apply, neg_mul]
  exact finsum_neg_distrib _

omit hC hind hq in
/-- The expansion of zero. -/
theorem expansion_zero : expansion C q (0 : (I → PowerSeries ℂ) → ℤ) = 0 := by
  funext Φ
  simp [expansion]

/-- **Unitriangularity makes expansions unique**, weight by weight. -/
theorem eq_zero_of_expansion_eq_zero {c : (I → PowerSeries ℂ) → ℤ} (hc : c ∈ admissible C q)
    {ω : I → ℂˣ} (h : ∀ Φ, AboveAt C q ω Φ → expansion C q c Φ = 0) {Ψ : I → PowerSeries ℂ}
    (hΨ : AboveAt C q ω Ψ) : c Ψ = 0 := by
  classical
  by_contra hne
  set F := (hc.2 ω).toFinset
  obtain ⟨Ψ₁, hΨ₁, hmin⟩ := Finset.exists_min_image F
    (fun Θ => (F.filter fun Θ' => ∀ ν : I → ℂˣ,
      (∀ i, PowerSeries.constantCoeff (Θ i) = (ν i : ℂ)) → AboveAt C q ν Θ').card)
    ⟨Ψ, (Set.Finite.mem_toFinset _).2 ⟨hne, hΨ⟩⟩
  obtain ⟨hc₁, hω₁⟩ := (Set.Finite.mem_toFinset _).1 hΨ₁
  obtain ⟨ν₁, hων, hν₁⟩ := hω₁
  have h1 := h Ψ₁ ⟨ν₁, hων, hν₁⟩
  rw [expansion, finsum_eq_single _ Ψ₁ ?_,
    simpleCharacter_self hC hind hq (hc.1 _ hc₁), mul_one] at h1
  · exact hc₁ h1
  intro Θ hΘ
  by_contra h0
  rw [mul_eq_zero, not_or] at h0
  obtain ⟨μ, ν, hμ, hν, hle, heq⟩ := simpleCharacter_ne_zero hC hind hq h0.2
  obtain rfl := weight_unique hν₁ hν
  have hlt : ν₁ ≠ μ := fun e => hΘ (heq e).symm
  have hΘF : Θ ∈ F := (Set.Finite.mem_toFinset _).2 ⟨h0.1, μ, hων.trans hle, hμ⟩
  refine (hmin Θ hΘF).not_gt (Finset.card_lt_card ⟨fun Θ' hΘ' => ?_, fun hsub => ?_⟩)
  · rw [Finset.mem_filter] at hΘ' ⊢
    obtain ⟨ρ, hμρ, hρ⟩ := hΘ'.2 μ hμ
    exact ⟨hΘ'.1, fun ν' hν' => weight_unique hν₁ hν' ▸ ⟨ρ, hle.trans hμρ, hρ⟩⟩
  · have hmem : Ψ₁ ∈ F.filter fun Θ' => ∀ ν : I → ℂˣ,
        (∀ i, PowerSeries.constantCoeff (Ψ₁ i) = (ν i : ℂ)) → AboveAt C q ν Θ' :=
      Finset.mem_filter.2 ⟨hΨ₁, fun ν' hν' => ⟨ν', Below.refl ν', hν'⟩⟩
    obtain ⟨ρ, hμρ, hρ⟩ := (Finset.mem_filter.1 (hsub hmem)).2 μ hμ
    obtain rfl := weight_unique hν₁ hρ
    exact hlt (hle.antisymm hC hq hμρ)

/-- **Expansions are unique.** -/
theorem eq_of_expansion_eq {c d : (I → PowerSeries ℂ) → ℤ} (hc : c ∈ admissible C q)
    (hd : d ∈ admissible C q) (h : expansion C q c = expansion C q d) : c = d := by
  funext Ψ
  by_cases hex : c Ψ ≠ 0 ∨ d Ψ ≠ 0
  · obtain ⟨L, hL, hLΨ⟩ := hex.elim (hc.1 Ψ) (hd.1 Ψ)
    have := GarsideBaxter.Borel.nontrivial_of_isSimpleOfLWeight hLΨ
    obtain ⟨ω, -, -, -, hω, -⟩ := exists_highestVector hC hind hq hLΨ.2
    refine sub_eq_zero.1 (eq_zero_of_expansion_eq_zero hC hind hq (sub_mem hc hd) (ω := ω)
      (fun Φ _ => ?_) ⟨ω, Below.refl ω, fun i => (hω i).symm⟩)
    rw [sub_eq_add_neg, expansion_add hC hind hq hc (neg_mem hd), expansion_neg, h,
      add_neg_cancel, Pi.zero_apply]
  · push Not at hex
    rw [hex.1, hex.2]

omit hC hind hq in
/-- The q-characters of simple objects are nonnegative. -/
theorem simpleCharacter_nonneg (Ψ Φ : I → PowerSeries ℂ) : 0 ≤ simpleCharacter C q Ψ Φ := by
  rw [simpleCharacter]
  split_ifs
  exacts [Int.natCast_nonneg _, le_rfl]

section LocalMultiplicity

variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module (borel C q) V]
  [IsScalarTower ℂ (borel C q) V]

/-- **Local multiplicities.** Above a weight `ω` the q-character of an object of category `O` is
the expansion of a nonnegative function, which some chain of submodules attains. -/
theorem exists_localMultiplicity (hV : IsCategoryO C q V) (ω : I → ℂˣ) :
    ∃ c : (I → PowerSeries ℂ) → ℤ, c ∈ admissible C q ∧ (∀ Ψ, 0 ≤ c Ψ) ∧
      (∀ Ψ, c Ψ ≠ 0 → AboveAt C q ω Ψ) ∧
      (∀ Φ, AboveAt C q ω Φ →
        GarsideBaxter.Borel.qCharacter C q V Φ = expansion C q c Φ) ∧
      ∃ s : LTSeries (Submodule (borel C q) V), ∀ Ψ, AboveAt C q ω Ψ →
        c Ψ = ({r : Fin s.length | IsSimpleOfLWeight C q
          (↥(s r.succ) ⧸ (s r.castSucc).submoduleOf (s r.succ)) Ψ}.ncard : ℤ) := by
  classical
  obtain ⟨s, F, hF, hall, hsum⟩ := exists_series_multiplicity hC hind hq hV ω
  set c : (I → PowerSeries ℂ) → ℤ := fun Ψ => if Ψ ∈ F then ({r : Fin s.length |
    IsSimpleOfLWeight C q (↥(s r.succ) ⧸ (s r.castSucc).submoduleOf (s r.succ)) Ψ}.ncard : ℤ)
      else 0
  have hc : ∀ Ψ, c Ψ ≠ 0 → Ψ ∈ F := fun Ψ h => by
    by_contra hn
    exact h (if_neg hn)
  refine ⟨c, mem_admissible_of_finset hc fun Ψ h => (hF Ψ h).2, fun Ψ => ?_,
    fun Ψ h => (hF Ψ (hc Ψ h)).1, fun Φ hΦ => ?_, s, fun Ψ hΨ => ?_⟩
  · dsimp only [c]
    split_ifs
    exacts [Int.natCast_nonneg _, le_rfl]
  · rw [hsum Φ hΦ, expansion, finsum_eq_sum_of_support_subset (s := F) _ fun Ψ h =>
      hc Ψ (left_ne_zero_of_mul h)]
    exact Finset.sum_congr rfl fun Ψ hΨ => by rw [show c Ψ = _ from if_pos hΨ]
  · dsimp only [c]
    split_ifs with h
    · rfl
    · rw [eq_comm, Nat.cast_eq_zero, Set.ncard_eq_zero]
      exact Set.eq_empty_iff_forall_notMem.2 fun r hr => h (hall r Ψ hΨ hr)

/-- A chain has at most as many steps `L(Ψ)` as the local multiplicity. -/
theorem ncard_le_localMultiplicity (hV : IsCategoryO C q V) {ω : I → ℂˣ}
    {c : (I → PowerSeries ℂ) → ℤ} (hc : c ∈ admissible C q)
    (hexp : ∀ Φ, AboveAt C q ω Φ → GarsideBaxter.Borel.qCharacter C q V Φ = expansion C q c Φ)
    {Ψ : I → PowerSeries ℂ} (hΨ : AboveAt C q ω Ψ) (s : LTSeries (Submodule (borel C q) V)) :
    ({r : Fin s.length | IsSimpleOfLWeight C q
      (↥(s r.succ) ⧸ (s r.castSucc).submoduleOf (s r.succ)) Ψ}.ncard : ℤ) ≤ c Ψ := by
  classical
  have hO : ∀ r : Fin s.length, IsCategoryO C q
      (↥(s r.succ) ⧸ (s r.castSucc).submoduleOf (s r.succ)) :=
    fun r => isCategoryO_subquotient hV _ _
  obtain ⟨a, ha, ha0, -, haexp, -⟩ := exists_localMultiplicity hC hind hq
    (isCategoryO_of_injective hV s.head.injective_subtype) ω
  obtain ⟨b, hb, hb0, -, hbexp, -⟩ := exists_localMultiplicity hC hind hq
    (isCategoryO_of_surjective hV (f := s.last.mkQ) (Submodule.mkQ_surjective _)) ω
  choose m hm hm0 _hmabove hmexp _hms using fun r => exists_localMultiplicity hC hind hq (hO r) ω
  -- a simple step counts once
  have hone : ∀ r, IsSimpleOfLWeight C q
      (↥(s r.succ) ⧸ (s r.castSucc).submoduleOf (s r.succ)) Ψ → 1 ≤ m r Ψ := by
    intro r hr
    have hex := exists_moduleCat (hO r) hr
    have hδ : (fun Θ => if Θ = Ψ then (1 : ℤ) else 0) ∈ admissible C q :=
      mem_admissible_of_finset (F := {Ψ}) (fun Θ h => by simpa using h)
        fun Θ h => Finset.mem_singleton.1 h ▸ hex
    have h : (if Ψ = Ψ then (1 : ℤ) else 0) = m r Ψ := by
      refine sub_eq_zero.1 (eq_zero_of_expansion_eq_zero hC hind hq (sub_mem hδ (hm r)) (ω := ω)
        (fun Φ hΦ => ?_) hΨ)
      rw [sub_eq_add_neg, expansion_add hC hind hq hδ (neg_mem (hm r)), expansion_neg,
        Pi.add_apply, Pi.neg_apply, ← hmexp r Φ hΦ, expansion,
        finsum_eq_single _ Ψ fun Θ h => by simp [h]]
      simp [simpleCharacter_eq hC hind hq (hO r) hr hex]
    rw [if_pos rfl] at h
    exact h.le
  have hsum : ∀ t : Finset (Fin s.length), (∑ r ∈ t, m r) ∈ admissible C q ∧
      expansion C q (∑ r ∈ t, m r) = ∑ r ∈ t, expansion C q (m r) := by
    intro t
    induction t using Finset.induction with
    | empty => exact ⟨zero_mem _, expansion_zero⟩
    | insert r t hr ih =>
      rw [Finset.sum_insert hr, Finset.sum_insert hr]
      exact ⟨add_mem (hm r) ih.1, by rw [expansion_add hC hind hq (hm r) ih.1, ih.2]⟩
  obtain ⟨hS, hSexp⟩ := hsum Finset.univ
  have htot := add_mem (add_mem ha hS) hb
  have heq : (a + ∑ r, m r + b) Ψ = c Ψ := by
    refine sub_eq_zero.1 (eq_zero_of_expansion_eq_zero hC hind hq (sub_mem htot hc) (ω := ω)
      (fun Φ hΦ => ?_) hΨ)
    rw [sub_eq_add_neg, expansion_add hC hind hq htot (neg_mem hc), expansion_neg,
      expansion_add hC hind hq (add_mem ha hS) hb, expansion_add hC hind hq ha hS, hSexp]
    have h := congrFun (qCharacter_eq_sum_steps hC hind hq hV s) Φ
    simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_apply] at h ⊢
    rw [← haexp Φ hΦ, ← hbexp Φ hΦ, ← hexp Φ hΦ,
      Finset.sum_congr rfl fun r _ => (hmexp r Φ hΦ).symm, ← h, add_neg_cancel]
  have hcount : (∑ r : Fin s.length, if IsSimpleOfLWeight C q
      (↥(s r.succ) ⧸ (s r.castSucc).submoduleOf (s r.succ)) Ψ then (1 : ℤ) else 0) ≤ c Ψ := by
    rw [← heq]
    simp only [Pi.add_apply, Finset.sum_apply]
    have h := Finset.sum_le_sum (s := Finset.univ) fun r (_ : r ∈ Finset.univ) =>
      show (if IsSimpleOfLWeight C q (↥(s r.succ) ⧸ (s r.castSucc).submoduleOf (s r.succ)) Ψ
        then (1 : ℤ) else 0) ≤ m r Ψ by
        split_ifs with h
        exacts [hone r h, hm0 r Ψ]
    linarith [ha0 Ψ, hb0 Ψ]
  rwa [Finset.sum_boole, ← Set.toFinset_ofPred, ← Set.ncard_eq_toFinset_card'] at hcount

end LocalMultiplicity

variable {V : ModuleCat.{0} (borel C q)} (hV : IsCategoryO C q V)

omit hC hind hq in
/-- A nonzero multiplicity is attained by a chain. -/
theorem exists_of_compositionMultiplicity_ne_zero {Ψ : I → PowerSeries ℂ}
    (h : compositionMultiplicity C q V Ψ ≠ 0) :
    ∃ (s : LTSeries (Submodule (borel C q) V)) (r : Fin s.length), IsSimpleOfLWeight C q
      (↥(s r.succ) ⧸ (s r.castSucc).submoduleOf (s r.succ)) Ψ := by
  by_contra hn
  push Not at hn
  refine h (ENat.iSup_eq_zero.2 fun s => ?_)
  rw [Nat.cast_eq_zero, Set.ncard_eq_zero]
  exact Set.eq_empty_iff_forall_notMem.2 (hn s)

include hV

/-- **The multiplicity above `ω` is the local one.** -/
theorem exists_localMultiplicity_eq (ω : I → ℂˣ) :
    ∃ c : (I → PowerSeries ℂ) → ℤ, c ∈ admissible C q ∧
      (∀ Ψ, c Ψ ≠ 0 → AboveAt C q ω Ψ) ∧
      (∀ Φ, AboveAt C q ω Φ →
        GarsideBaxter.Borel.qCharacter C q V Φ = expansion C q c Φ) ∧
      ∀ Ψ, AboveAt C q ω Ψ → compositionMultiplicity C q V Ψ = ((c Ψ).toNat : ℕ∞) ∧
        grothendieckClass C q V Ψ = c Ψ := by
  obtain ⟨c, hc, hc0, habove, hexp, s, hs⟩ := exists_localMultiplicity hC hind hq hV ω
  refine ⟨c, hc, habove, hexp, fun Ψ hΨ => ?_⟩
  have hm : compositionMultiplicity C q V Ψ = ((c Ψ).toNat : ℕ∞) := by
    refine le_antisymm (iSup_le fun t => Nat.cast_le.2 ?_) (le_iSup_of_le s ?_)
    · have := ncard_le_localMultiplicity hC hind hq hV hc hexp hΨ t
      omega
    · rw [hs Ψ hΨ, Int.toNat_natCast]
  exact ⟨hm, by rw [grothendieckClass, hm, ENat.toNat_natCast, Int.toNat_of_nonneg (hc0 Ψ)]⟩

/-- **Multiplicities in category `O` are finite.** -/
theorem compositionMultiplicity_ne_top (Ψ : I → PowerSeries ℂ) :
    compositionMultiplicity C q V Ψ ≠ ⊤ := by
  intro htop
  obtain ⟨s, r, hr⟩ := exists_of_compositionMultiplicity_ne_zero
    (V := V) (Ψ := Ψ) (by rw [htop]; exact ENat.top_ne_zero)
  have := GarsideBaxter.Borel.nontrivial_of_isSimpleOfLWeight hr
  obtain ⟨ν, -, -, -, hν, -⟩ := exists_highestVector hC hind hq hr.2
  obtain ⟨c, -, -, -, h⟩ := exists_localMultiplicity_eq hC hind hq hV ν
  rw [(h Ψ ⟨ν, Below.refl ν, fun i => (hν i).symm⟩).1] at htop
  exact ENat.natCast_ne_top _ htop

/-- **The class of an object can be expanded.** -/
theorem grothendieckClass_mem_admissible : grothendieckClass C q V ∈ admissible C q := by
  refine ⟨fun Ψ h => ?_, fun ω => ?_⟩
  · obtain ⟨s, r, hr⟩ := exists_of_compositionMultiplicity_ne_zero (V := V) (Ψ := Ψ)
      fun h0 => h (by rw [grothendieckClass, h0]; rfl)
    exact exists_moduleCat (isCategoryO_subquotient hV _ _) hr
  · obtain ⟨c, hc, -, -, h⟩ := exists_localMultiplicity_eq hC hind hq hV ω
    exact (hc.2 ω).subset fun Ψ hΨ => ⟨(h Ψ hΨ.2).2 ▸ hΨ.1, hΨ.2⟩

/-- **The q-character is the expansion of the class.** -/
theorem expansion_grothendieckClass :
    expansion C q (grothendieckClass C q V) = GarsideBaxter.Borel.qCharacter C q V := by
  funext Φ
  by_cases hΦ : ∃ ω : I → ℂˣ, ∀ i, PowerSeries.constantCoeff (Φ i) = (ω i : ℂ)
  · obtain ⟨ω, hω⟩ := hΦ
    obtain ⟨c, -, -, hexp, h⟩ := exists_localMultiplicity_eq hC hind hq hV ω
    rw [hexp Φ ⟨ω, Below.refl ω, hω⟩]
    refine finsum_congr fun Ψ => ?_
    by_cases h0 : simpleCharacter C q Ψ Φ = 0
    · rw [h0, mul_zero, mul_zero]
    · obtain ⟨ω', hω', hab⟩ := aboveAt_of_simpleCharacter_ne_zero hC hind hq h0
      obtain rfl := weight_unique hω hω'
      rw [(h Ψ hab).2]
  · have h0 : ∀ Ψ, grothendieckClass C q V Ψ * simpleCharacter C q Ψ Φ = 0 := fun Ψ => by
      by_contra h
      obtain ⟨ω, hω, -⟩ :=
        aboveAt_of_simpleCharacter_ne_zero hC hind hq (right_ne_zero_of_mul h)
      exact hΦ ⟨ω, hω⟩
    rw [expansion, finsum_congr h0, finsum_zero, GarsideBaxter.Borel.qCharacter]
    by_cases hb : lWeightSpace C q V Φ = ⊥
    · rw [hb, finrank_bot, Nat.cast_zero]
    · obtain ⟨ω, hω, -⟩ := exists_weight_of_lWeightSpace_ne_bot
        (fun i m => GarsideBaxter.Borel.phi_mem_borel hC hind hq i m) hV hb
      exact absurd ⟨ω, hω⟩ hΦ

/-- An ℓ-weight of nonzero multiplicity occurs in the q-character. -/
theorem qCharacter_ne_zero_of_grothendieckClass_ne_zero {Ψ : I → PowerSeries ℂ}
    (h : grothendieckClass C q V Ψ ≠ 0) : GarsideBaxter.Borel.qCharacter C q V Ψ ≠ 0 := by
  have hadm := grothendieckClass_mem_admissible hC hind hq hV
  rw [← expansion_grothendieckClass hC hind hq hV, expansion]
  refine (lt_of_lt_of_le ?_ (single_le_finsum Ψ (finite_support_expansion hC hind hq hadm Ψ)
    fun Θ => mul_nonneg (Int.natCast_nonneg _) (simpleCharacter_nonneg Θ Ψ))).ne'
  rw [simpleCharacter_self hC hind hq (hadm.1 Ψ h), mul_one]
  exact lt_of_le_of_ne (Int.natCast_nonneg _) (Ne.symm h)

/-- The class is determined by the q-character. -/
theorem grothendieckClass_eq_of_qCharacter_eq {W : ModuleCat.{0} (borel C q)} (hW : IsCategoryO C q
    W)
    (h : GarsideBaxter.Borel.qCharacter C q V = GarsideBaxter.Borel.qCharacter C q W) :
    grothendieckClass C q V = grothendieckClass C q W :=
  eq_of_expansion_eq hC hind hq (grothendieckClass_mem_admissible hC hind hq hV)
    (grothendieckClass_mem_admissible hC hind hq hW)
    (by rw [expansion_grothendieckClass hC hind hq hV, expansion_grothendieckClass hC hind hq hW,
        h])

/-- **Classes are additive on short exact sequences.** -/
theorem grothendieckClass_add_of_exact {N P : ModuleCat.{0} (borel C q)} (f : N →ₗ[borel C q] V)
    (g : V →ₗ[borel C q] P) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hex : Function.Exact f g) : grothendieckClass C q V = grothendieckClass C q N +
        grothendieckClass C q P := by
  have hN : IsCategoryO C q N := isCategoryO_of_injective hV hf
  have hP : IsCategoryO C q P := isCategoryO_of_surjective hV hg
  refine eq_of_expansion_eq hC hind hq (grothendieckClass_mem_admissible hC hind hq hV)
    (add_mem (grothendieckClass_mem_admissible hC hind hq hN) (grothendieckClass_mem_admissible hC
        hind hq hP)) ?_
  rw [expansion_grothendieckClass hC hind hq hV, expansion_add hC hind hq
    (grothendieckClass_mem_admissible hC hind hq hN) (grothendieckClass_mem_admissible hC hind hq
        hP),
    expansion_grothendieckClass hC hind hq hN, expansion_grothendieckClass hC hind hq hP]
  exact qCharacter_add_of_exact (fun i m => GarsideBaxter.Borel.phi_mem_borel hC hind hq i m)
    hV f g hf hg hex

/-- **The class of `L(Ψ)` is `[Ψ]`.** -/
theorem grothendieckClass_simple {Ψ : I → PowerSeries ℂ} (hΨ : IsSimpleOfLWeight C q V Ψ) :
    grothendieckClass C q V = lClass Ψ := by
  classical
  refine eq_of_expansion_eq hC hind hq (grothendieckClass_mem_admissible hC hind hq hV)
    (mem_admissible_of_finset (F := {Ψ}) (fun Θ h => by simpa [lClass] using h)
      fun Θ h => Finset.mem_singleton.1 h ▸ ⟨V, hV, hΨ⟩) ?_
  rw [expansion_grothendieckClass hC hind hq hV]
  funext Φ
  rw [expansion, finsum_eq_single _ Ψ fun Θ h => by simp [lClass, h]]
  simp [lClass, simpleCharacter_eq hC hind hq hV hΨ ⟨V, hV, hΨ⟩]

omit hV

/-- The classes of the Grothendieck ring can be expanded. -/
theorem grothendieckGroup_le_admissible : grothendieckGroup C q ≤ admissible C q :=
  (AddSubgroup.closure_le _).2 <| by
    rintro _ ⟨W, hW, rfl⟩
    exact grothendieckClass_mem_admissible hC hind hq hW

/-- The expansion of a class lies in `ℰ_ℓ`. -/
theorem expansion_mem_lCharacterGroup {x : (I → PowerSeries ℂ) → ℤ}
    (hx : x ∈ grothendieckGroup C q) : expansion C q x ∈ lCharacterGroup C q := by
  have hle := grothendieckGroup_le_admissible hC hind hq
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨W, hW, rfl⟩ := hx
    rw [expansion_grothendieckClass hC hind hq hW]
    exact qCharacter_mem_lCharacterGroup
      (fun i m => GarsideBaxter.Borel.phi_mem_borel hC hind hq i m) hW
      fun Θ hΘ => isRationalLWeight_of_lWeightSpace_ne_bot hC hind hq hW hΘ
  | zero => rw [expansion_zero]; exact zero_mem _
  | add x y hx hy ihx ihy =>
    rw [expansion_add hC hind hq (hle hx) (hle hy)]
    exact add_mem ihx ihy
  | neg x _ ih => rw [expansion_neg]; exact neg_mem ih

/-- The map `[V] ↦ χ_q(V)` of the Grothendieck group to `ℰ_ℓ`. -/
noncomputable def qCharacterHom : grothendieckGroup C q →+ lCharacterGroup C q :=
  AddMonoidHom.mk' (fun x => ⟨expansion C q x, expansion_mem_lCharacterGroup hC hind hq x.2⟩)
    fun x y => Subtype.ext (expansion_add hC hind hq
      (grothendieckGroup_le_admissible hC hind hq x.2)
      (grothendieckGroup_le_admissible hC hind hq y.2))

/-- Its values. -/
theorem qCharacterHom_grothendieckClass {W : ModuleCat.{0} (borel C q)} (hW : IsCategoryO C q W)
    (h : grothendieckClass C q W ∈ grothendieckGroup C q) :
    (qCharacterHom hC hind hq ⟨_, h⟩ : (I → PowerSeries ℂ) → ℤ) =
      GarsideBaxter.Borel.qCharacter C q W :=
  expansion_grothendieckClass hC hind hq hW

/-- **The q-character is injective on the Grothendieck group.** -/
theorem qCharacterHom_injective : Function.Injective (qCharacterHom hC hind hq) := fun x y h =>
  Subtype.ext (eq_of_expansion_eq hC hind hq (grothendieckGroup_le_admissible hC hind hq x.2)
    (grothendieckGroup_le_admissible hC hind hq y.2) (congrArg Subtype.val h))

end GarsideBaxter.QChar
