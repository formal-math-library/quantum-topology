/-
The q-character of an object of category O through a chain of submodules.
-/
import Canon.Lemmas.GarsideBaxter.QChar.LocalSeries
import Canon.Lemmas.GarsideBaxter.QChar.SimpleCharacter

/-!
# The q-character through a chain of submodules

The q-character of an object of category `O` is the sum of those of the steps of a chain of
submodules.  Along a local series at `ω` only the simple steps count at the ℓ-weights of weight
`≥ ω`.

## Main statements

* `GarsideBaxter.QChar.qCharacter_eq_sum_steps`
* `GarsideBaxter.QChar.exists_series_multiplicity`
-/

open Module QuantumGroup QuantumGroup.QuantumAffine.Borel
open QuantumGroup.QuantumAffine (borel toLoop phi)
open GarsideBaxter.Borel
open scoped ModuleCat

namespace GarsideBaxter.QChar

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- Being the simple module of a highest ℓ-weight is invariant under isomorphisms. -/
theorem isSimpleOfLWeight_congr {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [Module (borel C q) V] [IsScalarTower ℂ (borel C q) V] [AddCommGroup W] [Module ℂ W]
    [Module (borel C q) W] [IsScalarTower ℂ (borel C q) W] (e : V ≃ₗ[borel C q] W)
    {Ψ : I → PowerSeries ℂ} (h : IsSimpleOfLWeight C q V Ψ) : IsSimpleOfLWeight C q W Ψ := by
  have := GarsideBaxter.Borel.nontrivial_of_isSimpleOfLWeight h
  obtain ⟨hs, hh⟩ := h
  obtain ⟨v, hv0, hspan, he, hφ⟩ := GarsideBaxter.Borel.exists_generator hh
  refine ⟨IsSimpleModule.congr e.symm, GarsideBaxter.Borel.isHighestLWeight_of_generator
    (fun h => hv0 (e.injective (h.trans (map_zero e).symm))) ?_
    (fun i => by rw [← map_smul, he, map_zero]) fun i m => ?_⟩
  · refine eq_top_iff.2 fun w _ => Submodule.mem_span_singleton.2 ?_
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1
      (hspan ▸ Submodule.mem_top : e.symm w ∈ Submodule.span (borel C q) {v})
    exact ⟨b, by rw [← map_smul, hb, e.apply_symm_apply]⟩
  · obtain ⟨hm, hval⟩ := hφ i m
    exact ⟨hm, by rw [← map_smul, hval]; exact e.toLinearMap.map_smul_of_tower _ v⟩

/-- A simple object of `O` on a type of the lowest universe is, up to isomorphism, one of
`ModuleCat`. -/
theorem exists_moduleCat {V : Type} [AddCommGroup V] [Module ℂ V] [Module (borel C q) V]
    [IsScalarTower ℂ (borel C q) V] (hV : IsCategoryO C q V) {Ψ : I → PowerSeries ℂ}
    (h : IsSimpleOfLWeight C q V Ψ) :
    ∃ L : ModuleCat.{0} (borel C q), IsCategoryO C q L ∧ IsSimpleOfLWeight C q L Ψ := by
  suffices key : ∀ (L : ModuleCat.{0} (borel C q)) (_ : V ≃ₗ[borel C q] L),
      IsCategoryO C q L ∧ IsSimpleOfLWeight C q L Ψ from
    ⟨_, key (ModuleCat.of (borel C q) V) (LinearEquiv.refl _ _)⟩
  intro L e
  exact ⟨isCategoryO_of_surjective hV (f := e.toLinearMap) e.surjective,
    isSimpleOfLWeight_congr e h⟩

variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module (borel C q) V]
  [IsScalarTower ℂ (borel C q) V]
variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
include hC hind hq

/-- The q-character of a submodule and of a smaller one. -/
theorem qCharacter_submodule (hV : IsCategoryO C q V) {N P : Submodule (borel C q) V}
    (h : N ≤ P) :
    GarsideBaxter.Borel.qCharacter C q P = GarsideBaxter.Borel.qCharacter C q N +
      GarsideBaxter.Borel.qCharacter C q (↥P ⧸ N.submoduleOf P) :=
  qCharacter_add_of_exact (fun i m => phi_mem_borel hC hind hq i m)
    (isCategoryO_of_injective hV P.injective_subtype) (Submodule.inclusion h)
    (N.submoduleOf P).mkQ (Submodule.inclusion_injective h) (Submodule.mkQ_surjective _)
    (LinearMap.exact_iff.2 (by rw [Submodule.ker_mkQ, Submodule.range_inclusion]; rfl))

/-- **The q-character is the sum over the steps of a chain**, with the two ends. -/
theorem qCharacter_eq_sum_steps (hV : IsCategoryO C q V)
    (s : LTSeries (Submodule (borel C q) V)) :
    GarsideBaxter.Borel.qCharacter C q V = GarsideBaxter.Borel.qCharacter C q s.head +
      ∑ r : Fin s.length, GarsideBaxter.Borel.qCharacter C q
        (↥(s r.succ) ⧸ (s r.castSucc).submoduleOf (s r.succ)) +
      GarsideBaxter.Borel.qCharacter C q (V ⧸ s.last) := by
  have hlast : GarsideBaxter.Borel.qCharacter C q V = GarsideBaxter.Borel.qCharacter C q s.last +
      GarsideBaxter.Borel.qCharacter C q (V ⧸ s.last) :=
    qCharacter_add_of_exact (fun i m => phi_mem_borel hC hind hq i m) hV s.last.subtype
      s.last.mkQ s.last.injective_subtype (Submodule.mkQ_surjective _)
      (LinearMap.exact_iff.2 (by rw [Submodule.ker_mkQ, Submodule.range_subtype]))
  let c : Fin (s.length + 1) → (I → PowerSeries ℂ) → ℤ := fun r =>
    GarsideBaxter.Borel.qCharacter C q (s r)
  have hc : ∀ r : Fin s.length, GarsideBaxter.Borel.qCharacter C q
      (↥(s r.succ) ⧸ (s r.castSucc).submoduleOf (s r.succ)) = c r.succ - c r.castSucc := fun r => by
    rw [eq_sub_iff_add_eq, add_comm]
    exact (qCharacter_submodule hC hind hq hV (s.step r).le).symm
  have htel : ∑ r : Fin s.length, (c r.succ - c r.castSucc) = c (Fin.last _) - c 0 := by
    have h := (Fin.sum_univ_succ c).symm.trans (Fin.sum_univ_castSucc c)
    rw [Finset.sum_sub_distrib]
    linear_combination h
  rw [hlast, Finset.sum_congr rfl fun r _ => hc r, htel]
  funext Φ
  simp only [c, RelSeries.head, RelSeries.last, Pi.add_apply, Pi.sub_apply]
  ring

/-- A step without weights `≥ ω` has zero q-character at the ℓ-weights of weight `≥ ω`. -/
theorem qCharacter_eq_zero_of_weightSpace {W : Type} [AddCommGroup W] [Module ℂ W]
    [Module (borel C q) W] [IsScalarTower ℂ (borel C q) W] (hW : IsCategoryO C q W) {ω : I → ℂˣ}
    (h : ∀ ν, Below C q ω ν → weightSpace C q W ν = ⊥) {Φ : I → PowerSeries ℂ}
    (hΦ : AboveAt C q ω Φ) : GarsideBaxter.Borel.qCharacter C q W Φ = 0 := by
  obtain ⟨ν, hων, hν⟩ := hΦ
  rw [GarsideBaxter.Borel.qCharacter]
  by_contra hne
  have hbot : lWeightSpace C q W Φ ≠ ⊥ := fun hb => hne (by rw [hb, finrank_bot, Nat.cast_zero])
  obtain ⟨μ, hμ, hle⟩ := exists_weight_of_lWeightSpace_ne_bot
    (fun i m => phi_mem_borel hC hind hq i m) hW hbot
  obtain rfl := weight_unique hμ hν
  exact hbot (eq_bot_iff.2 (hle.trans (h _ hων).le))

open scoped Classical in
/-- **Multiplicities at the weights `≥ ω`.** Some chain of submodules and the numbers of its steps
that are `L(Ψ)` give the q-character at all ℓ-weights of weight `≥ ω`. -/
theorem exists_series_multiplicity (hV : IsCategoryO C q V) (ω : I → ℂˣ) :
    ∃ (s : LTSeries (Submodule (borel C q) V)) (F : Finset (I → PowerSeries ℂ)),
      (∀ Ψ ∈ F, AboveAt C q ω Ψ ∧
        ∃ L : ModuleCat.{0} (borel C q), IsCategoryO C q L ∧ IsSimpleOfLWeight C q L Ψ) ∧
      (∀ (r : Fin s.length) (Ψ : I → PowerSeries ℂ), AboveAt C q ω Ψ → IsSimpleOfLWeight C q
        (↥(s r.succ) ⧸ (s r.castSucc).submoduleOf (s r.succ)) Ψ → Ψ ∈ F) ∧
      ∀ Φ, AboveAt C q ω Φ → GarsideBaxter.Borel.qCharacter C q V Φ =
        ∑ Ψ ∈ F, ({r : Fin s.length | IsSimpleOfLWeight C q
          (↥(s r.succ) ⧸ (s r.castSucc).submoduleOf (s r.succ)) Ψ}.ncard : ℤ) *
            simpleCharacter C q Ψ Φ := by
  obtain ⟨s, hs0, hs1, hgood⟩ := exists_localSeries hC hind hq hV ω (bot_le : (⊥ : Submodule
    (borel C q) V) ≤ ⊤)
  set G : Fin s.length → (I → PowerSeries ℂ) → Prop := fun r Ψ => IsSimpleOfLWeight C q
    (↥(s r.succ) ⧸ (s r.castSucc).submoduleOf (s r.succ)) Ψ
  have hO : ∀ r : Fin s.length, IsCategoryO C q
      (↥(s r.succ) ⧸ (s r.castSucc).submoduleOf (s r.succ)) :=
    fun r => isCategoryO_subquotient hV _ _
  have huniq : ∀ r Ψ Ψ', G r Ψ → G r Ψ' → Ψ = Ψ' := fun r Ψ Ψ' h h' =>
    have := GarsideBaxter.Borel.nontrivial_of_isSimpleOfLWeight h
    IsHighestLWeight.unique hC hind hq h.2 h'.2
  have hfin : {Ψ | AboveAt C q ω Ψ ∧ ∃ r, G r Ψ}.Finite :=
    (Set.finite_iUnion fun r => Set.Subsingleton.finite (s := {Ψ | G r Ψ})
      fun Ψ h Ψ' h' => huniq r Ψ Ψ' h h').subset fun Ψ h => Set.mem_iUnion.2 h.2
  refine ⟨s, hfin.toFinset, fun Ψ hΨ => ?_,
    fun r Ψ hΨ h => (Set.Finite.mem_toFinset _).2 ⟨hΨ, r, h⟩, fun Φ hΦ => ?_⟩
  · obtain ⟨ha, r, hr⟩ := (Set.Finite.mem_toFinset _).1 hΨ
    exact ⟨ha, exists_moduleCat (hO r) hr⟩
  have hhead : GarsideBaxter.Borel.qCharacter C q s.head = 0 := by
    have : Subsingleton s.head := by
      rw [hs0]
      infer_instance
    exact qCharacter_of_subsingleton
  have htail : GarsideBaxter.Borel.qCharacter C q (V ⧸ s.last) = 0 := by
    have : Subsingleton (V ⧸ s.last) := Submodule.Quotient.subsingleton_iff.2 hs1
    exact qCharacter_of_subsingleton
  rw [qCharacter_eq_sum_steps hC hind hq hV s, hhead, htail, zero_add, add_zero, Finset.sum_apply]
  have hstep : ∀ r, GarsideBaxter.Borel.qCharacter C q
      (↥(s r.succ) ⧸ (s r.castSucc).submoduleOf (s r.succ)) Φ =
        ∑ Ψ ∈ hfin.toFinset, (if G r Ψ then 1 else 0) * simpleCharacter C q Ψ Φ := fun r => by
    rcases hgood r with ⟨Ψ₀, hΨ₀⟩ | hbot
    · rw [Finset.sum_eq_single Ψ₀ (fun Ψ _ hne => by
        rw [if_neg fun h => hne (huniq r Ψ Ψ₀ h hΨ₀), zero_mul])]
      · rw [if_pos hΨ₀, one_mul,
          simpleCharacter_eq hC hind hq (hO r) hΨ₀ (exists_moduleCat (hO r) hΨ₀)]
      · intro hΨ₀F
        rw [if_pos hΨ₀, one_mul]
        by_contra hne
        obtain ⟨μ, ν, hμ, hν, hle, -⟩ := simpleCharacter_ne_zero hC hind hq hne
        obtain ⟨ν', hων, hν'⟩ := hΦ
        obtain rfl := weight_unique hν hν'
        exact hΨ₀F ((Set.Finite.mem_toFinset _).2 ⟨⟨μ, hων.trans hle, hμ⟩, r, hΨ₀⟩)
    · rw [qCharacter_eq_zero_of_weightSpace hC hind hq (hO r) hbot hΦ]
      refine (Finset.sum_eq_zero fun Ψ hΨ => ?_).symm
      obtain ⟨⟨ν, hων, hν⟩, -⟩ := (Set.Finite.mem_toFinset _).1 hΨ
      rw [if_neg fun h => ?_, zero_mul]
      have := GarsideBaxter.Borel.nontrivial_of_isSimpleOfLWeight h
      obtain ⟨μ, v, hv0, -, hμ, hv, -⟩ := exists_highestVector hC hind hq h.2
      obtain rfl := weight_unique hν fun i => (hμ i).symm
      exact hv0 ((Submodule.eq_bot_iff _).1 (hbot _ hων) v hv)
  rw [Finset.sum_congr rfl fun r _ => hstep r, Finset.sum_comm]
  refine Finset.sum_congr rfl fun Ψ _ => ?_
  rw [← Finset.sum_mul, Finset.sum_boole, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]

end GarsideBaxter.QChar
