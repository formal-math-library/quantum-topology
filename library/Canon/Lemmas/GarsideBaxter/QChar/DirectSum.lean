/-
Direct sums of simple objects of category O and their classes.
-/
import Canon.Lemmas.GarsideBaxter.Borel.Existence
import Canon.Lemmas.GarsideBaxter.Borel.Finiteness
import Canon.Lemmas.GarsideBaxter.QChar.GrothendieckMul
import Mathlib.LinearAlgebra.DFinsupp

/-!
# Formal sums of simple classes are differences of classes

A family of simple objects `L(Ψ_k)` whose weights lie below finitely many weights, with finitely
many `k` above each weight, has its direct sum in category `O`, and the class of the sum counts
the `k` with each `Ψ_k`.  So every element of `ℰ_ℓ`, read as a formal sum of simple classes, is in
the Grothendieck group.

## Main statements

* `GarsideBaxter.QChar.grothendieckClass_directSum`
* `GarsideBaxter.QChar.lCharacterGroup_le_grothendieckGroup`
-/

open Module QuantumGroup
open QuantumGroup.QuantumAffine.Borel hiding grothendieckClass
open QuantumGroup.QuantumAffine (borel)
open GarsideBaxter.Borel
open scoped ModuleCat

namespace GarsideBaxter.QChar

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- Only finitely many ℓ-weights in the support of an element of `ℰ_ℓ` are above a weight. -/
theorem finite_aboveAt_of_mem_lCharacterGroup (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    {c : (I → PowerSeries ℂ) → ℤ} (hc : c ∈ lCharacterGroup C q) (ω : I → ℂˣ) :
    {Ψ | c Ψ ≠ 0 ∧ AboveAt C q ω Ψ}.Finite := by
  obtain ⟨S, hS⟩ := Baxter.exists_weight_below hc
  refine ((S.finite_toSet.biUnion fun top _ =>
    (GarsideBaxter.Borel.finite_setOf_between hC hq ω top).biUnion fun ν _ => hc.2.2 ν)).subset ?_
  rintro Ψ ⟨hΨ, ν, hν, hw⟩
  obtain ⟨top, htop, μ, hμ, hΨμ⟩ := hS Ψ hΨ
  obtain rfl := weight_unique hw hΨμ
  exact Set.mem_biUnion htop (Set.mem_biUnion (x := ν) ⟨hν, hμ⟩ ⟨hΨ, hw⟩)

variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
include hC hind hq

variable {κ : Type} {M : κ → ModuleCat.{0} (borel C q)} {Ψ : κ → I → PowerSeries ℂ}

/-- A weight of `L(Ψ)` is below the weight of `Ψ`. -/
theorem aboveAt_of_weightSpace_ne_bot {L : ModuleCat.{0} (borel C q)} {Θ : I → PowerSeries ℂ}
    (hΘ : IsSimpleOfLWeight C q L Θ) {ν : I → ℂˣ} (hν : weightSpace C q L ν ≠ ⊥) :
    AboveAt C q ν Θ := by
  have := GarsideBaxter.Borel.nontrivial_of_isSimpleOfLWeight hΘ
  obtain ⟨ω, v, -, -, hω, hv, -, -, htop⟩ := exists_highestVector hC hind hq hΘ.2
  exact ⟨ω, below_of_weightSpace_ne_bot hv htop hν, fun i => (hω i).symm⟩

/-- **A direct sum of simple objects with finitely many above each weight is in category `O`.** -/
theorem isCategoryO_directSum (hO : ∀ k, IsCategoryO C q (M k))
    (hs : ∀ k, IsSimpleOfLWeight C q (M k) (Ψ k))
    (hfin : ∀ ω, {k | AboveAt C q ω (Ψ k)}.Finite) (S : Finset (I → ℂˣ))
    (hS : ∀ k, ∃ top ∈ S, ∃ ω, Below C q ω top ∧
      ∀ i, PowerSeries.constantCoeff (Ψ k i) = (ω i : ℂ)) :
    IsCategoryO C q (ModuleCat.of (borel C q) (Π₀ k, M k)) := by
  classical
  set V := ModuleCat.of (borel C q) (Π₀ k, M k)
  let incl : ∀ k, M k →ₗ[borel C q] V := fun k => DFinsupp.lsingle (M := fun k => M k) k
  let comp : ∀ k, V →ₗ[borel C q] M k := fun k => DFinsupp.lapply k
  have hcomp : ∀ {ω : I → ℂˣ} {v : V}, v ∈ weightSpace C q V ω → ∀ k, comp k v ≠ 0 →
      AboveAt C q ω (Ψ k) := fun {ω v} hv k hk =>
    aboveAt_of_weightSpace_ne_bot hC hind hq (hs k) fun h =>
      hk ((Submodule.eq_bot_iff _).1 h _ (apply_mem_weightSpace (comp k) hv))
  refine ⟨eq_top_iff.2 fun v _ => ?_, fun ω => ?_, S, fun ω hω => ?_⟩
  · induction v using DFinsupp.induction with
    | h0 => exact Submodule.zero_mem _
    | ha k b f _ _ ih =>
      refine add_mem (?_ : incl k b ∈ _) (ih Submodule.mem_top)
      have hmap : (⨆ ω, weightSpace C q (M k) ω).map ((incl k).restrictScalars ℂ) ≤
          ⨆ ω, weightSpace C q V ω := by
        rw [Submodule.map_iSup]
        exact iSup_mono fun ω => Submodule.map_le_iff_le_comap.2 fun v hv =>
          apply_mem_weightSpace (incl k) hv
      exact hmap ⟨b, (hO k).1 ▸ Submodule.mem_top, rfl⟩
  · let F := (hfin ω).toFinset
    have := fun k : F => (hO k).2.1 ω
    exact Module.Finite.of_injective (R := ℂ) (LinearMap.pi fun k : F =>
      ((comp k).restrictScalars ℂ).restrict
        (fun v (hv : v ∈ weightSpace C q V ω) => apply_mem_weightSpace (comp k) hv))
      fun v w h => Subtype.ext <| DFinsupp.ext fun k => by
        by_cases hk : k ∈ F
        · exact congrArg Subtype.val (congrFun h ⟨k, hk⟩)
        · have hz : ∀ u ∈ weightSpace C q V ω, comp k u = 0 := fun u hu => by_contra fun h0 =>
            hk ((hfin ω).mem_toFinset.2 (hcomp hu k h0))
          exact (hz _ v.2).trans (hz _ w.2).symm
  · obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hω
    obtain ⟨k, hk⟩ : ∃ k, comp k v ≠ 0 := by
      by_contra h
      push Not at h
      exact hv0 (DFinsupp.ext h)
    obtain ⟨ν, hων, hν⟩ := hcomp hv k hk
    obtain ⟨top, htop, μ, hμ, hμk⟩ := hS k
    obtain rfl := weight_unique hν hμk
    obtain ⟨n, rfl⟩ := hων.trans hμ
    exact ⟨_, htop, n, by
      rw [Finset.prod_inv_distrib, rootWeight_natCast, mul_inv_cancel_right]⟩

/-- **The class of a direct sum of simple objects counts the summands of each ℓ-weight.** -/
theorem grothendieckClass_directSum (hO : ∀ k, IsCategoryO C q (M k))
    (hs : ∀ k, IsSimpleOfLWeight C q (M k) (Ψ k))
    (hfin : ∀ ω, {k | AboveAt C q ω (Ψ k)}.Finite)
    (hV : IsCategoryO C q (ModuleCat.of (borel C q) (Π₀ k, M k))) (Φ : I → PowerSeries ℂ) :
    grothendieckClass C q (ModuleCat.of (borel C q) (Π₀ k, M k)) Φ =
      (({k | Ψ k = Φ}.ncard : ℕ) : ℤ) := by
  classical
  set V := ModuleCat.of (borel C q) (Π₀ k, M k)
  let comp : ∀ k, V →ₗ[borel C q] M k := fun k => DFinsupp.lapply k
  let part : Finset κ → Submodule (borel C q) V := fun s =>
    ⨅ (k) (_ : k ∉ s), LinearMap.ker (comp k)
  have hmem : ∀ (s : Finset κ) (v : V), v ∈ part s ↔ ∀ k ∉ s, comp k v = 0 := fun s v => by
    simp [part, Submodule.mem_iInf]
  have hpartO : ∀ s, IsCategoryO C q (ModuleCat.of (borel C q) (part s)) := fun s =>
    isCategoryO_of_injective hV (f := (part s).subtype) (part s).injective_subtype
  have hpart : ∀ s : Finset κ,
      grothendieckClass C q (ModuleCat.of (borel C q) (part s)) = ∑ k ∈ s, lClass (Ψ k) := fun s =>
          by
    induction s using Finset.induction with
    | empty =>
      have h0 : ∀ v : ModuleCat.of (borel C q) (part ∅), v = 0 := fun v =>
        Subtype.ext (DFinsupp.ext fun k => (hmem ∅ _).1 v.2 k (Finset.notMem_empty k))
      have h := grothendieckClass_add_of_exact hC hind hq (hpartO ∅) LinearMap.id LinearMap.id
        Function.injective_id Function.surjective_id fun v => by simp [h0 v]
      rw [Finset.sum_empty]
      simpa using h
    | insert a s ha ih =>
      have hle : part s ≤ part (insert a s) := fun v hv =>
        (hmem _ v).2 fun k hk => (hmem s v).1 hv k fun h => hk (Finset.mem_insert_of_mem h)
      rw [grothendieckClass_add_of_exact hC hind hq (hpartO (insert a s))
        (N := ModuleCat.of (borel C q) (part s)) (P := M a) (Submodule.inclusion hle)
        ((comp a).comp (part (insert a s)).subtype) (Submodule.inclusion_injective hle) ?_ ?_, ih,
        grothendieckClass_simple hC hind hq (hO a) (hs a), Finset.sum_insert ha, add_comm]
      · intro b
        exact ⟨⟨DFinsupp.single a b, (hmem _ _).2 fun k hk =>
          DFinsupp.single_eq_of_ne fun (h : k = a) => hk (h ▸ Finset.mem_insert_self a s)⟩,
          DFinsupp.single_eq_same (β := fun k => M k) (i := a) (b := b)⟩
      · intro v
        constructor
        · intro h
          refine ⟨⟨v.1, (hmem s _).2 fun k hk => ?_⟩, rfl⟩
          rcases eq_or_ne k a with rfl | hka
          · exact h
          · exact (hmem _ _).1 v.2 k fun h' => (Finset.mem_insert.1 h').elim hka hk
        · rintro ⟨w, rfl⟩
          exact (hmem s _).1 w.2 a ha
  by_cases hw : ∃ ω : I → ℂˣ, ∀ i, PowerSeries.constantCoeff (Φ i) = (ω i : ℂ)
  swap
  · have hempty : {k | Ψ k = Φ} = ∅ := Set.eq_empty_iff_forall_notMem.2 fun k hk => hw <| by
      have := GarsideBaxter.Borel.nontrivial_of_isSimpleOfLWeight (hs k)
      obtain ⟨ω, -, -, -, hω, -⟩ := exists_highestVector hC hind hq (hs k).2
      exact ⟨ω, fun i => by rw [← hk]; exact (hω i).symm⟩
    rw [hempty, Set.ncard_empty, Nat.cast_zero]
    by_contra h
    obtain ⟨L, -, hL⟩ := (grothendieckClass_mem_admissible hC hind hq hV).1 Φ h
    have := GarsideBaxter.Borel.nontrivial_of_isSimpleOfLWeight hL
    obtain ⟨ω, -, -, -, hω, -⟩ := exists_highestVector hC hind hq hL.2
    exact hw ⟨ω, fun i => (hω i).symm⟩
  obtain ⟨ω, hω⟩ := hw
  set F := (hfin ω).toFinset
  set R := ModuleCat.of (borel C q) (V ⧸ part F)
  have hRO : IsCategoryO C q R :=
    isCategoryO_of_surjective hV (f := (part F).mkQ) (Submodule.mkQ_surjective _)
  rw [grothendieckClass_add_of_exact hC hind hq hV (N := ModuleCat.of (borel C q) (part F)) (P := R)
    (part F).subtype (part F).mkQ
    (part F).injective_subtype (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ _),
    Pi.add_apply, hpart F]
  -- the quotient has no weight above that of `Φ`
  have hbot : ∀ Θ, AboveAt C q ω Θ → qCharacter C q R Θ = 0 := by
    rintro Θ ⟨ν, hων, hν⟩
    rw [qCharacter, show lWeightSpace C q R Θ = ⊥ from ?_, finrank_bot, Nat.cast_zero]
    by_contra h
    have hφ := fun i (m : ℕ) => GarsideBaxter.Borel.phi_mem_borel hC hind hq i m
    obtain ⟨ν', hν', hle⟩ := exists_weight_of_lWeightSpace_ne_bot hφ hRO h
    obtain rfl := weight_unique hν hν'
    refine h (eq_bot_iff.2 (hle.trans fun w hwν => ?_))
    rw [← map_weightSpace_of_surjective hV.1 (f := (part F).mkQ) (Submodule.mkQ_surjective _)]
      at hwν
    obtain ⟨v, hv, rfl⟩ := hwν
    refine (Submodule.mem_bot _).2 ((Submodule.Quotient.mk_eq_zero _).2 ((hmem F v).2 ?_))
    intro k hk
    by_contra h0
    obtain ⟨μ, hμ, hμk⟩ := aboveAt_of_weightSpace_ne_bot hC hind hq (hs k) fun hb =>
      h0 ((Submodule.eq_bot_iff _).1 hb _ (apply_mem_weightSpace (comp k) hv))
    exact hk ((hfin ω).mem_toFinset.2 ⟨μ, hων.trans hμ, hμk⟩)
  obtain ⟨c, hc, -, hexp, hval⟩ := exists_localMultiplicity_eq hC hind hq hRO ω
  have hΦ : AboveAt C q ω Φ := ⟨ω, Below.refl ω, hω⟩
  rw [(hval Φ hΦ).2, eq_zero_of_expansion_eq_zero hC hind hq hc
    (fun Θ hΘ => (hexp Θ hΘ).symm.trans (hbot Θ hΘ)) hΦ, add_zero, Finset.sum_apply]
  rw [show {k | Ψ k = Φ} = (F.filter fun k => Φ = Ψ k : Finset κ) from Set.ext fun k => by
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, F, Set.Finite.mem_toFinset]
    exact ⟨fun h => ⟨h ▸ hΦ, h.symm⟩, fun h => h.2.symm⟩, Set.ncard_coe_finset]
  simp only [lClass]
  convert Finset.sum_boole (R := ℤ) (fun k => Φ = Ψ k) F

omit κ M Ψ in
/-- **Every element of `ℰ_ℓ`, read as a formal sum of simple classes, is a difference of two
classes.** -/
theorem lCharacterGroup_le_grothendieckGroup : lCharacterGroup C q ≤ grothendieckGroup C q := by
  classical
  -- a formal sum with nonnegative coefficients is a class
  have key : ∀ c ∈ lCharacterGroup C q, ∃ V : ModuleCat.{0} (borel C q),
      IsCategoryO C q V ∧ grothendieckClass C q V = fun Φ => max (c Φ) 0 := by
    intro c hc
    let K := Σ Ψ : I → PowerSeries ℂ, Fin (c Ψ).toNat
    have hne : ∀ k : K, c k.1 ≠ 0 := fun k h => by
      have h' := k.2.isLt
      simp [h] at h'
    have hex : ∀ k : K, ∃ L : ModuleCat.{0} (borel C q),
        IsCategoryO C q L ∧ IsSimpleOfLWeight C q L k.1 := fun k => by
      have hr := hc.1 k.1 (hne k)
      obtain ⟨L, hL⟩ := exists_isSimpleOfLWeight (not_isOfFinOrder_qPow hq)
        (fun i m => GarsideBaxter.Borel.phi_mem_borel hC hind hq i m) k.1 fun i => (hr i).1
      exact ⟨L, IsSimpleOfLWeight.isCategoryO hC hind hq hr hL, hL⟩
    choose M hO hs using hex
    have hfin : ∀ ω, {k : K | AboveAt C q ω k.1}.Finite := fun ω => by
      refine ((finite_aboveAt_of_mem_lCharacterGroup hC hq hc ω).toFinset.sigma
        fun _ => Finset.univ).finite_toSet.subset fun k hk => ?_
      simp only [Finset.coe_sigma, Set.mem_sigma_iff, Set.Finite.coe_toFinset, Finset.coe_univ,
        Set.mem_univ, and_true]
      exact ⟨hne k, hk⟩
    obtain ⟨S, hS⟩ := Baxter.exists_weight_below hc
    have hV := isCategoryO_directSum hC hind hq hO hs hfin S fun k => hS k.1 (hne k)
    refine ⟨_, hV, funext fun Φ => ?_⟩
    rw [grothendieckClass_directSum hC hind hq hO hs hfin hV Φ,
      show {k : K | k.1 = Φ} = Set.range (Sigma.mk Φ) from Set.ext fun k => by
        constructor
        · rintro rfl
          exact ⟨k.2, rfl⟩
        · rintro ⟨j, rfl⟩
          rfl,
      Set.ncard_range_of_injective sigma_mk_injective, Nat.card_fin, Int.toNat_eq_max]
  intro c hc
  obtain ⟨V, hV, hVc⟩ := key c hc
  obtain ⟨W, hW, hWc⟩ := key (-c) (neg_mem hc)
  rw [show c = grothendieckClass C q V - grothendieckClass C q W from funext fun Φ => by
    rw [Pi.sub_apply, hVc, hWc]; simp only [Pi.neg_apply]; omega]
  exact sub_mem (AddSubgroup.subset_closure ⟨V, hV, rfl⟩)
    (AddSubgroup.subset_closure ⟨W, hW, rfl⟩)

end GarsideBaxter.QChar
