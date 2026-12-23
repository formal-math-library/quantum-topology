/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.Multiplication.Obstruction

/-!
# Pull-backs of a cocycle in degree two of a simply connected group

Continuous maps from a compact space to a compact, simply connected group pull back a cocycle in
degree two.  The pull-back along a product of maps is the sum of the pull-backs, so in an abelian
group: a combination of pull-backs is a coboundary as soon as every homomorphism of the group of
maps to an abelian group that is invariant under homotopy makes it vanish.

## Main definitions

* `FurtherProofs.PushForward.IsNullFamily`: combinations of pull-backs that are coboundaries.

## Main results

* `FurtherProofs.PushForward.isNullFamily_of_forall_hom`: the criterion.
-/

open Set Topology AngleCocycle
open scoped unitInterval

noncomputable section

namespace FurtherProofs.PushForward

section refined

variable {ι ι' X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {U : ι → Set X}
  {c c' : ι → ι → ι → X → UnitAddCircle}

/-- Restriction of a coboundary of a refined cover. -/
theorem isTrivialRefined₂_restrict [Fintype ι'] {U' : ι' → Set X'} (hc : IsCocycle₂ U c)
    (h : IsTrivialRefined₂ U c) {j : X' → X} (hj : Continuous j) {ρ : ι' → ι}
    (hU' : ∀ a, IsOpen (U' a)) (hcov : ∀ x, ∃ a, x ∈ U' a) (hρ : ∀ a, U' a ⊆ j ⁻¹' U (ρ a)) :
    IsTrivialRefined₂ U' fun a b d x => c (ρ a) (ρ b) (ρ d) (j x) := by
  obtain ⟨κ, _, A, π, hA, hAcov, hAU, h⟩ := h
  refine ⟨κ × ι', inferInstance, fun q => j ⁻¹' A q.1 ∩ U' q.2, Prod.snd,
    fun q => ((hA q.1).preimage hj).inter (hU' q.2), fun x => ?_, fun q => inter_subset_right, ?_⟩
  · obtain ⟨k, hk⟩ := hAcov (j x)
    obtain ⟨a, ha⟩ := hcov x
    exact ⟨(k, a), hk, ha⟩
  · exact isTrivial₂_change_refine hc hj (π := fun q : κ × ι' => ρ q.2) (π' := fun q => π q.1)
      (fun q x hx => hρ q.2 hx.2) (fun q x hx => hAU q.1 hx.1)
      (h.restrict (π := Prod.fst) hj fun q => inter_subset_left)

/-- A cocycle that is a coboundary of a refined cover on a refinement is one. -/
theorem isTrivialRefined₂_of_refine {U' : ι' → Set X} {ρ : ι' → ι} (hρ : ∀ a, U' a ⊆ U (ρ a))
    (h : IsTrivialRefined₂ U' fun a b d x => c (ρ a) (ρ b) (ρ d) x) : IsTrivialRefined₂ U c := by
  obtain ⟨κ, i, A, π, hA, hAcov, hAU, h⟩ := h
  exact ⟨κ, i, A, ρ ∘ π, hA, hAcov, fun k => (hAU k).trans (hρ _), h⟩

/-- Sums of coboundaries of refined covers. -/
theorem isTrivialRefined₂_add (hc' : IsCocycle₂ U c') (h : IsTrivialRefined₂ U c)
    (h' : IsTrivialRefined₂ U c') :
    IsTrivialRefined₂ U fun a b d x => c a b d x + c' a b d x := by
  obtain ⟨κ, _, A, π, hA, hAcov, hAU, h⟩ := h
  obtain ⟨κ', _, A', π', hA', hAcov', hAU', h'⟩ := h'
  refine ⟨κ × κ', inferInstance, fun q => A q.1 ∩ A' q.2, fun q => π q.1,
    fun q => (hA q.1).inter (hA' q.2), fun x => ?_, fun q => inter_subset_left.trans (hAU _), ?_⟩
  · obtain ⟨k, hk⟩ := hAcov x
    obtain ⟨k', hk'⟩ := hAcov' x
    exact ⟨(k, k'), hk, hk'⟩
  · obtain ⟨f, hf, hfc⟩ := h.restrict (U' := fun q : κ × κ' => A q.1 ∩ A' q.2) (π := Prod.fst)
      continuous_id fun q => inter_subset_left
    obtain ⟨g, hg, hgc⟩ := isTrivial₂_change_refine hc' continuous_id
      (U' := fun q : κ × κ' => A q.1 ∩ A' q.2) (π := fun q => π q.1) (π' := fun q => π' q.2)
      (fun q x hx => hAU _ hx.1) (fun q x hx => hAU' _ hx.2)
      (h'.restrict (π := Prod.snd) continuous_id fun q => inter_subset_right)
    refine ⟨fun a b x => f a b x + g a b x, fun a b => (hf a b).add (hg a b),
      fun a b d x hx => ?_⟩
    have e₁ := hfc a b d x hx
    have e₂ := hgc a b d x hx
    simp only [id_eq] at e₁ e₂ ⊢
    linear_combination (norm := abel) e₁ + e₂

/-- Negatives of coboundaries of refined covers. -/
theorem isTrivialRefined₂_neg (h : IsTrivialRefined₂ U c) :
    IsTrivialRefined₂ U fun a b d x => -c a b d x := by
  obtain ⟨κ, i, A, π, hA, hAcov, hAU, f, hf, hfc⟩ := h
  refine ⟨κ, i, A, π, hA, hAcov, hAU, fun a b x => -f a b x, fun a b => (hf a b).neg,
    fun a b d x hx => ?_⟩
  have e := hfc a b d x hx
  dsimp only at e ⊢
  rw [e]
  abel

end refined

variable {ι L L' X G : Type} [Fintype L] [Fintype L'] [TopologicalSpace X] [TopologicalSpace G]
  (U : ι → Set G) (c : ι → ι → ι → G → UnitAddCircle)

/-- The points whose images under the maps `F l` lie in the members `k l` of a cover. -/
def familyCover (F : L → C(X, G)) (k : L → ι) : Set X :=
  {x | ∀ l, F l x ∈ U (k l)}

/-- The combination with coefficients `n l` of the pull-backs of a cocycle along the maps `F l`. -/
def familyCocycle (F : L → C(X, G)) (n : L → ℤ) (k k' k'' : L → ι) (x : X) : UnitAddCircle :=
  ∑ l, n l • c (k l) (k' l) (k'' l) (F l x)

/-- The combination of pull-backs is a **coboundary** of a refined cover. -/
def IsNullFamily (F : L → C(X, G)) (n : L → ℤ) : Prop :=
  IsTrivialRefined₂ (familyCover U F) (familyCocycle c F n)

variable {U c}

/-- The members of the cover for a family of maps are open. -/
theorem isOpen_familyCover (hU : ∀ i, IsOpen (U i)) (F : L → C(X, G)) (k : L → ι) :
    IsOpen (familyCover U F k) := by
  simp only [familyCover, ofPred_forall]
  exact isOpen_iInter_of_finite fun l => (hU _).preimage (F l).continuous

omit [Fintype L] in
/-- They cover. -/
theorem exists_mem_familyCover (hcov : ∀ y, ∃ i, y ∈ U i) (F : L → C(X, G)) (x : X) :
    ∃ k, x ∈ familyCover U F k := by
  choose i hi using hcov
  exact ⟨fun l => i (F l x), fun l => hi _⟩

/-- A combination of pull-backs is a cocycle. -/
theorem isCocycle₂_familyCocycle (hc : IsCocycle₂ U c) (F : L → C(X, G)) (n : L → ℤ) :
    IsCocycle₂ (familyCover U F) (familyCocycle c F n) := by
  have h : ∀ l, IsCocycle₂ (familyCover U F) fun k k' k'' x => c (k l) (k' l) (k'' l) (F l x) :=
    fun l => hc.restrict (π := fun k : L → ι => k l) (F l).continuous fun k x hx => hx l
  refine ⟨fun a b d => continuousOn_finsetSum _ fun l _ => ((h l).1 a b d).const_smul (n l),
    fun a b d e x hx => ?_⟩
  simp only [familyCocycle, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← smul_sub,
    ← smul_add]
  exact Finset.sum_eq_zero fun l _ => by rw [(h l).2 a b d e x hx, smul_zero]

/-- **Reindexing**: coefficients of equal maps may be added. -/
theorem isNullFamily_comp_iff [Fintype ι] [DecidableEq L] (hU : ∀ i, IsOpen (U i))
    (hcov : ∀ y, ∃ i, y ∈ U i) (hc : IsCocycle₂ U c) (φ : L' → L) (F : L → C(X, G)) (n : L' → ℤ) :
    IsNullFamily U c (fun l => F (φ l)) n ↔
      IsNullFamily U c F fun l => ∑ l' with φ l' = l, n l' := by
  have e : familyCocycle c F (fun l => ∑ l' with φ l' = l, n l') = fun a b d x =>
      familyCocycle c (fun l => F (φ l)) n (a ∘ φ) (b ∘ φ) (d ∘ φ) x := by
    funext a b d x
    simp only [familyCocycle, Finset.sum_smul]
    rw [← Finset.sum_fiberwise (s := Finset.univ) (g := φ)]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' hl' => ?_
    rw [← (Finset.mem_filter.1 hl').2]
    rfl
  unfold IsNullFamily
  rw [e]
  have hφ : ∀ k : L → ι, familyCover U F k ⊆ familyCover U (fun l => F (φ l)) (k ∘ φ) :=
    fun k x hx l => hx (φ l)
  exact ⟨fun h => isTrivialRefined₂_restrict (isCocycle₂_familyCocycle hc _ n) h continuous_id
    (isOpen_familyCover hU F) (exists_mem_familyCover hcov F) hφ, isTrivialRefined₂_of_refine hφ⟩

section combinations

variable [Fintype ι] (hU : ∀ i, IsOpen (U i)) (hcov : ∀ y, ∃ i, y ∈ U i) (hc : IsCocycle₂ U c)
include hU hcov hc

/-- Whether a family gives a coboundary depends on the formal combination of its maps only. -/
theorem IsNullFamily.of_sum_eq {F : L → C(X, G)} {n : L → ℤ} {F' : L' → C(X, G)} {n' : L' → ℤ}
    (hF : IsNullFamily U c F n)
    (h : ∑ l, Finsupp.single (F l) (n l) = ∑ l, Finsupp.single (F' l) (n' l)) :
    IsNullFamily U c F' n' := by
  classical
  let S : Finset C(X, G) := Finset.univ.image F ∪ Finset.univ.image F'
  let φ : L → S := fun l => ⟨F l, by simp [S]⟩
  let φ' : L' → S := fun l => ⟨F' l, by simp [S]⟩
  refine (isNullFamily_comp_iff hU hcov hc φ' (fun s : S => s.1) n').2 ?_
  convert (isNullFamily_comp_iff hU hcov hc φ (fun s : S => s.1) n).1 hF using 2 with s
  have e := DFunLike.congr_fun h s.1
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply] at e
  simp only [φ, φ', Subtype.ext_iff, Finset.sum_filter, e]

/-- The formal combinations of maps that pull the cocycle back to a coboundary. -/
def nullCombinations : AddSubgroup (C(X, G) →₀ ℤ) where
  carrier := {m | ∃ (L : Type) (_ : Fintype L) (F : L → C(X, G)) (n : L → ℤ),
    IsNullFamily U c F n ∧ ∑ l, Finsupp.single (F l) (n l) = m}
  zero_mem' := ⟨Empty, inferInstance, Empty.elim, Empty.elim,
    ⟨Empty → ι, inferInstance, familyCover U Empty.elim, id, isOpen_familyCover hU _,
      exists_mem_familyCover hcov _, fun _ => subset_rfl, fun _ _ _ => 0,
      fun _ _ => continuousOn_const, fun a b d x _ => by simp [familyCocycle]⟩, by simp⟩
  add_mem' := by
    rintro _ _ ⟨L, _, F, n, h, rfl⟩ ⟨L', _, F', n', h', rfl⟩
    refine ⟨L ⊕ L', inferInstance, Sum.elim F F', Sum.elim n n', ?_, by simp⟩
    have e := h.of_sum_eq hU hcov hc (F' := Sum.elim F F') (n' := Sum.elim n 0) (by simp)
    have e' := h'.of_sum_eq hU hcov hc (F' := Sum.elim F F') (n' := Sum.elim 0 n') (by simp)
    unfold IsNullFamily
    convert isTrivialRefined₂_add (isCocycle₂_familyCocycle hc _ _) e e' using 5
    simp [familyCocycle]
  neg_mem' := by
    rintro _ ⟨L, _, F, n, h, rfl⟩
    refine ⟨L, inferInstance, F, -n, ?_, by simp⟩
    unfold IsNullFamily
    convert isTrivialRefined₂_neg h using 5
    simp [familyCocycle]

/-- A family is a coboundary when its formal combination is one of them. -/
theorem sum_mem_nullCombinations_iff {F : L → C(X, G)} {n : L → ℤ} :
    ∑ l, Finsupp.single (F l) (n l) ∈ nullCombinations (X := X) hU hcov hc ↔
      IsNullFamily U c F n :=
  ⟨fun ⟨_, _, _, _, h, e⟩ => h.of_sum_eq hU hcov hc e, fun h => ⟨L, inferInstance, F, n, h, rfl⟩⟩

/-- Homotopic maps have cohomologous pull-backs. -/
theorem isNullFamily_of_homotopic [CompactSpace X] [T2Space X] {f g : C(X, G)}
    (h : f.Homotopic g) : IsNullFamily U c ![f, g] ![1, -1] := by
  obtain ⟨H⟩ := h
  let P : Fin 2 → C(X × I, G) := ![f.comp ⟨Prod.fst, continuous_fst⟩,
    H.toContinuousMap.comp ⟨Prod.swap, continuous_swap⟩]
  have h₀ : IsNullFamily U c (fun l => (P l).comp ⟨fun y => (y, 0), by fun_prop⟩) ![1, -1] := by
    refine (sum_mem_nullCombinations_iff hU hcov hc).1 ?_
    convert (nullCombinations (X := X) hU hcov hc).zero_mem
    have e : (P 1).comp ⟨fun y => (y, 0), by fun_prop⟩ =
        (P 0).comp ⟨fun y => (y, 0), by fun_prop⟩ :=
      ContinuousMap.ext fun y => H.apply_zero y
    simp [Fin.sum_univ_two, e]
  have h₁ : IsNullFamily U c (fun l => (P l).comp ⟨fun y => (y, 1), by fun_prop⟩) ![1, -1] :=
    isTrivialRefined₂_slice (isOpen_familyCover hU P) (exists_mem_familyCover hcov P)
      (isCocycle₂_familyCocycle hc P _) h₀ 1
  convert h₁ with l
  fin_cases l
  · rfl
  · exact ContinuousMap.ext fun y => (H.apply_one y).symm

/-- The pull-back along a product is the sum of the pull-backs. -/
theorem isNullFamily_mul [Group G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SimplyConnectedSpace G] [LocallyPathConnectedSpace G] (f g : C(X, G)) :
    IsNullFamily U c ![f, g, f * g] ![1, 1, -1] := by
  obtain ⟨κ, i, A, π, β, hA, hAcov, hAU, hβ, h⟩ := exists_multiplicative_primitive hU hcov hc
  refine ⟨κ, i, fun q => (fun x => (f x, g x)) ⁻¹' A q, fun q => ![(π q).1, (π q).2.1, (π q).2.2],
    fun q => (hA q).preimage (by fun_prop), fun x => hAcov _, fun q x hx l => ?_,
    fun q r x => -β q r (f x, g x), fun q r =>
      ((hβ q r).comp (f := fun x => (f x, g x)) (by fun_prop) fun x hx => hx).neg,
    fun q r s x hx => ?_⟩
  · have hq := hAU q hx
    fin_cases l
    exacts [hq.1, hq.2.1, hq.2.2]
  · have e := h q r s _ hx
    simp only [familyCocycle, Fin.sum_univ_three]
    simp
    linear_combination (norm := abel) e

/-- **Pull-backs of a cocycle along words.**  A combination of pull-backs is a coboundary if all
homomorphisms of the group of maps to abelian groups that are invariant under homotopy make it
vanish. -/
theorem isNullFamily_of_forall_hom [Group G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SimplyConnectedSpace G] [LocallyPathConnectedSpace G] [CompactSpace X] [T2Space X]
    {F : L → C(X, G)} {n : L → ℤ}
    (h : ∀ (A : Type) [CommGroup A] (Φ : C(X, G) →* A), (∀ f g, f.Homotopic g → Φ f = Φ g) →
      ∏ l, Φ (F l) ^ n l = 1) : IsNullFamily U c F n := by
  let N := nullCombinations (X := X) hU hcov hc
  let q : C(X, G) → (C(X, G) →₀ ℤ) ⧸ N := fun f => (Finsupp.single f (1 : ℤ) : C(X, G) →₀ ℤ)
  let Φ : C(X, G) →* Multiplicative ((C(X, G) →₀ ℤ) ⧸ N) :=
    MonoidHom.mk' (fun f => Multiplicative.ofAdd (q f)) fun f g => by
      refine congr_arg Multiplicative.ofAdd ((QuotientAddGroup.eq (s := N)).2 ?_)
      convert (sum_mem_nullCombinations_iff hU hcov hc).2 (isNullFamily_mul hU hcov hc f g) using 1
      simp [Fin.sum_univ_three]
      abel
  have e := h _ Φ fun f g hfg => by
    refine congr_arg Multiplicative.ofAdd ((QuotientAddGroup.eq (s := N)).2 ?_)
    convert N.neg_mem ((sum_mem_nullCombinations_iff hU hcov hc).2
      (isNullFamily_of_homotopic hU hcov hc hfg)) using 1
    simp [Fin.sum_univ_two, add_comm]
  refine (sum_mem_nullCombinations_iff hU hcov hc).1 ((QuotientAddGroup.eq_zero_iff _).1 ?_)
  have e' : ∑ l, n l • q (F l) = 0 := congr_arg Multiplicative.toAdd e
  rw [← e']
  refine (map_sum (QuotientAddGroup.mk' N) _ _).trans (Finset.sum_congr rfl fun l _ => ?_)
  refine (congr_arg (QuotientAddGroup.mk' N) ?_).trans (map_zsmul (QuotientAddGroup.mk' N) _ _)
  simp

end combinations

end FurtherProofs.PushForward
