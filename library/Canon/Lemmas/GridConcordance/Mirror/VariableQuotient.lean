/-
Setting variables to zero one at a time in a graded filtered complex on monomial generators.
-/
import Canon.Lemmas.GridConcordance.Mirror.VariableCone
import Canon.Lemmas.Homology.MonomialGenerators

/-!
# Setting null-homotopic variables to zero

On the free vector space over the field with two elements on the generators `U^m x` let `D` be a
differential that commutes with the variables, and let `deg` and `lev` be a degree and a level of
the generators that each variable lowers by two and one.  For a set `Z` of variables the complex
`C_Z` in which these are zero lives on the generators whose exponents vanish on `Z`.  If on `C_Z`
a further variable is null-homotopic, the cone of that variable compares two copies of `C_Z`,
the second shifted by `(-1, -1)`, with the complex in which it is zero as well.

## Main definitions

* `GridConcordance.killVars Z`: setting the variables of `Z` to zero.
* `GridConcordance.varGrade deg Z e`, `GridConcordance.varLevel lev Z s`: its degrees and levels.

## Main results

* `GridConcordance.isLevelQuasiIso_killVar`: one more variable.
-/

open MonomialGenerators

namespace GridConcordance

variable {σ ι : Type*}

/-- Setting the variables of `Z` to zero: the generators whose exponents vanish on `Z` are kept
and the others go to zero.  `MonomialGenerators.killVar` is the case of one variable. -/
noncomputable def killVars (Z : Finset ι) :
    ((σ × (ι → ℕ)) →₀ ZMod 2) →ₗ[ZMod 2] ((σ × (ι → ℕ)) →₀ ZMod 2) :=
  (Finsupp.supported (ZMod 2) (ZMod 2) {p : σ × (ι → ℕ) | ∀ i ∈ Z, p.2 i = 0}).subtype ∘ₗ
    Finsupp.restrictDom (ZMod 2) (ZMod 2) {p : σ × (ι → ℕ) | ∀ i ∈ Z, p.2 i = 0}

/-- The coefficients after setting the variables of `Z` to zero. -/
theorem killVars_apply (Z : Finset ι) (c : (σ × (ι → ℕ)) →₀ ZMod 2) (p : σ × (ι → ℕ))
    [Decidable (∀ i ∈ Z, p.2 i = 0)] :
    killVars Z c p = if ∀ i ∈ Z, p.2 i = 0 then c p else 0 := by
  classical
  simp only [killVars, LinearMap.comp_apply, Submodule.subtype_apply, Finsupp.restrictDom_apply,
    Finsupp.filter_apply, Set.mem_ofPred_eq]
  split_ifs <;> rfl

/-- A chain supported on generators whose exponents vanish on `Z` is unchanged. -/
theorem killVars_eq_self {Z : Finset ι} {c : (σ × (ι → ℕ)) →₀ ZMod 2}
    (hc : ∀ p, c p ≠ 0 → ∀ i ∈ Z, p.2 i = 0) : killVars Z c = c := by
  classical
  ext p
  rw [killVars_apply]
  split_ifs with h
  · rfl
  · exact (not_not.1 fun h' => h (hc p h')).symm

variable [DecidableEq ι]

/-- Setting `U_j` to zero after the variables of `Z` sets those of `insert j Z` to zero. -/
theorem killVar_killVars (Z : Finset ι) (j : ι) (c : (σ × (ι → ℕ)) →₀ ZMod 2) :
    killVar (ZMod 2) σ j (killVars Z c) = killVars (insert j Z) c := by
  classical
  ext p
  rw [killVar_apply, killVars_apply, killVars_apply]
  simp only [Finset.forall_mem_insert]
  by_cases h : p.2 j = 0 <;> simp [h]

/-- The other variables commute with setting the variables of `Z` to zero. -/
theorem killVars_mulVar {Z : Finset ι} {j : ι} (hj : j ∉ Z) (c : (σ × (ι → ℕ)) →₀ ZMod 2) :
    killVars Z (mulVar (ZMod 2) σ j c) = mulVar (ZMod 2) σ j (killVars Z c) := by
  classical
  ext p
  rw [killVars_apply]
  by_cases hp : p.2 j = 0
  · simp [mulVar_apply_of_eq_zero j _ p hp]
  · obtain ⟨q, rfl⟩ : ∃ q : σ × (ι → ℕ), (q.1, q.2 + Pi.single j 1) = p := by
      refine ⟨(p.1, p.2 - Pi.single j 1), Prod.ext rfl (funext fun i => ?_)⟩
      by_cases hij : i = j
      · subst hij
        simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
        omega
      · simp [Pi.single_eq_of_ne hij]
    rw [mulVar_apply_add, mulVar_apply_add, killVars_apply]
    refine if_congr (forall₂_congr fun i hi => ?_) rfl rfl
    simp [Pi.single_eq_of_ne (ne_of_mem_of_not_mem hi hj)]

/-- A variable of `Z` becomes zero. -/
theorem killVars_mulVar_of_mem {Z : Finset ι} {j : ι} (hj : j ∈ Z)
    (c : (σ × (ι → ℕ)) →₀ ZMod 2) : killVars Z (mulVar (ZMod 2) σ j c) = 0 := by
  classical
  ext p
  rw [killVars_apply, Finsupp.zero_apply]
  split_ifs with h
  · exact mulVar_apply_of_eq_zero j c p (h j hj)
  · rfl

/-- An operator that commutes with the variables passes to the complex with the variables of `Z`
set to zero. -/
theorem killVars_comp_killVars (T : ((σ × (ι → ℕ)) →₀ ZMod 2) →ₗ[ZMod 2] ((σ × (ι → ℕ)) →₀ ZMod 2))
    (hT : ∀ i, mulVar (ZMod 2) σ i ∘ₗ T = T ∘ₗ mulVar (ZMod 2) σ i) (Z : Finset ι)
    (c : (σ × (ι → ℕ)) →₀ ZMod 2) : killVars Z (T (killVars Z c)) = killVars Z (T c) := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single p a =>
    by_cases hp : ∀ i ∈ Z, p.2 i = 0
    · rw [killVars_eq_self (c := Finsupp.single p a) fun q hq => by
        rwa [show q = p from not_not.1 fun h => hq (Finsupp.single_eq_of_ne h)]]
    · push Not at hp
      obtain ⟨i, hi, hpi⟩ := hp
      have hs : Finsupp.single p a =
          mulVar (ZMod 2) σ i (Finsupp.single (p.1, p.2 - Pi.single i 1) a) := by
        rw [mulVar_single]
        refine congrArg₂ _ (Prod.ext rfl (funext fun l => ?_)) rfl
        by_cases hl : l = i
        · subst hl
          simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
          omega
        · simp [Pi.single_eq_of_ne hl]
      rw [hs, killVars_mulVar_of_mem hi, map_zero, map_zero,
        ← LinearMap.comp_apply T, ← hT i, LinearMap.comp_apply, killVars_mulVar_of_mem hi]

/-- The chains on the generators whose exponents vanish on `Z` and that satisfy `P`. -/
noncomputable def varSupported (Z : Finset ι) (P : σ × (ι → ℕ) → Prop) :
    Submodule (ZMod 2) ((σ × (ι → ℕ)) →₀ ZMod 2) :=
  Finsupp.supported (ZMod 2) (ZMod 2) {p | (∀ i ∈ Z, p.2 i = 0) ∧ P p}

omit [DecidableEq ι] in
/-- Membership in such a span. -/
theorem mem_varSupported {Z : Finset ι} {P : σ × (ι → ℕ) → Prop} {c : (σ × (ι → ℕ)) →₀ ZMod 2} :
    c ∈ varSupported Z P ↔ ∀ p, c p ≠ 0 → (∀ i ∈ Z, p.2 i = 0) ∧ P p := by
  simp [varSupported, Finsupp.mem_supported, Set.subset_def]

omit [DecidableEq ι] in
/-- Setting the variables of `Z` to zero fixes the pieces. -/
theorem killVars_of_mem {Z : Finset ι} {P : σ × (ι → ℕ) → Prop} {c : (σ × (ι → ℕ)) →₀ ZMod 2}
    (hc : c ∈ varSupported Z P) : killVars Z c = c :=
  killVars_eq_self fun p hp => (mem_varSupported.1 hc p hp).1

omit [DecidableEq ι] in
/-- An operator that carries the generators satisfying `P` to chains satisfying `Q` does so
modulo the variables of `Z`. -/
theorem killVars_map_mem
    {T : ((σ × (ι → ℕ)) →₀ ZMod 2) →ₗ[ZMod 2] ((σ × (ι → ℕ)) →₀ ZMod 2)}
    {P Q : σ × (ι → ℕ) → Prop} (hT : ∀ p q, P p → T (Finsupp.single p 1) q ≠ 0 → Q q)
    (Z : Finset ι) {c : (σ × (ι → ℕ)) →₀ ZMod 2} (hc : c ∈ varSupported Z P) :
    killVars Z (T c) ∈ varSupported Z Q := by
  classical
  rw [mem_varSupported]
  intro q hq
  rw [killVars_apply] at hq
  split_ifs at hq with hZ
  swap
  · exact absurd rfl hq
  refine ⟨hZ, ?_⟩
  rw [← c.sum_single, Finsupp.sum, map_sum, Finsupp.finsetSum_apply] at hq
  obtain ⟨p, hp, hpq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
  rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply] at hpq
  exact hT p q (mem_varSupported.1 hc p (Finsupp.mem_support_iff.1 hp)).2
    (right_ne_zero_of_mul hpq)

variable (deg lev : σ × (ι → ℕ) → ℤ)

/-- The part of degree `e` of the complex in which the variables of `Z` are zero. -/
noncomputable abbrev varGrade (Z : Finset ι) (e : ℤ) :
    Submodule (ZMod 2) ((σ × (ι → ℕ)) →₀ ZMod 2) :=
  varSupported Z fun p => deg p = e

/-- The level `s` of the complex in which the variables of `Z` are zero. -/
noncomputable abbrev varLevel (Z : Finset ι) (s : ℤ) :
    Submodule (ZMod 2) ((σ × (ι → ℕ)) →₀ ZMod 2) :=
  varSupported Z fun p => lev p ≤ s

variable {deg lev}

/-- **One variable more set to zero.**  If the variable `U_j` is homotopic by `H`, of bidegree
`(-1, -1)`, to a variable `U_i` with `i ∈ Z`, then `(b, a) ↦ b + H a` modulo `U_j` is bijective on
the homology of every level and degree. -/
theorem isLevelQuasiIso_killVar
    (hdeg : ∀ p l, deg (p.1, p.2 + Pi.single l 1) = deg p - 2)
    (hlev : ∀ p l, lev (p.1, p.2 + Pi.single l 1) = lev p - 1)
    {D H : ((σ × (ι → ℕ)) →₀ ZMod 2) →ₗ[ZMod 2] ((σ × (ι → ℕ)) →₀ ZMod 2)}
    (hDU : ∀ l, mulVar (ZMod 2) σ l ∘ₗ D = D ∘ₗ mulVar (ZMod 2) σ l)
    (hHU : ∀ l, mulVar (ZMod 2) σ l ∘ₗ H = H ∘ₗ mulVar (ZMod 2) σ l)
    (hDD : ∀ c, D (D c) = 0)
    (hDp : ∀ p q, D (Finsupp.single p 1) q ≠ 0 → deg q = deg p - 1 ∧ lev q ≤ lev p)
    (hHp : ∀ p q, H (Finsupp.single p 1) q ≠ 0 → deg q = deg p - 1 ∧ lev q ≤ lev p - 1)
    {Z : Finset ι} {i j : ι} (hi : i ∈ Z) (hj : j ∉ Z)
    (hH : ∀ c, D (H c) + H (D c) = mulVar (ZMod 2) σ j c + mulVar (ZMod 2) σ i c) :
    IsLevelQuasiIso
      (fun e => (varGrade deg Z e).toAddSubgroup.prod (varGrade deg Z (e + 1)).toAddSubgroup)
      (fun s => (varLevel lev Z s).toAddSubgroup.prod (varLevel lev Z (s + 1)).toAddSubgroup)
      ((killVars Z ∘ₗ D).prodMap (killVars Z ∘ₗ D)).toAddMonoidHom
      (fun e => (varGrade deg (insert j Z) e).toAddSubgroup)
      (fun s => (varLevel lev (insert j Z) s).toAddSubgroup)
      (killVars (insert j Z) ∘ₗ D).toAddMonoidHom
      (killVar (ZMod 2) σ j ∘ₗ (LinearMap.fst (ZMod 2) _ _ +
        (killVars Z ∘ₗ H) ∘ₗ LinearMap.snd (ZMod 2) _ _)).toAddMonoidHom := by
  classical
  have hkill : ∀ {P : σ × (ι → ℕ) → Prop} {v}, v ∈ varSupported Z P →
      killVar (ZMod 2) σ j v ∈ varSupported (insert j Z) P := fun {P v} hv => by
    refine mem_varSupported.2 fun p hp => ?_
    rw [killVar_apply] at hp
    split_ifs at hp with hpj
    swap
    · exact absurd rfl hp
    obtain ⟨h1, h2⟩ := mem_varSupported.1 hv p hp
    exact ⟨Finset.forall_mem_insert .. |>.2 ⟨hpj, h1⟩, h2⟩
  have hhtp : ∀ v, killVars Z (D (killVars Z (H v))) + killVars Z (H (killVars Z (D v))) =
      mulVar (ZMod 2) σ j (killVars Z v) := fun v => by
    rw [killVars_comp_killVars D hDU, killVars_comp_killVars H hHU, ← map_add, hH, map_add,
      killVars_mulVar hj, killVars_mulVar_of_mem hi, add_zero]
  refine isLevelQuasiIso_variableCone (mulVar (ZMod 2) σ j) (killVars Z ∘ₗ H) _
    (fun v => ?_) (fun e v hv => ?_) (fun s v hv => ?_) (fun e v hv => hkill hv)
    (fun s v hv => hkill hv) (fun e s w hwe hws => ?_) (fun e s v hve hvs h0 => ?_)
    (mulVar_injective j) (fun v => ?_) (fun v => ?_) (fun e v hv => ?_) (fun s v hv => ?_)
    (fun e v hv => ?_) (fun v => ?_)
  · simp only [LinearMap.comp_apply]
    rw [killVars_comp_killVars D hDU, hDD, map_zero]
  · exact killVars_map_mem (fun p q hp h => (hDp p q h).1.trans (by rw [hp])) Z hv
  · exact killVars_map_mem (fun p q hp h => (hDp p q h).2.trans hp) Z hv
  · refine ⟨w, mem_varSupported.2 fun p hp => ?_, mem_varSupported.2 fun p hp => ?_,
      killVar_eq_self j w fun p hp =>
        (mem_varSupported.1 hwe p hp).1 j (Finset.mem_insert_self _ _)⟩
    · obtain ⟨h1, h2⟩ := mem_varSupported.1 hwe p hp
      exact ⟨fun l hl => h1 l (Finset.mem_insert_of_mem hl), h2⟩
    · obtain ⟨h1, h2⟩ := mem_varSupported.1 hws p hp
      exact ⟨fun l hl => h1 l (Finset.mem_insert_of_mem hl), h2⟩
  · obtain ⟨a, rfl⟩ : v ∈ LinearMap.range (mulVar (ZMod 2) σ j) :=
      ker_killVar (k := ZMod 2) (σ := σ) j ▸ h0
    refine ⟨a, mem_varSupported.2 fun p hp => ?_, mem_varSupported.2 fun p hp => ?_, rfl⟩
    · obtain ⟨h1, h2⟩ := mem_varSupported.1 hve _ (by rwa [mulVar_apply_add])
      refine ⟨fun l hl => by simpa [Pi.single_eq_of_ne (ne_of_mem_of_not_mem hl hj)] using h1 l hl,
        ?_⟩
      rw [hdeg] at h2
      omega
    · obtain ⟨h1, h2⟩ := mem_varSupported.1 hvs _ (by rwa [mulVar_apply_add])
      refine ⟨fun l hl => by simpa [Pi.single_eq_of_ne (ne_of_mem_of_not_mem hl hj)] using h1 l hl,
        ?_⟩
      rw [hlev] at h2
      omega
  · simp only [LinearMap.comp_apply]
    rw [killVar_killVars, ← killVars_comp_killVars D hDU, ← killVars_comp_killVars D hDU
      (insert j Z) (killVar (ZMod 2) σ j v), ← killVar_killVars Z j v]
    congr 2
    ext p
    simp only [killVar_apply, killVars_apply, Finset.forall_mem_insert]
    by_cases h : p.2 j = 0 <;> simp [h]
  · simp only [LinearMap.comp_apply]
    rw [← killVars_mulVar hj, ← LinearMap.comp_apply (mulVar (ZMod 2) σ j), hDU j]
    rfl
  · exact killVars_map_mem
      (fun p q (hp : deg p = e + 1) h => by have := (hHp p q h).1; omega) Z hv
  · exact killVars_map_mem
      (fun p q (hp : lev p ≤ s + 1) h => by have := (hHp p q h).2; omega) Z hv
  · simp only [LinearMap.comp_apply]
    rw [hhtp, killVars_of_mem hv]
  · simp only [LinearMap.comp_apply]
    rw [hhtp]
    exact LinearMap.mem_ker.1 (ker_killVar (k := ZMod 2) (σ := σ) j ▸
      LinearMap.mem_range_self _ _)

end GridConcordance
