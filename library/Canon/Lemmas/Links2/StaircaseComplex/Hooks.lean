/-
The hooks of a staircase complex.
-/
import Canon.FloerAnalysis.HatSurgeryComplex
import Canon.Published2.StaircaseComplex
import Mathlib.Algebra.Field.ZMod

/-!
# The hooks of a staircase complex

The hook `C{max (i, j - s) = 0}` of a staircase complex has one basis element for each generator.
Its differential takes `yₖ` to `xₖ₋₁` when the Alexander grading of `yₖ` is at least `s`, to `xₖ`
when it is at most `s`, and to their sum when it is `s`.  So it has rank `n`, and the homology has
rank one.

## Main result

* `Published2.IsStaircaseComplex.finrank_hook`: the homology of a hook has rank one.
-/

noncomputable section

namespace Published2.IsStaircaseComplex

open Finsupp FloerAnalysis KnotFloer

variable {G : Type*} (C : KnotComplex G) (s : ℤ)

/-- The basis of a hook: there is one element for each generator. -/
private def hookEquiv : G ≃ regionBasis C.alexander (hookRegion s) where
  toFun x := ⟨(x, -max 0 (C.alexander x - s)), by
    simp only [regionBasis, hookRegion, Set.mem_ofPred_eq]
    omega⟩
  invFun p := p.1.1
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext rfl (by
    have := p.2
    simp only [regionBasis, hookRegion, Set.mem_ofPred_eq] at this
    change -max 0 (C.alexander p.1.1 - s) = p.1.2
    omega))

/-- The differential of a hook. -/
private abbrev hookD : Module.End (ZMod 2) (regionBasis C.alexander (hookRegion s) →₀ ZMod 2) :=
  (region C (hookRegion s) (ordConnected_hookRegion s)).differential

/-- The differential of a hook at the upper end of two steps. -/
private theorem hookD_single_add {x y x' : G} {p : ℕ} (hp : 0 < p)
    (hx : C.alexander x = C.alexander y + p) (hx' : C.alexander x' < C.alexander y)
    (hy : C.differential (single y 1) = single x (MvPolynomial.X 0 ^ p) + single x' 1) :
    hookD C s (single (hookEquiv C s y) 1) =
      (if s ≤ C.alexander y then single (hookEquiv C s x) 1 else 0) +
        if C.alexander y ≤ s then single (hookEquiv C s x') 1 else 0 := by
  classical
  ext q
  obtain ⟨z, rfl⟩ := (hookEquiv C s).surjective q
  rw [projection_apply_single, infinityDifferential_single]
  change toInfinity _ (C.differential (single y 1)) _ = _
  rw [hy, map_add, MvPolynomial.X_pow_eq_monomial,
    toInfinity_single_monomial, show (1 : MvPolynomial (Fin 1) (ZMod 2)) =
      MvPolynomial.monomial 0 1 from rfl, toInfinity_single_monomial, coe_add,
    coe_add, Pi.add_apply, Pi.add_apply, single_eq_same]
  have key : ∀ (P : Prop) [Decidable P] (x : G) (a : ℤ),
      (x = z → (a = -max 0 (C.alexander z - s) ↔ P)) →
      single (x, a) (1 : ZMod 2) (hookEquiv C s z).1 =
        (if P then single (hookEquiv C s x) 1 else 0 : _ →₀ ZMod 2) (hookEquiv C s z) :=
    fun P _ x a h => by
      have hz : (hookEquiv C s z).1 = (z, -max 0 (C.alexander z - s)) := rfl
      by_cases hx : x = z
      · subst hx
        rw [hz]
        by_cases hP : P
        · rw [if_pos hP, (h rfl).2 hP, single_eq_same, single_eq_same]
        · rw [if_neg hP, coe_zero, Pi.zero_apply, single_apply, if_neg]
          exact fun e => hP ((h rfl).1 (congrArg Prod.snd e))
      · have h3 : hookEquiv C s x ≠ hookEquiv C s z := fun e => hx ((hookEquiv C s).injective e)
        rw [hz, single_apply, if_neg fun e => hx (congrArg Prod.fst e)]
        split_ifs
        · rw [single_apply, if_neg h3]
        · rfl
  have ha : (hookEquiv C s y).1.2 = -max 0 (C.alexander y - s) := rfl
  refine congrArg₂ (· + ·) (key _ _ _ ?_) (key _ _ _ ?_)
  · rintro rfl
    rw [ha]
    omega
  · rintro rfl
    rw [ha, coe_zero, Pi.zero_apply]
    omega

/-- The differential of a hook at the end of a step. -/
private theorem hookD_single_eq_zero {x : G} (h : C.differential (single x 1) = 0) :
    hookD C s (single (hookEquiv C s x) 1) = 0 := by
  ext q
  rw [projection_apply_single, infinityDifferential_single]
  change toInfinity _ (C.differential (single x 1)) _ = _
  rw [h, map_zero]
  rfl

/-- The rank of the homology, the rank of the differential and the dimension. -/
private theorem finrank_add {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] (f : V →ₗ[ZMod 2] V) (h : f ∘ₗ f = 0) :
    Module.finrank (ZMod 2) (HeegaardFloer.differentialHomology f) +
      2 * Module.finrank (ZMod 2) (LinearMap.range f) = Module.finrank (ZMod 2) V := by
  have h1 := ((LinearMap.range f).comap (LinearMap.ker f).subtype).finrank_quotient_add_finrank
  rw [(Submodule.comapSubtypeEquivOfLe (LinearMap.range_le_ker_iff.2 h)).finrank_eq] at h1
  change Module.finrank (ZMod 2) (↥(LinearMap.ker f) ⧸
    (LinearMap.range f).comap (LinearMap.ker f).subtype) + _ = _
  have := f.finrank_range_add_finrank_ker
  omega

variable {C} in
/-- The hooks of a staircase complex have homology of rank one. -/
theorem finrank_hook (hC : IsStaircaseComplex C) :
    Module.finrank (ZMod 2) (hatSurgeryHomology C s) = 1 := by
  classical
  obtain ⟨n, x, y, hb, hx, hy⟩ := hC
  choose h1 p hp h2 h3 using hy
  let e : Fin (n + 1) ⊕ Fin n ≃ regionBasis C.alexander (hookRegion s) :=
    (Equiv.ofBijective _ hb).trans (hookEquiv C s)
  have hD (k : Fin n) := hookD_single_add C s (hp k) (h2 k) (h1 k) (h3 k)
  have : Finite (regionBasis C.alexander (hookRegion s)) := .of_equiv _ e
  let φ : (Fin n →₀ ZMod 2) →ₗ[ZMod 2] _ := linearCombination (ZMod 2) fun k =>
    hookD C s (single (e (.inr k)) 1)
  let π : (regionBasis C.alexander (hookRegion s) →₀ ZMod 2) →ₗ[ZMod 2] (Fin n →₀ ZMod 2) :=
    linearCombination (ZMod 2) fun q => Sum.elim 0 (fun k => single k 1) (e.symm q)
  let w : Fin (n + 1) → (Fin n →₀ ZMod 2) := fun j => ∑ k,
    if (k.castSucc = j ∧ s ≤ C.alexander (y k)) ∨ (k.succ = j ∧ C.alexander (y k) < s) then
      single k 1 else 0
  let L : (regionBasis C.alexander (hookRegion s) →₀ ZMod 2) →ₗ[ZMod 2]
      (Fin n →₀ ZMod 2) := linearCombination (ZMod 2) fun q => Sum.elim w 0 (e.symm q)
  have h4 : hookD C s = φ ∘ₗ π := by
    refine Finsupp.lhom_ext' fun q => LinearMap.ext_ring ?_
    obtain ⟨z, rfl⟩ := e.surjective q
    simp only [LinearMap.comp_apply, lsingle_apply, π, linearCombination_single, one_smul,
      Equiv.symm_apply_apply]
    rcases z with j | k
    · exact (hookD_single_eq_zero C s (hx j)).trans (map_zero _).symm
    · simp [φ]
  have h5 : LinearMap.range π = ⊤ := by
    refine LinearMap.range_eq_top.2 fun v => ⟨v.mapDomain (e ∘ Sum.inr), ?_⟩
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => rw [mapDomain_add, map_add, hu, hv]
    | single k c => simp [π, mapDomain_single]
  have h6 : L ∘ₗ φ = LinearMap.id := by
    refine Finsupp.lhom_ext' fun k => LinearMap.ext_ring ?_
    have hw : ∀ j, L (single (hookEquiv C s (x j)) 1) = w j := fun j => by
      change L (single (e (.inl j)) 1) = w j
      simp only [L, linearCombination_single, one_smul, Equiv.symm_apply_apply, Sum.elim_inl]
    have hφ : φ (single k 1) =
        (if s ≤ C.alexander (y k) then single (hookEquiv C s (x k.castSucc)) 1 else 0) +
        if C.alexander (y k) ≤ s then single (hookEquiv C s (x k.succ)) 1 else 0 :=
      (linearCombination_single _ _ _).trans ((one_smul _ _).trans (hD k))
    have hk : ∀ i : Fin n, k.castSucc = i.succ → C.alexander (y k) < C.alexander (y i) :=
      fun i h => by
        have h7 := h2 k
        have h8 := h1 i
        rw [h] at h7
        have h9 := hp k
        omega
    have hk' : ∀ i : Fin n, k.succ = i.castSucc → C.alexander (y i) < C.alexander (y k) :=
      fun i h => by
        have h7 := h1 k
        have h8 := h2 i
        rw [h] at h7
        have h9 := hp i
        omega
    have h7 : s ≤ C.alexander (y k) → w k.castSucc = single k 1 := fun h => by
      have hc : ∀ i : Fin n, (i.castSucc = k.castSucc ∧ s ≤ C.alexander (y i)) ∨
          (i.succ = k.castSucc ∧ C.alexander (y i) < s) ↔ i = k := fun i => by
        constructor
        · rintro (⟨h', -⟩ | ⟨h', h''⟩)
          · exact Fin.castSucc_injective _ h'
          · have := hk i h'.symm
            omega
        · rintro rfl
          exact Or.inl ⟨rfl, h⟩
      simp only [w, hc]
      simp
    have h8 : C.alexander (y k) ≤ s →
        w k.succ = if C.alexander (y k) < s then single k 1 else 0 := fun h => by
      have hc : ∀ i : Fin n, (i.castSucc = k.succ ∧ s ≤ C.alexander (y i)) ∨
          (i.succ = k.succ ∧ C.alexander (y i) < s) ↔ i = k ∧ C.alexander (y k) < s := fun i => by
        constructor
        · rintro (⟨h', h''⟩ | ⟨h', h''⟩)
          · have := hk' i h'.symm
            omega
          · obtain rfl := Fin.succ_injective _ h'
            exact ⟨rfl, h''⟩
        · rintro ⟨rfl, h'⟩
          exact Or.inr ⟨rfl, h'⟩
      simp only [w, hc]
      by_cases h' : C.alexander (y k) < s <;> simp [h']
    change L (φ (single k 1)) = single k 1
    rw [hφ, map_add, apply_ite L, apply_ite L, hw, hw, map_zero]
    rcases lt_trichotomy (C.alexander (y k)) s with h | h | h
    · rw [if_neg (by omega), if_pos h.le, h8 h.le, if_pos h, zero_add]
    · rw [if_pos h.ge, if_pos h.le, h7 h.ge, h8 h.le, if_neg (by omega), add_zero]
    · rw [if_pos h.le, if_neg (by omega), h7 h.le, add_zero]
  have h7 : Module.finrank (ZMod 2) (LinearMap.range (hookD C s)) = n := by
    rw [h4, LinearMap.range_comp_of_range_eq_top _ h5, LinearMap.finrank_range_of_inj,
      Module.finrank_finsupp_self, Fintype.card_fin]
    exact Function.LeftInverse.injective (g := L) fun v => LinearMap.congr_fun h6 v
  have h8 := finrank_add (hookD C s)
    (region C (hookRegion s) (ordConnected_hookRegion s)).differential_sq
  rw [h7, ← (Finsupp.domLCongr e).finrank_eq, Module.finrank_finsupp_self, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin] at h8
  change Module.finrank (ZMod 2) (HeegaardFloer.differentialHomology (hookD C s)) = 1
  omega

end Published2.IsStaircaseComplex
