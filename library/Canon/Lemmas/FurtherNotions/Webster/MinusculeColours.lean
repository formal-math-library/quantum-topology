import Canon.Lemmas.Crystal.Loop.Simple
import Canon.Lemmas.FloerLinks.Webster.ColouringCompare
import Canon.Lemmas.FloerLinks.Webster.MinusculeWeights
import Canon.Lemmas.FloerLinks.Webster.WeightBasis
import Canon.Lemmas.FloerLinks.Webster.WeightLines

/-!
# The minuscule colours

A dominant weight `λ` is minuscule exactly when every weight of its orbit takes only the values
`-1`, `0`, `1` on the simple coroots, that is, when `λ` does so on all coroots.

## Main statements

* `FurtherNotions.Webster.exists_weightSpace_ne_bot_of_weightWord`: the weights of `V(λ)` are permuted
  by the Weyl group.
* `FurtherNotions.Webster.exists_weightWord_eq_of_isMinusculeWeight`: the weights of `V(λ)` are those
  of the orbit of `λ` if `λ` takes only the values `-1`, `0`, `1` on the coroots.
* `FurtherNotions.Webster.isMinuscule_iff`: the criterion for the colours of a colouring.
-/

namespace FurtherNotions.Webster

open QuantumGroup QuantumGroup.IntegrableModule QuantumGroup.IntegrableModule.RootForm
open FloerLinks.Webster FoamCat.Webster

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) (n : I → ℕ)

/-- If the reflection of a weight along a word is a weight of `V(λ)`, then so is the weight. -/
theorem exists_weightSpace_ne_bot_of_weightWord (hC : C.IsFiniteType) (l : List I) {ν : I →₀ ℕ}
    {x : I → ℤ} (hν : weightCoords C n ν = C.weightWord l x) (h : weightSpace C n ν ≠ ⊥) :
    ∃ ν', weightCoords C n ν' = x ∧ weightSpace C n ν' ≠ ⊥ := by
  by_contra! hne
  obtain ⟨y, hy, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have h1 := prod_map_braidOp_mem C n hC l hν hy (p := ⊥) fun ν' h' => (hne ν' h').le
  exact h0 (prod_map_braidOp_injective C n hC l.reverse
    (((Submodule.mem_bot _).1 h1).trans (map_zero _).symm))

omit [DecidableEq I] in
/-- No weight of `V(λ)` lies above `λ`. -/
theorem not_weightCoords_eq_add (hC : C.IsFiniteType) {β : I →₀ ℤ} (hβ : 0 ≤ β) (h0 : β ≠ 0)
    (ν : I →₀ ℕ) : weightCoords C n ν ≠ (fun i => (n i : ℤ)) + C.toWeight β := by
  intro h
  have h1 : C.toWeight ((fun j => (ν j : ℤ)) + β) = C.toWeight 0 := by
    funext j
    have := congrFun h j
    simp only [weightCoords, CartanDatum.toWeight_apply, Pi.add_apply, Pi.sub_apply, add_mul,
      Finset.sum_add_distrib, Pi.zero_apply, zero_mul, Finset.sum_const_zero] at this ⊢
    linarith
  refine h0 (Finsupp.ext fun j => ?_)
  have h2 := congrFun (hC.toWeight_injective h1) j
  have h3 : 0 ≤ β j := Finsupp.le_def.1 hβ j
  simp only [Pi.add_apply, Pi.zero_apply] at h2
  show β j = 0
  omega

/-- When `λ` takes only the values `-1`, `0`, `1` on the coroots, every weight of `V(λ)` is a
reflection of `λ`. -/
theorem exists_weightWord_eq_of_isMinusculeWeight (hC : C.IsFiniteType)
    (hn : IsMinusculeWeight C fun i => (n i : ℤ)) :
    ∀ (d : ℕ) (ν : I →₀ ℕ), ν.degree = d → weightSpace C n ν ≠ ⊥ →
      ∃ l, weightCoords C n ν = C.weightWord l fun i => (n i : ℤ) := by
  intro d
  induction d with
  | zero =>
    intro ν hν _
    obtain rfl := (Finsupp.degree_eq_zero_iff ν).1 hν
    refine ⟨[], funext fun j => ?_⟩
    rw [weightCoords_apply, Finsupp.sum_zero_index, sub_zero]
    rfl
  | succ d ih =>
    intro ν hν h
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    obtain ⟨i, hi⟩ : ∃ i, opE C n i y ≠ 0 := by
      by_contra! hE
      exact hy0 (noSingular C n ν ν le_rfl (fun h0 => by simp [h0] at hν) y hy hE)
    have hνi : ν i ≠ 0 := fun h0 => hi (opE_eq_zero_of_mem_weightSpace C n i hy h0)
    obtain ⟨ν', rfl⟩ : ∃ ν', ν = ν' + Finsupp.single i 1 :=
      ⟨_, LusztigAlgebraB.eq_tsub_add_single hνi⟩
    rw [map_add, Finsupp.degree_single, Nat.add_right_cancel_iff] at hν
    obtain ⟨l, hl⟩ := ih ν' hν fun hb => hi
      ((Submodule.eq_bot_iff _).1 hb _ (opE_mem_weightSpace C n i hy))
    obtain ⟨g, hg, hgx⟩ := exists_mem_weylGroup_eq_weightWord (C := C) l
    have hx : weightCoords C n (ν' + Finsupp.single i 1) =
        g (fun j => (n j : ℤ)) - C.simpleRoot i := by
      rw [hgx, ← hl]
      funext j
      simp [weightCoords, CartanDatum.toWeight_apply, CartanDatum.simpleRoot, add_mul,
        Finset.sum_add_distrib, Finsupp.single_apply]
      ring
    set β := C.wordProd l.reverse (Finsupp.single i 1)
    have hβ0 : β ≠ 0 := C.wordProd_single_ne_zero l.reverse i
    have hβ : g (C.toWeight β) = C.simpleRoot i := by
      rw [CartanDatum.toWeight_wordProd, hgx, C.weightWord_weightWord_reverse,
        ← CartanDatum.toWeight_single, Finsupp.single_eq_pi_single]
    have hw : ∀ x, C.weightWord l x = g x := fun x => (hgx x).symm
    obtain ⟨h1, h2⟩ := hn g hg i
    rcases h2.lt_or_eq with h2 | h2
    · exfalso
      rcases C.wordProd_single_nonneg_or_nonpos l.reverse i with hpos | hneg
      · obtain ⟨ν₁, hν₁, hb⟩ := exists_weightSpace_ne_bot_of_weightWord C n hC [i]
          (x := g (fun j => (n j : ℤ)) + (1 - g (fun j => (n j : ℤ)) i) • C.simpleRoot i) (by
            rw [hx]
            funext j
            simp [CartanDatum.weightWord, CartanDatum.simpleReflection, CartanDatum.simpleRoot,
              C.cartan_diag]
            ring) h
        obtain ⟨ν₂, hν₂, -⟩ := exists_weightSpace_ne_bot_of_weightWord C n hC l
          (x := (fun j => (n j : ℤ)) + (1 - g (fun j => (n j : ℤ)) i) • C.toWeight β) (by
            rw [hν₁, hw, map_add, map_smul, hβ]) hb
        obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h2.le)
        rw [hm, ← CartanDatum.toWeight_smul, ← Finsupp.coe_smul] at hν₂
        refine not_weightCoords_eq_add C n hC (smul_nonneg m.cast_nonneg hpos)
          (smul_ne_zero (fun h0 => ?_) hβ0) ν₂ hν₂
        omega
      · obtain ⟨ν₁, hν₁, hb⟩ := exists_weightSpace_ne_bot_of_weightWord C n hC l
          (x := (fun j => (n j : ℤ)) + C.toWeight (-β)) (by
            rw [hx, hw, map_add]
            refine (sub_eq_add_neg _ _).trans (congrArg _ ?_)
            exact (congrArg Neg.neg hβ.symm).trans ((map_neg g _).symm.trans
              (congrArg g (CartanDatum.toWeight_neg C β).symm))) h
        exact not_weightCoords_eq_add C n hC (neg_nonneg.2 hneg) (neg_ne_zero.2 hβ0) ν₁ hν₁
    · refine ⟨i :: l, ?_⟩
      rw [hx, CartanDatum.weightWord_cons, hw, CartanDatum.simpleReflection, h2, one_smul]

variable {C} {hC : C.IsFiniteType} {hN : C.IsNormalized} {w : List I}

/-- **The minuscule colours.**  A colour is minuscule exactly when every weight of its orbit under
the Weyl group takes only the values `-1`, `0`, `1` on the simple coroots. -/
theorem isMinuscule_iff (S : STData C hC hN w) (col : Colouring C hC hN S.q w) (μ : I → ℕ) :
    col.IsMinuscule μ ↔ IsMinusculeWeight C fun i => (μ i : ℤ) := by
  refine ⟨.of_colouring col, fun hμ x hx => ?_⟩
  obtain ⟨N, e, deg, top, low, he, hspan, htop, hlow⟩ := exists_weightBasis C μ hC S.longest
  obtain ⟨f, -, -, hf, -⟩ := exists_linearEquiv_colouring S col μ e deg he hspan htop hlow
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hx
  obtain ⟨s, hs⟩ := Function.ne_iff.1 (mt (LinearEquiv.map_eq_zero_iff f).1 hv0)
  have hx' : basisWeight (ReductiveDatum.simplyConnected C hC hN) (fun i => (μ i : ℤ)) deg s = x :=
    by_contra fun h => hs ((hf x v).1 hv s h)
  obtain ⟨l, hl⟩ := exists_weightWord_eq_of_isMinusculeWeight C μ hC hμ _ (deg s) rfl fun hb =>
    e.ne_zero s ((Submodule.eq_bot_iff _).1 hb _ (he s))
  obtain ⟨g, hg, hgx⟩ := exists_mem_weylGroup_eq_weightWord (C := C) l
  refine ⟨g, hg, ?_⟩
  rw [hgx, ← hl, ← hx']
  funext j
  rw [weightCoords_apply, basisWeight, Pi.sub_apply, Finsupp.sum, Finsupp.sum, Finset.sum_apply]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [Pi.smul_apply, nsmul_eq_mul]
  rfl

end FurtherNotions.Webster
