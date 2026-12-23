import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.NormalQuotient.Family
import Canon.Lemmas.Algebra.LeadingKoszul.Complex

/-!
# Powers of the variables of a leading basis

Let `z r` have the leading monomial of the `l r`-th power of the variable `r` and commute up to
scalars with the monomials, the torus and each other, and let `n t` times the `t`-th unit vector
commute with everything.  Then the `x ρ * K μ * ∏ z r ^ q r`, `ρ r < l r`, form a basis.  In it
the `z r` and the `K (n t e t) - 1` act by shifts, so they form a regular family of normal
elements.

## Main definitions

* `LeadingPBW.PowerFamily`: the data.
* `LeadingPBW.PowerFamily.member`: the family.

## Main statements

* `LeadingPBW.PowerFamily.isRegularNormalFamily_member`: it is regular.
-/

noncomputable section

universe u

open Submodule

namespace GarsideBaxter.FiniteGeneration.Pointed.LeadingPBW

variable {k A : Type u} {σ τ O : Type*} [Field k] [Ring A] [Algebra k A] [AddCommMonoid O]
  [LinearOrder O]

/-- The span of the members of the basis below a value of the order. -/
def below (P : LeadingPBW k A σ τ O) (o : O) : Submodule k A :=
  span k (P.basis '' {p | P.ord p.1 < o})

/-- An element whose leading term is a multiple of a member of the basis. -/
def HasLead (P : LeadingPBW k A σ τ O) (a : A) (p : (σ → ℕ) × (τ → ℤ)) : Prop :=
  ∃ c : k, c ≠ 0 ∧ a - c • P.basis p ∈ below P (P.ord p.1)

section

variable {P : LeadingPBW k A σ τ O}

/-- A member of the basis has itself as leading term. -/
theorem hasLead_basis (p : (σ → ℕ) × (τ → ℤ)) : HasLead P (P.basis p) p :=
  ⟨1, one_ne_zero, by simp⟩

/-- A nonzero multiple keeps the leading term. -/
theorem HasLead.smul {a : A} {p : (σ → ℕ) × (τ → ℤ)} (h : HasLead P a p) {r : k} (hr : r ≠ 0) :
    HasLead P (r • a) p := by
  obtain ⟨c, hc, h⟩ := h
  exact ⟨r * c, mul_ne_zero hr hc, by rw [← smul_smul, ← smul_sub]; exact smul_mem _ _ h⟩

variable [IsOrderedCancelAddMonoid O]

omit [IsOrderedCancelAddMonoid O] in
/-- A product of members of the basis. -/
theorem hasLead_basis_mul_basis (p p' : (σ → ℕ) × (τ → ℤ)) :
    HasLead P (P.basis p * P.basis p') (p.1 + p'.1, p.2 + p'.2) := by
  obtain ⟨c, hc, h⟩ := P.x_mul p.1 p'.1
  have e : P.basis p * P.basis p' = P.twist p.2 p'.1 •
      (P.x p.1 * P.x p'.1 * P.K (.ofAdd (p.2 + p'.2))) := by
    rw [P.basis_apply, P.basis_apply, mul_assoc, ← mul_assoc (P.K _), P.K_mul_x, smul_mul_assoc,
      mul_smul_comm, mul_assoc (P.x p'.1), ← map_mul, ← ofAdd_add, ← mul_assoc]
  rw [e]
  refine HasLead.smul ⟨c, hc, ?_⟩ (P.twist_ne_zero _ _)
  have hle : span k (P.basis '' {q | P.ord q.1 < P.ord (p.1 + p'.1)}) ≤
      (below P (P.ord (p.1 + p'.1))).comap
        (LinearMap.mulRight k (P.K (.ofAdd (p.2 + p'.2)))) := by
    refine span_le.2 ?_
    rintro _ ⟨q, hq, rfl⟩
    exact subset_span ⟨(q.1, q.2 + (p.2 + p'.2)), hq, (P.basis_mul_K q _).symm⟩
  have h' := hle h
  simp only [mem_comap, LinearMap.mulRight_apply, sub_mul, smul_mul_assoc] at h'
  rwa [← P.basis_apply (p.1 + p'.1, p.2 + p'.2)] at h'

/-- Leading terms multiply. -/
theorem HasLead.mul {a b : A} {p p' : (σ → ℕ) × (τ → ℤ)} (ha : HasLead P a p)
    (hb : HasLead P b p') : HasLead P (a * b) (p.1 + p'.1, p.2 + p'.2) := by
  obtain ⟨c, hc, ha⟩ := ha
  obtain ⟨d, hd, hb⟩ := hb
  have hlt : ∀ q q' : (σ → ℕ) × (τ → ℤ), P.ord q.1 + P.ord q'.1 < P.ord p.1 + P.ord p'.1 →
      P.basis q * P.basis q' ∈ below P (P.ord (p.1 + p'.1)) := fun q q' h => by
    rw [← map_add, ← map_add] at h
    obtain ⟨e, -, he⟩ := hasLead_basis_mul_basis (P := P) q q'
    have := add_mem (span_mono (Set.image_mono fun r hr => lt_trans hr h) he)
      (smul_mem (below P (P.ord (p.1 + p'.1))) e
        (subset_span ⟨(q.1 + q'.1, q.2 + q'.2), h, rfl⟩))
    rwa [sub_add_cancel] at this
  have h₁ : (a - c • P.basis p) * P.basis p' ∈ below P (P.ord (p.1 + p'.1)) := by
    refine (span_le (p := (below P _).comap (LinearMap.mulRight k (P.basis p')))).2 ?_ ha
    rintro _ ⟨q, hq, rfl⟩
    exact hlt q p' (add_lt_add_of_lt_of_le hq le_rfl)
  have h₂ : P.basis p * (b - d • P.basis p') ∈ below P (P.ord (p.1 + p'.1)) := by
    refine (span_le (p := (below P _).comap (LinearMap.mulLeft k (P.basis p)))).2 ?_ hb
    rintro _ ⟨q, hq, rfl⟩
    exact hlt p q (add_lt_add_of_le_of_lt le_rfl hq)
  have h₃ : (a - c • P.basis p) * (b - d • P.basis p') ∈ below P (P.ord (p.1 + p'.1)) := by
    have h := Submodule.mul_mem_mul ha hb
    rw [below, below, span_mul_span] at h
    refine (span_le.2 ?_) h
    rintro _ ⟨_, ⟨q, hq, rfl⟩, _, ⟨q', hq', rfl⟩, rfl⟩
    exact hlt q q' (add_lt_add hq hq')
  obtain ⟨e, he, hp⟩ := hasLead_basis_mul_basis (P := P) p p'
  refine ⟨c * d * e, mul_ne_zero (mul_ne_zero hc hd) he, ?_⟩
  have h := add_mem (add_mem (smul_mem _ d h₁) (smul_mem _ c h₂))
    (add_mem h₃ (smul_mem _ (c * d) hp))
  convert h using 1
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul]
  rw [mul_comm d c]
  abel

end

/-- Elements with the leading monomials of powers of the variables, commuting up to scalars, and
central powers of the torus. -/
structure PowerFamily [DecidableEq σ] [DecidableEq τ] (P : LeadingPBW k A σ τ O) where
  /-- The exponents of the variables. -/
  l : σ → ℕ
  /-- They are positive. -/
  l_pos : ∀ r, 0 < l r
  /-- The elements. -/
  z : σ → A
  /-- The exponents of the torus. -/
  n : τ → ℕ
  /-- They are positive. -/
  n_pos : ∀ t, 0 < n t
  /-- The leading term is the power of the variable. -/
  lead : ∀ r, HasLead P (z r) (Pi.single r (l r), 0)
  /-- The torus commutes as with the leading term. -/
  K_mul_z : ∀ μ r,
    P.K (.ofAdd μ) * z r = P.twist μ (Pi.single r (l r)) • (z r * P.K (.ofAdd μ))
  /-- The elements commute with the monomials up to scalars. -/
  z_mul_x : ∀ r α, ∃ c : k, c ≠ 0 ∧ z r * P.x α = c • (P.x α * z r)
  /-- The elements commute with each other up to scalars. -/
  z_mul_z : ∀ r s, ∃ c : k, c ≠ 0 ∧ z r * z s = c • (z s * z r)
  /-- The powers of the torus commute with the monomials. -/
  twist_n : ∀ t α, P.twist (Pi.single t (n t : ℤ)) α = 1

namespace PowerFamily

variable [DecidableEq σ] [DecidableEq τ] {P : LeadingPBW k A σ τ O} (F : PowerFamily P)

/-- The family: the powers of the variables and those of the torus less one. -/
def member : σ ⊕ τ → A :=
  Sum.elim F.z fun t => P.K (.ofAdd (Pi.single t (F.n t : ℤ))) - 1

/-- The products of powers along a list. -/
def listPow (L : List σ) (q : σ → ℕ) : A :=
  (L.map fun r => F.z r ^ q r).prod

/-- An element commutes up to a scalar with a product of powers when it does with the factors. -/
theorem exists_mul_listPow {a : A} (h : ∀ s, ∃ c : k, c ≠ 0 ∧ a * F.z s = c • (F.z s * a))
    (L : List σ) (q : σ → ℕ) : ∃ c : k, c ≠ 0 ∧ a * F.listPow L q = c • (F.listPow L q * a) := by
  have hpow : ∀ s m, ∃ c : k, c ≠ 0 ∧ a * F.z s ^ m = c • (F.z s ^ m * a) := by
    intro s m
    induction m with
    | zero => exact ⟨1, one_ne_zero, by simp⟩
    | succ m ih =>
      obtain ⟨c, hc, hm⟩ := ih
      obtain ⟨d, hd, hs⟩ := h s
      exact ⟨c * d, mul_ne_zero hc hd, by
        rw [pow_succ, ← mul_assoc, hm, smul_mul_assoc, mul_assoc, hs, mul_smul_comm, smul_smul,
          ← mul_assoc]⟩
  induction L with
  | nil => exact ⟨1, one_ne_zero, by simp [listPow]⟩
  | cons s L ih =>
    obtain ⟨c, hc, hL⟩ := ih
    obtain ⟨d, hd, hs⟩ := hpow s (q s)
    refine ⟨d * c, mul_ne_zero hd hc, ?_⟩
    simp only [listPow, List.map_cons, List.prod_cons] at hL ⊢
    rw [← mul_assoc, hs, smul_mul_assoc, mul_assoc, hL, mul_smul_comm, smul_smul, ← mul_assoc]

/-- A member times a product of powers raises its exponent. -/
theorem exists_z_mul_listPow (r : σ) (L : List σ) (hL : L.Nodup) (hr : r ∈ L) (q : σ → ℕ) :
    ∃ c : k, c ≠ 0 ∧ F.z r * F.listPow L q = c • F.listPow L (q + Pi.single r 1) := by
  induction L with
  | nil => exact absurd hr List.not_mem_nil
  | cons s L ih =>
    obtain ⟨hs, hL⟩ := List.nodup_cons.1 hL
    rcases eq_or_ne s r with rfl | hsr
    · refine ⟨1, one_ne_zero, ?_⟩
      have e : F.listPow L (q + Pi.single s 1) = F.listPow L q :=
        congrArg List.prod (List.map_congr_left fun u hu => by
          simp [show u ≠ s from fun h => hs (h ▸ hu)])
      simp only [listPow] at e
      simp only [listPow, List.map_cons, List.prod_cons, one_smul, e]
      rw [← mul_assoc, ← pow_succ', Pi.add_apply, Pi.single_eq_same]
    · obtain ⟨c, hc, hm⟩ := ih hL ((List.mem_cons.1 hr).resolve_left hsr.symm)
      obtain ⟨d, hd, hcomm⟩ := F.exists_mul_listPow (a := F.z r) (F.z_mul_z r) [s] q
      refine ⟨d * c, mul_ne_zero hd hc, ?_⟩
      simp only [listPow, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        at hcomm hm ⊢
      rw [← mul_assoc, hcomm, smul_mul_assoc, mul_assoc, hm, mul_smul_comm, smul_smul,
        Pi.add_apply, Pi.single_eq_of_ne hsr, add_zero]

variable [IsOrderedCancelAddMonoid O]

/-- The leading term of a product of powers. -/
theorem hasLead_listPow (L : List σ) (hL : L.Nodup) (q : σ → ℕ) : HasLead P (F.listPow L q)
    (fun r => if r ∈ L then F.l r * q r else 0, 0) := by
  have hone : HasLead P 1 (0, 0) := by
    simpa [← P.x_eq_basis, P.x_zero] using hasLead_basis (P := P) (0, 0)
  have hpow : ∀ s m, HasLead P (F.z s ^ m) (Pi.single s (F.l s * m), 0) := by
    intro s m
    induction m with
    | zero => simpa using hone
    | succ m ih =>
      have h := ih.mul (F.lead s)
      rw [← pow_succ] at h
      convert h using 2
      · rw [← Pi.single_add, mul_add, mul_one]
      · rw [add_zero]
  induction L with
  | nil => simpa [listPow, Pi.zero_def] using hone
  | cons s L ih =>
    obtain ⟨hs, hL⟩ := List.nodup_cons.1 hL
    have h := (hpow s (q s)).mul (ih hL)
    simp only [listPow] at h ⊢
    rw [List.map_cons, List.prod_cons]
    convert h using 2
    · funext r
      rcases eq_or_ne r s with rfl | hrs
      · simp [hs]
      · simp [hrs]
    · rw [add_zero]

variable [Fintype σ]

/-- The products of powers of all the elements. -/
def pow (q : σ → ℕ) : A := F.listPow Finset.univ.toList q

/-- The leading term of a product of all powers. -/
theorem hasLead_pow (q : σ → ℕ) : HasLead P (F.pow q) (fun r => F.l r * q r, 0) := by
  have h := F.hasLead_listPow _ (Finset.nodup_toList Finset.univ) q
  simp only [Finset.mem_toList, Finset.mem_univ, if_true] at h
  exact h

/-- The index set of the adapted basis. -/
abbrev Index := (∀ r, Fin (F.l r)) × (σ → ℕ) × (τ → ℤ)

/-- The exponent of the leading term of an adapted member. -/
def leadIndex : F.Index ≃ (σ → ℕ) × (τ → ℤ) where
  toFun p := (fun r => p.1 r + F.l r * p.2.1 r, p.2.2)
  invFun p := (fun r => ⟨p.1 r % F.l r, Nat.mod_lt _ (F.l_pos r)⟩,
    fun r => p.1 r / F.l r, p.2)
  left_inv p := by
    refine Prod.ext (funext fun r => Fin.ext ?_) (Prod.ext (funext fun r => ?_) rfl)
    · simp [Nat.mod_eq_of_lt]
    · simp [Nat.add_mul_div_left _ _ (F.l_pos r)]
  right_inv p := Prod.ext (funext fun r => Nat.mod_add_div _ _) rfl

/-- The members of the adapted basis. -/
def adapted (p : F.Index) : A :=
  P.x (fun r => p.1 r) * P.K (.ofAdd p.2.2) * F.pow p.2.1

/-- The leading term of an adapted member. -/
theorem hasLead_adapted (p : F.Index) : HasLead P (F.adapted p) (F.leadIndex p) := by
  have h := (hasLead_basis (P := P) (fun r => (p.1 r : ℕ), p.2.2)).mul (F.hasLead_pow p.2.1)
  rw [P.basis_apply] at h
  simpa [leadIndex, adapted, Pi.add_def] using h

/-- The adapted members form a basis. -/
def adaptedBasis : Module.Basis F.Index k A :=
  have hlead : ∀ p, ∃ c : k, c ≠ 0 ∧ F.adapted p - c • P.basis (F.leadIndex p) ∈
      below P (P.ord (F.leadIndex p).1) := F.hasLead_adapted
  Module.Basis.mk (v := F.adapted)
    (by
      classical
      rw [linearIndependent_iff]
      intro g hg
      by_contra hne
      obtain ⟨p, hp, hmax⟩ := g.support.exists_max_image (fun p => P.ord (F.leadIndex p).1)
        (Finsupp.support_nonempty_iff.2 hne)
      have hcoord : ∀ p' : F.Index, P.ord (F.leadIndex p').1 ≤ P.ord (F.leadIndex p).1 → p' ≠ p →
          P.basis.repr (F.adapted p') (F.leadIndex p) = 0 := by
        intro p' hle hne'
        obtain ⟨c, -, h⟩ := hlead p'
        have h0 : P.basis.repr (F.adapted p' - c • P.basis (F.leadIndex p'))
            (F.leadIndex p) = 0 := by
          by_contra h0
          exact (not_lt.2 hle) (P.basis.mem_span_image.1 h (Finsupp.mem_support_iff.2 h0) :)
        simpa [Finsupp.single_eq_of_ne' (F.leadIndex.injective.ne hne'), sub_eq_zero] using h0
      obtain ⟨c, hc, h⟩ := hlead p
      have hself : P.basis.repr (F.adapted p) (F.leadIndex p) = c := by
        have h0 : P.basis.repr (F.adapted p - c • P.basis (F.leadIndex p))
            (F.leadIndex p) = 0 := by
          by_contra h0
          exact lt_irrefl _ (P.basis.mem_span_image.1 h (Finsupp.mem_support_iff.2 h0) :)
        simpa [sub_eq_zero] using h0
      have := congrArg (fun a => P.basis.repr a (F.leadIndex p)) hg
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
        Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, map_zero,
        Finsupp.coe_zero, Pi.zero_apply] at this
      rw [Finset.sum_eq_single p (fun p' hp' hne' => by rw [hcoord p' (hmax p' hp') hne', mul_zero])
        (fun h => absurd hp h), hself] at this
      exact Finsupp.mem_support_iff.1 hp ((mul_eq_zero.1 this).resolve_right hc))
    (by
      suffices h : ∀ α μ, P.basis (α, μ) ∈ span k (Set.range F.adapted) by
        rw [← P.basis.span_eq, span_le]
        rintro _ ⟨p, rfl⟩
        exact h p.1 p.2
      intro α
      induction α using P.wellFounded.induction with
      | _ α ih =>
        intro μ
        obtain ⟨p, hp⟩ := F.leadIndex.surjective (α, μ)
        obtain ⟨c, hc, h⟩ := hlead p
        rw [hp] at h
        have h' : F.adapted p - c • P.basis (α, μ) ∈ span k (Set.range F.adapted) := by
          refine (span_le.2 ?_) h
          rintro _ ⟨q, hq, rfl⟩
          exact ih q.1 hq q.2
        have := smul_mem _ c⁻¹ (sub_mem (subset_span (Set.mem_range_self p)) h')
        rwa [sub_sub_cancel, smul_smul, inv_mul_cancel₀ hc, one_smul] at this)

/-- The members of the adapted basis. -/
@[simp]
theorem adaptedBasis_apply (p : F.Index) : F.adaptedBasis p = F.adapted p := by
  rw [adaptedBasis, Module.Basis.mk_apply]

omit [IsOrderedCancelAddMonoid O] in
/-- A power of a variable times an adapted member raises the exponent. -/
theorem exists_z_mul_adapted (r : σ) (p : F.Index) : ∃ c : k, c ≠ 0 ∧
    F.z r * F.adapted p = c • F.adapted (p.1, p.2.1 + Pi.single r 1, p.2.2) := by
  obtain ⟨a, ha, hx⟩ := F.z_mul_x r fun s => p.1 s
  obtain ⟨c, hc, hq⟩ := F.exists_z_mul_listPow r _ (Finset.nodup_toList _)
    (Finset.mem_toList.2 (Finset.mem_univ r)) p.2.1
  have hK : F.z r * P.K (.ofAdd p.2.2) =
      (P.twist p.2.2 (Pi.single r (F.l r)))⁻¹ • (P.K (.ofAdd p.2.2) * F.z r) := by
    rw [F.K_mul_z, smul_smul, inv_mul_cancel₀ (P.twist_ne_zero _ _), one_smul]
  refine ⟨a * (P.twist p.2.2 (Pi.single r (F.l r)))⁻¹ * c,
    mul_ne_zero (mul_ne_zero ha (inv_ne_zero (P.twist_ne_zero _ _))) hc, ?_⟩
  simp only [adapted, pow]
  rw [← mul_assoc, ← mul_assoc, hx, smul_mul_assoc, mul_assoc _ (F.z r), hK, mul_smul_comm,
    smul_smul, smul_mul_assoc, mul_assoc, mul_assoc _ (F.z r), hq, mul_smul_comm, mul_smul_comm,
    smul_smul, mul_assoc]
  simp only [mul_assoc]

omit [IsOrderedCancelAddMonoid O] in
/-- An adapted member times a power of a variable. -/
theorem exists_adapted_mul_z (r : σ) (p : F.Index) : ∃ c : k, c ≠ 0 ∧
    F.adapted p * F.z r = c • (F.z r * F.adapted p) := by
  obtain ⟨a, ha, hx⟩ := F.z_mul_x r fun s => p.1 s
  obtain ⟨c, hc, hq⟩ := F.exists_mul_listPow (a := F.z r) (F.z_mul_z r) Finset.univ.toList p.2.1
  set t := (P.twist p.2.2 (Pi.single r (F.l r)))⁻¹
  have ht : t ≠ 0 := inv_ne_zero (P.twist_ne_zero _ _)
  have hK : F.z r * P.K (.ofAdd p.2.2) = t • (P.K (.ofAdd p.2.2) * F.z r) := by
    rw [F.K_mul_z, smul_smul, inv_mul_cancel₀ (P.twist_ne_zero _ _), one_smul]
  refine ⟨(a * t * c)⁻¹, inv_ne_zero (mul_ne_zero (mul_ne_zero ha ht) hc), ?_⟩
  have hz : F.z r * F.adapted p = (a * t * c) • (F.adapted p * F.z r) := by
    simp only [adapted, pow]
    rw [← mul_assoc, ← mul_assoc, hx, smul_mul_assoc, mul_assoc _ (F.z r), hK, mul_smul_comm,
      smul_smul, smul_mul_assoc, mul_assoc, mul_assoc _ (F.z r), hq, mul_smul_comm, mul_smul_comm,
      smul_smul]
    simp only [mul_assoc]
  rw [hz, smul_smul, inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero ha ht) hc), one_smul]

omit [IsOrderedCancelAddMonoid O] in
/-- A power of the torus times an adapted member shifts the torus. -/
theorem K_mul_adapted (t : τ) (p : F.Index) :
    P.K (.ofAdd (Pi.single t (F.n t : ℤ))) * F.adapted p =
        F.adapted (p.1, p.2.1, p.2.2 + Pi.single t (F.n t : ℤ)) ∧
      F.adapted p * P.K (.ofAdd (Pi.single t (F.n t : ℤ))) =
        P.K (.ofAdd (Pi.single t (F.n t : ℤ))) * F.adapted p := by
  set κ := P.K (.ofAdd (Pi.single t (F.n t : ℤ)))
  have hx : ∀ α, κ * P.x α = P.x α * κ := fun α => by
    rw [P.K_mul_x, F.twist_n, one_smul]
  have hK : κ * P.K (.ofAdd p.2.2) = P.K (.ofAdd p.2.2) * κ := ((Commute.all _ _).map P.K).eq
  have hq : κ * F.pow p.2.1 = F.pow p.2.1 * κ := by
    refine (Commute.list_prod_right _ _ fun y hy => ?_).eq
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 hy
    exact Commute.pow_right (by rw [Commute, SemiconjBy, F.K_mul_z, F.twist_n, one_smul]) _
  constructor
  · simp only [adapted]
    rw [← mul_assoc, ← mul_assoc, hx, mul_assoc _ κ, hK, ← mul_assoc, ofAdd_add, map_mul,
      ← mul_assoc]
  · simp only [adapted]
    rw [← mul_assoc, ← mul_assoc, hx, mul_assoc _ κ, hK, ← mul_assoc, mul_assoc _ κ, hq, mul_assoc,
      mul_assoc]

/-- The members are normal. -/
theorem isNormalElement_member (i : σ ⊕ τ) : IsNormalElement (F.member i) := by
  rcases i with r | t
  · let L : Submodule k A :=
      (LinearMap.range (LinearMap.mulLeft k (F.z r))).comap (LinearMap.mulRight k (F.z r))
    let R : Submodule k A :=
      (LinearMap.range (LinearMap.mulRight k (F.z r))).comap (LinearMap.mulLeft k (F.z r))
    have hL : ⊤ ≤ L := by
      rw [← F.adaptedBasis.span_eq, span_le]
      rintro _ ⟨p, rfl⟩
      obtain ⟨c, -, h⟩ := F.exists_adapted_mul_z r p
      exact ⟨c • F.adapted p, by simp [h]⟩
    have hR : ⊤ ≤ R := by
      rw [← F.adaptedBasis.span_eq, span_le]
      rintro _ ⟨p, rfl⟩
      obtain ⟨c, hc, h⟩ := F.exists_adapted_mul_z r p
      exact ⟨c⁻¹ • F.adapted p, by simp [h, smul_smul, hc]⟩
    refine ⟨fun a => ?_, fun b => ?_⟩
    · obtain ⟨b, hb⟩ := hL (Submodule.mem_top (x := a))
      exact ⟨b, hb.symm⟩
    · obtain ⟨a, ha⟩ := hR (Submodule.mem_top (x := b))
      exact ⟨a, ha⟩
  · refine isNormalElement_of_commute fun a => ?_
    suffices h : LinearMap.mulLeft k (F.member (.inr t)) = LinearMap.mulRight k (F.member (.inr t))
      from LinearMap.congr_fun h a
    exact F.adaptedBasis.ext fun p => by simp [member, sub_mul, mul_sub, (F.K_mul_adapted t p).2]

/-- The adapted members off a set of the family. -/
def IsRemainder (S : Finset (σ ⊕ τ)) (p : F.Index) : Prop :=
  (∀ r, .inl r ∈ S → p.2.1 r = 0) ∧
    ∀ t, .inr t ∈ S → 0 ≤ p.2.2 t ∧ p.2.2 t < F.n t

/-- A lattice element reduced at the members in a set. -/
def reduce (S : Finset (σ ⊕ τ)) (μ : τ → ℤ) : τ → ℤ :=
  fun t => if .inr t ∈ S then μ t % F.n t else μ t

/-- The coordinates modulo the members in a set. -/
def coord (S : Finset (σ ⊕ τ)) : A →ₗ[k] {p : F.Index // F.IsRemainder S p} →₀ k :=
  F.adaptedBasis.constr k fun p =>
    if h : ∀ r, .inl r ∈ S → p.2.1 r = 0 then
      Finsupp.single ⟨(p.1, p.2.1, F.reduce S p.2.2), h, fun t ht => by
        have := F.n_pos t
        simp only [reduce, if_pos ht]
        exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩⟩ 1
    else 0

/-- The element with given coordinates. -/
def ofCoord (S : Finset (σ ⊕ τ)) : ({p : F.Index // F.IsRemainder S p} →₀ k) →ₗ[k] A :=
  Finsupp.linearCombination k fun p => F.adapted p.1

omit [IsOrderedCancelAddMonoid O] [Fintype σ] in
/-- A reduced lattice element is reduced. -/
theorem reduce_eq_self {S : Finset (σ ⊕ τ)} {μ : τ → ℤ}
    (h : ∀ t, .inr t ∈ S → 0 ≤ μ t ∧ μ t < F.n t) : F.reduce S μ = μ := funext fun t => by
  unfold reduce
  split_ifs with ht
  · exact Int.emod_eq_of_lt (h t ht).1 (h t ht).2
  · rfl

/-- The coordinates of a remainder. -/
theorem coord_adapted {S : Finset (σ ⊕ τ)} {p : F.Index} (hp : F.IsRemainder S p) :
    F.coord S (F.adapted p) = Finsupp.single ⟨p, hp⟩ 1 := by
  rw [← adaptedBasis_apply, coord, Module.Basis.constr_basis, dif_pos hp.1]
  exact congrArg (fun q => Finsupp.single q (1 : k))
    (Subtype.ext (Prod.ext rfl (Prod.ext rfl (F.reduce_eq_self hp.2))))

/-- An element differs from that of its coordinates by one of the span. -/
theorem sub_ofCoord_mem (S : Finset (σ ⊕ τ)) (a : A) :
    a - F.ofCoord S (F.coord S a) ∈ familySpan F.member S := by
  suffices h : ⊤ ≤ ((familySpan F.member S).restrictScalars k).comap
      (LinearMap.id - F.ofCoord S ∘ₗ F.coord S) from h (Submodule.mem_top (x := a))
  rw [← F.adaptedBasis.span_eq, span_le]
  rintro _ ⟨p, rfl⟩
  change F.adaptedBasis p - F.ofCoord S (F.coord S (F.adaptedBasis p)) ∈ familySpan F.member S
  rw [coord, Module.Basis.constr_basis, adaptedBasis_apply]
  split_ifs with h
  · let G : AddSubgroup (τ → ℤ) :=
      { carrier := {ν | P.K (.ofAdd ν) - 1 ∈ familySpan F.member S}
        zero_mem' := by simp
        add_mem' := fun {μ ν} hμ hν => by
          have e : P.K (.ofAdd (μ + ν)) - 1 =
              P.K (.ofAdd μ) * (P.K (.ofAdd ν) - 1) + (P.K (.ofAdd μ) - 1) := by
            rw [ofAdd_add, map_mul, mul_sub, mul_one]
            abel
          change P.K (.ofAdd (μ + ν)) - 1 ∈ familySpan F.member S
          rw [e]
          exact add_mem (Ideal.mul_mem_left _ _ hν) hμ
        neg_mem' := fun {μ} hμ => by
          have e : P.K (.ofAdd (-μ)) - 1 = -(P.K (.ofAdd (-μ)) * (P.K (.ofAdd μ) - 1)) := by
            rw [mul_sub, ← map_mul, ← ofAdd_add, neg_add_cancel, ofAdd_zero, map_one, mul_one,
              neg_sub]
          change P.K (.ofAdd (-μ)) - 1 ∈ familySpan F.member S
          rw [e]
          exact neg_mem (Ideal.mul_mem_left _ _ hμ) }
    have hG : p.2.2 - F.reduce S p.2.2 ∈ G := by
      have e : p.2.2 - F.reduce S p.2.2 =
          ∑ t ∈ S.toRight, (p.2.2 t / F.n t) • (Pi.single t (F.n t : ℤ) : τ → ℤ) := by
        funext t
        rw [Finset.sum_apply]
        by_cases ht : Sum.inr t ∈ S
        · rw [Finset.sum_eq_single_of_mem t (Finset.mem_toRight.2 ht)
            fun u _ hu => by simp [hu.symm]]
          simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, reduce, if_pos ht, smul_eq_mul]
          linear_combination -Int.mul_ediv_add_emod (p.2.2 t) (F.n t)
        · rw [Finset.sum_eq_zero fun u hu => by
            have : t ≠ u := fun h => ht (h ▸ Finset.mem_toRight.1 hu)
            simp [this]]
          simp [reduce, ht]
      rw [e]
      exact sum_mem fun t ht => zsmul_mem
        (show Pi.single t (F.n t : ℤ) ∈ G from Ideal.subset_span
          ⟨.inr t, Finset.mem_toRight.1 ht, rfl⟩) _
    have e : F.adapted p - F.adapted (p.1, p.2.1, F.reduce S p.2.2) =
        P.x (fun r => p.1 r) * P.K (.ofAdd (F.reduce S p.2.2)) *
          ((P.K (.ofAdd (p.2.2 - F.reduce S p.2.2)) - 1) * F.pow p.2.1) := by
      simp only [adapted, sub_mul, mul_sub, one_mul, ← mul_assoc]
      rw [mul_assoc _ _ (P.K _), ← map_mul, ← ofAdd_add, add_sub_cancel]
    simp only [ofCoord, Finsupp.linearCombination_single, one_smul]
    rw [e]
    exact Ideal.mul_mem_left _ _ (mul_mem_familySpan F.isNormalElement_member hG _)
  · obtain ⟨r, hr⟩ := not_forall.1 h
    obtain ⟨hrS, hq⟩ := Classical.not_imp.1 hr
    rw [map_zero, sub_zero]
    obtain ⟨c, hc, hz⟩ := F.exists_z_mul_adapted r (p.1, p.2.1 - Pi.single r 1, p.2.2)
    have e : p.2.1 - Pi.single r 1 + Pi.single r 1 = p.2.1 := funext fun s => by
      rcases eq_or_ne s r with rfl | hs
      · simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
        omega
      · simp [hs]
    rw [e] at hz
    rw [show F.adapted p = c⁻¹ • (F.z r * F.adapted (p.1, p.2.1 - Pi.single r 1, p.2.2)) by
      rw [hz, smul_smul, inv_mul_cancel₀ hc, one_smul]]
    exact Submodule.smul_of_tower_mem _ _
      (mul_mem_familySpan F.isNormalElement_member (Ideal.subset_span ⟨.inl r, hrS, rfl⟩) _)

/-- The coordinates vanish on the span. -/
theorem coord_eq_zero {S : Finset (σ ⊕ τ)} {a : A} (ha : a ∈ familySpan F.member S) :
    F.coord S a = 0 := by
  have hgen : ∀ i ∈ S, ∀ b, F.coord S (F.member i * b) = 0 := by
    intro i hi b
    suffices h : F.coord S ∘ₗ LinearMap.mulLeft k (F.member i) = 0 from LinearMap.congr_fun h b
    refine F.adaptedBasis.ext fun p => ?_
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.zero_apply,
      adaptedBasis_apply]
    rcases i with r | t
    · obtain ⟨c, -, hz⟩ := F.exists_z_mul_adapted r p
      rw [show F.member (.inl r) = F.z r from rfl, hz, map_smul, ← adaptedBasis_apply, coord,
        Module.Basis.constr_basis, dif_neg fun h => by simpa using h r hi, smul_zero]
    · rw [show F.member (.inr t) = P.K (.ofAdd (Pi.single t (F.n t : ℤ))) - 1 from rfl, sub_mul,
        one_mul, (F.K_mul_adapted t p).1, map_sub, ← adaptedBasis_apply, ← adaptedBasis_apply,
        coord, Module.Basis.constr_basis, Module.Basis.constr_basis, sub_eq_zero]
      have e : F.reduce S (p.2.2 + Pi.single t (F.n t : ℤ)) = F.reduce S p.2.2 := funext fun s => by
        unfold reduce
        split_ifs with hs
        · rcases eq_or_ne s t with rfl | hst
          · simp
          · simp [hst]
        · simp [show s ≠ t from fun h => hs (h ▸ hi)]
      simp only [e]
  suffices h : ∀ b, F.coord S (b * a) = 0 by simpa using h 1
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    intro b
    obtain ⟨c, hc⟩ := (F.isNormalElement_member i).1 b
    rw [hc]
    exact hgen i hi c
  | zero => intro b; rw [mul_zero, map_zero]
  | add x y _ _ hx hy => intro b; rw [mul_add, map_add, hx, hy, add_zero]
  | smul r x _ hx => intro b; rw [smul_eq_mul, ← mul_assoc]; exact hx _

/-- **The family is a regular family of normal elements.** -/
theorem isRegularNormalFamily_member : IsRegularNormalFamily F.member where
  isNormal := F.isNormalElement_member
  regular S i hi a ha := by
    suffices h : F.coord S a = 0 by
      simpa [h] using F.sub_ofCoord_mem S a
    set g := F.coord S a
    have hdiff : F.member i * (a - F.ofCoord S g) ∈ familySpan F.member S :=
      Ideal.mul_mem_left _ _ (F.sub_ofCoord_mem S a)
    have h0 : F.coord S (F.member i * F.ofCoord S g) = 0 := by
      refine F.coord_eq_zero ?_
      have := sub_mem ha hdiff
      rwa [← mul_sub, sub_sub_cancel] at this
    rcases i with r | t
    · choose c hc hz using fun p => F.exists_z_mul_adapted r p
      let f : {p : F.Index // F.IsRemainder S p} → {p : F.Index // F.IsRemainder S p} := fun p =>
        ⟨(p.1.1, p.1.2.1 + Pi.single r 1, p.1.2.2), fun s hs => by
          have : s ≠ r := fun h => hi (h ▸ hs)
          simp [this, p.2.1 s hs], p.2.2⟩
      have hf : Function.Injective f := fun p p' h => by
        have h1 := congrArg Subtype.val h
        simp only [f, Prod.ext_iff, add_left_inj] at h1
        exact Subtype.ext (Prod.ext h1.1 (Prod.ext h1.2.1 h1.2.2))
      refine Finsupp.ext fun p => ?_
      have e : (Finsupp.lapply (f p)).comp
          (F.coord S ∘ₗ LinearMap.mulLeft k (F.z r) ∘ₗ F.ofCoord S) =
            c p.1 • Finsupp.lapply p := by
        refine Finsupp.lhom_ext fun p' b => ?_
        have hadd : F.coord S (F.adapted (p'.1.1, p'.1.2.1 + Pi.single r 1, p'.1.2.2)) =
            Finsupp.single (f p') 1 := F.coord_adapted (f p').2
        rcases eq_or_ne p' p with rfl | hne
        · simp [ofCoord, hz, hadd, mul_comm]
        · simp [ofCoord, hz, hadd, hne, hf.ne hne]
      have h1 := LinearMap.congr_fun e g
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.smul_apply,
        Finsupp.lapply_apply, smul_eq_mul] at h1
      rw [show F.coord S (F.z r * F.ofCoord S g) = 0 from h0, Finsupp.coe_zero,
        Pi.zero_apply] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_left (hc _)
    · let f : {p : F.Index // F.IsRemainder S p} → {p : F.Index // F.IsRemainder S p} := fun p =>
        ⟨(p.1.1, p.1.2.1, p.1.2.2 + Pi.single t (F.n t : ℤ)), p.2.1, fun s hs => by
          have : s ≠ t := fun h => hi (h ▸ hs)
          simpa [this] using p.2.2 s hs⟩
      have e : F.coord S ∘ₗ LinearMap.mulLeft k (F.member (.inr t)) ∘ₗ F.ofCoord S =
          Finsupp.lmapDomain k k f - LinearMap.id := by
        refine Finsupp.lhom_ext fun p b => ?_
        have hadd : F.coord S (F.adapted (p.1.1, p.1.2.1, p.1.2.2 + Pi.single t (F.n t : ℤ))) =
            Finsupp.single (f p) 1 := F.coord_adapted (f p).2
        simp [ofCoord, member, sub_mul, (F.K_mul_adapted t p.1).1, hadd,
          F.coord_adapted p.2, smul_sub]
      have h1 := LinearMap.congr_fun e g
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.sub_apply,
        LinearMap.id_apply, h0] at h1
      refine Finsupp.eq_zero_of_mapDomain_eq_smul (f := f) (c := 1) (fun p p' h => ?_)
        (fun p => p.1.2.2 t) (fun p => ?_) (by rw [one_smul]; exact sub_eq_zero.1 h1.symm)
      · have h2 := congrArg Subtype.val h
        simp only [f, Prod.ext_iff, add_left_inj] at h2
        exact Subtype.ext (Prod.ext h2.1 (Prod.ext h2.2.1 h2.2.2))
      · have := F.n_pos t
        simp only [f, Pi.add_apply, Pi.single_eq_same]
        omega

end PowerFamily

end GarsideBaxter.FiniteGeneration.Pointed.LeadingPBW
