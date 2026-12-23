import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Linked.Leading
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Linked.PowerFamily

/-!
# The powers of the root vectors of a linked algebra

Elements of a component that both skew derivations kill modulo its relations commute up to scalars
with the other components, as the linking relations move them by derivations.  So powers of the
root vectors that commute up to scalars in their components form, with the powers of the lattice
that all characters kill, a regular family of normal elements of the linked algebra.

## Main definitions

* `GarsideBaxter.FiniteGeneration.Pointed.Linking.RootPowers`: the powers.
* `GarsideBaxter.FiniteGeneration.Pointed.Linking.RootPowers.powerFamily`: their power family.

## Main statements

* `GarsideBaxter.FiniteGeneration.Pointed.Linking.gen_mul_lift_eq`: another component commutes.
* `GarsideBaxter.FiniteGeneration.Pointed.Linking.RootPowers.isRegularNormalFamily`: the family.
-/

noncomputable section

open FreeAlgebra Submodule

universe u

namespace GarsideBaxter.FiniteGeneration.Pointed

namespace Linking

section

variable {k ι Γ : Type*} [Field k] [CommGroup Γ] [DecidableEq ι] {D : Datum k Γ ι}
  (S : Linking D) {N : ℕ} {m : ℕ}

/-- What vanishes in a component vanishes in the realisations. -/
theorem lift_restrict_eq_zero {u : FreeAlgebra k ι} (hu : S.componentMk m u = 0) :
    lift k (S.gen N) (scaleHom (fun i => if S.comp i = m then (1 : k) else 0) u) = 0 := by
  let f : S.ComponentAlgebra m →ₐ[k] S.LinkedAlgebra N :=
    componentLift (lift k fun i => (if S.comp i = m then (1 : k) else 0) • S.gen N i)
      (fun _ hu => S.lift_smul_rel (S.isRealisation N).rel _ hu) fun i hi => by simp [hi]
  have hf : f (S.componentMk m u) =
      lift k (S.gen N) (scaleHom (fun i => if S.comp i = m then (1 : k) else 0) u) :=
    (componentLift_mk _ _ _ u).trans (lift_scaleHom _ _ u).symm
  rw [← hf, hu, map_zero]

variable [Fintype ι]

/-- An element of a component killed by both derivations commutes with the other components up to
the scaling. -/
theorem gen_mul_lift_eq {i : ι} (hi : S.comp i ≠ m) (hm : m < N) {u : FreeAlgebra k ι}
    (hu : scaleHom (fun j => if S.comp j = m then (1 : k) else 0) u = u)
    (hL : ∀ a, S.componentMk m (leftD D.braiding a u) = 0)
    (hR : ∀ a, S.componentMk m (rightD D.braiding a u) = 0) :
    S.gen N i * lift k (S.gen N) u =
      lift k (S.gen N) (scaleHom (D.braiding i) u) * S.gen N i := by
  by_cases hiN : N ≤ S.comp i
  · rw [(S.isRealisation N).eq_zero i hiN, zero_mul, mul_zero]
  classical
  set e : ι → k := fun j => if S.comp j = m then (1 : k) else 0
  set Φ : FreeAlgebra k ι →ₐ[k] S.LinkedAlgebra N := (lift k (S.gen N)).comp (scaleHom e) with hΦ
  let coef : ι → k := fun a => if S.comp a = m then
    (if S.comp i < m then S.lam i a else -(D.braiding i a * S.lam a i)) else 0
  have hcoef : ∀ a, coef a ≠ 0 → S.comp a = m ∧ ∀ c, D.braiding c i * D.braiding c a = 1 := by
    intro a ha
    simp only [coef] at ha
    split_ifs at ha with h1 h2
    · exact ⟨h1, braiding_mul_of_linked ha⟩
    · refine ⟨h1, fun c => ?_⟩
      rw [mul_comm]
      exact braiding_mul_of_linked (fun h => ha (by rw [h, mul_zero, neg_zero])) c
    · exact absurd rfl ha
  have hvan : ∀ c v, S.componentMk m v = 0 → Φ (scaleHom c v) = 0 := fun c v hv =>
    S.lift_restrict_eq_zero (by rw [← scale_mk, hv, map_zero])
  have key := eq_linkPart (q := D.braiding) (Φ := Φ) (coef := coef)
    (K := fun a => S.group N (D.g i * D.g a)) (d := fun _ => 1) (e := D.braiding i)
    (LinearMap.mulLeft k (S.gen N i) ∘ₗ Φ.toLinearMap -
      LinearMap.mulRight k (S.gen N i) ∘ₗ Φ.toLinearMap ∘ₗ (scaleHom (D.braiding i)).toLinearMap)
    (fun x y => ?_) (fun a => ?_) (fun a l ha => ?_) (fun a l _ => ?_) u
  · rw [linkPart_eq_zero fun a _ => ⟨hvan _ _ (hL a), hvan _ _ (hR a)⟩] at key
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply, hΦ, AlgHom.comp_apply] at key
    rw [hu, scaleHom_comm e, hu] at key
    exact sub_eq_zero.1 key
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply, map_mul, ← Pi.one_def, scaleHom_one]
    simp only [mul_sub, sub_mul, mul_assoc]
    abel
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply, scaleHom_ι, map_smul, hΦ,
      AlgHom.comp_apply, lift_ι_apply, e, coef]
    by_cases ha : S.comp a = m
    · simp only [if_pos ha, one_smul]
      by_cases hlt : S.comp i < m
      · rw [if_pos hlt, (S.isRealisation N).link i a (by omega) (by omega)]
      · rw [if_neg hlt, neg_smul, ← smul_smul, mul_comm (D.g i),
          ← (S.isRealisation N).link a i (by omega) (not_le.1 hiN), smul_sub, smul_smul,
          S.edge i a (by omega), one_smul]
        abel
    · simp [ha]
  · obtain ⟨-, hq⟩ := hcoef a ha
    by_cases hl : S.comp l = m
    · have h1 := S.edge i l (by omega)
      congr 1
      linear_combination D.braiding i l * hq l - D.braiding l a * h1
    · simp [hΦ, e, hl]
  · simp only [hΦ, AlgHom.comp_apply, scaleHom_ι, map_smul, lift_ι_apply, e, one_smul,
      mul_smul_comm, smul_mul_assoc, (S.isRealisation N).K_mul]
    by_cases hl : S.comp l = m
    · simp only [if_pos hl, one_smul, smul_smul]
      congr 1
      simp [Datum.braiding]
    · simp [hl]

variable {S} in
/-- A monomial of one component as a product of monomials. -/
theorem ComponentBases.word_eq_mono {σ : Type*} [Fintype σ] (P : ComponentBases S σ)
    (γ : P.ExpAt m) (j : ℕ) : P.word j γ = if m < j then P.mono γ else 1 := by
  induction j with
  | zero => simp [ComponentBases.word]
  | succ j ih =>
    rw [ComponentBases.word, ih]
    by_cases hj : j = m
    · subst hj
      rw [if_neg (lt_irrefl j), if_pos (Nat.lt_succ_self j), mul_one,
        show P.partOf j γ.1 = γ.1 from funext fun r => by
          by_cases h : P.part r = j <;> simp [ComponentBases.partOf, h, γ.2 r]]
    · rw [show P.partOf j γ.1 = 0 from funext fun r => by
        by_cases h : P.part r = j
        · simp [ComponentBases.partOf, h, γ.2 r (by omega)]
        · simp [ComponentBases.partOf, h], P.mono_zero, one_mul]
      by_cases h : m < j
      · rw [if_pos h, if_pos (by omega)]
      · rw [if_neg h, if_neg (by omega)]

end

/-- Powers of root vectors: elements of the components with the leading monomials of powers of
the variables, commuting up to scalars there and killed by both derivations. -/
structure RootPowers {k ι Γ : Type*} [Field k] [CommGroup Γ] [DecidableEq ι] [Fintype ι]
    {D : Datum k Γ ι} {S : Linking D} {σ : Type*} [Fintype σ] [DecidableEq σ] {O : ℕ → Type*}
    [∀ n, AddCommMonoid (O n)] [∀ n, LinearOrder (O n)] (P : LeadingBases S σ O) where
  /-- The exponents. -/
  l : σ → ℕ
  /-- They are positive. -/
  l_pos : ∀ r, 0 < l r
  /-- The elements. -/
  Z : σ → FreeAlgebra k ι
  /-- They have the degrees of the powers. -/
  isEigen : ∀ r, IsEigen (Z r) (P.weight (Pi.single r (l r)))
  /-- The leading monomial is the power. -/
  lead : ∀ r, ∃ c : k, c ≠ 0 ∧
    S.componentMk (P.part r) (Z r) - c • S.componentMk (P.part r) (P.mono (Pi.single r (l r))) ∈
      span k ((fun γ : P.ExpAt (P.part r) => S.componentMk (P.part r) (P.mono γ)) ''
        {γ | P.ord (P.part r) γ < P.ord (P.part r) (Pi.single r (l r))})
  /-- They commute up to scalars with the generators of their component. -/
  mul_ι : ∀ r i, S.comp i = P.part r → S.componentMk (P.part r) (Z r * FreeAlgebra.ι k i) =
    (∏ a, D.braiding a i ^ P.weight (Pi.single r (l r)) a) •
      S.componentMk (P.part r) (FreeAlgebra.ι k i * Z r)
  /-- The left derivations kill them. -/
  leftD_eq_zero : ∀ r a, S.componentMk (P.part r) (leftD D.braiding a (Z r)) = 0
  /-- The right derivations kill them. -/
  rightD_eq_zero : ∀ r a, S.componentMk (P.part r) (rightD D.braiding a (Z r)) = 0

namespace RootPowers

section

variable {k ι Γ : Type*} [Field k] [CommGroup Γ] [DecidableEq ι] [Fintype ι]
  {D : Datum k Γ ι} {S : Linking D} {σ : Type*} [Fintype σ] [DecidableEq σ] {O : ℕ → Type*}
  [∀ n, AddCommMonoid (O n)] [∀ n, LinearOrder (O n)] {P : LeadingBases S σ O}
  (R : RootPowers P) {N : ℕ} (hN : ∀ i, S.comp i < N)

/-- The scalar of commutation of a power with a generator. -/
def scalar (r : σ) (i : ι) : k := ∏ a, D.braiding a i ^ P.weight (Pi.single r (R.l r)) a

/-- A power only involves its component. -/
theorem restrict_Z (r : σ) :
    scaleHom (fun i => if S.comp i = P.part r then (1 : k) else 0) (R.Z r) = R.Z r := by
  rw [R.isEigen r, Finset.prod_eq_one fun a _ => ?_, one_smul]
  by_cases ha : S.comp a = P.part r
  · rw [if_pos ha, one_pow]
  · have h : P.weight (Pi.single r (R.l r)) a = 0 := P.weight_eq_zero_of_ne fun s hs => by
      rw [Pi.single_eq_of_ne]
      rintro rfl
      exact ha hs.symm
    rw [h, pow_zero]

include hN

/-- A power commutes with every generator up to a scalar. -/
theorem lift_Z_mul_gen (r : σ) (i : ι) : lift k (S.gen N) (R.Z r) * S.gen N i =
    R.scalar r i • (S.gen N i * lift k (S.gen N) (R.Z r)) := by
  have hfix := R.restrict_Z r
  by_cases hi : S.comp i = P.part r
  · have h := S.lift_restrict_eq_zero (N := N) (m := P.part r)
      (u := R.Z r * FreeAlgebra.ι k i - R.scalar r i • (FreeAlgebra.ι k i * R.Z r))
      (by rw [map_sub, map_smul, R.mul_ι r i hi, scalar, sub_self])
    simp only [map_sub, map_smul, map_mul, hfix, scaleHom_ι, if_pos hi, one_smul,
      lift_ι_apply] at h
    exact sub_eq_zero.1 h
  · have hm : P.part r < N := by
      obtain ⟨j, hj⟩ := Function.ne_iff.1 (P.deg_ne_zero r)
      exact P.comp_eq r j hj ▸ hN j
    have h := S.gen_mul_lift_eq (N := N) hi hm hfix (R.leftD_eq_zero r) (R.rightD_eq_zero r)
    rw [R.isEigen r, map_smul, smul_mul_assoc] at h
    rw [h, smul_smul, scalar, ← Finset.prod_mul_distrib, Finset.prod_eq_one fun a _ => ?_,
      one_smul]
    by_cases ha : P.weight (Pi.single r (R.l r)) a = 0
    · simp [ha]
    · have hca : S.comp a = P.part r := by
        by_contra hne
        exact ha (P.weight_eq_zero_of_ne fun s hs => by
          rw [Pi.single_eq_of_ne]
          rintro rfl
          exact hne hs.symm)
      rw [← mul_pow, S.edge a i (fun h => hi (h ▸ hca)), one_pow]

/-- A power commutes with every word up to the scaling. -/
theorem lift_Z_mul_lift (r : σ) (u : FreeAlgebra k ι) :
    lift k (S.gen N) (R.Z r) * lift k (S.gen N) u =
      lift k (S.gen N) (scaleHom (R.scalar r) u) * lift k (S.gen N) (R.Z r) := by
  induction u using FreeAlgebra.induction with
  | grade0 c => simp only [AlgHom.commutes, Algebra.commutes]
  | grade1 i =>
    rw [lift_ι_apply, scaleHom_ι, map_smul, lift_ι_apply, smul_mul_assoc, R.lift_Z_mul_gen hN]
  | mul x y hx hy =>
    simp only [map_mul]
    rw [← mul_assoc, hx, mul_assoc, hy, mul_assoc]
  | add x y hx hy => simp only [map_add, mul_add, add_mul, hx, hy]

end

variable {k : Type u} {ι τ σ : Type} {O : ℕ → Type} [Field k] [CharZero k] [DecidableEq ι]
  [Fintype ι] [Fintype σ] [DecidableEq σ] [DecidableEq τ] [∀ n, AddCommMonoid (O n)]
  [∀ n, LinearOrder (O n)] {D : Datum k (Multiplicative (τ → ℤ)) ι} {S : Linking D}
  {P : LeadingBases S σ O} (R : RootPowers P) {N : ℕ} (hN : ∀ i, S.comp i < N)
  {n : τ → ℕ} (hn : ∀ t, 0 < n t)
  (hχ : ∀ i t, D.χ i (.ofAdd (Pi.single t (n t : ℤ))) = 1)

omit [DecidableEq τ] in
/-- The leading term of a power in the linked algebra. -/
theorem hasLead_Z (r : σ) :
    LeadingPBW.HasLead (P.leadingPBW hN) (lift k (S.gen N) (R.Z r)) (Pi.single r (R.l r), 0) := by
  obtain ⟨c, hc, h⟩ := R.lead r
  set m := P.part r
  let e : P.ExpAt m := ⟨Pi.single r (R.l r), fun s hs =>
    Pi.single_eq_of_ne (fun h => hs (by rw [h])) _⟩
  set u := R.Z r - c • P.mono e.1
  have hfix : scaleHom (fun i => if S.comp i = m then (1 : k) else 0) u = u := by
    have h2 : scaleHom (fun i => if S.comp i = m then (1 : k) else 0) (P.mono e.1) =
        P.mono e.1 := by
      rw [P.isEigen_mono, Finset.prod_eq_one fun a _ => ?_, one_smul]
      by_cases ha : S.comp a = m
      · rw [if_pos ha, one_pow]
      · rw [P.weight_eq_zero_of_ne fun s hs => e.2 s (hs ▸ ha), pow_zero]
    simp only [u, map_sub, map_smul, R.restrict_Z r, h2, m]
  have hsc : scaleHom (fun _ => (2 : k)) u = (2 : k) ^ P.height e.1 • u := by
    simp only [u, map_sub, map_smul, P.isEigen_mono _ fun _ => (2 : k),
      R.isEigen r fun _ => (2 : k),
      Finset.prod_pow_eq_pow_sum, ComponentBases.height_apply, smul_sub, e]
    rw [smul_comm c]
  have hmem := P.mem_span_lift_mono (n := N) m hfix
    (P.componentMk_mem_span_lt m hsc (by simpa [u, e, m] using h))
  refine ⟨c, hc, ?_⟩
  have hword : ∀ γ : P.ExpAt m, lift k (S.gen N) (P.mono γ.1) =
      (P.leadingPBW hN).basis (γ.1, 0) := fun γ => by
    rw [LeadingPBW.basis_apply]
    change _ = lift k (S.gen N) (P.word N γ.1) * S.group N (.ofAdd 0)
    rw [P.word_eq_mono γ N, if_pos (P.part_lt hN r), ofAdd_zero, map_one, mul_one]
  have h' : lift k (S.gen N) u ∈
      LeadingPBW.below (P.leadingPBW hN) ((P.leadingPBW hN).ord (Pi.single r (R.l r))) := by
    refine (span_le.2 ?_) hmem
    rintro _ ⟨γ, ⟨hlt, hh⟩, rfl⟩
    change lift k (S.gen N) (P.mono γ.1) ∈ _
    rw [hword γ]
    refine subset_span ⟨(γ.1, 0), ?_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q : Fin N, (q.rev : ℕ) = m :=
      ⟨(⟨m, P.part_lt hN r⟩ : Fin N).rev, by rw [Fin.rev_rev]⟩
    refine Prod.Lex.lt_iff.2 (Or.inr ⟨hh, q, fun j hj => ?_, ?_⟩)
    · have hne : (j.rev : ℕ) ≠ m := fun h =>
        hj.ne (Fin.rev_injective (Fin.ext (h.trans hq.symm)))
      change P.ord j.rev (P.partOf j.rev γ.1) = P.ord j.rev (P.partOf j.rev e.1)
      congr 1
      funext s
      change (if P.part s = j.rev then γ.1 s else 0) = if P.part s = j.rev then e.1 s else 0
      split_ifs with hs
      · rw [γ.2 s fun h => hne (hs.symm.trans h), e.2 s fun h => hne (hs.symm.trans h)]
      · rfl
    · have hpart : ∀ δ : P.ExpAt m, P.partOf q.rev δ.1 = δ.1 := fun δ => funext fun s => by
        change (if P.part s = q.rev then δ.1 s else 0) = δ.1 s
        split_ifs with hs
        · rfl
        · rw [δ.2 s fun h => hs (h.trans hq.symm)]
      change P.ord q.rev (P.partOf q.rev γ.1) < P.ord q.rev (P.partOf q.rev e.1)
      rw [hpart γ, hpart e]
      revert hlt
      generalize hm : (q.rev : ℕ) = p at *
      subst hq
      exact id
  rw [map_sub, map_smul, hword e] at h'
  exact h'

/-- The powers and those of the lattice as a power family. -/
def powerFamily : LeadingPBW.PowerFamily (P.leadingPBW hN) where
  l := R.l
  l_pos := R.l_pos
  z r := lift k (S.gen N) (R.Z r)
  n := n
  n_pos := hn
  lead := R.hasLead_Z hN
  K_mul_z μ r := by
    change S.group N (.ofAdd μ) * _ =
      (∏ i, (D.χ i (.ofAdd μ) : k) ^ P.weight (Pi.single r (R.l r)) i) • (_ * S.group N (.ofAdd μ))
    rw [group_mul_lift, R.isEigen r, map_smul, smul_mul_assoc]
  z_mul_x r α := by
    refine ⟨∏ i, R.scalar r i ^ P.weight α i, Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _
      (Finset.prod_ne_zero_iff.2 fun a _ => pow_ne_zero _ (Units.ne_zero _)), ?_⟩
    change _ * lift k (S.gen N) (P.word N α) = _ • (lift k (S.gen N) (P.word N α) * _)
    rw [R.lift_Z_mul_lift hN, P.scaleHom_word, P.below_eq hN, map_smul, smul_mul_assoc]
  z_mul_z r s := by
    refine ⟨∏ i, R.scalar r i ^ P.weight (Pi.single s (R.l s)) i,
      Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _
        (Finset.prod_ne_zero_iff.2 fun a _ => pow_ne_zero _ (Units.ne_zero _)), ?_⟩
    rw [R.lift_Z_mul_lift hN, R.isEigen s, map_smul, smul_mul_assoc]
  twist_n t α := by
    change (∏ i, (D.χ i (.ofAdd (Pi.single t (n t : ℤ))) : k) ^ P.weight α i) = 1
    simp [hχ]

variable [∀ n, IsOrderedCancelAddMonoid (O n)]

include hN hn hχ in
/-- **The powers and the powers of the lattice less one are a regular family of normal
elements.** -/
theorem isRegularNormalFamily : IsRegularNormalFamily
    (Sum.elim (fun r => lift k (S.gen N) (R.Z r))
      fun t => S.group N (.ofAdd (Pi.single t (n t : ℤ))) - 1) :=
  (R.powerFamily hN hn hχ).isRegularNormalFamily_member

end RootPowers

end Linking

end GarsideBaxter.FiniteGeneration.Pointed
