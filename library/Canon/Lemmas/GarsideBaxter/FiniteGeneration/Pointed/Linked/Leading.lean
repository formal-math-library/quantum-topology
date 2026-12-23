import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Linked.Filtration
import Canon.Lemmas.Algebra.LeadingKoszul.Complex
import Mathlib.Algebra.Order.Group.PiLex
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Data.Prod.Lex
import Mathlib.Order.PiLex

/-!
# The linked algebra has a leading basis

When the monomials of each component multiply up to smaller monomials, those of the linked algebra
over a lattice do so for the height and then the lexicographic order of the components, the last
one first.  So the module of every character has finite `Ext`.

## Main definitions

* `GarsideBaxter.FiniteGeneration.Pointed.Linking.LeadingBases`: leading bases of the components.
* `GarsideBaxter.FiniteGeneration.Pointed.Linking.LeadingBases.leadingPBW`: the leading basis.

## Main statements

* `GarsideBaxter.FiniteGeneration.Pointed.Linking.LeadingBases.hasFiniteExt_augmentationModule`:
  every character has finite `Ext`.
-/

noncomputable section

open FreeAlgebra Submodule

universe u

namespace GarsideBaxter.FiniteGeneration.Pointed

instance {O : Type} [AddCommMonoid O] [LinearOrder O] [IsOrderedCancelAddMonoid O] :
    IsOrderedCancelAddMonoid (ULift.{u} O) where
  add_le_add_left _ _ h c := add_le_add_left (α := O) h c.down
  le_of_add_le_add_left _ _ _ h := le_of_add_le_add_left (α := O) h

/-- A leading basis with the indices lifted to another universe. -/
def LeadingPBW.ulift {k A : Type u} {σ τ O : Type} [Field k] [Ring A]
    [Algebra k A] [AddCommMonoid O] [LinearOrder O] (P : LeadingPBW k A σ τ O) :
    LeadingPBW k A (ULift.{u} σ) (ULift.{u} τ) (ULift.{u} O) where
  ord :=
    { toFun := fun α => ⟨P.ord fun r => α ⟨r⟩⟩
      map_zero' := ULift.ext _ _ (map_zero P.ord)
      map_add' := fun α β => ULift.ext _ _ (map_add P.ord (fun r => α ⟨r⟩) fun r => β ⟨r⟩) }
  ord_injective α β h :=
    funext fun r => congrFun (P.ord_injective (congrArg ULift.down h)) r.down
  ord_zero_le α := P.ord_zero_le fun r => α ⟨r⟩
  wellFounded := InvImage.wf (fun (α : ULift.{u} σ → ℕ) r => α ⟨r⟩) P.wellFounded
  x α := P.x fun r => α ⟨r⟩
  K :=
    { toFun := fun μ => P.K (.ofAdd fun t => μ.toAdd ⟨t⟩)
      map_one' := map_one P.K
      map_mul' := fun _ _ => map_mul P.K _ _ }
  twist μ α := P.twist (fun t => μ ⟨t⟩) fun r => α ⟨r⟩
  x_zero := P.x_zero
  K_mul_x μ α := P.K_mul_x _ _
  basis := P.basis.reindex
    ((Equiv.ulift.symm.arrowCongr (Equiv.refl ℕ)).prodCongr
      (Equiv.ulift.symm.arrowCongr (Equiv.refl ℤ)))
  basis_apply p := by
    rw [Module.Basis.reindex_apply, P.basis_apply]
    rfl
  x_mul α β := by
    obtain ⟨c, hc, h⟩ := P.x_mul (fun r => α ⟨r⟩) fun r => β ⟨r⟩
    refine ⟨c, hc, (span_le.2 ?_) h⟩
    rintro _ ⟨p, hp, rfl⟩
    refine subset_span ⟨(fun r => p.1 r.down, fun t => p.2 t.down), hp, ?_⟩
    rw [Module.Basis.reindex_apply]
    rfl

/-- **The module of every character of an algebra with a leading basis has finite `Ext`.** -/
theorem LeadingPBW.hasFiniteExt_augmentationModule' {k A : Type u} {σ τ O : Type}
    [Field k] [Ring A] [Algebra k A] [Fintype τ] [DecidableEq τ] [Fintype σ]
    [LinearOrder σ] [AddCommMonoid O] [LinearOrder O] [IsOrderedCancelAddMonoid O]
    (P : LeadingPBW k A σ τ O) (ε : A →ₐ[k] k) :
    ModuleCat.HasFiniteExt k ε.augmentationModule := by
  have hne : ∀ μ, ε (P.K μ) ≠ 0 := fun μ h => by
    have h1 : ε (P.K μ) * ε (P.K μ⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]
    simp [h] at h1
  let K' : Multiplicative (τ → ℤ) →* A :=
    { toFun := fun μ => (ε (P.K μ))⁻¹ • P.K μ
      map_one' := by simp
      map_mul' := fun μ ν => by
        rw [map_mul, map_mul, mul_inv, smul_mul_smul_comm] }
  let b := P.basis.unitsSMul fun p =>
    Units.mk0 (ε (P.K (.ofAdd p.2)))⁻¹ (inv_ne_zero (hne _))
  have hb : ∀ p, b p = (ε (P.K (.ofAdd p.2)))⁻¹ • P.basis p := fun p => by
    rw [Module.Basis.unitsSMul_apply]; rfl
  let P' : LeadingPBW k A σ τ O :=
    { P with
      K := K'
      basis := b
      K_mul_x := fun μ α => by
        change ((ε (P.K (.ofAdd μ)))⁻¹ • P.K (.ofAdd μ)) * P.x α =
          P.twist μ α • (P.x α * ((ε (P.K (.ofAdd μ)))⁻¹ • P.K (.ofAdd μ)))
        rw [smul_mul_assoc, P.K_mul_x, mul_smul_comm, smul_comm]
      basis_apply := fun p => by
        change b p = P.x p.1 * ((ε (P.K (.ofAdd p.2)))⁻¹ • P.K (.ofAdd p.2))
        rw [hb, mul_smul_comm, P.basis_apply]
      x_mul := fun α β => by
        obtain ⟨c, hc, h⟩ := P.x_mul α β
        refine ⟨c, hc, (span_le.2 ?_) h⟩
        rintro _ ⟨p, hp, rfl⟩
        have e : P.basis p = ε (P.K (.ofAdd p.2)) • b p := by
          rw [hb, smul_smul, mul_inv_cancel₀ (hne _), one_smul]
        rw [e]
        exact smul_mem _ _ (subset_span ⟨p, hp, rfl⟩) }
  -- all index types moved into the universe of the algebra
  refine (LeadingPBW.ulift P').hasFiniteExt_augmentationModule ε fun μ => ?_
  change ε ((ε (P.K (.ofAdd fun t => μ ⟨t⟩)))⁻¹ • P.K (.ofAdd fun t => μ ⟨t⟩)) = 1
  rw [map_smul, smul_eq_mul, inv_mul_cancel₀ (hne _)]

namespace Linking

/-- Bases of the components whose products are monomials up to smaller ones. -/
structure LeadingBases {k ι Γ : Type*} [Field k] [CommGroup Γ] [DecidableEq ι] [Fintype ι]
    {D : Datum k Γ ι} (S : Linking D) (σ : Type*) [Fintype σ] (O : ℕ → Type*)
    [∀ n, AddCommMonoid (O n)] [∀ n, LinearOrder (O n)] extends ComponentBases S σ where
  /-- The order on the exponents of a component. -/
  ord : ∀ n, (σ → ℕ) →+ O n
  /-- The order separates the exponents of a component. -/
  ord_injective : ∀ n (α β : toComponentBases.ExpAt n), ord n α = ord n β → α = β
  /-- The leading term of a product in a component. -/
  mono_mul : ∀ n (α β : toComponentBases.ExpAt n), ∃ c : k, c ≠ 0 ∧
    S.componentMk n (mono α * mono β) - c • S.componentMk n (mono (α.1 + β.1)) ∈
      span k ((fun γ : toComponentBases.ExpAt n => S.componentMk n (mono γ)) ''
        {γ | ord n γ < ord n (α.1 + β.1)})

namespace LeadingBases

section

variable {k ι Γ : Type*} [Field k] [CommGroup Γ] [DecidableEq ι] [Fintype ι] [CharZero k]
  {D : Datum k Γ ι} {S : Linking D} {σ : Type*} [Fintype σ] {O : ℕ → Type*}
  [∀ n, AddCommMonoid (O n)] [∀ n, LinearOrder (O n)] (P : LeadingBases S σ O) (N : ℕ)

/-- Smaller in the last component below a level where two exponents differ. -/
def IsBelow (m : ℕ) (γ δ : σ → ℕ) : Prop :=
  ∃ p < m, P.ord p (P.partOf p γ) < P.ord p (P.partOf p δ) ∧
    ∀ p', p < p' → p' < m → P.partOf p' γ = P.partOf p' δ

/-- The products of the height of `δ` that are smaller below a level. -/
def leadSpan (m : ℕ) (δ : σ → ℕ) : Submodule k (S.LinkedAlgebra N) :=
  span k ((fun γ => lift k (S.gen N) (P.word m γ)) ''
    {γ | P.below m γ = γ ∧ P.height γ = P.height δ ∧ P.IsBelow m γ δ})

omit [CharZero k] in
/-- The parts of a joined exponent. -/
theorem partOf_join {m : ℕ} (e : P.ExpAt m) (γ : σ → ℕ) :
    P.partOf m (e.1 + P.below m γ) = e.1 ∧
      ∀ p < m, P.partOf p (e.1 + P.below m γ) = P.partOf p γ := by
  refine ⟨funext fun r => ?_, fun p hp => funext fun r => ?_⟩
  · by_cases h : P.part r = m <;>
      simp [ComponentBases.partOf, ComponentBases.below, h, e.2 r]
  · by_cases h : P.part r = p
    · simp [ComponentBases.partOf, ComponentBases.below, h, hp, e.2 r (by omega)]
    · simp [ComponentBases.partOf, h]

/-- Smaller monomials of a homogeneous element can be taken of its height. -/
theorem componentMk_mem_span_lt (m : ℕ) {u : FreeAlgebra k ι} {h : ℕ} {o : O m}
    (hu : scaleHom (fun _ => (2 : k)) u = (2 : k) ^ h • u)
    (ho : S.componentMk m u ∈ span k
      ((fun γ : P.ExpAt m => S.componentMk m (P.mono γ)) '' {γ | P.ord m γ < o})) :
    S.componentMk m u ∈ span k ((fun γ : P.ExpAt m => S.componentMk m (P.mono γ)) ''
      {γ | P.ord m γ < o ∧ P.height γ = h}) := by
  let bs := Module.Basis.mk (P.linearIndependent m) (P.span_eq_top m).ge
  have hbs : ⇑bs = fun γ : P.ExpAt m => S.componentMk m (P.mono γ) :=
    funext fun γ => Module.Basis.mk_apply _ _ γ
  have h2 := P.componentMk_mem_span_height m hu
  rw [← hbs, Module.Basis.mem_span_image] at ho h2 ⊢
  exact fun γ hγ => ⟨ho hγ, h2 hγ⟩

/-- A monomial times the leading span and the shorter words of the smaller level. -/
theorem mono_mul_mem {m : ℕ} (f g : P.ExpAt m) {δ : σ → ℕ} (hδ : P.below m δ = δ)
    (hfg : P.height f.1 = P.height g.1)
    (hlt : f = g ∨ P.ord m f.1 < P.ord m g.1) {z : S.LinkedAlgebra N}
    (hz : z ∈ P.leadSpan N m δ ⊔ S.lower N (P.height δ)) :
    lift k (S.gen N) (P.mono f.1) * z ∈ P.leadSpan N (m + 1) (g.1 + P.below m δ) ⊔
      S.lower N (P.height g.1 + P.height δ) := by
  refine (?_ : P.leadSpan N m δ ⊔ S.lower N (P.height δ) ≤
    (P.leadSpan N (m + 1) (g.1 + P.below m δ) ⊔ S.lower N (P.height g.1 + P.height δ)).comap
      (LinearMap.mulLeft k (lift k (S.gen N) (P.mono f.1)))) hz
  refine sup_le (span_le.2 ?_) fun z hz => ?_
  · rintro _ ⟨γ, ⟨hγ, hh, p, hp, hlt', heq⟩, rfl⟩
    refine le_sup_left (b := S.lower N _) (subset_span ⟨f.1 + P.below m γ,
      ⟨P.below_join f γ, by rw [map_add, map_add, hγ, hh, hfg, hδ], ?_⟩, ?_⟩)
    · obtain rfl | hlt := hlt
      · refine ⟨p, by omega, ?_, fun p' h1 h2 => ?_⟩
        · rwa [(P.partOf_join f γ).2 p hp, (P.partOf_join f δ).2 p hp]
        · rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h2 | rfl
          · rw [(P.partOf_join f γ).2 p' h2, (P.partOf_join f δ).2 p' h2, heq p' h1 h2]
          · rw [(P.partOf_join f γ).1, (P.partOf_join f δ).1]
      · refine ⟨m, by omega, ?_, fun p' h1 h2 => absurd h1 (by omega)⟩
        rwa [(P.partOf_join f γ).1, (P.partOf_join g δ).1]
    · simp only [LinearMap.mulLeft_apply, ← map_mul, P.mono_mul_word]
  · refine le_sup_right (a := P.leadSpan N _ _) (S.mul_mem_lower
      (P.lift_mono_mem_lower (Nat.lt_succ_self _)) hz ?_)
    omega

/-- **The leading term of a product below a level.** -/
theorem word_mul_word (m : ℕ) (α β : σ → ℕ) : ∃ c : k, c ≠ 0 ∧
    lift k (S.gen N) (P.word m α) * lift k (S.gen N) (P.word m β) -
      c • lift k (S.gen N) (P.word m (α + β)) ∈
        P.leadSpan N m (P.below m (α + β)) ⊔ S.lower N (P.height (P.below m (α + β))) := by
  induction m with
  | zero => exact ⟨1, one_ne_zero, by simp [ComponentBases.word]⟩
  | succ m ih =>
    obtain ⟨c₂, hc₂, hR⟩ := ih
    let a : P.ExpAt m := ⟨P.partOf m α, fun r hr => if_neg hr⟩
    let b : P.ExpAt m := ⟨P.partOf m β, fun r hr => if_neg hr⟩
    let ab : P.ExpAt m := ⟨a.1 + b.1, fun r hr => by rw [Pi.add_apply, a.2 r hr, b.2 r hr]⟩
    set A' := lift k (S.gen N) (P.word m α)
    set B' := lift k (S.gen N) (P.word m β)
    set δ := P.below m (α + β)
    set H := P.height a.1 + P.height b.1 + P.height δ
    have hab : P.partOf m (α + β) = ab.1 := map_add _ _ _
    have hδ : P.below m δ = δ := funext fun r => by
      by_cases h : P.part r < m <;> simp [δ, ComponentBases.below, h]
    have hnext : P.below (m + 1) (α + β) = ab.1 + P.below m δ := by
      rw [P.below_succ, hab, hδ]
    have hH : P.height ab.1 + P.height δ = H := by simp only [map_add, ab, H]
    obtain ⟨c₁, hc₁, hu⟩ := P.mono_mul m a b
    set u := P.mono a.1 * P.mono b.1 - c₁ • P.mono ab.1
    have hu' : S.componentMk m u ∈ span k
        ((fun γ : P.ExpAt m => S.componentMk m (P.mono γ)) ''
          {γ | P.ord m γ < P.ord m ab.1 ∧ P.height γ = P.height ab.1}) := by
      refine P.componentMk_mem_span_lt m ?_ (by simpa [u, map_mul, ab] using hu)
      simp only [u, map_sub, map_smul, map_mul, P.isEigen_mono _ fun _ => (2 : k),
        Finset.prod_pow_eq_pow_sum, ← ComponentBases.height_apply, smul_mul_smul_comm, smul_sub,
        ← pow_add, ab, map_add]
      rw [smul_comm c₁]
      simp [ComponentBases.height_apply, Finset.sum_add_distrib]
    have hfix : scaleHom (fun i => if S.comp i = m then (1 : k) else 0) u = u := by
      have h : ∀ e : P.ExpAt m, scaleHom (fun i => if S.comp i = m then (1 : k) else 0)
          (P.mono e.1) = P.mono e.1 := fun e => by
        rw [P.isEigen_mono, Finset.prod_eq_one fun l _ => ?_, one_smul]
        by_cases hl : S.comp l = m
        · rw [if_pos hl, one_pow]
        · rw [P.weight_eq_zero_of_ne fun r hr => e.2 r (hr ▸ hl), pow_zero]
      simp only [u, map_sub, map_smul, map_mul, h]
    have hΦu := P.mem_span_lift_mono (n := N) m hfix hu'
    have hsw := swap_mem_lower (S := S) (n := N) (P.isEigen_word m α) (P.isEigen_mono b.1)
      fun i j hi hj => by
        by_contra hij
        refine hi (P.weight_eq_zero_of_ne fun r hr => ?_)
        have h1 : S.comp j = m := by
          by_contra h
          exact hj (P.weight_eq_zero_of_ne fun r hr => b.2 r (hr ▸ h))
        exact if_neg (by omega)
    set s := ∏ i, (∏ j, D.braiding i j ^ P.weight b.1 j) ^ P.weight (P.below m α) i
    have hs : s ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _
      (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (Units.ne_zero _))
    refine ⟨s * (c₁ * c₂), mul_ne_zero hs (mul_ne_zero hc₁ hc₂), ?_⟩
    rw [ComponentBases.word, ComponentBases.word, ComponentBases.word, hab, hnext,
      show P.height (ab.1 + P.below m δ) = H by simp [ab, H, hδ], map_mul, map_mul, map_mul]
    set T := P.leadSpan N (m + 1) (ab.1 + P.below m δ) ⊔ S.lower N H
    set Φ := lift k (S.gen N)
    have hlow : Φ (P.mono a.1) *
        (A' * Φ (P.mono b.1) - s • (Φ (P.mono b.1) * A')) * B' ∈ T := by
      refine le_sup_right (a := P.leadSpan N _ _) (S.mul_mem_lower
        (S.mul_mem_lower (P.lift_mono_mem_lower (Nat.lt_succ_self _)) hsw (h'' := P.height a.1 +
          (P.height (P.below m α) + P.height b.1)) ?_)
        (P.lift_word_mem_lower (Nat.lt_succ_self _)) ?_)
      · simp only [← ComponentBases.height_apply]
        omega
      · simp only [H, δ, map_add]
        omega
    have hR' : ∀ f : P.ExpAt m, P.height f.1 = P.height ab.1 →
        (f = ab ∨ P.ord m f.1 < P.ord m ab.1) →
          Φ (P.mono f.1) * (A' * B' - c₂ • Φ (P.word m (α + β))) ∈ T := fun f h1 h2 => by
      have := P.mono_mul_mem N f ab hδ h1 h2 hR
      rwa [hH] at this
    have htop : Φ (P.mono ab.1) * (A' * B' - c₂ • Φ (P.word m (α + β))) ∈ T :=
      hR' ab rfl (Or.inl rfl)
    have hu₁ : Φ u * (A' * B') ∈ T := by
      refine (span_le (p := T.comap (LinearMap.mulRight k (A' * B')))).2 ?_ hΦu
      rintro _ ⟨f, ⟨hf, hf'⟩, rfl⟩
      change Φ (P.mono f.1) * (A' * B') ∈ T
      have hmem : Φ (P.mono f.1) * Φ (P.word m (α + β)) ∈ T := by
        refine le_sup_left (b := S.lower N H) (subset_span ⟨f.1 + P.below m (α + β),
          ⟨P.below_join f _, by rw [hδ, map_add P.height, map_add P.height, hf'],
            m, by omega, ?_, fun p' h1 h2 => absurd h1 (by omega)⟩, ?_⟩)
        · rwa [(P.partOf_join f _).1, (P.partOf_join ab _).1]
        · simp only [Φ, ← map_mul, P.mono_mul_word]
      have h := add_mem (hR' f hf' (Or.inr hf)) (smul_mem _ c₂ hmem)
      rwa [mul_sub, mul_smul_comm, sub_add_cancel] at h
    have h := add_mem hlow (smul_mem _ s (add_mem hu₁ (smul_mem _ c₁ htop)))
    convert h using 1
    simp only [u, Φ, a, b, A', B', map_sub, map_smul, map_mul, sub_mul, mul_sub, smul_mul_assoc,
      mul_smul_comm, mul_assoc, smul_add, smul_sub, smul_smul]
    abel

end

variable {k : Type u} {ι τ σ : Type} {O : ℕ → Type} [Field k] [CharZero k] [DecidableEq ι]
  [Fintype ι] [Fintype σ] [∀ n, AddCommMonoid (O n)] [∀ n, LinearOrder (O n)]
  {D : Datum k (Multiplicative (τ → ℤ)) ι} {S : Linking D} (P : LeadingBases S σ O) {N : ℕ}
  (hN : ∀ i, S.comp i < N)
include hN

omit [CharZero k] in
/-- Every variable lies below the level. -/
theorem part_lt (r : σ) : P.part r < N := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (P.deg_ne_zero r)
  exact P.comp_eq r i hi ▸ hN i

omit [CharZero k] in
/-- Every exponent lies below the level. -/
theorem below_eq (α : σ → ℕ) : P.below N α = α := funext fun r => if_pos (P.part_lt hN r)

omit hN in
/-- The order: the height, then the components, the last one first. -/
def totalOrd (N : ℕ) : (σ → ℕ) →+ ℕ ×ₗ Lex (Π p : Fin N, O p.rev) where
  toFun α := toLex (P.height α, toLex fun p => P.ord p.rev (P.partOf p.rev α))
  map_zero' := by simp [Prod.ext_iff, funext_iff]
  map_add' α β := by
    simp only [map_add]
    rfl

omit [CharZero k] in
/-- The order separates exponents. -/
theorem totalOrd_injective : Function.Injective (P.totalOrd N) := by
  intro α β h
  funext r
  have hp : ∀ p < N, P.ord p (P.partOf p α) = P.ord p (P.partOf p β) := fun p hp => by
    obtain ⟨q, hq⟩ : ∃ q : Fin N, (q.rev : ℕ) = p :=
      ⟨(⟨p, hp⟩ : Fin N).rev, by rw [Fin.rev_rev]⟩
    subst hq
    exact congrFun (congrArg Prod.snd (congrArg ofLex h)) q
  have h3 := hp (P.part r) (P.part_lt hN r)
  have h4 := congrArg Subtype.val (P.ord_injective (P.part r)
    ⟨P.partOf (P.part r) α, fun s hs => if_neg hs⟩
    ⟨P.partOf (P.part r) β, fun s hs => if_neg hs⟩ h3)
  simpa [ComponentBases.partOf] using congrFun h4 r

omit [CharZero k] hN in
/-- The height of an exponent bounds its entries. -/
theorem le_height (α : σ → ℕ) (r : σ) : α r ≤ P.height α := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (P.deg_ne_zero r)
  calc α r ≤ α r * P.deg r i := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hi)
    _ ≤ P.weight α i := Finset.single_le_sum (f := fun r => α r * P.deg r i)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
    _ ≤ P.height α := Finset.single_le_sum (f := P.weight α) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)

omit [CharZero k] hN in
/-- There are no infinite descending chains. -/
theorem wellFounded_totalOrd :
    WellFounded fun α β : σ → ℕ => P.totalOrd N α < P.totalOrd N β := by
  classical
  let fibre : ℕ → Finset (σ → ℕ) := fun h =>
    (Fintype.piFinset fun _ => Finset.range (h + 1)).filter fun α => P.height α = h
  have hmem : ∀ α, α ∈ fibre (P.height α) := fun α => Finset.mem_filter.2
    ⟨Fintype.mem_piFinset.2 fun r => Finset.mem_range.2 (Nat.lt_succ_of_le (P.le_height α r)), rfl⟩
  let f : (σ → ℕ) → ℕ ×ₗ ℕ := fun α => toLex (P.height α,
    ((fibre (P.height α)).filter fun γ => P.totalOrd N γ < P.totalOrd N α).card)
  refine Subrelation.wf (r := InvImage (· < ·) f) (fun {α β} h => ?_)
    (InvImage.wf f wellFounded_lt)
  rcases Prod.Lex.lt_iff.1 h with hlt | ⟨heq, hlt⟩
  · exact Prod.Lex.lt_iff.2 (Or.inl hlt)
  · refine Prod.Lex.lt_iff.2 (Or.inr ⟨heq, Finset.card_lt_card ?_⟩)
    have heq' : P.height α = P.height β := heq
    rw [heq', Finset.ssubset_iff_of_subset]
    · exact ⟨α, Finset.mem_filter.2 ⟨heq' ▸ hmem α, h⟩,
        fun hα => lt_irrefl _ (Finset.mem_filter.1 hα).2⟩
    · exact fun γ hγ => Finset.mem_filter.2
        ⟨(Finset.mem_filter.1 hγ).1, (Finset.mem_filter.1 hγ).2.trans h⟩

omit [CharZero k] in
/-- Exponents times the lattice as members of the index set of the basis. -/
def indexEquiv : P.ExpBelow N × Multiplicative (τ → ℤ) ≃ (σ → ℕ) × (τ → ℤ) :=
  Equiv.prodCongr (Equiv.subtypeUnivEquiv fun _ r hr => absurd (P.part_lt hN r) (not_lt.2 hr))
    Multiplicative.toAdd

/-- **The leading basis of the linked algebra.** -/
def leadingPBW :
    LeadingPBW k (S.LinkedAlgebra N) σ τ (ℕ ×ₗ Lex (Π p : Fin N, O p.rev)) where
  ord := P.totalOrd N
  ord_injective := P.totalOrd_injective hN
  ord_zero_le α := by
    rcases Nat.eq_zero_or_pos (P.height α) with h | h
    · rw [show α = 0 from funext fun r => Nat.le_zero.1 (h ▸ P.le_height α r)]
    · exact (Prod.Lex.lt_iff.2 (Or.inl (by simpa [totalOrd] using h))).le
  wellFounded := P.wellFounded_totalOrd
  x α := lift k (S.gen N) (P.word N α)
  K := S.group N
  twist μ α := ∏ i, (D.χ i (.ofAdd μ) : k) ^ P.weight α i
  x_zero := by
    suffices h : ∀ m, P.word m 0 = 1 by simp [h]
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [ComponentBases.word, ih, map_zero, P.mono_zero, one_mul]
  K_mul_x μ α := by
    rw [group_mul_lift, P.scaleHom_word, map_smul, smul_mul_assoc, P.below_eq hN]
  basis := (P.linkedBasis N).reindex (P.indexEquiv hN)
  basis_apply p := by simp [indexEquiv]
  x_mul α β := by
    obtain ⟨c, hc, h⟩ := P.word_mul_word N N α β
    refine ⟨c, hc, (sup_le (span_le.2 ?_) ((P.lower_le_span _).trans (span_le.2 ?_))) h⟩
    · rintro _ ⟨γ, ⟨-, hh, p, hp, hlt, heq⟩, rfl⟩
      refine subset_span ⟨(γ, 0), ?_, by simp [indexEquiv]⟩
      obtain ⟨q, hq⟩ : ∃ q : Fin N, (q.rev : ℕ) = p :=
        ⟨(⟨p, hp⟩ : Fin N).rev, by rw [Fin.rev_rev]⟩
      subst hq
      rw [P.below_eq hN] at hh hlt heq
      refine Prod.Lex.lt_iff.2 (Or.inr ⟨hh, q, fun j hj => ?_, hlt⟩)
      change P.ord j.rev (P.partOf j.rev γ) = P.ord j.rev (P.partOf j.rev (α + β))
      rw [heq j.rev (Fin.lt_def.1 (Fin.rev_lt_rev.2 hj)) j.rev.2]
    · rintro _ ⟨⟨γ, μ⟩, hγ, rfl⟩
      refine subset_span ⟨(γ.1, μ.toAdd), Prod.Lex.lt_iff.2 (Or.inl ?_), by simp [indexEquiv]⟩
      have h' : P.height γ.1 < P.height (P.below N (α + β)) := hγ
      rw [P.below_eq hN] at h'
      exact h'

variable [∀ n, IsOrderedCancelAddMonoid (O n)] [Fintype τ] [DecidableEq τ] [LinearOrder σ]

include P in
/-- **The module of every character of the linked algebra has finite `Ext`.** -/
theorem hasFiniteExt_augmentationModule (ε : S.LinkedAlgebra N →ₐ[k] k) :
    ModuleCat.HasFiniteExt k ε.augmentationModule :=
  LeadingPBW.hasFiniteExt_augmentationModule' (P.leadingPBW hN) ε

end LeadingBases

end Linking

end GarsideBaxter.FiniteGeneration.Pointed
