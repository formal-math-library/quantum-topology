/-
Homomorphisms to finite groups with given restrictions, counted by their images.
-/
import Mathlib.GroupTheory.Index
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Group

/-!
# Numbers of extensions

Let groups `L i` be mapped to `X` and to `Y`.  Suppose that for every finite group `G` all
homomorphisms `L i → G` extend to `X` and to `Y` in the same number of ways, where an extension is
a homomorphism together with elements of `G` which conjugate the given homomorphisms to its
restrictions.  Then they also have the same number of extensions with image `G`.

## Main definitions

* `UniversalPairing.Extensions`: the extensions.

## Main results

* `UniversalPairing.card_range_eq`: the numbers of extensions with a given image agree.
-/

open Function

namespace UniversalPairing

variable {ι : Type*} {L : ι → Type*} [∀ i, Group (L i)] {X Y G : Type*} [Group X] [Group Y]
  [Group G]

/-- The extensions of homomorphisms `σ i : L i → G` to a group `X` along maps `L i → X`: a
homomorphism `X → G` with elements of `G` which conjugate the `σ i` to its restrictions. -/
def Extensions (a : ∀ i, L i →* X) (σ : ∀ i, L i →* G) : Set ((X →* G) × (ι → G)) :=
  {f | ∀ i c, f.1 (a i c) = f.2 i * σ i c * (f.2 i)⁻¹}

/-- The conjugate of a homomorphism, as a homomorphism to a subgroup that contains its image. -/
def conjTo {H : Type*} [Group H] (J : Subgroup G) (σ : H →* G) (g : G)
    (h : ∀ c, g * σ c * g⁻¹ ∈ J) : H →* J :=
  ((MulAut.conj g).toMonoidHom.comp σ).codRestrict J h

@[simp]
theorem coe_conjTo {H : Type*} [Group H] (J : Subgroup G) (σ : H →* G) (g : G)
    (h : ∀ c, g * σ c * g⁻¹ ∈ J) (c : H) : (conjTo J σ g h c : G) = g * σ c * g⁻¹ :=
  rfl

/-- The extensions with image in a subgroup are extensions of conjugates in the subgroup. -/
def extensionsLeEquiv (a : ∀ i, L i →* X) (σ : ∀ i, L i →* G) (J : Subgroup G) :
    {f : Extensions a σ // f.1.1.range ≤ J} × (ι → J) ≃
      Σ g : {g : ι → G // ∀ i c, g i * σ i c * (g i)⁻¹ ∈ J},
        Extensions a fun i => conjTo J (σ i) (g.1 i) (g.2 i) where
  toFun f := ⟨⟨fun i => (f.2 i : G)⁻¹ * f.1.1.1.2 i, fun i c => by
      have h := f.1.1.2 i c
      have h' : f.1.1.1.1 (a i c) ∈ J := f.1.2 ⟨_, rfl⟩
      rw [h] at h'
      have := J.mul_mem (J.mul_mem (J.inv_mem (f.2 i).2) h') (f.2 i).2
      convert this using 1
      group⟩,
    ⟨(f.1.1.1.1.codRestrict J fun x => f.1.2 ⟨x, rfl⟩, f.2), fun i c => Subtype.ext <| by
      have h := f.1.1.2 i c
      simp only [MonoidHom.codRestrict_apply, Subgroup.coe_mul, coe_conjTo, InvMemClass.coe_inv, h]
      group⟩⟩
  invFun f := (⟨⟨(J.subtype.comp f.2.1.1, fun i => f.2.1.2 i * f.1.1 i), fun i c => by
      have h := congrArg Subtype.val (f.2.2 i c)
      simp only [Subgroup.coe_mul, coe_conjTo, InvMemClass.coe_inv] at h
      simp only [MonoidHom.comp_apply, Subgroup.subtype_apply, h]
      group⟩, by
      rintro _ ⟨x, rfl⟩
      exact (f.2.1.1 x).2⟩, f.2.1.2)
  left_inv f := by
    refine Prod.ext (Subtype.ext (Subtype.ext (Prod.ext (MonoidHom.ext fun x => rfl)
      (funext fun i => ?_)))) rfl
    exact mul_inv_cancel_left _ _
  right_inv f := by
    obtain ⟨⟨g, hg⟩, ⟨ρ, h⟩, hρ⟩ := f
    have key : ∀ (g' : ι → G) (hg' : ∀ i c, g' i * σ i c * (g' i)⁻¹ ∈ J) (e : g' = g)
        (hρ' : (ρ, h) ∈ Extensions a fun i => conjTo J (σ i) (g' i) (hg' i)),
        (⟨⟨g', hg'⟩, ⟨(ρ, h), hρ'⟩⟩ : Σ g : {g : ι → G // ∀ i c, g i * σ i c * (g i)⁻¹ ∈ J},
          Extensions a fun i => conjTo J (σ i) (g.1 i) (g.2 i)) = ⟨⟨g, hg⟩, ⟨(ρ, h), hρ⟩⟩ := by
      rintro g' hg' rfl hρ'
      rfl
    exact key _ _ (funext fun i => inv_mul_cancel_left _ _) _

/-- Functions on a finite partial order with the same sums over all lower intervals agree. -/
theorem eq_of_sum_le_eq {α M : Type*} [PartialOrder α] [Fintype α] [DecidableLE α]
    [AddCancelCommMonoid M] {s t : α → M}
    (h : ∀ a, ∑ b with b ≤ a, s b = ∑ b with b ≤ a, t b) : s = t := by
  classical
  funext a
  induction a using WellFoundedLT.induction with
  | _ a ih =>
    have e : (Finset.univ.filter fun b => b ≤ a) =
        insert a (Finset.univ.filter fun b => b < a) := by
      ext b
      simp [le_iff_eq_or_lt]
    have h' := h a
    rw [e, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_congr rfl fun b hb => ih b (Finset.mem_filter.1 hb).2] at h'
    exact add_right_cancel h'

section Finite

theorem finite_monoidHom_subgroup [Finite (X →* G)] (J : Subgroup G) : Finite (X →* J) :=
  .of_injective (fun ρ : X →* J => J.subtype.comp ρ) fun _ _ h =>
    MonoidHom.ext fun x => Subtype.ext (DFunLike.congr_fun h x)

theorem card_range_le_eq_sum [Finite ι] [Fintype (Subgroup G)] [DecidableLE (Subgroup G)] [Finite G]
    [Finite (X →* G)] (a : ∀ i, L i →* X) (σ : ∀ i, L i →* G) (J : Subgroup G) :
    Nat.card {f : Extensions a σ // f.1.1.range ≤ J} =
      ∑ K with K ≤ J, Nat.card {f : Extensions a σ // f.1.1.range = K} := by
  rw [← Finset.sum_coe_sort, ← Nat.card_sigma]
  refine Nat.card_congr
    { toFun := fun f => ⟨⟨f.1.1.1.range, Finset.mem_filter.2 ⟨Finset.mem_univ _, f.2⟩⟩, f.1, rfl⟩
      invFun := fun f => ⟨f.2.1, f.2.2.trans_le (Finset.mem_filter.1 f.1.2).2⟩
      left_inv := fun f => rfl
      right_inv := ?_ }
  rintro ⟨⟨K, hK⟩, f, hf⟩
  change f.1.1.range = K at hf
  subst hf
  rfl

variable [Finite ι] [Finite G] [Finite (X →* G)] [Finite (Y →* G)] {a : ∀ i, L i →* X}
  {b : ∀ i, L i →* Y}

/-- When all homomorphisms to a subgroup of a finite group have the same number of extensions to
`X` and `Y`, so have the homomorphisms to the group, for extensions with image in the subgroup. -/
theorem card_range_le_eq (σ : ∀ i, L i →* G) (J : Subgroup G)
    (h : ∀ τ : ∀ i, L i →* J, Nat.card (Extensions a τ) = Nat.card (Extensions b τ)) :
    Nat.card {f : Extensions a σ // f.1.1.range ≤ J} =
      Nat.card {f : Extensions b σ // f.1.1.range ≤ J} := by
  have := finite_monoidHom_subgroup (X := X) J
  have := finite_monoidHom_subgroup (X := Y) J
  let := Fintype.ofFinite {g : ι → G // ∀ i c, g i * σ i c * (g i)⁻¹ ∈ J}
  refine Nat.eq_of_mul_eq_mul_right (Nat.card_pos : 0 < Nat.card (ι → J)) ?_
  rw [← Nat.card_prod, ← Nat.card_prod, Nat.card_congr (extensionsLeEquiv a σ J),
    Nat.card_congr (extensionsLeEquiv b σ J), Nat.card_sigma, Nat.card_sigma]
  exact Finset.sum_congr rfl fun g _ => h _

/-- **The numbers of extensions with a given image agree** when all homomorphisms to subgroups of
a finite group have the same number of extensions to `X` and `Y`. -/
theorem card_range_eq (h : ∀ (K : Subgroup G) (τ : ∀ i, L i →* K),
      Nat.card (Extensions a τ) = Nat.card (Extensions b τ)) (σ : ∀ i, L i →* G) (J : Subgroup G) :
    Nat.card {f : Extensions a σ // f.1.1.range = J} =
      Nat.card {f : Extensions b σ // f.1.1.range = J} := by
  classical
  have : Finite (Subgroup G) := .of_injective _ SetLike.coe_injective
  let := Fintype.ofFinite (Subgroup G)
  refine congrFun (eq_of_sum_le_eq
    (s := fun K => Nat.card {f : Extensions a σ // f.1.1.range = K})
    (t := fun K => Nat.card {f : Extensions b σ // f.1.1.range = K}) fun K => ?_) J
  rw [← card_range_le_eq_sum, ← card_range_le_eq_sum]
  exact card_range_le_eq σ K (h K)

end Finite

end UniversalPairing
