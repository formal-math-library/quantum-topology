import Canon.Lemmas.GroupTheory.TreeAction.InPieces
import Mathlib.Algebra.Group.Action.Sum

/-!
# Handle addition for two pieces

A group `P` contains copies of the groups `B₁` and `B₂` of two punctured surfaces, the second
already carried along the tube, and `r` is the loop of a puncture of each, up to inversion.  Then
the group that the two generate is in pieces along `r`: the cosets of the two copies, with a
common element joining two of them.  So, in a tree as for a tube at one surface, the relator moves
a part that the group moves and the images of both copies fix one vertex in each tree with free
edges on which the other punctures are elliptic.

## Main results

* `TreeAction.isInPieces_of_amalgam`
* `TreeAction.smul_ne_of_amalgam`
* `TreeAction.exists_smul_eq_of_amalgam`
-/

open MulAction SimpleGraph TreeSpelling Set

universe u

namespace TreeAction

variable {P B₁ B₂ : Type u} [Group P] [Group B₁] [Group B₂] {r : P} {β₁ : B₁ →* P} {β₂ : B₂ →* P}

/-- Two copies of surface groups with a common puncture generate a group in pieces along it. -/
theorem isInPieces_of_amalgam (hβ₁ : Function.Injective β₁) (hβ₂ : Function.Injective β₂)
    (j : B₁) (j' : B₂) (hj : β₁ j = r) (hj' : β₂ j' = r ∨ β₂ j' = r⁻¹)
    (Per₁ : Set B₁) (Per₂ : Set B₂)
    (hpiece₁ : ∀ (Y : Type u) [MulAction B₁ Y] (S : SimpleGraph Y), IsFreeOnEdges B₁ S →
      (∀ b ∈ insert j Per₁, ∃ y : Y, b • y = y) → ∃ y : Y, ∀ b : B₁, b • y = y)
    (hpiece₂ : ∀ (Y : Type u) [MulAction B₂ Y] (S : SimpleGraph Y), IsFreeOnEdges B₂ S →
      (∀ b ∈ insert j' Per₂, ∃ y : Y, b • y = y) → ∃ y : Y, ∀ b : B₂, b • y = y) :
    IsInPieces (β₁.range ⊔ β₂.range) r (β₁ '' Per₁ ∪ β₂ '' Per₂) := by
  subst hj
  set G := β₁.range ⊔ β₂.range with hGdef
  have h₁G : ∀ c, β₁ c ∈ G := fun c => Subgroup.mem_sup_left ⟨c, rfl⟩
  have h₂G : ∀ c, β₂ c ∈ G := fun c => Subgroup.mem_sup_right ⟨c, rfl⟩
  let rG : G := ⟨β₁ j, h₁G j⟩
  let H₁ : Subgroup G := β₁.range.subgroupOf G
  let H₂ : Subgroup G := β₂.range.subgroupOf G
  let Γ : SimpleGraph ((G ⧸ H₁) ⊕ (G ⧸ H₂)) :=
    SimpleGraph.fromRel fun u u' => ∃ g : G, Sum.inl (g : G ⧸ H₁) = u ∧ Sum.inr (g : G ⧸ H₂) = u'
  have hadj : ∀ g : G, Γ.Adj (Sum.inl (g : G ⧸ H₁)) (Sum.inr (g : G ⧸ H₂)) := fun g =>
    ⟨Sum.inl_ne_inr, .inl ⟨g, rfl, rfl⟩⟩
  have hall : ∀ (x : P) (hx : x ∈ G) (g : G),
      Γ.Reachable (Sum.inl (g : G ⧸ H₁)) (Sum.inl ((g * ⟨x, hx⟩ : G) : G ⧸ H₁)) := by
    intro x hxG
    have hcl : Subgroup.closure ((β₁.range : Set P) ∪ β₂.range) = G := by
      rw [Subgroup.closure_union, Subgroup.closure_eq, Subgroup.closure_eq]
    have hxc : x ∈ Subgroup.closure ((β₁.range : Set P) ∪ β₂.range) := hcl.symm ▸ hxG
    revert hxG
    induction hxc using Subgroup.closure_induction with
    | mem y hy =>
      intro hx g
      rcases hy with hy | hy
      · rw [QuotientGroup.eq.2 (show g⁻¹ * (g * ⟨y, hx⟩) ∈ H₁ by
          rw [inv_mul_cancel_left]; exact hy)]
      · refine (hadj g).reachable.trans ?_
        rw [QuotientGroup.eq.2 (show g⁻¹ * (g * ⟨y, hx⟩) ∈ H₂ by
          rw [inv_mul_cancel_left]; exact hy)]
        exact (hadj _).reachable.symm
    | one =>
      intro hx g
      rw [show (⟨1, hx⟩ : G) = 1 from rfl, mul_one]
    | mul y z hy hz ihy ihz =>
      intro hx g
      have := (ihy (hcl ▸ hy) g).trans (ihz (hcl ▸ hz) (g * ⟨y, hcl ▸ hy⟩))
      rwa [mul_assoc] at this
    | inv y hy ih =>
      intro hx g
      have := (ih (hcl ▸ hy) (g * ⟨y⁻¹, hx⟩)).symm
      rwa [mul_assoc, show (⟨y⁻¹, hx⟩ : G) * ⟨y, hcl ▸ hy⟩ = 1 from
        Subtype.ext (inv_mul_cancel y), mul_one] at this
  have hbase : ∀ u, Γ.Reachable (Sum.inl ((1 : G) : G ⧸ H₁)) u := by
    rintro (u | u) <;> induction u using QuotientGroup.induction_on with | _ g => ?_
    · simpa using hall (g : P) g.2 1
    · exact (by simpa using hall (g : P) g.2 1 : Γ.Reachable _ (Sum.inl (g : G ⧸ H₁))).trans
        (hadj g).reachable
  have hΓ : Γ.Connected :=
    { preconnected := fun u u' => (hbase u).symm.trans (hbase u')
      nonempty := ⟨Sum.inl ((1 : G) : G ⧸ H₁)⟩ }
  refine ⟨h₁G j, (G ⧸ H₁) ⊕ (G ⧸ H₂), inferInstance, Γ, hΓ, ?_, ?_⟩
  · have key : ∀ g : G,
        (g * rG * g⁻¹) • (Sum.inl (g : G ⧸ H₁) : (G ⧸ H₁) ⊕ (G ⧸ H₂)) = Sum.inl (g : G ⧸ H₁) ∧
        (g * rG * g⁻¹) • (Sum.inr (g : G ⧸ H₂) : (G ⧸ H₁) ⊕ (G ⧸ H₂)) = Sum.inr (g : G ⧸ H₂) :=
      fun g => by
        have e : (g * rG * g⁻¹ * g)⁻¹ * g = rG⁻¹ := by group
        refine ⟨congrArg Sum.inl (QuotientGroup.eq.2 ?_), congrArg Sum.inr (QuotientGroup.eq.2 ?_)⟩
        · show (g * rG * g⁻¹ * g)⁻¹ * g ∈ H₁
          rw [e]
          exact H₁.inv_mem ⟨j, rfl⟩
        · show (g * rG * g⁻¹ * g)⁻¹ * g ∈ H₂
          rw [e]
          show (β₁ j)⁻¹ ∈ β₂.range
          rcases hj' with h | h
          · exact ⟨j'⁻¹, by rw [map_inv, h]⟩
          · exact ⟨j', h⟩
    rintro u u' ⟨-, ⟨g, rfl, rfl⟩ | ⟨g, rfl, rfl⟩⟩
    exacts [⟨_, (key g).1, (key g).2, g, .inl rfl⟩, ⟨_, (key g).2, (key g).1, g, .inl rfl⟩]
  intro u Y _ S hS hYP hYr
  obtain ⟨y₁, hy₁⟩ := hYr 1
  have hr1 : rG • y₁ = y₁ := by simpa using hy₁
  rcases u with u | u <;> induction u using QuotientGroup.induction_on with | _ g => ?_
  · refine (exists_smul_eq_of_coset hβ₁ h₁G _ hpiece₁ hS (fun c hc => ?_) g).imp
      fun y hy k hk => hy k (Sum.inl.inj hk)
    rcases hc with rfl | hc
    · exact ⟨y₁, hr1⟩
    · exact hYP ⟨β₁ c, h₁G c⟩ (.inl ⟨c, hc, rfl⟩)
  · refine (exists_smul_eq_of_coset hβ₂ h₂G _ hpiece₂ hS (fun c hc => ?_) g).imp
      fun y hy k hk => hy k (Sum.inr.inj hk)
    rcases hc with rfl | hc
    · rcases hj' with h | h
      · exact ⟨y₁, by rwa [show (⟨β₂ c, h₂G c⟩ : G) = rG from Subtype.ext h]⟩
      · refine ⟨y₁, ?_⟩
        rw [show (⟨β₂ c, h₂G c⟩ : G) = rG⁻¹ from Subtype.ext h, inv_smul_eq_iff, hr1]
    · exact hYP ⟨β₂ c, h₂G c⟩ (.inr ⟨c, hc, rfl⟩)

/-- **The relator moves the part**, for two pieces. -/
theorem smul_ne_of_amalgam (hr : r ≠ 1) (hβ₁ : Function.Injective β₁)
    (hβ₂ : Function.Injective β₂) (j : B₁) (j' : B₂) (hj : β₁ j = r)
    (hj' : β₂ j' = r ∨ β₂ j' = r⁻¹) (Per₁ : Set B₁) (Per₂ : Set B₂)
    (hpiece₁ : ∀ (Y : Type u) [MulAction B₁ Y] (S : SimpleGraph Y), IsFreeOnEdges B₁ S →
      (∀ b ∈ insert j Per₁, ∃ y : Y, b • y = y) → ∃ y : Y, ∀ b : B₁, b • y = y)
    (hpiece₂ : ∀ (Y : Type u) [MulAction B₂ Y] (S : SimpleGraph Y), IsFreeOnEdges B₂ S →
      (∀ b ∈ insert j' Per₂, ∃ y : Y, b • y = y) → ∃ y : Y, ∀ b : B₂, b • y = y)
    {V : Type u} [MulAction P V] {T : SimpleGraph V} (hT : IsFreeOnEdges P T) {W : Set V}
    (hWc : (T.induce W).Preconnected)
    (hGW : ∀ g ∈ β₁.range ⊔ β₂.range, ∀ v ∈ W, g • v ∈ W)
    (hmove : ∀ v ∈ W, ∃ g ∈ β₁.range ⊔ β₂.range, g • v ≠ v)
    (hPer₁ : ∀ c ∈ Per₁, ∃ v ∈ W, β₁ c • v = v) (hPer₂ : ∀ c ∈ Per₂, ∃ v ∈ W, β₂ c • v = v)
    (v : V) (hv : v ∈ W) : r • v ≠ v :=
  (isInPieces_of_amalgam hβ₁ hβ₂ j j' hj hj' Per₁ Per₂ hpiece₁ hpiece₂).smul_ne hr hT hWc hGW
    hmove (by
      rintro p (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩)
      exacts [hPer₁ c hc, hPer₂ c hc]) v hv

/-- **Handle addition in groups for two pieces.** The images of both copies fix one vertex in each
tree with free edges on which the other punctures are elliptic. -/
theorem exists_smul_eq_of_amalgam {P' : Type u} [Group P'] (π : P →* P')
    (hker : π.ker ≤ Subgroup.normalClosure {r}) (hπr : π r = 1) (hr : r ≠ 1)
    (hβ₁ : Function.Injective β₁)
    (hβ₂ : Function.Injective β₂) (j : B₁) (j' : B₂) (hj : β₁ j = r)
    (hj' : β₂ j' = r ∨ β₂ j' = r⁻¹) (Per₁ : Set B₁) (Per₂ : Set B₂)
    (hpiece₁ : ∀ (Y : Type u) [MulAction B₁ Y] (S : SimpleGraph Y), IsFreeOnEdges B₁ S →
      (∀ b ∈ insert j Per₁, ∃ y : Y, b • y = y) → ∃ y : Y, ∀ b : B₁, b • y = y)
    (hpiece₂ : ∀ (Y : Type u) [MulAction B₂ Y] (S : SimpleGraph Y), IsFreeOnEdges B₂ S →
      (∀ b ∈ insert j' Per₂, ∃ y : Y, b • y = y) → ∃ y : Y, ∀ b : B₂, b • y = y)
    {V : Type u} [MulAction P V] {T : SimpleGraph V} (hT : IsFreeOnEdges P T) {W : Set V}
    (hWc : (T.induce W).Preconnected)
    (hGW : ∀ g ∈ β₁.range ⊔ β₂.range, ∀ v ∈ W, g • v ∈ W)
    {a b : V} (hab : T.Adj a b) (ha : a ∈ W) (hb : b ∈ W)
    (hone : ∀ ⦃x y⦄, T.Adj x y → ∃ p : P, s(p • a, p • b) = s(x, y))
    (hW : ∀ ⦃x y⦄, T.Adj x y → x ∈ W → y ∈ W → ∀ p : P, p • x ∈ W → p • y ∈ W →
      p ∈ β₁.range ⊔ β₂.range)
    (hfg : ∀ v ∈ W, (stabilizer ↥(β₁.range ⊔ β₂.range) v).FG)
    (hloc : ∀ v ∈ W, IsLocallyIndicable (stabilizer ↥(β₁.range ⊔ β₂.range) v))
    (hmove : ∀ v ∈ W, ∃ g ∈ β₁.range ⊔ β₂.range, g • v ≠ v)
    (hPer₁ : ∀ c ∈ Per₁, ∃ v ∈ W, β₁ c • v = v) (hPer₂ : ∀ c ∈ Per₂, ∃ v ∈ W, β₂ c • v = v)
    {V' : Type u} [MulAction P' V'] {T' : SimpleGraph V'} (hT' : IsFreeOnEdges P' T')
    (hPer₁' : ∀ c ∈ Per₁, ∃ w : V', π (β₁ c) • w = w)
    (hPer₂' : ∀ c ∈ Per₂, ∃ w : V', π (β₂ c) • w = w) :
    ∃ w : V', (∀ c : B₁, π (β₁ c) • w = w) ∧ ∀ c : B₂, π (β₂ c) • w = w := by
  obtain ⟨w, hw⟩ := (isInPieces_of_amalgam hβ₁ hβ₂ j j' hj hj' Per₁ Per₂ hpiece₁
    hpiece₂).exists_smul_eq_map π hker hπr hr hT hWc hGW hab ha hb hone hW hfg hloc hmove
    (by
      rintro p (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩)
      exacts [hPer₁ c hc, hPer₂ c hc]) (T' := T')
    (hT' := ⟨hT'.isTree, fun q x y h => hT'.adj (q : P') h,
      fun q x y h hq => Subtype.ext (hT'.eq_one h hq)⟩)
    (fun p hp q hq => by
      rcases hp with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
      · exact (hPer₁' c hc).imp fun w hw => show (q : P') • w = w from hq.symm ▸ hw
      · exact (hPer₂' c hc).imp fun w hw => show (q : P') • w = w from hq.symm ▸ hw)
  exact ⟨w,
    fun c => hw ⟨π (β₁ c), Subgroup.mem_map_of_mem π (Subgroup.mem_sup_left ⟨c, rfl⟩)⟩,
    fun c => hw ⟨π (β₂ c), Subgroup.mem_map_of_mem π (Subgroup.mem_sup_right ⟨c, rfl⟩)⟩⟩

end TreeAction
