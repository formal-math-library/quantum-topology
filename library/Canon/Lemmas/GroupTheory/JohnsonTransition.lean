/-
The automorphisms of nilpotent quotients attached to two homomorphisms bijective on them.
-/
import Canon.GroupTheory.LowerCentralQuotient
import Canon.Lemmas.GroupTheory.JohnsonDisplacement
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Transition automorphisms of nilpotent quotients

Two homomorphisms `f, g : F → G` that are bijective on the quotient by a term of the lower
central series differ there by a unique automorphism `ρ` of the quotient of `F`, with `g ∘ ρ = f`.
The automorphisms for consecutive terms are compatible, and they multiply when the homomorphisms
are composed as the two ends of stacked cylinders.

## Main results

* `Subgroup.existsUnique_transition`: the automorphism.
* `Subgroup.transition_compatible`: compatibility with the projections.
* `Subgroup.transition_mul`: the composition law.
* `Subgroup.transition_map_eq`: what both ends agree on is fixed.
-/

variable {F G : Type*} [Group F] [Group G]

namespace Subgroup

/-- The map that a homomorphism induces on the quotients by a term of the lower central series. -/
abbrev quotientMap (f : F →* G) (m : ℕ) :
    F ⧸ (⊤ : Subgroup F).lowerCentralSeries m →* G ⧸ (⊤ : Subgroup G).lowerCentralSeries m :=
  QuotientGroup.map _ _ f (Group.lowerCentralSeries_le_comap f m)

/-- The unique automorphism `ρ` of the quotient of `F` with `g ∘ ρ = f`. -/
theorem existsUnique_transition (f g : F →* G) (m : ℕ)
    (hf : Function.Bijective (quotientMap f m)) (hg : Function.Bijective (quotientMap g m)) :
    ∃! ρ : MulAut (F ⧸ (⊤ : Subgroup F).lowerCentralSeries m),
      ∀ x, quotientMap g m (ρ x) = quotientMap f m x := by
  let e := (MulEquiv.ofBijective (quotientMap f m) hf).trans
    (MulEquiv.ofBijective (quotientMap g m) hg).symm
  refine ⟨e, fun x => (MulEquiv.ofBijective (quotientMap g m) hg).apply_symm_apply _, fun ρ h =>
    MulEquiv.ext fun x => hg.1 ((h x).trans ?_)⟩
  exact ((MulEquiv.ofBijective (quotientMap g m) hg).apply_symm_apply _).symm

/-- The transition automorphisms of consecutive quotients commute with the projection. -/
theorem transition_compatible (f g : F →* G) {m n : ℕ} (hmn : m ≤ n)
    (hg : Function.Bijective (quotientMap g m))
    {ρm : MulAut (F ⧸ (⊤ : Subgroup F).lowerCentralSeries m)}
    {ρn : MulAut (F ⧸ (⊤ : Subgroup F).lowerCentralSeries n)}
    (hm : ∀ x, quotientMap g m (ρm x) = quotientMap f m x)
    (hn : ∀ x, quotientMap g n (ρn x) = quotientMap f n x)
    (x : F ⧸ (⊤ : Subgroup F).lowerCentralSeries n) :
    QuotientGroup.map _ _ (MonoidHom.id F)
        (Subgroup.lowerCentralSeries_antitone (⊤ : Subgroup F) hmn) (ρn x) =
      ρm (QuotientGroup.map _ _ (MonoidHom.id F)
        (Subgroup.lowerCentralSeries_antitone (⊤ : Subgroup F) hmn) x) := by
  apply hg.1
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective (ρn (QuotientGroup.mk a))
  have h := hn (QuotientGroup.mk a)
  rw [← hb] at h ⊢
  rw [hm]
  have h' := congrArg (QuotientGroup.map _ _ (MonoidHom.id G)
    (Subgroup.lowerCentralSeries_antitone (⊤ : Subgroup G) hmn)) h
  exact h'

/-- The map on quotients of a composite is the composite of the maps. -/
theorem quotientMap_comp {H : Type*} [Group H] (p : H →* G) (q : F →* H) {m : ℕ}
    (z : F ⧸ (⊤ : Subgroup F).lowerCentralSeries m) :
    quotientMap (p.comp q) m z = quotientMap p m (quotientMap q m z) := by
  obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective z
  rfl

/-- The composition law: if the ends `f₁, g₁` and `f₂, g₂` are glued by `i ∘ g₁ = j ∘ f₂` then the
transition of `i ∘ f₁` and `j ∘ g₂` is the product of the transitions. -/
theorem transition_mul {G₁ G₂ : Type*} [Group G₁] [Group G₂] (f₁ g₁ : F →* G₁) (f₂ g₂ : F →* G₂)
    (i : G₁ →* G) (j : G₂ →* G) (hij : i.comp g₁ = j.comp f₂) {m : ℕ}
    {ρ₁ ρ₂ : MulAut (F ⧸ (⊤ : Subgroup F).lowerCentralSeries m)}
    (h₁ : ∀ x, quotientMap g₁ m (ρ₁ x) = quotientMap f₁ m x)
    (h₂ : ∀ x, quotientMap g₂ m (ρ₂ x) = quotientMap f₂ m x)
    (x : F ⧸ (⊤ : Subgroup F).lowerCentralSeries m) :
    quotientMap (j.comp g₂) m ((ρ₂ * ρ₁) x) = quotientMap (i.comp f₁) m x := by
  rw [MulAut.mul_apply, quotientMap_comp j g₂, h₂, ← quotientMap_comp, ← hij, quotientMap_comp,
    h₁, ← quotientMap_comp]

/-- An element on which the two homomorphisms agree is fixed by the transition. -/
theorem transition_map_eq (f g : F →* G) {m : ℕ} (hg : Function.Bijective (quotientMap g m))
    {ρ : MulAut (F ⧸ (⊤ : Subgroup F).lowerCentralSeries m)}
    (h : ∀ x, quotientMap g m (ρ x) = quotientMap f m x) {w : F} (hw : f w = g w) :
    ρ (QuotientGroup.mk w) = QuotientGroup.mk w := by
  apply hg.1
  rw [h, QuotientGroup.map_mk, QuotientGroup.map_mk, hw]

end Subgroup
