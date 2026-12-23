/-
Homomorphisms from the group of a link of the 3-sphere to a dihedral group, read on the meridians.
-/
import Canon.Knot.PeripheralPair
import Canon.Lemmas.Alexander.LinkAbelianization
import Canon.Lemmas.Knot.ComplementCircleMap
import Canon.Lemmas.Knot.UnknotGroup
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Homomorphisms of a link group to a dihedral group, on the meridians

The abelianisation of the group of a link of the 3-sphere is free abelian on the meridians of the
components.  Composing a homomorphism `ρ` from the group of the link to the dihedral group `D_p`
with the homomorphism `D_p → ℤ/2` that tells reflections from rotations, one sees that `ρ` sends
all the meridians of one component to reflections as soon as it sends one of them to a
reflection.

* `DihedralGroup.reflectionSign`: the homomorphism `D_p → ℤ/2` with kernel the rotations.
* `Knot.Link.map_eq_of_isMeridian`: a homomorphism to a commutative group takes one value on all
  the meridians of a component.
* `Knot.Link.map_mem_range_sr_iff_of_isMeridian`: one meridian of a component goes to a
  reflection exactly when another does.
* `Knot.Link.exists_monoidHom_forall_isMeridian_eq`: every element of a group is the common image
  of all the meridians under some homomorphism.
* `Knot.Link.card_monoidHom_dihedralGroup_not_forall_isMeridian`: the group of a knot has exactly
  `p` homomorphisms to `D_p` that do not send every meridian to a reflection.
* `Knot.Link.card_monoidHom_forall_isMeridian_of_commutator_eq_bot`,
  `Knot.card_monoidHom_unknot_forall_isMeridian`: for a knot with commutative group, such as the
  unknot, the homomorphisms whose values on the meridians satisfy a condition are counted by the
  elements that satisfy it.
-/

open scoped Manifold commutatorElement
open Metric

namespace DihedralGroup

variable {p : ℕ}

/-- The homomorphism from the dihedral group to the group with two elements whose kernel is the
subgroup of rotations: every reflection goes to the element that is not neutral. -/
def reflectionSign (p : ℕ) : DihedralGroup p →* Multiplicative (ZMod 2) :=
  MonoidHom.mk' (fun a => match a with
    | r _ => 1
    | sr _ => Multiplicative.ofAdd 1) (by
      rintro (a | a) (b | b)
      · simp
      · simp
      · simp
      · simp only [sr_mul_sr]
        rw [← ofAdd_add]
        rfl)

/-- The homomorphism `reflectionSign` sends every rotation to the neutral element. -/
@[simp] theorem reflectionSign_r (i : ZMod p) : reflectionSign p (r i) = 1 := rfl

/-- The homomorphism `reflectionSign` sends every reflection to the element that is not neutral. -/
@[simp] theorem reflectionSign_sr (i : ZMod p) :
    reflectionSign p (sr i) = Multiplicative.ofAdd 1 := rfl

/-- The reflections are the elements on which the sign is not neutral. -/
theorem reflectionSign_eq_ofAdd_one_iff (a : DihedralGroup p) :
    reflectionSign p a = Multiplicative.ofAdd 1 ↔ a ∈ Set.range (sr : ZMod p → DihedralGroup p) := by
  rcases a with i | i
  · simp only [reflectionSign_r, Set.mem_range, reduceCtorEq, exists_false, iff_false]
    decide
  · simp

/-- The rotations are the elements on which the sign is neutral. -/
theorem reflectionSign_eq_one_iff (a : DihedralGroup p) :
    reflectionSign p a = 1 ↔ a ∈ Set.range (r : ZMod p → DihedralGroup p) := by
  rcases a with i | i
  · simp
  · simp only [reflectionSign_sr, Set.mem_range, reduceCtorEq, exists_false, iff_false]
    decide

/-- An element of a dihedral group that is not a reflection is a rotation. -/
theorem mem_range_r_of_notMem_range_sr {a : DihedralGroup p}
    (h : a ∉ Set.range (sr : ZMod p → DihedralGroup p)) :
    a ∈ Set.range (r : ZMod p → DihedralGroup p) := by
  rcases a with i | i
  · exact ⟨i, rfl⟩
  · exact (h ⟨i, rfl⟩).elim

/-- A rotation is not a reflection. -/
theorem notMem_range_sr_of_mem_range_r {a : DihedralGroup p}
    (h : a ∈ Set.range (r : ZMod p → DihedralGroup p)) :
    a ∉ Set.range (sr : ZMod p → DihedralGroup p) := by
  rintro ⟨j, rfl⟩
  obtain ⟨i, hi⟩ := h
  exact absurd hi (by simp)

/-- The dihedral group `D_p` has `p` reflections.  (For `p = 0` the reflections are infinitely
many and the number is read as `0`.) -/
theorem card_range_sr (p : ℕ) :
    Nat.card {a : DihedralGroup p // a ∈ Set.range (sr : ZMod p → DihedralGroup p)} = p :=
  (Nat.card_congr (Equiv.ofInjective (sr : ZMod p → DihedralGroup p)
    fun _ _ h => sr.inj h).symm).trans (Nat.card_zmod p)

/-- The index of a rotation or of a reflection. -/
def zmodIndex : DihedralGroup p → ZMod p
  | r i => i
  | sr i => i

/-- An element of the dihedral group that is a rotation is the rotation with its own index
`zmodIndex`. -/
theorem eq_r_zmodIndex {a : DihedralGroup p}
    (h : a ∈ Set.range (r : ZMod p → DihedralGroup p)) : a = r (zmodIndex a) := by
  obtain ⟨i, rfl⟩ := h
  rfl

end DihedralGroup

namespace Knot

namespace Link

open FundamentalGroup

variable {n : ℕ} (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)

/-- A homomorphism from the group of a link of the 3-sphere to a commutative group takes the same
value on all the meridians of one component. -/
theorem map_eq_of_isMeridian {A : Type*} [CommGroup A] {x : L.complement}
    (φ : FundamentalGroup L.complement x →* A) {i : Fin n}
    {g g' : FundamentalGroup L.complement x} (hg : L.IsMeridian i g) (hg' : L.IsMeridian i g') :
    φ g = φ g' := by
  obtain ⟨ψ, -, hker, hmer⟩ := L.exists_monoidHom_meridian x
  have h1 : g⁻¹ * g' ∈ ψ.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hmer i g hg, hmer i g' hg', inv_mul_cancel]
  rw [hker] at h1
  have h2 := MonoidHom.mem_ker.1 (Abelianization.commutator_subset_ker φ h1)
  rwa [map_mul, map_inv, inv_mul_eq_one] at h2

/-- A homomorphism from the group of a link of the 3-sphere to a dihedral group sends one
meridian of a component to a reflection exactly when it sends another meridian of that component
to a reflection. -/
theorem map_mem_range_sr_iff_of_isMeridian {p : ℕ} {x : L.complement}
    (ρ : FundamentalGroup L.complement x →* DihedralGroup p) {i : Fin n}
    {g g' : FundamentalGroup L.complement x} (hg : L.IsMeridian i g) (hg' : L.IsMeridian i g') :
    ρ g ∈ Set.range (DihedralGroup.sr : ZMod p → DihedralGroup p) ↔
      ρ g' ∈ Set.range (DihedralGroup.sr : ZMod p → DihedralGroup p) := by
  rw [← DihedralGroup.reflectionSign_eq_ofAdd_one_iff,
    ← DihedralGroup.reflectionSign_eq_ofAdd_one_iff]
  have h := L.map_eq_of_isMeridian ((DihedralGroup.reflectionSign p).comp ρ) hg hg'
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply] at h
  rw [h]

/-- The sum of the coordinates, from `ℤⁿ` to `ℤ`, written multiplicatively. -/
def coordSum (n : ℕ) : Multiplicative (Fin n → ℤ) →* Multiplicative ℤ :=
  AddMonoidHom.toMultiplicative (∑ i : Fin n, Pi.evalAddMonoidHom (fun _ : Fin n => ℤ) i)

/-- The sum of the coordinates of a standard basis vector of `ℤⁿ` is `1`. -/
theorem coordSum_ofAdd_single (i : Fin n) :
    coordSum n (Multiplicative.ofAdd (Pi.single i 1)) = Multiplicative.ofAdd 1 := by
  show Multiplicative.ofAdd ((∑ j : Fin n, Pi.evalAddMonoidHom (fun _ : Fin n => ℤ) j)
    (Pi.single i 1)) = _
  rw [AddMonoidHom.finsetSum_apply]
  simp [Pi.single_apply]

/-- Every element `a` of a group `G` is the common image of all the meridians of a link of the
3-sphere under some homomorphism from the group of the link to `G`. -/
theorem exists_monoidHom_forall_isMeridian_eq {G : Type*} [Group G] (a : G) (x : L.complement) :
    ∃ ρ : FundamentalGroup L.complement x →* G,
      ∀ (i : Fin n) (g : FundamentalGroup L.complement x), L.IsMeridian i g → ρ g = a := by
  obtain ⟨ψ, -, -, hmer⟩ := L.exists_monoidHom_meridian x
  refine ⟨(zpowersHom G a).comp ((coordSum n).comp ψ), fun i g hg => ?_⟩
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hmer i g hg, coordSum_ofAdd_single,
    zpowersHom_apply, toAdd_ofAdd, zpow_one]

section Knots

variable (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)

/-- In the group of a knot of the 3-sphere every element is a power of a given meridian times an
element of the commutator subgroup, and the exponent can be read from the abelianisation. -/
theorem exists_zpow_mul_mem_commutator {x : K.complement}
    {m : FundamentalGroup K.complement x} (hm : K.IsMeridian 0 m) :
    ∃ k : FundamentalGroup K.complement x → ℤ, k m = 1 ∧
      ∀ g, (m ^ k g)⁻¹ * g ∈ commutator (FundamentalGroup K.complement x) := by
  obtain ⟨ψ, -, hker, hmer⟩ := K.exists_monoidHom_meridian x
  have hpow : ∀ j : ℤ, (Multiplicative.ofAdd (Pi.single (0 : Fin 1) (1 : ℤ)) :
      Multiplicative (Fin 1 → ℤ)) ^ j = Multiplicative.ofAdd (Pi.single 0 j) := by
    intro j
    apply Multiplicative.toAdd.injective
    rw [toAdd_zpow, toAdd_ofAdd, toAdd_ofAdd]
    funext i
    rw [Subsingleton.elim i 0]
    simp
  refine ⟨fun g => Multiplicative.toAdd (ψ g) 0, ?_, fun g => ?_⟩
  · show Multiplicative.toAdd (ψ m) 0 = 1
    rw [hmer 0 m hm, toAdd_ofAdd, Pi.single_eq_same]
  · rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, map_zpow, hmer 0 m hm, hpow,
      inv_mul_eq_one]
    apply Multiplicative.toAdd.injective
    rw [toAdd_ofAdd]
    funext i
    rw [Subsingleton.elim i 0, Pi.single_eq_same]

/-- A homomorphism from the group of a knot of the 3-sphere to a dihedral group that sends one
meridian to a rotation is determined by the image of that meridian: it sends every element to a
power of that image, with an exponent that does not depend on the homomorphism. -/
theorem exists_forall_map_eq_zpow_of_mem_range_r {x : K.complement}
    {m : FundamentalGroup K.complement x} (hm : K.IsMeridian 0 m) :
    ∃ k : FundamentalGroup K.complement x → ℤ, k m = 1 ∧
      ∀ (p : ℕ) (ρ : FundamentalGroup K.complement x →* DihedralGroup p),
        ρ m ∈ Set.range (DihedralGroup.r : ZMod p → DihedralGroup p) →
          ∀ g, ρ g = ρ m ^ k g := by
  obtain ⟨k, hk1, hk⟩ := K.exists_zpow_mul_mem_commutator hm
  refine ⟨k, hk1, fun p ρ hρ g => ?_⟩
  -- every value of `ρ` is a rotation
  have hsign : ∀ c ∈ commutator (FundamentalGroup K.complement x),
      (DihedralGroup.reflectionSign p).comp ρ c = 1 := fun c hc =>
    MonoidHom.mem_ker.1 (Abelianization.commutator_subset_ker _ hc)
  have hrot : ∀ g, ρ g ∈ Set.range (DihedralGroup.r : ZMod p → DihedralGroup p) := by
    intro g
    rw [← DihedralGroup.reflectionSign_eq_one_iff]
    have h1 := hsign _ (hk g)
    rw [MonoidHom.comp_apply, map_mul, map_inv, map_zpow, map_mul, map_inv, map_zpow,
      (DihedralGroup.reflectionSign_eq_one_iff _).2 hρ, one_zpow, inv_one, one_mul] at h1
    exact h1
  -- so `ρ` is trivial on the commutator subgroup
  have hcomm : commutator (FundamentalGroup K.complement x) ≤ ρ.ker := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨a, b, rfl⟩
    obtain ⟨i, hi⟩ := hrot a
    obtain ⟨j, hj⟩ := hrot b
    show ρ ⁅a, b⁆ = 1
    rw [map_commutatorElement, ← hi, ← hj, commutatorElement_eq_one_iff_commute]
    show DihedralGroup.r i * DihedralGroup.r j = DihedralGroup.r j * DihedralGroup.r i
    rw [DihedralGroup.r_mul_r, DihedralGroup.r_mul_r, add_comm]
  have h2 := MonoidHom.mem_ker.1 (hcomm (hk g))
  rw [map_mul, map_inv, map_zpow, inv_mul_eq_one] at h2
  exact h2.symm

/-- **The homomorphisms of a knot group to `D_p` that are not colourings.**  The group of a knot
of the 3-sphere has exactly `p` homomorphisms to the dihedral group `D_p` that do not send every
meridian to a reflection: they send the meridians to one rotation, and every rotation occurs
once.  (For `p = 0` the group is the infinite dihedral group and the number is read as `0`.) -/
theorem card_monoidHom_dihedralGroup_not_forall_isMeridian (x : K.complement) (p : ℕ) :
    Nat.card {ρ : FundamentalGroup K.complement x →* DihedralGroup p //
      ¬ ∀ (i : Fin 1) (g : FundamentalGroup K.complement x), K.IsMeridian i g →
        ρ g ∈ Set.range (DihedralGroup.sr : ZMod p → DihedralGroup p)} = p := by
  obtain ⟨m, hm⟩ := K.exists_isMeridian_at 0 x
  obtain ⟨k, hk1, hk⟩ := K.exists_forall_map_eq_zpow_of_mem_range_r hm
  have key : ∀ ρ : FundamentalGroup K.complement x →* DihedralGroup p,
      (¬ ∀ (i : Fin 1) (g : FundamentalGroup K.complement x), K.IsMeridian i g →
        ρ g ∈ Set.range (DihedralGroup.sr : ZMod p → DihedralGroup p)) ↔
      ρ m ∈ Set.range (DihedralGroup.r : ZMod p → DihedralGroup p) := by
    intro ρ
    constructor
    · intro h
      apply DihedralGroup.mem_range_r_of_notMem_range_sr
      intro hsr
      apply h
      intro i g hg
      rw [Subsingleton.elim i 0] at hg
      exact (K.map_mem_range_sr_iff_of_isMeridian ρ hg hm).2 hsr
    · intro h hall
      exact DihedralGroup.notMem_range_sr_of_mem_range_r h (hall 0 m hm)
  refine (Nat.card_congr (Equiv.ofBijective
    (fun ρ => DihedralGroup.zmodIndex (ρ.1 m)) ⟨?_, ?_⟩)).trans (Nat.card_zmod p)
  · rintro ⟨ρ₁, h₁⟩ ⟨ρ₂, h₂⟩ h
    have e₁ := DihedralGroup.eq_r_zmodIndex ((key ρ₁).1 h₁)
    have e₂ := DihedralGroup.eq_r_zmodIndex ((key ρ₂).1 h₂)
    have hm12 : ρ₁ m = ρ₂ m := by
      rw [e₁, e₂]
      exact congrArg DihedralGroup.r h
    apply Subtype.ext
    ext g
    show ρ₁ g = ρ₂ g
    rw [hk p ρ₁ ((key ρ₁).1 h₁) g, hk p ρ₂ ((key ρ₂).1 h₂) g, hm12]
  · intro j
    obtain ⟨ρ, hρ⟩ := K.exists_monoidHom_forall_isMeridian_eq (DihedralGroup.r j) x
    have hρm : ρ m = DihedralGroup.r j := hρ 0 m hm
    refine ⟨⟨ρ, (key ρ).2 ⟨j, hρm.symm⟩⟩, ?_⟩
    show DihedralGroup.zmodIndex (ρ m) = j
    rw [hρm]
    rfl

/-- **Knots with commutative group.**  If the group of a knot of the 3-sphere is commutative,
the homomorphisms to a group `G` whose values on the meridians satisfy a condition `P` are as
many as the elements of `G` that satisfy `P`: the group is generated by any meridian. -/
theorem card_monoidHom_forall_isMeridian_of_commutator_eq_bot (x : K.complement)
    (hK : commutator (FundamentalGroup K.complement x) = ⊥) (G : Type*) [Group G]
    (P : G → Prop) :
    Nat.card {ρ : FundamentalGroup K.complement x →* G //
      ∀ (i : Fin 1) (g : FundamentalGroup K.complement x), K.IsMeridian i g → P (ρ g)} =
      Nat.card {a : G // P a} := by
  obtain ⟨m, hm⟩ := K.exists_isMeridian_at 0 x
  obtain ⟨k, -, hk⟩ := K.exists_zpow_mul_mem_commutator hm
  have hgen : ∀ g, g = m ^ k g := by
    intro g
    have h := hk g
    rw [hK, Subgroup.mem_bot, inv_mul_eq_one] at h
    exact h.symm
  have hext : ∀ ρ ρ' : FundamentalGroup K.complement x →* G, ρ m = ρ' m → ρ = ρ' := by
    intro ρ ρ' h
    ext g
    rw [hgen g, map_zpow, map_zpow, h]
  choose φ hφ using fun a : G => K.exists_monoidHom_forall_isMeridian_eq a x
  exact Nat.card_congr ⟨fun ρ => ⟨ρ.1 m, ρ.2 0 m hm⟩,
    fun a => ⟨φ a.1, fun i g hg => by rw [hφ a.1 i g hg]; exact a.2⟩,
    fun ρ => Subtype.ext (hext _ _ (hφ _ 0 m hm)),
    fun a => Subtype.ext (hφ a.1 0 m hm)⟩

end Knots

end Link

/-- The group of the unknot of the 3-sphere is commutative: its commutator subgroup is
trivial. -/
theorem commutator_unknotGroup_eq_bot (x : unknot.toSphere.complement) :
    commutator (FundamentalGroup unknot.toSphere.complement x) = ⊥ := by
  rw [commutator_eq_closure, Subgroup.closure_eq_bot_iff]
  rintro _ ⟨a, b, rfl⟩
  exact commutatorElement_eq_one_iff_commute.2 (unknotGroup_mul_comm x a b)

/-- **The unknot.**  The homomorphisms from the group of the unknot of the 3-sphere to a group
`G` whose values on the meridians satisfy a condition `P` are as many as the elements of `G` that
satisfy `P`. -/
theorem card_monoidHom_unknot_forall_isMeridian (x : unknot.toSphere.complement) (G : Type*)
    [Group G] (P : G → Prop) :
    Nat.card {ρ : FundamentalGroup unknot.toSphere.complement x →* G //
      ∀ (i : Fin 1) (g : FundamentalGroup unknot.toSphere.complement x),
        unknot.toSphere.IsMeridian i g → P (ρ g)} = Nat.card {a : G // P a} :=
  unknot.toSphere.card_monoidHom_forall_isMeridian_of_commutator_eq_bot x
    (commutator_unknotGroup_eq_bot x) G P

end Knot
