/-
Subgroups that generate a group modulo the terms of its lower central series.
-/
import Mathlib.GroupTheory.Nilpotent

/-!
# Generation modulo the lower central series

A subgroup `H` of a nilpotent group `N` with `H [N, N] = N` is the whole group.  Hence a subgroup
of any group `G` that, together with the commutator subgroup, generates `G` also generates `G`
together with each term of the lower central series: a family of elements whose images generate
the abelianised group generates the group modulo every term of its lower central series.

## Main results

* `Subgroup.eq_top_of_sup_commutator_eq_top`: the statement for nilpotent groups.
* `Subgroup.sup_lowerCentralSeries_eq_top`: the statement for the terms of the lower central
  series of any group.
* `Subgroup.exists_inv_mul_mem_lowerCentralSeries`: the same for the range of a homomorphism.
-/

open scoped commutatorElement

/-- Multiplying the first entry of a commutator by a central element does not change the
commutator. -/
theorem commutatorElement_mul_left_of_mem_center {G : Type*} [Group G] {z : G}
    (hz : z ∈ Subgroup.center G) (g b : G) : ⁅g * z, b⁆ = ⁅g, b⁆ := by
  rw [Subgroup.mem_center_iff] at hz
  have e : z * b * z⁻¹ = b := by rw [← hz b, mul_inv_cancel_right]
  calc ⁅g * z, b⁆ = g * (z * b * z⁻¹) * g⁻¹ * b⁻¹ := by
        rw [commutatorElement_def]
        group
    _ = ⁅g, b⁆ := by rw [e, commutatorElement_def]

/-- Multiplying the second entry of a commutator by a central element does not change the
commutator. -/
theorem commutatorElement_mul_right_of_mem_center {G : Type*} [Group G] {z : G}
    (hz : z ∈ Subgroup.center G) (g b : G) : ⁅g, b * z⁆ = ⁅g, b⁆ := by
  rw [Subgroup.mem_center_iff] at hz
  have e : z * g⁻¹ * z⁻¹ = g⁻¹ := by rw [← hz g⁻¹, mul_inv_cancel_right]
  calc ⁅g, b * z⁆ = g * b * (z * g⁻¹ * z⁻¹) * b⁻¹ := by
        rw [commutatorElement_def]
        group
    _ = ⁅g, b⁆ := by rw [e, commutatorElement_def]

/-- **Generators of a nilpotent group.**  A subgroup of a nilpotent group that generates the
group together with the commutator subgroup is the whole group. -/
theorem Subgroup.eq_top_of_sup_commutator_eq_top {N : Type*} [Group N] [Group.IsNilpotent N]
    (H : Subgroup N) (h : H ⊔ _root_.commutator N = ⊤) : H = ⊤ := by
  revert H
  refine Group.nilpotent_center_quotient_ind
    (P := fun N _ _ => ∀ H : Subgroup N, H ⊔ _root_.commutator N = ⊤ → H = ⊤) N
    (fun N _ _ H _ => Subsingleton.elim _ _) fun N _ _ ih H h => ?_
  -- the image of `H` in the quotient by the centre is everything
  have h1 : H.map (QuotientGroup.mk' (Subgroup.center N)) = ⊤ := by
    apply ih
    have h' := congrArg (Subgroup.map (QuotientGroup.mk' (Subgroup.center N))) h
    rwa [Subgroup.map_sup, _root_.commutator_def, Subgroup.map_commutator,
      Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)] at h'
  -- so every element is the product of an element of `H` and a central element
  have h2 : ∀ g : N, ∃ a ∈ H, ∃ z ∈ Subgroup.center N, a * z = g := by
    intro g
    have hg : QuotientGroup.mk' (Subgroup.center N) g ∈
        H.map (QuotientGroup.mk' (Subgroup.center N)) := by
      rw [h1]
      exact Subgroup.mem_top _
    obtain ⟨a, ha, hag⟩ := hg
    exact ⟨a, ha, a⁻¹ * g, QuotientGroup.eq.1 hag, mul_inv_cancel_left a g⟩
  -- and the commutators lie in `H`
  have h3 : _root_.commutator N ≤ H := by
    rw [_root_.commutator_def, Subgroup.commutator_le]
    intro a _ b _
    obtain ⟨a', ha', z, hz, rfl⟩ := h2 a
    obtain ⟨b', hb', z', hz', rfl⟩ := h2 b
    rw [commutatorElement_mul_left_of_mem_center hz, commutatorElement_mul_right_of_mem_center hz',
      commutatorElement_def]
    exact H.mul_mem (H.mul_mem (H.mul_mem ha' hb') (H.inv_mem ha')) (H.inv_mem hb')
  exact (sup_eq_left.2 h3).symm.trans h

/-- **Generation modulo the lower central series.**  A subgroup `H` of a group `G` that
generates `G` together with the commutator subgroup also generates `G` together with each term
of the lower central series of `G`. -/
theorem Subgroup.sup_lowerCentralSeries_eq_top {G : Type*} [Group G] (H : Subgroup G)
    (h : H ⊔ _root_.commutator G = ⊤) (n : ℕ) :
    H ⊔ (⊤ : Subgroup G).lowerCentralSeries n = ⊤ := by
  obtain ⟨L, hL⟩ : ∃ L : Subgroup G, L = (⊤ : Subgroup G).lowerCentralSeries n := ⟨_, rfl⟩
  have hLn : L.Normal := by
    rw [hL]
    infer_instance
  rw [← hL]
  -- the quotient by the term of the lower central series is nilpotent
  have hnil : Group.IsNilpotent (G ⧸ L) := by
    rw [Subgroup.nilpotent_iff_lowerCentralSeries]
    refine ⟨n, ?_⟩
    have h' := Subgroup.map_lowerCentralSeries (⊤ : Subgroup G) (QuotientGroup.mk' L) n
    rw [Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective L), ← hL,
      QuotientGroup.map_mk'_self] at h'
    exact h'.symm
  have h1 : H.map (QuotientGroup.mk' L) = ⊤ := by
    apply Subgroup.eq_top_of_sup_commutator_eq_top
    have h' := congrArg (Subgroup.map (QuotientGroup.mk' L)) h
    rwa [Subgroup.map_sup, _root_.commutator_def, Subgroup.map_commutator,
      Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)] at h'
  rw [eq_top_iff]
  intro g _
  have hg : QuotientGroup.mk' L g ∈ H.map (QuotientGroup.mk' L) := by
    rw [h1]
    exact Subgroup.mem_top _
  obtain ⟨a, ha, hag⟩ := hg
  have h4 : a⁻¹ * g ∈ L := QuotientGroup.eq.1 hag
  rw [← mul_inv_cancel_left a g]
  exact Subgroup.mul_mem_sup ha h4

/-- The range of a homomorphism that is trivial on no nontrivial abelian quotient generates
modulo every term of the lower central series. -/
theorem Subgroup.exists_inv_mul_mem_lowerCentralSeries {G : Type*} [Group G] {F : Type*}
    [Group F] (f : F →* G) (h : f.range ⊔ _root_.commutator G = ⊤) (q : ℕ) (g : G) :
    ∃ w, (f w)⁻¹ * g ∈ (⊤ : Subgroup G).lowerCentralSeries q := by
  have hg : g ∈ f.range ⊔ (⊤ : Subgroup G).lowerCentralSeries q := by
    rw [Subgroup.sup_lowerCentralSeries_eq_top _ h q]
    exact Subgroup.mem_top g
  obtain ⟨_, ⟨w, rfl⟩, a, ha, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hg
  exact ⟨w, by rwa [inv_mul_cancel_left]⟩
