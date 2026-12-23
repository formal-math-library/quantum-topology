/-
Split links: the group of the complement is a free product, and a criterion for a link to be
non-split by counting homomorphisms to the symmetric group on three letters.
-/
import Canon.Lemmas.Knot.SplitIsotopy
import Canon.Lemmas.FundamentalGroup.SeparatedComplement
import Canon.Lemmas.Knot.LinkFilling
import Canon.Lemmas.Knot.MeridianLinking
import Canon.Lemmas.Knot.SeifertInvariance
import Canon.Lemmas.Knot.TubeExistence

/-!
# The group of a split link

A split link `L` of `ℝ³` (`Knot.Link.IsSplitLink`) is carried by a homeomorphism of `ℝ³` to a link
whose components fall on the two sides of a plane.  More generally, let two non-empty sets of
components of a link be carried by a homeomorphism of `ℝ³` into the two sides of a plane.  The
complement of these components is the union of two open sets that meet in a slab, so that by the
theorem of Seifert and van Kampen its group is the free product of the groups of the two sublinks
(`Knot.Link.nonempty_mulEquiv_coprod_complementOf_union`, and for a split link
`Knot.Link.IsSplitLink.exists_mulEquiv_coprod`).  Here the group of a sublink is the fundamental
group of the complement `Knot.Link.complementOf L S` of the components in a set `S`.

This gives a criterion for links to be non-split that needs no meridians: the number of
homomorphisms to a group `H` from the group of a split link is the product of the numbers for
the two sublinks (`Knot.Link.IsSplitLink.exists_card_monoidHom_eq_mul`), and for the symmetric group
on three letters each of the two numbers is even, since the group of a non-empty link has a
homomorphism onto the integers, the linking number with one of its components
(`Knot.Tube.exists_monoidHom_complementOf_eq_ofAdd_one`,
`Knot.even_card_monoidHom_perm_three`).  Hence the number of homomorphisms from the group of a
split link to the symmetric group on three letters is divisible by `4`
(`Knot.Link.IsSplitLink.four_dvd_card_monoidHom_perm_three`), and a link for which it is not is
non-split (`Knot.Link.not_isSplitLink_of_not_four_dvd_card_monoidHom_perm_three`).
-/

open scoped Manifold
open Set FundamentalGroup unitInterval

namespace Knot

/-- A group with a homomorphism to the integers that takes the value `1` has an even number of
homomorphisms to the symmetric group on three letters (zero if there are infinitely many).
Conjugation by a transposition `τ` is an involution of the set of these homomorphisms; the
homomorphisms that it fixes have their values in `{1, τ}`, and on them the multiplication by the
homomorphism `g ↦ τ ^ χ(g)` is an involution without fixed points. -/
theorem even_card_monoidHom_perm_three {G : Type*} [Group G] (χ : G →* Multiplicative ℤ) {g₀ : G}
    (hg₀ : χ g₀ = Multiplicative.ofAdd 1) : Even (Nat.card (G →* Equiv.Perm (Fin 3))) := by
  classical
  rcases finite_or_infinite (G →* Equiv.Perm (Fin 3)) with hfin | hinf
  swap
  · rw [Nat.card_eq_zero_of_infinite]
    exact ⟨0, rfl⟩
  have := Fintype.ofFinite (G →* Equiv.Perm (Fin 3))
  set τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 with hτ
  have hττ : τ * τ = 1 := Equiv.swap_mul_self 0 1
  have hτ1 : τ ≠ 1 := by
    rw [hτ]
    decide
  have hτinv : τ⁻¹ = τ := Equiv.swap_inv 0 1
  have hpow : ∀ k : ℤ, τ ^ k = 1 ∨ τ ^ k = τ := by
    intro k
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left
      rw [← two_mul, zpow_mul, zpow_two, hττ, one_zpow]
    · right
      rw [zpow_add, zpow_one, zpow_mul, zpow_two, hττ, one_zpow, one_mul]
  -- the homomorphism `g ↦ τ ^ χ(g)`
  set ε : G →* Equiv.Perm (Fin 3) := (zpowersHom (Equiv.Perm (Fin 3)) τ).comp χ with hε
  have hεval : ∀ g, ε g = 1 ∨ ε g = τ := fun g => hpow _
  have hεsq : ∀ g, ε g * ε g = 1 := by
    intro g
    rcases hεval g with h | h <;> rw [h]
    · exact one_mul 1
    · exact hττ
  have hε0 : ε g₀ = τ := by
    show (zpowersHom (Equiv.Perm (Fin 3)) τ) (χ g₀) = τ
    rw [hg₀, zpowersHom_apply, toAdd_ofAdd, zpow_one]
  have hετ : ∀ g, τ * ε g * τ = ε g := by
    intro g
    rcases hεval g with h | h <;> rw [h]
    · rw [mul_one, hττ]
    · rw [hττ, one_mul]
  -- conjugation by `τ`
  set conj : (G →* Equiv.Perm (Fin 3)) → (G →* Equiv.Perm (Fin 3)) :=
    fun φ => (MulAut.conj τ).toMonoidHom.comp φ with hconjdef
  have hconj : ∀ φ g, conj φ g = τ * φ g * τ := by
    intro φ g
    show τ * φ g * τ⁻¹ = τ * φ g * τ
    rw [hτinv]
  have hconj2 : ∀ φ, conj (conj φ) = φ := by
    intro φ
    ext g : 1
    rw [hconj, hconj, ← mul_assoc, ← mul_assoc, hττ, one_mul, mul_assoc, hττ, mul_one]
  -- on the fixed homomorphisms, the multiplication by `ε`
  have hcomm : ∀ φ, conj φ = φ → ∀ g h, ε g * φ h = φ h * ε g := by
    intro φ hφ g h
    have h1 : τ * φ h = φ h * τ := by
      have h2 := hconj φ h
      rw [hφ] at h2
      calc τ * φ h = τ * (τ * φ h * τ) := by rw [← h2]
        _ = φ h * τ := by rw [← mul_assoc, ← mul_assoc, hττ, one_mul]
    rcases hεval g with h3 | h3 <;> rw [h3]
    · rw [one_mul, mul_one]
    · exact h1
  let tw : (φ : G →* Equiv.Perm (Fin 3)) → conj φ = φ → (G →* Equiv.Perm (Fin 3)) :=
    fun φ hφ =>
      { toFun := fun g => φ g * ε g
        map_one' := by rw [map_one, map_one, one_mul]
        map_mul' := fun g h => by
          rw [map_mul, map_mul, mul_assoc, ← mul_assoc (φ h), ← hcomm φ hφ g h, mul_assoc,
            mul_assoc] }
  have htw : ∀ φ hφ g, tw φ hφ g = φ g * ε g := fun _ _ _ => rfl
  have htwconj : ∀ φ hφ, conj (tw φ hφ) = tw φ hφ := by
    intro φ hφ
    ext g : 1
    have h1 := hconj φ g
    rw [hφ] at h1
    rw [hconj]
    show τ * (φ g * ε g) * τ = φ g * ε g
    calc τ * (φ g * ε g) * τ = (τ * φ g * τ) * (τ * ε g * τ) := by
          rw [mul_assoc (τ * φ g) τ, ← mul_assoc τ (τ * ε g), ← mul_assoc τ τ, hττ, one_mul]
          simp only [mul_assoc]
      _ = φ g * ε g := by rw [← h1, hετ]
  have htw2 : ∀ φ hφ, tw (tw φ hφ) (htwconj φ hφ) = φ := by
    intro φ hφ
    ext g : 1
    show φ g * ε g * ε g = φ g
    rw [mul_assoc, hεsq, mul_one]
  have htwne : ∀ φ hφ, tw φ hφ ≠ φ := by
    intro φ hφ h
    have h1 : φ g₀ * ε g₀ = φ g₀ := DFunLike.congr_fun h g₀
    rw [hε0] at h1
    exact hτ1 (mul_left_cancel (h1.trans (mul_one _).symm))
  -- the involution without fixed points
  set Θ : (G →* Equiv.Perm (Fin 3)) → (G →* Equiv.Perm (Fin 3)) :=
    fun φ => if h : conj φ = φ then tw φ h else conj φ with hΘ
  have hΘinv : Function.Involutive Θ := by
    intro φ
    by_cases h : conj φ = φ
    · have e1 : Θ φ = tw φ h := dif_pos h
      rw [e1]
      have e2 : Θ (tw φ h) = tw (tw φ h) (htwconj φ h) := dif_pos (htwconj φ h)
      rw [e2]
      exact htw2 φ h
    · have e1 : Θ φ = conj φ := dif_neg h
      rw [e1]
      have h' : ¬ conj (conj φ) = conj φ := by
        rw [hconj2]
        exact fun h'' => h h''.symm
      have e2 : Θ (conj φ) = conj (conj φ) := dif_neg h'
      rw [e2, hconj2]
  have hΘne : ∀ φ, Θ φ ≠ φ := by
    intro φ
    by_cases h : conj φ = φ
    · have e1 : Θ φ = tw φ h := dif_pos h
      rw [e1]
      exact htwne φ h
    · have e1 : Θ φ = conj φ := dif_neg h
      rw [e1]
      exact h
  have hsupp : (hΘinv.toPerm Θ).support = Finset.univ := by
    ext φ
    simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
    exact hΘne φ
  have h2 : (hΘinv.toPerm Θ) ^ 2 = 1 := by
    ext φ : 1
    rw [pow_two]
    exact hΘinv φ
  have hdvd := Equiv.Perm.two_dvd_card_support h2
  rw [hsupp, Finset.card_univ] at hdvd
  rw [Nat.card_eq_fintype_card]
  exact even_iff_two_dvd.2 hdvd

namespace Tube

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- **The group of a non-empty sublink maps onto the integers.**  For a link of `ℝ³` with a tube
and a non-empty set `S` of components, the fundamental group of the complement of the components
in `S`, at any base point, has a homomorphism to the integers that takes the value `1`: the
linking number with one of the components in `S`, whose value on a meridian of that component is
`1`. -/
theorem exists_monoidHom_complementOf_eq_ofAdd_one (T : Tube L) {S : Finset (Fin n)}
    (hS : S.Nonempty) (a : L.complementOf S) :
    ∃ (χ : FundamentalGroup (L.complementOf S) a →* Multiplicative ℤ)
      (g : FundamentalGroup (L.complementOf S) a), χ g = Multiplicative.ofAdd 1 := by
  obtain ⟨i, hi⟩ := hS
  -- the meridian of the `i`-th component, in the complement of that component
  set b : ↥(Set.range (L i))ᶜ := ⟨T i (0, 1), T.apply_mem_compl_range i 0 one_ne_zero⟩ with hb
  have hbT : (b : EuclideanSpace ℝ (Fin 3)) = T i (0, 1) := rfl
  set μ : Path b b := T.framingLoop i hbT 0 1 with hμdef
  have hμ : ∀ s : I, (μ s : EuclideanSpace ℝ (Fin 3)) =
      T i (0, Complex.exp (2 * Real.pi * s * Complex.I)) := T.framingLoop_zero_one_apply i hbT
  obtain ⟨ψ, -, -, hψ⟩ := Abelianization.exists_monoidHom_ker_eq_commutator_of_zpow_injective
    (T.zpowers_abelianization_meridian i μ hμ) (T.abelianization_meridian_zpow_injective i μ hμ)
  -- the meridian lies in the complement of all components
  have hmem : ∀ s : I, (μ s : EuclideanSpace ℝ (Fin 3)) ∈
      (L.complementOf S : Set (EuclideanSpace ℝ (Fin 3))) := by
    intro s
    rw [SetLike.mem_coe, L.mem_complementOf]
    intro j _ t h
    rw [hμ s, ← T.core j t] at h
    exact Complex.exp_ne_zero _ (T.injective h).2.1.symm
  set μM : Path (b : EuclideanSpace ℝ (Fin 3)) (b : EuclideanSpace ℝ (Fin 3)) :=
    μ.map continuous_subtype_val with hμM
  have hmem' : ∀ s, μM s ∈ (L.complementOf S : Set (EuclideanSpace ℝ (Fin 3))) := hmem
  set a₀ : L.complementOf S := ⟨(b : EuclideanSpace ℝ (Fin 3)), by simpa using hmem' 0⟩ with ha₀
  set μ' : Path a₀ a₀ := μM.subtypeMk hmem' with hμ'
  -- the inclusion into the complement of the `i`-th component
  let ι : C(L.complementOf S, ↥(Set.range (L i))ᶜ) :=
    ⟨fun x => ⟨x.1, fun ⟨t, ht⟩ => (L.mem_complementOf S x.1).1 x.2 i hi t ht⟩,
      Continuous.subtype_mk continuous_subtype_val _⟩
  have hιμ : μ'.map ι.continuous = μ := by
    ext s
    rfl
  have hval : (ψ.comp (FundamentalGroup.map ι a₀))
      (fromPath (Path.Homotopic.Quotient.mk μ')) = Multiplicative.ofAdd 1 := by
    rw [← hψ, ← hιμ]
    rfl
  -- change of base point
  have : PathConnectedSpace (L.complementOf S) :=
    isPathConnected_iff_pathConnectedSpace.1 (T.isPathConnected_complementOf S)
  refine ⟨(ψ.comp (FundamentalGroup.map ι a₀)).comp
    (fundamentalGroupMulEquivOfPathConnected a a₀).toMonoidHom,
    (fundamentalGroupMulEquivOfPathConnected a a₀).symm
      (fromPath (Path.Homotopic.Quotient.mk μ')), ?_⟩
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
  exact hval

end Tube

namespace Link

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- **The group of two sublinks on the two sides of a plane is a free product.**  Let `S₁` and
`S₂` be non-empty sets of components of a link `L` of `ℝ³` such that some homeomorphism `h` of
`ℝ³` carries the components in `S₁` into the side `⟪v, x⟫ < c` of a plane and the components in
`S₂` into the other side `c < ⟪v, x⟫`.  Then the fundamental group of the complement of the
components in `S₁ ∪ S₂` is isomorphic to the free product of the fundamental groups of the
complement of the components in `S₁` and of the complement of the components in `S₂`, at any base
points. -/
theorem nonempty_mulEquiv_coprod_complementOf_union {S₁ S₂ : Finset (Fin n)} (hS₁ : S₁.Nonempty)
    (hS₂ : S₂.Nonempty) (h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3)) (c : ℝ) (h1 : ∀ i ∈ S₁, ∀ t, inner ℝ v (h (L i t)) < c)
    (h2 : ∀ i ∈ S₂, ∀ t, c < inner ℝ v (h (L i t))) (x : L.complementOf (S₁ ∪ S₂))
    (a : L.complementOf S₁) (b : L.complementOf S₂) :
    Nonempty (FundamentalGroup (L.complementOf (S₁ ∪ S₂)) x ≃*
      Monoid.Coprod (FundamentalGroup (L.complementOf S₁) a)
        (FundamentalGroup (L.complementOf S₂) b)) := by
  classical
  obtain ⟨T⟩ := Tube.nonempty L
  -- the normal vector of the plane is not zero
  have hv : v ≠ 0 := by
    obtain ⟨i, hi⟩ := hS₁
    obtain ⟨j, hj⟩ := hS₂
    rintro rfl
    have e1 := h1 i hi 0
    have e2 := h2 j hj 0
    rw [inner_zero_left] at e1 e2
    exact lt_asymm e1 e2
  -- the two sublinks and their images
  set C₁ : Set (EuclideanSpace ℝ (Fin 3)) := ⋃ i ∈ S₁, Set.range (L i) with hC₁
  set C₂ : Set (EuclideanSpace ℝ (Fin 3)) := ⋃ i ∈ S₂, Set.range (L i) with hC₂
  have hC₁c : IsCompact C₁ := S₁.isCompact_biUnion fun i _ => L.isCompact_range_component i
  have hC₂c : IsCompact C₂ := S₂.isCompact_biUnion fun i _ => L.isCompact_range_component i
  have hC₁ne : C₁.Nonempty := by
    obtain ⟨i, hi⟩ := hS₁
    exact ⟨L i 0, mem_biUnion hi (mem_range_self 0)⟩
  have hC₂ne : C₂.Nonempty := by
    obtain ⟨i, hi⟩ := hS₂
    exact ⟨L i 0, mem_biUnion hi (mem_range_self 0)⟩
  have hA1 : ∀ y ∈ h '' C₁, inner ℝ v y < c := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨i, hi, t, rfl⟩ := mem_iUnion₂.1 hy
    exact h1 i hi t
  have hB1 : ∀ y ∈ h '' C₂, c < inner ℝ v y := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨i, hi, t, rfl⟩ := mem_iUnion₂.1 hy
    exact h2 i hi t
  -- margins, by compactness
  have hcont : Continuous fun y : EuclideanSpace ℝ (Fin 3) => inner ℝ v y :=
    continuous_const.inner continuous_id
  obtain ⟨y₁, hy₁, hmax⟩ := (hC₁c.image h.continuous).exists_isMaxOn (hC₁ne.image h)
    hcont.continuousOn
  obtain ⟨y₂, hy₂, hmin⟩ := (hC₂c.image h.continuous).exists_isMinOn (hC₂ne.image h)
    hcont.continuousOn
  set ε : ℝ := min (c - inner ℝ v y₁) (inner ℝ v y₂ - c) with hε
  have hεpos : 0 < ε := lt_min (sub_pos.2 (hA1 y₁ hy₁)) (sub_pos.2 (hB1 y₂ hy₂))
  have hA : ∀ y ∈ h '' C₁, innerSL ℝ v y ≤ c - ε := by
    intro y hy
    rw [innerSL_apply_apply]
    have e1 : inner ℝ v y ≤ inner ℝ v y₁ := hmax hy
    have e2 : ε ≤ c - inner ℝ v y₁ := min_le_left _ _
    linarith
  have hB : ∀ y ∈ h '' C₂, c + ε ≤ innerSL ℝ v y := by
    intro y hy
    rw [innerSL_apply_apply]
    have e1 : inner ℝ v y₂ ≤ inner ℝ v y := hmin hy
    have e2 : ε ≤ inner ℝ v y₂ - c := min_le_right _ _
    linarith
  have hvv : (‖v‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hv)
  have he : innerSL ℝ v ((‖v‖ ^ 2)⁻¹ • v) = 1 := by
    rw [innerSL_apply_apply, inner_smul_right, real_inner_self_eq_norm_sq]
    exact inv_mul_cancel₀ hvv
  -- the complements of the sublinks are path-connected
  have hAc : IsPathConnected (h '' C₁)ᶜ := by
    rw [← image_compl_eq h.bijective]
    exact IsPathConnected.image (T.isPathConnected_complementOf S₁) h.continuous
  have hBc : IsPathConnected (h '' C₂)ᶜ := by
    rw [← image_compl_eq h.bijective]
    exact IsPathConnected.image (T.isPathConnected_complementOf S₂) h.continuous
  obtain ⟨-, hiso⟩ := SeparatedComplement.nonempty_mulEquiv_coprod he hεpos hA hB hAc hBc
  -- back to the link
  have hAB : h '' C₁ ∪ h '' C₂ = h '' ⋃ i ∈ S₁ ∪ S₂, Set.range (L i) := by
    rw [← image_union, Finset.set_biUnion_union]
  obtain ⟨E₀⟩ := hiso (complHomeomorph h hAB x) (complHomeomorph h rfl a)
    (complHomeomorph h rfl b)
  obtain ⟨E₁⟩ : Nonempty (FundamentalGroup (L.complementOf (S₁ ∪ S₂)) x ≃*
      FundamentalGroup ↥(h '' C₁ ∪ h '' C₂)ᶜ (complHomeomorph h hAB x)) :=
    nonempty_mulEquiv_apply_homeomorph (complHomeomorph h hAB) x
  obtain ⟨E₂⟩ : Nonempty (FundamentalGroup (L.complementOf S₁) a ≃*
      FundamentalGroup ↥(h '' C₁)ᶜ (complHomeomorph h rfl a)) :=
    nonempty_mulEquiv_apply_homeomorph (complHomeomorph h rfl) a
  obtain ⟨E₃⟩ : Nonempty (FundamentalGroup (L.complementOf S₂) b ≃*
      FundamentalGroup ↥(h '' C₂)ᶜ (complHomeomorph h rfl b)) :=
    nonempty_mulEquiv_apply_homeomorph (complHomeomorph h rfl) b
  exact ⟨(E₁.trans E₀).trans (MulEquiv.coprodCongr E₂.symm E₃.symm)⟩

/-- **The group of a split link is a free product.**  For a split link `L` of `ℝ³` there is a set
`S` of components, neither empty nor everything, such that the fundamental group of the
complement of `L` is isomorphic to the free product of the fundamental groups of the complement
of the components in `S` and of the complement of the other components, at any base points. -/
theorem IsSplitLink.exists_mulEquiv_coprod (hL : L.IsSplitLink) :
    ∃ S : Finset (Fin n), S.Nonempty ∧ Sᶜ.Nonempty ∧
      ∀ (x : L.complement) (a : L.complementOf S) (b : L.complementOf Sᶜ),
        Nonempty (FundamentalGroup L.complement x ≃*
          Monoid.Coprod (FundamentalGroup (L.complementOf S) a)
            (FundamentalGroup (L.complementOf Sᶜ) b)) := by
  classical
  obtain ⟨h, v, c, S₀, -, hS₀, hS₀', h1, h2⟩ := hL.exists_homeomorph_inner_lt
  set S : Finset (Fin n) := Finset.univ.filter (· ∈ S₀) with hSdef
  have hmem : ∀ i, i ∈ S ↔ i ∈ S₀ := fun i => by simp [hSdef]
  have hmem' : ∀ i, i ∈ Sᶜ ↔ i ∉ S₀ := fun i => by simp [hSdef]
  have hSne : S.Nonempty := by
    obtain ⟨i, hi⟩ := hS₀
    exact ⟨i, (hmem i).2 hi⟩
  have hSne' : Sᶜ.Nonempty := by
    obtain ⟨i, hi⟩ := hS₀'
    exact ⟨i, (hmem' i).2 hi⟩
  refine ⟨S, hSne, hSne', ?_⟩
  have hU : L.complementOf (S ∪ Sᶜ) = L.complement := by
    rw [Finset.union_compl, L.complementOf_univ]
  rw [← hU]
  exact fun x a b => nonempty_mulEquiv_coprod_complementOf_union hSne hSne' h v c
    (fun i hi t => h1 i ((hmem i).1 hi) t) (fun i hi t => h2 i ((hmem' i).1 hi) t) x a b

/-- **Homomorphisms from the group of a split link.**  For a split link `L` of `ℝ³` and a group
`H` there is a set `S` of components, neither empty nor everything, such that the number of
homomorphisms to `H` from the fundamental group of the complement of `L` is the product of the
numbers of homomorphisms to `H` from the fundamental groups of the complement of the components
in `S` and of the complement of the other components, at any base points. -/
theorem IsSplitLink.exists_card_monoidHom_eq_mul (hL : L.IsSplitLink) (H : Type*) [Group H] :
    ∃ S : Finset (Fin n), S.Nonempty ∧ Sᶜ.Nonempty ∧
      ∀ (x : L.complement) (a : L.complementOf S) (b : L.complementOf Sᶜ),
        Nat.card (FundamentalGroup L.complement x →* H) =
          Nat.card (FundamentalGroup (L.complementOf S) a →* H) *
            Nat.card (FundamentalGroup (L.complementOf Sᶜ) b →* H) := by
  obtain ⟨S, hS, hS', hiso⟩ := hL.exists_mulEquiv_coprod
  refine ⟨S, hS, hS', fun x a b => ?_⟩
  obtain ⟨E⟩ := hiso x a b
  rw [← Monoid.Coprod.card_monoidHom]
  exact Nat.card_congr (MulEquiv.monoidHomCongrLeftEquiv E)

/-- **A split link has a number of homomorphisms to the symmetric group on three letters that
is divisible by four.**  For a split link `L` of `ℝ³`, the number of homomorphisms from the
fundamental group of the complement of `L`, at any base point, to the symmetric group on three
letters is divisible by `4`: it is the product of the numbers for two non-empty sublinks, which
are even. -/
theorem IsSplitLink.four_dvd_card_monoidHom_perm_three (hL : L.IsSplitLink) (x : ↥(L.carrierᶜ)) :
    4 ∣ Nat.card (FundamentalGroup ↥(L.carrierᶜ) x →* Equiv.Perm (Fin 3)) := by
  obtain ⟨T⟩ := Tube.nonempty L
  obtain ⟨S, hS, hS', hcard⟩ := hL.exists_card_monoidHom_eq_mul (Equiv.Perm (Fin 3))
  have hpc : IsPathConnected (L.complementOf S : Set (EuclideanSpace ℝ (Fin 3))) :=
    T.isPathConnected_complementOf S
  have hpc' : IsPathConnected (L.complementOf Sᶜ : Set (EuclideanSpace ℝ (Fin 3))) :=
    T.isPathConnected_complementOf Sᶜ
  obtain ⟨a, ha⟩ := hpc.nonempty
  obtain ⟨b, hb⟩ := hpc'.nonempty
  have h := hcard x ⟨a, ha⟩ ⟨b, hb⟩
  obtain ⟨χ₁, g₁, hg₁⟩ := T.exists_monoidHom_complementOf_eq_ofAdd_one hS ⟨a, ha⟩
  obtain ⟨χ₂, g₂, hg₂⟩ := T.exists_monoidHom_complementOf_eq_ofAdd_one hS' ⟨b, hb⟩
  obtain ⟨m₁, hm₁⟩ := even_card_monoidHom_perm_three χ₁ hg₁
  obtain ⟨m₂, hm₂⟩ := even_card_monoidHom_perm_three χ₂ hg₂
  refine ⟨m₁ * m₂, ?_⟩
  have h' : Nat.card (FundamentalGroup ↥(L.carrierᶜ) x →* Equiv.Perm (Fin 3)) =
      (m₁ + m₁) * (m₂ + m₂) := by
    rw [← hm₁, ← hm₂]
    exact h
  rw [h']
  ring

/-- **A criterion for a link to be non-split.**  A link of `ℝ³` for which the number of
homomorphisms from the fundamental group of the complement, at some base point, to the symmetric
group on three letters is not divisible by `4` is not split. -/
theorem not_isSplitLink_of_not_four_dvd_card_monoidHom_perm_three (x : ↥(L.carrierᶜ))
    (h : ¬ 4 ∣ Nat.card (FundamentalGroup ↥(L.carrierᶜ) x →* Equiv.Perm (Fin 3))) :
    ¬ L.IsSplitLink :=
  fun hL => h (hL.four_dvd_card_monoidHom_perm_three x)

end Link

end Knot
