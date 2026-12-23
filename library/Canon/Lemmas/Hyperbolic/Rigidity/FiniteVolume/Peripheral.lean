/-
An isomorphism of lattices of the upper half-space matches their cusps.
-/
import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.Elementary
import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.Margulis
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-!
# The peripheral subgroups are determined by the group

Two nontrivial elements of a lattice fix the same boundary points exactly when nontrivial powers of
them commute with a common nontrivial element, which is a property of the abstract group. The
stabilisers of the cusps are the classes of this relation that are not cyclic, so an isomorphism of
lattices carries them to conjugates of each other.

## Main results

* `Hyperbolic.HalfSpaceModel.exists_commute_pow_of_fixedBoundary_eq`: the algebraic form of having
  the same fixed boundary points.
* `Hyperbolic.HalfSpaceModel.exists_peripheral_equiv`: the bijection of the cusps.
-/

open OnePoint Real

noncomputable section

namespace Hyperbolic.HalfSpaceModel

variable {n : ℕ} {Γ Γ' : Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)}

/-- Elements with the same fixed boundary points have powers commuting with a common nontrivial
element. -/
theorem exists_commute_pow_of_fixedBoundary_eq
    (hfree : ∀ g ∈ Γ, ∀ x, g x = x → g = 1)
    (hfin : ∀ (x : HalfSpaceModel n) (R : ℝ), {g | g ∈ Γ ∧ dist (g x) x ≤ R}.Finite)
    {g h : HalfSpaceModel n ≃ᵢ HalfSpaceModel n} (hg : g ∈ Γ) (hh : h ∈ Γ) (hg1 : g ≠ 1)
    (hh1 : h ≠ 1) (heq : fixedBoundary g = fixedBoundary h) :
    ∃ (i j : ℕ) (z : HalfSpaceModel n ≃ᵢ HalfSpaceModel n), i ≠ 0 ∧ j ≠ 0 ∧ z ∈ Γ ∧ z ≠ 1 ∧
      Commute (g ^ i) z ∧ Commute (h ^ j) z := by
  rcases fixedBoundary_subsingleton_or_pair hfree hfin hg hg1 with hs | ⟨ξ, η, hne, he⟩
  swap
  · obtain ⟨p, -, hp⟩ := exists_forall_mem_zpowers hfree hfin hne
    obtain ⟨k, rfl⟩ := hp g hg (he ▸ Set.mem_insert _ _) (he ▸ Set.mem_insert_of_mem _ rfl)
    obtain ⟨l, rfl⟩ := hp h hh (heq ▸ he ▸ Set.mem_insert _ _)
      (heq ▸ he ▸ Set.mem_insert_of_mem _ rfl)
    exact ⟨1, 1, _, one_ne_zero, one_ne_zero, hg, hg1, by simp,
      by simp [Commute.zpow_zpow_self p l k]⟩
  obtain ⟨ξ, hξ⟩ := fixedBoundary_nonempty hfree hfin hg hg1
  obtain ⟨a, rfl⟩ := exists_cuspPoint_eq ξ
  have hnf : ∀ k ∈ Γ, k ≠ 1 → fixedBoundary k = fixedBoundary g →
      ∃ (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
        (v : EuclideanSpace ℝ (Fin n)), ∀ x, a (k x) = similarity 1 one_pos L v (a x) := by
    intro k hk hk1 hke
    rcases exists_normal_form hfree (g := k) (a := a) ⟨hk, hke ▸ hξ⟩ hk1 with
      ⟨hL, -⟩ | ⟨a', s, hsp, L, -, ha', -, h1⟩
    · exact hL
    · rw [hke.symm, h1] at hs
      have h3 := congrArg (boundaryMap a') (hs (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl))
      rw [← ha', boundaryMap_cuspPoint] at h3
      exact absurd (h3.trans (boundaryMap_symm_apply a'.symm _)) (OnePoint.infty_ne_coe _)
  obtain ⟨L, v, hT⟩ := hnf g hg hg1 rfl
  obtain ⟨M, w, hU⟩ := hnf h hh hh1 heq.symm
  obtain ⟨ε, hε, hM⟩ := exists_margulis n
  have hδ : 0 < cosh ε - 1 := sub_pos.2 (one_lt_cosh.2 hε.ne')
  set t := 1 + (‖v‖ ^ 2 + ‖w‖ ^ 2) / (cosh ε - 1) with ht'
  have h1t : 1 ≤ t := le_add_of_nonneg_right (by positivity)
  have ht : 0 < t := one_pos.trans_le h1t
  set x := a.symm (mk' 0 t ht) with hx
  obtain ⟨N, hN, hidx, hnil⟩ := hM Γ hfin x
  have hshort : ∀ (k : HalfSpaceModel n ≃ᵢ HalfSpaceModel n)
      (K : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
      (u : EuclideanSpace ℝ (Fin n)), (∀ y, a (k y) = similarity 1 one_pos K u (a y)) →
      ‖u‖ ^ 2 ≤ ‖v‖ ^ 2 + ‖w‖ ^ 2 → dist (k x) x ≤ ε := by
    intro k K u hk hu
    rw [← abs_of_nonneg hε.le, ← abs_of_nonneg (dist_nonneg : 0 ≤ dist (k x) x), ← cosh_le_cosh,
      ← a.isometry.dist_eq, hk, hx, IsometryEquiv.apply_symm_apply, cosh_dist_horiz]
    simp only [horiz_similarity, height_similarity, horiz_mk', height_mk', map_zero, smul_zero,
      zero_add, sub_zero, one_mul, sub_self]
    have h2 : ‖v‖ ^ 2 + ‖w‖ ^ 2 = (t - 1) * (cosh ε - 1) := by
      rw [ht', add_sub_cancel_left, div_mul_cancel₀ _ hδ.ne']
    rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (show t - 1 ≤ 2 * t * t by nlinarith) hδ.le]
  have hHΓ : Subgroup.closure {g | g ∈ Γ ∧ dist (g x) x ≤ ε} ≤ Γ :=
    (Subgroup.closure_le Γ).2 fun k hk => hk.1
  have hgH : g ∈ Subgroup.closure {g | g ∈ Γ ∧ dist (g x) x ≤ ε} :=
    Subgroup.subset_closure ⟨hg, hshort g L v hT (le_add_of_nonneg_right (sq_nonneg _))⟩
  have hhH : h ∈ Subgroup.closure {g | g ∈ Γ ∧ dist (g x) x ≤ ε} :=
    Subgroup.subset_closure ⟨hh, hshort h M w hU (le_add_of_nonneg_left (sq_nonneg _))⟩
  obtain ⟨i, hi, -, hgi⟩ :=
    Subgroup.exists_pow_mem_of_index_ne_zero hidx.index_ne_zero ⟨g, hgH⟩
  obtain ⟨j, hj, -, hhj⟩ :=
    Subgroup.exists_pow_mem_of_index_ne_zero hidx.index_ne_zero ⟨h, hhH⟩
  rw [Subgroup.mem_subgroupOf, Subgroup.coe_pow] at hgi hhj
  have : Nontrivial N :=
    ⟨⟨⟨_, hgi⟩, 1, fun h0 => pow_ne_one hfree hg hg1 hi.ne' (congrArg Subtype.val h0)⟩⟩
  obtain ⟨⟨z, hz⟩, hz1⟩ := Subgroup.ne_bot_iff_exists_ne_one.1
    (Group.IsNilpotent.center_ne_bot (G := N))
  exact ⟨i, j, z.1, hi.ne', hj.ne', hHΓ (hN z.2),
    fun h0 => hz1 (Subtype.ext (Subtype.ext h0)),
    congrArg Subtype.val (Subgroup.mem_center_iff.1 hz ⟨_, hgi⟩),
    congrArg Subtype.val (Subgroup.mem_center_iff.1 hz ⟨_, hhj⟩)⟩

variable {G : Type*} [Group G] {r r' : G →* (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)}

/-- Having the same fixed boundary points is preserved by an isomorphism of lattices. -/
theorem fixedBoundary_eq_of_isomorphism (hr : Function.Injective r) (hr' : Function.Injective r')
    (hrΓ : r.range = Γ) (hrΓ' : r'.range = Γ') (hΓ : IsTorsionFreeLattice Γ)
    (hΓ' : IsTorsionFreeLattice Γ') {g h : G} (hg : g ≠ 1) (hh : h ≠ 1)
    (heq : fixedBoundary (r g) = fixedBoundary (r h)) :
    fixedBoundary (r' g) = fixedBoundary (r' h) := by
  have hmem : ∀ k, r k ∈ Γ := fun k => hrΓ ▸ ⟨k, rfl⟩
  have hmem' : ∀ k, r' k ∈ Γ' := fun k => hrΓ' ▸ ⟨k, rfl⟩
  have hne : ∀ k : G, k ≠ 1 → r' k ≠ 1 := fun k hk h0 => hk (hr' (h0.trans (map_one r').symm))
  obtain ⟨i, j, z, hi, hj, hz, hz1, h1, h2⟩ := exists_commute_pow_of_fixedBoundary_eq hΓ.free
    hΓ.finite_le (hmem g) (hmem h) (fun h0 => hg (hr (h0.trans (map_one r).symm)))
    (fun h0 => hh (hr (h0.trans (map_one r).symm))) heq
  obtain ⟨z, rfl⟩ : ∃ z₀, r z₀ = z := by rwa [← MonoidHom.mem_range, hrΓ]
  have hz0 : z ≠ 1 := fun h0 => hz1 (by rw [h0, map_one])
  have key : ∀ (k : G) (m : ℕ), k ≠ 1 → m ≠ 0 → Commute (r k ^ m) (r z) →
      fixedBoundary (r' k) = fixedBoundary (r' z) := by
    intro k m hk hm hc
    rw [← fixedBoundary_pow_eq hΓ'.free hΓ'.finite_le (hmem' k) (hne k hk) hm]
    refine fixedBoundary_eq_of_commute hΓ'.free hΓ'.finite_le (Γ'.pow_mem (hmem' k) m) (hmem' z)
      (pow_ne_one hΓ'.free (hmem' k) (hne k hk) hm) (hne z hz0) ?_
    have hc' : Commute (k ^ m) z := hr (by simpa using hc.eq)
    simpa using hc'.map r'
  rw [key g i hg hi h1, key h j hh hj h2]

variable {k k' : ℕ} {a : Fin k → (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)}
  {a' : Fin k' → (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)} {p0 p0' : HalfSpaceModel n} {R R' : ℝ}

/-- An isomorphism of lattices carries the stabiliser of each cusp to a conjugate of the
stabiliser of a cusp. -/
theorem exists_cuspStab_eq_conj (hn : 2 ≤ n) (hr : Function.Injective r)
    (hr' : Function.Injective r') (hrΓ : r.range = Γ) (hrΓ' : r'.range = Γ')
    (hΓ : IsTorsionFreeLattice Γ) (hΓ' : IsTorsionFreeLattice Γ')
    (hc : IsCuspSystem Γ a p0 R) (hc' : IsCuspSystem Γ' a' p0' R') (i : Fin k) :
    ∃ (j : Fin k') (u : G), ∀ g,
      r g ∈ cuspStab Γ (a i) ↔ r' (u⁻¹ * g * u) ∈ cuspStab Γ' (a' j) := by
  have hne : ∀ g : G, g ≠ 1 → r g ≠ 1 := fun g hg h0 => hg (hr (h0.trans (map_one r).symm))
  have hne' : ∀ g : G, g ≠ 1 → r' g ≠ 1 := fun g hg h0 => hg (hr' (h0.trans (map_one r').symm))
  obtain ⟨γ, hγ, hγ1⟩ := hc.exists_ne_one hn i
  obtain ⟨g₀, rfl⟩ : ∃ g₀, r g₀ = γ := by
    rw [← MonoidHom.mem_range, hrΓ]
    exact hγ.1
  have hg₀ : g₀ ≠ 1 := fun h0 => hγ1 (by rw [h0, map_one])
  have hmem' : ∀ g, r' g ∈ Γ' := fun g => hrΓ' ▸ ⟨g, rfl⟩
  have hclass : ∀ g, g ≠ 1 →
      (r g ∈ cuspStab Γ (a i) ↔ fixedBoundary (r' g) = fixedBoundary (r' g₀)) := by
    intro g hg
    refine ⟨fun hgi => fixedBoundary_eq_of_isomorphism hr hr' hrΓ hrΓ' hΓ hΓ' hg hg₀ ?_,
      fun he => ⟨hrΓ ▸ ⟨g, rfl⟩, ?_⟩⟩
    · rw [hc.fixedBoundary_eq_singleton hΓ hgi (hne g hg),
        hc.fixedBoundary_eq_singleton hΓ hγ hγ1]
    · rw [fixedBoundary_eq_of_isomorphism hr' hr hrΓ' hrΓ hΓ' hΓ hg hg₀ he,
        hc.fixedBoundary_eq_singleton hΓ hγ hγ1]
      rfl
  have hsub : (fixedBoundary (r' g₀)).Subsingleton := by
    rcases fixedBoundary_subsingleton_or_pair hΓ'.free hΓ'.finite_le (hmem' g₀) (hne' g₀ hg₀) with
      hs | ⟨ξ, η, hξη, he⟩
    · exact hs
    obtain ⟨p, hp, hpow⟩ := exists_forall_mem_zpowers hΓ'.free hΓ'.finite_le hξη
    exfalso
    have hle : ∀ g, r g ∈ cuspStab Γ (a i) → r' g ∈ Subgroup.zpowers p := fun g hgi => by
      rcases eq_or_ne g 1 with rfl | hg
      · simp
      refine hpow _ (hmem' g) ?_ ?_ <;> rw [(hclass g hg).1 hgi, he]
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ rfl
    set H := (cuspStab Γ (a i)).comap r
    have : IsCyclic H := isCyclic_of_injective
      ((r'.comp H.subtype).codRestrict (Subgroup.zpowers p) fun g => hle g.1 g.2)
      fun g g' he' => Subtype.ext (hr' (congrArg Subtype.val he'))
    obtain ⟨⟨q, hq⟩, hgen⟩ := IsCyclic.exists_generator (α := H)
    obtain ⟨δ, hδ, hδq⟩ := hc.exists_notMem_zpowers hn (g := r q) hq
    obtain ⟨d, rfl⟩ : ∃ d, r d = δ := by
      rw [← MonoidHom.mem_range, hrΓ]
      exact hδ.1
    obtain ⟨m, hm⟩ := hgen ⟨d, hδ⟩
    exact hδq ⟨m, (map_zpow r q m).symm.trans (congrArg r (congrArg Subtype.val hm))⟩
  obtain ⟨j, η, hη, hfix⟩ := hc'.exists_cusp _ (hmem' g₀) (hne' g₀ hg₀) hsub
  obtain ⟨u, rfl⟩ : ∃ u, r' u = η := by rwa [← MonoidHom.mem_range, hrΓ']
  refine ⟨j, u, fun g => ?_⟩
  rcases eq_or_ne g 1 with rfl | hg
  · simp [(cuspStab Γ (a i)).one_mem, (cuspStab Γ' (a' j)).one_mem]
  have hiff : r' (u⁻¹ * g * u) ∈ cuspStab Γ' (a' j) ↔
      boundaryMap (r' u) (cuspPoint (a' j)) ∈ fixedBoundary (r' g) := by
    rw [mem_cuspStab, and_iff_right (hmem' _), mem_fixedBoundary, map_mul, map_mul,
      boundaryMap_mul, boundaryMap_mul, ← (boundaryMap_bijective (r' u)).injective.eq_iff,
      ← boundaryMap_mul (r' u), ← map_mul, mul_inv_cancel, map_one, boundaryMap_one]
  rw [hiff, hclass g hg]
  exact ⟨fun he => he ▸ hfix, fun hm => fixedBoundary_eq_of_mem hΓ'.free hΓ'.finite_le (hmem' g)
    (hmem' g₀) (hne' g hg) (hne' g₀ hg₀) hm hfix⟩

/-- Conjugate stabilisers belong to the same cusp. -/
theorem eq_of_cuspStab_conj (hn : 2 ≤ n) (hrΓ : r.range = Γ) (hΓ : IsTorsionFreeLattice Γ)
    (hc : IsCuspSystem Γ a p0 R) {i l : Fin k} {u : G}
    (h : ∀ g, r g ∈ cuspStab Γ (a i) → r (u⁻¹ * g * u) ∈ cuspStab Γ (a l)) : i = l := by
  obtain ⟨γ, hγ, hγ1⟩ := hc.exists_ne_one hn i
  obtain ⟨g, rfl⟩ : ∃ g, r g = γ := by
    rw [← MonoidHom.mem_range, hrΓ]
    exact hγ.1
  have hfix := congrArg (boundaryMap (r u)) (mem_cuspStab.1 (h g hγ)).2
  rw [← boundaryMap_mul, ← map_mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, map_mul,
    boundaryMap_mul, ← mem_fixedBoundary, hc.fixedBoundary_eq_singleton hΓ hγ hγ1] at hfix
  exact (hc.eq_of_boundaryMap_cuspPoint (hrΓ ▸ ⟨u, rfl⟩) hfix).symm

/-- An isomorphism of lattices matches their cusps: there is a bijection of the cusps such that
the isomorphism carries the stabiliser of each to a conjugate of the stabiliser of its image. -/
theorem exists_peripheral_equiv (hn : 2 ≤ n) (hr : Function.Injective r)
    (hr' : Function.Injective r') (hrΓ : r.range = Γ) (hrΓ' : r'.range = Γ')
    (hΓ : IsTorsionFreeLattice Γ) (hΓ' : IsTorsionFreeLattice Γ')
    (hc : IsCuspSystem Γ a p0 R) (hc' : IsCuspSystem Γ' a' p0' R') :
    ∃ (e : Fin k ≃ Fin k') (h : Fin k → G), ∀ i g,
      r g ∈ cuspStab Γ (a i) ↔ r' ((h i)⁻¹ * g * h i) ∈ cuspStab Γ' (a' (e i)) := by
  choose f u hu using exists_cuspStab_eq_conj hn hr hr' hrΓ hrΓ' hΓ hΓ' hc hc'
  choose f' u' hu' using exists_cuspStab_eq_conj hn hr' hr hrΓ' hrΓ hΓ' hΓ hc' hc
  have hleft : ∀ i, f' (f i) = i := fun i =>
    (eq_of_cuspStab_conj hn hrΓ hΓ hc (u := u i * u' (f i)) fun g hg => by
      have h2 := (hu' (f i) _).1 ((hu i g).1 hg)
      simpa [mul_inv_rev, mul_assoc] using h2).symm
  have hright : ∀ j, f (f' j) = j := fun j =>
    (eq_of_cuspStab_conj hn hrΓ' hΓ' hc' (u := u' j * u (f' j)) fun g hg => by
      have h2 := (hu (f' j) _).1 ((hu' j g).1 hg)
      simpa [mul_inv_rev, mul_assoc] using h2).symm
  exact ⟨⟨f, f', hleft, hright⟩, u, hu⟩

end Hyperbolic.HalfSpaceModel
