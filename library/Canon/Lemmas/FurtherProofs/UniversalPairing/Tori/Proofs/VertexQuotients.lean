/-
Finite quotients of retracts of hyperbolic groups in which tori are not conjugate.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.CirclePattern.Proofs.Automorphisms
import Canon.Lemmas.FurtherProofs.UniversalPairing.Tori.Proofs.LatticeQuotients
import Mathlib.GroupTheory.Schreier

/-!
# Finite quotients of retracts of hyperbolic groups

Let `U` be a retract of the group of a complete oriented hyperbolic 3-manifold of finite volume, `V`
a normal subgroup of finite index, and `x` an element of `V` in a free abelian subgroup of rank two.
At almost all primes `p` there are finite quotients of `U`, whose kernels lie in `V` and contain the
`p`-th powers of the elements of `V` in free abelian subgroups of rank two, in which `x` is
conjugate under `V` only to those of these elements that commute with `x` after conjugation by an
element of `V`.

## Main results

* `UniversalPairing.exists_normal_not_conj`
-/

open Hyperbolic Hyperbolic.CompleteStructure

namespace UniversalPairing

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

/-- Parabolic elements of different cusps of a subgroup of finite index. -/
theorem exists_quotient_not_conj_subgroup [Group.FG S.Γ] (hΓ : S.Γ ≤ orientationPreserving)
    (hvol : S.volume < ⊤) (L : Subgroup S.Γ) [L.FiniteIndex] {x x' : L} (hx : Commute x x')
    (hx' : ∀ m n : ℤ, x ^ m * x' ^ n = 1 → m = 0 ∧ n = 0) :
    ∃ N : ℕ, ∀ p : ℕ, p.Prime → N ≤ p → ∃ K : Subgroup L, K.Normal ∧ K.FiniteIndex ∧
      ∀ y y' : L, Commute y y' → (∀ m n : ℤ, y ^ m * y' ^ n = 1 → m = 0 ∧ n = 0) →
        y ^ p ∈ K ∧ ((∀ γ, ¬ Commute (γ * y * γ⁻¹) x) → ∀ γ, γ * y * γ⁻¹ * x⁻¹ ∉ K) := by
  have hle : L.map S.Γ.subtype ≤ S.Γ := Subgroup.map_subtype_le _
  have : (L.map S.Γ.subtype).IsFiniteRelIndex S.Γ := by
    rw [Subgroup.isFiniteRelIndex_iff_finiteIndex, Subgroup.subgroupOf,
      Subgroup.comap_map_eq_self_of_injective S.Γ.subtype_injective]
    infer_instance
  let T := S.restrict hle
  let e : L ≃* T.Γ := L.equivMapOfInjective _ S.Γ.subtype_injective
  have : Group.FG T.Γ := Group.fg_of_surjective (f := e.toMonoidHom) e.surjective
  have hind : ∀ {z z' : L}, (∀ m n : ℤ, z ^ m * z' ^ n = 1 → m = 0 ∧ n = 0) →
      ∀ m n : ℤ, e z ^ m * e z' ^ n = 1 → m = 0 ∧ n = 0 := fun h m n hmn =>
    h m n (e.injective (by rw [map_mul, map_zpow, map_zpow, hmn, map_one]))
  obtain ⟨N, hN⟩ := exists_quotient_not_conj_of_commute (S := T) (hle.trans hΓ)
    (Canon.CirclePattern.volume_restrict_ne_top S hvol.ne hle).lt_top (hx.map e) (hind hx')
  refine ⟨N, fun p hp hNp => ?_⟩
  obtain ⟨K, hK, hK', hu⟩ := hN p hp hNp
  refine ⟨K.comap e.toMonoidHom, inferInstance,
    ⟨(Subgroup.index_comap_of_surjective K e.surjective).trans_ne hK'.index_ne_zero⟩,
    fun y y' hy hy' => ?_⟩
  obtain ⟨h1, h2⟩ := hu _ _ (hy.map e) (hind hy')
  refine ⟨by simpa using h1, fun hxy γ hγ => h2 (fun γ h => hxy (e.symm γ) ?_) (e γ)
    (by simpa using hγ)⟩
  exact (commute_map_iff e.injective).1 (by simpa using h)

variable {U : Type*} [Group U]

/-- **Elements of different tori of a retract of a hyperbolic group are not conjugate in finite
quotients**, even by the elements of a subgroup of finite index. -/
theorem exists_normal_not_conj [Group.FG S.Γ] (hΓ : S.Γ ≤ orientationPreserving)
    (hvol : S.volume < ⊤) {i : U →* S.Γ} {r : S.Γ →* U} (hr : ∀ u, r (i u) = u) (V : Subgroup U)
    [V.Normal] [V.FiniteIndex] {x x' : U} (hxV : x ∈ V) (hx : Commute x x')
    (hx' : ∀ m n : ℤ, x ^ m * x' ^ n = 1 → m = 0 ∧ n = 0) :
    ∃ N : ℕ, ∀ p : ℕ, p.Prime → N ≤ p → ∃ K : Subgroup U, K.Normal ∧ K.FiniteIndex ∧ K ≤ V ∧
      ∀ y ∈ V, ∀ y', Commute y y' → (∀ m n : ℤ, y ^ m * y' ^ n = 1 → m = 0 ∧ n = 0) →
        y ^ p ∈ K ∧ ((∀ v ∈ V, ¬ Commute (v * y * v⁻¹) x) → ∀ v ∈ V, v * y * v⁻¹ * x⁻¹ ∉ K) := by
  have hi : Function.Injective i := Function.LeftInverse.injective (g := r) hr
  let L : Subgroup S.Γ := V.comap r
  have : L.FiniteIndex := ⟨by
    rw [Subgroup.index_comap_of_surjective V (Function.RightInverse.surjective (g := i) hr)]
    exact Subgroup.FiniteIndex.index_ne_zero⟩
  let j : V →* L := (i.comp V.subtype).codRestrict L fun v => by
    rw [Subgroup.mem_comap, MonoidHom.comp_apply, hr]
    exact v.2
  have hj : Function.Injective j := fun v w h => Subtype.ext (hi (congrArg Subtype.val h))
  -- a second element of the torus in the subgroup
  have hpow : ∀ {z z' : U} (hz : z ∈ V), Commute z z' →
      (∀ m n : ℤ, z ^ m * z' ^ n = 1 → m = 0 ∧ n = 0) → ∃ w : V, Commute (⟨z, hz⟩ : V) w ∧
        ∀ m n : ℤ, (⟨z, hz⟩ : V) ^ m * w ^ n = 1 → m = 0 ∧ n = 0 := fun {z z'} hz h hind => by
    obtain ⟨k, hk, -, hkV⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
      (Subgroup.FiniteIndex.index_ne_zero (H := V)) z'
    refine ⟨⟨z' ^ k, hkV⟩, Subtype.ext (h.pow_right k).eq, fun m n hmn => ?_⟩
    obtain ⟨h1, h2⟩ := hind m (k * n) (by
      rw [zpow_mul, zpow_natCast]
      exact congrArg Subtype.val hmn)
    exact ⟨h1, (mul_eq_zero.1 h2).resolve_left (by exact_mod_cast hk.ne')⟩
  have hind : ∀ {z z' : V}, (∀ m n : ℤ, z ^ m * z' ^ n = 1 → m = 0 ∧ n = 0) →
      ∀ m n : ℤ, j z ^ m * j z' ^ n = 1 → m = 0 ∧ n = 0 := fun h m n hmn =>
    h m n (hj (by rw [map_mul, map_zpow, map_zpow, hmn, map_one]))
  obtain ⟨w, hw, hw'⟩ := hpow hxV hx hx'
  obtain ⟨N, hN⟩ := exists_quotient_not_conj_subgroup hΓ hvol L (hw.map j) (hind hw')
  refine ⟨N, fun p hp hNp => ?_⟩
  obtain ⟨K, hK, hK', hu⟩ := hN p hp hNp
  let K₁ : Subgroup U := (K.comap j).map V.subtype
  have hK₁ : K₁.FiniteIndex := ⟨by
    have : K.IsFiniteRelIndex j.range := Subgroup.isFiniteRelIndex_of_finiteIndex
    rw [Subgroup.index_map_subtype, Subgroup.index_comap]
    exact mul_ne_zero Subgroup.relIndex_ne_zero Subgroup.FiniteIndex.index_ne_zero⟩
  refine ⟨K₁.normalCore, inferInstance, inferInstance,
    K₁.normalCore_le.trans (Subgroup.map_subtype_le _), fun y hy y' hyy' hy' =>
      ⟨fun g => ?_, fun hxy v hv h => ?_⟩⟩
  · have hgV : g * y * g⁻¹ ∈ V := (inferInstance : V.Normal).conj_mem y hy g
    have h1 : Commute (g * y * g⁻¹) (g * y' * g⁻¹) := hyy'.map (MulAut.conj g)
    obtain ⟨t, ht, ht'⟩ := hpow hgV h1 fun m n hmn => hy' m n (by
      rw [conj_zpow, conj_zpow] at hmn
      refine (MulAut.conj g).injective ?_
      rw [map_one, ← hmn]
      simp)
    refine ⟨⟨g * y * g⁻¹, hgV⟩ ^ p, ?_, ?_⟩
    · change j _ ∈ K
      rw [map_pow]
      exact (hu _ _ (ht.map j) (hind ht')).1
    · simp [conj_pow]
  · obtain ⟨t, ht, ht'⟩ := hpow hy hyy' hy'
    obtain ⟨a, ha, hav⟩ := K₁.normalCore_le h
    refine (hu _ _ (ht.map j) (hind ht')).2 (fun γ h => hxy (r γ) γ.2 ?_) (j ⟨v, hv⟩) ?_
    · have h' := (h.map L.subtype).map r
      simp only [Subgroup.subtype_apply, map_mul, map_inv] at h'
      convert h' <;> exact (hr _).symm
    · have h1 : a = ⟨v, hv⟩ * ⟨y, hy⟩ * ⟨v, hv⟩⁻¹ * ⟨x, hxV⟩⁻¹ := Subtype.ext hav
      rw [← map_mul, ← map_inv, ← map_mul, ← map_inv, ← map_mul, ← h1]
      exact ha

end UniversalPairing
