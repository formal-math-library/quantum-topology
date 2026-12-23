/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.Continuity
import Canon.Lemmas.KTheory.Banach.Extension
import Canon.Lemmas.FurtherNotions.CrossedProduct.Universal

/-!
# The theorem of Green and Julg for a compact group

Let a compact group `G` act on a `C^*`-algebra `A`.  The `K_0` of the crossed product is the
equivariant `K_0` of `A`: both are limits of the `K_0` of the algebras of fixed matrices.

## Main definitions

* `FurtherNotions.CrossedProduct.trivialAction`: the action of the trivial group, whose `K_0` is that of
  the algebra.

## Main results

* `FurtherNotions.CrossedProduct.IsCrossedProduct.exists_addEquiv`: the theorem of Green and Julg.
-/

open KTheory KTheory.AlgAction Matrix

noncomputable section

namespace FurtherNotions.CrossedProduct

/-! ### Two limits of one system of groups -/

section Limits

variable {ι : Type*} [Preorder ι] {K : ι → Type*} [∀ i, AddCommGroup (K i)] {L M : Type*}
  [AddCommGroup L] [AddCommGroup M] {t : ∀ {i j}, i ≤ j → K i →+ K j} {s : ∀ i, K i →+ L}
  {r : ∀ i, K i →+ M}

/-- A map to a group is determined by a limit of the system: elements with the same image in the
limit have the same image. -/
theorem eq_of_limit_eq (hι : ∀ i j : ι, ∃ k, i ≤ k ∧ j ≤ k)
    (hs : ∀ {i j} (h : i ≤ j) x, s j (t h x) = s i x)
    (hr : ∀ {i j} (h : i ≤ j) x, r j (t h x) = r i x)
    (hs₀ : ∀ i x, s i x = 0 → ∃ j, ∃ h : i ≤ j, t h x = 0) {i j : ι} {x : K i} {y : K j}
    (h : s i x = s j y) : r i x = r j y := by
  obtain ⟨k, hi, hj⟩ := hι i j
  obtain ⟨l, hk, hl⟩ := hs₀ k (t hi x - t hj y) (by rw [map_sub, hs, hs, h, sub_self])
  have := hr hk (t hi x - t hj y)
  rwa [hl, map_zero, map_sub, hr, hr, eq_comm, sub_eq_zero] at this

/-- **Two limits of a directed system of groups are isomorphic.** -/
theorem exists_addEquiv_of_limits (hι : ∀ i j : ι, ∃ k, i ≤ k ∧ j ≤ k)
    (hs : ∀ {i j} (h : i ≤ j) x, s j (t h x) = s i x)
    (hr : ∀ {i j} (h : i ≤ j) x, r j (t h x) = r i x)
    (hs₀ : ∀ i x, s i x = 0 → ∃ j, ∃ h : i ≤ j, t h x = 0)
    (hr₀ : ∀ i x, r i x = 0 → ∃ j, ∃ h : i ≤ j, t h x = 0)
    (hs₁ : ∀ y, ∃ i x, s i x = y) (hr₁ : ∀ y, ∃ i x, r i x = y) :
    ∃ φ : L ≃+ M, ∀ i x, φ (s i x) = r i x := by
  choose i x hx using hs₁
  have key : ∀ j y, r (i (s j y)) (x (s j y)) = r j y := fun j y =>
    eq_of_limit_eq hι hs hr hs₀ (hx _)
  let φ : L →+ M := AddMonoidHom.mk' (fun y => r (i y) (x y)) fun y z => by
    obtain ⟨k, hy, hz⟩ := hι (i y) (i z)
    have h := key k (t hy (x y) + t hz (x z))
    rwa [map_add, map_add, hs, hs, hx, hx, hr, hr] at h
  refine ⟨AddEquiv.ofBijective φ ⟨(injective_iff_map_eq_zero φ).2 fun y hy => ?_, fun z => ?_⟩, key⟩
  · obtain ⟨j, h, hj⟩ := hr₀ _ _ hy
    rw [← hx y, ← hs h, hj, map_zero]
  · obtain ⟨j, y, rfl⟩ := hr₁ z
    exact ⟨s j y, key j y⟩

end Limits

/-! ### The trivial group -/

/-- The action of the trivial group on an algebra.  Its equivariant `K_0` is the `K_0` of the
algebra. -/
def trivialAction (D : Type*) [NonUnitalNormedRing D] [NormedSpace ℂ D] : AlgAction Unit D where
  toFun _ := NonUnitalAlgHom.id ℂ D
  map_one _ := rfl
  map_mul _ _ _ := rfl
  continuous := continuous_snd

/-- Every map of algebras respects the actions of the trivial group. -/
theorem isEquivariant_trivialAction {D D' : Type*} [NonUnitalNormedRing D] [NormedSpace ℂ D]
    [NonUnitalNormedRing D'] [NormedSpace ℂ D'] (f : D →ₙₐ[ℂ] D') :
    (trivialAction D).IsEquivariant (trivialAction D') f := fun _ _ => rfl

/-! ### Invariant spaces that are not zero -/

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

section Nonzero

variable {V V' : InvariantSpace G}

/-- An invariant space that contains one that is not zero is not zero. -/
theorem nonempty_of_le (h : V ≤ V') (hV : Nonempty (Fin V.dim)) : Nonempty (Fin V'.dim) := by
  obtain ⟨i⟩ := hV
  by_contra hV'
  rw [not_nonempty_iff] at hV'
  have h := congrFun (congrFun (InvariantSpace.conjTranspose_inclusion_mul h) i) i
  rw [Matrix.mul_apply, Fintype.sum_empty, Matrix.one_apply_eq] at h
  exact zero_ne_one h

variable (G) in
/-- The invariant spaces that are not zero. -/
abbrev NonzeroSpace : Type _ := {V : InvariantSpace G // Nonempty (Fin V.dim)}

/-- The entries of a continuous representation lie in an invariant space that is not zero and
contains a given one. -/
theorem exists_nonzeroSpace {μ : Type*} [Fintype μ] [DecidableEq μ] {θ : G →* Matrix μ μ ℂ}
    (hθ : Continuous θ) (V : InvariantSpace G) :
    ∃ V' : NonzeroSpace G, V ≤ V'.1 ∧ V'.1.Carries θ := by
  obtain ⟨U, hU⟩ := InvariantSpace.exists_carries hθ
  obtain ⟨W, hW⟩ := InvariantSpace.exists_carries (θ := (1 : G →* Matrix Unit Unit ℂ))
    continuous_const
  obtain ⟨V₁, h₁, h₂⟩ := InvariantSpace.directed U W
  obtain ⟨V₂, h₃, h₄⟩ := InvariantSpace.directed V V₁
  refine ⟨⟨V₂, ?_⟩, h₃, hU.mono (h₁.trans h₄)⟩
  by_contra hV
  rw [not_nonempty_iff] at hV
  obtain ⟨φ, hφ, h⟩ := hW.mono (h₂.trans h₄) () ()
  have := V₂.apply_eq_sum hφ 1
  rw [h, Fintype.sum_empty, MonoidHom.one_apply, Matrix.one_apply_eq] at this
  exact one_ne_zero this

instance : Nonempty (NonzeroSpace G) :=
  let ⟨V, _⟩ := InvariantSpace.exists_carries (θ := (1 : G →* Matrix Unit Unit ℂ)) continuous_const
  let ⟨V', _⟩ := exists_nonzeroSpace (θ := (1 : G →* Matrix Unit Unit ℂ)) continuous_const V
  ⟨V'⟩

end Nonzero

/-! ### The limit -/

variable {A : Type*} [NonUnitalCStarAlgebra A] {α : AlgAction G A} {B : Type*}
  [NonUnitalCStarAlgebra B] {j : C(G, A) →L[ℂ] B}
  (hα : ∀ g a, α.toFun g (star a) = star (α.toFun g a)) (hj : IsCrossedProduct α j)
  {V V' : InvariantSpace G} (h : V ≤ V')

namespace IsCrossedProduct

include hj in
/-- The fixed matrices for a space keep their norm for a larger one. -/
theorem norm_raise (T : FixedMatrix hα V) : ‖raise hα h T‖ = ‖T‖ := by
  rw [← hj.norm_cornerHom hα, hj.cornerHom_raise hα, hj.norm_cornerHom hα]

/-- **The crossed product is the limit of the algebras of the fixed matrices.** -/
theorem isLimitCone : IsLimitCone (fun V : NonzeroSpace G => FixedMatrix hα V.1) (trivialAction B)
    (fun V => trivialAction (FixedMatrix hα V.1)) (fun h => raise hα h)
    (fun V => (hj.cornerHom hα V.1 : FixedMatrix hα V.1 →ₙₐ[ℂ] B)) where
  directed V V' := by
    obtain ⟨U, h, h'⟩ := InvariantSpace.directed V.1 V'.1
    exact ⟨⟨U, nonempty_of_le h V.2⟩, h, h'⟩
  equivariant_map h := isEquivariant_trivialAction (raise hα h)
  equivariant_cone V := isEquivariant_trivialAction _
  continuous_cone V := AddMonoidHomClass.continuous_of_bound (hj.cornerHom hα V.1) 1 fun T => by
    rw [one_mul, hj.norm_cornerHom hα]
  map_map h h' T := hj.cornerHom_injective hα _ (by simp only [hj.cornerHom_raise hα])
  cone_map h T := hj.cornerHom_raise hα h T
  norm_map_le h T := (hj.norm_raise hα h T).le
  dense b ε hε := by
    obtain ⟨f, hf⟩ := hj.denseRange.exists_dist_lt b (half_pos hε)
    obtain ⟨V, T, hT, hV⟩ := exists_corner_near (norm_toFun_le hα) f
      (div_pos (half_pos hε) (by positivity : 0 < ‖j‖ + 1))
    obtain ⟨V', h, -⟩ := exists_nonzeroSpace (θ := (1 : G →* Matrix Unit Unit ℂ)) continuous_const V
    obtain ⟨T, rfl⟩ := ((isFixedModel_fixedVal hα V).mem_iff T).1 hT
    refine ⟨V', raise hα h T, ?_⟩
    change ‖hj.cornerHom hα V'.1 (raise hα h T) - b‖ < ε
    rw [hj.cornerHom_raise hα, hj.cornerHom_apply hα]
    have h₁ : ‖j (corner V (fixedVal hα V T) - f)‖ ≤ ε / 2 := by
      refine (j.le_opNorm _).trans ((mul_le_mul_of_nonneg_left hV (norm_nonneg _)).trans ?_)
      rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_comm]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (half_pos hε).le
    rw [map_sub] at h₁
    rw [dist_comm, dist_eq_norm] at hf
    calc ‖j (corner V (fixedVal hα V T)) - b‖
        = ‖(j (corner V (fixedVal hα V T)) - j f) + (j f - b)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖j (corner V (fixedVal hα V T)) - j f‖ + ‖j f - b‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt h₁ hf
      _ = ε := add_halves ε
  exists_norm_map_lt V T ε h := ⟨V, le_rfl, by
    rwa [hj.norm_raise hα, ← hj.norm_cornerHom hα]⟩

/-- The homomorphisms to the equivariant `K_0` are compatible. -/
theorem k0Hom_k0Map_raise (z : (trivialAction (FixedMatrix hα V)).k0) :
    (isFixedModel_fixedVal hα V').k0Hom V'.continuous_rep
      (k0Map (raise hα h) (isEquivariant_trivialAction _) z) =
        (isFixedModel_fixedVal hα V).k0Hom V.continuous_rep z :=
  (isSummandMap_raise hα h).k0Hom_k0Map (isFixedModel_fixedVal hα V) (isFixedModel_fixedVal hα V')
    (isEquivariant_trivialAction _) V.continuous_rep V'.continuous_rep z

/-- A class that dies in the equivariant `K_0` dies over the fixed matrices of a larger space. -/
theorem exists_k0Map_raise_eq_zero (z : (trivialAction (FixedMatrix hα V)).k0)
    (hz : (isFixedModel_fixedVal hα V).k0Hom V.continuous_rep z = 0) :
    ∃ V' : NonzeroSpace G, ∃ h : V ≤ V'.1,
      k0Map (raise hα h) (isEquivariant_trivialAction _) z = 0 := by
  obtain ⟨n, ρ, hρ, e, he, heq, rfl⟩ := exists_eq_relClass z
  obtain ⟨m, θ, hθ, h⟩ := IsSummandMap.exists_idemEquiv_of_k0Hom_eq_zero
    (isFixedModel_fixedVal hα V) V.continuous_rep hρ he heq hz
  obtain ⟨V', hV, hθ'⟩ := exists_nonzeroSpace hθ V
  obtain ⟨i, q, hqi, hi, hq⟩ := InvariantSpace.exists_summand hθ'
  have := V'.2
  exact ⟨V', hV, (isSummandMap_raise hα hV).k0Map_eq_zero (isFixedModel_fixedVal hα V)
    (isFixedModel_fixedVal hα V'.1) (isEquivariant_trivialAction _) hρ he heq hqi hi hq h⟩

/-- Every class comes from the fixed matrices of an invariant space. -/
theorem exists_k0Hom_eq (x : α.k0) : ∃ V : NonzeroSpace G,
    ∃ z : (trivialAction (FixedMatrix hα V.1)).k0,
      (isFixedModel_fixedVal hα V.1).k0Hom V.1.continuous_rep z = x := by
  obtain ⟨n, ρ, hρ, e, he, heq, rfl⟩ := exists_eq_relClass x
  obtain ⟨V, -, hV⟩ := exists_nonzeroSpace hρ (Classical.arbitrary (NonzeroSpace G)).1
  obtain ⟨i, q, hqi, hi, hq⟩ := InvariantSpace.exists_summand hV
  have := V.2
  exact ⟨V, (isFixedModel_fixedVal hα V.1).exists_k0Hom_eq V.1.continuous_rep _ hρ hqi hi hq he heq⟩

/-- **The theorem of Green and Julg**: the `K_0` of the crossed product of a compact group with a
`C^*`-algebra is the equivariant `K_0` of the algebra, by an isomorphism that takes the class of an
idempotent over the fixed matrices of an invariant space to its class as an equivariant
idempotent. -/
theorem exists_addEquiv : ∃ φ : (trivialAction B).k0 ≃+ α.k0, ∀ (V : NonzeroSpace G) z,
    φ (k0Map (hj.cornerHom hα V.1 : FixedMatrix hα V.1 →ₙₐ[ℂ] B)
      (isEquivariant_trivialAction _) z) =
        (isFixedModel_fixedVal hα V.1).k0Hom V.1.continuous_rep z := by
  have hL := hj.isLimitCone hα
  exact exists_addEquiv_of_limits (ι := NonzeroSpace G) hL.directed
    (K := fun V => (trivialAction (FixedMatrix hα V.1)).k0)
    (t := fun {V V'} h => k0Map (raise hα h) (isEquivariant_trivialAction _))
    (s := fun V => k0Map (hj.cornerHom hα V.1 : FixedMatrix hα V.1 →ₙₐ[ℂ] B)
      (isEquivariant_trivialAction _))
    (r := fun V => (isFixedModel_fixedVal hα V.1).k0Hom V.1.continuous_rep)
    (fun h z => (k0Map_k0Map _ _ z).trans (k0Map_congr _ _ (hL.cone_map h) z))
    (fun h z => k0Hom_k0Map_raise hα h z) (fun V z hz => hL.exists_k0Map_eq_zero z hz)
    (fun V z hz => exists_k0Map_raise_eq_zero hα z hz) (fun x => hL.exists_k0Map_eq x)
    (exists_k0Hom_eq hα)

end IsCrossedProduct

end FurtherNotions.CrossedProduct
