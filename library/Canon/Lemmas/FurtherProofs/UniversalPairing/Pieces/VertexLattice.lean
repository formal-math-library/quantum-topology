/-
Commensurators of elements of discrete groups of isometries of hyperbolic 3-space.
-/
import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.Elementary

/-!
# Commensurators of elements of discrete groups in hyperbolic 3-space

In a free discrete group of isometries of hyperbolic 3-space let `h ≠ 1`.  An element that
conjugates a non-trivial power of `h` to a power of `h` permutes the boundary points that `h`
fixes.  The squares of two such elements are translations at one point, or lie in one cyclic group,
so they commute.

## Main results

* `UniversalPairing.commute_sq_of_conj_zpow`
-/

open Hyperbolic Hyperbolic.HalfSpaceModel Module

noncomputable section

namespace UniversalPairing

/-- A linear isometry `L` of the plane for which `x ↦ L x + v` has no fixed point is an
involution. -/
theorem isometry_apply_apply_of_forall_ne
    {L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)} {v : EuclideanSpace ℝ (Fin 2)}
    (h : ∀ x, L x + v ≠ x) (x : EuclideanSpace ℝ (Fin 2)) : L (L x) = x := by
  -- a fixed vector
  obtain ⟨u, hu, hu0⟩ : ∃ u, L u = u ∧ u ≠ 0 := by
    by_contra! hc
    let A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      LinearMap.id - L.toLinearEquiv.toLinearMap
    have hA : Function.Injective A := (injective_iff_map_eq_zero A).2 fun u hu =>
      hc u (sub_eq_zero.1 (by simpa [A] using hu)).symm
    obtain ⟨u, hu⟩ := LinearMap.injective_iff_surjective.1 hA v
    exact h u (by rw [← hu]; simp [A])
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨by simp⟩
  obtain ⟨w, -, hw⟩ := finrank_eq_one_iff'.1
    (Submodule.finrank_orthogonal_span_singleton (𝕜 := ℝ) hu0)
  have horth : ∀ z ∈ (Submodule.span ℝ {u})ᗮ, L z ∈ (Submodule.span ℝ {u})ᗮ := fun z hz => by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hz ⊢
    rw [← hz]
    nth_rw 1 [← hu]
    exact L.inner_map_map u z
  obtain ⟨c, hc⟩ := hw ⟨L w, horth w w.2⟩
  replace hc : c • (w : EuclideanSpace ℝ (Fin 2)) = L w := congrArg Subtype.val hc
  have hww : L (L w) = w := by
    rcases eq_or_ne (w : EuclideanSpace ℝ (Fin 2)) 0 with h0 | h0
    · simp [h0]
    have h1 : |c| = 1 := by
      have h2 := L.norm_map w
      rw [← hc, norm_smul, Real.norm_eq_abs] at h2
      exact mul_right_cancel₀ (norm_ne_zero_iff.2 h0) (by rw [h2, one_mul])
    rw [← hc, map_smul, ← hc, smul_smul, ← abs_mul_abs_self, h1, one_mul, one_smul]
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal
    (K := Submodule.span ℝ {u}) x
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
  obtain ⟨b, hb⟩ := hw ⟨z, hz⟩
  replace hb : b • (w : EuclideanSpace ℝ (Fin 2)) = z := congrArg Subtype.val hb
  rw [← hb]
  simp [hu, hww]

variable {Γ : Subgroup (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)}
  (hfree : ∀ g ∈ Γ, ∀ x, g x = x → g = 1)
  (hfin : ∀ (x : HalfSpaceModel 2) (R : ℝ), {g | g ∈ Γ ∧ dist (g x) x ≤ R}.Finite)
  {g h a b : HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2}

include hfree

/-- The square of an element of a free group that fixes only the point taken to infinity by `a` is
a translation. -/
theorem exists_sq_eq_translation (hg : g ∈ cuspStab Γ a)
    (hs : (fixedBoundary g).Subsingleton) :
    ∃ v : EuclideanSpace ℝ (Fin 2), ∀ x, horiz (a (g (g x))) = horiz (a x) + v ∧
      (a (g (g x))).height = (a x).height := by
  rcases eq_or_ne g 1 with rfl | hg1
  · exact ⟨0, fun x => by simp⟩
  rcases exists_normal_form hfree hg hg1 with ⟨⟨L, v, hT⟩, -⟩ | ⟨a', s, hsp, L, -, ha', -, h1⟩
  · have hL : ∀ x, L (L x) = x := isometry_apply_apply_of_forall_ne (v := v) fun u hu =>
      hg1 (hfree g hg.1 (a.symm (mk' u 1 one_pos)) (a.injective (by
        rw [hT, IsometryEquiv.apply_symm_apply]
        exact ext_horiz (by simpa using hu) (by simp))))
    refine ⟨L v + v, fun x => ?_⟩
    simp only [hT, horiz_similarity, height_similarity, one_smul, one_mul, map_add, hL, and_true]
    abel
  · rw [h1] at hs
    have h3 := congrArg (boundaryMap a') (hs (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl))
    rw [← ha', boundaryMap_cuspPoint] at h3
    exact absurd (h3.trans (boundaryMap_symm_apply a'.symm _)) (OnePoint.infty_ne_coe _)

include hfin

/-- **Commensurators are commutative up to squares.** -/
theorem commute_sq_of_conj_zpow (hh : h ∈ Γ) (hh1 : h ≠ 1) (ha : a ∈ Γ) (hb : b ∈ Γ)
    {m n k l : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) (hk : k ≠ 0) (hl : l ≠ 0)
    (hamn : a * h ^ m * a⁻¹ = h ^ n) (hbkl : b * h ^ k * b⁻¹ = h ^ l) :
    Commute (a * a) (b * b) := by
  have hpow : ∀ {m : ℤ}, m ≠ 0 → fixedBoundary (h ^ m) = fixedBoundary h := fun {m} hm => by
    have h1 := fixedBoundary_pow_eq hfree hfin hh hh1 (Int.natAbs_ne_zero.2 hm)
    rcases Int.natAbs_eq m with e | e
    · rw [e, zpow_natCast, h1]
    · rw [e, zpow_neg, zpow_natCast, ← h1]
      refine Set.ext fun ξ => ?_
      rw [mem_fixedBoundary, mem_fixedBoundary, ← (boundaryMap_bijective
        (h ^ m.natAbs)).injective.eq_iff, ← boundaryMap_mul, mul_inv_cancel, boundaryMap_one,
        eq_comm]
  -- the elements permute the fixed points
  have hmaps : ∀ {c : HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2} {m n : ℤ}, m ≠ 0 → n ≠ 0 →
      c * h ^ m * c⁻¹ = h ^ n → ∀ ξ ∈ fixedBoundary h, boundaryMap c ξ ∈ fixedBoundary h := by
    intro c m n hm hn hc ξ hξ
    rw [← hpow hn, ← hc, mem_fixedBoundary, ← boundaryMap_mul, inv_mul_cancel_right,
      boundaryMap_mul, (hpow hm ▸ hξ : ξ ∈ fixedBoundary (h ^ m))]
  have hA := hmaps hm hn hamn
  have hB := hmaps hk hl hbkl
  rcases fixedBoundary_subsingleton_or_pair hfree hfin hh hh1 with hs | ⟨ξ, η, hne, he⟩
  · obtain ⟨ξ, hξ⟩ := fixedBoundary_nonempty hfree hfin hh hh1
    obtain ⟨c, rfl⟩ := exists_cuspPoint_eq ξ
    have hsub : ∀ {g}, g ∈ cuspStab Γ c → (fixedBoundary g).Subsingleton ∨ g = 1 := fun {g} hg =>
      or_iff_not_imp_right.2 fun hg1 =>
        (fixedBoundary_eq_of_mem hfree hfin hg.1 hh hg1 hh1 hg.2 hξ) ▸ hs
    have htr : ∀ {g}, g ∈ cuspStab Γ c → ∃ v : EuclideanSpace ℝ (Fin 2), ∀ x,
        horiz (c ((g * g) x)) = horiz (c x) + v ∧ (c ((g * g) x)).height = (c x).height := by
      intro g hg
      rcases hsub hg with h | rfl
      · exact exists_sq_eq_translation hfree hg h
      · exact ⟨0, fun x => by simp⟩
    obtain ⟨v, hv⟩ := htr (g := a) ⟨ha, hs (hA _ hξ) hξ⟩
    obtain ⟨w, hw⟩ := htr (g := b) ⟨hb, hs (hB _ hξ) hξ⟩
    refine IsometryEquiv.ext fun x => c.injective (ext_horiz ?_ ?_)
    · rw [IsometryEquiv.mul_apply (a * a), (hv _).1, (hw _).1, IsometryEquiv.mul_apply (b * b),
        (hw _).1, (hv _).1, add_right_comm]
    · rw [IsometryEquiv.mul_apply (a * a), (hv _).2, (hw _).2, IsometryEquiv.mul_apply (b * b),
        (hw _).2, (hv _).2]
  · -- both squares lie in the cyclic group of the axis
    have hsq : ∀ {c : HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2},
        (∀ ξ ∈ fixedBoundary h, boundaryMap c ξ ∈ fixedBoundary h) →
        ∀ ζ ∈ fixedBoundary h, ζ ∈ fixedBoundary (c * c) := by
      intro c hc ζ hζ
      have hinj := (boundaryMap_bijective c).injective
      rw [he] at hc hζ
      have h1 := hc ξ (by simp)
      have h2 := hc η (by simp)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2 hζ
      rw [mem_fixedBoundary, boundaryMap_mul]
      have h3 : boundaryMap c ξ ≠ boundaryMap c η := fun e => hne (hinj e)
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases hζ with rfl | rfl <;>
        simp_all
    obtain ⟨p, -, hp⟩ := exists_forall_mem_zpowers hfree hfin hne
    have hξ : ξ ∈ fixedBoundary h := he ▸ Set.mem_insert _ _
    have hη : η ∈ fixedBoundary h := he ▸ Set.mem_insert_of_mem _ rfl
    obtain ⟨i, hi⟩ := hp _ (Γ.mul_mem ha ha) (hsq hA ξ hξ) (hsq hA η hη)
    obtain ⟨j, hj⟩ := hp _ (Γ.mul_mem hb hb) (hsq hB ξ hξ) (hsq hB η hη)
    rw [← hi, ← hj]
    exact Commute.zpow_zpow_self p i j

end UniversalPairing
