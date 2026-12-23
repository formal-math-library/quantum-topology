/-
The added points of the cusp compactification: one for each cusp.
-/
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.Separation
import Canon.Lemmas.Hyperbolic.CuspTubeLift
import Canon.Lemmas.Hyperbolic.CuspidalNeighbourhoods

/-!
# The points added by the cusp compactification

For a group of orientation preserving isometries two parabolic fixed points give one point of the
cusp compactification exactly when an element of the group carries a horoball at the first to a
horoball at the second. Without parabolic fixed points the compactification is the orbit space of
hyperbolic space. For an oriented structure with a basis of `k` cusps it is a compact Hausdorff
space which is the manifold with exactly `k` points more.

## Main results

* `FurtherTheory.moebiusAtInfinity_infty_eq_of_horoball_eq`: a horoball determines its centre.
* `FurtherTheory.mk_ofCusp_eq_mk_ofCusp_iff_image_horoball`
* `FurtherTheory.cuspCompactificationHomeomorphOrbitSpace`
* `FurtherTheory.exists_injective_range_eq_compl_toCompactification`
* `FurtherTheory.compactSpace_cuspCompactification`
-/

noncomputable section

open Set Topology
open scoped MatrixGroups OnePoint

namespace FurtherTheory

open Hyperbolic

/-- A horoball determines its centre: coordinates with the same horoball carry infinity to the
same point at infinity. -/
theorem moebiusAtInfinity_infty_eq_of_horoball_eq {A B : SL(2, ℂ)}
    (h : horoball A = horoball B) : moebiusAtInfinity A ∞ = moebiusAtInfinity B ∞ := by
  refine ((moebiusAtInfinity_infty_eq_iff B A).2 ?_).symm
  by_contra hc
  have hn : 0 < Complex.normSq ((A⁻¹ * B) 1 0) := Complex.normSq_pos.2 hc
  set T : ℝ := max 1 (1 / Complex.normSq ((A⁻¹ * B) 1 0)) + 1 with hT
  have hT0 : 0 < T := by positivity
  set x : UpperHalfSpace := UpperHalfSpace.mk 0 T hT0 with hx
  have hmem : B • x ∈ horoball A :=
    h ▸ ⟨x, (show (1 : ℝ) < T from lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)), rfl⟩
  obtain ⟨y, hy, hyx⟩ := hmem
  have e : y = (A⁻¹ * B) • x := by rw [mul_smul, ← hyx, inv_smul_smul]
  have hle := smul_t_le_one_div_mul_of_lower_left_ne_zero (A⁻¹ * B) hc x
  have hlt : 1 < Complex.normSq ((A⁻¹ * B) 1 0) * x.t := by
    have : 1 / Complex.normSq ((A⁻¹ * B) 1 0) < T :=
      lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
    rw [div_lt_iff₀ hn] at this
    rw [mul_comm]
    exact this
  have hy1 : 1 < y.t := hy
  rw [e] at hy1
  have := (div_lt_one (one_pos.trans hlt)).2 hlt
  linarith

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}

/-- For a group of orientation preserving isometries two parabolic fixed points give the same
added point exactly when an element of the group carries a horoball at the first onto a horoball
at the second. -/
theorem mk_ofCusp_eq_mk_ofCusp_iff_image_horoball (hΓ : Γ ≤ orientationPreserving)
    (p q : {p : OnePoint ℂ // IsParabolicFixedPoint Γ p}) :
    CuspCompactification.mk (CuspidalHalfSpace.ofCusp p) =
        CuspCompactification.mk (CuspidalHalfSpace.ofCusp q) ↔
      ∃ γ ∈ Γ, ∃ A B : SL(2, ℂ), moebiusAtInfinity A ∞ = p.1 ∧ moebiusAtInfinity B ∞ = q.1 ∧
        γ '' horoball A = horoball B := by
  constructor
  · intro h
    obtain ⟨g, hg, e⟩ := (CuspCompactification.mk_eq_mk_iff hΓ).1 h
    have e' : moebiusAtInfinity g p.1 = q.1 := congrArg Subtype.val (Sum.inr_injective e)
    obtain ⟨A, hA⟩ := exists_moebiusAtInfinity_infty_eq p.1
    refine ⟨moebius g, hg, A, g * A, hA, ?_, moebius_image_horoball g A⟩
    rw [moebiusAtInfinity_mul, hA, e']
  · rintro ⟨γ, hγ, A, B, hA, hB, e⟩
    obtain ⟨g, rfl⟩ := MonoidHom.mem_range.1 (hΓ hγ)
    rw [moebius_image_horoball] at e
    refine Quot.sound ⟨g, hγ, ?_⟩
    rw [← hA, ← moebiusAtInfinity_mul, moebiusAtInfinity_infty_eq_of_horoball_eq e, hB]

/-- Without parabolic fixed points the cusp compactification is the orbit space of hyperbolic
space. -/
def cuspCompactificationHomeomorphOrbitSpace (h : ∀ p, ¬ IsParabolicFixedPoint Γ p) :
    CuspCompactification Γ ≃ₜ MulAction.orbitRel.Quotient Γ UpperHalfSpace where
  toFun := Quot.lift
    (Sum.elim (fun x => (Quotient.mk _ x : MulAction.orbitRel.Quotient Γ UpperHalfSpace))
      fun p => (h p.1 p.2).elim)
    (by
      rintro (x | p) (y | q) hxy
      · obtain ⟨γ, hγ, rfl⟩ := hxy
        exact (Quotient.sound (s := MulAction.orbitRel Γ UpperHalfSpace)
          (MulAction.orbitRel_apply.2 ⟨⟨γ, hγ⟩, rfl⟩)).symm
      · exact (h q.1 q.2).elim
      · exact (h p.1 p.2).elim
      · exact (h p.1 p.2).elim)
  invFun := Quotient.lift (fun x => CuspCompactification.mk (CuspidalHalfSpace.ofPoint x))
    (fun x y hxy => by
      obtain ⟨γ, rfl⟩ := MulAction.orbitRel_apply.1 hxy
      exact ((CuspCompactification.mk_ofPoint_eq_mk_ofPoint_iff y (γ • y)).2
        ⟨γ, γ.2, rfl⟩).symm)
  left_inv := by
    rintro ⟨x | p⟩
    · rfl
    · exact (h p.1 p.2).elim
  right_inv := by
    rintro ⟨x⟩
    rfl
  continuous_toFun := by
    refine continuous_quot_lift _ (continuous_def.2 fun U hU => CuspidalHalfSpace.isOpen_iff.2
      ⟨?_, fun p _ => (h p.1 p.2).elim⟩)
    exact hU.preimage continuous_quot_mk
  continuous_invFun := (CuspCompactification.continuous_mk.comp
    CuspidalHalfSpace.isOpenEmbedding_ofPoint.continuous).quotient_lift _

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)

/-- For an oriented structure with a basis of `k` cusps the points of the cusp compactification
outside the manifold are the images of `k` parabolic fixed points, no two of them equal. -/
theorem exists_injective_range_eq_compl_toCompactification (hS : S.IsOriented) {k : ℕ}
    (B : S.CuspBasis k) : ∃ c : Fin k → CuspCompactification S.Γ, Function.Injective c ∧
      range c = (range S.toCompactification)ᶜ := by
  obtain ⟨g, a, b, h⟩ := B.isCuspBasis.exists_isCuspCoordinates
  have h1 : moebius 1 ∈ S.Γ := by rw [map_one]; exact S.Γ.one_mem
  have hp : ∀ i, IsParabolicFixedPoint S.Γ (moebiusAtInfinity (g i) ∞) := fun i => by
    have := h.isParabolicFixedPoint_centre hS h1 i
    rwa [one_mul] at this
  refine ⟨fun i => CuspCompactification.mk (CuspidalHalfSpace.ofCusp ⟨_, hp i⟩), fun i j hij => ?_,
    Subset.antisymm ?_ ?_⟩
  · obtain ⟨A, hA, e⟩ := (CuspCompactification.mk_eq_mk_iff hS).1 hij
    refine (h.eq_of_centre_eq hA ?_).1
    rw [moebiusAtInfinity_mul]
    exact congrArg Subtype.val (Sum.inr_injective e)
  · rintro _ ⟨i, rfl⟩
    exact S.mk_ofCusp_notMem_range _
  · intro c hc
    obtain ⟨x | p, rfl⟩ := CuspCompactification.surjective_mk c
    · exact absurd ⟨S.proj x, S.toCompactification_proj x⟩ hc
    · obtain ⟨A, i, hA, e⟩ := h.exists_centre_eq hS p.2
      refine ⟨i, Quot.sound ⟨A, hA, ?_⟩⟩
      rw [← e, moebiusAtInfinity_mul]

/-- For an oriented structure with a basis of its cusps the cusp compactification is compact. -/
theorem compactSpace_cuspCompactification (hS : S.IsOriented) {k : ℕ} (B : S.CuspBasis k) :
    CompactSpace (CuspCompactification S.Γ) := by
  classical
  obtain ⟨g, a, b, h⟩ := B.isCuspBasis.exists_isCuspCoordinates
  have h1 : moebius 1 ∈ S.Γ := by rw [map_one]; exact S.Γ.one_mem
  have hp : ∀ i, IsParabolicFixedPoint S.Γ (moebiusAtInfinity (g i) ∞) := fun i => by
    have := h.isParabolicFixedPoint_centre hS h1 i
    rwa [one_mul] at this
  refine ⟨isCompact_of_finite_subcover fun {ι} U hU hcov => ?_⟩
  have hmem : ∀ c, ∃ j, c ∈ U j := fun c => mem_iUnion.1 (hcov (mem_univ c))
  choose j hj using fun i => hmem (CuspCompactification.mk (CuspidalHalfSpace.ofCusp ⟨_, hp i⟩))
  choose R hR using fun i => CuspidalHalfSpace.exists_height_subset (g := g i) rfl
    ((hU (j i)).preimage CuspCompactification.continuous_mk) (hj i)
  obtain ⟨K, hK, hKcov⟩ := h.exists_cover
  obtain ⟨K', hK', hcov'⟩ := S.exists_isCompact_forall_exists_mem_mul_dilationMatrix
    h.linearIndependent h.shift_meridian h.shift_longitude hK hKcov (fun i => max (R i) 1)
    fun i => one_pos.trans_le (le_max_right _ _)
  obtain ⟨t, ht⟩ := (hK'.image (f := fun x => CuspCompactification.mk
    (CuspidalHalfSpace.ofPoint (Γ := S.Γ) x)) (CuspCompactification.continuous_mk.comp
      CuspidalHalfSpace.isOpenEmbedding_ofPoint.continuous)).elim_finite_subcover U hU
    fun c _ => hcov (mem_univ c)
  refine ⟨t ∪ Finset.univ.image j, fun c _ => ?_⟩
  suffices (∃ i, c ∈ U (j i)) ∨ c ∈ ⋃ i ∈ t, U i by
    rcases this with ⟨i, hi⟩ | hc
    · exact mem_iUnion₂.2 ⟨j i, Finset.mem_union_right _
        (Finset.mem_image_of_mem j (Finset.mem_univ i)), hi⟩
    · obtain ⟨i, hi, hci⟩ := mem_iUnion₂.1 hc
      exact mem_iUnion₂.2 ⟨i, Finset.mem_union_left _ hi, hci⟩
  obtain ⟨x | p, rfl⟩ := CuspCompactification.surjective_mk c
  · obtain ⟨γ, hγ, hmem'⟩ := hcov' x
    have e : CuspCompactification.mk (CuspidalHalfSpace.ofPoint (Γ := S.Γ) x) =
        CuspCompactification.mk (CuspidalHalfSpace.ofPoint (γ x)) :=
      (CuspCompactification.mk_ofPoint_eq_mk_ofPoint_iff _ _).2 ⟨γ, hγ, rfl⟩
    rcases hmem' with hK'x | hx
    · exact Or.inr (ht ⟨γ x, hK'x, e.symm⟩)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      rw [horoball_mul_dilationMatrix] at hi
      obtain ⟨y, hy, hyx⟩ := hi
      refine Or.inl ⟨i, ?_⟩
      show CuspCompactification.mk (CuspidalHalfSpace.ofPoint (Γ := S.Γ) x) ∈ U (j i)
      rw [e, ← show g i • y = γ x from hyx]
      exact hR i y (lt_of_le_of_lt (le_max_left _ _) hy)
  · obtain ⟨A, i, hA, e⟩ := h.exists_centre_eq hS p.2
    refine Or.inl ⟨i, ?_⟩
    convert hj i using 1
    refine (Quot.sound ⟨A, hA, ?_⟩).symm
    rw [← e, moebiusAtInfinity_mul]

end FurtherTheory

end
