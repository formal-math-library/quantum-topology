/-
Equivariant maps from covering spaces to hyperbolic space.
-/
import Canon.Lemmas.KnotResurgence.IdealDeveloping.NullVector
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.PartitionOfUnity

/-!
# Equivariant maps into hyperbolic space

Let `p : E → M` be a quotient covering map for a group `G` onto a compact Hausdorff space and `ρ`
a homomorphism of `G` into the isometries of hyperbolic space.  Local sheets and a partition of
unity give a continuous equivariant map `E → H³`: positive combinations of points of the
hyperboloid are future time-like vectors, and isometries act linearly on them.  Two equivariant
maps are interpolated by the same convexity.

## Main results

* `Hyperbolic.exists_equivariant_of_vector`: normalisation of an equivariant time-like vector.
* `Hyperbolic.exists_equivariantMap`: an equivariant map.
* `Hyperbolic.exists_equivariant_interpolation`: a map that is one given equivariant map where a
  function on the base is one and another where it vanishes.
-/

noncomputable section

open Set Topology Function

namespace Hyperbolic

open Hyperbolic.UpperHalfSpace
open _root_.UpperHalfSpace (minkowskiPairing minkowskiPairing_smul_left
  minkowskiPairing_smul_right minkowskiPairing_sum_left minkowskiPairing_sum_right)

/-- A combination of points of the hyperboloid with weights that are not negative and not all
zero is time-like and points to the future. -/
theorem timelike_sum_smul_sheetVector {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (X : ι → UpperHalfSpace) (hw : ∀ i ∈ s, 0 ≤ w i) (hpos : ∃ i ∈ s, 0 < w i) :
    0 < (∑ i ∈ s, w i • sheetVector (X i)) 0 ∧
      0 < minkowskiPairing (∑ i ∈ s, w i • sheetVector (X i))
        (∑ i ∈ s, w i • sheetVector (X i)) := by
  obtain ⟨j, hj, hwj⟩ := hpos
  constructor
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact lt_of_lt_of_le (mul_pos hwj (sheetVector_zero_pos _))
      (Finset.single_le_sum (f := fun i => w i * sheetVector (X i) 0)
        (fun i hi => mul_nonneg (hw i hi) (sheetVector_zero_pos _).le) hj)
  · simp only [minkowskiPairing_sum_left, minkowskiPairing_sum_right, minkowskiPairing_smul_left,
      minkowskiPairing_smul_right, ← cosh_dist_eq_pairing]
    refine Finset.sum_pos' (fun i hi => mul_nonneg (hw i hi) (Finset.sum_nonneg fun k hk =>
      mul_nonneg (hw k hk) (Real.cosh_pos _).le)) ⟨j, hj, mul_pos hwj ?_⟩
    exact Finset.sum_pos' (fun k hk => mul_nonneg (hw k hk) (Real.cosh_pos _).le)
      ⟨j, hj, mul_pos hwj (Real.cosh_pos _)⟩

variable {E : Type*} [TopologicalSpace E] {G : Type*} [Group G] [MulAction G E]
  (ρ : G →* UpperHalfSpace ≃ᵢ UpperHalfSpace)

/-- A continuous equivariant time-like future vector gives a continuous equivariant map into
hyperbolic space, which passes through the point of each vector that lies on the sheet. -/
theorem exists_equivariant_of_vector {c : E → Fin 4 → ℝ} (hc : Continuous c)
    (h0 : ∀ e, 0 < c e 0) (h1 : ∀ e, 0 < minkowskiPairing (c e) (c e))
    (hG : ∀ (g : G) e, c (g • e) = linearOf (ρ g) (c e)) :
    ∃ F : C(E, UpperHalfSpace), (∀ (g : G) e, F (g • e) = ρ g (F e)) ∧
      ∀ e X, c e = sheetVector X → F e = X := by
  let N : E → ℝ := fun e => Real.sqrt (minkowskiPairing (c e) (c e))
  have hN : ∀ e, 0 < N e := fun e => Real.sqrt_pos.2 (h1 e)
  have hex : ∀ e, ∃ X, sheetVector X = (N e)⁻¹ • c e := fun e => by
    refine exists_sheetVector_eq ?_ (mul_pos (inv_pos.2 (hN e)) (h0 e))
    rw [minkowskiPairing_smul_left, minkowskiPairing_smul_right, ← mul_assoc, ← mul_inv, ← sq,
      Real.sq_sqrt (h1 e).le, inv_mul_cancel₀ (h1 e).ne']
  choose F hF using hex
  have hNc : Continuous N := by
    refine Real.continuous_sqrt.comp ?_
    simp only [minkowskiPairing]
    fun_prop
  have hFc : Continuous F := by
    refine continuous_of_continuous_sheetVector ?_
    simp only [hF]
    exact (hNc.inv₀ fun e => (hN e).ne').smul hc
  refine ⟨⟨F, hFc⟩, fun g e => sheetVector_injective ?_, fun e X h => sheetVector_injective ?_⟩
  · show sheetVector (F (g • e)) = sheetVector (ρ g (F e))
    rw [← linearOf_sheetVector, hF, hF, map_smul, hG]
    congr 2
    simp only [N, hG, minkowskiPairing_linearOf]
  · show sheetVector (F e) = _
    rw [hF, h, show N e = 1 by simp only [N, h, sheetVector_self, Real.sqrt_one], inv_one, one_smul]

variable {M : Type*} [TopologicalSpace M] {p : E → M}

/-- **Equivariant maps exist.** The total space of a quotient covering map onto a compact
Hausdorff space maps equivariantly to hyperbolic space, for every action by isometries. -/
theorem exists_equivariantMap [CompactSpace M] [T2Space M] (hp : IsQuotientCoveringMap p G) :
    ∃ F : C(E, UpperHalfSpace), ∀ (g : G) e, F (g • e) = ρ g (F e) := by
  have := hp.isCancelSMul
  have : ContinuousConstSMul G E := hp.toContinuousConstSMul
  choose e₀ he₀ using hp.surjective
  choose φ hφ hφp using fun y => hp.isCoveringMap.isLocalHomeomorph (e₀ y)
  have hy : ∀ y, y ∈ (φ y).target := fun y => by
    have := (φ y).map_source (hφ y)
    rwa [← hφp y, he₀] at this
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun y => (φ y).target)
    (fun y => (φ y).open_target) fun y _ => mem_iUnion.2 ⟨y, hy y⟩
  obtain ⟨f, hf⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun i : t => (φ i).target) (fun i => (φ i).open_target) fun y _ => by
      obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 (ht (mem_univ y))
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hyi⟩
  classical
  -- the element that carries the chosen sheet to a point
  let γ : t → E → G := fun i e =>
    if h : ∃ g : G, g • (φ i).symm (p e) = e then h.choose else 1
  have hγ : ∀ (i : t) e, p e ∈ (φ i).target → ∀ g : G, g • (φ i).symm (p e) = e → γ i e = g := by
    intro i e _ g hg
    have h : ∃ g : G, g • (φ i).symm (p e) = e := ⟨g, hg⟩
    simp only [γ, dif_pos h]
    exact IsCancelSMul.right_cancel _ _ _ (h.choose_spec.trans hg.symm)
  have hex : ∀ (i : t) e, p e ∈ (φ i).target → ∃ g : G, g • (φ i).symm (p e) = e := by
    intro i e he
    have h : p ((φ i).symm (p e)) = p e := by
      rw [congrFun (hφp i) ((φ i).symm (p e))]
      exact (φ i).right_inv he
    exact hp.apply_eq_iff_mem_orbit.1 h.symm
  let c : E → Fin 4 → ℝ := fun e =>
    ∑ i, f i (p e) • sheetVector (ρ (γ i e) basePoint)
  have hG : ∀ (g : G) e, c (g • e) = linearOf (ρ g) (c e) := by
    intro g e
    simp only [c, map_sum, map_smul, linearOf_sheetVector, hp.map_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : p e ∈ (φ i).target
    · obtain ⟨g', hg'⟩ := hex i e hi
      rw [hγ i e hi g' hg', hγ i (g • e) (by rwa [hp.map_smul]) (g * g')
        (by rw [hp.map_smul, mul_smul, hg']), map_mul]
      rfl
    · rw [show f i (p e) = 0 from image_eq_zero_of_notMem_tsupport fun h => hi (hf i h),
        zero_smul, zero_smul]
  have hc : Continuous c := by
    refine continuous_finsetSum _ fun i _ => ?_
    refine continuous_iff_continuousAt.2 fun e => ?_
    by_cases hi : p e ∈ tsupport (f i)
    · obtain ⟨g, hg⟩ := hex i e (hf i hi)
      have hO : IsOpen ((fun x => g⁻¹ • x) ⁻¹' (φ i).source) :=
        (φ i).open_source.preimage (continuous_const_smul g⁻¹)
      have heO : g⁻¹ • e ∈ (φ i).source := by
        rw [show g⁻¹ • e = (φ i).symm (p e) by rw [inv_smul_eq_iff, hg]]
        exact (φ i).map_target (hf i hi)
      have hev : (fun x => f i (p x) • sheetVector (ρ (γ i x) basePoint)) =ᶠ[𝓝 e]
          fun x => f i (p x) • sheetVector (ρ g basePoint) := by
        filter_upwards [hO.mem_nhds heO] with x hx
        have hpx : φ i (g⁻¹ • x) = p x := by rw [← hφp i, hp.map_smul]
        rw [hγ i x (hpx ▸ (φ i).map_source hx) g
          (by rw [← hpx, (φ i).left_inv hx, smul_inv_smul])]
      exact (((f i).continuous.comp hp.continuous).smul continuous_const).continuousAt.congr hev.symm
    · have hev : (fun x => f i (p x) • sheetVector (ρ (γ i x) basePoint)) =ᶠ[𝓝 e] fun _ => 0 := by
        filter_upwards [hp.continuous.continuousAt.preimage_mem_nhds
          ((isClosed_tsupport _).isOpen_compl.mem_nhds hi)] with x hx
        rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
      exact continuousAt_const.congr hev.symm
  have htl : ∀ e, 0 < c e 0 ∧ 0 < minkowskiPairing (c e) (c e) := fun e => by
    refine timelike_sum_smul_sheetVector _ (fun i => f i (p e)) _ (fun i _ => f.nonneg i _) ?_
    obtain ⟨i, hi⟩ := f.exists_pos (mem_univ (p e))
    exact ⟨i, Finset.mem_univ i, hi⟩
  obtain ⟨F, hF, -⟩ :=
    exists_equivariant_of_vector ρ hc (fun e => (htl e).1) (fun e => (htl e).2) hG
  exact ⟨F, hF⟩

/-- **Interpolation of equivariant maps.** An equivariant map that is defined and continuous on
an open invariant set containing the support of a function `θ` on the base is joined to a global
one, equal to it where `θ` is one and to the global map where `θ` vanishes. -/
theorem exists_equivariant_interpolation (hp : IsQuotientCoveringMap p G) {θ : M → ℝ}
    (hθ : Continuous θ) (hθI : ∀ y, θ y ∈ Icc (0 : ℝ) 1) {W : Set E} (hW : IsOpen W)
    (hWθ : p ⁻¹' tsupport θ ⊆ W) (F : C(E, UpperHalfSpace))
    (hF : ∀ (g : G) e, F (g • e) = ρ g (F e)) {Φ : E → UpperHalfSpace} (hΦ : ContinuousOn Φ W)
    (hΦG : ∀ (g : G) e, p e ∈ tsupport θ → Φ (g • e) = ρ g (Φ e)) :
    ∃ F' : C(E, UpperHalfSpace), (∀ (g : G) e, F' (g • e) = ρ g (F' e)) ∧
      (∀ e, θ (p e) = 1 → F' e = Φ e) ∧ ∀ e, θ (p e) = 0 → F' e = F e := by
  let c : E → Fin 4 → ℝ := fun e =>
    (1 - θ (p e)) • sheetVector (F e) + θ (p e) • sheetVector (Φ e)
  have hθp : Continuous fun e => θ (p e) := hθ.comp hp.continuous
  have hc : Continuous c := by
    refine ((continuous_const.sub hθp).smul (continuous_sheetVector.comp F.continuous)).add
      (continuous_iff_continuousAt.2 fun e => ?_)
    by_cases he : p e ∈ tsupport θ
    · exact hθp.continuousAt.smul
        ((continuous_sheetVector.continuousAt).comp (hΦ.continuousAt (hW.mem_nhds (hWθ he))))
    · have hev : (fun x => θ (p x) • sheetVector (Φ x)) =ᶠ[𝓝 e] fun _ => 0 := by
        filter_upwards [hp.continuous.continuousAt.preimage_mem_nhds
          ((isClosed_tsupport _).isOpen_compl.mem_nhds he)] with x hx
        rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
      exact continuousAt_const.congr hev.symm
  have hG : ∀ (g : G) e, c (g • e) = linearOf (ρ g) (c e) := by
    intro g e
    simp only [c, map_add, map_smul, linearOf_sheetVector, hp.map_smul, hF]
    by_cases he : p e ∈ tsupport θ
    · rw [hΦG g e he]
    · rw [image_eq_zero_of_notMem_tsupport he, zero_smul, zero_smul]
  have htl : ∀ e, 0 < c e 0 ∧ 0 < minkowskiPairing (c e) (c e) := fun e => by
    have h := timelike_sum_smul_sheetVector (Finset.univ : Finset Bool)
      (fun b => if b then θ (p e) else 1 - θ (p e)) (fun b => if b then Φ e else F e)
      (fun b _ => by cases b <;> simp [(hθI (p e)).1, (hθI (p e)).2])
      (by
        rcases eq_or_lt_of_le (hθI (p e)).1 with h | h
        · exact ⟨false, Finset.mem_univ _, by simp [← h]⟩
        · exact ⟨true, Finset.mem_univ _, by simpa using h⟩)
    simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false] at h
    rw [add_comm] at h
    exact h
  obtain ⟨F', hF', hpt⟩ :=
    exists_equivariant_of_vector ρ hc (fun e => (htl e).1) (fun e => (htl e).2) hG
  exact ⟨F', hF', fun e he => hpt e _ (by simp [c, he]), fun e he => hpt e _ (by simp [c, he])⟩

end Hyperbolic

end
