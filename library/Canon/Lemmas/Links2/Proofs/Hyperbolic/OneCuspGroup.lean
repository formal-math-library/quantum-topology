import Canon.Bridge.Proofs.Hyperbolic.Structures
import Canon.Lemmas.Links2.Proofs.Hyperbolic.HoroballSystems
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.AvoidingPath
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspPeripheralPair
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.FiniteCovolumeGroup
import Canon.Published2.Cusp.Parabolic
import Mathlib.Algebra.Module.ZLattice.Basic

/-!
# Groups with one cusp

The proofs about manifolds with one boundary torus use groups of isometries of hyperbolic 3-space
with a single cusp, at infinity, normalised so that a point of height above one moves to such a
point only by a horizontal translation. These are the groups of the complete hyperbolic structures
with a basis of one cusp for which the horoballs `{(z, t) | c ≤ t}` with `c > 1` are official
horoball systems.

## Main results

* `Published2.Links.OneCuspGroup.isTranslation_iff`: the horizontal translations agree.
* `Published2.Links.OneCuspGroup.isOneCuspGroup_iff`: the groups with one cusp among the groups of
  complete hyperbolic structures.
* `Published2.Links.OneCuspGroup.isOneCuspGroup_iff_exists`: all groups with one cusp.
-/

noncomputable section

open Hyperbolic Set Filter Topology
open Canon (UpperHalfSpace3)
open scoped MatrixGroups

namespace Published2.Links.OneCuspGroup

variable {Δ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}

/-- **Horizontal translations.** An element of a group of isometries is a horizontal translation in
the proofs exactly when it is an official horizontal translation, in the other model of hyperbolic
3-space. -/
theorem isTranslation_iff (δ : Δ) : Canon.IsTranslation δ ↔
    Parabolic.IsHorizontalTranslation (isometryGroupEquiv.symm δ.1) := by
  obtain ⟨γ, hγ⟩ := isometryGroupEquiv.surjective δ.1
  rw [← hγ, MulEquiv.symm_apply_apply]
  refine exists_congr fun w => ?_
  rw [UpperHalfSpace.toOther.surjective.forall]
  refine forall_congr' fun p => ?_
  have h : δ • UpperHalfSpace.toOther p = UpperHalfSpace.toOther (γ p) := by
    rw [← isometryGroupEquiv_apply, hγ]
    rfl
  rw [h, UpperHalfSpace3.ext_iff]
  simp

/-- The complex numbers by which elements of the group are translations. -/
private def lattice (Δ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)) : AddSubgroup ℂ where
  carrier := {w | ∃ δ : Δ, ∀ q : UpperHalfSpace3, δ • q = UpperHalfSpace3.translationMatrix w • q}
  zero_mem' := ⟨1, fun q => by ext <;> simp⟩
  add_mem' := by
    rintro w w' ⟨δ, hδ⟩ ⟨δ', hδ'⟩
    refine ⟨δ * δ', fun q => ?_⟩
    rw [mul_smul, hδ', hδ]
    ext <;> simp [add_comm w, add_assoc]
  neg_mem' := by
    rintro w ⟨δ, hδ⟩
    refine ⟨δ⁻¹, fun q => ?_⟩
    rw [inv_smul_eq_iff, hδ]
    ext <;> simp

/-- A group with one cusp has independent translations. -/
private theorem span_lattice (hΔ : Canon.IsOneCuspGroup Δ) :
    Submodule.span ℝ (lattice Δ : Set ℂ) = ⊤ := by
  by_contra hne
  obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  obtain ⟨v, hv⟩ := LinearMap.surjective hf0 1
  obtain ⟨C, hC0, hC⟩ := (LinearMap.toContinuousLinearMap f).bound
  have hε : ∀ᶠ d in 𝓝 (0 : ℝ), Real.cosh d < 1 + 1 / (8 * C ^ 2) ∧ Real.exp d < 2 := by
    refine ((Real.continuous_cosh.tendsto 0).eventually (gt_mem_nhds ?_)).and
      ((Real.continuous_exp.tendsto 0).eventually (gt_mem_nhds ?_))
    · rw [Real.cosh_zero]
      exact lt_add_of_pos_right _ (by positivity)
    · rw [Real.exp_zero]
      exact one_lt_two
  obtain ⟨ε, hε0, hε⟩ := Metric.eventually_nhds_iff.1 hε
  let p : ℕ → UpperHalfSpace3 := fun n => ⟨n * v, 2, two_pos⟩
  obtain ⟨K, hK, hcov⟩ := hΔ.exists_isCompact 2
  have hKp : ∀ n, ∃ γ : Δ, γ • p n ∈ K := fun n => by
    obtain ⟨γ, hγ | hγ⟩ := hcov (p n)
    · exact ⟨γ, hγ⟩
    · have := hΔ.height_smul_le γ (p n)
      rw [max_eq_left (by norm_num [p])] at this
      exact absurd hγ (not_lt.2 this)
  choose γ hγ using hKp
  obtain ⟨a, -, φ, hφ, ha⟩ := hK.tendsto_subseq hγ
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 ha (ε / 2) (half_pos hε0))
  have hd : dist (((γ (φ (N + 1)))⁻¹ * γ (φ N)) • p (φ N)) (p (φ (N + 1))) < ε := by
    rw [← (γ (φ (N + 1))).1.isometry.dist_eq]
    have e : (γ (φ (N + 1))).1 (((γ (φ (N + 1)))⁻¹ * γ (φ N)) • p (φ N)) = γ (φ N) • p (φ N) := by
      show γ (φ (N + 1)) • (((γ (φ (N + 1)))⁻¹ * γ (φ N)) • p (φ N)) = _
      rw [mul_smul, smul_inv_smul]
    rw [e]
    calc _ ≤ dist (γ (φ N) • p (φ N)) a + dist (γ (φ (N + 1)) • p (φ (N + 1))) a :=
          dist_triangle_right _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hN N le_rfl) (hN (N + 1) (Nat.le_succ N))
      _ = ε := add_halves ε
  set δ := (γ (φ (N + 1)))⁻¹ * γ (φ N)
  obtain ⟨h1, h2⟩ := hε (y := dist (δ • p (φ N)) (p (φ (N + 1)))) (by
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg])
  have hh : 1 < (δ • p (φ N)).height := by
    have h3 := UpperHalfSpace3.height_le_exp_dist (δ • p (φ N)) (p (φ (N + 1)))
    have h5 : (p (φ (N + 1))).height = 2 := rfl
    have h4 := (δ • p (φ N)).height_pos
    nlinarith
  obtain ⟨w, hw⟩ := hΔ.isTranslation δ (p (φ N)) one_lt_two hh
  have hfw : f w = 0 := hf (Submodule.subset_span ⟨δ, hw⟩)
  set x : ℂ := φ N * v + w - φ (N + 1) * v
  have hx : f x = (φ N : ℝ) - φ (N + 1) := by
    have e : x = ((φ N : ℝ) - φ (N + 1)) • v + w := by
      simp only [x, sub_smul, Complex.real_smul]
      push_cast
      ring
    rw [e, map_add, map_smul, hv, hfw, add_zero, smul_eq_mul, mul_one]
  have hx1 : 1 ≤ C * ‖x‖ := by
    refine le_trans ?_ (hC x)
    show 1 ≤ ‖f x‖
    rw [hx, Real.norm_eq_abs, abs_sub_comm]
    have : (φ N : ℝ) + 1 ≤ φ (N + 1) := by exact_mod_cast hφ (Nat.lt_succ_self N)
    exact le_trans (by linarith) (le_abs_self _)
  have hcosh : Real.cosh (dist (δ • p (φ N)) (p (φ (N + 1)))) = 1 + ‖x‖ ^ 2 / 8 := by
    rw [UpperHalfSpace3.cosh_dist, hw, UpperHalfSpace3.sq_dist_toEuclidean,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [p, x]
    ring
  rw [hcosh] at h1
  have h6 : ‖x‖ ^ 2 / 8 < 1 / (8 * C ^ 2) := by linarith
  rw [div_lt_div_iff₀ (by norm_num) (by positivity)] at h6
  nlinarith

/-- The translations of a group with one cusp are the integer combinations of two independent
ones. -/
private theorem exists_basis_lattice (hΔ : Canon.IsOneCuspGroup Δ) :
    ∃ a ∈ lattice Δ, ∃ b ∈ lattice Δ, LinearIndependent ℝ ![a, b] ∧
      ∀ w ∈ lattice Δ, ∃ i j : ℤ, w = i * a + j * b := by
  obtain ⟨r, hr, hsep⟩ := hΔ.isUniformizingGroup.exists_pos_of_translation 1
  let L := AddSubgroup.toIntSubmodule (lattice Δ)
  have hsmall : ∀ w : L, ‖(w : ℂ)‖ < r → w = 0 := by
    rintro ⟨w, δ, hδ⟩ hw
    have h1 : δ = 1 := hsep δ w hw fun p => by
      have : δ.1 p = _ := hδ p
      simp [this]
    have h2 := congrArg UpperHalfSpace3.base (hδ default)
    rw [h1, one_smul] at h2
    exact Subtype.ext (by simpa using h2)
  have : DiscreteTopology L := by
    refine discreteTopology_of_isOpen_singleton_zero ?_
    rw [show ({0} : Set L) = (fun u : L => ‖(u : ℂ)‖) ⁻¹' Iio r from Set.ext fun u =>
      ⟨fun h => by simp [mem_singleton_iff.1 h, hr], fun h => mem_singleton_iff.2 (hsmall u h)⟩]
    exact isOpen_Iio.preimage (continuous_norm.comp continuous_subtype_val)
  have : IsZLattice ℝ L := ⟨span_lattice hΔ⟩
  have := ZLattice.module_finite ℝ L
  have := ZLattice.module_free ℝ L
  let b := Module.finBasisOfFinrankEq ℤ L
    ((ZLattice.rank ℝ L).trans Complex.finrank_real_complex)
  refine ⟨b 0, (b 0).2, b 1, (b 1).2, LinearIndependent.pair_iff.2 fun x y hxy => ?_,
    fun w hw => ⟨b.repr ⟨w, hw⟩ 0, b.repr ⟨w, hw⟩ 1, ?_⟩⟩
  · have h := Fintype.linearIndependent_iff.1 (b.ofZLatticeBasis ℝ L).linearIndependent ![x, y]
      (by simpa [Fin.sum_univ_two] using hxy)
    exact ⟨h 0, h 1⟩
  · have h := b.sum_repr ⟨w, hw⟩
    rw [Fin.sum_univ_two] at h
    simpa [-Module.Basis.sum_repr] using (congrArg Subtype.val h).symm

/-- If the elements that move a point of height above one to such a point are translations, then no
element raises a point above its height and its inverse height. -/
private theorem height_smul_le (h : ∀ (δ : Δ) (p : UpperHalfSpace3),
    1 < p.height → 1 < (δ • p).height → Canon.IsTranslation δ) (δ : Δ) (p : UpperHalfSpace3) :
    (δ • p).height ≤ max p.height p.height⁻¹ := by
  by_contra hlt
  obtain ⟨h1, h2⟩ := max_lt_iff.1 (not_le.1 hlt)
  have hp := p.height_pos
  have h3 : 1 < (δ • p).height := by
    rcases le_total 1 p.height with h4 | h4
    · exact h4.trans_lt h1
    · exact ((one_le_inv₀ hp).2 h4).trans_lt h2
  obtain ⟨x, hx, hxk⟩ := exists_between (max_lt h3 h2)
  obtain ⟨hx1, hx2⟩ := max_lt_iff.1 hx
  have hx0 := one_pos.trans hx1
  let q : UpperHalfSpace3 := ⟨p.base, Real.exp (Real.log p.height + Real.log x), Real.exp_pos _⟩
  have hq : q.height = p.height * x := by
    show Real.exp _ = _
    rw [Real.exp_add, Real.exp_log hp, Real.exp_log hx0]
  have hqp : dist q p = Real.log x := by
    have e : p = ⟨p.base, Real.exp (Real.log p.height), Real.exp_pos _⟩ :=
      UpperHalfSpace3.ext rfl (Real.exp_log hp).symm
    conv_lhs => rw [e]
    rw [UpperHalfSpace3.dist_vertical_exp, add_sub_cancel_left, abs_of_pos (Real.log_pos hx1)]
  have h5 := UpperHalfSpace3.height_le_exp_dist (δ • q) (δ • p)
  rw [show dist (δ • q) (δ • p) = dist q p from δ.1.isometry.dist_eq q p, hqp,
    Real.exp_log hx0] at h5
  have h6 : Canon.IsTranslation δ := h δ q (by rw [hq]; exact (inv_lt_iff_one_lt_mul₀' hp).1 hx2)
    (by_contra fun h7 => by nlinarith)
  exact h1.ne' (h6.height_smul p)

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

/-- Groups with one cusp in terms of coordinates of the cusp. -/
private theorem isOneCuspGroup_iff_isCuspCoordinates : Canon.IsOneCuspGroup (otherGroup S.Γ) ↔
    ∃ (m l : Fin 1 → S.Γ) (a b : Fin 1 → ℂ), S.IsCuspCoordinates m l (fun _ => 1) a b := by
  have key : ∀ (γ : S.Γ) (w : ℂ), (∀ q : UpperHalfSpace3, otherGroupEquiv S.Γ γ • q =
      UpperHalfSpace3.translationMatrix w • q) ↔ ∀ p, γ.1 p = UpperHalfSpace.shift w p := by
    intro γ w
    rw [UpperHalfSpace.toOther.surjective.forall]
    refine forall_congr' fun p => ?_
    rw [otherGroupEquiv_smul, ← UpperHalfSpace.toOther_shift,
      UpperHalfSpace.toOther.injective.eq_iff]
  have hball : horoball 1 = {p | 1 < p.t} := by simp [horoball]
  constructor
  · intro hΔ
    obtain ⟨a, ⟨δ, hδ⟩, b, ⟨δ', hδ'⟩, hab, hgen⟩ := exists_basis_lattice hΔ
    obtain ⟨m, rfl⟩ := (otherGroupEquiv S.Γ).surjective δ
    obtain ⟨l, rfl⟩ := (otherGroupEquiv S.Γ).surjective δ'
    have hm : ∀ p, m.1 ((1 : SL(2, ℂ)) • p) = (1 : SL(2, ℂ)) • UpperHalfSpace.shift a p := by
      simpa using (key m a).1 hδ
    have hl : ∀ p, l.1 ((1 : SL(2, ℂ)) • p) = (1 : SL(2, ℂ)) • UpperHalfSpace.shift b p := by
      simpa using (key l b).1 hδ'
    refine ⟨fun _ => m, fun _ => l, fun _ => a, fun _ => b, fun _ => hab, fun _ => hm,
      fun _ => hl, fun i j γ hγ hne => ⟨Subsingleton.elim i j, ?_⟩, ?_⟩
    · rw [hball] at hne
      obtain ⟨_, ⟨p, hp, rfl⟩, hγp⟩ := hne
      obtain ⟨w, hw⟩ := hΔ.isTranslation (otherGroupEquiv S.Γ ⟨γ, hγ⟩) (UpperHalfSpace.toOther p) hp
        (by rw [otherGroupEquiv_smul]; exact hγp)
      obtain ⟨x, y, rfl⟩ := hgen w ⟨_, hw⟩
      rw [key] at hw
      refine (mem_closure_pair_iff_exists_zpow_mul_zpow hm hl).2
        ⟨x, y, IsometryEquiv.ext fun p => ?_⟩
      have := zpow_mul_zpow_apply_smul hm hl x y p
      rw [one_smul, one_smul] at this
      exact this.trans (hw p).symm
    · obtain ⟨K, hK, hcov⟩ := hΔ.exists_isCompact 1
      refine ⟨UpperHalfSpace.toOther ⁻¹' K,
        UpperHalfSpace.toOther.toHomeomorph.isCompact_preimage.2 hK, fun p => ?_⟩
      obtain ⟨δ, hδ⟩ := hcov (UpperHalfSpace.toOther p)
      obtain ⟨γ, rfl⟩ := (otherGroupEquiv S.Γ).surjective δ
      rw [otherGroupEquiv_smul] at hδ
      refine ⟨γ, γ.2, hδ.imp_right fun h => mem_iUnion.2 ⟨0, ?_⟩⟩
      rw [hball]
      exact h
  · rintro ⟨m, l, a, b, h⟩
    have htr : ∀ (δ : otherGroup S.Γ) (p : UpperHalfSpace3),
        1 < p.height → 1 < (δ • p).height → Canon.IsTranslation δ := fun δ q hq hδq => by
      obtain ⟨γ, rfl⟩ := (otherGroupEquiv S.Γ).surjective δ
      obtain ⟨p, rfl⟩ := UpperHalfSpace.toOther.surjective q
      rw [otherGroupEquiv_smul] at hδq
      have hγ := (h.eq_of_nonempty 0 0 γ γ.2 (by
        rw [hball]
        exact ⟨γ.1 p, ⟨p, hq, rfl⟩, hδq⟩)).2
      obtain ⟨x, y, hxy⟩ := (mem_closure_pair_iff_exists_zpow_mul_zpow (h.shift_meridian 0)
        (h.shift_longitude 0)).1 hγ
      refine ⟨x * a 0 + y * b 0, (key γ _).2 fun p => ?_⟩
      have := zpow_mul_zpow_apply_smul (h.shift_meridian 0) (h.shift_longitude 0) x y p
      rwa [hxy, one_smul, one_smul] at this
    refine ⟨⟨S.isUniformizingGroup.properlyDiscontinuous, S.isUniformizingGroup.eq_one_of_smul_eq,
      ⟨Homeomorph.refl _⟩⟩, htr, height_smul_le htr, fun H => ?_⟩
    obtain ⟨K, hK, hcov⟩ := h.exists_cover
    obtain ⟨K', hK', hcov'⟩ := S.exists_isCompact_forall_exists_mem_mul_dilationMatrix
      h.linearIndependent h.shift_meridian h.shift_longitude hK hcov (fun _ => max H 1)
      fun _ => one_pos.trans_le (le_max_right H 1)
    refine ⟨_, hK'.image UpperHalfSpace.toOther.continuous, fun q => ?_⟩
    obtain ⟨p, rfl⟩ := UpperHalfSpace.toOther.surjective q
    obtain ⟨γ, hγ, hp⟩ := hcov' p
    refine ⟨otherGroupEquiv S.Γ ⟨γ, hγ⟩, ?_⟩
    rw [otherGroupEquiv_smul]
    refine hp.imp (mem_image_of_mem _) fun hp => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    rw [horoball_mul_dilationMatrix] at hi
    obtain ⟨r, hr, hrp⟩ := hi
    have hrp' : r = γ p := (one_smul _ r).symm.trans hrp
    exact (le_max_left H 1).trans_lt (hrp' ▸ hr)

/-- **Groups with one cusp.** The group of a complete hyperbolic structure `S` is a group with one
cusp, at infinity, in the sense of the proofs exactly when `S` has a basis of one cusp for which
every closed horoball `{(z, t) | c ≤ t}` with `c > 1` is an official horoball system. The horoball
with `c = 1` need not be one, as it may touch its translates. -/
theorem isOneCuspGroup_iff : Canon.IsOneCuspGroup (otherGroup S.Γ) ↔
    ∃ B : S.CuspBasis 1, ∀ (c : ℝ) (hc : 1 < c),
      B.IsHoroballSystem fun _ => dilationMatrix c (one_pos.trans hc) := by
  rw [isOneCuspGroup_iff_isCuspCoordinates]
  simp only [HoroballSystem.isCuspCoordinates_iff]
  constructor
  · rintro ⟨_, _, a, b, -, -, B, rfl, rfl, hB⟩
    exact ⟨B, fun c hc => by simpa using hB (fun _ => c) fun _ => hc⟩
  · rintro ⟨B, hB⟩
    obtain ⟨a, b, hab, hm, hl⟩ := (hB 2 one_lt_two).1 0
    have h2 : ∀ w : ℂ, 2 * w / ((2 : ℝ) : ℂ) = w := fun w => by simp
    refine ⟨_, _, fun _ => 2 * a, fun _ => 2 * b, fun i => ?_, fun i => ?_, B, rfl, rfl,
      fun c hc => ?_⟩
    · rw [Subsingleton.elim i 0]
      refine HoroballSystem.apply_smul_of_apply_mul_dilationMatrix_smul (c := 2) (hc := two_pos) ?_
      rw [one_mul, h2]
      exact hm
    · rw [Subsingleton.elim i 0]
      refine HoroballSystem.apply_smul_of_apply_mul_dilationMatrix_smul (c := 2) (hc := two_pos) ?_
      rw [one_mul, h2]
      exact hl
    · convert hB (c 0) (hc 0) using 2 with i
      rw [Subsingleton.elim i 0, one_mul]

/-- Every group with one cusp in the sense of the proofs is the group of a complete hyperbolic
structure on its orbit space, and it has the official horoball systems of `isOneCuspGroup_iff`. -/
theorem isOneCuspGroup_iff_exists : Canon.IsOneCuspGroup Δ ↔
    ∃ S : CompleteStructure (MulAction.orbitRel.Quotient Δ UpperHalfSpace3), otherGroup S.Γ = Δ ∧
      ∃ B : S.CuspBasis 1, ∀ (c : ℝ) (hc : 1 < c),
        B.IsHoroballSystem fun _ => dilationMatrix c (one_pos.trans hc) := by
  constructor
  · intro hΔ
    obtain ⟨S, hS⟩ := CompleteStructure.exists_otherGroup_eq hΔ.isUniformizingGroup
    exact ⟨S, hS, isOneCuspGroup_iff.1 (hS.symm ▸ hΔ)⟩
  · rintro ⟨S, hS, hB⟩
    exact hS ▸ isOneCuspGroup_iff.2 hB

end Published2.Links.OneCuspGroup

end
