/-
Real classes over a fibred face are positive on the central orbits of periodic pieces.
-/
import Canon.Bridge.Proofs.Surface.BorderedGroup
import Canon.Lemmas.CircleFibration.SmoothFibred
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Fuchsian.Presentation
import Canon.Lemmas.GroupTheory.SurfaceCommuting
import Canon.Lemmas.Manifold3.CyclicSurgery.CappedWords
import Canon.Lemmas.FurtherTheorems.FibredClass.Proofs.OpenCone
import Canon.Lemmas.Surface.SurfaceGroupCentre
import Canon.Manifold3.ThurstonSeminorm.Proofs.FibredFaces

/-!
# Periodic pieces of the monodromy

A piece of the fibre on which the monodromy is periodic gives a Seifert fibred piece of the
3-manifold.  Its regular fibre `h` commutes with the group of the piece, which is not commutative
and lies in the kernel of the fibred class `φ`.  An integral class `ψ` over the same face does not
vanish on `h`: the kernel of `ψ` is the group of a surface of negative Euler characteristic, where
`h` would have a common power with a commutator, on which `φ` vanishes.  So no class over the face
changes the sign of `h`.

## Main results

* `Surface.IsOfType.exists_zpow_eq_of_commute`: commuting elements of surface groups.
* `FurtherTheorems.FibredClass.pos_of_commute`: real classes over a fibred face are positive on `h`.
-/

open Manifold3
open scoped Manifold ContDiff commutatorElement

namespace Surface

/-- In the group of a compact surface of negative Euler characteristic, an element that commutes
with a non-trivial element has a common power with it. -/
theorem IsOfType.exists_zpow_eq_of_commute {S : Type} [TopologicalSpace S] {g n : ℕ}
    (hS : IsOfType S g n 0) (h : 2 < 2 * g + n) {x : S} {a b : FundamentalGroup S x} (hb : b ≠ 1)
    (hab : Commute a b) : ∃ i j : ℤ, i ≠ 0 ∧ a ^ i = b ^ j := by
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · obtain ⟨e⟩ :=
      GarsideBaxter.HigherTeichmuller.nonempty_fundamentalGroup_mulEquiv_surfaceGroup hS x
    let σ := FreeGroup.freeGroupCongr (CyclicSurgery.handlePair g).symm
    obtain ⟨i, j, hij, h1⟩ := SurfaceDegree.exists_zpow_mul_zpow_eq_one (g := g)
      ((PresentedGroup.mk {surfaceRelator g}).comp σ.toMonoidHom) (by omega)
      ((PresentedGroup.mk_surjective _).comp σ.surjective) (by
        rw [← MonoidHom.comap_ker, show (PresentedGroup.mk {surfaceRelator g}).ker =
          Subgroup.normalClosure {surfaceRelator g} from QuotientGroup.ker_mk' _]
        refine (Subgroup.comap_normalClosure _ σ).symm.trans (congrArg _ ?_)
        ext w
        rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_singleton_iff,
          ← CyclicSurgery.map_handlePair_surfaceRelator, ← FreeGroup.freeGroupCongr_apply, eq_comm,
          ← σ.symm_apply_eq, eq_comm]
        rfl) (hab.map e)
    rw [← map_zpow, ← map_zpow, ← map_mul, e.map_eq_one_iff] at h1
    refine ⟨i, -j, fun hi => hb ?_, by rw [zpow_neg, eq_inv_of_mul_eq_one_left h1]⟩
    subst hi
    rw [zpow_zero, one_mul] at h1
    obtain ⟨m, hm, h2⟩ := isOfFinOrder_iff_pow_eq_one.1
      (isOfFinOrder_iff_zpow_eq_one.2 ⟨j, by simpa using hij, h1⟩)
    exact e.map_eq_one_iff.1 (eq_one_of_pow_eq_one_surfaceRelator (by omega) hm.ne' (by
      rw [← map_pow, h2, map_one]))
  · obtain ⟨e⟩ := hS.nonempty_mulEquiv_freeGroup hn x
    obtain ⟨z, ⟨p, hp⟩, q, hq⟩ := IsFreeGroup.exists_mem_zpowers_of_commute (hab.map e)
    refine ⟨q, p, fun h0 => hb (by simpa [h0] using hq.symm), e.injective ?_⟩
    simp only [map_zpow, ← hp, ← hq]
    exact zpow_comm z p q

end Surface

namespace FurtherTheorems.FibredClass

/-- In the kernel of a fibred class of non-zero Thurston norm, an element that commutes with a
non-trivial element has a common power with it. -/
theorem exists_zpow_eq_of_commute {N : Type} [TopologicalSpace N] [ConnectedSpace N]
    [LocallyPathConnectedSpace N] {x₀ : N} {ψ : FundamentalGroup N x₀ →* Multiplicative ℤ}
    (h : FibersOverCircle ψ) (hψ : ψ ≠ 1) (hne : thurstonNormOfHom ψ ≠ 0)
    {a b : FundamentalGroup N x₀} (ha : ψ a = 1) (hb : ψ b = 1) (hb1 : b ≠ 1)
    (hab : Commute a b) : ∃ i j : ℤ, i ≠ 0 ∧ a ^ i = b ^ j := by
  have : PathConnectedSpace N := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  obtain ⟨f, hf, hsurf, hfψ⟩ := fibersOverCircle_iff_forall_hasChiMinus.1 h
  obtain ⟨Φ, m, hΦ⟩ := Topology.CircleBundle.exists_isUnwrapping f hf x₀
  obtain ⟨hcard, -, htrans⟩ := Topology.CircleBundle.card_connectedComponents_fibre f hΦ hfψ hψ
  obtain ⟨g, n, hC, hchi⟩ :=
    Topology.CircleBundle.exists_isOfType_component_and_hasChiMinus f hcard
      (fun y z => let ⟨j, hj⟩ := htrans y z; ⟨m ^ j, hj⟩) (hsurf (f x₀))
  obtain ⟨hinj, hrange⟩ :=
    Topology.CircleBundle.injective_map_component_and_range_eq_ker f hΦ hfψ
  obtain ⟨a, rfl⟩ := hrange.ge (MonoidHom.mem_ker.2 ha)
  obtain ⟨b, rfl⟩ := hrange.ge (MonoidHom.mem_ker.2 hb)
  have htype : 2 < 2 * g + n := by
    by_contra hgn
    refine hne (le_antisymm ?_ zero_le)
    have := Topology.CircleBundle.thurstonNormOfHom_le_of_hasChiMinus_fibre f hf hfψ hchi
    rwa [Surface.chiMinusOfType, show 2 * g + n - 2 = 0 by omega, mul_zero, Nat.cast_zero] at this
  obtain ⟨i, j, hi, hij⟩ := hC.exists_zpow_eq_of_commute htype
    (fun h1 => hb1 (by rw [h1, map_one])) (Commute.of_map hinj hab)
  exact ⟨i, j, hi, by rw [← map_zpow, hij, map_zpow]⟩

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [IsManifold (𝓡∂ 3) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N] {x₀ : N}
  {p : Seminorm ℝ (RealFirstCohomology N x₀)} {F : Set (RealFirstCohomology N x₀)}
  {φ ψ : FundamentalGroup N x₀ →* Multiplicative ℤ} {h k k' : FundamentalGroup N x₀}

/-- Let `h` commute with two elements of the kernel of `φ` that do not commute with each other.  If
`φ h ≠ 0`, then no integral class in the open cone over a fibred face vanishes on `h`. -/
theorem apply_ne_one_of_commute (hF : IsFibredFace p F) (hψ : realClass ψ ∈ Seminorm.openConeOver F)
    (hk : φ k = 1) (hk' : φ k' = 1) (hkk' : ¬Commute k k') (hhk : Commute h k)
    (hhk' : Commute h k') (hh : φ h ≠ 1) : ψ h ≠ 1 := by
  intro h1
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) N
  have := fundamentalGroup_fg_of_compact x₀
  obtain ⟨d, b, -⟩ := exists_basis_range_realClass (N := N) (x₀ := x₀)
  have := b.finiteDimensional_of_finite
  obtain ⟨hp, ⟨o⟩, hface, -⟩ := id hF
  obtain ⟨ℓ, -, hlin, -⟩ := hface.exists_linear_on_openConeOver
  obtain ⟨m, hm, hpm⟩ := hp ψ
  have hm0 : p (realClass ψ) ≠ 0 := by
    rw [(hlin _ hψ).1]
    exact (hlin _ hψ).2.ne'
  obtain ⟨f, hf, hfψ⟩ := isSmoothlyFibred_of_mem_openConeOver x₀
    (fun α β f G v hf hG hv htan hfv hGv hfw hGw hα hadd a b ha hb =>
      fibersOverCircle_pow_mul_pow_of_norm_add o hf hG hv htan hfv hGv hfw hGw hα hadd ha hb)
    hp hF hψ
  obtain ⟨i, j, hi, hij⟩ := exists_zpow_eq_of_commute (fibersOverCircle_of_smooth o f hf hfψ)
    (fun h0 => hm0 (by
      rw [h0, show realClass (1 : FundamentalGroup N x₀ →* Multiplicative ℤ) = 0 from
        AddMonoidHom.ext fun _ => by simp [realClass], map_zero]))
    (by rw [hm]; exact fun h0 => hm0 (by rw [hpm]; exact_mod_cast h0)) h1 (b := ⁅k, k'⁆)
    (by rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]; exact Commute.all _ _)
    (mt commutatorElement_eq_one_iff_commute.1 hkk')
    (((hhk.mul_right hhk').mul_right hhk.inv_right).mul_right hhk'.inv_right)
  have h2 := congrArg φ hij
  rw [map_zpow, map_zpow, map_commutatorElement, hk, hk', commutatorElement_self, one_zpow] at h2
  exact hh ((IsMulTorsionFree.zpow_eq_one_iff_left hi).1 h2)

/-- **Real classes over a fibred face are positive on the central orbits of periodic pieces.**  Let
`φ` be an integral class in the open cone over a fibred face, and let `h` commute with two elements
of the kernel of `φ` that do not commute with each other.  If `φ h > 0`, then every real class in
the open cone over the face is positive on `h`. -/
theorem pos_of_commute (hF : IsFibredFace p F) (hφ : realClass φ ∈ Seminorm.openConeOver F)
    (hk : φ k = 1) (hk' : φ k' = 1) (hkk' : ¬Commute k k') (hhk : Commute h k)
    (hhk' : Commute h k') (hh : 0 < (φ h).toAdd) {v : RealFirstCohomology N x₀}
    (hv : v ∈ Seminorm.openConeOver F) : 0 < v (.ofMul h) := by
  have := fundamentalGroup_fg_of_compact x₀
  obtain ⟨d, b, hb⟩ := exists_basis_range_realClass (N := N) (x₀ := x₀)
  have := b.finiteDimensional_of_finite
  obtain ⟨ℓ, -, -, hcomb, hsmul, hopen⟩ := hF.2.2.1.exists_linear_on_openConeOver
  by_contra! hneg
  -- a real class that is negative on `h`
  obtain ⟨ε, hε, hmem⟩ := hopen v hv (realClass φ)
  have hw := hmem (-ε) (by rw [abs_neg, abs_of_pos hε])
  set w := v + -ε • realClass φ
  have hwh : w (.ofMul h) < 0 := by
    have h1 : w (.ofMul h) = v (.ofMul h) + -ε * ((φ h).toAdd : ℝ) := rfl
    have h2 : (0 : ℝ) < (φ h).toAdd := by exact_mod_cast hh
    nlinarith
  -- an integral class near a multiple of it
  obtain ⟨δ, hδ, hδw⟩ := hF.2.2.1.exists_forall_add_mem Finset.univ b hw
  set K := ∑ i, |b i (.ofMul h)|
  obtain ⟨m, hm⟩ := exists_nat_gt (max (1 / δ) (K / -w (.ofMul h)))
  have hm1 : 1 < m * δ := (div_lt_iff₀ hδ).1 ((le_max_left _ _).trans_lt hm)
  have hm2 : K < m * -w (.ofMul h) :=
    (div_lt_iff₀ (neg_pos.2 hwh)).1 ((le_max_right _ _).trans_lt hm)
  have hm0 : (0 : ℝ) < m := pos_of_mul_pos_left (one_pos.trans hm1) hδ.le
  obtain ⟨ψ, s, hs, hψ⟩ := exists_realClass_eq_add hb ((m : ℝ) • w)
  have hψF : realClass ψ ∈ Seminorm.openConeOver F := by
    have h3 := hsmul _ (hδw (fun i => (m : ℝ)⁻¹ * s i) fun i _ => by
      rw [abs_mul, abs_of_pos (inv_pos.2 hm0), inv_mul_le_iff₀ hm0]
      exact (hs i).trans hm1.le) m hm0
    rw [hψ]
    convert h3 using 1
    simp [smul_add, Finset.smul_sum, smul_smul, mul_inv_cancel_left₀ hm0.ne']
  have hψh : (ψ h).toAdd < 0 := by
    have h4 : ((ψ h).toAdd : ℝ) = m * w (.ofMul h) + ∑ i, s i * b i (.ofMul h) := by
      simpa [realClass, AddMonoidHom.finsetSum_apply] using DFunLike.congr_fun hψ (.ofMul h)
    have h5 : ∑ i, s i * b i (.ofMul h) ≤ K := Finset.sum_le_sum fun i _ =>
      (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (hs i))
    have h6 : ((ψ h).toAdd : ℝ) < 0 := by linarith
    exact_mod_cast h6
  -- a combination that vanishes on `h`
  refine apply_ne_one_of_commute (ψ := φ ^ (-(ψ h).toAdd) * ψ ^ (φ h).toAdd) hF ?_ hk hk' hkk' hhk
    hhk' (fun h0 => by simp [h0] at hh) ?_
  · rw [show realClass (φ ^ (-(ψ h).toAdd) * ψ ^ (φ h).toAdd) =
      (-(ψ h).toAdd : ℝ) • realClass φ + ((φ h).toAdd : ℝ) • realClass ψ from
        AddMonoidHom.ext fun γ => by simp [realClass]]
    exact hcomb _ hφ _ hψF _ _ (by exact_mod_cast neg_pos.2 hψh) (by exact_mod_cast hh)
  · exact Multiplicative.toAdd.injective (by simp [mul_comm])

end FurtherTheorems.FibredClass
