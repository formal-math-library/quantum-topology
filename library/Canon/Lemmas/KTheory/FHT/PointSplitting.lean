/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.InvariantSubspaces
import Canon.Lemmas.KTheory.FHT.GroupChart
import Canon.Lemmas.KTheory.Sections.FixedFrame
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting

/-!
# The splitting at a fixed point of a simply connected group

A simply connected compact group of matrices has no non-trivial continuous character, and a
compact extension of it by a finite group splits.  So over a point that it fixes a twisting has a
strongly continuous unitary representation that moves a frame as the group does: the elements of
the extension of the frame with determinant one on a finite-dimensional invariant subspace are a
finite extension of the group.

## Main results

* `KTheory.monoidHom_circle_eq_one`: there are no characters.
* `KTheory.exists_section_of_finite_ker`: finite extensions split.
* `KTheory.CompactOperatorBundle.exists_splitting`: the representation at a fixed point.
-/

open Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace KTheory

section Covering

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SimplyConnectedSpace G]
  [LocallyPathConnectedSpace G]

/-- **A simply connected compact group has no non-trivial continuous characters.** -/
theorem monoidHom_circle_eq_one [CompactSpace G] {χ : G →* Circle} (hχ : Continuous χ) :
    χ = 1 := by
  obtain ⟨L, hL1, hL⟩ := (Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨χ, hχ⟩ (1 : G) (0 : ℝ) (Circle.exp_zero.trans χ.map_one.symm)).exists
  have he : ∀ g, Circle.exp (L g) = χ g := congrFun hL
  have hz : ∀ a b : G, L (a * b) - L a - L b = 0 := by
    let D : G × G → ℝ := fun q => L (q.1 * q.2) - L q.1 - L q.2
    have hc : Continuous D :=
      ((L.continuous.comp continuous_mul).sub (L.continuous.comp continuous_fst)).sub
        (L.continuous.comp continuous_snd)
    have hmem : Set.range D ⊆ Set.range fun m : ℤ => m * (2 * Real.pi) := by
      rintro _ ⟨q, rfl⟩
      have h1 : Circle.exp (D q) = 1 := by
        simp only [D, Circle.exp_sub, he, map_mul, mul_div_cancel_left, div_self']
      obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 h1
      exact ⟨m, hm.symm⟩
    have hsub := ((Set.countable_range _).mono hmem).isTotallyDisconnected (Set.range D) subset_rfl
      (isPreconnected_range hc)
    intro a b
    have h := hsub ⟨(a, b), rfl⟩ ⟨(1, 1), rfl⟩
    simpa [D, hL1] using h
  have hpow : ∀ (g : G) (k : ℕ), L (g ^ k) = k * L g := fun g k => by
    induction k with
    | zero => simp [hL1]
    | succ k ih =>
      rw [pow_succ, show L (g ^ k * g) = L (g ^ k) + L g by linarith [hz (g ^ k) g], ih]
      push_cast
      ring
  obtain ⟨B, hB⟩ := (isCompact_range L.continuous).isBounded.subset_closedBall 0
  refine MonoidHom.ext fun g => ?_
  have h0 : L g = 0 := by
    by_contra hne
    obtain ⟨k, hk⟩ := exists_nat_gt (B / |L g|)
    have h : L (g ^ k) ∈ Metric.closedBall (0 : ℝ) B := hB ⟨g ^ k, rfl⟩
    rw [mem_closedBall_zero_iff, hpow, Real.norm_eq_abs, abs_mul, Nat.abs_cast] at h
    rw [div_lt_iff₀ (abs_pos.2 hne)] at hk
    linarith
  rw [← he, h0, Circle.exp_zero]
  rfl

/-- **A compact extension of a simply connected group by a finite group splits.** -/
theorem exists_section_of_finite_ker {E : Type*} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [T2Space G] (q : E →* G)
    (hq : Continuous q) (hsurj : Function.Surjective q) (hker : (q.ker : Set E).Finite) :
    ∃ s : G →* E, Continuous s ∧ ∀ g, q (s g) = g := by
  have hdisc : IsDiscrete (q.ker : Set E) := hker.isDiscrete
  have hcov : IsCoveringMap q :=
    ((hq.isClosedMap.isQuotientMap hq hsurj).isQuotientCoveringMap_of_isDiscrete_ker_monoidHom
      hdisc).isCoveringMap
  obtain ⟨F, hF1, hF⟩ := (hcov.existsUnique_continuousMap_lifts (ContinuousMap.id G) (1 : G)
    (1 : E) q.map_one).exists
  have hqF : ∀ g, q (F g) = g := congrFun hF
  let D : G × G → E := fun z => F (z.1 * z.2) * (F z.2)⁻¹ * (F z.1)⁻¹
  have hc : Continuous D :=
    ((F.continuous.comp continuous_mul).mul (F.continuous.comp continuous_snd).inv).mul
      (F.continuous.comp continuous_fst).inv
  have hmem : Set.range D ⊆ (q.ker : Set E) := by
    rintro _ ⟨z, rfl⟩
    simp [D, hqF, MonoidHom.mem_ker, mul_assoc]
  have hsub : (Set.range D).Subsingleton := by
    refine Set.not_nontrivial_iff.1 fun hn => ?_
    exact ((isPreconnected_range hc).infinite_of_nontrivial hn) (hker.subset hmem)
  refine ⟨{ toFun := F, map_one' := hF1, map_mul' := fun a b => ?_ }, F.continuous, hqF⟩
  have h : D (a, b) = 1 := (hsub ⟨(a, b), rfl⟩ ⟨(1, 1), rfl⟩).trans (by simp [D, hF1])
  simp only [D] at h
  rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h
  exact h

end Covering

section Determinant

variable {E H : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **A character of a compact group that is `z ↦ z^m` on scalar operators**, from a
finite-dimensional invariant subspace. -/
theorem exists_determinant_character [CompleteSpace H] [Nontrivial H] (W : E →* (H →L[ℂ] H))
    (hW : ∀ v, Continuous fun e => W e v) (hiso : ∀ e v, ‖W e v‖ = ‖v‖) :
    ∃ (m : ℕ) (D : E →* Circle), 0 < m ∧ Continuous D ∧
      ∀ (e : E) (z : ℂ), W e = z • (1 : H →L[ℂ] H) → (D e : ℂ) = z ^ m := by
  obtain ⟨V, hV⟩ : ∃ V : FiniteInvariant W, V.1 ≠ ⊥ := by
    by_contra hno
    push Not at hno
    obtain ⟨f, hf⟩ := exists_norm_eq H zero_le_one
    have h := topologicalClosure_iSup_finiteInvariant hW hiso
    simp only [hno, iSup_bot] at h
    have hz : f ∈ ((⊥ : Submodule ℂ H).topologicalClosure : Submodule ℂ H) := by rw [h]; trivial
    rw [(Submodule.closed_of_finiteDimensional (⊥ : Submodule ℂ H)).submodule_topologicalClosure_eq,
      Submodule.mem_bot] at hz
    simp [hz] at hf
  let b := Module.finBasis ℂ V.1
  let R : E →* Module.End ℂ V.1 :=
    { toFun := fun e => (W e : H →ₗ[ℂ] H).restrict fun v hv => V.2.2 e v hv
      map_one' := LinearMap.ext fun v => Subtype.ext (by simp)
      map_mul' := fun e e' => LinearMap.ext fun v => Subtype.ext (by simp) }
  let d : E →* ℂ := (LinearMap.det (M := V.1)).comp R
  have hd : Continuous d := by
    refine (show Continuous fun e => (LinearMap.toMatrix b b (R e)).det from
      (continuous_matrix fun i j => ?_).matrix_det).congr fun e => LinearMap.det_toMatrix b _
    simp only [LinearMap.toMatrix_apply]
    exact (b.coord i).continuous_of_finiteDimensional.comp ((hW (b j : H)).subtype_mk _)
  have hpow : ∀ e, ‖d e‖ = 1 := fun e => by
    obtain ⟨B, hB⟩ := (isCompact_range hd).isBounded.exists_norm_le
    have hle : ∀ e, ‖d e‖ ≤ 1 := fun e => le_of_not_gt fun h => by
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt B h
      have := hB _ ⟨e ^ k, rfl⟩
      rw [map_pow, norm_pow] at this
      linarith
    refine le_antisymm (hle e) ?_
    have h : ‖d e‖ * ‖d e⁻¹‖ = 1 := by rw [← norm_mul, ← map_mul, mul_inv_cancel, map_one, norm_one]
    nlinarith [hle e⁻¹, norm_nonneg (d e)]
  have : Nontrivial V.1 := Submodule.nontrivial_iff_ne_bot.2 hV
  refine ⟨Module.finrank ℂ V.1,
    { toFun := fun e => ⟨d e, mem_sphere_zero_iff_norm.2 (hpow e)⟩
      map_one' := Subtype.ext (map_one d)
      map_mul' := fun e e' => Subtype.ext (map_mul d e e') }, Module.finrank_pos,
    hd.subtype_mk _, fun e z hz => ?_⟩
  have hR : R e = z • LinearMap.id :=
    LinearMap.ext fun v => Subtype.ext (by simp [R, hz])
  show LinearMap.det (R e) = _
  rw [hR, LinearMap.det_smul, LinearMap.det_id, mul_one]

end Determinant

namespace CompactOperatorBundle

variable {G X H P : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P)

/-- **Over a point fixed by a simply connected group the twisting splits.** -/
theorem exists_splitting [SimplyConnectedSpace G] [LocallyPathConnectedSpace G] (p : P)
    (hfix : ∀ g : G, g • τ.proj p = τ.proj p) :
    ∃ π : G →* unitary (H →L[ℂ] H),
      (∀ v : H, Continuous fun g => (π g : H →L[ℂ] H) v) ∧ ∀ g, g • p = τ.act p (π g) := by
  have := τ.compactSpace_frameExtension p hfix
  obtain ⟨m, D, hm, hD, hDz⟩ := exists_determinant_character (τ.frameRep p)
    (τ.continuous_frameRep_apply p) (τ.norm_frameRep_apply p)
  have hcl : IsClosed (D.ker : Set (τ.FrameExtension p)) := isClosed_singleton.preimage hD
  have : CompactSpace D.ker := isCompact_iff_compactSpace.1 hcl.isCompact
  let q : D.ker →* G := (τ.frameHom p).comp D.ker.subtype
  have hscal : ∀ z : Circle, ∃ e : τ.FrameExtension p,
      τ.frameHom p e = 1 ∧ τ.frameRep p e = (z : ℂ) • 1 := fun z => by
    let u : unitary (H →L[ℂ] H) := ⟨(z : ℂ) • 1, Unitary.mem_iff.2
      ⟨by rw [star_smul, star_one, smul_mul_smul_comm, one_mul, Complex.star_def,
        ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_smul],
      by rw [star_smul, star_one, smul_mul_smul_comm, one_mul, Complex.star_def,
        ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_smul]⟩⟩
    exact ⟨(⟨(1, u), (one_smul G p).trans ((τ.act_eq_self_iff p u).2 ⟨(z : ℂ), rfl⟩).symm⟩ :
      τ.frameSubgroup p), rfl, rfl⟩
  have hsurj : Function.Surjective q := fun g => by
    obtain ⟨e, he⟩ := τ.exists_frameHom_eq p (hfix g)
    obtain ⟨c, hc⟩ := Circle.exp_surjective (D e)⁻¹
    obtain ⟨z, hz1, hz⟩ := hscal (Circle.exp (c / m))
    refine ⟨⟨e * z, ?_⟩, ?_⟩
    · refine MonoidHom.mem_ker.2 (Subtype.ext ?_)
      rw [map_mul, Circle.coe_mul, hDz z _ hz, ← Circle.coe_pow, ← Circle.coe_mul,
        ← Circle.exp_natCast_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hm.ne'), hc,
        mul_inv_cancel]
    · show τ.frameHom p (e * z) = g
      rw [map_mul, he, hz1, mul_one]
  have hker : (q.ker : Set D.ker).Finite := by
    obtain ⟨v, hv⟩ := exists_ne (0 : H)
    have hex : ∀ e : q.ker, ∃ z : ℂ, τ.frameRep p (e.1 : τ.FrameExtension p) = z • 1 ∧
        z ^ m = 1 := fun e => by
      obtain ⟨z, hz⟩ := τ.exists_frameRep_eq_smul_one p (MonoidHom.mem_ker.1 e.2)
      refine ⟨z, hz, ?_⟩
      rw [← hDz _ z hz]
      exact congrArg Subtype.val (MonoidHom.mem_ker.1 e.1.2)
    choose z hz hzm using hex
    refine Set.finite_coe_iff.1 (Finite.of_injective
      (β := ↥(Polynomial.nthRootsFinset m (1 : ℂ)))
      (fun e => ⟨z e, (Polynomial.mem_nthRootsFinset hm 1).2 (hzm e)⟩) fun e e' h => ?_)
    have hzz : z e = z e' := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext (τ.frameExtension_ext p
      ((MonoidHom.mem_ker.1 e.2).trans (MonoidHom.mem_ker.1 e'.2).symm)
      (by rw [hz e, hz e', hzz])))
  obtain ⟨s, hs, hqs⟩ := exists_section_of_finite_ker q
    ((τ.continuous_frameHom p).comp continuous_subtype_val) hsurj hker
  refine ⟨(τ.frameUnitary p).comp (D.ker.subtype.comp s), fun v => ?_, fun g => ?_⟩
  · exact (τ.continuous_frameRep_apply p v).comp (continuous_subtype_val.comp hs)
  · have h := τ.frameHom_smul p (s g : τ.FrameExtension p)
    rwa [show τ.frameHom p (s g : τ.FrameExtension p) = g from hqs g] at h

end CompactOperatorBundle

namespace ConjugationTwisting

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G]

/-- A compact group of matrices is locally path connected. -/
theorem locallyPathConnectedSpace_group : LocallyPathConnectedSpace G := by
  let : ChartedSpace (lieSubmodule G) G :=
    { atlas := Set.range fun g : G => (exists_groupChart g).choose
      chartAt := fun g => (exists_groupChart g).choose
      mem_chart_source := fun g => (exists_groupChart g).choose_spec
      chart_mem_atlas := fun g => ⟨g, rfl⟩ }
  exact ChartedSpace.locallyPathConnectedSpace (lieSubmodule G) G

/-- A group is simply connected when its set of matrices is. -/
theorem simplyConnectedSpace_group (h : SimplyConnectedSpace (matrixSubmonoid G)) :
    SimplyConnectedSpace G := by
  let f : G → matrixSubmonoid G := fun g => ⟨toMatrix G g,
    Submonoid.mem_map.2 ⟨(g : Matrix.unitaryGroup n ℂ), g.2, rfl⟩⟩
  have hb : Function.Bijective f := ⟨fun a b hab => injective_toMatrix
      (congrArg (fun A : matrixSubmonoid G => (A : Matrix n n ℂ)) hab),
    fun A => (exists_toMatrix_eq A.2).imp fun g hg => Subtype.ext hg⟩
  have hc : Continuous (Equiv.ofBijective f hb) := continuous_toMatrix.subtype_mk _
  exact hc.homeoOfEquivCompactToT2.toHomotopyEquiv.simplyConnectedSpace

end ConjugationTwisting

end KTheory
