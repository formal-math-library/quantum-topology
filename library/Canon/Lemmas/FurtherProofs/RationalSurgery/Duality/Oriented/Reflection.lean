/-
Reflections reverse every orientation.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.Duality.OrientationGenerator
import Canon.Lemmas.FurtherProofs.RationalSurgery.Duality.Oriented.OpenEmbedding
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# Reflections reverse every orientation

A map which is in one global chart an affine map of negative determinant, and joins every point
to its image by a connected compact set, carries every orientation to the opposite one.  Hence
on the product of a manifold with the circle, the inversion of the circle reverses every
orientation of the product, without any assumption on the orientation of the factors.

## Main results

* `AlgebraicTopology.mapsOrientation_reverse_of_affine`.
* `AlgebraicTopology.mapsOrientation_reverse_prod_inv`.
-/

open Set Topology Module

noncomputable section

namespace FurtherProofs.RationalSurgery.AlgebraicTopology

open _root_.AlgebraicTopology
open FurtherProofs.RationalSurgery

variable {Y M : Type} [TopologicalSpace Y] [TopologicalSpace M] {n : ℕ}

/-- A map which is, in a global chart, affine of negative determinant and which joins each point
to its image by a connected compact set reverses every orientation. -/
theorem mapsOrientation_reverse_of_affine [T2Space Y] {O : singularChain Y n → Y → Prop}
    (hO : IsOrientation O) (hn : n ≠ 0) {π : Y → EuclideanSpace ℝ (Fin n)}
    (hπ : IsOpenEmbedding π) {r : C(Y, Y)} (hr : Function.Injective r)
    {A : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hA : ∀ y, π (r y) = A (π y)) (hdet : LinearMap.det A.linear < 0)
    (hK : ∀ y, ∃ K, IsCompact K ∧ IsPreconnected K ∧ y ∈ K ∧ r y ∈ K) :
    MapsOrientation r O fun z x => O (-z) x := by
  intro z y hz
  have : Nonempty Y := ⟨y⟩
  obtain ⟨K, hKc, hKp, hy, hry⟩ := hK y
  have hC := isOrientation_of_isLocalHomeomorph hπ.isLocalHomeomorph
  obtain ⟨w, hw⟩ := exists_isOrientedFundamentalChain hC hKc
  obtain ⟨zK, hzK⟩ := exists_isOrientedFundamentalChain hO hKc
  obtain ⟨m, hm⟩ := hw.exists_homologousRel_zsmul hC hn hKc hKp zK hzK.1
  have hsub : ∀ x ∈ K, Kᶜ ⊆ ({x}ᶜ : Set Y) := fun x hx =>
    compl_subset_compl.2 (singleton_subset_iff.2 hx)
  -- at `r y` both the opposite of the image of `w` and `w` represent the chart
  have h1 : IsOrientationCycleAt π (-singularChainPush n r w) (r y) :=
    (hw.2 y hy).neg_singularChainPush_of_eventually_of_det_neg
      (e' := hπ.toOpenPartialHomeomorph π) hr (mem_univ _) (fun _ _ => rfl)
      (Filter.Eventually.of_forall hA) hdet
  have h2 : HomologousRel {r y}ᶜ (m • -singularChainPush n r w) zK :=
    ((h1.homologousRel (hw.2 _ hry)).zsmul m).trans (hm.mono (hsub _ hry)).symm
  have h3 : HomologousRel {r y}ᶜ (singularChainPush n r z) (m • singularChainPush n r w) := by
    have h := ((hO.homologousRel hz (hzK.2 y hy)).trans
      (hm.mono (hsub y hy))).singularChainPush_compl hr
    rwa [image_singleton, map_zsmul] at h
  refine hO.of_homologousRel (hzK.2 _ hry) ?_
  rw [smul_neg] at h2
  exact h2.symm.trans h3.neg.symm

/-- A reversal of an orientation pulled back along an open embedding is a reversal on its
image. -/
theorem reverse_singularChainPush_of_isOpenEmbedding [T2Space M]
    {O : singularChain M n → M → Prop}
    (hO : IsOrientation O) {j : C(Y, M)} (hj : IsOpenEmbedding j) {s : C(Y, Y)} {r : C(M, M)}
    (hr : Function.Injective r) (hcomm : r.comp j = j.comp s)
    (h : MapsOrientation s (pullbackOrientation j O) fun z x => pullbackOrientation j O (-z) x)
    {z : singularChain M n} {y : Y} (hz : O z (j y)) :
    O (-singularChainPush n r z) (r (j y)) := by
  obtain ⟨N, hN, z', -, hz'⟩ := (hO.pullback hj.isLocalHomeomorph).exists_nhds y
  have hzy := hz' y (mem_of_mem_nhds hN)
  have hself := mapsOrientation_pullbackOrientation_self hO hj.injective
  have h1 := hself _ _ (h z' y hzy)
  rw [map_neg, ← singularChainPush_comp, ← hcomm, singularChainPush_comp] at h1
  have h2 : HomologousRel {r (j y)}ᶜ (singularChainPush n r z)
      (singularChainPush n r (singularChainPush n j z')) := by
    have h := (hO.homologousRel hz (hself _ _ hzy)).singularChainPush_compl hr
    rwa [image_singleton] at h
  have hrj : r (j y) = j (s y) := DFunLike.congr_fun hcomm y
  rw [hrj] at h2 ⊢
  exact hO.of_homologousRel h1 h2.neg.symm

variable {H : Type} [TopologicalSpace H] [T2Space H] {d : ℕ}
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) H]

/-- On the product with the circle, inversion of the circle reverses every orientation. -/
theorem mapsOrientation_reverse_prod_inv {O : singularChain (H × Circle) (d + 1) → H × Circle →
    Prop}
    (hO : IsOrientation O) :
    MapsOrientation ((ContinuousMap.id H).prodMap (Homeomorph.inv Circle : C(Circle, Circle))) O
      fun z x => O (-z) x := by
  rintro z ⟨h, θ⟩ hz
  -- an interval of length `2π` centred at `0` or `π` which covers `θ`
  obtain ⟨a, ha, t, ht, rfl⟩ : ∃ a : ℝ, (Circle.exp a)⁻¹ = Circle.exp a ∧
      ∃ t ∈ Ioo (a - Real.pi) (a + Real.pi), Circle.exp t = θ := by
    obtain ⟨t, ht, rfl⟩ := Circle.surjOn_exp_neg_pi_pi (mem_univ θ)
    rcases eq_or_lt_of_le ht.2 with h' | h'
    · subst h'
      exact ⟨Real.pi, by rw [← Circle.exp_neg, ← Circle.periodic_exp]; congr 1; ring, Real.pi,
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, rfl⟩
    · exact ⟨0, by simp, t, ⟨by linarith [ht.1], by linarith⟩, rfl⟩
  set I := Ioo (a - Real.pi) (a + Real.pi) with hI
  set V := (chartAt (EuclideanSpace ℝ (Fin d)) h).source
  have hrefl : ∀ u : I, 2 * a - (u : ℝ) ∈ I := fun u =>
    ⟨by linarith [u.2.2], by linarith [u.2.1]⟩
  let s : C(V × I, V × I) :=
    ⟨fun p => (p.1, ⟨2 * a - (p.2 : ℝ), hrefl p.2⟩), by fun_prop⟩
  let j : C(V × I, H × Circle) :=
    ⟨fun p => ((p.1 : H), Circle.exp (p.2 : ℝ)), by fun_prop⟩
  have hexp : IsOpenEmbedding fun u : I => Circle.exp (u : ℝ) :=
    (isLocalHomeomorph_circleExp.comp (isOpen_Ioo (a := a - Real.pi)
      (b := a + Real.pi)).isOpenEmbedding_subtypeVal.isLocalHomeomorph).isOpenEmbedding_of_injective
      fun u v huv => by
        obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 huv
        obtain ⟨hu1, hu2⟩ := u.2
        obtain ⟨hv1, hv2⟩ := v.2
        have hk1 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
        have hk2 : (-1 : ℝ) < k := by nlinarith [Real.pi_pos]
        have : k = 0 := by
          have e1 : k < 1 := by exact_mod_cast hk1
          have e2 : -1 < k := by exact_mod_cast hk2
          omega
        subst this
        exact Subtype.ext (by simpa using hk)
  have hj : IsOpenEmbedding j :=
    (chartAt (EuclideanSpace ℝ (Fin d)) h).open_source.isOpenEmbedding_subtypeVal.prodMap hexp
  let L : (EuclideanSpace ℝ (Fin d) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])
  let π : V × I → EuclideanSpace ℝ (Fin (d + 1)) := fun p =>
    L (chartAt (EuclideanSpace ℝ (Fin d)) h (p.1 : H), (p.2 : ℝ))
  have hπ : IsOpenEmbedding π :=
    L.toHomeomorph.isOpenEmbedding.comp
      ((chartAt (EuclideanSpace ℝ (Fin d)) h).isOpenEmbedding_restrict.prodMap
        isOpen_Ioo.isOpenEmbedding_subtypeVal)
  let R : (EuclideanSpace ℝ (Fin d) × ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) × ℝ) :=
    LinearMap.prodMap LinearMap.id (-LinearMap.id)
  let A : EuclideanSpace ℝ (Fin (d + 1)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    (L.toLinearEquiv.conj R).toAffineMap + AffineMap.const ℝ _ (L (0, 2 * a))
  have hdet : LinearMap.det A.linear < 0 := by
    have : A.linear = L.toLinearEquiv.conj R := by simp [A]
    rw [this, LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj]
    simp only [R, LinearMap.det_prodMap, LinearMap.det_id, one_mul]
    rw [← neg_one_smul ℝ (LinearMap.id : ℝ →ₗ[ℝ] ℝ), LinearMap.det_smul, LinearMap.det_id]
    simp
  have hA : ∀ p, π (s p) = A (π p) := fun p => by
    have : ((chartAt (EuclideanSpace ℝ (Fin d)) h (p.1 : H), 2 * a - (p.2 : ℝ)) :
        EuclideanSpace ℝ (Fin d) × ℝ) =
        R (chartAt (EuclideanSpace ℝ (Fin d)) h (p.1 : H), (p.2 : ℝ)) + (0, 2 * a) :=
      Prod.ext (by simp [R]) (by simp [R]; ring)
    show L (chartAt (EuclideanSpace ℝ (Fin d)) h (p.1 : H), 2 * a - (p.2 : ℝ)) = A (L _)
    rw [this, map_add]
    simp [A, LinearEquiv.conj_apply]
  have hK : ∀ p : V × I, ∃ K, IsCompact K ∧ IsPreconnected K ∧ p ∈ K ∧ s p ∈ K := by
    intro p
    have hmem : ∀ u : unitInterval,
        (1 - (u : ℝ)) * p.2 + (u : ℝ) * (2 * a - p.2) ∈ I := fun u =>
      (convex_Ioo _ _) p.2.2 (hrefl p.2) (by linarith [u.2.2]) u.2.1 (by ring)
    let γ : C(unitInterval, V × I) := ⟨fun u => (p.1, ⟨_, hmem u⟩), by fun_prop⟩
    exact ⟨range γ, isCompact_range γ.continuous, isPreconnected_range γ.continuous,
      ⟨0, Prod.ext rfl (Subtype.ext (by simp [γ]))⟩,
      ⟨1, Prod.ext rfl (Subtype.ext (by simp [γ, s]))⟩⟩
  have hs : Function.Injective s := fun p q hpq => by
    have h1 := congrArg Prod.fst hpq
    have h2 := congrArg (fun x => (x.2 : ℝ)) hpq
    exact Prod.ext h1 (Subtype.ext (by simpa [s] using h2))
  have hrev := mapsOrientation_reverse_of_affine (hO.pullback hj.isLocalHomeomorph)
    d.succ_ne_zero hπ hs hA hdet hK
  refine reverse_singularChainPush_of_isOpenEmbedding hO hj
    (y := (⟨h, mem_chart_source _ h⟩, ⟨t, ht⟩))
    ?_ ?_ hrev hz
  · exact Function.Injective.prodMap Function.injective_id (Homeomorph.inv Circle).injective
  · refine ContinuousMap.ext fun p => Prod.ext rfl ?_
    show (Circle.exp (p.2 : ℝ))⁻¹ = Circle.exp (2 * a - (p.2 : ℝ))
    rw [Circle.exp_sub, two_mul, Circle.exp_add]
    conv_rhs => rw [div_eq_mul_inv]
    have h2 : Circle.exp a * Circle.exp a = 1 := by
      rw [← mul_inv_cancel (Circle.exp a), ha]
    rw [h2, one_mul]

end FurtherProofs.RationalSurgery.AlgebraicTopology
