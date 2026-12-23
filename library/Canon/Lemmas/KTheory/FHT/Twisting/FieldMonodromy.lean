/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.CartanField
import Canon.Lemmas.KTheory.FHT.Twisting.InvariantForm
import Canon.Lemmas.KTheory.FHT.Twisting.LoopField

/-!
# The monodromy of splittings over the alcove

Let a twisting of a compact group have a continuous family of splittings over the closed alcove
such that the stabiliser of each point moves its class by the weight of an invariant form `F`.
The translates of the alcove by the Weyl group and the lattice carry classes that agree where
they meet, and these make up one field on the coordinates of the torus, so that the loop of each
unit vector has as monodromy the row of `F`.

## Main results

* `LieStrata.IsCompactFrame.hasLoopMonodromy_of_alcoveSplitting`: the monodromy.
-/

open LieStrata Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LieStrata

namespace IsCompactFrame

open KTheory CompactOperatorBundle

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℂ L]
  [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {b : LieAlgebra.Basis ι H} {θ : L →ₛₗ[starRingEnd ℂ] L}
  (hF : IsCompactFrame (matrixSubmonoid G) φ b θ)
  {K P : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [Nontrivial K] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) K P}

include hF

/-- Elements with one automorphism of the coordinates translate the classes alike. -/
theorem map_eq_map_of_conj {g g' : G} {A A' : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)}
    {hg : ∀ y, hF.torusElement (A y) = g * hF.torusElement y * g⁻¹}
    {hA : ∀ m : ι → ℤ, ∃ m' : ι → ℤ, A.symm (fun i => (m i : ℝ)) = fun i => (m' i : ℝ)}
    {hg' : ∀ y, hF.torusElement (A' y) = g' * hF.torusElement y * g'⁻¹}
    {hA' : ∀ m : ι → ℤ, ∃ m' : ι → ℤ, A'.symm (fun i => (m i : ℝ)) = fun i => (m' i : ℝ)}
    (h : ∀ x, toMatrix G g * torusDir b φ x * (toMatrix G g).adjugate = torusDir b φ (A x))
    (h' : ∀ x, toMatrix G g' * torusDir b φ x * (toMatrix G g').adjugate = torusDir b φ (A' x))
    (he : A = A') (C : τ.SplittingClass hF.torusElement) :
    C.map g A hg hA = C.map g' A' hg' hA' := by
  subst he
  obtain ⟨v, rfl⟩ := hF.exists_eq_mul_torusElement h h'
  exact SplittingClass.map_mul_torus v hF.torusElement_add C

variable {F : LinearMap.BilinForm ℝ (ι → ℝ)}

/-- **The monodromy of a twisting from its splittings over the alcove.** -/
theorem hasLoopMonodromy_of_alcoveSplitting (hsymm : ∀ x y, F x y = F y x)
    (hint : ∀ x y, IsIntegral x → IsIntegral y → ∃ z : ℤ, F x y = z)
    (hFr : ∀ al ∈ rootForms b, ∃ q : ℤ, ∀ x, F x (corootOf b θ al) = q * al x)
    (S : hF.alcoveSystem.alcove → τ.TorusSplitting hF.torusElement) (hS : IsContinuousFamily S)
    (hpt : ∀ a, (S a).point = Conjugation.mk (hF.torusElement a))
    (hstab : ∀ a : hF.alcoveSystem.alcove,
      ∀ A ∈ hF.alcoveSystem.stabilizerGroup (a : ι → ℝ), ∃ g hg hA,
      (∀ x, toMatrix G g * torusDir b φ x * (toMatrix G g).adjugate = torusDir b φ (A x)) ∧
      ∀ μ : ι → ℤ, (∀ y, weightForm μ y = F ((a : ι → ℝ) - A (a : ι → ℝ)) y) →
        (TorusSplitting.map g A hg hA (S a)).toClass = ((S a).shift μ).toClass)
    (i : ι) :
    HasLoopMonodromy τ hF.torusElement
      (fun s => Conjugation.mk (hF.torusElement (Pi.single i s)))
      fun j => F (Pi.single i 1) (Pi.single j 1) := by
  classical
  let W := hF.alcoveSystem.weyl
  have : Finite W := hF.alcoveSystem.finite_weyl.to_subtype
  let c : (ι → ℝ) → Conjugation G := fun z => Conjugation.mk (hF.torusElement z)
  have hc : Continuous c := hF.continuous_torusElement
  have hfix : ∀ z y, hF.torusElement y • c z = c z := fun z y => by
    show Conjugation.mk (hF.torusElement y * hF.torusElement z * (hF.torusElement y)⁻¹) = _
    rw [← hF.torusElement_add, add_comm, hF.torusElement_add, mul_inv_cancel_right]
  have hsingle : ∀ j : ι, (fun k => ((Pi.single j (1 : ℤ) : ι → ℤ) k : ℝ)) = Pi.single j 1 :=
    fun j => funext fun k => by rcases eq_or_ne k j with rfl | h <;> simp [*]
  have hcast : ∀ m : ι → ℤ, IsIntegral fun k => (m k : ℝ) := fun m k => ⟨m k, rfl⟩
  -- the weights of the lattice
  have hwt : ∀ x, IsIntegral x → ∃ μ : ι → ℤ, ∀ y, weightForm μ y = F x y := fun x hx => by
    choose μ hμ using fun j => hint x (Pi.single j 1) hx (hsingle j ▸ hcast _)
    refine ⟨μ, LinearMap.congr_fun (LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_)⟩
    simp [weightForm_single, hμ]
  choose ν hν using fun m : ι → ℤ => hwt _ (hcast m)
  -- one field through the classes over the alcove
  have h0 : (0 : ι → ℝ) ∈ hF.alcoveSystem.alcove := ⟨fun i => by simp, fun β _ => by simp⟩
  let C : (ι → ℝ) → τ.SplittingClass hF.torusElement := fun z =>
    if h : z ∈ hF.alcoveSystem.alcove then (S ⟨z, h⟩).toClass else (S ⟨0, h0⟩).toClass
  have hC : ∀ a : hF.alcoveSystem.alcove, C a = (S a).toClass := fun a => dif_pos a.2
  have hCfield : IsSplittingField c hF.alcoveSystem.alcove C :=
    ⟨fun z hz => by rw [hC ⟨z, hz⟩, SplittingClass.point_toClass, hpt],
      fun z _ => ⟨_, S, self_mem_nhdsWithin, hS, fun a => (hC a).symm⟩⟩
  obtain ⟨Λ, hΛ, hΛ₀⟩ := exists_isSplittingField hF.continuous_torusElement hF.torusElement_add
    hF.torusElement_intCast hc hfix (hCfield.point_eq 0 h0)
  have hΛC : ∀ a : hF.alcoveSystem.alcove, Λ a = (S a).toClass := fun a =>
    ((hΛ.mono (subset_univ _)).eqOn hF.alcoveSystem.convex_alcove.isPreconnected hCfield h0
      hΛ₀ a.2).trans (hC a)
  -- its translates
  have hany : ∀ ω : W, ∃ g : G, ∀ x,
      toMatrix G g * torusDir b φ x * (toMatrix G g).adjugate = torusDir b φ (ω.1 x) := fun ω => by
    obtain ⟨M, hM, hMA⟩ := ω.2
    obtain ⟨g, rfl⟩ := exists_toMatrix_eq hM
    exact ⟨g, hMA⟩
  choose γ hγ using hany
  let cand : W → (ι → ℤ) → (ι → ℝ) → τ.SplittingClass hF.torusElement := fun ω m z =>
    ((Λ (ω.1.symm (z - fun k => (m k : ℝ)))).map (γ ω) ω.1 (hF.torusElement_apply_eq (hγ ω))
      (hF.exists_symm_intCast ω.2)).shift (-ν m)
  have hper : ∀ z (m : ι → ℤ), c (z - fun k => (m k : ℝ)) = c z := fun z m => by
    conv_rhs => rw [← sub_add_cancel z fun k => (m k : ℝ)]
    show _ = Conjugation.mk (hF.torusElement _)
    rw [hF.torusElement_add, hF.torusElement_intCast, mul_one]
  have hex : ∀ ω m, ∃ d, ∀ z, (Λ z).shift d = cand ω m z := fun ω m => by
    have hw := hΛ.comp (f := fun z => ω.1.symm (z - fun k => (m k : ℝ))) (s' := univ)
      (ω.1.symm.toLinearMap.continuous_of_finiteDimensional.comp
        (continuous_id.sub continuous_const)).continuousOn (mapsTo_univ _ _)
    have hmap := (hw.map (g := γ ω) (A := ω.1) (hg := hF.torusElement_apply_eq (hγ ω))
      (hA := hF.exists_symm_intCast ω.2)).shift (-ν m)
    have hcd : IsSplittingField c univ (cand ω m) := ⟨fun z hz => (hmap.point_eq z hz).trans (by
      show Conjugation.mk (γ ω * hF.torusElement _ * (γ ω)⁻¹) = _
      rw [← hF.torusElement_apply_eq (hγ ω), LinearEquiv.apply_symm_apply]
      exact hper z m), hmap.exists_family⟩
    obtain ⟨d, hd⟩ := hΛ.exists_shift_eq isPreconnected_univ hcd
    exact ⟨d, fun z => hd z trivial⟩
  choose δ hδ using hex
  -- they agree where the translates of the alcove meet
  let cell : W × (ι → ℤ) → Set (ι → ℝ) := fun p =>
    (fun z => p.1.1.symm (z - fun k => (p.2 k : ℝ))) ⁻¹' hF.alcoveSystem.alcove
  have hmeet : ∀ p q, ∀ z ∈ cell p, z ∈ cell q → δ p.1 p.2 = δ q.1 q.2 := by
    rintro ⟨ω, m⟩ ⟨ω', m'⟩ z hz hz'
    simp only [cell, mem_preimage] at hz hz'
    set x : ι → ℝ := fun k => (m k : ℝ)
    set x' : ι → ℝ := fun k => (m' k : ℝ)
    have hBw : (ω⁻¹ * ω' : W).1 (ω'.1.symm (z - x')) = ω.1.symm (z - x') := by
      show ω.1.symm (ω'.1 (ω'.1.symm (z - x'))) = _
      rw [LinearEquiv.apply_symm_apply]
    have hd : IsIntegral (ω.1.symm (x' - x)) :=
      hF.alcoveSystem.apply_integral _ (inv_mem ω.2) _ ((hcast m').sub (hcast m))
    obtain ⟨heq, hmem⟩ := hF.alcoveSystem.eq_and_mem_of_mem_alcove (ω⁻¹ * ω' : W).2 hz' hz (by
      rw [hBw, ← map_sub, sub_sub_sub_cancel_left, ← neg_sub, map_neg]
      exact hd.neg)
    obtain ⟨g, hg, hgA, hgc, hgμ⟩ := hstab ⟨_, hz'⟩ _ hmem
    obtain ⟨μ, hμ⟩ := hwt _ hd
    have hkey : (Λ (ω'.1.symm (z - x'))).map g _ hg hgA = (Λ (ω'.1.symm (z - x'))).shift μ := by
      rw [hΛC ⟨_, hz'⟩, SplittingClass.map_toClass, SplittingClass.shift_toClass]
      refine hgμ μ fun y => (hμ y).trans ?_
      show F _ y = F (ω'.1.symm (z - x') - (ω⁻¹ * ω' : W).1 (ω'.1.symm (z - x'))) y
      rw [hBw, heq, ← map_sub, sub_sub_sub_cancel_left]
    have hμ' : ∀ y, weightForm (ν m' - ν m) (ω.1 y) = weightForm μ y := fun y => by
      have h := hF.form_apply_apply hsymm hFr ω.2 (ω.1.symm (x' - x)) y
      rw [LinearEquiv.apply_symm_apply] at h
      rw [hμ, ← h, map_sub, LinearMap.sub_apply, ← hν, ← hν]
      simp [weightForm_apply, mul_sub, Finset.sum_sub_distrib]
    have hconj : ∀ y, toMatrix G (γ ω * g) * torusDir b φ y * (toMatrix G (γ ω * g)).adjugate =
        torusDir b φ (((ω⁻¹ * ω' : W).1.trans ω.1) y) := fun y => by
      show toMatrix G (γ ω) * toMatrix G g * torusDir b φ y *
        (toMatrix G (γ ω) * toMatrix G g).adjugate = _
      rw [LinearEquiv.trans_apply, ← hγ ω, ← hgc, Matrix.adjugate_mul_distrib]
      simp only [mul_assoc]
    refine (Λ z).shift_injective ?_
    show (Λ z).shift (δ ω m) = (Λ z).shift (δ ω' m')
    rw [hδ, hδ]
    simp only [cand]
    rw [← hF.map_eq_map_of_conj (hA := hF.exists_symm_intCast (mul_mem ω.2 (ω⁻¹ * ω' : W).2))
        (hg := hF.torusElement_apply_eq hconj) hconj (hγ ω')
        (LinearEquiv.ext fun y => ω.1.apply_symm_apply _),
      ← SplittingClass.map_map (g := g) (hg := hg) (hA := hgA)
        (hg' := hF.torusElement_apply_eq (hγ ω)) (hA' := hF.exists_symm_intCast ω.2), hkey,
      SplittingClass.map_shift _ hμ', SplittingClass.shift_shift, ← heq]
    congr 1
    abel
  -- all translates along the segment differ by the same weight
  set seg := (fun s : ℝ => (Pi.single i s : ι → ℝ)) '' Icc 0 1
  have hσ : Continuous fun s : ℝ => (Pi.single i s : ι → ℝ) :=
    continuous_single (A := fun _ : ι => ℝ) i
  have hseg : IsCompact seg := isCompact_Icc.image hσ
  have hclosed : ∀ p, IsClosed (cell p) := fun p =>
    hF.alcoveSystem.isCompact_alcove.isClosed.preimage
      (p.1.1.symm.toLinearMap.continuous_of_finiteDimensional.comp
        (continuous_id.sub continuous_const))
  have hfin : {p | (cell p ∩ seg).Nonempty}.Finite := by
    have hK : IsCompact (⋃ ω : W, (fun q : (ι → ℝ) × (ι → ℝ) => q.1 - ω.1 q.2) ''
        (seg ×ˢ hF.alcoveSystem.alcove)) :=
      isCompact_iUnion fun ω => (hseg.prod hF.alcoveSystem.isCompact_alcove).image
        (continuous_fst.sub
          (ω.1.toLinearMap.continuous_of_finiteDimensional.comp continuous_snd))
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    refine (finite_univ.prod (finite_Icc (fun _ : ι => -⌈R⌉) fun _ => ⌈R⌉)).subset ?_
    rintro ⟨ω, m⟩ ⟨z, hz, hzs⟩
    have hb : ∀ j, |m j| ≤ ⌈R⌉ := fun j => by
      have h := (norm_le_pi_norm (fun k => (m k : ℝ)) j).trans
        (hR _ (mem_iUnion.2 ⟨ω, (z, _), ⟨hzs, hz⟩, by simp⟩))
      rw [Real.norm_eq_abs] at h
      exact_mod_cast h.trans (Int.le_ceil R)
    exact ⟨mem_univ _, fun j => (abs_le.1 (hb j)).1, fun j => (abs_le.1 (hb j)).2⟩
  have hcover : ∀ z, ∃ p, z ∈ cell p := fun z => by
    obtain ⟨A, hA, m, hm, ha⟩ := hF.alcoveSystem.exists_mem_alcove z
    obtain ⟨m', hm'⟩ : ∃ m' : ι → ℤ, A.symm m = fun k => (m' k : ℝ) :=
      ⟨_, funext fun k => (hF.alcoveSystem.apply_integral _ (inv_mem hA) m hm k).choose_spec⟩
    refine ⟨(⟨A⁻¹, inv_mem hA⟩, m'), ?_⟩
    show A (z - fun k => (m' k : ℝ)) ∈ hF.alcoveSystem.alcove
    rwa [map_sub, ← hm', A.apply_symm_apply]
  set e : ι → ℤ := Pi.single i 1
  have he0 : (0 : ι → ℝ) ∈ cell (1, 0) := by
    simpa [cell, ← Pi.zero_def, LinearEquiv.one_eq_refl] using h0
  have he1 : (Pi.single i 1 : ι → ℝ) ∈ cell (1, e) := by simpa [cell, e, hsingle] using h0
  have heq : δ 1 e = δ 1 0 := by
    by_contra hne
    let T : Prop → Set (W × (ι → ℤ)) := fun v =>
      {p | (cell p ∩ seg).Nonempty ∧ (δ p.1 p.2 = δ 1 0 ↔ v)}
    have hT : ∀ v, IsClosed (⋃ p ∈ T v, cell p) := fun v =>
      (hfin.subset fun p hp => hp.1).isClosed_biUnion fun p _ => hclosed p
    obtain ⟨z, -, hz, hz'⟩ := isPreconnected_closed_iff.1
      (isPreconnected_Icc.image _ hσ.continuousOn) _ _ (hT True) (hT False)
      (fun z hz => by
        obtain ⟨p, hp⟩ := hcover z
        by_cases h : δ p.1 p.2 = δ 1 0
        · exact Or.inl (mem_biUnion (x := p) ⟨⟨z, hp, hz⟩, iff_true_intro h⟩ hp)
        · exact Or.inr (mem_biUnion (x := p) ⟨⟨z, hp, hz⟩, iff_false_intro h⟩ hp))
      ⟨0, ⟨0, left_mem_Icc.2 zero_le_one, Pi.single_zero i⟩, mem_biUnion (x := (1, 0))
        ⟨⟨0, he0, 0, left_mem_Icc.2 zero_le_one, Pi.single_zero i⟩, iff_true_intro rfl⟩ he0⟩
      ⟨_, mem_image_of_mem _ (right_mem_Icc.2 zero_le_one), mem_biUnion (x := (1, e))
        ⟨⟨_, he1, mem_image_of_mem _ (right_mem_Icc.2 zero_le_one)⟩, iff_false_intro hne⟩ he1⟩
    obtain ⟨p, ⟨-, hp⟩, hzp⟩ := mem_iUnion₂.1 hz
    obtain ⟨q, ⟨-, hq⟩, hzq⟩ := mem_iUnion₂.1 hz'
    exact hq.1 ((hmeet p q z hzp hzq).symm.trans (hp.2 trivial))
  -- once round the loop
  have hν0 : ν 0 = 0 := weightForm_injective <| LinearMap.ext fun y => by
    rw [hν, weightForm_zero, show (fun k => ((0 : ι → ℤ) k : ℝ)) = (0 : ι → ℝ) from
      funext fun k => Int.cast_zero, map_zero]
  have hz1 := hδ 1 e (Pi.single i 1)
  have hz0 := hδ 1 0 0
  simp only [cand, hν0, neg_zero, SplittingClass.shift_zero, e, hsingle, sub_self, map_zero,
    Pi.zero_apply, Int.cast_zero] at hz1 hz0
  rw [show (fun _ : ι => (0 : ℝ)) = 0 from rfl, sub_zero, map_zero] at hz0
  rw [heq, ← hz0, SplittingClass.shift_shift] at hz1
  have hl : Λ (Pi.single i 1) = (Λ 0).shift (-ν e) := by
    simpa using congrArg (SplittingClass.shift (-δ 1 0)) hz1
  have hmon := (hΛ.comp hσ.continuousOn (mapsTo_univ _ (Icc 0 1))).hasLoopMonodromy
    (show c (Pi.single i 1) = c (Pi.single i 0) by
      rw [Pi.single_zero, ← hper (Pi.single i 1) e, hsingle, sub_self]) (ℓ := ν e)
    (by rw [Pi.single_zero]; exact hl)
  convert hmon using 2 with j
  rw [← weightForm_single (ν e) j, hν, hsingle]

end IsCompactFrame

end LieStrata
