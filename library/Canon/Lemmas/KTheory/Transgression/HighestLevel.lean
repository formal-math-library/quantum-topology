/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.CartanField
import Canon.Lemmas.KTheory.FHT.LevelMonodromy
import Canon.Lemmas.KTheory.FHT.Twisting.LoopField
import Canon.Lemmas.RootSystem.CorootMarks

/-!
# The level of a twisting on the coroots of the highest roots

The monodromies of a twisting of a simply connected compact group along the loops of its maximal
torus are a bilinear form on the lattice of the coroots.  The group acts by conjugation on the
twisting, so that the form is invariant under the Weyl group, and on each simple factor it is a
multiple of the basic form.  The factor of proportionality is read on the circle of the coroot of
the highest root, which turns along its own loop.

## Main results

* `Supplements.exists_latticeMonodromy`: the form and its invariance.
* `Supplements.exp_highestCoroot`: the circle of the coroot of the highest root.
* `Supplements.hasLevel_of_highestCircles`: the level.
-/

noncomputable section

open LieStrata KTheory KTheory.CompactOperatorBundle KTheory.ConjugationTwisting LieAlgebra
  LieAlgebra.IsKilling QuantumGroup Set
open scoped Matrix.Norms.L2Operator

namespace Supplements

section Circle

variable {G X K P ι : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [Nontrivial K] [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G X K P}
  {a : (ι → ℝ) → G} {γ : ℝ → X}

/-- A splitting for a torus gives one for the circle of an element of the lattice. -/
def circleSplitting (S : LoopSplitting τ a γ) (m : ι → ℤ) :
    LoopSplitting τ (fun y : Unit → ℝ => a fun i => y () * m i) γ where
  frame := S.frame
  continuous_frame := S.continuous_frame
  proj_frame := S.proj_frame
  rep s y := S.rep s fun i => y () * m i
  continuous_rep v := (S.continuous_rep v).comp
    (f := fun q : ℝ × (Unit → ℝ) => (q.1, fun i => q.2 () * (m i : ℝ))) (by fun_prop)
    fun q hq => ⟨hq.1, trivial⟩
  rep_add s hs y y' := by
    rw [← S.rep_add s hs]
    exact congrArg (S.rep s) (funext fun i => add_mul _ _ _)
  rep_int s hs k := by
    rw [← S.rep_int s hs fun i => k () * m i]
    exact congrArg (S.rep s) (funext fun i => by push_cast; rfl)
  smul_frame s hs y := S.smul_frame s hs _

/-- **The monodromy of a circle of the torus**: it is the value of the monodromy of the torus at the
element of the lattice. -/
theorem sum_mul_eq_of_circle [Fintype ι] {ℓ m : ι → ℤ} {k : ℤ}
    (h : τ.HasLoopMonodromy a γ fun i => (ℓ i : ℝ))
    (hk : ∀ (S : LoopSplitting τ (fun y : Unit → ℝ => a fun i => y () * m i) γ)
      (w : unitary (K →L[ℂ] K)), S.frame 1 = τ.act (S.frame 0) w → ∀ y : Unit → ℝ,
        (w : K →L[ℂ] K) * S.rep 1 y =
          (Circle.exp (2 * Real.pi * (k * y ())) : ℂ) • ((S.rep 0 y : K →L[ℂ] K) * w)) :
    ∑ i, m i * ℓ i = k := by
  obtain ⟨hγ, ⟨S⟩, hS⟩ := h
  obtain ⟨w, hw⟩ := τ.exists_act_eq (S.frame 0) (S.frame 1)
    (by rw [S.proj_frame 0 (by simp), S.proj_frame 1 (by simp), hγ])
  have h0 : ((∑ i, m i * ℓ i - k : ℤ) : ℝ) = 0 := by
    refine eq_zero_of_forall_circleExp_eq_one _ fun t => ?_
    have he := (hS S w hw.symm fun i => t * m i).symm.trans
      (hk (circleSplitting S m) w hw.symm fun _ => t)
    have hne : (S.rep 0 (fun i => t * m i) : K →L[ℂ] K) * (w : K →L[ℂ] K) ≠ 0 :=
      coe_unitary_ne_zero (S.rep 0 (fun i => t * m i) * w)
    replace he := Subtype.ext (smul_left_injective ℂ hne he)
    rw [show 2 * Real.pi * (((∑ i, m i * ℓ i - k : ℤ) : ℝ) * t) =
      2 * Real.pi * ∑ i, (ℓ i : ℝ) * (t * m i) - 2 * Real.pi * (k * t) by
        push_cast
        rw [sub_mul, mul_sub, Finset.sum_mul]
        congr 2
        exact Finset.sum_congr rfl fun i _ => by ring, Circle.exp_sub, he, div_self']
  exact sub_eq_zero.1 (by exact_mod_cast h0)

end Circle

section Frame

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℂ L] [IsKilling ℂ L]
  [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L} {n : Type*} [Fintype n] [DecidableEq n]
  {G : Subgroup (Matrix.unitaryGroup n ℂ)} {φ : L →ₗ[ℂ] Matrix n n ℂ} {b : LieAlgebra.Basis ι H}
  {θ : L →ₛₗ[starRingEnd ℂ] L} (hF : IsCompactFrame (matrixSubmonoid G) φ b θ)
  {K P : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
  [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G (Conjugation G) K P)

/-- **The monodromies along the loops of the torus** depend additively on the loop, and the Weyl
group preserves them. -/
theorem exists_latticeMonodromy :
    ∃ ν : (ι → ℤ) →+ (ι → ℤ),
      (∀ m, τ.HasLoopMonodromy hF.torusElement
        (fun s => Conjugation.mk (hF.torusElement fun i => s * m i)) fun i => (ν m i : ℝ)) ∧
      ∀ A ∈ hF.torusNormalizer, ∀ m m' : ι → ℤ,
        A (fun i => (m i : ℝ)) = (fun i => (m' i : ℝ)) →
          ∀ y, weightForm (ν m') (A y) = weightForm (ν m) y := by
  obtain ⟨Λ, hΛ, hfix⟩ := hF.exists_cartanField τ
  set c : (ι → ℝ) → Conjugation G := fun z => Conjugation.mk (hF.torusElement z)
  have hper : ∀ z (m : ι → ℤ), c (z + fun i => (m i : ℝ)) = c z := fun z m => by
    show Conjugation.mk (hF.torusElement _) = _
    rw [hF.torusElement_add, hF.torusElement_intCast, mul_one]
  have hex : ∀ m : ι → ℤ, ∃ δ : ι → ℤ, ∀ z,
      Λ (z + fun i => (m i : ℝ)) = (Λ z).shift (-δ) := fun m => by
    obtain ⟨δ, hδ⟩ := hΛ.exists_apply_eq_shift isPreconnected_univ
      (w := fun z => z + fun i => (m i : ℝ))
      (continuous_id.add continuous_const).continuousOn (mapsTo_univ _ _) fun z _ => hper z m
    exact ⟨-δ, fun z => by rw [neg_neg, hδ z trivial]⟩
  choose δ hδ using hex
  have hδ0 : ∀ m : ι → ℤ, Λ (fun i => (m i : ℝ)) = (Λ 0).shift (-δ m) := fun m => by
    rw [← hδ, zero_add]
  have hinj : ∀ {μ μ' : ι → ℤ}, (Λ 0).shift (-μ) = (Λ 0).shift (-μ') → μ = μ' := fun h =>
    neg_injective ((Λ 0).shift_injective h)
  have hadd : ∀ m m', δ (m + m') = δ m + δ m' := fun m m' => hinj <| by
    rw [← hδ0, neg_add, ← SplittingClass.shift_shift, ← hδ0 m', ← hδ m]
    exact congrArg Λ (funext fun i => by simp [add_comm (m i : ℝ)])
  refine ⟨AddMonoidHom.mk' δ hadd, fun m => ?_, fun A hA m m' hAm y => ?_⟩
  · have hσ : Continuous fun s : ℝ => fun i => s * (m i : ℝ) := by fun_prop
    refine (hΛ.comp hσ.continuousOn (mapsTo_univ _ (Icc 0 1))).hasLoopMonodromy ?_ ?_
    · simpa [← Pi.zero_def] using hper 0 m
    · simpa [← Pi.zero_def] using hδ0 m
  · obtain ⟨M, hM, hMA⟩ := hA
    obtain ⟨g, rfl⟩ := exists_toMatrix_eq hM
    have hg := hF.torusElement_apply_eq hMA
    have hA' := hF.exists_symm_intCast ⟨_, hM, hMA⟩
    obtain ⟨μ, hμ⟩ := exists_weightForm_eq hA' (-δ m)
    obtain ⟨f₀, hf⟩ := hΛ.exists_map_eq_shift (w := fun z => A z) (hg := hg) (hA := hA')
      isPreconnected_univ A.toLinearMap.continuous_of_finiteDimensional.continuousOn
      (mapsTo_univ _ _) fun z _ => by
        show Conjugation.mk (hF.torusElement (A z)) = _
        rw [hg]
        rfl
    have hf0 : f₀ = 0 := (Λ 0).shift_injective <| by
      have h := hf 0 trivial 0 0 fun y => by simp [weightForm_apply]
      rw [SplittingClass.shift_zero, hfix g A hg hA' hMA, zero_add, map_zero] at h
      exact h.symm.trans (SplittingClass.shift_zero _).symm
    have h1 := hf 0 trivial _ _ hμ
    have h2 := hf (fun i => (m i : ℝ)) trivial 0 0 fun y => by simp [weightForm_apply]
    rw [SplittingClass.shift_zero, hAm, hδ0, hδ0, h1, hf0, map_zero, zero_add, add_zero,
      SplittingClass.shift_zero] at h2
    have h3 := hμ y
    rw [(Λ 0).shift_injective h2] at h3
    simpa [weightForm_apply] using h3

/-- **The form of the monodromies on the simple coroots** is determined by its values on the
diagonal. -/
theorem two_mul_latticeMonodromy {ν : (ι → ℤ) →+ (ι → ℤ)}
    (hν : ∀ A ∈ hF.torusNormalizer, ∀ m m' : ι → ℤ,
      A (fun i => (m i : ℝ)) = (fun i => (m' i : ℝ)) →
        ∀ y, weightForm (ν m') (A y) = weightForm (ν m) y) (p q : ι) :
    2 * ν (Pi.single p 1) q = b.A p q * ν (Pi.single p 1) p ∧
      2 * ν (Pi.single p 1) q = b.A q p * ν (Pi.single q 1) q := by
  have key : ∀ r, b.A r q * ν (Pi.single p 1) r + b.A r p * ν (Pi.single r 1) q =
      b.A r p * b.A r q * ν (Pi.single r 1) r := fun r => by
    let S := hF.alcoveSystem
    let R := Module.reflection (S.apply_coroot _ (S.simple_mem r))
    have hR : ∀ i, R (Pi.single i 1) = Pi.single i 1 - (b.A r i : ℝ) • Pi.single r 1 := fun i => by
      rw [Module.reflection_apply, S.coroot_simple r]
      show _ - rootForm b (Pi.single r 1) (Pi.single i 1) • _ = _
      rw [rootForm_single]
      simp [Pi.single_apply]
    have hcast : ∀ i, (fun j => ((Pi.single i (1 : ℤ) : ι → ℤ) j : ℝ)) = Pi.single i 1 :=
      fun i => funext fun j => by rcases eq_or_ne j i with rfl | h <;> simp [*]
    have h := hν R (S.reflection_mem _ (S.simple_mem r)) (Pi.single p 1)
      (Pi.single p 1 - b.A r p • Pi.single r 1) (by
        rw [hcast, hR, ← hcast p, ← hcast r]
        exact funext fun j => by simp) (Pi.single q 1)
    rw [hR, map_sub, map_smul, weightForm_single, weightForm_single, weightForm_single, map_sub,
      map_zsmul] at h
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h
    have h' : ν (Pi.single p 1) q - b.A r p * ν (Pi.single r 1) q -
        b.A r q * (ν (Pi.single p 1) r - b.A r p * ν (Pi.single r 1) r) = ν (Pi.single p 1) q := by
      exact_mod_cast h
    linear_combination -h'
  have hp := key p
  have hq := key q
  rw [b.A_diag_eq_two_of_field] at hp hq
  exact ⟨by linarith, by linarith⟩

end Frame

/-- On an indecomposable datum the integers that make the transposed Cartan matrix symmetric are
inverse to the symmetrizers. -/
theorem exists_mul_d_eq {I : Type*} [Fintype I] {C : CartanDatum I} (hC : C.IsIndecomposable)
    {D : I → ℤ} (hD : ∀ i i', D i * C.cartan i' i = D i' * C.cartan i i') :
    ∃ c : ℤ, ∀ i, D i * C.d i = c := by
  classical
  obtain ⟨⟨i₀⟩, hind⟩ := hC
  refine ⟨D i₀ * C.d i₀, fun i => ?_⟩
  have hS := hind (Finset.univ.filter fun i => D i * C.d i = D i₀ * C.d i₀) ⟨i₀, by simp⟩
    fun i hi l hl => ?_
  · have hi := Finset.mem_univ i
    rw [← hS] at hi
    exact (Finset.mem_filter.1 hi).2
  · by_contra hne
    refine hl (Finset.mem_filter.2 ⟨Finset.mem_univ l, ?_⟩)
    have hd : (C.d i : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (C.d_pos i).ne'
    rw [← (Finset.mem_filter.1 hi).2]
    refine mul_right_cancel₀ (mul_ne_zero hd hne) ?_
    linear_combination (-(C.d l : ℤ) * C.d i) * hD i l - (D i * C.d i) * C.symm i l

/-- A sum over the entries of a combination of unit vectors. -/
theorem sum_sum_single_smul {ι κ M : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [AddCommGroup M]
    (f : ι → κ) (c : ι → ℤ) (F : κ → M) :
    ∑ x, (∑ i, c i • (Pi.single (f i) 1 : κ → ℤ)) x • F x = ∑ i, c i • F (f i) := by
  simp only [Finset.sum_apply, Pi.smul_apply, Finset.sum_smul, smul_eq_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by simp [Pi.single_apply, ite_smul]

section Level

variable {n : Type*} [Fintype n] [DecidableEq n] {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  [IsKilling ℂ L] [FiniteDimensional ℂ L] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable ℂ H L] {b : (rootSystem H).Base} {J : Type*} [Fintype J]
  {I : J → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] {C : ∀ j, CartanDatum (I j)}
  {e : (Σ j, I j) ≃ ↥b.support} {K P : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] [Nontrivial K] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) K P} {k : J → ℤ}

/-- The circle of the coroot of the highest root of a factor in the coordinates of the maximal
torus. -/
theorem exp_highestCoroot [DecidableEq J] {a : ((Σ j, I j) → ℝ) → G}
    (ha : ∀ y, toMatrix G (a y) = NormedSpace.exp (∑ x, y x •
      ((2 * Real.pi * Complex.I : ℂ) • φ ((rootSystem H).coroot (e x : H.root) : H))))
    (j : J) (s : ℝ) :
    toMatrix G (a fun x =>
      s * (∑ i, ((C j).comark i : ℤ) • Pi.single ⟨j, i⟩ 1 : (Σ j, I j) → ℤ) x) =
      NormedSpace.exp ((2 * Real.pi * s * Complex.I : ℂ) •
        φ (∑ i, ((C j).comark i : ℂ) • (rootSystem H).coroot (e ⟨j, i⟩ : H.root) : H)) := by
  set m : (Σ j, I j) → ℤ := ∑ i, ((C j).comark i : ℤ) • Pi.single ⟨j, i⟩ 1 with hm
  rw [ha]
  refine congrArg NormedSpace.exp ?_
  have h3 := sum_sum_single_smul (fun i : I j => (⟨j, i⟩ : Σ j, I j))
    (fun i => ((C j).comark i : ℤ)) fun x => φ ((rootSystem H).coroot (e x : H.root) : H)
  calc _ = (2 * Real.pi * s * Complex.I : ℂ) •
        ∑ x, m x • φ ((rootSystem H).coroot (e x : H.root) : H) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Int.cast_smul_eq_zsmul ℂ, ← Complex.coe_smul, smul_smul, smul_smul]
        congr 1
        push_cast
        ring
    _ = _ := by
        rw [hm, h3, AddSubmonoidClass.coe_finsetSum, map_sum]
        refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
        rw [← Int.cast_smul_eq_zsmul ℂ, Int.cast_natCast]
        exact (map_smul φ _ _).symm

/-- **The level of a twisting is read on the coroots of the highest roots**: a twisting of a simply
connected compact group has level `k` when for each factor `j` the circle of the coroot of the
highest root has monodromy `2 * k j` along its own loop. -/
theorem hasLevel_of_highestCircles
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ) (hC : IsFactorDecomposition H b C e)
    (hT : ∀ x, (2 * Real.pi * Complex.I : ℂ) •
      φ ((rootSystem H).coroot (e x : H.root) : H) ∈ Gauge.lieAlgebra (matrixSubmonoid G))
    (h : ∀ (j : J) (c : ℝ → G),
      (∀ s : ℝ, toMatrix G (c s) = NormedSpace.exp ((2 * Real.pi * s * Complex.I : ℂ) •
        φ (∑ i, ((C j).comark i : ℂ) • (rootSystem H).coroot (e ⟨j, i⟩ : H.root) : H))) →
      ∀ (S : LoopSplitting τ (fun y : Unit → ℝ => c (y ())) fun s => Conjugation.mk (c s))
        (w : unitary (K →L[ℂ] K)), S.frame 1 = τ.act (S.frame 0) w → ∀ y : Unit → ℝ,
          (w : K →L[ℂ] K) * S.rep 1 y =
            (Circle.exp (2 * Real.pi * (2 * k j * y ())) : ℂ) • ((S.rep 0 y : K →L[ℂ] K) * w)) :
    HasLevel φ H C e τ k := by
  classical
  obtain ⟨B, σ, hB, hpt⟩ := IsAdaptedDecomposition.exists_isFactorFrame ⟨hC, hT⟩ hG
  have hF := hB.toIsCompactFrame
  have ha : ∀ y, toMatrix G (hF.torusElement y) = NormedSpace.exp (∑ x, y x •
      ((2 * Real.pi * Complex.I : ℂ) • φ ((rootSystem H).coroot (e x : H.root) : H))) := fun y =>
    (hF.toMatrix_torusElement y).trans (hpt y)
  obtain ⟨ν, hν, hW⟩ := exists_latticeMonodromy hF τ
  have hN := two_mul_latticeMonodromy hF hW
  set N : (Σ j, I j) → (Σ j, I j) → ℤ := fun p q => ν (Pi.single p 1) q
  have hN₁ (j : J) (i i' : I j) :
      2 * N ⟨j, i⟩ ⟨j, i'⟩ = (C j).cartan i i' * N ⟨j, i'⟩ ⟨j, i'⟩ := by
    rw [← hB.cartan_eq]
    exact (hN ⟨j, i⟩ ⟨j, i'⟩).2
  have hN₂ (j : J) (i i' : I j) :
      2 * N ⟨j, i⟩ ⟨j, i'⟩ = (C j).cartan i' i * N ⟨j, i⟩ ⟨j, i⟩ := by
    rw [← hB.cartan_eq]
    exact (hN ⟨j, i⟩ ⟨j, i'⟩).1
  have hc (j : J) (i : I j) :
      N ⟨j, i⟩ ⟨j, i⟩ * (C j).d i = k j * (C j).rootNorm (C j).highestRoot := by
    obtain ⟨c, hc⟩ := exists_mul_d_eq (hC.isIndecomposable j) (D := fun i => N ⟨j, i⟩ ⟨j, i⟩)
      fun i i' => by rw [mul_comm, ← hN₂, hN₁, mul_comm]
    rw [hc]
    -- the coroot of the highest root
    set m : (Σ j, I j) → ℤ := ∑ i, ((C j).comark i : ℤ) • Pi.single ⟨j, i⟩ 1 with hm
    have hθ := ((hC.isFiniteType j).isGreatest_highestRoot (hC.isIndecomposable j)).1
    have h1 : ∑ x, m x * ν m x = 2 * k j := sum_mul_eq_of_circle (hν m) fun S w hw y => by
      rw [h j (fun s => hF.torusElement fun x => s * m x) (exp_highestCoroot ha j) S w hw y]
      push_cast
      rfl
    have h2 : ∀ l, ν m ⟨j, l⟩ * (C j).rootNorm (C j).highestRoot =
        c * (C j).toWeight (C j).highestRoot l := fun l => by
      have h3 : 2 * ν m ⟨j, l⟩ = (C j).corootPairing (C j).highestRoot ((C j).simpleRoot l) *
          N ⟨j, l⟩ ⟨j, l⟩ := by
        rw [← (C j).sum_corootPairing_single_mul_cartan hθ, Finset.sum_mul, hm, map_sum,
          Finset.sum_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_zsmul, Pi.smul_apply, smul_eq_mul, mul_left_comm, hN₁, (C j).comark_cast, mul_assoc]
      have h4 := (C j).corootPairing_simpleRoot_mul_rootNorm hθ l
      have h5 := hc l
      refine mul_left_cancel₀ (two_ne_zero (α := ℤ)) ?_
      linear_combination (C j).rootNorm (C j).highestRoot * h3 + N ⟨j, l⟩ ⟨j, l⟩ * h4 +
        2 * (C j).toWeight (C j).highestRoot l * h5
    have h3 := sum_sum_single_smul (fun i : I j => (⟨j, i⟩ : Σ j, I j))
      (fun i => ((C j).comark i : ℤ)) (ν m)
    have h4 := (C j).sum_corootPairing_single_mul_toWeight hθ
    simp only [smul_eq_mul] at h3
    rw [← hm, h1] at h3
    refine mul_left_cancel₀ (two_ne_zero (α := ℤ)) ?_
    rw [← mul_assoc, h3, Finset.sum_mul, mul_comm 2 c, ← h4, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [mul_assoc, h2, (C j).comark_cast]; ring
  refine hasLevel_of_monodromies hG hC ha fun j i => ⟨fun x => N ⟨j, i⟩ x, fun i' => ?_,
    fun j' hj i' => ?_, ?_⟩
  · rw [eq_div_iff (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 ((C j).d_pos i').ne'))]
    have h1 : N ⟨j, i⟩ ⟨j, i'⟩ * (2 * (C j).d i') =
        k j * (C j).cartan i i' * (C j).rootNorm (C j).highestRoot := by
      linear_combination (C j).d i' * hN₁ j i i' + (C j).cartan i i' * hc j i'
    show (N ⟨j, i⟩ ⟨j, i'⟩ : ℝ) * _ = _
    exact_mod_cast h1
  · have h1 := (hN ⟨j, i⟩ ⟨j', i'⟩).1
    rw [hB.cartan_eq_zero j j' i i' hj.symm, zero_mul] at h1
    exact Int.cast_eq_zero.2 ((mul_eq_zero.1 h1).resolve_left two_ne_zero)
  · convert hν (Pi.single ⟨j, i⟩ 1) using 4 with s
    funext x
    rcases eq_or_ne x ⟨j, i⟩ with rfl | hx <;> simp [*]

end Level

end Supplements
