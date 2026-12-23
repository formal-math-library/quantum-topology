/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.AlcoveWalls
import Canon.Lemmas.KTheory.FHT.CartanField
import Canon.Lemmas.KTheory.FHT.LevelMonodromy
import Canon.Lemmas.KTheory.LoopMonodromy
import Canon.Lemmas.RootSystem.CorootMarks
import Canon.Lemmas.RootSystem.RootSum
import Canon.Lemmas.Verlinde.AlcoveComplex.Product

/-!
# The walls on the weights of the field over the Cartan algebra

The coroot of the wall of a highest root has the comarks as coordinates, and along it the
monodromy of a twisting of level `k` is `k` times the highest root.  So an element that induces
the reflection of a wall through a point of the alcove acts on the weights of the splitting classes
over the point as the reflection in that wall of the alcove at level `k`.

## Main definitions

* `LieStrata.wallCoroot`: the coroot of a wall.

## Main results

* `LieStrata.IsFactorFrame.coroot_wallForm`: it is the coroot.
* `LieStrata.IsFactorFrame.exists_monodromies`: the monodromies of a level.
* `LieStrata.IsFactorFrame.map_shift_eq_productWallMap`: the action of a wall.
-/

noncomputable section

open Module LieAlgebra LieAlgebra.IsKilling QuantumGroup Verlinde.AlcoveComplex
open scoped Matrix.Norms.L2Operator

namespace KTheory.CompactOperatorBundle

/-- **A monodromy is integral.** -/
theorem HasLoopMonodromy.exists_intCast {G X K P ι : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K] [TopologicalSpace P] [MulAction G P]
    [Fintype ι] {τ : CompactOperatorBundle G X K P} {a : (ι → ℝ) → G} {γ : ℝ → X} {ℓ : ι → ℝ}
    (h : τ.HasLoopMonodromy a γ ℓ) : ∃ ℓ' : ι → ℤ, ℓ = fun i => (ℓ' i : ℝ) := by
  classical
  obtain ⟨hγ, ⟨S⟩, hS⟩ := h
  obtain ⟨w, hw⟩ := τ.exists_act_eq (S.frame 0) (S.frame 1)
    (by rw [S.proj_frame 0 (by simp), S.proj_frame 1 (by simp), hγ])
  have hex : ∀ i, ∃ m : ℤ, ℓ i = (m : ℝ) := fun i => by
    have hi : (fun x => ((Pi.single i (1 : ℤ) : ι → ℤ) x : ℝ)) = Pi.single i (1 : ℝ) :=
      funext fun x => by rcases eq_or_ne x i with rfl | hx <;> simp [*]
    have he := hS S w hw.symm (Pi.single i 1)
    rw [← hi, S.rep_int 1 (by simp), S.rep_int 0 (by simp), OneMemClass.coe_one, mul_one,
      one_mul, hi] at he
    have hne : (w : K →L[ℂ] K) ≠ 0 := coe_unitary_ne_zero w
    conv_lhs at he => rw [← one_smul ℂ (w : K →L[ℂ] K)]
    have he' : Circle.exp (2 * Real.pi * ℓ i) = 1 := by
      refine Subtype.ext (smul_left_injective ℂ hne ?_)
      simpa [Pi.single_apply] using he.symm
    obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 he'
    exact ⟨m, mul_left_cancel₀ Real.two_pi_pos.ne' (hm.trans (mul_comm _ _))⟩
  choose ℓ' hℓ' using hex
  exact ⟨ℓ', funext hℓ'⟩

end KTheory.CompactOperatorBundle

namespace LieStrata

open KTheory

variable {J : Type*} {I : J → Type*} [∀ j, Fintype (I j)] [DecidableEq J]
  [∀ j, DecidableEq (I j)] (C : ∀ j, CartanDatum (I j))

/-- The coordinates of the coroot of a wall: a unit vector or, for `none`, the marks of the
coroot of the highest root of the factor. -/
def wallCoroot : (Σ j, Option (I j)) → (Σ j, I j) → ℤ
  | ⟨j, some i⟩ => Pi.single ⟨j, i⟩ 1
  | ⟨j, none⟩ => Function.extend (Sigma.mk j)
      (fun i => (C j).corootPairing (C j).highestRoot (Pi.single i 1)) 0

variable {C}

omit [DecidableEq J] [∀ j, DecidableEq (I j)] in
/-- A sum against coordinates supported in one factor is a sum over that factor. -/
theorem sum_extend_mul [Fintype J] {R : Type*} [CommRing R] (j : J) (v : I j → ℤ)
    (f : (Σ j, I j) → R) :
    ∑ x, ((Function.extend (Sigma.mk j) v 0 x : ℤ) : R) * f x = ∑ i, (v i : R) * f ⟨j, i⟩ := by
  refine (Fintype.sum_of_injective (Sigma.mk j) sigma_mk_injective _ _ (fun y hy => ?_)
    fun i => by rw [sigma_mk_injective.extend_apply]).symm
  simp [Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => hy ⟨i, hi⟩]

variable [Fintype J] {L : Type*} [LieRing L] [LieAlgebra ℂ L] [IsKilling ℂ L]
  [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L} {n : Type*} [Fintype n] [DecidableEq n]
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {B : LieAlgebra.Basis (Σ j, I j) H}
  {θ : L →ₛₗ[starRingEnd ℂ] L}

namespace IsFactorFrame

section

variable {S : Submonoid (Matrix n n ℂ)} (h : IsFactorFrame S φ C B θ)

include h

omit [DecidableEq J] [∀ j, DecidableEq (I j)] [IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- A highest root is a root. -/
theorem highestRoot_mem_roots (j : J) : (C j).highestRoot ∈ (C j).roots := by
  classical
  exact ((h.isFiniteType j).isGreatest_highestRoot (h.isIndecomposable j)).1

/-- **The coroot of a wall.** -/
theorem coroot_wallForm (w : Σ j, Option (I j)) :
    h.toIsCompactFrame.alcoveSystem.coroot (wallForm C w) =
      fun x => (wallCoroot C w x : ℝ) := by
  set Sys := h.toIsCompactFrame.alcoveSystem
  obtain ⟨j, (_ | i)⟩ := w
  · set θj := (C j).highestRoot
    have hθ := h.highestRoot_mem_roots j
    set c : (Σ j, I j) → ℝ := fun x => (wallCoroot C ⟨j, none⟩ x : ℝ)
    set α := wallForm C ⟨j, none⟩
    have hmem : α ∈ rootForms B := h.wallForm_mem_rootForms _
    have hroots : ∀ {β : Dual ℝ ((Σ j, I j) → ℝ)}, β ∈ rootForms B ↔
        ∃ j', ∃ γ ∈ (C j').roots,
          ∀ x, β x = ∑ i, x ⟨j', i⟩ * ((C j').toWeight γ i : ℝ) :=
      KTheory.ConjugationTwisting.mem_rootForms_iff_of_cartan h.toIsCompactFrame h.cartan_eq
        h.cartan_eq_zero
    -- the value of a root on the candidate
    have hc : ∀ {β : Dual ℝ ((Σ j, I j) → ℝ)} {γ : I j → ℤ},
        (∀ x, β x = ∑ i, x ⟨j, i⟩ * ((C j).toWeight γ i : ℝ)) →
        β c = ((C j).corootPairing θj ((C j).toWeight γ) : ℝ) := fun {β γ} hβ => by
      rw [hβ, CartanDatum.corootPairing_eq_sum_of_mem_roots _ hθ ((C j).toWeight γ), Int.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [c, wallCoroot, sigma_mk_injective.extend_apply]
      push_cast
      ring
    have hα : ∀ x, α x = ∑ i, x ⟨j, i⟩ * ((C j).toWeight θj i : ℝ) := fun x => by
      simp [α, θj, wallForm, mul_comm]
    have hα2 : α c = 2 := by
      rw [hc hα, CartanDatum.corootPairing_toWeight_self hθ]
      norm_num
    have hc0 : ∀ {β : Dual ℝ ((Σ j, I j) → ℝ)} {j' : J} {γ : I j' → ℤ}, j' ≠ j →
        (∀ x, β x = ∑ i, x ⟨j', i⟩ * ((C j').toWeight γ i : ℝ)) → β c = 0 :=
      fun {β j' γ} hne hβ => by
        rw [hβ]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hx : ¬ ∃ i', (⟨j, i'⟩ : Σ j, I j) = ⟨j', i⟩ := fun ⟨i', hi'⟩ =>
          hne (congrArg Sigma.fst hi').symm
        simp [c, wallCoroot, Function.extend_apply' _ _ _ hx]
    have hmaps : Set.MapsTo (preReflection α (Dual.eval ℝ _ c)) (rootForms B : Set _)
        (rootForms B) := by
      intro β hβ
      obtain ⟨j', γ, hγ, hβγ⟩ := hroots.1 hβ
      rcases eq_or_ne j' j with rfl | hne
      · refine hroots.2 ⟨j', _, CartanDatum.sub_corootPairing_smul_mem_roots hθ hγ, fun x => ?_⟩
        rw [preReflection_apply, Dual.eval_apply, hc hβγ, LinearMap.sub_apply,
          LinearMap.smul_apply, hβγ, hα, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [CartanDatum.toWeight_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        push_cast
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      · rw [preReflection_apply, Dual.eval_apply, hc0 hne hβγ, zero_smul, sub_zero]
        exact hβ
    have hmaps' : Set.MapsTo (preReflection α (Dual.eval ℝ _ (Sys.coroot α)))
        (rootForms B : Set _) (rootForms B) := fun β hβ => by
      have h1 := Sys.root_comp_mem _ (Sys.reflection_mem α hmem) β hβ
      refine SetLike.mem_coe.2 ?_
      convert h1 using 1
      · rfl
      ext x
      simp [preReflection_apply, reflection_apply]
      ring
    have heq := Dual.eq_of_preReflection_mapsTo' (rootForms B).finite_toSet
      (Submodule.subset_span hmem) (by rw [Dual.eval_apply, Sys.apply_coroot α hmem]) hmaps'
      (by rw [Dual.eval_apply, hα2]) hmaps
    refine sub_eq_zero.1 (Sys.eq_zero_of_simple fun i => ?_)
    have h1 := LinearMap.congr_fun heq ⟨Sys.simple i, Submodule.subset_span (Sys.simple_mem i)⟩
    simp only [LinearMap.dualMap_apply, Submodule.subtype_apply, Dual.eval_apply] at h1
    rw [map_sub, h1, sub_self]
  · have h1 : Sys.simple ⟨j, i⟩ = wallForm C ⟨j, some i⟩ :=
      LinearMap.ext (h.simple_eq j i)
    rw [← h1, Sys.coroot_simple]
    funext x
    rcases eq_or_ne x ⟨j, i⟩ with rfl | hx <;> simp [wallCoroot, *]

end

variable {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  (h : IsFactorFrame (matrixSubmonoid G) φ C B θ)

include h

variable [H.IsCartanSubalgebra] [LieModule.IsTriangularizable ℂ H L] {b : (rootSystem H).Base}
  {e : (Σ j, I j) ≃ ↥b.support} {K P : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] [Nontrivial K] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) K P}

/-- **The monodromies of a level**: along the coroot loops they are integral, and along the
coroot of a highest root the monodromy is the level times the highest root. -/
theorem exists_monodromies
    (hB : ∀ y, torusPoint B φ y = NormedSpace.exp (∑ x, y x •
      ((2 * Real.pi * Complex.I : ℂ) • φ ((rootSystem H).coroot (e x : H.root) : H))))
    {k : J → ℤ} (hk : ConjugationTwisting.HasLevel φ H C e τ k) :
    ∃ ℓ : (Σ j, I j) → (Σ j, I j) → ℤ,
      (∀ x, τ.HasLoopMonodromy h.toIsCompactFrame.torusElement
        (fun s => Conjugation.mk (h.toIsCompactFrame.torusElement (Pi.single x s)))
        fun y => (ℓ x y : ℝ)) ∧
      ∀ j, ∑ x, wallCoroot C ⟨j, none⟩ x • ℓ x =
        Function.extend (Sigma.mk j) (k j • (C j).toWeight (C j).highestRoot) 0 := by
  obtain ⟨a, ha, -, -, hmon⟩ := hk.exists_monodromy
  obtain rfl : a = h.toIsCompactFrame.torusElement := funext fun y => toMatrix_injective <| by
    rw [ha, h.toIsCompactFrame.toMatrix_torusElement, hB]
  choose ℓ₀ hsame hother hℓ₀ using hmon
  have hint : ∀ j i, ∃ ℓ' : (Σ j, I j) → ℤ, ℓ₀ j i = fun y => (ℓ' y : ℝ) := fun j i =>
    (hℓ₀ j i).exists_intCast
  choose ℓ hℓ using hint
  refine ⟨fun x => ℓ x.1 x.2, fun x => ?_, fun j => funext fun y => ?_⟩
  · convert hℓ x.1 x.2 ▸ hℓ₀ x.1 x.2 using 4
    congr 1
    exact Subsingleton.elim _ _
  have hθ := h.highestRoot_mem_roots j
  refine Int.cast_injective (α := ℝ) ?_
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
  rw [show wallCoroot C ⟨j, none⟩ = Function.extend (Sigma.mk j)
      (fun i => (C j).corootPairing (C j).highestRoot (Pi.single i 1)) 0 from rfl,
    sum_extend_mul j _ fun x => (ℓ x.1 x.2 y : ℝ)]
  simp only [fun i => (congrFun (hℓ j i) y).symm]
  obtain ⟨j', i'⟩ := y
  rcases eq_or_ne j' j with rfl | hne
  · rw [sigma_mk_injective.extend_apply, Pi.smul_apply, smul_eq_mul, Int.cast_mul]
    have hd : ((C j').d i' : ℝ) ≠ 0 := by exact_mod_cast ((C j').d_pos i').ne'
    have h1 := congrArg (fun z : ℤ => (z : ℝ))
      ((C j').corootPairing_simpleRoot_mul_rootNorm hθ i')
    rw [← CartanDatum.sum_corootPairing_single_mul_cartan _ hθ i'] at h1
    push_cast at h1
    simp only [hsame]
    rw [Finset.sum_mul] at h1
    rw [show ∑ i, ((C j').corootPairing (C j').highestRoot (Pi.single i 1) : ℝ) *
        ((k j' : ℝ) * ((C j').cartan i i' : ℝ) * ((C j').rootNorm (C j').highestRoot : ℝ) /
          (2 * ((C j').d i' : ℝ))) =
      (k j' : ℝ) / (2 * ((C j').d i' : ℝ)) * ∑ i,
        ((C j').corootPairing (C j').highestRoot (Pi.single i 1) : ℝ) *
          ((C j').cartan i i' : ℝ) * ((C j').rootNorm (C j').highestRoot : ℝ) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring, h1]
    field_simp
  · have hx : ¬ ∃ i, (⟨j, i⟩ : Σ j, I j) = ⟨j', i'⟩ := fun ⟨i, hi⟩ =>
      hne (congrArg Sigma.fst hi).symm
    simp [hother j _ j' hne, Function.extend_apply' _ _ _ hx]

omit [H.IsCartanSubalgebra] [LieModule.IsTriangularizable ℂ H L] in
/-- **A wall through a point of the alcove acts on the weights over the point as the reflection
in the wall at the level.** -/
theorem map_shift_eq_productWallMap
    {Λ : ((Σ j, I j) → ℝ) → τ.SplittingClass h.toIsCompactFrame.torusElement}
    (hΛ : CompactOperatorBundle.IsSplittingField
      (fun z => Conjugation.mk (h.toIsCompactFrame.torusElement z)) Set.univ Λ)
    {ℓ : (Σ j, I j) → (Σ j, I j) → ℤ}
    (hℓ : ∀ x, τ.HasLoopMonodromy h.toIsCompactFrame.torusElement
      (fun s => Conjugation.mk (h.toIsCompactFrame.torusElement (Pi.single x s)))
      fun y => (ℓ x y : ℝ))
    {k : J → ℤ} (hlevel : ∀ j, ∑ x, wallCoroot C ⟨j, none⟩ x • ℓ x =
      Function.extend (Sigma.mk j) (k j • (C j).toWeight (C j).highestRoot) 0)
    {x : (Σ j, I j) → ℝ} {w : Σ j, Option (I j)} (hw : w ∈ wallSet C x) {g : G}
    {A : ((Σ j, I j) → ℝ) ≃ₗ[ℝ] ((Σ j, I j) → ℝ)}
    (hAw : ∀ z, A z = z - wallForm C w z • fun y => (wallCoroot C w y : ℝ))
    {hg : ∀ y, h.toIsCompactFrame.torusElement (A y) =
      g * h.toIsCompactFrame.torusElement y * g⁻¹}
    {hA : ∀ m : (Σ j, I j) → ℤ, ∃ m' : (Σ j, I j) → ℤ,
      A.symm (fun i => (m i : ℝ)) = fun i => (m' i : ℝ)}
    (h0 : (Λ 0).map g A hg hA = Λ 0) (y : ∀ j, I j → ℤ) :
    ((Λ x).shift (Sigma.uncurry y)).map g A hg hA =
      (Λ x).shift (Sigma.uncurry (productWallMap C k w y)) := by
  classical
  obtain ⟨j, o⟩ := w
  obtain ⟨v, hv⟩ : ∃ v : I j → ℤ, ∀ z, wallForm C ⟨j, o⟩ z = ∑ i, (v i : ℝ) * z ⟨j, i⟩ := by
    rcases o with _ | i
    · exact ⟨(C j).toWeight (C j).highestRoot, fun z => by simp [wallForm]⟩
    · exact ⟨fun i' => (C j).cartan i' i, fun z => by simp [wallForm]⟩
  -- the linear part
  set c := wallCoroot C ⟨j, o⟩
  set μ : (Σ j, I j) → ℤ := Sigma.uncurry y
  set P₀ : ℤ := ∑ z, c z * μ z
  have h2 : wallForm C ⟨j, o⟩ (fun z => (c z : ℝ)) = 2 := by
    rw [← h.coroot_wallForm]
    exact h.toIsCompactFrame.alcoveSystem.apply_coroot _ (h.wallForm_mem_rootForms _)
  have hμ' : ∀ z, weightForm (μ - P₀ • Function.extend (Sigma.mk j) v 0) (A z) =
      weightForm μ z := fun z => by
    have hform : ∀ u, weightForm (μ - P₀ • Function.extend (Sigma.mk j) v 0) u =
        weightForm μ u - (P₀ : ℝ) * wallForm C ⟨j, o⟩ u := fun u => by
      simp only [weightForm_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub,
        Int.cast_mul, mul_sub, Finset.sum_sub_distrib, hv, ← sum_extend_mul j v u, Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)
    have hP : weightForm μ (fun u => (c u : ℝ)) = P₀ := by
      simp [weightForm_apply, P₀]
    rw [hform, hAw, map_sub, map_sub, map_smul, map_smul, hP, h2, smul_eq_mul, smul_eq_mul]
    ring
  -- the translation
  set m : (Σ j, I j) → ℤ := if o = none then c else 0
  have hm : A x + (fun z => (m z : ℝ)) = x := by
    rw [hAw, mem_wallSet.1 hw]
    rcases o with _ | i <;> · funext z; simp [m, c, wallLevel]
  rw [h.toIsCompactFrame.map_shift_cartanField τ hΛ hℓ h0 m x hμ', hm]
  refine congrArg (fun ν => (Λ x).shift ν) (funext fun z => ?_)
  obtain ⟨j', i'⟩ := z
  have hP₀ : P₀ = if o = none then (C j).corootPairing (C j).highestRoot (y j) else P₀ := by
    split_ifs with ho
    · subst ho
      rw [CartanDatum.corootPairing_eq_sum_of_mem_roots _ (h.highestRoot_mem_roots j) (y j)]
      refine (sum_extend_mul j _ μ).trans (Finset.sum_congr rfl fun i _ => ?_)
      rw [mul_comm]
      rfl
    · rfl
  rcases o with _ | i
  · simp only [if_true] at hP₀
    have hvθ : v = (C j).toWeight (C j).highestRoot := funext fun i => by
      have h1 := hv (Pi.single ⟨j, i⟩ 1)
      simp [wallForm, Pi.single_apply, sigma_mk_injective.eq_iff] at h1
      exact_mod_cast h1.symm
    simp only [m, if_true, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, c, hlevel]
    rcases eq_or_ne j' j with rfl | hne
    · simp only [sigma_mk_injective.extend_apply, hP₀, hvθ, Sigma.uncurry, productWallMap,
        Function.update_self, wallMap, wallValue, wallRoot, μ, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, CartanDatum.toWeight_neg, Pi.neg_apply]
      ring
    · have hx : ¬ ∃ i, (⟨j, i⟩ : Σ j, I j) = ⟨j', i'⟩ := fun ⟨i, hi⟩ =>
        hne (congrArg Sigma.fst hi).symm
      simp [Function.extend_apply' _ _ _ hx, Sigma.uncurry, productWallMap,
        Function.update_of_ne hne, μ]
  · have hvi : v = (C j).toWeight (Pi.single i 1) := funext fun i₁ => by
      have h1 := hv (Pi.single ⟨j, i₁⟩ 1)
      simp [wallForm, Pi.single_apply, sigma_mk_injective.eq_iff] at h1
      rw [CartanDatum.toWeight_single, CartanDatum.simpleRoot]
      exact_mod_cast h1.symm
    have hP : P₀ = y j i := by
      simp [P₀, c, μ, wallCoroot, Pi.single_apply, Sigma.uncurry]
    simp only [m, reduceCtorEq, if_false, zero_smul, Finset.sum_const_zero, add_zero,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hP]
    rcases eq_or_ne j' j with rfl | hne
    · simp [sigma_mk_injective.extend_apply, hvi, Sigma.uncurry, productWallMap, wallMap,
        wallValue, wallRoot, μ]
    · have hx : ¬ ∃ i, (⟨j, i⟩ : Σ j, I j) = ⟨j', i'⟩ := fun ⟨i, hi⟩ =>
        hne (congrArg Sigma.fst hi).symm
      simp [Function.extend_apply' _ _ _ hx, Sigma.uncurry, productWallMap,
        Function.update_of_ne hne, μ]

end IsFactorFrame

end LieStrata
