/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.EquivariantSplitting.TorusForm
import Canon.Lemmas.OblomkovRozansky.RootOperators
import Mathlib.RingTheory.Artinian.Module

/-!
# The unipotent radicals act unipotently

Conjugation by a diagonal matrix with decreasing powers of `τ` multiplies the entry `i j` of an
upper triangular matrix by `τ ^ (j - i)`, so it extends to `τ = 0`, where only the diagonal is left.
The order in `τ` of the translates of a vector by the diagonal matrix gives a filtration by
subrepresentations on whose quotients the unipotent radicals act trivially.

## Main definitions

* `FurtherNotions.orderStep`: the steps of this filtration.

## Main results

* `FurtherNotions.exists_isUnipotentFiltration`: a factorization of finite rank has a filtration that is
  raised by the corrections and by the unipotent radicals.
-/

noncomputable section

open MatrixFactorization FurtherTheory.EquivariantSplitting

namespace FurtherNotions

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

/-- The upper triangular matrix with the entry `i j` multiplied by `τ ^ (j - i)`. -/
def scaleMat (τ : ℂ) : borelSubgroup n →* Matrix (Fin n) (Fin n) ℂ where
  toFun b := Matrix.of fun i j => τ ^ (j.val - i.val) * borelMat n b i j
  map_one' := by
    ext i j
    rcases eq_or_ne i j with rfl | h
    · simp
    · simp [h]
  map_mul' b c := by
    ext i j
    rw [Matrix.of_apply, map_mul, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.of_apply, Matrix.of_apply]
    rcases lt_or_ge k i with h | h
    · rw [borelMat_of_lt b h]
      simp
    rcases lt_or_ge j k with h' | h'
    · rw [borelMat_of_lt c h']
      simp
    · rw [mul_mul_mul_comm, ← pow_add]
      congr 2
      have h1 : i.val ≤ k.val := h
      have h2 : k.val ≤ j.val := h'
      omega

/-- The upper triangular matrix with the entry `i j` multiplied by `τ ^ (j - i)`, in the Borel
subgroup. -/
def scaleBorel (τ : ℂ) : borelSubgroup n →* borelSubgroup n :=
  (scaleMat τ).toHomUnits.codRestrict _ fun b _ _ h =>
    mul_eq_zero_of_right _ (borelMat_of_lt b h)

theorem borelMat_scaleBorel (τ : ℂ) (b : borelSubgroup n) (i j : Fin n) :
    borelMat n (scaleBorel τ b) i j = τ ^ (j.val - i.val) * borelMat n b i j :=
  rfl

/-- The element of `G × B^ℓ × T_sc` with the entries `i j` multiplied by `τ ^ (j - i)`. -/
def scaleGroup (τ : ℂ) (h : EquivGroup G n ℓ) : EquivGroup G n ℓ :=
  (h.1, fun k => scaleBorel τ (h.2.1 k), h.2.2)

/-- The diagonal matrices with decreasing powers of `τ`. -/
def scaleTorus (G : Type) [Group G] (n ℓ : ℕ) (τ : ℂˣ) : EquivGroup G n ℓ :=
  strongIncl G n ℓ (1, fun _ i => (τ ^ i.val)⁻¹, 1)

theorem scaleTorus_mul (τ : ℂˣ) (h : EquivGroup G n ℓ) :
    scaleTorus G n ℓ τ * h = scaleGroup τ h * scaleTorus G n ℓ τ := by
  refine Prod.ext ((one_mul _).trans (mul_one _).symm) (Prod.ext (funext fun k => Subtype.ext
    (Units.ext ?_)) ((one_mul _).trans (mul_one _).symm))
  show borelMat n (borelDiag _ * h.2.1 k) = borelMat n (scaleBorel τ (h.2.1 k) * borelDiag _)
  rw [map_mul, map_mul, borelMat_borelDiag]
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, borelMat_scaleBorel]
  rcases lt_or_ge j i with hij | hij
  · rw [borelMat_of_lt _ hij]
    simp
  · have h1 : (τ : ℂ) ^ j.val = τ ^ (j.val - i.val) * τ ^ i.val := by
      rw [← pow_add, Nat.sub_add_cancel hij]
    have h2 : (τ : ℂ) ≠ 0 := τ.ne_zero
    simp only [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, h1]
    field_simp

theorem scaleGroup_zero (a : Root n ℓ) (t : ℂ) :
    scaleGroup 0 (rootSubgroup (G := G) a t) = 1 := by
  refine Prod.ext rfl (Prod.ext (funext fun k => Subtype.ext (Units.ext ?_)) rfl)
  show borelMat n (scaleBorel 0 _) = borelMat n 1
  ext i j
  rw [borelMat_scaleBorel, borelMat_rootSubgroup, map_one]
  rcases lt_trichotomy i j with h | rfl | h
  · have h1 : j.val - i.val ≠ 0 := Nat.sub_ne_zero_of_lt h
    rw [zero_pow h1, zero_mul, Matrix.one_apply_ne h.ne]
  · have h1 : rootMat a k i i = 0 := by
      rw [rootMat]
      split_ifs
      · exact Matrix.single_apply_of_ne _ _ _ _ _ fun h => a.row_lt_col.ne (h.1.trans h.2.symm)
      · rfl
    simp [h1]
  · have h1 : rootMat a k i j = 0 := by
      rw [rootMat]
      split_ifs
      · refine Matrix.single_apply_of_ne _ _ _ _ _ fun h' => ?_
        have := a.row_lt_col
        rw [h'.1, h'.2] at this
        exact this.not_gt h
      · rfl
    simp [h1, h.ne']

omit [Group G] in
/-- The elements `scaleGroup τ h` depend regularly on `τ`. -/
theorem comp_scaleGroup_mem (h : EquivGroup G n ℓ) {f : EquivGroup G n ℓ → ℂ}
    (hf : f ∈ equivGroupRing R₀ n ℓ) : (fun τ => f (scaleGroup τ h)) ∈ polyRing := by
  refine comp_mem_of_generators (ψ := fun τ => scaleGroup τ h)
    (fun a _ => polyRing.algebraMap_mem (a h.1)) (fun k i j => ?_) (fun k i => ?_)
    (fun f _ => polyRing.algebraMap_mem (f h.2.2)) hf
  · exact polyRing.mul_mem (polyRing.pow_mem id_mem_polyRing _) (polyRing.algebraMap_mem _)
  · convert polyRing.algebraMap_mem (borelMat n (h.2.1 k) i i)⁻¹ using 1
    funext τ
    show (borelMat n (scaleBorel τ (h.2.1 k)) i i)⁻¹ = _
    rw [borelMat_scaleBorel, Nat.sub_self, pow_zero, one_mul]
    rfl

section Step

variable {W : Type*} [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ (EquivGroup G n ℓ) W}

variable (ρ) in
/-- The vectors whose translates by `scaleTorus` have order at least `m` in `τ`. -/
def orderStep (m : ℤ) : Submodule ℂ W where
  carrier := {w | ∃ f ∈ regularMaps polyRing W,
    ∀ τ : ℂˣ, ρ (scaleTorus G n ℓ τ) w = (τ : ℂ) ^ m • f τ}
  add_mem' := by
    rintro w w' ⟨f, hf, e⟩ ⟨f', hf', e'⟩
    exact ⟨f + f', add_mem hf hf', fun τ => by rw [map_add, e, e', Pi.add_apply, smul_add]⟩
  zero_mem' := ⟨0, Submodule.zero_mem _, fun τ => by simp⟩
  smul_mem' := by
    rintro c w ⟨f, hf, e⟩
    exact ⟨c • f, Submodule.smul_mem _ c hf, fun τ => by
      rw [map_smul, e, Pi.smul_apply, smul_comm]⟩

theorem orderStep_add_le (m : ℤ) (k : ℕ) : orderStep ρ (m + k) ≤ orderStep ρ m := by
  rintro w ⟨f, hf, e⟩
  refine ⟨fun τ => τ ^ k • f τ, smul_mem_regularMaps (polyRing.pow_mem id_mem_polyRing k) hf,
    fun τ => ?_⟩
  rw [e, zpow_add₀ τ.ne_zero, zpow_natCast, mul_smul]

theorem orderStep_anti : Antitone (orderStep ρ) := fun m m' h => by
  obtain ⟨k, rfl⟩ := Int.le.dest h
  exact orderStep_add_le m k

/-- An operator with regular values applied to a regular map. -/
theorem apply_mem_regularMaps {Z : Type*} {R : Subalgebra ℂ (Z → ℂ)} {L : Z → W →ₗ[ℂ] W}
    (hL : ∀ w, (fun z => L z w) ∈ regularMaps R W) {f : Z → W} (hf : f ∈ regularMaps R W) :
    (fun z => L z (f z)) ∈ regularMaps R W :=
  regularMaps_induction (P := fun f => (fun z => L z (f z)) ∈ regularMaps R W) hf
    (fun a ha v => by simpa using smul_mem_regularMaps ha (hL v))
    fun f g hf hg => by simpa [Pi.add_def] using add_mem hf hg

theorem rep_mem_orderStep (hρ : IsRationalRep R₀ ρ) {m : ℤ} (h : EquivGroup G n ℓ) {w : W}
    (hw : w ∈ orderStep ρ m) : ρ h w ∈ orderStep ρ m := by
  obtain ⟨f, hf, e⟩ := hw
  refine ⟨fun τ => ρ (scaleGroup τ h) (f τ), apply_mem_regularMaps (fun w =>
    comp_mem_regularMaps (fun τ => scaleGroup τ h) (fun _ => comp_scaleGroup_mem h) (hρ w)) hf,
    fun τ => ?_⟩
  rw [← Module.End.mul_apply, ← map_mul, scaleTorus_mul, map_mul, Module.End.mul_apply, e, map_smul]

/-- A regular map that vanishes at `0` is divisible by the variable. -/
theorem exists_eq_smul {f : ℂ → W} (hf : f ∈ regularMaps polyRing W) :
    ∃ g ∈ regularMaps polyRing W, ∀ τ, f τ = f 0 + τ • g τ := by
  refine regularMaps_induction (P := fun f => ∃ g ∈ regularMaps polyRing W, ∀ τ,
    f τ = f 0 + τ • g τ) hf (fun a ha v => ?_) ?_
  · suffices h : ∃ b ∈ polyRing, ∀ τ, a τ = a 0 + τ * b τ by
      obtain ⟨b, hb, e⟩ := h
      exact ⟨fun τ => b τ • v, smul_vec_mem_regularMaps hb v, fun τ => by
        show a τ • v = a 0 • v + τ • b τ • v
        rw [e τ, add_smul, mul_smul]⟩
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨1, polyRing.one_mem, fun τ => by simp⟩
    | algebraMap c => exact ⟨0, polyRing.zero_mem, fun τ => by simp [Pi.algebraMap_apply]⟩
    | add x y _ _ hx hy =>
      obtain ⟨b, hb, e⟩ := hx
      obtain ⟨b', hb', e'⟩ := hy
      exact ⟨b + b', polyRing.add_mem hb hb', fun τ => by
        simp only [Pi.add_apply]
        rw [e, e']
        ring⟩
    | mul x y hx' _ hx hy =>
      obtain ⟨b, hb, e⟩ := hx
      obtain ⟨b', hb', e'⟩ := hy
      exact ⟨x * b' + y 0 • b, polyRing.add_mem (polyRing.mul_mem hx' hb')
        (polyRing.smul_mem hb _), fun τ => by
          simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
          linear_combination x τ * e' τ + y 0 * e τ⟩
  · rintro f f' ⟨g, hg, e⟩ ⟨g', hg', e'⟩
    refine ⟨g + g', add_mem hg hg', fun τ => ?_⟩
    simp only [Pi.add_apply]
    rw [e, e', smul_add]
    abel

/-- The root subgroups act trivially on the quotients. -/
theorem rootSubgroup_sub_mem_orderStep (hρ : IsRationalRep R₀ ρ) {m : ℤ} (a : Root n ℓ) (t : ℂ)
    {w : W} (hw : w ∈ orderStep ρ m) : ρ (rootSubgroup a t) w - w ∈ orderStep ρ (m + 1) := by
  obtain ⟨f, hf, e⟩ := hw
  have h1 : (fun τ => ρ (scaleGroup τ (rootSubgroup a t)) (f τ) - f τ) ∈ regularMaps polyRing W :=
    sub_mem (apply_mem_regularMaps (fun w => comp_mem_regularMaps
      (fun τ => scaleGroup τ (rootSubgroup a t)) (fun _ => comp_scaleGroup_mem _) (hρ w)) hf) hf
  obtain ⟨g, hg, e'⟩ := exists_eq_smul h1
  refine ⟨g, hg, fun τ => ?_⟩
  rw [map_sub, ← Module.End.mul_apply, ← map_mul, scaleTorus_mul, map_mul, Module.End.mul_apply, e,
    map_smul, ← smul_sub, e', scaleGroup_zero, map_one, Module.End.one_apply, sub_self, zero_add,
    zpow_add₀ τ.ne_zero, zpow_one, mul_smul]

/-- A regular function on the torus has a pole of finite order at `τ = 0`. -/
theorem exists_scaleTorus_eq {f : EquivGroup G n ℓ → ℂ} (hf : f ∈ equivGroupRing R₀ n ℓ) :
    ∃ N : ℕ, ∃ p ∈ polyRing, ∀ τ : ℂˣ, (τ : ℂ) ^ N * f (scaleTorus G n ℓ τ) = p τ := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨a, -, rfl⟩ | ⟨⟨k, i, j⟩, rfl⟩) | ⟨⟨k, i⟩, rfl⟩) | hx
    · exact ⟨0, _, polyRing.algebraMap_mem (a 1), fun τ => by
        rw [pow_zero, one_mul]
        rfl⟩
    · refine ⟨i, _, polyRing.algebraMap_mem (if i = j then 1 else 0), fun τ => ?_⟩
      show (τ : ℂ) ^ i.val * borelMat n (borelDiag _) i j = if i = j then 1 else 0
      rw [borelMat_borelDiag, Matrix.diagonal_apply]
      split_ifs <;> simp
    · refine ⟨0, _, polyRing.pow_mem id_mem_polyRing i, fun τ => ?_⟩
      show (τ : ℂ) ^ 0 * (borelMat n (borelDiag _) i i)⁻¹ = τ ^ i.val
      rw [borelMat_borelDiag]
      simp
    · refine ⟨0, 1, polyRing.one_mem, fun τ => ?_⟩
      rcases hx with rfl | rfl | rfl | rfl <;> simp [scaleTorus, strongIncl]
  | algebraMap c => exact ⟨0, _, polyRing.algebraMap_mem c, fun τ => by
      rw [pow_zero, one_mul]
      rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨N, p, hp, e⟩ := hx
    obtain ⟨M, q, hq, e'⟩ := hy
    refine ⟨N + M, fun τ => τ ^ M * p τ + τ ^ N * q τ, polyRing.add_mem
      (polyRing.mul_mem (polyRing.pow_mem id_mem_polyRing M) hp)
      (polyRing.mul_mem (polyRing.pow_mem id_mem_polyRing N) hq), fun τ => ?_⟩
    show (τ : ℂ) ^ (N + M) * (x (scaleTorus G n ℓ τ) + y (scaleTorus G n ℓ τ)) =
      τ ^ M * p τ + τ ^ N * q τ
    rw [← e, ← e']
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨N, p, hp, e⟩ := hx
    obtain ⟨M, q, hq, e'⟩ := hy
    refine ⟨N + M, p * q, polyRing.mul_mem hp hq, fun τ => ?_⟩
    rw [Pi.mul_apply, Pi.mul_apply, ← e, ← e']
    ring

theorem exists_mem_orderStep (hρ : IsRationalRep R₀ ρ) (w : W) : ∃ m, w ∈ orderStep ρ m := by
  suffices h : ∀ f ∈ regularMaps (equivGroupRing R₀ n ℓ) W, ∃ N : ℕ, ∃ p ∈ regularMaps polyRing W,
      ∀ τ : ℂˣ, (τ : ℂ) ^ N • f (scaleTorus G n ℓ τ) = p τ by
    obtain ⟨N, p, hp, e⟩ := h _ (hρ w)
    exact ⟨-N, p, hp, fun τ => by
      rw [← e, smul_smul, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ τ.ne_zero),
        one_smul]⟩
  intro f hf
  refine regularMaps_induction (P := fun f => ∃ N : ℕ, ∃ p ∈ regularMaps polyRing W,
    ∀ τ : ℂˣ, (τ : ℂ) ^ N • f (scaleTorus G n ℓ τ) = p τ) hf (fun a ha v => ?_) ?_
  · obtain ⟨N, p, hp, e⟩ := exists_scaleTorus_eq ha
    exact ⟨N, _, smul_vec_mem_regularMaps hp v, fun τ => by
      rw [smul_smul, e]⟩
  · rintro f f' ⟨N, p, hp, e⟩ ⟨M, q, hq, e'⟩
    refine ⟨N + M, fun τ => τ ^ M • p τ + τ ^ N • q τ, add_mem
      (smul_mem_regularMaps (polyRing.pow_mem id_mem_polyRing M) hp)
      (smul_mem_regularMaps (polyRing.pow_mem id_mem_polyRing N) hq), fun τ => ?_⟩
    show (τ : ℂ) ^ (N + M) • (f (scaleTorus G n ℓ τ) + f' (scaleTorus G n ℓ τ)) =
      (τ : ℂ) ^ M • p τ + (τ : ℂ) ^ N • q τ
    rw [← e, ← e', smul_add, smul_smul, smul_smul, ← pow_add, ← pow_add, add_comm M]

theorem map_mem_orderStep {L : W →ₗ[ℂ] W} (hL : ∀ h w, L (ρ h w) = ρ h (L w)) {m : ℤ} {w : W}
    (hw : w ∈ orderStep ρ m) : L w ∈ orderStep ρ m := by
  obtain ⟨f, hf, e⟩ := hw
  exact ⟨_, linearMap_comp_mem_regularMaps L hf, fun τ => by rw [← hL, e, map_smul]⟩

variable [Module.Finite ℂ W]

theorem exists_orderStep_eq_top (hρ : IsRationalRep R₀ ρ) : ∃ m, orderStep ρ m = ⊤ := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℂ) (M := W)
  choose m hm using exists_mem_orderStep hρ
  obtain ⟨M, hM⟩ := (s.image m).bddBelow
  refine ⟨M, top_unique ?_⟩
  rw [← hs, Submodule.span_le]
  exact fun w hw => orderStep_anti (hM (Finset.mem_coe.2 (Finset.mem_image_of_mem m hw))) (hm w)

/-- The filtration by the order is finite. -/
theorem exists_orderStep_eq_bot (ρ : Representation ℂ (EquivGroup G n ℓ) W) (m : ℤ) :
    ∃ D : ℕ, orderStep ρ (m + D) = ⊥ := by
  obtain ⟨D, hD⟩ := IsArtinian.monotone_stabilizes
    (⟨fun k => OrderDual.toDual (orderStep ρ (m + k)), fun i j h =>
      orderStep_anti (by simpa using h)⟩ : ℕ →o (Submodule ℂ W)ᵒᵈ)
  refine ⟨D, (Submodule.eq_bot_iff _).2 fun w hw => ?_⟩
  by_contra hw0
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℂ W, φ w ≠ 0 := by
    by_contra h
    push Not at h
    exact hw0 ((Module.forall_dual_apply_eq_zero_iff ℂ w).1 h)
  have key : ∀ k : ℕ, ∃ p : Polynomial ℂ, ∀ τ : ℂˣ,
      φ (ρ (scaleTorus G n ℓ τ) w) = (τ : ℂ) ^ (m + D + k) * p.eval τ.val := fun k => by
    have h1 : orderStep ρ (m + D) = orderStep ρ (m + (D + k : ℕ)) :=
      hD (D + k) (Nat.le_add_right D k)
    rw [h1] at hw
    obtain ⟨f, hf, e⟩ := hw
    obtain ⟨p, hp⟩ := exists_eval_eq_of_mem_polyRing
      (regularMaps_complex.1 (linearMap_comp_mem_regularMaps φ hf))
    refine ⟨p, fun τ => ?_⟩
    rw [e, map_smul, smul_eq_mul, Nat.cast_add, ← add_assoc]
    exact congrArg _ (congrFun hp τ)
  obtain ⟨p, hp⟩ := key 0
  obtain ⟨q, hq⟩ := key (p.natDegree + 1)
  have hpq : p = Polynomial.X ^ (p.natDegree + 1) * q := by
    refine Polynomial.eq_of_infinite_eval_eq _ _
      ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun τ (hτ : τ ≠ 0) => ?_)
    have h1 := (hp (Units.mk0 τ hτ)).symm.trans (hq (Units.mk0 τ hτ))
    rw [Units.val_mk0, zpow_add₀ hτ (m + D), zpow_add₀ hτ (m + D), mul_assoc, mul_assoc] at h1
    have h2 := mul_left_cancel₀ (zpow_ne_zero _ hτ) h1
    rw [Nat.cast_zero, zpow_zero, one_mul, zpow_natCast] at h2
    simpa using h2
  have hp0 : p ≠ 0 := by
    rintro rfl
    have h1 := hp 1
    have h2 : scaleTorus G n ℓ 1 = 1 := by
      have : (fun _ i => ((1 : ℂˣ) ^ i.val)⁻¹ : Fin ℓ → Fin n → ℂˣ) = 1 := by
        funext k i
        simp
      rw [scaleTorus, this]
      exact map_one _
    rw [h2] at h1
    simp at h1
    exact hφ h1
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact hp0 (by rw [hpq, mul_zero])
  have h1 := congrArg Polynomial.natDegree hpq
  rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hq0,
    Polynomial.natDegree_X_pow] at h1
  omega

end Step

/-- A factorization of finite rank has a filtration that is raised by the corrections and by the
unipotent radicals. -/
theorem exists_isUnipotentFiltration {S : BorelSpace G R₀ n ℓ} {F : S.Point → ℂ} {graded : Bool}
    (X : MixedFactorization S F graded) [Module.Finite ℂ X.carrier] :
    ∃ N Φ, IsUnipotentFiltration X N Φ := by
  obtain ⟨N, Φ, h0, hN, hanti, hrep, hsign, hdiff⟩ := X.filtered
  obtain ⟨m, hm⟩ := exists_orderStep_eq_top X.rational
  obtain ⟨D, hD⟩ := exists_orderStep_eq_bot X.rep m
  have htop : ∀ m' ≤ m, orderStep X.rep m' = ⊤ := fun m' h => top_unique (hm ▸ orderStep_anti h)
  have hbot : ∀ m', m + D ≤ m' → orderStep X.rep m' = ⊥ := fun m' h =>
    bot_unique (hD ▸ orderStep_anti h)
  let Ψ (q : ℕ) : Submodule ℂ X.carrier := ⨆ k : ℕ, Φ k ⊓ orderStep X.rep (m + q - k * D)
  have hΨ : ∀ (q k : ℕ), Φ k ⊓ orderStep X.rep (m + q - k * D) ≤ Ψ q := fun q k =>
    le_iSup (fun k : ℕ => Φ k ⊓ orderStep X.rep (m + q - k * D)) k
  have hmap : ∀ (q q' : ℕ) (L : X.carrier →ₗ[ℂ] X.carrier),
      (∀ (k : ℕ), ∀ w ∈ Φ k, w ∈ orderStep X.rep (m + q - k * D) → L w ∈ Ψ q') →
      ∀ w ∈ Ψ q, L w ∈ Ψ q' := fun q q' L h =>
    (iSup_le fun k w hw => h k w hw.1 hw.2 : Ψ q ≤ (Ψ q').comap L)
  refine ⟨N * D, Ψ, ⟨?_, ?_, ?_, fun q h => ?_, fun q => ?_, fun T hT z q => ?_,
    fun a t q => ?_⟩⟩
  · refine top_unique (le_trans (le_inf h0.ge ?_) (hΨ 0 0))
    rw [htop _ (by simp)]
  · refine iSup_eq_bot.2 fun k => ?_
    rcases le_or_gt N k with h | h
    · exact bot_unique (inf_le_left.trans (hN ▸ hanti h))
    · rw [hbot, inf_bot_eq]
      have h1 : ((k + 1 : ℕ) : ℤ) * D ≤ (N : ℕ) * D :=
        mul_le_mul_of_nonneg_right (Int.ofNat_le.2 h) (Int.natCast_nonneg D)
      push_cast at h1 ⊢
      linarith
  · exact fun q q' h => iSup_mono fun k => inf_le_inf_left _ (orderStep_anti (by simpa using h))
  · exact hmap q q (X.rep h) fun k w hw hw' =>
      hΨ q k ⟨hrep k h w hw, rep_mem_orderStep X.rational h hw'⟩
  · exact hmap q q X.sign fun k w hw hw' =>
      hΨ q k ⟨hsign k w hw, map_mem_orderStep X.sign_rep hw'⟩
  · refine hmap q (q + 1) (X.diff T z) fun k w hw hw' => ?_
    rcases le_or_gt (m + D) (m + q - k * D) with h | h
    · rw [hbot _ h, Submodule.mem_bot] at hw'
      rw [hw', map_zero]
      exact Submodule.zero_mem _
    · refine hΨ (q + 1) (k + 1) ⟨hdiff T hT z k w hw, ?_⟩
      rw [htop]
      · trivial
      · push_cast
        linarith
  · refine hmap q (q + 1) (X.rep (rootSubgroup a t) - 1) fun k w hw hw' =>
      hΨ (q + 1) k ⟨sub_mem (hrep k _ w hw) hw, ?_⟩
    have h1 := rootSubgroup_sub_mem_orderStep X.rational a t hw'
    rwa [show m + q - k * D + 1 = m + (q + 1 : ℕ) - k * D by push_cast; ring] at h1

end FurtherNotions
