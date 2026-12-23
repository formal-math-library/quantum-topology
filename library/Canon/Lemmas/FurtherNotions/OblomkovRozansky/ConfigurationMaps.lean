/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.ConfigurationSection
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.BorelInvariants
import Canon.OblomkovRozansky.KnorrerSlice
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Maps of the spaces `𝒳_ℓ`

A map `𝒳_m → 𝒳_ℓ` that is equivariant along a choice `e` of `ℓ` of the `m` copies of the Borel
subgroup carries `(X, g_k, Y_k)` to `(L X, c_j g_{e j}, M_j Y_{e j})` with linear `L` and `M_j`: the
scalings by `T_sc` make it linear in the matrices, and functions on the flag variety are constant.

## Main results

* `FurtherNotions.OblomkovRozansky.toFun_eq_of_copies`: the value depends on the chosen copies alone.
* `FurtherNotions.OblomkovRozansky.copies_eq_of_toFun_eq`: a map onto `𝒳_ℓ` determines these copies.
-/

noncomputable section

open Matrix MatrixFactorization OblomkovRozansky FurtherTheory

namespace FurtherNotions.OblomkovRozansky

variable {n m ℓ : ℕ}

/-! ### Functions of several invertible matrices -/

/-- A function of several invertible matrices is holomorphic along curves. -/
def IsHolomorphicAlong (f : (Fin m → GL (Fin n) ℂ) → ℂ) : Prop :=
  ∀ γ : Fin m → ℂ → GL (Fin n) ℂ, (∀ k, IsHolomorphicCurve (γ k)) →
    Differentiable ℂ fun t => f fun k => γ k t

/-- A function that is holomorphic along curves and invariant under the Borel subgroup in the
copies of `s` depends only on the other copies. -/
theorem apply_eq_of_borel_invariant_on {f : (Fin m → GL (Fin n) ℂ) → ℂ}
    (hf : IsHolomorphicAlong f) (s : Finset (Fin m))
    (hB : ∀ i ∈ s, ∀ g (b : borelSubgroup n), f (Function.update g i (g i * b)) = f g)
    {g g' : Fin m → GL (Fin n) ℂ} (h : ∀ i ∉ s, g i = g' i) : f g = f g' := by
  have key : ∀ i ∈ s, ∀ g x, f (Function.update g i x) = f g := fun i hi g x => by
    have := apply_eq_of_borel_invariant (f := fun y => f (Function.update g i y))
      (fun γ hγ => by
        convert hf (Function.update (fun k _ => g k) i γ) fun k => ?_ using 3 with t
        · funext k
          by_cases hk : k = i
          · subst hk; simp
          · simp [hk]
        · by_cases hk : k = i
          · subst hk; simpa using hγ
          · simpa [hk] using isHolomorphicCurve_const (g k))
      (fun y b => by simpa using hB i hi (Function.update g i y) b) x (g i)
    simpa using this
  have : ∀ t ⊆ s, f (t.piecewise g' g) = f g := fun t => by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      intro ht
      rw [Finset.piecewise_insert, key a (ht (Finset.mem_insert_self a t)),
        ih ((Finset.subset_insert a t).trans ht)]
  rw [← this s subset_rfl]
  congr 1
  funext i
  by_cases hi : i ∈ s
  · simp [hi]
  · simp [hi, h i hi]

/-! ### Regular functions along families -/

/-- A regular function on `𝒳_ℓ` is holomorphic along a family of points with holomorphic
coordinates. -/
theorem differentiable_of_mem_configRing {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a : ConfigPoint n m → ℂ} (ha : a ∈ configRing n m) {z : E → ConfigPoint n m}
    (hX : ∀ i j, Differentiable ℂ fun t => (z t).X i j)
    (hg : ∀ k i j, Differentiable ℂ fun t => ((z t).g k).val i j)
    (hY : ∀ k i j, Differentiable ℂ fun t => (z t).Y k i j) :
    Differentiable ℂ fun t => a (z t) := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨q, rfl⟩ | ⟨q, rfl⟩) | ⟨k, rfl⟩) | ⟨q, rfl⟩
    · exact hX q.1 q.2
    · exact hg q.1 q.2.1 q.2.2
    · refine Differentiable.fun_inv ?_ fun t =>
        ((isUnit_iff_isUnit_det _).1 ((z t).g k).isUnit).ne_zero
      simp only [det_apply']
      exact Differentiable.fun_sum fun σ _ => (differentiable_const _).mul fun t =>
        (HasFDerivAt.finsetProd fun i _ => (hg k _ _ t).hasFDerivAt).differentiableAt
    · exact hY q.1 q.2.1 q.2.2
  | algebraMap c => exact differentiable_const c
  | add x y _ _ hx hy => exact hx.add hy
  | mul x y _ _ hx hy => exact hx.mul hy

/-- A function on `ℂ²` that is differentiable and homogeneous of degree one is additive. -/
theorem apply_one_one_of_homogeneous {f : ℂ × ℂ → ℂ} (hf : Differentiable ℂ f)
    (h : ∀ (a : ℂ) x, f (a • x) = a * f x) : f (1, 1) = f (1, 0) + f (0, 1) := by
  have key : ∀ x, f x = fderiv ℂ f 0 x := fun x => by
    have h₁ : HasDerivAt (fun t : ℂ => f (t • x)) (fderiv ℂ f 0 x) 0 := by
      have hx : HasDerivAt (fun t : ℂ => t • x) x 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).smul_const x
      have hD : HasFDerivAt f (fderiv ℂ f 0) ((0 : ℂ) • x) := by
        rw [zero_smul]
        exact (hf 0).hasFDerivAt
      exact hD.comp_hasDerivAt (0 : ℂ) hx
    have h₂ : HasDerivAt (fun t : ℂ => f (t • x)) (f x) 0 := by
      simp only [h]
      simpa using (hasDerivAt_id (0 : ℂ)).mul_const (f x)
    exact h₂.unique h₁
  rw [key, key (1, 0), key (0, 1), ← map_add]
  simp

/-! ### The coordinates of a map -/

/-- The point of `𝒳_m` with given coordinates. -/
abbrev configPoint (X : Matrix (Fin n) (Fin n) ℂ) (g : Fin m → GL (Fin n) ℂ)
    (Y : Fin m → strictUpper n) : ConfigPoint n m :=
  ⟨X, g, fun k => (Y k).1, fun k => (Y k).2⟩

/-- The torus `T_sc` scales the two kinds of matrices independently. -/
theorem exists_torus {c d : ℂ} (hc : c ≠ 0) (hd : d ≠ 0) :
    ∃ t : ℂˣ × ℂˣ, ((t.1⁻¹ ^ 2 : ℂˣ) : ℂ) = c ∧ ((t.1 ^ 2 * t.2 ^ 2 : ℂˣ) : ℂ) = d := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq c two_pos
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (d * c) two_pos
  have hu0 : u ≠ 0 := by rintro rfl; exact hc (by simpa using hu.symm)
  have hv0 : v ≠ 0 := by rintro rfl; exact mul_ne_zero hd hc (by simpa using hv.symm)
  refine ⟨((Units.mk0 u hu0)⁻¹, Units.mk0 v hv0), by simpa using hu, ?_⟩
  simp [hu, hv]
  field_simp

/-- A function on `𝒳_m` is holomorphic in the scaling of the two kinds of matrices. -/
theorem differentiable_scale {a : ConfigPoint n m → ℂ} (ha : a ∈ configRing n m)
    (X : Matrix (Fin n) (Fin n) ℂ) (g : Fin m → GL (Fin n) ℂ) (Y : Fin m → strictUpper n) :
    Differentiable ℂ fun p : ℂ × ℂ => a (configPoint (p.1 • X) g (p.2 • Y)) :=
  differentiable_of_mem_configRing ha
    (fun i j => (differentiable_fst.mul_const (X i j)))
    (fun k i j => differentiable_const ((g k).val i j))
    (fun k i j => (differentiable_snd.mul_const ((Y k).1 i j)))

variable (φ : (configurationSpace n m).Morphism (configurationSpace n ℓ))

/-- The value of a map at the point with given coordinates. -/
def mapPoint (X : Matrix (Fin n) (Fin n) ℂ) (g : Fin m → GL (Fin n) ℂ)
    (Y : Fin m → strictUpper n) : ConfigPoint n ℓ :=
  φ.toFun (configPoint X g Y)

variable (X : Matrix (Fin n) (Fin n) ℂ) (g : Fin m → GL (Fin n) ℂ) (Y : Fin m → strictUpper n)

/-- A map commutes with the action of `G × B^m × T_sc`, in coordinates. -/
theorem mapPoint_smul (h : GL (Fin n) ℂ) (b : Fin m → borelSubgroup n) (t : ℂˣ × ℂˣ) :
    mapPoint φ (((t.1⁻¹ ^ 2 : ℂˣ) : ℂ) • (h.val * X * (h⁻¹).val))
        (fun k => h * g k * (b k : GL (Fin n) ℂ)⁻¹)
        (fun k => ((t.1 ^ 2 * t.2 ^ 2 : ℂˣ) : ℂ) • strictConj n (b k) (Y k)) =
      ((h, fun j => b (φ.copies j), t) : EquivGroup (GL (Fin n) ℂ) n ℓ) • mapPoint φ X g Y :=
  φ.map_smul (h, b, t) (configPoint X g Y)

/-- A map commutes with the scaling of the two kinds of matrices, by zero too. -/
theorem mapPoint_scale (c d : ℂ) :
    (mapPoint φ (c • X) g (d • Y)).X = c • (mapPoint φ X g Y).X ∧
      (mapPoint φ (c • X) g (d • Y)).g = (mapPoint φ X g Y).g ∧
      (mapPoint φ (c • X) g (d • Y)).Y = d • (mapPoint φ X g Y).Y := by
  have hdense : Dense ({0}ᶜ ×ˢ {0}ᶜ : Set (ℂ × ℂ)) :=
    (dense_compl_singleton 0).prod (dense_compl_singleton 0)
  have key : ∀ p ∈ ({0}ᶜ ×ˢ {0}ᶜ : Set (ℂ × ℂ)), mapPoint φ (p.1 • X) g (p.2 • Y) =
      ⟨p.1 • (mapPoint φ X g Y).X, (mapPoint φ X g Y).g, p.2 • (mapPoint φ X g Y).Y,
        fun k i j h => by simp [(mapPoint φ X g Y).Y_strict k i j h]⟩ := by
    rintro ⟨c, d⟩ ⟨hc, hd⟩
    obtain ⟨t, ht₁, ht₂⟩ := exists_torus hc hd
    have := mapPoint_smul φ X g Y 1 1 t
    rw [ht₁, ht₂] at this
    simp only [Units.val_one, inv_one, one_mul, mul_one, Pi.one_apply, Subgroup.coe_one, map_one,
      Module.End.one_apply] at this
    refine this.trans (ConfigPoint.ext ?_ (funext fun k => ?_) (funext fun k => ?_))
    · rw [smul_X, ht₁]
      simp
    · simp [smul_g]
    · simp [smul_Y, ht₂]
  have hX : ∀ i j, (fun p : ℂ × ℂ => (mapPoint φ (p.1 • X) g (p.2 • Y)).X i j) =
      fun p => (p.1 • (mapPoint φ X g Y).X) i j := fun i j =>
    Continuous.ext_on hdense (differentiable_scale (φ.regular _ (X_mem_configRing i j)) X g
      Y).continuous (continuous_fst.mul continuous_const) fun p hp => by simp only [key p hp]
  have hg : ∀ k i j, (fun p : ℂ × ℂ => ((mapPoint φ (p.1 • X) g (p.2 • Y)).g k).val i j) =
      fun p => ((mapPoint φ X g Y).g k).val i j := fun k i j =>
    Continuous.ext_on hdense (differentiable_scale (φ.regular _ (g_mem_configRing k i j)) X g
      Y).continuous continuous_const fun p hp => by simp only [key p hp]
  have hY : ∀ k i j, (fun p : ℂ × ℂ => (mapPoint φ (p.1 • X) g (p.2 • Y)).Y k i j) =
      fun p => (p.2 • (mapPoint φ X g Y).Y) k i j := fun k i j =>
    Continuous.ext_on hdense (differentiable_scale (φ.regular _ (Y_mem_configRing k i j)) X g
      Y).continuous (continuous_snd.mul continuous_const) fun p hp => by simp only [key p hp]
  exact ⟨Matrix.ext fun i j => congrFun (hX i j) (c, d),
    funext fun k => Units.ext (Matrix.ext fun i j => congrFun (hg k i j) (c, d)),
    funext fun k => Matrix.ext fun i j => congrFun (hY k i j) (c, d)⟩

/-- The group elements of the value depend on the group elements alone. -/
theorem mapPoint_g : (mapPoint φ X g Y).g = (mapPoint φ 0 g 0).g := by
  simpa using (mapPoint_scale φ X g Y 0 0).2.1.symm

/-- The matrix in `𝔤` of the value does not depend on the strictly upper triangular matrices. -/
theorem mapPoint_X : (mapPoint φ X g Y).X = (mapPoint φ X g 0).X := by
  simpa using (mapPoint_scale φ X g Y 1 0).1.symm

/-- The strictly upper triangular matrices of the value do not depend on the matrix in `𝔤`. -/
theorem mapPoint_Y : (mapPoint φ X g Y).Y = (mapPoint φ 0 g Y).Y := by
  simpa using (mapPoint_scale φ X g Y 0 1).2.2.symm

/-- The matrix in `𝔤` of the value is additive in the matrix in `𝔤`. -/
theorem mapPoint_X_add (X' : Matrix (Fin n) (Fin n) ℂ) :
    (mapPoint φ (X + X') g 0).X = (mapPoint φ X g 0).X + (mapPoint φ X' g 0).X := by
  ext i j
  have h := apply_one_one_of_homogeneous
    (f := fun p => (mapPoint φ (p.1 • X + p.2 • X') g 0).X i j)
    (differentiable_of_mem_configRing (φ.regular _ (X_mem_configRing i j))
      (fun i j => (differentiable_fst.mul_const (X i j)).add
        (differentiable_snd.mul_const (X' i j)))
      (fun k i j => differentiable_const ((g k).val i j)) fun k i j => differentiable_const 0)
    fun a p => by
      have := (mapPoint_scale φ (p.1 • X + p.2 • X') g 0 a 1).1
      rw [smul_zero, smul_add, smul_smul, smul_smul] at this
      exact congrFun (congrFun this i) j
  simpa using h

/-- The strictly upper triangular matrices of the value are additive in those of the point. -/
theorem mapPoint_Y_add (Y' : Fin m → strictUpper n) :
    (mapPoint φ 0 g (Y + Y')).Y = (mapPoint φ 0 g Y).Y + (mapPoint φ 0 g Y').Y := by
  funext k
  ext i j
  have h := apply_one_one_of_homogeneous
    (f := fun p => (mapPoint φ 0 g (p.1 • Y + p.2 • Y')).Y k i j)
    (differentiable_of_mem_configRing (φ.regular _ (Y_mem_configRing k i j))
      (fun i j => differentiable_const 0) (fun k i j => differentiable_const ((g k).val i j))
      fun k i j => (differentiable_fst.mul_const ((Y k).1 i j)).add
        (differentiable_snd.mul_const ((Y' k).1 i j)))
    fun a p => by
      have := (mapPoint_scale φ 0 g (p.1 • Y + p.2 • Y') 1 a).2.2
      rw [smul_zero, smul_add, smul_smul, smul_smul] at this
      exact congrFun (congrFun (congrFun this k) i) j
  simpa using h

/-- Right multiplication of one of the group elements by an upper triangular matrix, when the
strictly upper triangular matrix of this copy vanishes. -/
theorem mapPoint_update (i : Fin m) (b : borelSubgroup n) (hY : Y i = 0) :
    mapPoint φ X (Function.update g i (g i * b)) Y =
      ((1, fun j => Function.update (1 : Fin m → borelSubgroup n) i b⁻¹ (φ.copies j), 1) :
        EquivGroup (GL (Fin n) ℂ) n ℓ) • mapPoint φ X g Y := by
  rw [← mapPoint_smul φ X g Y 1 (Function.update 1 i b⁻¹) 1]
  congr 1
  · simp
  · funext k
    by_cases hk : k = i
    · subst hk
      simp
    · simp [hk]
  · funext k
    by_cases hk : k = i
    · subst hk
      simp [hY]
    · simp [hk]

/-- The matrix in `𝔤` of the value depends on the matrix in `𝔤` alone. -/
theorem mapPoint_X_eq : (mapPoint φ X g Y).X = (mapPoint φ X 1 0).X := by
  rw [mapPoint_X]
  ext i j
  refine apply_eq_of_borel_invariant_on (f := fun g => (mapPoint φ X g 0).X i j)
    (fun γ hγ => differentiable_of_mem_configRing (φ.regular _ (X_mem_configRing i j))
      (fun i j => differentiable_const (X i j)) (fun k i j => hγ k i j)
      fun k i j => differentiable_const 0) Finset.univ (fun k _ g b => ?_) (by simp)
  have : (mapPoint φ X (Function.update g k (g k * b)) 0).X = (mapPoint φ X g 0).X := by
    rw [mapPoint_update φ X g 0 k b rfl, smul_X]
    simp
  exact congrFun (congrFun this i) j

/-- The group elements of the value are those of the kept copies, times fixed elements. -/
theorem mapPoint_g_eq (j : Fin ℓ) :
    (mapPoint φ X g Y).g j = (mapPoint φ 0 1 0).g j * g (φ.copies j) := by
  rw [mapPoint_g, ← mul_inv_eq_iff_eq_mul]
  refine Units.ext (Matrix.ext fun i k => ?_)
  have h := apply_eq_of_borel_invariant_on (g := g) (g' := 1)
    (f := fun g => ((mapPoint φ 0 g 0).g j * (g (φ.copies j))⁻¹).val i k)
    (fun γ hγ => differentiable_of_mem_configRing
      (a := fun z => ((φ.toFun z : ConfigPoint n ℓ).g j * (z.g (φ.copies j))⁻¹).val i k)
      (matrixMul_mem (fun p q => φ.regular _ (g_mem_configRing j p q))
        (gInv_mem_configRing (φ.copies j)) i k)
      (fun i j => differentiable_const 0) (fun k i j => hγ k i j)
      fun k i j => differentiable_const 0) Finset.univ (fun l _ g b => ?_) (by simp)
  · simpa using h
  have : (mapPoint φ 0 (Function.update g l (g l * b)) 0).g j *
      (Function.update g l (g l * b) (φ.copies j))⁻¹ =
        (mapPoint φ 0 g 0).g j * (g (φ.copies j))⁻¹ := by
    rw [mapPoint_update φ 0 g 0 l b rfl, smul_g]
    by_cases hl : φ.copies j = l
    · subst hl
      simp [mul_assoc]
    · simp [hl]
  exact congrArg (fun x : GL (Fin n) ℂ => x.val i k) this

/-- A strictly upper triangular matrix of the value, conjugated by a group element, has regular
entries. -/
theorem conj_mem_configRing (e : Fin m) (j : Fin ℓ) (p q : Fin n) :
    (fun z : ConfigPoint n m =>
      ((z.g e).val * ConfigPoint.Y (φ.toFun z) j * ((z.g e)⁻¹).val) p q) ∈ configRing n m :=
  matrixMul_mem (A := fun z : ConfigPoint n m => (z.g e).val * ConfigPoint.Y (φ.toFun z) j)
    (A' := fun z : ConfigPoint n m => ((z.g e)⁻¹).val)
    (matrixMul_mem (A := fun z : ConfigPoint n m => (z.g e).val)
      (A' := fun z : ConfigPoint n m => ConfigPoint.Y (φ.toFun z) j)
      (g_mem_configRing e) fun p q => φ.regular _ (Y_mem_configRing j p q))
    (gInv_mem_configRing e) p q

/-- A copy that is not kept does not contribute to a strictly upper triangular matrix of the
value. -/
theorem mapPoint_Y_single_of_ne {i : Fin m} {j : Fin ℓ} (h : φ.copies j ≠ i) (y : strictUpper n) :
    (mapPoint φ 0 g (Pi.single i y)).Y j = 0 := by
  let e := φ.copies j
  let N : (Fin m → GL (Fin n) ℂ) → Matrix (Fin n) (Fin n) ℂ := fun g =>
    (g e).val * (mapPoint φ 0 g (Pi.single i y)).Y j * ((g e)⁻¹).val
  have hN : ∀ g g' : Fin m → GL (Fin n) ℂ, (∀ k ≠ e, g k = g' k) → N g = N g' := by
    intro g g' hg
    ext p q
    have hd : IsHolomorphicAlong fun g => N g p q := fun γ hγ =>
      differentiable_of_mem_configRing (conj_mem_configRing φ e j p q)
        (z := fun t => configPoint 0 (fun k => γ k t) (Pi.single i y))
        (fun i j => differentiable_const 0) (fun k i j => hγ k i j)
        fun k p q => differentiable_const (((Pi.single i y : Fin m → strictUpper n) k).1 p q)
    refine apply_eq_of_borel_invariant_on hd {e} (fun l hl g b => ?_)
      (fun k hk => hg k (Finset.mem_singleton.not.1 hk))
    obtain rfl : l = e := Finset.mem_singleton.1 hl
    have : N (Function.update g e (g e * b)) = N g := by
      simp only [N]
      rw [mapPoint_update φ 0 g _ e b (by simp [e, h]), smul_Y]
      simp [e, Matrix.mul_assoc]
    exact congrFun (congrFun this p) q
  have h0 : N g = 0 := eq_zero_of_conj_strict fun x p q hqp => by
    rw [hN g (Function.update g e x) fun k hk => by simp [hk]]
    have : (x⁻¹).val * N (Function.update g e x) * x.val =
        (mapPoint φ 0 (Function.update g e x) (Pi.single i y)).Y j := by
      simp [N, Matrix.mul_assoc]
    rw [this]
    exact (mapPoint φ 0 (Function.update g e x) (Pi.single i y)).Y_strict j p q hqp
  have : ((g e)⁻¹).val * N g * (g e).val = (mapPoint φ 0 g (Pi.single i y)).Y j := by
    simp [N, Matrix.mul_assoc]
  rw [← this, h0]
  simp

/-- The contribution of the kept copy does not depend on the group elements. -/
theorem mapPoint_Y_single_self (j : Fin ℓ) (y : strictUpper n) :
    (mapPoint φ 0 g (Pi.single (φ.copies j) y)).Y j =
      (mapPoint φ 0 1 (Pi.single (φ.copies j) y)).Y j := by
  set Y : Fin m → strictUpper n := Pi.single (φ.copies j) y with hY
  have h₁ : (mapPoint φ 0 g Y).Y j = (mapPoint φ 0 (fun _ => g (φ.copies j)) Y).Y j := by
    ext p q
    have hd : IsHolomorphicAlong fun g => (mapPoint φ 0 g Y).Y j p q := fun γ hγ =>
      differentiable_of_mem_configRing (φ.regular _ (Y_mem_configRing j p q))
        (z := fun t => configPoint 0 (fun k => γ k t) Y)
        (fun i j => differentiable_const 0) (fun k i j => hγ k i j)
        fun k p q => differentiable_const ((Y k).1 p q)
    refine apply_eq_of_borel_invariant_on hd {φ.copies j}ᶜ (fun l hl g b => ?_)
      (fun k hk => by rw [show k = φ.copies j by simpa using hk])
    have hl : φ.copies j ≠ l := fun h => by simp [h] at hl
    have : (mapPoint φ 0 (Function.update g l (g l * b)) Y).Y j = (mapPoint φ 0 g Y).Y j := by
      rw [mapPoint_update φ 0 g Y l b (by simp [hY, hl.symm]), smul_Y]
      simp [hl]
    exact congrFun (congrFun this p) q
  have h₂ := mapPoint_smul φ 0 1 Y (g (φ.copies j)) 1 1
  simp only [Pi.one_apply, Subgroup.coe_one, inv_one, mul_one, mul_zero, zero_mul, smul_zero,
    map_one, Module.End.one_apply, Prod.fst_one, Prod.snd_one, one_pow, Units.val_one,
    one_smul] at h₂
  rw [h₁, h₂, smul_Y]
  simp

/-- A strictly upper triangular matrix of the value depends on that of the kept copy alone. -/
theorem mapPoint_Y_eq (j : Fin ℓ) : (mapPoint φ X g Y).Y j =
    (mapPoint φ 0 1 (Pi.single (φ.copies j) (Y (φ.copies j)))).Y j := by
  let A : (Fin m → strictUpper n) →+ Matrix (Fin n) (Fin n) ℂ :=
    AddMonoidHom.mk' (fun Y => (mapPoint φ 0 g Y).Y j)
      fun Y Y' => congrFun (mapPoint_Y_add φ g Y Y') j
  rw [mapPoint_Y, ← mapPoint_Y_single_self φ g]
  calc (mapPoint φ 0 g Y).Y j = A (∑ i, Pi.single i (Y i)) := by
        rw [Finset.univ_sum_single]; rfl
    _ = ∑ i, A (Pi.single i (Y i)) := map_sum A _ _
    _ = A (Pi.single (φ.copies j) (Y (φ.copies j))) :=
        Finset.sum_eq_single _ (fun i _ hi => mapPoint_Y_single_of_ne φ g hi.symm (Y i))
          fun h => absurd (Finset.mem_univ _) h

/-- The value of a map depends on the matrix in `𝔤` and on the kept copies alone. -/
theorem toFun_eq_of_copies {z z' : ConfigPoint n m} (hX : z.X = z'.X)
    (hg : ∀ j, z.g (φ.copies j) = z'.g (φ.copies j))
    (hY : ∀ j, z.Y (φ.copies j) = z'.Y (φ.copies j)) : φ.toFun z = φ.toFun z' := by
  refine ConfigPoint.ext (n := n) (ℓ := ℓ)
    (((mapPoint_X_eq φ z.X z.g fun k => ⟨z.Y k, z.Y_strict k⟩).trans ?_).trans
      (mapPoint_X_eq φ z'.X z'.g fun k => ⟨z'.Y k, z'.Y_strict k⟩).symm)
    (funext fun j => ((mapPoint_g_eq φ z.X z.g (fun k => ⟨z.Y k, z.Y_strict k⟩) j).trans ?_).trans
      (mapPoint_g_eq φ z'.X z'.g (fun k => ⟨z'.Y k, z'.Y_strict k⟩) j).symm)
    (funext fun j => ((mapPoint_Y_eq φ z.X z.g (fun k => ⟨z.Y k, z.Y_strict k⟩) j).trans ?_).trans
      (mapPoint_Y_eq φ z'.X z'.g (fun k => ⟨z'.Y k, z'.Y_strict k⟩) j).symm)
  · rw [hX]
  · rw [hg]
  · simp only [hY]

/-- A map onto `𝒳_ℓ` determines the matrix in `𝔤` and the kept copies. -/
theorem copies_eq_of_toFun_eq (hφ : Function.Surjective φ.toFun) {z z' : ConfigPoint n m}
    (h : φ.toFun z = φ.toFun z') : z.X = z'.X ∧ (∀ j, z.g (φ.copies j) = z'.g (φ.copies j)) ∧
      ∀ j, z.Y (φ.copies j) = z'.Y (φ.copies j) := by
  let L : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun X => (mapPoint φ X 1 0).X
      map_add' := fun X X' => mapPoint_X_add φ X 1 X'
      map_smul' := fun c X => by simpa using (mapPoint_scale φ X 1 0 c 1).1 }
  let M : Fin ℓ → strictUpper n →ₗ[ℂ] strictUpper n := fun j =>
    { toFun := fun y => ⟨(mapPoint φ 0 1 (Pi.single (φ.copies j) y)).Y j,
        (mapPoint φ 0 1 (Pi.single (φ.copies j) y)).Y_strict j⟩
      map_add' := fun y y' => Subtype.ext (by
        rw [Pi.single_add]
        exact congrFun (mapPoint_Y_add φ 1 _ _) j)
      map_smul' := fun c y => Subtype.ext (by
        have := (mapPoint_scale φ 0 1 (Pi.single (φ.copies j) y) 1 c).2.2
        rw [smul_zero, ← Pi.single_smul] at this
        exact congrFun this j) }
  have hL : ∀ z : ConfigPoint n m, ConfigPoint.X (φ.toFun z) = L z.X := fun z =>
    mapPoint_X_eq φ z.X z.g fun k => ⟨z.Y k, z.Y_strict k⟩
  have hM : ∀ (z : ConfigPoint n m) j, ConfigPoint.Y (φ.toFun z) j =
      (M j ⟨z.Y (φ.copies j), z.Y_strict (φ.copies j)⟩).1 := fun z j =>
    mapPoint_Y_eq φ z.X z.g (fun k => ⟨z.Y k, z.Y_strict k⟩) j
  have hL' : Function.Injective L := LinearMap.injective_iff_surjective.2 fun A => by
    obtain ⟨w, hw⟩ := hφ (⟨A, 1, 0, fun _ _ _ _ => rfl⟩ : ConfigPoint n ℓ)
    exact ⟨ConfigPoint.X w, (hL w).symm.trans (congrArg ConfigPoint.X hw)⟩
  have hM' : ∀ j, Function.Injective (M j) := fun j =>
    LinearMap.injective_iff_surjective.2 fun y => by
      obtain ⟨w, hw⟩ := hφ (⟨0, 1, fun _ => y.1, fun _ => y.2⟩ : ConfigPoint n ℓ)
      exact ⟨⟨ConfigPoint.Y w (φ.copies j), ConfigPoint.Y_strict w _⟩,
        Subtype.ext ((hM w j).symm.trans (congrArg (fun w => ConfigPoint.Y w j) hw))⟩
  refine ⟨hL' (by rw [← hL, ← hL, h]), fun j => ?_, fun j => congrArg Subtype.val (hM' j
    (Subtype.ext ((hM z j).symm.trans ((congrArg (fun w => ConfigPoint.Y w j) h).trans
      (hM z' j)))))⟩
  have h₁ := mapPoint_g_eq φ z.X z.g (fun k => ⟨z.Y k, z.Y_strict k⟩) j
  have h₂ := mapPoint_g_eq φ z'.X z'.g (fun k => ⟨z'.Y k, z'.Y_strict k⟩) j
  exact mul_left_cancel ((h₁.symm.trans (congrArg (fun w => ConfigPoint.g w j) h)).trans h₂)

end FurtherNotions.OblomkovRozansky
