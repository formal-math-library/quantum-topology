/-
Curves going to infinity in real algebraic sets.
-/
import Canon.Lemmas.RealAlgebraic.AlgebraicSet
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.Topology.ContinuousMap.Polynomial

/-!
# Curve selection at infinity

A polynomial that is unbounded above on a real algebraic set is the parameter of a continuous curve
in the set whose coordinates are algebraic functions.  The half spaces over rays are covered by
finitely many connected sets with algebraic sections on which given polynomials vanish everywhere
or nowhere: in the induction on the number of variables the roots of the polynomials in a further
variable cut the cylinder over such a set.

## Main definitions

* `FurtherProofs.SeidelSmith.IsRayCell`: connected sets with an algebraic section over a ray.

## Main results

* `FurtherProofs.SeidelSmith.exists_rayCells`: the cover of a half space.
* `FurtherProofs.SeidelSmith.exists_curve_atTop`: curve selection.
-/

open Set Polynomial RealAlgebraic

noncomputable section

namespace FurtherProofs.SeidelSmith

/-- A root of a monic polynomial with algebraic coefficients is algebraic; zero divisors are
allowed. -/
theorem isAlgebraic_of_monic {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [Algebra R S]
    {f : S[X]} (hf : f.Monic) (hc : ∀ k, IsAlgebraic R (f.coeff k)) {t : S} (ht : f.eval t = 0) :
    IsAlgebraic R t := by
  by_cases hd : f.natDegree = 0
  · rw [eq_one_of_monic_natDegree_zero hf hd, eval_one] at ht
    have : Subsingleton S := subsingleton_of_zero_eq_one ht.symm
    exact Subsingleton.elim (0 : S) t ▸ isAlgebraic_zero
  choose c hc0 hc using fun k => (hc k).exists_integral_multiple
  set b : R := ∏ k ∈ Finset.range f.natDegree, c k with hb
  have hb0 : b ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => hc0 k
  refine IsAlgebraic.iff_exists_smul_integral.2 ⟨b, hb0, ?_⟩
  rw [Algebra.smul_def]
  refine .of_aeval_monic_of_isIntegral_coeff (p := f.scaleRoots (algebraMap R S b))
    ((monic_scaleRoots_iff _).2 hf) (by rwa [natDegree_scaleRoots])
    (by rw [scaleRoots_eval_mul, ht, mul_zero]; exact isIntegral_zero) fun k => ?_
  rw [coeff_scaleRoots]
  rcases lt_trichotomy k f.natDegree with h | h | h
  · obtain ⟨e, he⟩ : ∃ e, f.natDegree - k = e + 1 := ⟨f.natDegree - k - 1, by omega⟩
    obtain ⟨a, ha⟩ : c k ∣ b := Finset.dvd_prod_of_mem _ (Finset.mem_range.2 h)
    have h1 : f.coeff k * algebraMap R S b ^ (f.natDegree - k) =
        algebraMap R S (a * b ^ e) * (c k • f.coeff k) := by
      rw [he, pow_succ, ha, Algebra.smul_def]
      simp only [map_mul, map_pow]
      ring
    rw [h1]
    exact isIntegral_algebraMap.mul (hc k)
  · rw [h, hf.coeff_natDegree, Nat.sub_self, pow_zero, mul_one]
    exact isIntegral_one
  · rw [coeff_eq_zero_of_natDegree_lt h, zero_mul]
    exact isIntegral_zero

/-- Scaling the roots of a real polynomial to make it monic does not change their number. -/
theorem rootCount_integralNormalization {p : ℝ[X]} (hp : p ≠ 0) :
    rootCount p.integralNormalization = rootCount p := by
  classical
  set P := p.map (algebraMap ℝ ℂ) with hP
  have hc : P.leadingCoeff ≠ 0 := by
    rw [hP, leadingCoeff_map]
    simpa using hp
  have h : P.integralNormalization.roots = P.roots.map (P.leadingCoeff * ·) := by
    rw [← roots_scaleRoots _ hc.isUnit, ← leadingCoeff_smul_integralNormalization,
      roots_smul_nonzero _ hc]
  rw [rootCount, rootCount, ← hP, ← integralNormalization_map _ _ (by simpa using hp), ← hP, h,
    Multiset.toFinset_map, Finset.card_image_of_injective _ (mul_right_injective₀ hc)]

/-- Finitely many elements of an algebra decide the number of roots of the values of a polynomial
over it, where the leading coefficient does not vanish. -/
theorem exists_rootCount_finset {R : Type*} [CommRing R] [Algebra ℝ R] {F : R[X]} (hF : F ≠ 0) :
    ∃ T : Finset R, ∀ f g : R →+* ℝ, f F.leadingCoeff ≠ 0 → g F.leadingCoeff ≠ 0 →
      (∀ q ∈ T, f q = 0 ↔ g q = 0) → rootCount (F.map f) = rootCount (F.map g) := by
  classical
  set G := F.integralNormalization with hG
  have hGm : G.Monic := monic_integralNormalization hF
  set P : (MvPolynomial ℕ ℝ)[X] :=
    X ^ G.natDegree + ∑ i : Fin G.natDegree, C (MvPolynomial.X (i : ℕ)) * X ^ (i : ℕ) with hP
  have hPm : P.Monic := monic_X_pow_add (degree_sum_fin_lt fun i => MvPolynomial.X (i : ℕ))
  obtain ⟨T, hT⟩ := exists_rootCount_polynomials hPm
  have hcount : ∀ f : R →+* ℝ, f F.leadingCoeff ≠ 0 →
      rootCount (F.map f) = rootCount (P.map (MvPolynomial.eval fun i => f (G.coeff i))) := by
    intro f hf
    have h0 : F.map f ≠ 0 := fun h => hf (by
      rw [← coeff_natDegree, ← coeff_map, h, coeff_zero])
    rw [← rootCount_integralNormalization h0, integralNormalization_map _ _ hf, ← hG]
    conv_lhs => rw [hGm.as_sum, ← Fin.sum_univ_eq_sum_range fun i => C (G.coeff i) * X ^ i]
    simp [hP, Polynomial.map_sum]
  have heval : ∀ (f : R →+* ℝ) (q : MvPolynomial ℕ ℝ),
      MvPolynomial.eval (fun i => f (G.coeff i)) q = f (MvPolynomial.aeval G.coeff q) := fun f q =>
    RingHom.congr_fun (g := f.comp (MvPolynomial.aeval G.coeff).toRingHom)
      (MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) fun i => by simp) q
  refine ⟨T.image (MvPolynomial.aeval G.coeff), fun f g hf hg h => ?_⟩
  rw [hcount f hf, hcount g hg]
  refine hT _ _ fun q hq => ?_
  rw [heval, heval]
  exact h _ (Finset.mem_image_of_mem _ hq)

section Stack

variable {X : Type*} [TopologicalSpace X] {C : Set X} {k : ℕ} {ξ : Fin k → X → ℝ}

/-- The roots `ξ` of one family cut the cylinder over a connected set into pieces on which a
monic family with no other roots, and a constant number of complex roots, vanishes everywhere or
nowhere. -/
theorem isZeroOrNeZeroOn_of_mem_stackCells (hC : IsPreconnected C) (hne : C.Nonempty)
    (hξ : ∀ i, ContinuousOn (ξ i) C) (hmono : ∀ x ∈ C, StrictMono fun i => ξ i x) {P : X → ℝ[X]}
    {d r : ℕ} (hm : ∀ x, (P x).Monic) (hd : ∀ x, (P x).natDegree = d)
    (hP : ∀ m, Continuous fun x => (P x).coeff m) (hr : ∀ x ∈ C, rootCount (P x) = r)
    (hsub : ∀ x ∈ C, ∀ u, (P x).IsRoot u → ∃ i, ξ i x = u) {A : Set (ℝ × X)}
    (hA : A ∈ stackCells C ξ) : IsZeroOrNeZeroOn (fun z => (P z.2).eval z.1) A := by
  obtain ⟨l, η, hηc, hη⟩ := exists_continuous_roots hm hd hP hC hr
  choose τ hτ using fun t => exists_eqOn_of_forall_exists hC hne (hηc t) hξ
    (fun x hx => (hmono x hx).injective) fun x hx =>
      (hsub x hx _ (((hη x hx).2 _).2 ⟨t, rfl⟩)).imp fun _ h => h.symm
  have hroot : ∀ x ∈ C, ∀ u, (P x).IsRoot u ↔ ∃ t, ξ (τ t) x = u := fun x hx u => by
    rw [(hη x hx).2 u]
    exact exists_congr fun t => by rw [hτ t hx]
  rcases mem_stackCells hA with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · by_cases h : ∃ t, τ t = i
    · obtain ⟨t, rfl⟩ := h
      exact Or.inl fun z hz => (hroot z.2 hz.1 _).2 ⟨t, hz.2.symm⟩
    · refine Or.inr fun z hz h0 => h ?_
      obtain ⟨t, ht⟩ := (hroot z.2 hz.1 _).1 h0
      exact ⟨t, (hmono z.2 hz.1).injective (ht.trans hz.2)⟩
  · refine Or.inr fun z hz h0 => ?_
    obtain ⟨h2, hlo, hhi⟩ := mem_stackBand.1 hz
    obtain ⟨t, ht⟩ := (hroot z.2 h2 _).1 h0
    rcases lt_or_ge (τ t : ℕ) j with h | h
    · exact (hlo _ h).ne ht
    · exact (hhi _ h).ne' ht

/-- The pieces of the cylinder over a connected set are connected. -/
theorem isPreconnected_of_mem_stackCells (hC : IsPreconnected C)
    (hξ : ∀ i, ContinuousOn (ξ i) C) (hmono : ∀ x ∈ C, StrictMono fun i => ξ i x)
    {A : Set (ℝ × X)} (hA : A ∈ stackCells C ξ) : IsPreconnected A := by
  rcases mem_stackCells hA with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · exact isPreconnected_graphCell hC (hξ i)
  · refine isPreconnected_band hC (fun l hl => ?_) (fun l hl => ?_) fun x hx l hl h hh => ?_
    · obtain ⟨i, -, rfl⟩ := mem_stackLower.1 hl
      exact hξ i
    · obtain ⟨i, -, rfl⟩ := mem_stackUpper.1 hl
      exact hξ i
    · obtain ⟨i, hi, rfl⟩ := mem_stackLower.1 hl
      obtain ⟨i', hi', rfl⟩ := mem_stackUpper.1 hh
      exact hmono x hx (Fin.lt_def.2 (hi.trans_le hi'))

end Stack

/-- Real polynomials act on the continuous functions on a ray. -/
abbrev rayAlgebra (r₀ : ℝ) : Algebra ℝ[X] C(Ici r₀, ℝ) :=
  (toContinuousMapOnAlgHom (Ici r₀)).toRingHom.toAlgebra

attribute [local instance] rayAlgebra

/-- A polynomial acts by its values. -/
theorem algebraMap_ray_apply {r₀ : ℝ} (p : ℝ[X]) (r : Ici r₀) :
    algebraMap ℝ[X] C(Ici r₀, ℝ) p r = p.eval (r : ℝ) := rfl

/-- Over a curve whose roots `ξ` are algebraic functions, each piece of the cylinder has an
algebraic section. -/
theorem exists_isAlgebraic_section {r₀ : ℝ} {X : Type*} {B : Set X} {k : ℕ} {ξ : Fin k → X → ℝ}
    (hmono : ∀ x ∈ B, StrictMono fun i => ξ i x) {σ : Ici r₀ → X} (hσ : ∀ r, σ r ∈ B)
    {a : Fin k → C(Ici r₀, ℝ)} (ha : ∀ i, IsAlgebraic ℝ[X] (a i)) (haξ : ∀ i r, a i r = ξ i (σ r))
    {A : Set (ℝ × X)} (hA : A ∈ stackCells B ξ) :
    ∃ t : C(Ici r₀, ℝ), IsAlgebraic ℝ[X] t ∧ ∀ r, (t r, σ r) ∈ A := by
  rcases mem_stackCells hA with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · exact ⟨a i, ha i, fun r => ⟨hσ r, haξ i r⟩⟩
  suffices h : ∃ t : C(Ici r₀, ℝ), IsAlgebraic ℝ[X] t ∧ ∀ r,
      (∀ i : Fin k, (i : ℕ) < j → a i r < t r) ∧ ∀ i : Fin k, (j : ℕ) ≤ i → t r < a i r by
    obtain ⟨t, ht, h⟩ := h
    simp only [haξ] at h
    exact ⟨t, ht, fun r => mem_stackBand.2 ⟨hσ r, h r⟩⟩
  have hmono' : ∀ r, StrictMono fun i => a i r := fun r => by simpa only [haξ] using hmono _ (hσ r)
  have hle : ∀ r {i l : Fin k}, (i : ℕ) ≤ l → a i r ≤ a l r := fun r _ _ h => (hmono' r).monotone h
  rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj <;>
    rcases (Nat.le_of_lt_succ j.2).eq_or_lt with hk | hk
  · exact ⟨0, isAlgebraic_zero, fun r =>
      ⟨fun i hi => absurd hi (by omega), fun i => absurd i.2 (by omega)⟩⟩
  · refine ⟨a ⟨j, hk⟩ - 1, (ha _).sub isAlgebraic_one, fun r =>
      ⟨fun i hi => by omega, fun i hi => ?_⟩⟩
    exact (sub_one_lt _).trans_le (hle r hi)
  · refine ⟨a ⟨j - 1, by omega⟩ + 1, (ha _).add isAlgebraic_one, fun r =>
      ⟨fun i hi => ?_, fun i hi => by omega⟩⟩
    exact (hle r (Nat.le_sub_one_of_lt hi)).trans_lt (lt_add_one _)
  · refine ⟨C (1 / 2 : ℝ) • (a ⟨j - 1, by omega⟩ + a ⟨j, hk⟩), ((ha _).add (ha _)).smul _,
      fun r => ?_⟩
    have h1 : a ⟨j - 1, by omega⟩ r < a ⟨j, hk⟩ r := hmono' r (Fin.lt_def.2 (Nat.sub_lt hj one_pos))
    rw [Algebra.smul_def, ContinuousMap.mul_apply, algebraMap_ray_apply, eval_C,
      ContinuousMap.add_apply]
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · linarith [hle r (l := ⟨j - 1, by omega⟩) (Nat.le_sub_one_of_lt hi)]
    · linarith [hle r (i := ⟨j, hk⟩) hi]

variable {n : ℕ}

/-- The value at a point of `ℝ × ℝⁿ` of a polynomial whose coefficients are polynomials in the
first coordinate. -/
def pointEval (z : ℝ × (Fin n → ℝ)) : MvPolynomial (Fin n) ℝ[X] →+* ℝ :=
  MvPolynomial.eval₂Hom (evalRingHom z.1) z.2

/-- The value of a constant. -/
theorem pointEval_C (z : ℝ × (Fin n → ℝ)) (q : ℝ[X]) :
    pointEval z (MvPolynomial.C q) = q.eval z.1 := by simp [pointEval]

/-- The value of a variable. -/
theorem pointEval_X (z : ℝ × (Fin n → ℝ)) (i : Fin n) :
    pointEval z (MvPolynomial.X i) = z.2 i := by simp [pointEval]

/-- The value of a polynomial is continuous in the point. -/
theorem continuous_pointEval (p : MvPolynomial (Fin n) ℝ[X]) :
    Continuous fun z : ℝ × (Fin n → ℝ) => pointEval z p := by
  induction p using MvPolynomial.induction_on with
  | C q =>
    simp only [pointEval_C]
    exact q.continuous.comp continuous_fst
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, pointEval_X]
    exact hp.mul ((continuous_apply i).comp continuous_snd)

/-- Evaluating a sheared polynomial is evaluating at `u • v + (0, s)`. -/
theorem eval_map_sheared (v : Fin (n + 1) → ℝ) (p : MvPolynomial (Fin (n + 1)) ℝ[X]) (u : ℝ)
    (z : ℝ × (Fin n → ℝ)) :
    ((sheared (fun i => C (v i)) p).map (pointEval z)).eval u =
      pointEval (z.1, u • v + Fin.cons (α := fun _ => ℝ) 0 z.2) p := by
  have h : ((evalRingHom u).comp (mapRingHom (pointEval z))).comp (sheared fun i => C (v i)) =
      pointEval (z.1, u • v + Fin.cons (α := fun _ => ℝ) 0 z.2) := by
    refine MvPolynomial.ringHom_ext (fun q => ?_) fun i => ?_
    · simp [sheared, pointEval_C]
    · refine Fin.cases ?_ (fun j => ?_) i <;> simp [sheared, pointEval_C, pointEval_X] <;> ring
  exact RingHom.congr_fun h p

section Family

variable (r₀ : ℝ) (F : (MvPolynomial (Fin n) ℝ[X])[X])

/-- The values of a polynomial over a ray, divided by its leading coefficient, and constant in the
first coordinate before the ray. -/
def monicFamily (z : ℝ × (Fin n → ℝ)) : ℝ[X] :=
  C (pointEval (max r₀ z.1, z.2) F.leadingCoeff)⁻¹ * F.map (pointEval (max r₀ z.1, z.2))

variable {r₀ F} (hF : ∀ z : ℝ × (Fin n → ℝ), r₀ ≤ z.1 → pointEval z F.leadingCoeff ≠ 0)
include hF

/-- The values divided by the leading coefficient are monic. -/
theorem monic_monicFamily (z : ℝ × (Fin n → ℝ)) : (monicFamily r₀ F z).Monic :=
  monic_C_mul_of_mul_leadingCoeff_eq_one (by
    rw [leadingCoeff_map_of_leadingCoeff_ne_zero _ (hF _ (le_max_left _ _))]
    exact inv_mul_cancel₀ (hF _ (le_max_left _ _)))

/-- They have the degree of the polynomial. -/
theorem natDegree_monicFamily (z : ℝ × (Fin n → ℝ)) :
    (monicFamily r₀ F z).natDegree = F.natDegree := by
  rw [monicFamily, natDegree_C_mul (inv_ne_zero (hF _ (le_max_left _ _))),
    natDegree_map_of_leadingCoeff_ne_zero _ (hF _ (le_max_left _ _))]

/-- Their coefficients are continuous in the point. -/
theorem continuous_coeff_monicFamily (m : ℕ) :
    Continuous fun z => (monicFamily r₀ F z).coeff m := by
  have h : Continuous fun z : ℝ × (Fin n → ℝ) => (max r₀ z.1, z.2) := by fun_prop
  simp only [monicFamily, coeff_C_mul, coeff_map]
  exact (((continuous_pointEval _).comp h).inv₀ fun z => hF _ (le_max_left _ _)).mul
    ((continuous_pointEval _).comp h)

/-- Over the ray they have the roots of the values of the polynomial. -/
theorem isRoot_monicFamily {z : ℝ × (Fin n → ℝ)} (hz : r₀ ≤ z.1) {u : ℝ} :
    (monicFamily r₀ F z).IsRoot u ↔ (F.map (pointEval z)).eval u = 0 := by
  rw [monicFamily, max_eq_right hz, IsRoot.def, eval_mul, eval_C,
    mul_eq_zero_iff_left (inv_ne_zero (hF z hz))]

/-- Over the ray they have as many roots as the values of the polynomial. -/
theorem rootCount_monicFamily {z : ℝ × (Fin n → ℝ)} (hz : r₀ ≤ z.1) :
    rootCount (monicFamily r₀ F z) = rootCount (F.map (pointEval z)) := by
  rw [monicFamily, max_eq_right hz, rootCount, Polynomial.map_mul, map_C,
    roots_C_mul _ (by simpa using hF z hz), rootCount]

end Family


/-- A connected set over a ray with a section by continuous algebraic functions. -/
structure IsRayCell (r₀ : ℝ) (A : Set (ℝ × (Fin n → ℝ))) : Prop where
  /-- The set is connected. -/
  preconnected : IsPreconnected A
  /-- It lies over the ray. -/
  le_fst : ∀ z ∈ A, r₀ ≤ z.1
  /-- It has a section over the ray by continuous algebraic functions. -/
  exists_section : ∃ s : Fin n → C(Ici r₀, ℝ), (∀ i, IsAlgebraic ℝ[X] (s i)) ∧
    ∀ r : Ici r₀, ((r : ℝ), fun i => s i r) ∈ A

/-- The roots of the values of a polynomial along an algebraic curve are algebraic. -/
theorem isAlgebraic_of_isRoot {r₀ : ℝ} {F : (MvPolynomial (Fin n) ℝ[X])[X]}
    {c : ℝ[X]} (hF : F.leadingCoeff = MvPolynomial.C c) (hc : ∀ r, r₀ ≤ r → c.eval r ≠ 0)
    {s : Fin n → C(Ici r₀, ℝ)} (hs : ∀ i, IsAlgebraic ℝ[X] (s i)) {t : C(Ici r₀, ℝ)}
    (ht : ∀ r : Ici r₀, (F.map (pointEval ((r : ℝ), fun i => s i r))).eval (t r) = 0) :
    IsAlgebraic ℝ[X] t := by
  set φ : MvPolynomial (Fin n) ℝ[X] →+* C(Ici r₀, ℝ) :=
    MvPolynomial.eval₂Hom (algebraMap ℝ[X] C(Ici r₀, ℝ)) s with hφ
  have hφC : ∀ a, φ (MvPolynomial.C a) = algebraMap _ _ a := fun a => by simp [hφ]
  have hφX : ∀ i, φ (MvPolynomial.X i) = s i := fun i => by simp [hφ]
  have hφr : ∀ r : Ici r₀, (ContinuousMap.evalAlgHom ℝ ℝ r : C(Ici r₀, ℝ) →+* ℝ).comp φ =
      pointEval ((r : ℝ), fun i => s i r) := fun r =>
    MvPolynomial.ringHom_ext (fun a => by simp [hφC, pointEval_C, algebraMap_ray_apply])
      fun i => by simp [hφX, pointEval_X]
  have halg : ∀ q, IsAlgebraic ℝ[X] (φ q) := fun q => by
    induction q using MvPolynomial.induction_on with
    | C a => exact hφC a ▸ isAlgebraic_algebraMap a
    | add p q hp hq => exact map_add φ p q ▸ hp.add hq
    | mul_X p i hp => exact map_mul φ p _ ▸ hp.mul (hφX i ▸ hs i)
  set u : C(Ici r₀, ℝ) := ⟨fun r => (c.eval (r : ℝ))⁻¹,
    (c.continuous.comp continuous_subtype_val).inv₀ fun r => hc r r.2⟩ with hu
  have hmul : u * φ F.leadingCoeff = 1 := by
    ext r
    rw [hF, hφC, ContinuousMap.mul_apply, algebraMap_ray_apply]
    exact inv_mul_cancel₀ (hc r r.2)
  have hne : φ F.leadingCoeff ≠ 0 := fun h => by simp [h] at hmul
  have hualg : IsAlgebraic ℝ[X] u := by
    refine IsAlgebraic.of_smul (y := c) (mem_nonZeroDivisors_of_ne_zero fun h => ?_) ?_
    · exact hc r₀ le_rfl (by rw [h, eval_zero])
    · rw [Algebra.smul_def, ← hφC, ← hF, mul_comm, hmul]
      exact isAlgebraic_one
  refine isAlgebraic_of_monic (f := C u * F.map φ)
    (monic_C_mul_of_mul_leadingCoeff_eq_one ?_) (fun k => ?_) ?_
  · rwa [leadingCoeff_map_of_leadingCoeff_ne_zero _ hne]
  · rw [coeff_C_mul, coeff_map]
    exact hualg.mul (halg _)
  · ext r
    have h := hom_eval₂ F φ (ContinuousMap.evalAlgHom ℝ ℝ r : C(Ici r₀, ℝ) →+* ℝ) t
    rw [hφr, ← eval_map, ← eval_map] at h
    rw [eval_mul, ContinuousMap.mul_apply]
    exact mul_eq_zero_of_right _ (h.trans (ht r))

/-- A ray beyond the roots of finitely many polynomials. -/
theorem exists_forall_eval_ne_zero (S : Finset ℝ[X]) (R : ℝ) :
    ∃ r₀, R ≤ r₀ ∧ ∀ r, r₀ ≤ r → ∀ q ∈ S, q ≠ 0 → q.eval r ≠ 0 := by
  obtain ⟨r₀, h⟩ := Filter.eventually_atTop.1 ((Filter.eventually_all_finset S).2 fun q _ =>
    show ∀ᶠ r in Filter.atTop, q ≠ 0 → q.eval r ≠ 0 by
      by_cases hq : q = 0
      · simp [hq]
      · simpa [hq] using eventually_atTop_not_isRoot q hq)
  exact ⟨max R r₀, le_max_left _ _, fun r hr => h r ((le_max_right _ _).trans hr)⟩

/-- Finitely many polynomials decide the number of roots of the values of a polynomial over a
ray. -/
theorem exists_forall_rootCount_eq {r₀ : ℝ} {G : (MvPolynomial (Fin n) ℝ[X])[X]}
    (hG : ∀ z : ℝ × (Fin n → ℝ), r₀ ≤ z.1 → pointEval z G.leadingCoeff ≠ 0) :
    ∃ T : Finset (MvPolynomial (Fin n) ℝ[X]), ∀ B : Set (ℝ × (Fin n → ℝ)), (∀ z ∈ B, r₀ ≤ z.1) →
      (∀ q ∈ T, IsZeroOrNeZeroOn (fun z => pointEval z q) B) →
        ∃ m, ∀ z ∈ B, rootCount (G.map (pointEval z)) = m := by
  obtain ⟨T, hT⟩ := exists_rootCount_finset (F := G) fun h => hG (r₀, 0) le_rfl (by simp [h])
  refine ⟨T, fun B hB hz => ?_⟩
  rcases B.eq_empty_or_nonempty with rfl | ⟨z₀, h₀⟩
  · exact ⟨0, fun z hz => hz.elim⟩
  refine ⟨_, fun z h => hT _ (pointEval z₀) (hG z (hB z h)) (hG z₀ (hB z₀ h₀)) fun q hq => ?_⟩
  rcases hz q hq with h' | h'
  · exact iff_of_true (h' z h) (h' z₀ h₀)
  · exact iff_of_false (h' z h) (h' z₀ h₀)

/-- **The cylinder over a cell.**  For polynomials in a further variable whose leading coefficients
have no zeros on a ray there are finitely many polynomials such that a cell on which each of these
vanishes everywhere or nowhere has a cylinder covered by finitely many connected sets with
algebraic sections, on which each of the given polynomials vanishes everywhere or nowhere. -/
theorem exists_cylinder {r₁ : ℝ} (𝒢 : Finset (MvPolynomial (Fin n) ℝ[X])[X])
    (hlead : ∀ G ∈ 𝒢, ∃ c : ℝ[X],
      G.leadingCoeff = MvPolynomial.C c ∧ ∀ r, r₁ ≤ r → c.eval r ≠ 0) :
    ∃ T : Finset (MvPolynomial (Fin n) ℝ[X]), ∀ (r₀ : ℝ) (B : Set (ℝ × (Fin n → ℝ))), r₁ ≤ r₀ →
      IsRayCell r₀ B → (∀ q ∈ T, IsZeroOrNeZeroOn (fun z => pointEval z q) B) →
      ∃ 𝒟 : Finset (Set (ℝ × (ℝ × (Fin n → ℝ)))), (∀ w, w.2 ∈ B → ∃ A ∈ 𝒟, w ∈ A) ∧
        ∀ A ∈ 𝒟, IsPreconnected A ∧ (∀ w ∈ A, w.2 ∈ B) ∧
          (∃ (t : C(Ici r₀, ℝ)) (s : Fin n → C(Ici r₀, ℝ)), IsAlgebraic ℝ[X] t ∧
            (∀ i, IsAlgebraic ℝ[X] (s i)) ∧ ∀ r : Ici r₀, (t r, (r : ℝ), fun i => s i r) ∈ A) ∧
          ∀ G ∈ 𝒢, IsZeroOrNeZeroOn (fun w => (G.map (pointEval w.2)).eval w.1) A := by
  classical
  choose! c hc hc0 using hlead
  set Q := ∏ G ∈ 𝒢, G with hQ
  have hQc : Q.leadingCoeff = MvPolynomial.C (∏ G ∈ 𝒢, c G) := by
    rw [hQ, leadingCoeff_prod, map_prod]
    exact Finset.prod_congr rfl hc
  have hQc0 : ∀ r, r₁ ≤ r → (∏ G ∈ 𝒢, c G).eval r ≠ 0 := fun r hr => by
    rw [eval_prod]
    exact Finset.prod_ne_zero_iff.2 fun G hG => hc0 G hG r hr
  have hne : ∀ {G : (MvPolynomial (Fin n) ℝ[X])[X]} {c : ℝ[X]}, G.leadingCoeff = MvPolynomial.C c →
      (∀ r, r₁ ≤ r → c.eval r ≠ 0) →
        ∀ z : ℝ × (Fin n → ℝ), r₁ ≤ z.1 → pointEval z G.leadingCoeff ≠ 0 := fun h h0 z hz => by
    rw [h, pointEval_C]
    exact h0 _ hz
  choose! T hT using fun G hG => exists_forall_rootCount_eq (hne (hc G hG) (hc0 G hG))
  obtain ⟨TQ, hTQ⟩ := exists_forall_rootCount_eq (hne hQc hQc0)
  refine ⟨TQ ∪ 𝒢.biUnion T, fun r₀ B hr hB hz => ?_⟩
  have hQ0 := fun z hz => hne hQc hQc0 z (hr.trans hz)
  obtain ⟨m, hm⟩ := hTQ B (fun z hz => hr.trans (hB.le_fst z hz)) fun q hq =>
    hz q (Finset.mem_union_left _ hq)
  obtain ⟨k, ξ, hξ, hroot⟩ := exists_continuous_roots (monic_monicFamily hQ0)
    (natDegree_monicFamily hQ0) (continuous_coeff_monicFamily hQ0) hB.preconnected
    fun z hz => (rootCount_monicFamily hQ0 (hB.le_fst z hz)).trans (hm z hz)
  have hmono : ∀ z ∈ B, StrictMono fun i => ξ i z := fun z hz => (hroot z hz).1
  obtain ⟨s, hs, hsB⟩ := hB.exists_section
  refine ⟨stackCells B ξ, fun w hw => (existsUnique_stackCells hmono hw).exists, fun A hA =>
    ⟨isPreconnected_of_mem_stackCells hB.preconnected hξ hmono hA,
      fun w hw => snd_mem_of_mem_stackCells hA hw, ?_, fun G hG => ?_⟩⟩
  · have hσ : Continuous fun r : Ici r₀ => ((r : ℝ), fun i => s i r) := by fun_prop
    obtain ⟨t, ht, htA⟩ := exists_isAlgebraic_section hmono hsB
      (a := fun i => ⟨fun r => ξ i ((r : ℝ), fun i => s i r), (hξ i).comp_continuous hσ hsB⟩)
      (fun i => isAlgebraic_of_isRoot hQc (fun r h => hQc0 r (hr.trans h)) hs fun r =>
        (isRoot_monicFamily hQ0 (hB.le_fst _ (hsB r))).1 (((hroot _ (hsB r)).2 _).2 ⟨i, rfl⟩))
      (fun i r => rfl) hA
    exact ⟨t, s, ht, hs, htA⟩
  · have hG0 := fun z hz => hne (hc G hG) (hc0 G hG) z (hr.trans hz)
    obtain ⟨m, hm⟩ := hT G hG B (fun z hz => hr.trans (hB.le_fst z hz)) fun q hq =>
      hz q (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨G, hG, hq⟩))
    have hAr : ∀ w ∈ A, r₀ ≤ w.2.1 := fun w hw => hB.le_fst _ (snd_mem_of_mem_stackCells hA hw)
    refine (isZeroOrNeZeroOn_of_mem_stackCells hB.preconnected ⟨_, hsB ⟨r₀, self_mem_Ici⟩⟩ hξ hmono
      (monic_monicFamily hG0) (natDegree_monicFamily hG0) (continuous_coeff_monicFamily hG0)
      (fun z hz => (rootCount_monicFamily hG0 (hB.le_fst z hz)).trans (hm z hz))
      (fun z hz u hu => ((hroot z hz).2 u).1 ((isRoot_monicFamily hQ0 (hB.le_fst z hz)).2 ?_))
      hA).imp (fun h w hw => (isRoot_monicFamily hG0 (hAr w hw)).1 (h w hw)) fun h w hw h0 =>
        h w hw ((isRoot_monicFamily hG0 (hAr w hw)).2 h0)
    exact eval_eq_zero_of_dvd_of_eval_eq_zero (Polynomial.map_dvd _ (Finset.dvd_prod_of_mem _ hG))
      ((isRoot_monicFamily hG0 (hB.le_fst z hz)).1 hu)

/-- **The decomposition over a ray adapted to finitely many polynomials.** -/
theorem exists_rayCells (n : ℕ) (P : Finset (MvPolynomial (Fin n) ℝ[X])) (R : ℝ) :
    ∃ r₀, R ≤ r₀ ∧ ∃ 𝒞 : Finset (Set (ℝ × (Fin n → ℝ))),
      (∀ z : ℝ × (Fin n → ℝ), r₀ ≤ z.1 → ∃ A ∈ 𝒞, z ∈ A) ∧
      ∀ A ∈ 𝒞, IsRayCell r₀ A ∧ ∀ p ∈ P, IsZeroOrNeZeroOn (fun z => pointEval z p) A := by
  classical
  induction n generalizing R with
  | zero =>
    obtain ⟨r₀, hR, hr₀⟩ := exists_forall_eval_ne_zero (P.image (MvPolynomial.coeff 0)) R
    refine ⟨r₀, hR, {Ici r₀ ×ˢ univ},
      fun z hz => ⟨_, Finset.mem_singleton_self _, hz, mem_univ _⟩, ?_⟩
    simp only [Finset.mem_singleton, forall_eq]
    refine ⟨⟨isPreconnected_Ici.prod isPreconnected_univ, fun z hz => hz.1, Fin.elim0,
      fun i => i.elim0, fun r => ⟨r.2, mem_univ _⟩⟩, fun p hp => ?_⟩
    rw [MvPolynomial.eq_C_of_isEmpty p]
    simp only [pointEval_C]
    by_cases h0 : MvPolynomial.coeff 0 p = 0
    · exact Or.inl fun z _ => by simp [h0]
    · exact Or.inr fun z hz => hr₀ z.1 hz.1 _ (Finset.mem_image_of_mem _ hp) h0
  | succ n ih =>
    set P' := P.filter fun p => p ≠ 0 with hP'
    have hne : (MvPolynomial.X 0 * ∏ p ∈ P', MvPolynomial.homogeneousComponent p.totalDegree p :
        MvPolynomial (Fin (n + 1)) ℝ[X]) ≠ 0 :=
      mul_ne_zero (MvPolynomial.X_ne_zero _) (Finset.prod_ne_zero_iff.2 fun p hp =>
        homogeneousComponent_totalDegree_ne_zero (Finset.mem_filter.1 hp).2)
    obtain ⟨v, hv⟩ : ∃ v : Fin (n + 1) → ℝ, MvPolynomial.eval (fun i => C (v i))
        (MvPolynomial.X 0 * ∏ p ∈ P', MvPolynomial.homogeneousComponent p.totalDegree p :
          MvPolynomial (Fin (n + 1)) ℝ[X]) ≠ 0 := by
      by_contra! h
      refine hne (MvPolynomial.funext_set (fun _ => range C)
        (fun _ => infinite_range_of_injective C_injective) fun x hx => ?_)
      choose v hv using fun i => hx i (mem_univ i)
      rw [← funext hv, h v, map_zero]
    rw [map_mul, MvPolynomial.eval_X, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hv
    obtain ⟨hv0, hvP⟩ := hv
    rw [Ne, C_eq_zero] at hv0
    set c : MvPolynomial (Fin (n + 1)) ℝ[X] → ℝ[X] := fun p =>
      MvPolynomial.eval (fun i => C (v i)) (MvPolynomial.homogeneousComponent p.totalDegree p)
      with hc
    set F := sheared (n := n) fun i => C (v i) with hF
    have hlead : ∀ p ∈ P', (F p).leadingCoeff = MvPolynomial.C (c p) := fun p hp => by
      obtain ⟨h1, h2⟩ := natDegree_sheared_le (fun i => C (v i)) p
      rw [leadingCoeff, natDegree_eq_of_le_of_coeff_ne_zero h1, h2]
      rw [h2]
      simpa using hvP p hp
    obtain ⟨r₁, hR, hr₁⟩ := exists_forall_eval_ne_zero (P'.image c) R
    obtain ⟨T, hT⟩ := exists_cylinder (r₁ := r₁) (P'.image F) (by
      simp only [Finset.forall_mem_image]
      exact fun p hp => ⟨c p, hlead p hp, fun r hr =>
        hr₁ r hr _ (Finset.mem_image_of_mem _ hp) (hvP p hp)⟩)
    obtain ⟨r₀, hr, 𝒞, hcov, h𝒞⟩ := ih T r₁
    choose! 𝒟 hD h𝒟 using fun B hB => hT r₀ B hr (h𝒞 B hB).1 (h𝒞 B hB).2
    set g : ℝ × (ℝ × (Fin n → ℝ)) → ℝ × (Fin (n + 1) → ℝ) := fun w =>
      (w.2.1, w.1 • v + Fin.cons (α := fun _ => ℝ) 0 w.2.2) with hg
    have hgc : Continuous g := by
      refine (continuous_fst.comp continuous_snd).prodMk
        ((continuous_fst.smul continuous_const).add (continuous_pi fun i => ?_))
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using continuous_const
      · simp only [Fin.cons_succ]
        exact (continuous_apply j).comp (continuous_snd.comp continuous_snd)
    refine ⟨r₀, hR.trans hr, (𝒞.biUnion 𝒟).image fun A => g '' A, fun z hz => ?_, ?_⟩
    · set w : ℝ × (ℝ × (Fin n → ℝ)) :=
        (z.2 0 / v 0, z.1, fun i => z.2 i.succ - z.2 0 / v 0 * v i.succ) with hw
      have hgw : g w = z := by
        refine Prod.ext rfl (funext fun i => Fin.cases ?_ (fun j => ?_) i) <;> simp [hg, hw, hv0]
      obtain ⟨B, hB, hwB⟩ := hcov w.2 hz
      obtain ⟨A, hA, hwA⟩ := hD B hB w hwB
      exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_biUnion.2 ⟨B, hB, hA⟩), w, hwA, hgw⟩
    · simp only [Finset.forall_mem_image, Finset.mem_biUnion]
      rintro A ⟨B, hB, hA⟩
      obtain ⟨hAc, hAB, ⟨t, s, ht, hs, hts⟩, hAz⟩ := h𝒟 B hB A hA
      refine ⟨⟨hAc.image g hgc.continuousOn, ?_, ?_⟩, fun p hp => ?_⟩
      · rintro _ ⟨w, hw, rfl⟩
        exact (h𝒞 B hB).1.le_fst _ (hAB w hw)
      · refine ⟨fun i => C (v i) • t + Fin.cons (α := fun _ => C(Ici r₀, ℝ)) 0 s i,
          fun i => (ht.smul _).add (Fin.cases isAlgebraic_zero hs i), fun r => ⟨_, hts r, ?_⟩⟩
        refine Prod.ext rfl (funext fun i => Fin.cases ?_ (fun j => ?_) i) <;>
          simp [hg, Algebra.smul_def, algebraMap_ray_apply, mul_comm]
      · by_cases hp0 : p = 0
        · exact Or.inl fun z _ => by simp [hp0]
        have h := hAz (F p) (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hp, hp0⟩))
        simp only [hF, eval_map_sheared] at h
        exact h.imp (fun h => forall_mem_image.2 h) fun h => forall_mem_image.2 h

/-- **Curve selection at infinity.**  If a polynomial is unbounded above on a real algebraic set,
then the set contains a continuous curve of algebraic functions along which the polynomial is the
parameter. -/
theorem exists_curve_atTop (P : Finset (MvPolynomial (Fin n) ℝ)) (N : MvPolynomial (Fin n) ℝ)
    (h : ∀ R : ℝ, ∃ x : Fin n → ℝ, (∀ p ∈ P, MvPolynomial.eval x p = 0) ∧
      R ≤ MvPolynomial.eval x N) :
    ∃ (r₀ : ℝ) (s : ℝ → Fin n → ℝ), ContinuousOn s (Ici r₀) ∧
      (∀ r, r₀ ≤ r → (∀ p ∈ P, MvPolynomial.eval (s r) p = 0) ∧ MvPolynomial.eval (s r) N = r) ∧
      ∀ i, ∃ q : ℝ[X][X], q ≠ 0 ∧ ∀ r, r₀ ≤ r → (q.eval (C (s r i))).eval r = 0 := by
  classical
  obtain ⟨r₀, -, 𝒞, hcov, h𝒞⟩ := exists_rayCells n
    (insert (MvPolynomial.map C N - MvPolynomial.C X) (P.image (MvPolynomial.map C))) 0
  obtain ⟨x, hx, hN⟩ := h r₀
  obtain ⟨A, hA, hxA⟩ := hcov (MvPolynomial.eval x N, x) hN
  obtain ⟨hcell, hz⟩ := h𝒞 A hA
  obtain ⟨s, hs, hsA⟩ := hcell.exists_section
  have hmap : ∀ (z : ℝ × (Fin n → ℝ)) (p : MvPolynomial (Fin n) ℝ),
      pointEval z (MvPolynomial.map C p) = MvPolynomial.eval z.2 p := fun z p =>
    RingHom.congr_fun (f := (pointEval z).comp (MvPolynomial.map C))
      (MvPolynomial.ringHom_ext (fun a => by simp [pointEval_C]) fun i => by simp [pointEval_X]) p
  have hzero := fun q hq (h0 : pointEval (MvPolynomial.eval x N, x) q = 0) =>
    (hz q hq).resolve_right fun h' => h' _ hxA h0
  simp only [Finset.forall_mem_insert, Finset.forall_mem_image, map_sub, hmap, pointEval_C, eval_X,
    sub_self, forall_const, sub_eq_zero] at hzero
  have hpr : ∀ r, r₀ ≤ r → ((projIci r₀ r : Ici r₀) : ℝ) = r := fun r hr => max_eq_right hr
  have hsr : ∀ r, r₀ ≤ r → (r, fun i => s i (projIci r₀ r)) ∈ A := fun r hr => by
    have := hsA (projIci r₀ r)
    rwa [hpr r hr] at this
  refine ⟨r₀, fun r i => s i (projIci r₀ r), ?_, fun r hr =>
    ⟨fun p hp => ?_, ?_⟩, fun i => ?_⟩
  · refine (continuous_pi fun i => (s i).continuous.comp ?_).continuousOn
    exact (continuous_const.max continuous_id).subtype_mk _
  · exact hzero.2 hp (hx p hp) (r, _) (hsr r hr)
  · exact hzero.1 (r, _) (hsr r hr)
  · obtain ⟨q, hq, h0⟩ := hs i
    refine ⟨q, hq, fun r hr => ?_⟩
    have h1 := hom_eval₂ q (algebraMap ℝ[X] C(Ici r₀, ℝ))
      (ContinuousMap.evalAlgHom ℝ ℝ (projIci r₀ r) : C(Ici r₀, ℝ) →+* ℝ) (s i)
    have h2 : (ContinuousMap.evalAlgHom ℝ ℝ (projIci r₀ r) : C(Ici r₀, ℝ) →+* ℝ).comp
        (algebraMap ℝ[X] C(Ici r₀, ℝ)) = evalRingHom r := by
      ext <;> simp [algebraMap_ray_apply, hpr r hr]
    rw [← aeval_def, h0, map_zero, h2, eval₂_evalRingHom] at h1
    exact h1.symm

end FurtherProofs.SeidelSmith
