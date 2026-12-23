import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Degree
import Canon.FurtherTheorems.PointedHopf.RootVector
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-!
# Modules of functions on the root lattice

Let the generators `x_i` of `U(D, 0)` act on the functions on the root lattice by translation by the
simple root `α_i` and multiplication by a function `c_i`.  The Serre relations are equations between
the `c_i`.  The monomials in the `x_i` move the functions supported at one point.  When the `x_i`
act as zero at the multiples of some `γ ≠ 0` and monomials lead to all of these, one vector has
infinitely many images that are invariant up to characters.

## Main statements

* `FurtherTheorems.PointedHopf.LatticeModule.iterate_ad_gen`: the iterated braided commutators.
* `FurtherTheorems.PointedHopf.LatticeModule.exists_semiinvariants`: the criterion for infinitely many
  invariants.
-/

noncomputable section

open FreeAlgebra GarsideBaxter.FiniteGeneration.Pointed

namespace FurtherTheorems.PointedHopf.LatticeModule

variable {θ : ℕ} {Γ k : Type*} [CommGroup Γ] [Field k]

/-- Translation of the functions on the root lattice by `v`, followed by multiplication by `c`. -/
def shift (v : Fin θ → ℤ) (c : (Fin θ → ℤ) → k) : Module.End k ((Fin θ → ℤ) → k) where
  toFun f δ := c δ * f (δ + v)
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _

/-- The value of a translated function. -/
theorem shift_apply (v : Fin θ → ℤ) (c f : (Fin θ → ℤ) → k) (δ : Fin θ → ℤ) :
    shift v c f δ = c δ * f (δ + v) := rfl

/-- The product of two translations. -/
theorem shift_mul (v v' : Fin θ → ℤ) (c c' : (Fin θ → ℤ) → k) :
    shift v c * shift v' c' = shift (v + v') fun δ => c δ * c' (δ + v) :=
  LinearMap.ext fun f => funext fun δ => by
    simp only [Module.End.mul_apply, shift_apply, mul_assoc, add_assoc]

/-- The translate of a function supported at one point. -/
theorem shift_single (v w : Fin θ → ℤ) (c : (Fin θ → ℤ) → k) :
    shift v c (Pi.single w 1) = c (w - v) • Pi.single (w - v) 1 := by
  funext δ
  rw [shift_apply, Pi.smul_apply, smul_eq_mul]
  obtain rfl | h := eq_or_ne δ (w - v)
  · rw [sub_add_cancel, Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne fun h' => h (eq_sub_of_add_eq h'), mul_zero,
      mul_zero]

variable (D : FiniteCartanDatum θ Γ k)

/-- The character `∏ χ_i ^ v_i`. -/
def character (v : Fin θ → ℤ) : Γ →* kˣ := D.characterAt (Finsupp.equivFunOnFinite.symm v)

/-- The values of the character. -/
theorem character_apply (v : Fin θ → ℤ) (g : Γ) : character D v g = ∏ i, D.χ i g ^ v i := by
  rw [character, FiniteCartanDatum.characterAt, MonoidHom.finsetProd_apply]
  exact Finset.prod_congr rfl fun i _ => MonoidHom.zpow_apply _ _ _

/-- Characters of sums. -/
theorem character_add (v v' : Fin θ → ℤ) (g : Γ) :
    character D (v + v') g = character D v g * character D v' g := by
  simp [character_apply, zpow_add, Finset.prod_mul_distrib]

/-- The character of `n α_i + α_j`. -/
theorem character_nsmul_add (i j : Fin θ) (n : ℕ) (g : Γ) :
    character D (n • Pi.single i 1 + Pi.single j 1) g = D.χ i g ^ n * D.χ j g := by
  have h : ∀ i, character D (Pi.single i 1) g = D.χ i g := fun i => by
    rw [character_apply, Finset.prod_eq_single i
      (fun j _ h => by rw [Pi.single_eq_of_ne h, zpow_zero]) (by simp), Pi.single_eq_same, zpow_one]
  rw [character_add, h]
  congr 1
  induction n with
  | zero => simp [character_apply]
  | succ n ih => rw [succ_nsmul, character_add, h, ih, pow_succ]

/-- The action of the group: the function supported at `v` has the inverse of the character of
`v`. -/
def torus : Γ →* Module.End k ((Fin θ → ℤ) → k) where
  toFun g := shift 0 fun δ => (((character D δ g)⁻¹ : kˣ) : k)
  map_one' := LinearMap.ext fun f => funext fun δ => by
    simp only [map_one, inv_one, Units.val_one, shift_apply, one_mul, add_zero,
      Module.End.one_apply]
  map_mul' g h := by simp [shift_mul, mul_comm]

/-- The action of a group element. -/
theorem torus_apply (g : Γ) :
    torus D g = shift 0 fun δ => (((character D δ g)⁻¹ : kˣ) : k) := rfl

/-- The group acts on translations by characters. -/
theorem torus_mul_shift_mul_torus (g : Γ) (v : Fin θ → ℤ) (c : (Fin θ → ℤ) → k) :
    torus D g * shift v c * torus D g⁻¹ = (character D v g : k) • shift v c := by
  refine LinearMap.ext fun f => funext fun δ => ?_
  simp only [torus_apply, shift_mul, shift_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    character_add, map_inv, inv_inv, Units.val_mul, zero_add, add_zero]
  linear_combination (character D v g * c δ * f (δ + v)) * Units.inv_mul (character D δ g)

section Steps

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]

/-- The coefficients of the iterated braided commutators, for generators that act by steps `u_i`
with coefficients `c_i`. -/
def string (u : Fin θ → V) (c : Fin θ → V → k) (i j : Fin θ) : ℕ → V → k
  | 0 => c j
  | n + 1 => fun δ => c i δ * string u c i j n (δ + u i) -
      ((D.χ i (D.g i) ^ n * D.χ j (D.g i) : kˣ) : k) *
        (string u c i j n δ * c i (δ + (n • u i + u j)))

variable {D}

/-- Coefficients that are pulled back along an affine map. -/
theorem string_comp (f : V →+ W) (p : W) (u : Fin θ → V) (c : Fin θ → W → k) (i j : Fin θ) (n : ℕ)
    (δ : V) : string D u (fun a v => c a (f v + p)) i j n δ =
      string D (fun a => f (u a)) c i j n (f δ + p) := by
  induction n generalizing δ with
  | zero => rfl
  | succ n ih => simp only [string, ih, map_add, map_nsmul, add_right_comm _ p]

/-- The commutators vanish where both generators do. -/
theorem string_apply_eq_zero {u : Fin θ → V} {c : Fin θ → V → k} {i j : Fin θ} {v : V}
    (hi : c i v = 0) (hj : c j v = 0) (n : ℕ) : string D u c i j n v = 0 := by
  induction n with
  | zero => exact hj
  | succ n ih => simp [string, hi, ih]

/-- The commutators vanish when one of the generators does. -/
theorem string_eq_zero {u : Fin θ → V} {c : Fin θ → V → k} {i j : Fin θ} (h : c i = 0 ∨ c j = 0)
    {n : ℕ} (hn : n ≠ 0) : string D u c i j n = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  obtain h | h := h
  · funext δ
    simp [string, h]
  · have h0 : ∀ n, string D u c i j n = 0 := fun n => by
      induction n with
      | zero => exact h
      | succ n ih => funext δ; simp [string, ih]
    exact h0 _

/-- The coefficient of a monomial, for generators that act by steps `u_i` with coefficients
`c_i`. -/
def coefficient (u : Fin θ → V) (c : Fin θ → V → k) : List (Fin θ) → V → k
  | [], _ => 1
  | a :: w, v => c a v * coefficient u c w (v + u a)

/-- Coefficients that are pulled back along an affine map. -/
theorem coefficient_comp (f : V →+ W) (p : W) (u : Fin θ → V) (c : Fin θ → W → k)
    (w : List (Fin θ)) (v : V) : coefficient u (fun a v => c a (f v + p)) w v =
      coefficient (fun a => f (u a)) c w (f v + p) := by
  induction w generalizing v with
  | nil => rfl
  | cons a w ih => rw [coefficient, coefficient, ih, map_add, add_right_comm]

end Steps

variable (c : Fin θ → (Fin θ → ℤ) → k)

/-- The action of the generators `x_i`. -/
def gen (i : Fin θ) : Module.End k ((Fin θ → ℤ) → k) := shift (Pi.single i 1) (c i)

/-- The iterated braided commutators. -/
theorem iterate_ad_gen (i j : Fin θ) (n : ℕ) : (D.ad (gen c) (torus D) i)^[n] (gen c j) =
    shift (n • Pi.single i 1 + Pi.single j 1) (string D (fun a => Pi.single a 1) c i j n) := by
  induction n with
  | zero => simp [gen, string]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, FiniteCartanDatum.ad, torus_mul_shift_mul_torus,
      character_nsmul_add, gen, smul_mul_assoc, shift_mul, shift_mul]
    refine LinearMap.ext fun f => funext fun δ => ?_
    simp only [shift_apply, LinearMap.sub_apply, LinearMap.smul_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, string, succ_nsmul, add_comm, add_left_comm]
    ring

/-- A monomial acts by a translation. -/
theorem lift_wordProd (w : List (Fin θ)) : lift k (gen c) (wordProd w) =
    shift (wordDegree w) (coefficient (fun a => Pi.single a 1) c w) := by
  induction w with
  | nil => exact (map_one _).trans (LinearMap.ext fun f => funext fun δ => by
      simp [shift_apply, coefficient])
  | cons a w ih =>
    rw [wordProd_cons, map_mul, lift_ι_apply, ih, gen, shift_mul, wordDegree_cons]
    rfl

/-- The powers of a monomial move the function supported at one point. -/
theorem exists_pow_single {w : List (Fin θ)} {v : Fin θ → ℤ} (h : ∀ n : ℕ,
    coefficient (fun a => Pi.single a 1) c w (v - (n + 1) • wordDegree w) ≠ 0) (n : ℕ) :
    ∃ r : k, r ≠ 0 ∧ lift k (gen c) (wordProd w ^ n) (Pi.single v 1) =
      r • Pi.single (v - n • wordDegree w) 1 := by
  induction n with
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | succ n ih =>
    obtain ⟨r, hr, h'⟩ := ih
    refine ⟨_, mul_ne_zero hr (h n), ?_⟩
    rw [pow_succ', map_mul, Module.End.mul_apply, h', map_smul, lift_wordProd, shift_single,
      smul_smul, sub_sub, ← succ_nsmul]

section Homogeneous

variable {c} {S : Set (Fin θ → ℤ)} {L : Set (Fin θ)}
  (hc : ∀ a δ, c a δ ≠ 0 → a ∈ L ∧ δ ∈ S ∧ δ + Pi.single a 1 ∈ S)

include hc

/-- A monomial acts between points at which the generators act. -/
theorem of_coefficient_ne_zero {w : List (Fin θ)} (hw : w ≠ []) {δ : Fin θ → ℤ}
    (h : coefficient (fun a => Pi.single a 1) c w δ ≠ 0) :
    (∀ a ∉ L, wordDegree w a = 0) ∧ δ ∈ S ∧ δ + wordDegree w ∈ S := by
  induction w generalizing δ with
  | nil => exact absurd rfl hw
  | cons a w ih =>
    obtain ⟨h1, h2, h3⟩ := hc a δ (left_ne_zero_of_mul h)
    have hne : ∀ b ∉ L, b ≠ a := fun b hb e => hb (e ▸ h1)
    rw [wordDegree_cons, ← add_assoc]
    by_cases hw' : w = []
    · subst hw'
      exact ⟨fun b hb => by simp [hne b hb], h2, by simpa using h3⟩
    · obtain ⟨h4, -, h5⟩ := ih hw' (right_ne_zero_of_mul h)
      exact ⟨fun b hb => by simp [hne b hb, h4 b hb], h2, h5⟩

/-- A homogeneous element acts by a translation between points at which the generators act. -/
theorem exists_lift_of_mem_freePiece {β : Fin θ → ℤ} (hβ : β ≠ 0) {u : FreeAlgebra k (Fin θ)}
    (hu : u ∈ freePiece k β) : ∃ e, lift k (gen c) u = shift β e ∧ ∀ δ, e δ ≠ 0 →
      (∀ a ∉ L, β a = 0) ∧ δ ∈ S ∧ δ + β ∈ S := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨w, rfl, rfl⟩ := hu
    exact ⟨_, lift_wordProd c w, fun δ =>
      of_coefficient_ne_zero hc fun h => hβ (by rw [h, wordDegree_nil])⟩
  | zero => exact ⟨0, LinearMap.ext fun f => funext fun δ => by simp [shift_apply], by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨e, he, he'⟩ := hu
    obtain ⟨e₁, he₁, he₁'⟩ := hv
    refine ⟨e + e₁, ?_, fun δ hδ => ?_⟩
    · rw [map_add, he, he₁]
      exact LinearMap.ext fun f => funext fun δ => (add_mul _ _ _).symm
    · by_cases h : e δ = 0
      · exact he₁' δ fun h' => hδ (by simp [h, h'])
      · exact he' δ h
  | smul r u _ hu =>
    obtain ⟨e, he, he'⟩ := hu
    refine ⟨r • e, ?_, fun δ hδ => he' δ (right_ne_zero_of_mul hδ)⟩
    rw [map_smul, he]
    exact LinearMap.ext fun f => funext fun δ => (mul_assoc _ _ _).symm

/-- The third and higher powers of a homogeneous element act as zero when no two points differ by
three times its degree. -/
theorem lift_pow_eq_zero {β : Fin θ → ℤ} (hβ : β ≠ 0) {u : FreeAlgebra k (Fin θ)}
    (hu : u ∈ freePiece k β) (h : (∀ a ∉ L, β a = 0) → ∀ δ ∈ S, δ + 3 • β ∉ S) {N : ℕ}
    (hN : 3 ≤ N) : lift k (gen c) u ^ N = 0 := by
  obtain ⟨e, he, he'⟩ := exists_lift_of_mem_freePiece hc hβ hu
  refine pow_eq_zero_of_le hN (LinearMap.ext fun f => funext fun δ => ?_)
  rw [he, pow_succ, pow_succ, pow_one]
  change e δ * (e (δ + β) * (e (δ + β + β) * _)) = 0
  by_contra h0
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h0
  obtain ⟨h3, h4, -⟩ := he' δ h1
  refine h h3 δ h4 ?_
  have h5 := (he' _ (left_ne_zero_of_mul (right_ne_zero_of_mul h2))).2.2
  rwa [show δ + 3 • β = δ + β + β + β by rw [succ_nsmul, two_nsmul, ← add_assoc, ← add_assoc]]

end Homogeneous

variable {D c} {lam : D.LinkingParameters} (hlam : lam.scalar = 0)
  (hc : ∀ a b, a ≠ b → string D (fun a => Pi.single a 1) c a b (D.serreExp a b) = 0)

/-- The representation of `U(D, 0)` on the functions on the root lattice. -/
def rep : LinkedHopfAlgebra lam →ₐ[k] Module.End k ((Fin θ → ℤ) → k) :=
  LinkedHopfAlgebra.lift (gen c) (torus D)
    (fun g i => by
      rw [gen, torus_mul_shift_mul_torus, ← zero_add (Pi.single i 1), ← zero_nsmul (Pi.single i 1),
        character_nsmul_add, pow_zero, one_mul])
    (fun a b hab _ => by
      rw [iterate_ad_gen, hc a b hab]
      exact LinearMap.ext fun f => funext fun δ => zero_mul _)
    (fun a b hab h => by
      have e : D.serreExp a b = 1 := by
        rw [QuantumGroup.CartanDatum.serreExp, D.cartan_eq_zero_of_component_ne h]
        rfl
      have h0 := iterate_ad_gen D c a b 1
      rw [← e, hc a b hab.ne, e] at h0
      rw [hlam]
      exact h0.trans (LinearMap.ext fun f => funext fun δ => by simp [shift_apply]))

/-- The representation on polynomials in the generators. -/
theorem rep_lift (u : FreeAlgebra k (Fin θ)) :
    rep hlam hc (lift k (LinkedHopfAlgebra.x lam) u) = lift k (gen c) u :=
  DFunLike.congr_fun (FreeAlgebra.hom_ext (funext fun i => by simp [rep]) :
    (rep hlam hc).comp (lift k (LinkedHopfAlgebra.x lam)) = lift k (gen c)) u

/-- **A criterion for infinitely many invariants.**  Let the Serre relations hold on the functions
on the root lattice.  Let the powers of a monomial `y` of degree `γ ≠ 0` move the function supported
at the degree of a monomial `p` without end, let `p` move the results to the points `-n γ`, and let
the generators act as zero on the functions supported there.  Then the images are linearly
independent, and invariant up to the powers of the character of `γ`. -/
theorem exists_semiinvariants {p y : List (Fin θ)} (hy0 : wordDegree y ≠ 0)
    (hy : ∀ n : ℕ, coefficient (fun a => Pi.single a 1) c y
      (wordDegree p - (n + 1) • wordDegree y) ≠ 0)
    (hp : ∀ n : ℕ, coefficient (fun a => Pi.single a 1) c p (-(n • wordDegree y)) ≠ 0)
    (h0 : ∀ i (n : ℕ), c i (-(n • wordDegree y) - Pi.single i 1) = 0) :
    ∃ (f : (Fin θ → ℤ) → k) (a : ℕ → LinkedHopfAlgebra lam),
      LinearIndependent k (fun n => rep hlam hc (a n) f) ∧ ∀ n,
        (∀ i, rep hlam hc (LinkedHopfAlgebra.x lam i) (rep hlam hc (a n) f) = 0) ∧
        ∀ g, rep hlam hc (LinkedHopfAlgebra.group lam g) (rep hlam hc (a n) f) =
          (character D (wordDegree y) g : k) ^ n • rep hlam hc (a n) f := by
  have key : ∀ n : ℕ, ∃ r : k, r ≠ 0 ∧ rep hlam hc (lift k (LinkedHopfAlgebra.x lam)
      (wordProd p * wordProd y ^ n)) (Pi.single (wordDegree p) 1) =
        r • Pi.single (-(n • wordDegree y)) 1 := fun n => by
    obtain ⟨r, hr, h⟩ := exists_pow_single c hy n
    refine ⟨_, mul_ne_zero hr (hp n), ?_⟩
    rw [rep_lift, map_mul, Module.End.mul_apply, h, map_smul, lift_wordProd, shift_single,
      smul_smul, sub_right_comm, sub_self, zero_sub]
  choose r hr h using key
  refine ⟨Pi.single (wordDegree p) 1, fun n => lift k (LinkedHopfAlgebra.x lam)
    (wordProd p * wordProd y ^ n), ?_, fun n => ?_⟩ <;> simp only [h]
  · refine linearIndependent_iff'.2 fun s g hg n hn => ?_
    have h1 := congrFun hg (-(n • wordDegree y))
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem n hn fun m _ hm => ?_, Pi.smul_apply,
      Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, smul_eq_mul, mul_one] at h1
    · exact (mul_eq_zero.1 h1).resolve_right (hr n)
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hy0
      rw [Pi.smul_apply, Pi.smul_apply, Pi.single_eq_of_ne fun h2 => hm ?_, smul_zero, smul_zero]
      simpa [show wordDegree y i ≠ 0 from hi, eq_comm] using congrFun h2 i
  · refine ⟨fun i => ?_, fun g => ?_⟩
    · have e : rep hlam hc (LinkedHopfAlgebra.x lam i) = gen c i := LinkedHopfAlgebra.lift_x ..
      rw [e, gen, map_smul, shift_single, h0, zero_smul, smul_zero]
    · have e : rep hlam hc (LinkedHopfAlgebra.group lam g) = torus D g :=
        LinkedHopfAlgebra.lift_group ..
      rw [e, torus_apply, map_smul, shift_single, sub_zero, smul_comm]
      congr 1
      rw [character_apply, character_apply, ← Finset.prod_inv_distrib, ← Units.val_pow_eq_pow_val,
        ← Finset.prod_pow]
      refine congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
      simp [zpow_mul']

end FurtherTheorems.PointedHopf.LatticeModule

end
