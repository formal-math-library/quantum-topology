import Canon.Lemmas.LanglandsSatake.Fibre.FamilyFrame
import Canon.Lemmas.LanglandsSatake.Fibre.WindowFrame
import Canon.Lemmas.LanglandsSatake.Fibre.WindowSplit
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Translating families of windows

The substitution `t ↦ t + s` carries the window of `tᵃ (t - s)ᶜ` to that of `tᶜ (t + s)ᵃ`, so
with `s ↦ -s` it is an automorphism of a family of windows with roots at `0` and `s`: it is the
identity at `s = 0`, and where `s` is invertible it exchanges the windows at the two roots.  It
carries inclusions of windows and lattices of frames to the same things for the substituted
polynomials.

## Main definitions

* `LanglandsSatake.rootSplit`: the windows at `0` and at `s` inside that of `tᵃ (t - s)ᶜ`.

## Main results

* `LanglandsSatake.windowTranslation_map`, `LanglandsSatake.windowTranslation_map_eq_one`.
* `LanglandsSatake.windowInclusion_mul_translation`, `LanglandsSatake.map_frameWindow_translation`.
* `LanglandsSatake.IsRootMultiplier.dvd_windowLift`: the vectors at `0` keep their value there.
* `LanglandsSatake.rootSplit_mul_translation`: the exchange.
-/

noncomputable section

open Polynomial Matrix

namespace LanglandsSatake

variable {R : Type*} [CommRing R] {n m m' M a c : ℕ} {F G p q p₂ q₂ : R[X]}

/-- Substitutions commute with a change of rings. -/
theorem windowTranslation_map {S : Type*} [CommRing S] (φ : R →+* S) (s : R) :
    (windowTranslation n m s).map φ = windowTranslation n m (φ s) := by
  ext x y
  simp only [windowTranslation, Matrix.map_apply, Matrix.of_apply]
  split_ifs with h
  · rw [← coeff_map, taylor_X_pow, taylor_X_pow]
    simp [Polynomial.map_pow]
  · exact map_zero φ

/-- Where the parameter vanishes the substitution is the identity. -/
theorem windowTranslation_map_eq_one {S : Type*} [CommRing S] (φ : R →+* S) {s : R}
    (hs : φ s = 0) : (windowTranslation n m s).map φ = 1 := by
  rw [windowTranslation_map, hs, windowTranslation_zero]

/-- Opposite substitutions are inverse. -/
theorem windowTranslation_mul_neg (s : R) :
    windowTranslation n m s * windowTranslation n m (-s) = 1 := by
  rw [windowTranslation_mul, neg_add_cancel, windowTranslation_zero]

/-- The substituted monic polynomial is monic of the same degree. -/
theorem monic_taylor {F : R[X]} (hF : F.Monic) (hm : F.natDegree = m) (s : R) :
    (taylor s F).Monic ∧ (taylor s F).natDegree = m :=
  ⟨hF.comp_X_add_C s, (natDegree_taylor F s).trans hm⟩

/-- The lattice of a frame goes to that of the substituted frame. -/
theorem map_frameWindow_translation (hF : F.Monic) (hm : F.natDegree = m) (s : R)
    (B : Matrix (Fin n) (Fin n) R[X]) :
    (frameWindow F m B).map (windowTranslation n m s).vecMulLinear =
      frameWindow (taylor s F) m (B.map (taylor s)) := by
  have key : ∀ v : Fin n → R[X],
      windowRemainder F n m (B *ᵥ v) ᵥ* windowTranslation n m s =
        windowRemainder (taylor s F) n m (B.map (taylor s) *ᵥ fun b => taylor s (v b)) :=
    fun v => by
      rw [windowRemainder_vecMul_windowTranslation hF hm]
      exact congrArg _ (funext fun b => by simp [Matrix.mulVec, dotProduct, taylor_mul])
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨fun b => taylor s (v b), (key v).symm⟩
  · rintro _ ⟨w, rfl⟩
    refine ⟨_, ⟨fun b => taylor (-s) (w b), rfl⟩, (key _).trans ?_⟩
    refine congrArg (fun u => windowRemainder (taylor s F) n m (B.map (taylor s) *ᵥ u))
      (funext fun b => ?_)
    rw [taylor_taylor, add_neg_cancel, taylor_zero]

/-- A combination of the rows of an inclusion. -/
theorem vecMul_windowInclusion (f h : R[X]) (x : Fin n × Fin (2 * a) ⊕ Fin n × Fin c → R) :
    x ᵥ* windowInclusion n a c f h = windowRemainder ((f * h) ^ 2) n (2 * (a + c))
      (h • windowLift n (2 * a) (x ∘ Sum.inl) + (f ^ 2 * h) • windowLift n c (x ∘ Sum.inr)) := by
  classical
  let L : (Fin n × Fin (2 * a) ⊕ Fin n × Fin c → R) →ₗ[R] (Fin n → R[X]) :=
    (h • (1 : (Fin n → R[X]) →ₗ[R] _)) ∘ₗ windowLift n (2 * a) ∘ₗ LinearMap.funLeft R R Sum.inl +
      ((f ^ 2 * h) • (1 : (Fin n → R[X]) →ₗ[R] _)) ∘ₗ windowLift n c ∘ₗ
        LinearMap.funLeft R R Sum.inr
  have hL : windowRemainder ((f * h) ^ 2) n (2 * (a + c)) ∘ₗ L =
      (windowInclusion n a c f h).vecMulLinear := by
    refine LinearMap.pi_ext' fun r => LinearMap.ext_ring ?_
    have hpi : ∀ {l : ℕ} (b : Fin n) (i : Fin l) (u : R[X]),
        u • windowLift n l (Pi.single (b, i) (1 : R)) = Pi.single b (u * X ^ (i : ℕ)) :=
      fun b i u => by rw [windowLift_single, ← Pi.single_smul, smul_eq_mul]
    rcases r with ⟨b, i⟩ | ⟨b, i⟩
    · have h1 : LinearMap.funLeft R R Sum.inl
          (Pi.single (Sum.inl (b, i) : Fin n × Fin (2 * a) ⊕ Fin n × Fin c) (1 : R)) =
          Pi.single (b, i) 1 := funext fun z => by simp [LinearMap.funLeft, Pi.single_apply]
      have h2 : LinearMap.funLeft R R Sum.inr
          (Pi.single (Sum.inl (b, i) : Fin n × Fin (2 * a) ⊕ Fin n × Fin c) (1 : R)) = 0 :=
        funext fun z => by simp [LinearMap.funLeft]
      simp [L, h1, h2, hpi, windowInclusion]
    · have h1 : LinearMap.funLeft R R Sum.inr
          (Pi.single (Sum.inr (b, i) : Fin n × Fin (2 * a) ⊕ Fin n × Fin c) (1 : R)) =
          Pi.single (b, i) 1 := funext fun z => by simp [LinearMap.funLeft, Pi.single_apply]
      have h2 : LinearMap.funLeft R R Sum.inl
          (Pi.single (Sum.inr (b, i) : Fin n × Fin (2 * a) ⊕ Fin n × Fin c) (1 : R)) = 0 :=
        funext fun z => by simp [LinearMap.funLeft]
      simp [L, h1, h2, hpi, windowInclusion]
  exact (LinearMap.congr_fun hL x).symm

/-- Inclusions of windows go to inclusions of the substituted windows. -/
theorem windowInclusion_mul_translation {f h : R[X]} (hf : f.Monic) (hfa : f.natDegree = a)
    (hh : h.Monic) (hhc : h.natDegree = c) (s : R) :
    windowInclusion n a c f h * windowTranslation n (2 * (a + c)) s =
      Matrix.fromBlocks (windowTranslation n (2 * a) s) 0 0 (windowTranslation n c s) *
        windowInclusion n a c (taylor s f) (taylor s h) := by
  nontriviality R
  have hG : ((f * h) ^ 2).Monic := (hf.mul hh).pow 2
  have hGd : ((f * h) ^ 2).natDegree = 2 * (a + c) := by
    rw [(hf.mul hh).natDegree_pow, hf.natDegree_mul hh, hfa, hhc]
  refine Matrix.ext_iff_vecMul.2 fun x => ?_
  rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, vecMul_windowInclusion,
    windowRemainder_vecMul_windowTranslation hG hGd, vecMul_windowInclusion,
    Matrix.vecMul_fromBlocks, Sum.elim_comp_inl, Sum.elim_comp_inr]
  simp only [Matrix.vecMul_zero, add_zero, zero_add, windowLift_vecMul_windowTranslation]
  rw [pow_two (f * h), taylor_mul, taylor_mul, ← pow_two (taylor s f * taylor s h)]
  refine congrArg (windowRemainder _ n _) (funext fun b => ?_)
  simp [taylor_mul, pow_two]

/-- Substitutions carry split windows to split windows. -/
theorem windowSplit_mul_translation (hFG : (F * G).Monic) (hM : (F * G).natDegree = M) (s : R) :
    windowSplit n m m' M F G p q * windowTranslation n M s =
      Matrix.fromBlocks (windowTranslation n m s) 0 0 (windowTranslation n m' s) *
        windowSplit n m m' M (taylor s F) (taylor s G) (taylor s p) (taylor s q) := by
  have hone : ∀ u : R[X], (u • (1 : Matrix (Fin n) (Fin n) R[X])).map (taylor s) =
      taylor s u • 1 := fun u => by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  rw [windowSplit, windowSplit, Matrix.fromRows_mul, windowMatrix_taylor hFG hM,
    windowMatrix_taylor hFG hM, Matrix.fromBlocks_mul_fromRows]
  simp [hone, taylor_mul]

/-- The two windows can be read in either order. -/
theorem windowSplit_comm :
    windowSplit n m' m M G F q p = (windowSplit n m m' M F G p q).submatrix Sum.swap id := by
  ext (x | x) y <;> simp [windowSplit, mul_comm F G]

/-- Multipliers count modulo their own window. -/
theorem windowSplit_congr (hFG : (F * G).Monic) (hM : (F * G).natDegree = M) (hp : F ∣ p - p₂)
    (hq : G ∣ q - q₂) :
    windowSplit n m m' M F G p q = windowSplit n m m' M F G p₂ q₂ := by
  refine congrArg₂ Matrix.fromRows (windowMatrix_congr hFG hM fun i j => ?_)
    (windowMatrix_congr hFG hM fun i j => ?_)
  · rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, ← sub_mul, ← sub_mul]
    exact (mul_dvd_mul_right hp G).mul_right _
  · rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, ← sub_mul, ← sub_mul]
    exact ((dvd_of_eq (mul_comm F G)).trans (mul_dvd_mul_right hq F)).mul_right _

/-- The normalised multiplier is unique modulo its window. -/
theorem dvd_multiplier_sub {f h r r' : R[X]} (hfh : IsCoprime f h)
    (hr : f ^ 2 ∣ r * h ^ 2 - 1) (hr' : f ^ 2 ∣ r' * h ^ 2 - 1) :
    f ^ 2 ∣ r * h - r' * h := by
  have h1 : f ^ 2 ∣ (r * h - r' * h) * h :=
    (dvd_sub hr hr').trans (dvd_of_eq (by ring))
  exact (hfh.pow_left (m := 2)).dvd_of_dvd_mul_right h1

/-- The windows at `0` and at `s`, each in its own coordinate, inside the window of
`tᵃ (t - s)ᶜ`, by multipliers `r (t - s)ᶜ` and `q tᵃ`. -/
def rootSplit (n a c M : ℕ) (s : R) (r q : R[X]) :
    Matrix (Fin n × Fin (2 * a) ⊕ Fin n × Fin (2 * c)) (Fin n × Fin M) R :=
  Matrix.fromBlocks 1 0 0 (windowTranslation n (2 * c) (-s)) *
    windowSplit n (2 * a) (2 * c) M ((X ^ a) ^ 2) (((X - C s) ^ c) ^ 2)
      (r * (X - C s) ^ c) (q * X ^ a)

/-- The conditions on the multipliers of `rootSplit`: `r (t - s)²ᶜ ≡ 1` at `0` and `q t²ᵃ ≡ 1`
at `s`. -/
def IsRootMultiplier (a c : ℕ) (s : R) (r q : R[X]) : Prop :=
  (X ^ a) ^ 2 ∣ r * ((X - C s) ^ c) ^ 2 - 1 ∧ ((X - C s) ^ c) ^ 2 ∣ q * (X ^ a) ^ 2 - 1

/-- Where `s` is invertible multipliers exist. -/
theorem exists_isRootMultiplier (a c : ℕ) {s : R} (hs : IsUnit s) :
    ∃ r q : R[X], IsRootMultiplier a c s r q := by
  obtain ⟨u, hu⟩ := hs.exists_right_inv
  have hco : IsCoprime (X : R[X]) (X - C s) :=
    ⟨C u, -C u, by
      have h1 : C s * C u = 1 := by rw [← C_mul, hu, C_1]
      linear_combination h1⟩
  obtain ⟨q, r, h⟩ := IsCoprime.pow (m := 2) (n := 2) (hco.pow (m := a) (n := c))
  exact ⟨r, q, ⟨-q, by linear_combination h⟩, ⟨-r, by linear_combination h⟩⟩

/-- The factor `(t - s)ᶜ` in the multiplier of `rootSplit` is the change of denominators: in the
window at `0` a vector `x` stands for `x / tᵃ`, and its image `w` stands for `w / (tᵃ (t - s)ᶜ)`.
The two agree at `0`, and the second vanishes at `s`. -/
theorem IsRootMultiplier.dvd_windowLift {s : R} {r q : R[X]} (h : IsRootMultiplier a c s r q)
    (hM : 2 * (a + c) = M) (x : Fin n × Fin (2 * a) → R) (b : Fin n) :
    let w := windowLift n M (Sum.elim x 0 ᵥ* rootSplit n a c M s r q) b
    (X ^ a) ^ 2 ∣ w - (X - C s) ^ c * windowLift n (2 * a) x b ∧ ((X - C s) ^ c) ^ 2 ∣ w := by
  nontriviality R
  intro w
  have h1 : ((X ^ a : R[X]) ^ 2).Monic := (monic_X_pow a).pow 2
  have h2 : (((X - C s) ^ c) ^ 2).Monic := ((monic_X_sub_C s).pow c).pow 2
  have hd : ((X ^ a : R[X]) ^ 2 * ((X - C s) ^ c) ^ 2).natDegree = M := by
    rw [h1.natDegree_mul h2, (monic_X_pow a).natDegree_pow, natDegree_X_pow,
      ((monic_X_sub_C s).pow c).natDegree_pow, (monic_X_sub_C s).natDegree_pow, natDegree_X_sub_C]
    omega
  have hw : w = r * (X - C s) ^ c * ((X - C s) ^ c) ^ 2 * windowLift n (2 * a) x b %ₘ
      ((X ^ a) ^ 2 * ((X - C s) ^ c) ^ 2) := by
    simp only [w, rootSplit, ← Matrix.vecMul_vecMul, Matrix.vecMul_fromBlocks, Sum.elim_comp_inl,
      Sum.elim_comp_inr, windowSplit, Matrix.vecMul_fromRows, Matrix.vecMul_one,
      Matrix.vecMul_zero, Matrix.zero_vecMul, add_zero, vecMul_windowMatrix]
    rw [windowLift_windowRemainder (h1.mul h2) hd]
    simp [Matrix.smul_mulVec]
  obtain ⟨d, hd⟩ := h.1
  rw [hw, modByMonic_eq_sub_mul_div]
  exact ⟨⟨(X - C s) ^ c * windowLift n (2 * a) x b * d - ((X - C s) ^ c) ^ 2 * (_ /ₘ _), by
    linear_combination (X - C s) ^ c * windowLift n (2 * a) x b * hd⟩,
    dvd_sub (Dvd.dvd.mul_right (dvd_mul_left _ _) _) (Dvd.dvd.mul_right (dvd_mul_left _ _) _)⟩

/-- **The exchange.**  Where `s` is invertible the substitution `t ↦ t + s` carries the windows at
`0` and `s` to those at `-s` and `0`. -/
theorem rootSplit_mul_translation {s : R} (hs : IsUnit s) (hM : 2 * (a + c) = M)
    {r q r' q' : R[X]} (h : IsRootMultiplier a c s r q) (h' : IsRootMultiplier c a (-s) r' q') :
    rootSplit n a c M s r q * windowTranslation n M s =
      (rootSplit n c a M (-s) r' q').submatrix Sum.swap id := by
  nontriviality R
  have hco : IsCoprime (X ^ c : R[X]) ((X - C (-s)) ^ a) := by
    obtain ⟨u, hu⟩ := hs.exists_right_inv
    have h1 : C s * C u = 1 := by rw [← C_mul, hu, C_1]
    exact IsCoprime.pow ⟨-C u, C u, by rw [C_neg]; linear_combination h1⟩
  have hmon : ∀ (a c : ℕ) (s : R), (((X ^ a) ^ 2 : R[X]) * ((X - C s) ^ c) ^ 2).Monic ∧
      ((((X ^ a) ^ 2 : R[X]) * ((X - C s) ^ c) ^ 2)).natDegree = 2 * (a + c) := fun a c s => by
    have h1 : ((X ^ a : R[X]) ^ 2).Monic := (monic_X_pow a).pow 2
    have h2 : (((X - C s) ^ c) ^ 2).Monic := ((monic_X_sub_C s).pow c).pow 2
    refine ⟨h1.mul h2, ?_⟩
    rw [h1.natDegree_mul h2, (monic_X_pow a).natDegree_pow, natDegree_X_pow,
      ((monic_X_sub_C s).pow c).natDegree_pow, (monic_X_sub_C s).natDegree_pow, natDegree_X_sub_C]
    ring
  have eX : taylor s (X : R[X]) = X - C (-s) := by rw [taylor_X, C_neg, sub_neg_eq_add]
  have eXs : taylor s (X - C s) = (X : R[X]) := by simp
  have ea : ∀ d e : ℕ, taylor s (((X : R[X]) ^ d) ^ e) = ((X - C (-s)) ^ d) ^ e := fun d e => by
    rw [← taylorAlgHom_apply, map_pow, map_pow, taylorAlgHom_apply, eX]
  have ec : ∀ d e : ℕ, taylor s (((X - C s) ^ d) ^ e) = ((X : R[X]) ^ d) ^ e := fun d e => by
    rw [← taylorAlgHom_apply, map_pow, map_pow, taylorAlgHom_apply, eXs]
  have ea1 : taylor s ((X : R[X]) ^ a) = (X - C (-s)) ^ a := by simp
  have ec1 : taylor s ((X - C s) ^ c) = (X : R[X]) ^ c := by simp
  -- the multipliers after the substitution
  have hr : ((X - C (-s)) ^ a) ^ 2 ∣ taylor s r * (X ^ c) ^ 2 - 1 := by
    obtain ⟨d, hd⟩ := h.1
    refine ⟨taylor s d, ?_⟩
    have := congrArg (taylor s) hd
    rwa [map_sub, taylor_mul, taylor_mul, taylor_one, map_one, ea, ec] at this
  have hq : (X ^ c) ^ 2 ∣ taylor s q * ((X - C (-s)) ^ a) ^ 2 - 1 := by
    obtain ⟨d, hd⟩ := h.2
    refine ⟨taylor s d, ?_⟩
    have := congrArg (taylor s) hd
    rwa [map_sub, taylor_mul, taylor_mul, taylor_one, map_one, ea, ec] at this
  obtain ⟨hm1, hd1⟩ := hmon a c s
  rw [rootSplit, Matrix.mul_assoc,
    windowSplit_mul_translation hm1 (hd1.trans hM) s, ea, ec, taylor_mul, taylor_mul, ea1, ec1,
    ← Matrix.mul_assoc, Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  rw [windowTranslation_mul (-s) s, add_neg_cancel, windowTranslation_zero,
    windowSplit_comm, windowSplit_congr (hmon c a (-s)).1
      ((hmon c a (-s)).2.trans (by rw [Nat.add_comm, hM])) (p := taylor s q * (X - C (-s)) ^ a)
      (dvd_multiplier_sub hco hq h'.1) (dvd_multiplier_sub hco.symm hr h'.2)]
  refine Matrix.ext_iff_vecMul.2 fun x => funext fun y => ?_
  simp [rootSplit, neg_neg, Matrix.vecMul, dotProduct, Matrix.mul_apply, Fintype.sum_sum_type,
    Matrix.one_apply]

end LanglandsSatake

end
