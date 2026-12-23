/-
Combinations of foams in closed webs as combinations of foams between all webs.
-/
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.MoveValues

/-!
# Combinations of foams in closed webs

Every combination of composites of elementary foams in closed webs is a combination of foams between
words of rows with the same values and the same degree.  Its coefficients are multiples of powers of
the sphere with three dots.

* `FoamCat.Sl2.AllWebs.exists_represents`: **the combination between words of rows.**
-/

open CategoryTheory PresentedBicategory GlFoam GlFoam.Brick
open Finsupp (single)
open MvPolynomial (X)

noncomputable section

namespace FoamCat.Sl2.AllWebs

variable {K : Type*} [Field K] {φ : MvPolynomial (Fin 2) ℤ →+* K} {N : ℕ} {W W' : ℤ × ℤ → ℤ}
  {z : Option Level} {w w' : List Row} {H₀ H : ℤ × ℤ →₀ ℤ} {k : ℤ}

/-- Composites of elementary foams. -/
theorem _root_.FoamCat.Sl2.IsComposite.exists_represents (hφ : φ (X 0) ≠ φ (X 1))
    (hx : φ (X 0) + φ (X 1) = 0) {l : List Move} {T : Continuation H₀ H} {e : ℤ}
    (h : IsComposite (box N) l T e) (hH₀ : ∀ p ∈ box (N + 1), H₀ p = k + W p)
    (hw : IsWord N W z w) : ∃ w' σ, IsWord N (fun p => W p + (H p - H₀ p)) z w' ∧
      σ ∈ cells ℤ Row.act Gen.reg Gen.dom Gen.cod z w w' ∧
      σ ∈ PreCell.homogeneousPart ℤ Gen.degree e ∧
      Represents φ N W (fun p => W p + (H p - H₀ p))
        (l.map (FreeAlgebra.ι (SymPoly 2 ℤ))).prod σ := by
  induction h with
  | nil => exact ⟨w, 1, by simpa using hw, one_mem_cells _ _, one_mem_homogeneousPart, by
      simpa using represents_one⟩
  | @membrane l H H' T d S p c h hp hc hH' hS ih =>
    obtain ⟨w', σ, hw', hσ, hd, hr⟩ := ih
    obtain ⟨w'', τ, hw'', hτ, hd', hr'⟩ := hw'.exists_membrane hφ hp
      (c := c) (by rw [Int.abs_eq_natAbs] at hc; norm_cast at hc) (H := H) (k := k) fun p hp => by
        rw [hH₀ p hp]; ring
    have e : (fun q => W q + (H q - H₀ q) + if q = p then c else 0) =
        fun q => W q + (H' q - H₀ q) := funext fun q => by
      rw [hH', Finsupp.add_apply, Finsupp.single_apply]
      simp only [eq_comm]
      ring
    rw [e] at hw'' hr'
    refine ⟨w'', σ * τ, hw'', mul_mem_cells hσ hτ, mul_mem_homogeneousPart hd hd', ?_⟩
    simpa using hr.mul hr'
  | @dot l H T d h e hl hr ih =>
    obtain ⟨w', σ, hw', hσ, hd, h⟩ := ih
    obtain ⟨τ, hτ, hd', h'⟩ := hw'.exists_dot hx hl hr
    refine ⟨w', σ * τ, hw', mul_mem_cells hσ hτ, mul_mem_homogeneousPart hd hd', ?_⟩
    simpa using h.mul h'

/-- The value of a symmetric polynomial of degree `k` at a variable and its negative: a multiple of
a power, and zero if `k` is odd. -/
theorem exists_oppositeValue_eq {s : SymPoly 2 ℤ} {k : ℕ} (hs : s.1.IsHomogeneous k) :
    ∃ n : ℤ, oppositeValue s = Polynomial.C n * Polynomial.X ^ k ∧ (Odd k → n = 0) := by
  obtain ⟨n, hn⟩ : ∃ n : ℤ, oppositeValue s = Polynomial.C n * Polynomial.X ^ k := by
    refine ⟨∑ d ∈ s.1.support, s.1.coeff d * (-1) ^ d 1, ?_⟩
    rw [show oppositeValue s = MvPolynomial.aeval ![Polynomial.X, -Polynomial.X] s.1 from rfl,
      MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hk : d 0 + d 1 = k := by
      by_contra h
      refine MvPolynomial.mem_support_iff.1 hd (hs.coeff_eq_zero ?_)
      rwa [Finsupp.degree_eq_sum, Fin.sum_univ_two]
    rw [Fin.prod_univ_two, ← hk, pow_add, map_mul, map_pow]
    simp [neg_pow (Polynomial.X : Polynomial ℤ)]
    ring
  refine ⟨n, hn, fun hk => ?_⟩
  obtain ⟨f, hf⟩ := exists_expand_eq s
  have := congrArg (Polynomial.coeff · k) (hf.trans hn)
  simpa [Polynomial.coeff_expand two_pos, hk.not_two_dvd_nat] using this.symm

/-- The value of a symmetric polynomial of degree `k` at a number and its negative: an integral
multiple of a power, and zero if `k` is odd. -/
theorem exists_eq_mul_pow (hx : φ (X 0) + φ (X 1) = 0) (s : SymPoly 2 ℤ) {k : ℕ}
    (hs : s.1.IsHomogeneous k) : φ s.1 = 0 ∨ ∃ (n : ℤ) (j : ℕ), k = 2 * j ∧
      φ s.1 = n * (φ (X 0) ^ 2) ^ j := by
  have hφ : φ s.1 = (oppositeValue s).eval₂ (Int.castRingHom K) (φ (X 0)) := by
    have : φ = (Polynomial.eval₂RingHom (Int.castRingHom K) (φ (X 0))).comp
        (MvPolynomial.aeval (R := ℤ) ![Polynomial.X, -Polynomial.X]).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun n => by simp) fun i => ?_
      fin_cases i
      · simp
      · simpa using eq_neg_of_add_eq_zero_right hx
    exact DFunLike.congr_fun this s.1
  obtain ⟨n, hn, h0⟩ := exists_oppositeValue_eq hs
  rw [hφ, hn, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, eq_intCast]
  rcases k.even_or_odd with ⟨j, rfl⟩ | hk
  · exact .inr ⟨n, j, (two_mul j).symm, by rw [← pow_mul, two_mul]⟩
  · exact .inl (by rw [h0 hk, Int.cast_zero, zero_mul])

/-- The values of symmetric polynomials are those of spheres with three dots. -/
theorem IsWord.exists_spheres (hw : IsWord N W z w) (hx : φ (X 0) + φ (X 1) = 0) (s : SymPoly 2 ℤ)
    {k : ℕ} (hs : s.1.IsHomogeneous k) :
    ∃ κ ∈ cells ℤ Row.act Gen.reg Gen.dom Gen.cod z w w,
      κ ∈ PreCell.homogeneousPart ℤ Gen.degree (2 * k) ∧ ∀ b : Fin 2 → ℤ × ℤ → ℤ,
        evaluation (fun x => φ (X x)) κ (single (levels N b) 1) =
          φ s.1 • single (levels N b) 1 := by
  obtain h | ⟨n, j, rfl, h⟩ := exists_eq_mul_pow hx s hs
  · exact ⟨0, zero_mem _, zero_mem _, fun b => by rw [h, zero_smul]; simp [evaluation]⟩
  have hmem := foamCell_mem_cells (z := z) (k := ℤ) w .sphere []
  rw [List.append_nil, List.append_nil] at hmem
  refine ⟨n • foamCell z w .sphere [] ^ j, Submodule.smul_mem _ _ (pow_mem_cells hmem j),
    Submodule.smul_mem _ _ (mem_homogeneousPart_of_eq (pow_mem_homogeneousPart
      (foamCell_mem_homogeneousPart (d := 4) fun _ _ => rfl) j) (by push_cast; ring)), fun b => ?_⟩
  have hsphere : evaluation (fun x => φ (X x)) (foamCell z w .sphere []) (single (levels N b) 1) =
      φ (X 0) ^ 2 • single (levels N b) 1 := by
    have e : levels N b = pairs b (-(N + 1)) (2 * N + 2) ++
        [fun p i => b p (i, -(N + 1) + (2 * N + 2 : ℕ))] ++ [] := by
      rw [List.append_nil]
      exact pairs_add b _ (2 * N + 2) 1
    rw [e, evaluation_foamCell _ (v := []) (h := _) hw.level_eq ⟨rfl, rfl, trivial⟩
      ((length_pairs ..).trans hw.length_eq.symm) rfl, Finsupp.smul_single, smul_eq_mul, mul_one]
    exact embed_single ..
  have hpow : ∀ j, evaluation (fun x => φ (X x)) (foamCell z w .sphere [] ^ j)
      (single (levels N b) 1) = (φ (X 0) ^ 2) ^ j • single (levels N b) 1 := fun j => by
    induction j with
    | zero => simp [evaluation]
    | succ j ih =>
      rw [pow_succ, evaluation_mul, LinearMap.comp_apply, ih, map_smul, hsphere, smul_smul,
        ← pow_succ]
  rw [evaluation_zsmul, LinearMap.smul_apply, hpow, h, mul_smul, Int.cast_smul_eq_zsmul]

/-- Multiples by symmetric polynomials. -/
theorem Represents.smul {F : FreeAlgebra (SymPoly 2 ℤ) Move} {σ κ : Cell}
    (h : Represents φ N W W' F σ) {s : SymPoly 2 ℤ} (hκ : ∀ b : Fin 2 → ℤ × ℤ → ℤ,
      evaluation (fun x => φ (X x)) κ (single (levels N b) 1) = φ s.1 • single (levels N b) 1) :
    Represents φ N W W' (s • F) (κ * σ) := by
  intro b b₀ hb hs v w hvw
  rw [moveHom_smul, LinearMap.smul_apply, Pi.smul_apply, h b b₀ hb hs v w hvw, evaluation_mul,
    LinearMap.comp_apply, hκ, map_smul, map_smul]

/-- Words with the same heights are equal. -/
theorem HasRows.eq {a : ℤ} {u v : List Row} (hu : HasRows W a u) (hv : HasRows W a v)
    (h : u.length = v.length) : u = v := by
  induction u generalizing a v with
  | nil => exact (List.length_eq_zero_iff.1 h.symm).symm
  | cons r u ih =>
    rcases v with _ | ⟨r', v⟩
    · simp at h
    · rw [ih hu.2 hv.2 (by simpa using h), show r = r' from Finsupp.ext fun i => by
        have := hu.1 i
        have := hv.1 i
        omega]

/-- Two words of the same web are equal. -/
theorem IsWord.eq (hw : IsWord N W z w) (hw' : IsWord N W z w') : w = w' :=
  hw.hasRows.eq hw'.hasRows (hw.length_eq.trans hw'.length_eq.symm)

/-- **Every combination of foams in closed webs** is one of foams between words of rows, with the
same values and of the same degree. -/
theorem exists_represents (hφ : φ (X 0) ≠ φ (X 1)) (hx : φ (X 0) + φ (X 1) = 0)
    (hH₀ : ∀ p ∈ box (N + 1), H₀ p = k + W p) (hH : ∀ p, H p = H₀ p + (W' p - W p))
    (hw : IsWord N W z w) (hw' : IsWord N W' z w') {F : FreeAlgebra (SymPoly 2 ℤ) Move}
    {f : FoamBetween PlaneWeb.empty (web H₀) → FoamBetween (web H) PlaneWeb.empty → Polynomial ℤ}
    {d : ℤ} (h : (F, f) ∈ compositeValues (box N) H₀ H d) :
    ∃ σ ∈ cells ℤ Row.act Gen.reg Gen.dom Gen.cod z w w',
      σ ∈ PreCell.homogeneousPart ℤ Gen.degree d ∧ Represents φ N W W' F σ := by
  have e : (fun p => W p + (H p - H₀ p)) = W' := funext fun p => by rw [hH]; ring
  change ∃ σ ∈ cells ℤ Row.act Gen.reg Gen.dom Gen.cod z w w',
      σ ∈ PreCell.homogeneousPart ℤ Gen.degree d ∧ Represents φ N W W' (F, f).1 σ
  generalize (F, f) = x at h
  induction h using Submodule.span_induction with
  | mem x h =>
    obtain ⟨l, T, e', s, j, hT, hs, rfl, rfl⟩ := h
    obtain ⟨w'', σ, hw'', hσ, hd, h⟩ := hT.exists_represents hφ hx hH₀ hw
    rw [e] at hw'' h
    obtain rfl := hw'.eq hw''
    obtain ⟨κ, hκ, hd', hκ'⟩ := hw.exists_spheres hx s hs
    exact ⟨κ * σ, mul_mem_cells hκ hσ,
      mem_homogeneousPart_of_eq (mul_mem_homogeneousPart hd' hd) (add_comm _ _), h.smul hκ'⟩
  | zero => exact ⟨0, zero_mem _, zero_mem _, represents_zero⟩
  | add x y _ _ hx hy =>
    obtain ⟨σ, hσ, hd, h⟩ := hx
    obtain ⟨τ, hτ, hd', h'⟩ := hy
    exact ⟨σ + τ, add_mem hσ hτ, add_mem hd hd', h.add h'⟩
  | smul n x _ hx =>
    obtain ⟨σ, hσ, hd, h⟩ := hx
    exact ⟨n • σ, Submodule.smul_mem _ _ hσ, Submodule.smul_mem _ _ hd, h.zsmul n⟩

end FoamCat.Sl2.AllWebs
