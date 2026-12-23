import Canon.Lemmas.Hecke.IsOcneanuTrace
import Canon.Lemmas.Hecke.WordTrace
import Canon.Lemmas.Homfly.ClosureTrace
import Canon.Lemmas.YangBaxter.OneTangle

/-!
# The HOMFLY-PT polynomial of a closed braid as a state sum

For an invertible element `s` of a field let `z = s - s⁻¹`.  The tensor-space representation of the
Hecke algebra with parameter `q = s²`, scaled by `s⁻¹`, is a representation of the Hecke algebra
with quadratic relation `T² = z T + 1` on the words in `N` letters, and in it the braid of a word
acts by the matrix of the word for the `R`-matrix `slR`.  For weights `d` of the letters with
`∑ i, d i * alpha a i` independent of `a` the weighted trace, normalised by the total weight, is
an Ocneanu trace; hence a function on diagrams with the HOMFLY-PT relations at the corresponding
parameters is a state sum on the closure diagrams of braid words.
-/

namespace LinkPoly.MortonCromwell

open HeckeAlgebraB HeckeAlgebraB.TensorRep YangBaxter

variable {K : Type*} [Field K] {N : ℕ}

/-- The `R`-matrix of the vector representation of quantum `sl_N` scaled so that it satisfies
`R - R⁻¹ = s - s⁻¹`: it sends `e_a ⊗ e_a` to `s e_a ⊗ e_a` and `e_a ⊗ e_b` to `e_b ⊗ e_a`, plus
`(s - s⁻¹) e_a ⊗ e_b` if `b < a`. -/
def slR (s : K) : Matrix (Fin N × Fin N) (Fin N × Fin N) K := fun x y =>
  (if x = (y.2, y.1) then (if y.1 = y.2 then s else 1) else 0) +
    (if x = y ∧ y.2 < y.1 then s - s⁻¹ else 0)

/-- The inverse of `slR`, written by the quadratic relation. -/
def slR' (s : K) : Matrix (Fin N × Fin N) (Fin N × Fin N) K :=
  slR s - (s - s⁻¹) • 1

/-- The tensor-space representation scaled to the relation `T² = (s - s⁻¹) T + 1`. -/
noncomputable def scaledRep (N : ℕ) (s : K) (hs : s ≠ 0) (n : ℕ) :
    HeckeAlgebraB K (s - s⁻¹) 1 n →ₐ[K] Module.End K ((Fin n → Fin N) →₀ K) :=
  HeckeAlgebraB.lift (s - s⁻¹) 1
    (fun i => s⁻¹ • (op (s * s) s (fun _ => s * s) (posL i) (posR i) :
      Module.End K ((Fin n → Fin N) →₀ K)))
    (fun i => by
      rw [smul_mul_smul_comm, gen_quadratic (s * s) s _ rfl (fun _ => Or.inl rfl) i, smul_add,
        smul_smul, smul_smul, Algebra.algebraMap_eq_smul_one, smul_smul, map_one]
      congr 1
      · congr 1
        field_simp
      · conv_rhs => rw [← one_smul K (1 : Module.End K ((Fin n → Fin N) →₀ K))]
        congr 1
        field_simp)
    (fun i j h => by
      simp only [smul_mul_smul_comm, gen_braid (s * s) s _ rfl (fun _ => Or.inl rfl) i j h])
    (fun i j h => by
      simp only [smul_mul_smul_comm, gen_comm (s * s) s _ i j h])

/-- The scaled representation sends a generator to the scaled exchange operator. -/
theorem scaledRep_T (s : K) (hs : s ≠ 0) {n : ℕ} (i : Fin (n - 1)) :
    scaledRep N s hs n (T (s - s⁻¹) 1 i) =
      s⁻¹ • (op (s * s) s (fun _ => s * s) (posL i) (posR i) :
        Module.End K ((Fin n → Fin N) →₀ K)) :=
  HeckeAlgebraB.lift_T _ _ _ _ _ _ i

/-- A word and the letters at two of its positions, against another word. -/
theorem agree_pair_iff {n : ℕ} (f g : Fin n → Fin N) (i : Fin (n - 1)) :
    (∀ j : Fin n, j.val ≠ i.val → j.val ≠ i.val + 1 → f j = g j) ∧
      f (posL i) = g (posR i) ∧ f (posR i) = g (posL i) ↔ g = f ∘ Equiv.swap (posL i) (posR i) := by
  constructor
  · rintro ⟨h, h1, h2⟩
    funext j
    rcases eq_or_ne j (posL i) with rfl | hL
    · simp [h2]
    rcases eq_or_ne j (posR i) with rfl | hR
    · simp [h1]
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hL hR]
    exact (h j (fun e => hL (Fin.ext e)) fun e => hR (Fin.ext e)).symm
  · rintro rfl
    refine ⟨fun j hL hR => ?_, by simp, by simp⟩
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne]
    · exact fun e => hL (by rw [e]; rfl)
    · exact fun e => hR (by rw [e]; rfl)

/-- An entry of `slR` through the coefficients of the exchange operators. -/
theorem slR_eq (s : K) (hs : s ≠ 0) (a b c d : Fin N) :
    s⁻¹ * (alpha (s * s) (fun _ => s * s) a b * (if a = c ∧ b = d then 1 else 0) +
      beta s a b * (if a = d ∧ b = c then 1 else 0)) = slR s (a, b) (c, d) := by
  unfold slR
  simp only [Prod.mk.injEq]
  rcases lt_trichotomy a b with h | h | h
  · rw [alpha_of_lt _ _ h, beta_of_ne _ h.ne]
    by_cases hsw : a = d ∧ b = c
    · obtain ⟨rfl, rfl⟩ := hsw
      simp [h.ne', h.ne, hs]
    · have hdiag : ¬ ((a = c ∧ b = d) ∧ d < c) := by
        rintro ⟨⟨rfl, rfl⟩, hlt⟩
        exact h.not_gt hlt
      simp [hsw, hdiag]
  · subst h
    rw [alpha_self, beta_self]
    by_cases hc : a = c ∧ a = d
    · obtain ⟨rfl, rfl⟩ := hc
      simp
      field_simp
    · have hc' : ¬ (a = d ∧ a = c) := fun e => hc ⟨e.2, e.1⟩
      simp [hc, hc']
  · rw [alpha_of_gt _ _ h, beta_of_ne _ h.ne']
    by_cases hsw : a = d ∧ b = c
    · obtain ⟨rfl, rfl⟩ := hsw
      simp [h.ne', h.ne, hs]
    · by_cases hd : a = c ∧ b = d
      · obtain ⟨rfl, rfl⟩ := hd
        simp [h, h.ne, h.ne']
        field_simp
      · simp [hsw, hd]

/-- The coefficient of the image of a generator is the entry of the letter matrix. -/
theorem scaledRep_T_apply (s : K) (hs : s ≠ 0) {n : ℕ} (i : Fin (n - 1))
    (f g : Fin n → Fin N) :
    scaledRep N s hs n (T (s - s⁻¹) 1 i) (bas g) f =
      letterMatrix (slR s) (slR' s) n (i, true) f g := by
  rw [scaledRep_T, LinearMap.smul_apply, Finsupp.smul_apply, op_apply, smul_eq_mul]
  simp only [bas_apply]
  unfold letterMatrix
  simp only [Bool.cond_true]
  by_cases hag : ∀ j : Fin n, j.val ≠ i.val → j.val ≠ i.val + 1 → f j = g j
  · rw [if_pos hag]
    have h1 : g = f ↔ f (posL i) = g (posL i) ∧ f (posR i) = g (posR i) := by
      constructor
      · rintro rfl
        exact ⟨rfl, rfl⟩
      · rintro ⟨a, b⟩
        funext j
        rcases eq_or_ne j (posL i) with rfl | hjL
        · exact a.symm
        rcases eq_or_ne j (posR i) with rfl | hjR
        · exact b.symm
        exact (hag j (fun e => hjL (Fin.ext e)) fun e => hjR (Fin.ext e)).symm
    have h2 : g = f ∘ Equiv.swap (posL i) (posR i) ↔
        f (posL i) = g (posR i) ∧ f (posR i) = g (posL i) :=
      (agree_pair_iff f g i).symm.trans ⟨fun h => h.2, fun h => ⟨hag, h⟩⟩
    rw [if_congr h1 rfl rfl, if_congr h2 rfl rfl]
    exact slR_eq s hs _ _ _ _
  · rw [if_neg hag, if_neg (fun e => hag fun j _ _ => by rw [e]),
      if_neg (fun e => hag ((agree_pair_iff f g i).2 e).1)]
    simp

/-- The image of the inverse of an Artin generator in the Hecke algebra with `b = 1`. -/
theorem braidHom_inv_one (z : K) {n : ℕ} (i : Fin (n - 1)) [Invertible (1 : K)] :
    braidHom z 1 n (Braid.BraidGroup.σ i)⁻¹ = T z 1 i - z • 1 := by
  rw [braidHom_σ_inv, invOf_one, one_smul]

/-- The coefficient of the image of a letter is the entry of the letter matrix. -/
theorem scaledRep_letter_apply (s : K) (hs : s ≠ 0) [Invertible (1 : K)] {n : ℕ}
    (x : Fin (n - 1) × Bool) (f g : Fin n → Fin N) :
    scaledRep N s hs n (braidHom (s - s⁻¹) 1 n (Braid.BraidGroup.mk n (FreeGroup.mk [x])))
      (bas g) f = letterMatrix (slR s) (slR' s) n x f g := by
  obtain ⟨i, e⟩ := x
  cases e
  · have h1 : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := rfl
    rw [h1, map_inv, Braid.BraidGroup.mk_of, braidHom_inv_one, map_sub, map_smul, map_one,
      LinearMap.sub_apply, Finsupp.sub_apply, scaledRep_T_apply]
    simp only [LinearMap.smul_apply, Module.End.one_apply, Finsupp.smul_apply, bas_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    unfold letterMatrix slR'
    simp only [Bool.cond_true, Bool.cond_false, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs with hag hgf hgf
    · subst hgf
      simp
    · rw [Matrix.one_apply_ne]
      · simp
      · intro e
        rw [Prod.mk.injEq] at e
        refine hgf (funext fun j => ?_)
        by_cases h0 : j.val = i.val
        · rw [show j = (⟨i.val, by omega⟩ : Fin n) from Fin.ext h0]
          exact e.1.symm
        by_cases h1 : j.val = i.val + 1
        · rw [show j = (⟨i.val + 1, by omega⟩ : Fin n) from Fin.ext h1]
          exact e.2.symm
        exact (hag j h0 h1).symm
    · exact absurd (fun j _ _ => by rw [hgf]) hag
    · simp
  · have h1 : FreeGroup.mk [(i, true)] = FreeGroup.of i := rfl
    rw [h1, Braid.BraidGroup.mk_of, braidHom_σ, scaledRep_T_apply]

/-- The coefficient of the image of the braid of a word is the entry of the word matrix. -/
theorem scaledRep_braid_apply (s : K) (hs : s ≠ 0) [Invertible (1 : K)] {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) (f g : Fin n → Fin N) :
    scaledRep N s hs n (braidHom (s - s⁻¹) 1 n (Braid.BraidGroup.mk n (FreeGroup.mk w)))
      (bas g) f = wordMatrix (slR s) (slR' s) n w f g := by
  induction w generalizing f with
  | nil =>
    have h1 : FreeGroup.mk ([] : List (Fin (n - 1) × Bool)) = 1 := rfl
    rw [h1, map_one, map_one, map_one, wordMatrix_nil, Module.End.one_apply, bas_apply,
      Matrix.one_apply]
    exact if_congr eq_comm rfl rfl
  | cons x w ih =>
    have hx : FreeGroup.mk (x :: w) = FreeGroup.mk [x] * FreeGroup.mk w := by
      rw [FreeGroup.mul_mk]
      rfl
    rw [hx, map_mul, map_mul, map_mul, Module.End.mul_apply, apply_eq_sum,
      Finsupp.sum_fintype _ _ (fun _ => by simp), wordMatrix_cons, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [ih, scaledRep_letter_apply, mul_comm]

/-- **The HOMFLY-PT value of a closed braid as a state sum.**  Let `d` be weights of the `N`
letters with nonzero total `D` and with `∑ i, d i * alpha a i = s * t` for every letter `a`.  A
function on diagrams with the HOMFLY-PT relations at `v` and `z = s - s⁻¹`, where
`t / D * (1 - v²) = z`, takes on the closure diagram of a word `w` on `n + 1` strands with
exponent sum `e` the value `v ^ (e - n) * ((t / D) ^ n)⁻¹ * D⁻¹ ^ (n + 1)` times the state sum. -/
theorem apply_closureDiagram_stateSum [Invertible (1 : K)]
    {F : (Σ D : Diagram.PD, D.Orientation) → K} (s : K) (hs : s ≠ 0) (v : Kˣ)
    (hF : IsHomflyPT v⁻¹ (s - s⁻¹) F) (hz : s - s⁻¹ ≠ 0) (d : Fin N → K) (t : K)
    (hd : ∑ i, d i ≠ 0) (ht : ∀ a, ∑ i, d i * alpha (s * s) (fun _ => s * s) a i = s * t)
    (hv : t / (∑ i, d i) * (1 - (v : K) ^ 2) = s - s⁻¹)
    (n : ℕ) (w : List (Fin (n + 1 - 1) × Bool)) :
    F ⟨Braid.closureDiagram w, Braid.closureOrientation w⟩ =
      (v : K) ^ (Multiplicative.toAdd (Braid.BraidGroup.exponentSum (n + 1)
          (Braid.BraidGroup.mk (n + 1) (FreeGroup.mk w))) - n) *
        ((t / ∑ i, d i) ^ n)⁻¹ * ((∑ i, d i) ^ (n + 1))⁻¹ *
        ∑ f : Fin (n + 1) → Fin N, (∏ u, d (f u)) * wordMatrix (slR s) (slR' s) (n + 1) w f f := by
  classical
  set D := ∑ i, d i with hD
  set q := s * s with hq
  let c : Fin N → K := fun _ => q
  have hc : ∀ i, c i = q ∨ c i = -1 := fun _ => Or.inl rfl
  set tr : ∀ m : ℕ, HeckeAlgebraB K (s - s⁻¹) 1 m →ₗ[K] K := fun m =>
    (D ^ m)⁻¹ • (wordTrace d m).comp (scaledRep N s hs m).toLinearMap with htr_def
  have htr_apply : ∀ (m : ℕ) x, tr m x = (D ^ m)⁻¹ * wordTrace d m (scaledRep N s hs m x) :=
    fun _ _ => rfl
  have lift_elem : ∀ (m : ℕ) (x : HeckeAlgebraB K (s - s⁻¹) 1 m),
      ∃ y : HeckeAlgebraB K (q - 1) q m, scaledRep N s hs m x = rep q s c hq.symm hc m y ∧
        scaledRep N s hs (m + 1) (incl (s - s⁻¹) 1 (Nat.le_succ m) x) =
          rep q s c hq.symm hc (m + 1) (incl (q - 1) q (Nat.le_succ m) y) := by
    intro m x
    induction x using Induced.induction_left with
    | h1 => exact ⟨1, by simp⟩
    | hadd x x' hx hx' =>
      obtain ⟨y, h1, h2⟩ := hx
      obtain ⟨y', h1', h2'⟩ := hx'
      exact ⟨y + y', by simp only [map_add, h1, h1', h2, h2', and_self]⟩
    | hsmul r x hx =>
      obtain ⟨y, h1, h2⟩ := hx
      exact ⟨r • y, by simp only [map_smul, h1, h2, and_self]⟩
    | hmul j x hx =>
      obtain ⟨y, h1, h2⟩ := hx
      refine ⟨s⁻¹ • (T (q - 1) q j * y), ?_, ?_⟩
      · rw [map_mul, map_smul, map_mul, scaledRep_T, rep_T, h1, smul_mul_assoc]
      · rw [map_mul, incl_T, map_mul, map_smul, map_mul, incl_T, map_smul, map_mul,
          scaledRep_T, rep_T, h2, smul_mul_assoc]
  have hO : IsOcneanuTrace (s - s⁻¹) 1 (t / D) tr := by
    refine IsOcneanuTrace.of_markov_right (fun m => ?_) (fun m x => ?_) (fun m x y => ?_)
      (fun m x => ?_)
    · rw [htr_apply, map_one, wordTrace_one, inv_mul_cancel₀ (pow_ne_zero m hd)]
    · obtain ⟨y, h1, h2⟩ := lift_elem m x
      rw [htr_apply, htr_apply, h1, h2, wordTrace_rep_incl, ← hD, pow_succ]
      field_simp
    · obtain ⟨x', hx, -⟩ := lift_elem m x
      obtain ⟨y', hy, -⟩ := lift_elem m y
      rw [htr_apply, htr_apply, map_mul (scaledRep N s hs m), map_mul (scaledRep N s hs m), hx, hy,
        ← map_mul (rep q s c hq.symm hc m), ← map_mul (rep q s c hq.symm hc m),
        wordTrace_rep_mul_comm]
    · obtain ⟨y, h1, h2⟩ := lift_elem (m + 1) x
      rw [htr_apply, htr_apply, map_mul, scaledRep_T, h2, h1, ← rep_T q s c hq.symm hc,
        mul_smul_comm, ← map_mul, map_smul,
        wordTrace_rep_markov d q s c hq.symm hc (s * t) ht, smul_eq_mul]
      field_simp
      ring
  rw [hF.apply_closureDiagram hz hv hO n w, htr_apply, wordTrace_apply, ← mul_assoc]
  congr 1
  exact Finset.sum_congr rfl fun f _ => by rw [scaledRep_braid_apply]

end LinkPoly.MortonCromwell
