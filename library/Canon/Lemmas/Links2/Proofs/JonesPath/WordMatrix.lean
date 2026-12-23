import Canon.Lemmas.JonesDichotomy.GenericPlat
import Canon.Lemmas.Links2.Proofs.JonesPath.StandardModule
import Canon.Lemmas.Links2.Proofs.JonesPath.Walk

/-!
# The matrix of a braid word in the generic path model

The proofs compute Jones polynomials with a matrix on walks that is attached to every braid word.
Officially a braid acts on the standard modules of the Temperley–Lieb algebra. The two agree: the
functions of the walks from `1` to `n + 1 - 2k` are the standard module with `k` arcs, and the
matrix of a word is the action of its braid. Every walk of `n` steps ends at such a vertex
(`exists_eq_of_path`).

## Main results

* `exists_standardModule_equiv_path`: the standard modules are the spaces of functions of walks.
* `exists_standardRep_equiv`: the matrix of a braid word is the action of its braid.
-/

noncomputable section

namespace Published2.Links.JonesPath

open JonesRep hiding tl weight
open JonesRep.Generic Matrix

variable {K : Type*} [Field K] {δ : K} {r n ℓ : ℕ}

variable (ℓ) in
/-- The generic path model on the walks from `1` to `ℓ`, as a homomorphism from the Temperley–Lieb
algebra to matrices. -/
def pathRep (hr : n < r) (hw : ∀ j, 0 < j → j < r → weight δ j ≠ 0) :
    TemperleyLieb K δ n →ₐ[K] Matrix (Path r n ℓ) (Path r n ℓ) K :=
  TemperleyLieb.Model.lift δ n (tl δ r n ℓ) (fun i => tl_mul_self hr hw i)
    (fun _ _ h => h.elim (fun h => tl_mul_mul_self hw h.symm) fun h => tl_mul_mul_self' hw h.symm)
    (fun _ _ h => tl_comm_of_add_two_le h)

/-- A generator goes to its matrix in the generic path model. -/
theorem pathRep_e (hr : n < r) (hw : ∀ j, 0 < j → j < r → weight δ j ≠ 0) (i : Fin (n - 1)) :
    pathRep ℓ hr hw (TemperleyLieb.e K δ n i) = tl δ r n ℓ i :=
  TemperleyLieb.Model.lift_e ..

/-- The product of the first `s` even generators vanishes on all walks that are not at `1` after
`2s` steps. -/
theorem vertex_eq_one_of_pathRep_cupCap_ne_zero (hr : n < r)
    (hw : ∀ j, 0 < j → j < r → weight δ j ≠ 0) {s : ℕ} (hs : 2 * s ≤ n) {p q : Path r n ℓ}
    (h : pathRep ℓ hr hw (TemperleyLieb.cupCap K δ n s) p q ≠ 0) : q.vertex (2 * s) = 1 := by
  induction s generalizing q with
  | zero =>
    rw [mul_zero, q.vertex_eq (Nat.succ_pos n)]
    exact q.2.1
  | succ s ih =>
    rw [TemperleyLieb.cupCap_succ δ n hs, map_mul, pathRep_e, Matrix.mul_apply] at h
    obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨h₁, h₂⟩ := agree_of_tl_ne_zero _ (right_ne_zero_of_mul hu)
    have h₃ := ih (by omega) (left_ne_zero_of_mul hu)
    have h₄ := h₁ (2 * s) (by omega) (by simp only; omega)
    have h₅ : q.vertex (2 * s) = q.vertex (2 * (s + 1)) := h₂
    omega

/-- The product of the first `s` even generators multiplies a walk that is at `1` after
`0, 2, …, 2s` steps by a power of the loop value. -/
theorem pathRep_cupCap_mulVec_single (hr : n < r) (hw : ∀ j, 0 < j → j < r → weight δ j ≠ 0)
    {s : ℕ} (hs : 2 * s ≤ n) {p : Path r n ℓ} (hp : ∀ j, j ≤ s → p.vertex (2 * j) = 1) :
    pathRep ℓ hr hw (TemperleyLieb.cupCap K δ n s) *ᵥ Pi.single p 1 = δ ^ s • Pi.single p 1 := by
  induction s with
  | zero =>
    have h : TemperleyLieb.cupCap K δ n 0 = 1 := by
      rw [TemperleyLieb.cupCap, dif_pos hs, List.ofFn_zero, List.prod_nil]
    rw [h, map_one, one_mulVec, pow_zero, one_smul]
  | succ s ih =>
    rw [TemperleyLieb.cupCap_succ δ n hs, map_mul, pathRep_e, ← mulVec_mulVec,
      tl_mulVec_single_of_eq_one (by omega) (hp s (by omega)) (hp (s + 1) le_rfl), mulVec_smul,
      ih (by omega) fun j hj => hp j (by omega), smul_smul, pow_succ']

/-- **The standard modules are spaces of functions of walks.** For `2k ≤ n < r`, for
`n + 1 - 2k < r` and for a loop value whose weights `λ_1, …, λ_{r-1}` do not vanish, the standard
module with `k` arcs on `n` strands is the space of functions of the walks of `n` steps from `1` to
`n + 1 - 2k`, and every element of the Temperley–Lieb algebra acts by its matrix in the generic path
model. -/
theorem exists_standardModule_equiv_path {k : ℕ} (hr : n < r)
    (hw : ∀ j, 0 < j → j < r → weight δ j ≠ 0) (hk : 2 * k ≤ n) (hℓ : n + 1 - 2 * k < r) :
    ∃ Φ : TemperleyLieb.StandardModule K δ n k ≃ₗ[K] (Path r n (n + 1 - 2 * k) → K),
      ∀ x v, Φ (x • v) = pathRep (n + 1 - 2 * k) hr hw x *ᵥ Φ v := by
  obtain ⟨p, hp⟩ := exists_zigzag hr hk hℓ
  have hδ (hn : 2 ≤ n) : δ ≠ 0 := by
    have := hw 2 (by omega) (by omega)
    rwa [weight_two] at this
  let f := pathRep (n + 1 - 2 * k) hr hw
  let θ : TemperleyLieb K δ n →ₗ[K] (Path r n (n + 1 - 2 * k) → K) :=
    LinearMap.applyₗ (Pi.single p 1) ∘ₗ Matrix.toLin'.toLinearMap ∘ₗ f.toLinearMap
  have hθ (x) : θ x = f x *ᵥ Pi.single p 1 := rfl
  -- the product of `k + 1` even generators vanishes on these walks
  have h0 : f (TemperleyLieb.cupCap K δ n (k + 1)) = 0 := by
    by_cases h : 2 * (k + 1) ≤ n
    · ext u q
      by_contra hq
      have h₁ := vertex_eq_one_of_pathRep_cupCap_ne_zero hr hw h hq
      have h₂ := (vertex_add_le q (a := 2 * (k + 1)) (b := n - 2 * (k + 1)) (by omega)).1
      rw [Nat.add_sub_cancel' h, q.vertex_last, h₁] at h₂
      omega
    · have h₁ : TemperleyLieb.cupCap K δ n (k + 1) = 0 := dif_neg h
      rw [h₁, map_zero]
  have hz (z) (hz : z ∈ cupIdeal δ n k) : f z = 0 := by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨y, rfl⟩ := hz
      simp only [map_mul, h0, zero_mul]
    | zero => exact map_zero f
    | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
    | smul a z _ hz => rw [smul_eq_mul, map_mul, hz, mul_zero]
  have hle : (TemperleyLieb.standardIdeal K δ n k).restrictScalars K ≤ LinearMap.ker θ := by
    intro x hx
    have h₁ : f (x * TemperleyLieb.cupCap K δ n k) = 0 := hz _ hx
    have h₂ : δ ^ k • θ x = 0 := by
      rw [hθ, ← mulVec_smul, ← pathRep_cupCap_mulVec_single hr hw hk hp, mulVec_mulVec,
        ← map_mul, h₁, zero_mulVec]
    refine (smul_eq_zero.1 h₂).resolve_left ?_
    rcases Nat.eq_zero_or_pos k with rfl | h
    · rw [pow_zero]
      exact one_ne_zero
    · exact pow_ne_zero _ (hδ (by omega))
  have hsurj : Function.Surjective θ := by
    rw [← LinearMap.range_eq_top, Submodule.eq_top_iff']
    intro y
    rw [pi_eq_sum_univ' y]
    refine Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _
      (single_mem hr hw (W := LinearMap.range θ) (p := p) ?_ ⟨1, ?_⟩ q)
    · rintro i _ ⟨x, rfl⟩
      exact ⟨TemperleyLieb.e K δ n i * x, by
        rw [hθ, hθ, map_mul, mulVec_mulVec, pathRep_e]⟩
    · rw [hθ, map_one, one_mulVec]
  obtain ⟨e⟩ := nonempty_standardModule_equiv (δ := δ) hk
  let S := TemperleyLieb.standardIdeal K δ n k
  let E := Submodule.Quotient.restrictScalarsEquiv K S
  have hfin : Module.Finite K (TemperleyLieb K δ n ⧸ S.restrictScalars K) :=
    Module.Finite.equiv (E ≪≫ₗ e).symm
  have hdim : Module.finrank K (TemperleyLieb K δ n ⧸ S.restrictScalars K) =
      Module.finrank K (Path r n (n + 1 - 2 * k) → K) := by
    rw [(E ≪≫ₗ e).finrank_eq, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, card_monicDiagram hr (by omega),
      show n - 2 * k + 1 = n + 1 - 2 * k by omega]
  let Θ := (S.restrictScalars K).liftQ θ hle
  have hΘ : Function.Surjective Θ := fun y =>
    (hsurj y).imp' Submodule.Quotient.mk fun _ h => h
  refine ⟨E.symm ≪≫ₗ LinearEquiv.ofBijective Θ
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).2 hΘ, hΘ⟩, fun x v => ?_⟩
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  change f (x * y) *ᵥ Pi.single p 1 = f x *ᵥ (f y *ᵥ Pi.single p 1)
  rw [map_mul, mulVec_mulVec]

/-- **The matrix of a braid word is the action of its braid on a standard module**, for every word
`w` on `n` strands, every unit `A` of a field and every `k` and `r` with `2k ≤ n < r` and
`n + 1 - 2k < r`, as long as the weights `λ_1, …, λ_{r-1}` at the loop value `-A² - A⁻²` do not
vanish. The letter `(i, true)` of the word stands for the generator `σ_i` and the letter
`(i, false)` for its inverse. -/
theorem exists_standardRep_equiv (A : Kˣ) {k : ℕ} (hr : n < r)
    (hw : ∀ j, 0 < j → j < r → weight (loop A) j ≠ 0) (hk : 2 * k ≤ n) (hℓ : n + 1 - 2 * k < r) :
    ∃ Φ : TemperleyLieb.StandardModule K (-(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) n k ≃ₗ[K]
        (Path r n (n + 1 - 2 * k) → K),
      ∀ (w : List (Fin (n - 1) × Bool)) v,
        Φ (TemperleyLieb.standardRep n A k (FreeGroup.lift BraidGroup.sigma (FreeGroup.mk w)) v) =
          wordMatrix A r n (n + 1 - 2 * k) w *ᵥ Φ v := by
  obtain ⟨Φ, hΦ⟩ := exists_standardModule_equiv_path
    (δ := -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) hr hw hk hℓ
  refine ⟨Φ, fun w v => ?_⟩
  have hσ (i : Fin (n - 1)) : TemperleyLieb.braidRep n A (BraidGroup.sigma i) =
    TemperleyLieb.braidGenerator n A i := PresentedGroup.toGroup.of _
  have haff (a b : K) (i : Fin (n - 1)) :
      pathRep (n + 1 - 2 * k) hr hw (a • 1 + b • TemperleyLieb.e K (loop A) n i) =
        a • 1 + b • tl (loop A) r n (n + 1 - 2 * k) i := by
    rw [map_add, map_smul, map_smul, map_one, pathRep_e]
  have hlet (x : Fin (n - 1) × Bool) (v) :
      Φ (TemperleyLieb.standardRep n A k
        (cond x.2 (BraidGroup.sigma x.1) (BraidGroup.sigma x.1)⁻¹) v) =
          letterMatrix A r n (n + 1 - 2 * k) x *ᵥ Φ v := by
    refine (hΦ (TemperleyLieb.braidRep n A _).val v).trans (congrArg (· *ᵥ Φ v) ?_)
    rcases x with ⟨i, - | -⟩
    · simp only [cond_false, map_inv, hσ]
      exact (haff _ _ i).trans (add_comm _ _)
    · simp only [cond_true, hσ]
      exact haff _ _ i
  rw [FreeGroup.lift_mk]
  induction w with
  | nil =>
    rw [List.map_nil, List.prod_nil, map_one, wordMatrix_nil, one_mulVec]
    rfl
  | cons x w ih =>
    rw [List.map_cons, List.prod_cons, map_mul, wordMatrix_cons, ← mulVec_mulVec, ← ih]
    exact hlet x _

end Published2.Links.JonesPath
