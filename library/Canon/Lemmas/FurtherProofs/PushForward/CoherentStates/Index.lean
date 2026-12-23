/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.Induction
import Canon.Lemmas.KTheory.Banach.LineIndex
import Canon.Lemmas.FurtherProofs.PushForward.CoherentStates.Matrices

/-!
# The index of coherent states

Let a compact group `K` with coherent states act on a Banach algebra, and let `φ : H → K` be a
homomorphism such that every representation of `H` is a summand of a restricted one and the image
contains all elements that keep the line of the state.  The idempotent near the quantisation of an
idempotent matrix that `H` fixes has a class in the equivariant `K_0` for `K`.  In large degree
equivalent idempotents give one class and sums give sums, so this is a homomorphism from the
equivariant `K_0` for `H` to the germs at infinity of sequences in the equivariant `K_0` for `K`.

## Main results

* `KTheory.CoherentStates.quantizedClass`: the class in one degree.
* `KTheory.CoherentStates.eventually_quantizedClass_congr`: its invariance in large degree.
* `KTheory.CoherentStates.index`: the index homomorphism.
-/

open Filter Matrix Topology
open scoped Matrix.Norms.Operator

namespace KTheory.CoherentStates

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] (S : CoherentStates K) (N : ℕ)
  {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R] {σ : K →* (R →ₐ[ℂ] R)}
  (hσ : Continuous fun q : K × R => σ q.1 q.2) {ι κ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] {ρ : K →* Matrix ι ι ℂ} (hρ : Continuous ρ)
  {π : K →* Matrix κ κ ℂ} (hπ : Continuous π)

/-- The idempotent near a quantisation is an intertwiner. -/
theorem intertwines_spectralIdempotent_quantMatrix {e : Matrix ι ι R}
    (h : IsAlmostIdempotent (S.quantMatrix N hσ hρ e)) :
    Intertwines σ (tensorRep (S.rep N) ρ) (tensorRep (S.rep N) ρ)
      (spectralIdempotent (S.quantMatrix N hσ hρ e)) := fun g => by
  have : CompleteSpace (Matrix (Fin (S.dim N) × ι) (Fin (S.dim N) × ι) R) := completeSpace_matrix
  exact (twistAlgHom_eq_self_iff g).1 (map_spectralIdempotent_eq_self h _
    (continuous_twistAlgHom (hσ.comp (continuous_const.prodMk continuous_id)) _)
    ((twistAlgHom_eq_self_iff g).2 (S.intertwines_quantMatrix N hσ hρ e g)))

open scoped Classical in
/-- The class of the idempotent near the quantisation in degree `N`, and zero where the
quantisation is not almost idempotent. -/
noncomputable def quantizedClass (e : Matrix ι ι R) : equivariantK0 σ :=
  if h : IsAlmostIdempotent (S.quantMatrix N hσ hρ e) then
    haveI : CompleteSpace (Matrix (Fin (S.dim N) × ι) (Fin (S.dim N) × ι) R) :=
      completeSpace_matrix
    idemClass σ (tensorRep (S.rep N) ρ) (continuous_tensorRep (S.irreducible N).continuous hρ)
      (spectralIdempotent (S.quantMatrix N hσ hρ e)) h.isIdempotentElem
      (S.intertwines_spectralIdempotent_quantMatrix N hσ hρ h)
  else 0

/-- In large degree the quantisation of an invariant idempotent is almost idempotent. -/
theorem eventually_isAlmostIdempotent {e : Matrix ι ι R} (he : IsIdempotentElem e)
    (heq : ∀ t, ‖S.overlap t‖ = 1 → twistAction σ ρ t e = e) :
    ∀ᶠ N in atTop, IsAlmostIdempotent (S.quantMatrix N hσ hρ e) := by
  filter_upwards [S.eventually_norm_blockOperator_quantMatrix_mul_sub_le hσ hρ e heq
    (ε := 1 / 8) (by norm_num)] with N hN
  rw [he.eq] at hN
  exact (S.isNormRepresentation_blockOperator N (R := R) (ι := ι)).isAlmostIdempotent
    (by linarith)

/-- The quantisation of the identity matrix. -/
theorem quantMatrix_one : S.quantMatrix N hσ hρ 1 = 1 := by
  have : CompleteSpace (Matrix ι ι R) := completeSpace_matrix
  rw [quantMatrix_eq, S.quantize_of_fixed N _ fun g => map_one _, ← Matrix.diagonal_one]
  exact map_one _

/-- In large degree invariant elements that are inverse to each other between two idempotents give
inverse elements between the idempotents near the quantisations. -/
theorem eventually_exists_equivalence {e f u v : Matrix ι ι R} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) (heq : ∀ t, ‖S.overlap t‖ = 1 → twistAction σ ρ t e = e)
    (hfq : ∀ t, ‖S.overlap t‖ = 1 → twistAction σ ρ t f = f)
    (hu : ∀ t, ‖S.overlap t‖ = 1 → twistAction σ ρ t u = u)
    (hv : ∀ t, ‖S.overlap t‖ = 1 → twistAction σ ρ t v = v) (hvu : v * u = e) (huv : u * v = f) :
    ∀ᶠ N in atTop, IsAlmostIdempotent (S.quantMatrix N hσ hρ e) ∧
      IsAlmostIdempotent (S.quantMatrix N hσ hρ f) ∧
      ∃ u' v' : Matrix (Fin (S.dim N) × ι) (Fin (S.dim N) × ι) R,
        v' * u' = spectralIdempotent (S.quantMatrix N hσ hρ e) ∧
        u' * v' = spectralIdempotent (S.quantMatrix N hσ hρ f) ∧
        Intertwines σ (tensorRep (S.rep N) ρ) (tensorRep (S.rep N) ρ) u' ∧
        Intertwines σ (tensorRep (S.rep N) ρ) (tensorRep (S.rep N) ρ) v' := by
  obtain ⟨C, hC0, hC⟩ : ∃ C, 0 ≤ C ∧ ∀ N (e : Matrix ι ι R),
      ‖S.blockOperator N R ι (S.quantMatrix N hσ hρ e)‖ ≤
        C * ‖orbit (continuous_twistAction hσ hρ) e‖ :=
    ⟨S.growth ^ 2, sq_nonneg _, fun N e => S.norm_blockOperator_quantMatrix_le N hσ hρ e⟩
  set o := fun m : Matrix ι ι R => ‖orbit (continuous_twistAction hσ hρ) m‖
  have ho : ∀ m, 0 ≤ C * o m := fun m => mul_nonneg hC0 (norm_nonneg _)
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = C * o e + C * o f + C * o u + C * o v + C * o 1 + 1 := ⟨_, rfl⟩
  have n₁ := ho e
  have n₂ := ho f
  have n₃ := ho u
  have n₄ := ho v
  have n₅ := ho 1
  have hB : 1 ≤ B := by linarith
  have hB15 : 0 < B ^ 15 := pow_pos (by linarith) 15
  have hε : (0 : ℝ) < 1 / (40000000 * B ^ 15) := one_div_pos.2 (by linarith)
  filter_upwards [S.eventually_norm_blockOperator_quantMatrix_mul_sub_le hσ hρ e heq hε,
    S.eventually_norm_blockOperator_quantMatrix_mul_sub_le hσ hρ f hfq hε,
    S.eventually_norm_blockOperator_quantMatrix_mul_sub_le hσ hρ v hu hε,
    S.eventually_norm_blockOperator_quantMatrix_mul_sub_le hσ hρ u hv hε]
    with N hMe hMf hMvu hMuv
  rw [he.eq] at hMe
  rw [hf.eq] at hMf
  rw [hvu] at hMvu
  rw [huv] at hMuv
  have : CompleteSpace (Matrix (Fin (S.dim N) × ι) (Fin (S.dim N) × ι) R) := completeSpace_matrix
  have hb1 := hC N 1
  rw [quantMatrix_one] at hb1
  obtain ⟨hqe, hqf, u', v', h1, h2, hfix⟩ :=
    (S.isNormRepresentation_blockOperator N (R := R) (ι := ι)).exists_equivalence_spectral
      hB (hb1.trans (by linarith)) ((hC N e).trans (by linarith)) ((hC N f).trans (by linarith))
      ((hC N u).trans (by linarith)) ((hC N v).trans (by linarith)) hMe hMf hMvu hMuv
      (by rw [mul_one_div, div_lt_one (by linarith)]; linarith)
  have hfix' := fun g => hfix (twistAlgHom σ (tensorRep (S.rep N) ρ) g)
    (continuous_twistAlgHom (hσ.comp (continuous_const.prodMk continuous_id)) _)
    ((twistAlgHom_eq_self_iff g).2 (S.intertwines_quantMatrix N hσ hρ e g))
    ((twistAlgHom_eq_self_iff g).2 (S.intertwines_quantMatrix N hσ hρ f g))
    ((twistAlgHom_eq_self_iff g).2 (S.intertwines_quantMatrix N hσ hρ u g))
    ((twistAlgHom_eq_self_iff g).2 (S.intertwines_quantMatrix N hσ hρ v g))
  exact ⟨hqe, hqf, u', v', h1, h2, fun g => (twistAlgHom_eq_self_iff g).1 (hfix' g).1,
    fun g => (twistAlgHom_eq_self_iff g).1 (hfix' g).2⟩

/-- In large degree invariant idempotents with mutually inverse invariant elements between them give
one class. -/
theorem eventually_quantizedClass_congr_square {e f u v : Matrix ι ι R} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) (heq : ∀ t, ‖S.overlap t‖ = 1 → twistAction σ ρ t e = e)
    (hfq : ∀ t, ‖S.overlap t‖ = 1 → twistAction σ ρ t f = f)
    (hu : ∀ t, ‖S.overlap t‖ = 1 → twistAction σ ρ t u = u)
    (hv : ∀ t, ‖S.overlap t‖ = 1 → twistAction σ ρ t v = v) (hvu : v * u = e) (huv : u * v = f) :
    ∀ᶠ N in atTop, S.quantizedClass N hσ hρ e = S.quantizedClass N hσ hρ f := by
  filter_upwards [S.eventually_exists_equivalence hσ hρ he hf heq hfq hu hv hvu huv]
    with N ⟨hqe, hqf, u', v', h1, h2, h3, h4⟩
  rw [quantizedClass, quantizedClass, dif_pos hqe, dif_pos hqf]
  exact idemClass_congr _ _ _ _ _ _ ⟨u', v', h1, h2, h3, h4⟩

/-- The quantisation of a block diagonal matrix. -/
theorem quantMatrix_fromBlocks (e : Matrix ι ι R) (d : Matrix κ κ R) :
    S.quantMatrix N hσ (continuous_blockRep hρ hπ) (fromBlocks e 0 0 d) =
      (fromBlocks (S.quantMatrix N hσ hρ e) 0 0 (S.quantMatrix N hσ hπ d)).submatrix
        (Equiv.prodSumDistrib (Fin (S.dim N)) ι κ) (Equiv.prodSumDistrib (Fin (S.dim N)) ι κ) := by
  have h : ∀ g, twistAction σ (blockRep ρ π) g (fromBlocks e 0 0 d) =
      fromBlocks (twistAction σ ρ g e) 0 0 (twistAction σ π g d) := fun g => by
    simp [twistAction_apply, fromBlocks_map, fromBlocks_multiply, Matrix.map_zero]
  ext ⟨k, i | i⟩ ⟨l, j | j⟩ <;> simp [quantMatrix_apply, h]

/-- The quantisation of zero. -/
theorem quantMatrix_zero : S.quantMatrix N hσ hρ (0 : Matrix ι ι R) = 0 := by
  ext p q
  simp [quantMatrix_apply]

/-- The class of a block diagonal idempotent is the sum, in large degree. -/
theorem eventually_quantizedClass_fromBlocks {e : Matrix ι ι R} {d : Matrix κ κ R}
    (he : IsIdempotentElem e) (hd : IsIdempotentElem d)
    (heq : ∀ t, ‖S.overlap t‖ = 1 → twistAction σ ρ t e = e)
    (hdq : ∀ t, ‖S.overlap t‖ = 1 → twistAction σ π t d = d) :
    ∀ᶠ N in atTop, S.quantizedClass N hσ (continuous_blockRep hρ hπ) (fromBlocks e 0 0 d) =
      S.quantizedClass N hσ hρ e + S.quantizedClass N hσ hπ d := by
  filter_upwards [S.eventually_isAlmostIdempotent hσ hρ he heq,
    S.eventually_isAlmostIdempotent hσ hπ hd hdq] with N hqe hqd
  have c₁ : CompleteSpace (Matrix (Fin (S.dim N) × ι) (Fin (S.dim N) × ι) R) :=
    completeSpace_matrix
  have c₂ : CompleteSpace (Matrix (Fin (S.dim N) × κ) (Fin (S.dim N) × κ) R) :=
    completeSpace_matrix
  set a := Equiv.prodSumDistrib (Fin (S.dim N)) ι κ
  have hpair := hqe.prod hqd
  have hsp : spectralIdempotent (S.quantMatrix N hσ hρ e, S.quantMatrix N hσ hπ d) =
      (spectralIdempotent (S.quantMatrix N hσ hρ e),
        spectralIdempotent (S.quantMatrix N hσ hπ d)) :=
    Prod.ext (map_spectralIdempotent hpair (AlgHom.fst ℂ _ _) continuous_fst)
      (map_spectralIdempotent hpair (AlgHom.snd ℂ _ _) continuous_snd)
  have hq : S.quantMatrix N hσ (continuous_blockRep hρ hπ) (fromBlocks e 0 0 d) =
      blockDiagonalHom a (S.quantMatrix N hσ hρ e, S.quantMatrix N hσ hπ d) :=
    S.quantMatrix_fromBlocks N hσ hρ hπ e d
  have hqb : IsAlmostIdempotent
      (S.quantMatrix N hσ (continuous_blockRep hρ hπ) (fromBlocks e 0 0 d)) := by
    rw [hq]
    exact hpair.map _ (continuous_blockDiagonalHom a)
  unfold quantizedClass
  rw [dif_pos hqe, dif_pos hqd, dif_pos hqb]
  have hsp' : spectralIdempotent
      (S.quantMatrix N hσ (continuous_blockRep hρ hπ) (fromBlocks e 0 0 d)) =
      (fromBlocks (spectralIdempotent (S.quantMatrix N hσ hρ e)) 0 0
        (spectralIdempotent (S.quantMatrix N hσ hπ d))).submatrix a a := by
    rw [hq, ← map_spectralIdempotent hpair _ (continuous_blockDiagonalHom a), hsp]
    rfl
  rw [← idemClass_fromBlocks _ _ hqe.isIdempotentElem hqd.isIdempotentElem
    (S.intertwines_spectralIdempotent_quantMatrix N hσ hρ hqe)
    (S.intertwines_spectralIdempotent_quantMatrix N hσ hπ hqd)]
  refine (idemClass_congr _ _ _ _ _ _ ?_).symm
  have hrep : ∀ g, tensorRep (S.rep N) (blockRep ρ π) g =
      (blockRep (tensorRep (S.rep N) ρ) (tensorRep (S.rep N) π) g).submatrix a a := by
    intro g
    ext ⟨k, i | i⟩ ⟨l, j | j⟩ <;> simp [a]
  rw [hsp', funext hrep]
  exact idemEquiv_submatrix a
    (isIdempotentElem_fromBlocks hqe.isIdempotentElem hqd.isIdempotentElem)
    ((S.intertwines_spectralIdempotent_quantMatrix N hσ hρ hqe).fromBlocks intertwines_zero
      intertwines_zero (S.intertwines_spectralIdempotent_quantMatrix N hσ hπ hqd))

/-- The zero idempotent has class zero in every degree. -/
theorem quantizedClass_zero : S.quantizedClass N hσ hρ (0 : Matrix ι ι R) = 0 := by
  have : CompleteSpace (Matrix (Fin (S.dim N) × ι) (Fin (S.dim N) × ι) R) := completeSpace_matrix
  have hq : IsIdempotentElem (S.quantMatrix N hσ hρ (0 : Matrix ι ι R)) := by
    rw [quantMatrix_zero]; exact IsIdempotentElem.zero
  rw [quantizedClass, dif_pos (IsAlmostIdempotent.of_isIdempotentElem hq)]
  refine (idemClass_of_eq _ _ IsIdempotentElem.zero _ intertwines_zero ?_).trans
    (idemClass_zero _)
  rw [spectralIdempotent_of_isIdempotentElem hq, quantMatrix_zero]

section Subgroup

variable {H : Type*} [Group H] {φ : H →* K}

omit [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [CompleteSpace R] in
/-- An intertwiner for `H` is invariant. -/
theorem invariant_of_intertwines (hL : ∀ g, ‖S.overlap g‖ = 1 → g ∈ Set.range φ) {e : Matrix ι ι R}
    (he : Intertwines (σ.comp φ) (ρ.comp φ) (ρ.comp φ) e) (t : K) (ht : ‖S.overlap t‖ = 1) :
    twistAction σ ρ t e = e := by
  obtain ⟨x, rfl⟩ := hL t ht
  exact (twistAlgHom_eq_self_iff _).2 (he x)

variable (hL : ∀ g, ‖S.overlap g‖ = 1 → g ∈ Set.range φ)

include hL in
/-- In large degree idempotents that are equivalent for `H` have one class. -/
theorem eventually_quantizedClass_congr {e : Matrix ι ι R} {d : Matrix κ κ R}
    (he : IsIdempotentElem e) (hd : IsIdempotentElem d)
    (heq : Intertwines (σ.comp φ) (ρ.comp φ) (ρ.comp φ) e)
    (hdq : Intertwines (σ.comp φ) (π.comp φ) (π.comp φ) d)
    (h : IdemEquiv (σ.comp φ) (ρ.comp φ) e (π.comp φ) d) :
    ∀ᶠ N in atTop, S.quantizedClass N hσ hρ e = S.quantizedClass N hσ hπ d := by
  obtain ⟨u, v, hvu, huv, hu, hv⟩ := h
  have h0 : IsIdempotentElem (0 : Matrix ι ι R) := IsIdempotentElem.zero
  have h0' : IsIdempotentElem (0 : Matrix κ κ R) := IsIdempotentElem.zero
  have hb : ∀ {m : Matrix (ι ⊕ κ) (ι ⊕ κ) R}, Intertwines (σ.comp φ)
      (blockRep (ρ.comp φ) (π.comp φ)) (blockRep (ρ.comp φ) (π.comp φ)) m →
        ∀ t, ‖S.overlap t‖ = 1 → twistAction σ (blockRep ρ π) t m = m := fun hm =>
    S.invariant_of_intertwines hL hm
  filter_upwards [S.eventually_quantizedClass_congr_square hσ (continuous_blockRep hρ hπ)
      (u := fromBlocks 0 0 u 0) (v := fromBlocks 0 v 0 0)
      (isIdempotentElem_fromBlocks he h0') (isIdempotentElem_fromBlocks h0 hd)
      (hb (heq.fromBlocks intertwines_zero intertwines_zero intertwines_zero))
      (hb (intertwines_zero.fromBlocks intertwines_zero intertwines_zero hdq))
      (hb (intertwines_zero.fromBlocks intertwines_zero hu intertwines_zero))
      (hb (intertwines_zero.fromBlocks hv intertwines_zero intertwines_zero))
      (by simp [fromBlocks_multiply, hvu]) (by simp [fromBlocks_multiply, huv]),
    S.eventually_quantizedClass_fromBlocks hσ hρ hπ he h0' (S.invariant_of_intertwines hL heq)
      fun t _ => map_zero _,
    S.eventually_quantizedClass_fromBlocks hσ hρ hπ h0 hd (fun t _ => map_zero _)
      (S.invariant_of_intertwines hL hdq)]
    with N h1 h2 h3
  rw [h1, quantizedClass_zero, add_zero] at h2
  rw [h3, quantizedClass_zero, zero_add] at h2
  exact h2.symm

variable [TopologicalSpace H] (hsum : HasRestrictedSummands φ)

include hsum

omit [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [CompleteSpace R] in
/-- An idempotent for `H` is equivalent to one over a restricted representation. -/
theorem exists_restricted (P : EquivariantIdempotent (σ.comp φ)) :
    ∃ (m : ℕ) (ρ : K →* Matrix (Fin m) (Fin m) ℂ) (_ : Continuous ρ) (e : Matrix (Fin m) (Fin m) R),
      IsIdempotentElem e ∧ Intertwines (σ.comp φ) (ρ.comp φ) (ρ.comp φ) e ∧
        IdemEquiv (σ.comp φ) P.rep P.matrix (ρ.comp φ) e := by
  obtain ⟨m, ρ, i, q, hρ, hqi, hi, hq⟩ := hsum P.rank P.rep P.continuous_rep
  obtain ⟨h1, h2, h3⟩ := idemEquiv_summand (σT := σ.comp φ) (π := ⇑(ρ.comp φ)) hqi hi hq
    P.isIdempotentElem P.equivariant
  exact ⟨m, ρ, hρ, _, h1, h2, h3⟩

/-- The classes of the quantisations of an idempotent for `H`. -/
noncomputable def classes (P : EquivariantIdempotent (σ.comp φ)) (N : ℕ) : equivariantK0 σ :=
  S.quantizedClass N hσ (exists_restricted hsum P).choose_spec.choose_spec.choose
    (exists_restricted hsum P).choose_spec.choose_spec.choose_spec.choose

include hL in
/-- The classes of an idempotent are in large degree those of every equivalent one over a
restricted representation. -/
theorem eventually_classes_eq (P : EquivariantIdempotent (σ.comp φ)) {e : Matrix ι ι R}
    (he : IsIdempotentElem e) (heq : Intertwines (σ.comp φ) (ρ.comp φ) (ρ.comp φ) e)
    (h : IdemEquiv (σ.comp φ) P.rep P.matrix (ρ.comp φ) e) :
    ∀ᶠ N in atTop, S.classes hσ hsum P N = S.quantizedClass N hσ hρ e := by
  obtain ⟨h1, h2, h3⟩ := (exists_restricted hsum P).choose_spec.choose_spec.choose_spec.choose_spec
  exact S.eventually_quantizedClass_congr hσ _ hρ hL h1 he h2 heq
    (h3.symm.trans h1 he h)

include hL in
/-- The classes of a sum of idempotents are in large degree the sums of the classes. -/
theorem eventually_classes_sum (P Q : EquivariantIdempotent (σ.comp φ)) :
    ∀ᶠ N in atTop, S.classes hσ hsum (P.sum Q) N =
      S.classes hσ hsum P N + S.classes hσ hsum Q N := by
  obtain ⟨m, ρ, hρ, e, he, heq, hP⟩ := exists_restricted hsum P
  obtain ⟨n, π, hπ, d, hd, hdq, hQ⟩ := exists_restricted hsum Q
  have hed := isIdempotentElem_fromBlocks he hd
  have hb : Intertwines (σ.comp φ) ((blockRep ρ π).comp φ) ((blockRep ρ π).comp φ)
      (fromBlocks e 0 0 d) :=
    Intertwines.fromBlocks (ρ := ρ.comp φ) (π := π.comp φ) (ρ' := ρ.comp φ) (π' := π.comp φ)
      heq intertwines_zero intertwines_zero hdq
  have hPQ : IdemEquiv (σ.comp φ) (blockRep P.rep Q.rep) (fromBlocks P.matrix 0 0 Q.matrix)
      (blockRep (ρ.comp φ) (π.comp φ)) (fromBlocks e 0 0 d) :=
    IdemEquiv.fromBlocks (ρ := P.rep) (π := Q.rep) (ρ' := ρ.comp φ) (π' := π.comp φ) hP hQ
  filter_upwards [S.eventually_classes_eq hσ hρ hL hsum P he heq hP,
    S.eventually_classes_eq hσ hπ hL hsum Q hd hdq hQ,
    S.eventually_quantizedClass_fromBlocks hσ hρ hπ he hd (S.invariant_of_intertwines hL heq)
      (S.invariant_of_intertwines hL hdq),
    S.eventually_classes_eq hσ (continuous_blockRep hρ hπ) hL hsum (P.sum Q) hed hb
      (IdemEquiv.trans (P.sum Q).isIdempotentElem hed (idemEquiv_sum_blocks P Q) hPQ)]
    with N h1 h2 h3 h4
  rw [h4, h3, h1, h2]

/-- **The index of coherent states**: the homomorphism from the equivariant `K_0` for `H` to the
germs of the classes for `K` of the quantisations. -/
noncomputable def index :
    equivariantK0 (σ.comp φ) →+ Filter.Germ (atTop : Filter ℕ) (equivariantK0 σ) :=
  equivariantK0.lift (fun P => (S.classes hσ hsum P : Filter.Germ atTop (equivariantK0 σ)))
    (fun P Q h => Filter.Germ.coe_eq.2 <| by
      obtain ⟨m, ρ, hρ, e, he, heq, hQ⟩ := exists_restricted hsum Q
      filter_upwards [S.eventually_classes_eq hσ hρ hL hsum P he heq
        (IdemEquiv.trans P.isIdempotentElem he h hQ),
        S.eventually_classes_eq hσ hρ hL hsum Q he heq hQ] with N h1 h2
      exact h1.trans h2.symm)
    (fun P Q => by
      rw [← Filter.Germ.coe_add]
      exact Filter.Germ.coe_eq.2 (S.eventually_classes_sum hσ hL hsum P Q))

/-- The index of the class of an idempotent matrix over a restricted representation. -/
theorem index_idemClass (hφ : Continuous φ) {e : Matrix ι ι R} (he : IsIdempotentElem e)
    (heq : Intertwines (σ.comp φ) (ρ.comp φ) (ρ.comp φ) e) :
    S.index hσ hL hsum (idemClass (σ.comp φ) (ρ.comp φ) (hρ.comp hφ) e he heq) =
      ((fun N => S.quantizedClass N hσ hρ e : ℕ → equivariantK0 σ) :
        Filter.Germ atTop (equivariantK0 σ)) := by
  unfold index idemClass
  rw [equivariantK0.lift_of]
  exact Filter.Germ.coe_eq.2 (S.eventually_classes_eq hσ hρ hL hsum _ he heq
    (idemEquiv_numbered (σ.comp φ) (hρ.comp hφ) he heq).symm)

end Subgroup

end KTheory.CoherentStates
