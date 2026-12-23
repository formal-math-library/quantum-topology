import Canon.Lemmas.FurtherTheorems.TriplyGraded.CubeDegrees

/-!
# The reduced homology of the unknot without crossings

The closed braid of the empty word on one strand has one mark and one closing arc, with the Koszul
pair `(a; 0)`. Its reduced homology is a line in tridegree `(-1, 1, 0)`.
-/

namespace FurtherTheorems.TriplyGraded

open MvPolynomial
open KhovanovRozansky.Rasmussen (contract leftPos rightPos wedge koszulSign
  wedge_apply contract_coeff)

noncomputable section

/-- The only mark of the unknot without crossings. -/
def onlyMark : Mark 0 1 := toLex (0, 0)

/-- There is only one mark. -/
theorem eq_onlyMark (r : Mark 0 1) : r = onlyMark := by
  obtain ⟨⟨l, s⟩, rfl⟩ := toLex.surjective r
  obtain rfl : l = 0 := Fin.fin_one_eq_zero l
  obtain rfl : s = 0 := Fin.fin_one_eq_zero s
  rfl

/-- A set of marks is empty or consists of the only mark. -/
theorem finset_mark_cases (I : Finset (Mark 0 1)) : I = ∅ ∨ I = {onlyMark} := by
  rcases I.eq_empty_or_nonempty with h | ⟨r, hr⟩
  · exact Or.inl h
  · refine Or.inr (Finset.ext fun s => ?_)
    rw [eq_onlyMark s]
    rw [eq_onlyMark r] at hr
    simp [hr]

variable (p : Fin 0 → Fin (1 - 1)) (b : Fin 0 → Bool)

/-- The differential of the factorization is the multiplication by `a`. -/
theorem dFactorization_unknot (u : Cube 0 1 (MarkRing 0 1)) (ε : Fin 0 → Bool) :
    dFactorization p u ε ∅ = 0 ∧ dFactorization p u ε {onlyMark} = X none * u ε ∅ := by
  have h1 : koszulPair p (X none) markVar ε onlyMark = ((X none : MarkRing 0 1), 0) := by
    exact Prod.ext rfl (sub_self _)
  constructor
  · rw [dFactorization_apply]
    simp only [Finset.sum_empty, zero_add]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [eq_onlyMark r, h1]
    simp
  · rw [dFactorization_apply]
    simp only [Finset.sum_singleton, h1]
    rw [Finset.sum_eq_zero]
    · simp [koszulSign, Finset.filter_singleton]
    · intro r hr
      exact absurd (Finset.mem_singleton.2 (eq_onlyMark r)) (Finset.mem_compl.1 hr)

/-- A bihomogeneous polynomial in `a` and the differences of one mark is a monomial in `a`. -/
theorem eq_smul_pow {f : MarkRing 0 1} (hf : f ∈ differenceRing 0 1) {d : ℤ × ℤ}
    (hd : IsWeightedHomogeneous bidegree f d) (h0 : f ≠ 0) :
    ∃ (c : ℚ) (n : ℕ), f = C c * X none ^ n ∧ d = (2 * (n : ℤ), 0) := by
  have h1 : f ∈ supported ℚ {(none : Option (Mark 0 1))} := by
    refine (Algebra.adjoin_le ?_ : differenceRing 0 1 ≤ _) hf
    rintro _ (rfl | ⟨⟨r, s⟩, rfl⟩)
    · exact X_mem_supported.2 rfl
    · simp only [eq_onlyMark r, eq_onlyMark s, sub_self]
      exact zero_mem _
  rw [mem_supported] at h1
  have h2 : ∀ e ∈ f.support, e = Finsupp.single none (e none) := by
    intro e he
    ext v
    cases v with
    | none => simp
    | some r =>
      rw [Finsupp.single_eq_of_ne (by simp)]
      by_contra hr
      have := h1 (mem_vars_iff_mem_support (some r) |>.2 ⟨e, he, Finsupp.mem_support_iff.2 hr⟩)
      simp at this
  have h3 : ∀ e ∈ f.support, ((2 * (e none : ℤ), 0) : ℤ × ℤ) = d := by
    intro e he
    rw [← hd (mem_support_iff.1 he), h2 e he, Finsupp.weight_single]
    ext <;> simp [mul_comm]
  obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.2 fun h => h0 (support_eq_empty.1 h)
  refine ⟨coeff e f, e none, ?_, (h3 e he).symm⟩
  have h4 : f.support = {e} := by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨he, fun e' he' => ?_⟩
    have := (h3 e' he').trans (h3 e he).symm
    rw [h2 e he, h2 e' he']
    congr 1
    simpa using this
  conv_lhs => rw [f.as_sum, h4, Finset.sum_singleton]
  conv_lhs => rw [h2 e he]
  rw [X_pow_eq_monomial, C_mul_monomial, mul_one, ← h2 e he]

/-- Without crossings there is no differential between resolutions. -/
theorem dCube_unknot (u : Cube 0 1 (MarkRing 0 1)) : dCube p b u = 0 :=
  _root_.funext fun ε => _root_.funext fun I =>
    (cubeDiff_apply p b markVar u ε I).trans (Finset.sum_of_isEmpty _)

/-- The elements of a tridegree for the unknot without crossings. -/
theorem mem_piece_unknot {i j k : ℤ} {u : Cube 0 1 (MarkRing 0 1)} :
    u ∈ piece p b (differenceRing 0 1) i j k ↔ ∀ ε I,
      (k = 0 → u ε I ∈ differenceRing 0 1 ∧ IsWeightedHomogeneous bidegree (u ε I)
        (i + I.card, j - I.card)) ∧ (k ≠ 0 → u ε I = 0) := by
  rw [mem_piece_iff]
  refine forall_congr' fun ε => forall_congr' fun I => ?_
  have h1 : resolutionDegree b ε = 0 := Finset.sum_of_isEmpty _
  have h2 : degreeShift p b ε I = 0 := Finset.sum_of_isEmpty _
  rw [h1, h2, sub_zero, eq_comm, ne_comm]

/-- The boundaries vanish at the constants. -/
theorem constantCoeff_of_mem_boundaries {S : Subalgebra ℚ (MarkRing 0 1)} {i j k : ℤ}
    {u : Cube 0 1 (MarkRing 0 1)} (hu : u ∈ boundaries p b S i j k) (ε : Fin 0 → Bool) :
    constantCoeff (u ε {onlyMark}) = 0 := by
  obtain ⟨_, ⟨v, -, rfl⟩, _, ⟨w, -, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hu
  rw [dCube_unknot, add_zero, (dFactorization_unknot p v ε).2, map_mul, constantCoeff_X, zero_mul]

/-- A cycle of the unknot has no coefficient at the empty set, and a monomial in `a` at the other
set, in the degrees of a boundary if it is not constant. -/
theorem cycle_unknot {i j k : ℤ} {u : Cube 0 1 (MarkRing 0 1)}
    (hu : u ∈ cycles p b (differenceRing 0 1) i j k) (ε : Fin 0 → Bool) :
    u ε ∅ = 0 ∧ (u ε {onlyMark} = 0 ∨ ∃ (c : ℚ) (n : ℕ), u ε {onlyMark} = C c * X none ^ n ∧
      i + 1 = 2 * (n : ℤ) ∧ j = 1 ∧ k = 0) := by
  obtain ⟨⟨hu1, hu2⟩, -⟩ := hu
  have h0 : X none * u ε ∅ = 0 := by
    rw [← (dFactorization_unknot p u ε).2, show dFactorization p u = 0 from hu2]
    rfl
  refine ⟨(mul_eq_zero.1 h0).resolve_left (X_ne_zero none), or_iff_not_imp_left.2 fun h1 => ?_⟩
  have h2 := (mem_piece_unknot p b).1 hu1 ε {onlyMark}
  have hk : k = 0 := not_not.1 fun hk => h1 (h2.2 hk)
  obtain ⟨c, n, h3, h4⟩ := eq_smul_pow (h2.1 hk).1 (h2.1 hk).2 h1
  simp only [Finset.card_singleton, Nat.cast_one, Prod.mk.injEq] at h4
  exact ⟨c, n, h3, h4.1, by linarith [h4.2], hk⟩

/-- The reduced homology of the unknot without crossings is a line in tridegree `(-1, 1, 0)`. -/
theorem nonempty_reducedHomology_unknot : Nonempty (reducedHomology 1 [] (-1) 1 0 ≃ₗ[ℚ] ℚ) := by
  let p : Fin 0 → Fin (1 - 1) := fun j => (([] : List (Fin (1 - 1) × Bool)).get j).1
  let b : Fin 0 → Bool := fun j => (([] : List (Fin (1 - 1) × Bool)).get j).2
  let ε₀ : Fin 0 → Bool := fun _ => true
  let S := differenceRing 0 1
  let φ : ↥(cycles p b S (-1) 1 0) →ₗ[ℚ] ℚ :=
    { toFun := fun u => constantCoeff (u.1 ε₀ {onlyMark})
      map_add' := fun u v => map_add constantCoeff _ _
      map_smul' := fun c u => by
        change constantCoeff (c • u.1 ε₀ {onlyMark}) = c * _
        rw [smul_eq_C_mul, map_mul, constantCoeff_C] }
  have hφ : Function.Surjective φ := by
    intro c
    let u : Cube 0 1 (MarkRing 0 1) := fun _ I => if I = {onlyMark} then C c else 0
    have hu : u ∈ cycles p b S (-1) 1 0 := by
      refine ⟨⟨(mem_piece_unknot p b).2 fun ε I => ⟨fun _ => ?_, fun h => absurd rfl h⟩, ?_⟩, ?_⟩
      · rcases finset_mark_cases I with rfl | rfl
        · have h : u ε ∅ = 0 := if_neg (Finset.singleton_ne_empty _).symm
          rw [h]
          exact ⟨zero_mem _, isWeightedHomogeneous_zero ℚ _ _⟩
        · have h : u ε {onlyMark} = C c := if_pos rfl
          rw [h]
          exact ⟨S.algebraMap_mem c, isWeightedHomogeneous_C bidegree c⟩
      · refine _root_.funext fun ε => _root_.funext fun I => ?_
        rcases finset_mark_cases I with rfl | rfl
        · exact (dFactorization_unknot p u ε).1
        · rw [(dFactorization_unknot p u ε).2]
          exact mul_eq_zero_of_right _ (if_neg (Finset.singleton_ne_empty _).symm)
      · exact ⟨0, zero_mem _, by rw [map_zero, dCube_unknot]⟩
    have h : u ε₀ {onlyMark} = C c := if_pos rfl
    exact ⟨⟨u, hu⟩, (congrArg constantCoeff h).trans (constantCoeff_C _ c)⟩
  have hk : (boundaries p b S (-1) 1 0).submoduleOf (cycles p b S (-1) 1 0) = LinearMap.ker φ := by
    ext u
    constructor
    · exact fun hu => constantCoeff_of_mem_boundaries p b hu ε₀
    · intro hu
      have h : u.1 = 0 := by
        refine _root_.funext fun ε => _root_.funext fun I => ?_
        obtain ⟨h1, h2⟩ := cycle_unknot p b u.2 ε
        rcases finset_mark_cases I with rfl | rfl
        · exact h1
        · rcases h2 with h2 | ⟨c, n, h2, h3, -⟩
          · exact h2
          · obtain rfl : n = 0 := by omega
            have h4 : constantCoeff (u.1 ε₀ {onlyMark}) = 0 := hu
            rw [Subsingleton.elim ε₀ ε, h2, pow_zero, mul_one, constantCoeff_C] at h4
            rw [h2, h4, C_0, zero_mul]
            rfl
      change u.1 ∈ boundaries p b S (-1) 1 0
      rw [h]
      exact zero_mem _
  exact ⟨(Submodule.quotEquivOfEq _ _ hk).trans (φ.quotKerEquivOfSurjective hφ)⟩

/-- The reduced homology of the unknot without crossings vanishes outside tridegree `(-1, 1, 0)`. -/
theorem subsingleton_reducedHomology_unknot {i j k : ℤ} (h : ¬ (i = -1 ∧ j = 1 ∧ k = 0)) :
    Subsingleton (reducedHomology 1 [] i j k) := by
  let p : Fin 0 → Fin (1 - 1) := fun j => (([] : List (Fin (1 - 1) × Bool)).get j).1
  let b : Fin 0 → Bool := fun j => (([] : List (Fin (1 - 1) × Bool)).get j).2
  let S := differenceRing 0 1
  let ε₀ : Fin 0 → Bool := fun _ => true
  refine Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun u _ => ?_)
  change u.1 ∈ boundaries p b S i j k
  obtain ⟨h1, h2⟩ := cycle_unknot p b u.2 ε₀
  have hε (ε : Fin 0 → Bool) : ε = ε₀ := Subsingleton.elim _ _
  rcases h2 with h2 | ⟨c, n, h2, h3, h4, h5⟩
  · have h : u.1 = 0 := by
      refine _root_.funext fun ε => _root_.funext fun I => ?_
      rw [hε ε]
      rcases finset_mark_cases I with rfl | rfl
      · exact h1
      · exact h2
    rw [h]
    exact zero_mem _
  · obtain ⟨n, rfl⟩ : ∃ l, n = l + 1 := Nat.exists_eq_succ_of_ne_zero fun hn => h (by omega)
    refine Submodule.mem_sup_left ⟨fun _ I => if I = ∅ then C c * X none ^ n else 0, ?_, ?_⟩
    · refine (mem_piece_unknot p b).2 fun ε I => ⟨fun _ => ?_, fun h => absurd h5 h⟩
      split_ifs with hI
      · subst hI
        refine ⟨S.mul_mem (S.algebraMap_mem c) (S.pow_mem a_mem_differenceRing n), ?_⟩
        convert (isWeightedHomogeneous_C bidegree c).mul (isWeightedHomogeneous_a.pow n) using 1
        push_cast at h3
        ext
        · simp; linarith
        · simp; linarith
      · exact ⟨zero_mem _, isWeightedHomogeneous_zero ℚ _ _⟩
    · refine _root_.funext fun ε => _root_.funext fun I => ?_
      rw [hε ε]
      rcases finset_mark_cases I with rfl | rfl
      · rw [(dFactorization_unknot p _ ε₀).1, h1]
      · rw [(dFactorization_unknot p _ ε₀).2, h2, if_pos rfl]
        ring

end

end FurtherTheorems.TriplyGraded
