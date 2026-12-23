import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Block.Coordinates
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Equation
import Canon.Lemmas.OblomkovRozansky.CharacterTwist
import Canon.Lemmas.OblomkovRozansky.LocusSpace

/-!
# The entries of `g` below the diagonal, one at a time

Where the wider entries of `g` below the diagonal vanish, one more entry is an equation that the
group multiplies by a character.

## Main definitions

* `FurtherTheory.lowerLocus A`: the points of the reduced space where the entries of `g` opposite to
  `A` vanish.
* `FurtherTheory.lowerStep`: one more equation.
-/

noncomputable section

open Matrix MatrixFactorization MatrixFactorization.BorelSpace MvPolynomial OblomkovRozansky

namespace FurtherTheory

variable {n : ℕ}

/-- An entry of a product with two upper triangular matrices, when the entries outside it vanish. -/
theorem mul_mul_apply_corner {A M C : Matrix (Fin n) (Fin n) ℂ} (hA : A.BlockTriangular id)
    (hC : C.BlockTriangular id) {i j : Fin n}
    (h : ∀ p q, i ≤ p → q ≤ j → ¬(p = i ∧ q = j) → M p q = 0) :
    (A * M * C) i j = A i i * M i j * C j j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j (fun q _ hq => ?_) (by simp), Matrix.mul_apply,
    Finset.sum_eq_single i (fun p _ hp => ?_) (by simp)]
  · rcases lt_or_gt_of_ne hp with hp | hp
    · rw [hA hp, zero_mul]
    · rw [h p j hp.le le_rfl fun e => hp.ne' e.1, mul_zero]
  · rcases lt_or_gt_of_ne hq with hq | hq
    · rw [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_eq_zero fun p _ => ?_
      rcases lt_or_ge p i with hp | hp
      · rw [hA hp, zero_mul, zero_mul]
      · rw [h p q hp hq.le fun e => hq.ne e.2, mul_zero, zero_mul]
    · rw [hC hq, mul_zero]

/-- The entry of `g` below the diagonal opposite to a position above it. -/
def lowerG (a : Root n 1) (z : ReducedPoint n) : ℂ :=
  z.g.val a.col a.row

/-- The character by which the group multiplies the entry opposite to `a`, where the wider entries
vanish. -/
def lowerCharacter (a : Root n 1) : EquivGroup Unit n 2 →* ℂˣ :=
  copyEntry _ 0 a.col * (copyEntry _ 1 a.row)⁻¹

theorem lowerCharacter_mem (a : Root n 1) :
    (fun h => (lowerCharacter a h : ℂ)) ∈ equivGroupRing unitFunctions n 2 :=
  mul_mem (copyEntry_mem 0 a.col) (copyEntry_inv_mem 1 a.row)

theorem lowerG_smul {a : Root n 1} {z : ReducedPoint n}
    (hz : ∀ b : Root n 1, b.row ≤ a.row → a.col ≤ b.col → b ≠ a → lowerG b z = 0)
    (h : EquivGroup Unit n 2) : lowerG a (h • z) = lowerCharacter a h * lowerG a z := by
  have hc : BlockTriangular (((h.2.1 1)⁻¹ : borelSubgroup n) : GL (Fin n) ℂ).val id :=
    ((h.2.1 1)⁻¹).2
  refine (mul_mul_apply_corner (h.2.1 0).2 hc fun p q hp hq hne => ?_).trans ?_
  · exact hz ⟨0, q, p, lt_of_le_of_lt hq (lt_of_lt_of_le a.row_lt_col hp)⟩ hq hp
      fun e => hne ⟨congrArg Root.col e, congrArg Root.row e⟩
  · have e : (((h.2.1 1)⁻¹ : borelSubgroup n) : GL (Fin n) ℂ).val a.row a.row =
        (((copyEntry Unit 1 a.row h)⁻¹ : ℂˣ) : ℂ) := by
      rw [← map_inv]
      rfl
    rw [e, mul_right_comm]
    rfl

/-- The points of the reduced space where the entries of `g` opposite to the positions in `A`
vanish. -/
def lowerLocus (A : Finset (Root n 1)) (hA : IsWideClosed A) :
    SubMulAction (EquivGroup Unit n 2) (reducedSpace n).Point where
  carrier := {z : ReducedPoint n | ∀ a ∈ A, lowerG a z = 0}
  smul_mem' h z hz a ha := (lowerG_smul (fun b h₁ h₂ _ => hz b (hA a ha b h₁ h₂)) h).trans <| by
    rw [hz a ha, mul_zero]

instance (A : Finset (Root n 1)) (hA : IsWideClosed A) :
    Fact ((reducedSpace n).IsClosedLocus (lowerLocus A hA)) :=
  ⟨fun _ h a ha => h _ (g_mem_reducedRing a.col a.row) fun _ hy => hy a ha⟩

/-- The space of these points. -/
abbrev lowerSpace (A : Finset (Root n 1)) (hA : IsWideClosed A) :
    BorelSpace Unit unitFunctions n 2 :=
  (reducedSpace n).restrictSpace (lowerLocus A hA)

section Step

variable {A : Finset (Root n 1)} {hA : IsWideClosed A} {a : Root n 1}

/-- The inclusion of the locus where one more entry vanishes. -/
def lowerIncl (A : Finset (Root n 1)) (hA : IsWideClosed A) (hB : IsWideClosed (A.erase a))
    (z : (lowerSpace A hA).Point) : (lowerSpace (A.erase a) hB).Point :=
  ⟨z.1, fun b hb => z.2 b (Finset.mem_of_mem_erase hb)⟩

theorem span_killedIndices (ha : a ∈ A) : Ideal.span (X '' killedIndices A) =
    Ideal.span {(X (Sum.inr (Sum.inl (a.col, a.row))) : MvPolynomial (ReducedIndex n) ℂ)} ⊔
      Ideal.span (X '' killedIndices (A.erase a)) := by
  rw [← Ideal.span_union, ← Set.image_singleton, ← Set.image_union]
  congr 2
  ext v
  rcases v with p | p | p
  · simp [killedIndices]
  · simp only [killedIndices, Set.mem_ofPred_eq, Sum.elim_inr, Sum.elim_inl, Set.singleton_union,
      Set.mem_insert_iff, Sum.inr.injEq, Sum.inl.injEq]
    refine ⟨fun ⟨b, hb, e⟩ => ?_, ?_⟩
    · by_cases h : b = a
      · exact Or.inl (h ▸ e)
      · exact Or.inr ⟨b, Finset.mem_erase.2 ⟨h, hb⟩, e⟩
    · rintro (e | ⟨b, hb, e⟩)
      · exact ⟨a, ha, e⟩
      · exact ⟨b, Finset.mem_of_mem_erase hb, e⟩
  · simp [killedIndices]

theorem eval_eq_zero_of_mem_span {z : ReducedPoint n} (hz : ∀ a ∈ A, lowerG a z = 0)
    {p : MvPolynomial (ReducedIndex n) ℂ} (hp : p ∈ Ideal.span (X '' killedIndices A)) :
    eval (reducedCoordinates z) p = 0 := by
  refine (Ideal.span_le.2 ?_ : Ideal.span _ ≤ RingHom.ker (eval (reducedCoordinates z))) hp
  rintro _ ⟨v, hv, rfl⟩
  show eval (reducedCoordinates z) (X v) = 0
  rw [eval_X]
  rcases v with p | p | p
  · exact z.upper hv
  · obtain ⟨a, ha, rfl⟩ := hv
    exact hz a ha
  · exact z.strictlyUpper _ _ hv

/-- A function that vanishes where one more entry does is a multiple of that entry. -/
theorem exists_eq_lowerG_mul (ha : a ∈ A) (hB : IsWideClosed (A.erase a))
    {f : (lowerSpace (A.erase a) hB).Point → ℂ} (hf : f ∈ (lowerSpace (A.erase a) hB).ring)
    (h : ∀ z, f (lowerIncl A hA hB z) = 0) :
    ∃ g ∈ (lowerSpace (A.erase a) hB).ring, ∀ z, f z = lowerG a z.1 * g z := by
  obtain ⟨f, hf, rfl⟩ := hf
  obtain ⟨k, p, hp⟩ := exists_mul_det_pow hf
  have hmem : p ∈ Ideal.span (X '' killedIndices A) := mem_span_killedIndices fun z hz => by
    rw [← hp, show f z = 0 from h ⟨z, hz⟩, zero_mul]
  rw [span_killedIndices ha] at hmem
  obtain ⟨q, hq, r, hr, rfl⟩ := Submodule.mem_sup.1 hmem
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hq
  refine ⟨_, ⟨fun z => eval (reducedCoordinates z) q * (z.g.val.det)⁻¹ ^ k,
    mul_mem (eval_coordinates_mem q) (pow_mem detInv_mem_reducedRing k), rfl⟩, fun z => ?_⟩
  have key : ∀ x d L Q : ℂ, d ≠ 0 → x * d ^ k = Q * L → x = L * (Q * d⁻¹ ^ k) :=
    fun x d L Q hd e => by
      rw [inv_pow, ← mul_assoc, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero k hd), e, mul_comm]
  have e := hp z.1
  rw [map_add, eval_eq_zero_of_mem_span z.2 hr, add_zero, map_mul, eval_X] at e
  exact key _ _ _ _ (det_ne_zero z.1) e

/-- The next entry is no zero divisor. -/
theorem eq_zero_of_lowerG_mul (hB : IsWideClosed (A.erase a))
    {f : (lowerSpace (A.erase a) hB).Point → ℂ} (hf : f ∈ (lowerSpace (A.erase a) hB).ring)
    (h : ∀ z, lowerG a z.1 * f z = 0) : f = 0 := by
  obtain ⟨f, hf, rfl⟩ := hf
  obtain ⟨k, p, hp⟩ := exists_mul_det_pow hf
  let K := killedIndices (A.erase a)
  let v : ReducedIndex n := Sum.inr (Sum.inl (a.col, a.row))
  have hv : v ∉ K := fun ⟨b, hb, e⟩ => Finset.ne_of_mem_erase hb
    (Root.ext' (Subsingleton.elim _ _) (Prod.ext_iff.1 e).2.symm (Prod.ext_iff.1 e).1.symm)
  have hker : Ideal.span (X '' K) ≤ RingHom.ker (killVars (B := ℂ) K) := Ideal.span_le.2 <| by
    rintro _ ⟨w, hw, rfl⟩
    show killVars K (X w) = 0
    rw [killVars, aeval_X, Set.indicator_of_notMem (not_not.2 hw)]
  have h0 : killVars K (X v * p) = 0 := hker (mem_span_killedIndices fun z hz => by
    rw [map_mul, eval_X, ← hp, ← mul_assoc]
    exact (congrArg (· * _) (h ⟨z, hz⟩)).trans (zero_mul _))
  rw [map_mul, killVars_X_of_notMem hv] at h0
  have h1 := sub_killVars_mem K p
  rw [(mul_eq_zero.1 h0).resolve_left (X_ne_zero v), sub_zero] at h1
  funext z
  have e := hp z.1
  rw [eval_eq_zero_of_mem_span z.2 h1] at e
  exact (mul_eq_zero.1 e).resolve_right (pow_ne_zero k (det_ne_zero z.1))

end Step

end FurtherTheory
