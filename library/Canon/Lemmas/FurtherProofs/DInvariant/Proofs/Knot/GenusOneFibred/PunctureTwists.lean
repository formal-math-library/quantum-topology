import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.GroupTheory.FreeGroup.NielsenReduction

/-!
# The twists of the once-punctured torus

The two twists `b ↦ b a` and `a ↦ a b⁻¹` fix `a b a⁻¹ b⁻¹`.  Every automorphism of the free group
on `a`, `b` is an inner one times a product of twists, possibly times the exchange of the letters,
and a product of twists with trivial matrix is a power of the conjugation by the commutator.

## Main definitions

* `FurtherProofs.DInvariant.Knot.GenusOneFibred.boundaryWord`: the commutator `a b a⁻¹ b⁻¹`.
* `FurtherProofs.DInvariant.Knot.GenusOneFibred.twistAction`: a word in the two twists as an
  automorphism.

## Main results

* `FurtherProofs.DInvariant.Knot.GenusOneFibred.exists_eq_conj_mul_twistAction`: the shape of
  every automorphism. -/

namespace FurtherProofs.DInvariant.Knot.GenusOneFibred

open _root_.FreeGroup FurtherProofs.DInvariant.FreeGroup MulAut

open scoped Matrix

/-- The commutator of the two generators, the boundary of the once-punctured torus. -/
def boundaryWord : FreeGroup (Fin 2) := of 0 * of 1 * (of 0)⁻¹ * (of 1)⁻¹

/-- Two endomorphisms given on the generators, inverse to each other there, as an automorphism. -/
private def autOfLetters (f g : Fin 2 → FreeGroup (Fin 2)) (h₁ : ∀ i, lift f (g i) = of i)
    (h₂ : ∀ i, lift g (f i) = of i) : MulAut (FreeGroup (Fin 2)) :=
  MonoidHom.toMulEquiv (lift f) (lift g) (FreeGroup.ext_hom _ _ fun i => by simpa using h₂ i)
    (FreeGroup.ext_hom _ _ fun i => by simpa using h₁ i)

/-- The twist `b ↦ b a`. -/
def twistA : MulAut (FreeGroup (Fin 2)) :=
  autOfLetters ![of 0, of 1 * of 0] ![of 0, of 1 * (of 0)⁻¹] (by decide) (by decide)

/-- The twist `a ↦ a b⁻¹`. -/
def twistB : MulAut (FreeGroup (Fin 2)) :=
  autOfLetters ![of 0 * (of 1)⁻¹, of 1] ![of 0 * of 1, of 1] (by decide) (by decide)

/-- The exchange of the two generators. -/
def exchange : MulAut (FreeGroup (Fin 2)) :=
  autOfLetters ![of 1, of 0] ![of 1, of 0] (by decide) (by decide)

/-- Automorphisms that agree on the two generators are equal. -/
theorem aut_ext {φ ψ : MulAut (FreeGroup (Fin 2))} (h : ∀ i, φ (of i) = ψ (of i)) : φ = ψ :=
  MulEquiv.toMonoidHom_injective (FreeGroup.ext_hom _ _ h)

/-- A word in the two twists as an automorphism. -/
def twistAction : FreeGroup (Fin 2) →* MulAut (FreeGroup (Fin 2)) := lift ![twistA, twistB]

@[simp] theorem twistAction_zero : twistAction (of 0) = twistA := by simp [twistAction]

@[simp] theorem twistAction_one : twistAction (of 1) = twistB := by simp [twistAction]

/-- Products of twists fix the commutator. -/
theorem twistAction_boundaryWord (w : FreeGroup (Fin 2)) :
    twistAction w boundaryWord = boundaryWord := by
  have h : w ∈ (MulAction.stabilizer (MulAut (FreeGroup (Fin 2))) boundaryWord).comap
      twistAction := by
    have : (⊤ : Subgroup (FreeGroup (Fin 2))) ≤
        (MulAction.stabilizer (MulAut (FreeGroup (Fin 2))) boundaryWord).comap twistAction := by
      rw [← closure_range_of, Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      show twistAction (of i) boundaryWord = boundaryWord
      fin_cases i
      · decide
      · decide
    exact this (Subgroup.mem_top w)
  exact h

/-- The sixth power of the product of the twists is the conjugation by the inverse of the
commutator. -/
theorem twist_mul_pow_six : (twistA * twistB) ^ 6 = MulAut.conj boundaryWord⁻¹ :=
  aut_ext (by decide +kernel)

/-- Conjugation by the commutator is a product of twists. -/
theorem conj_boundaryWord_mem : MulAut.conj boundaryWord ∈ twistAction.range :=
  ⟨((of 0 * of 1) ^ 6)⁻¹, by simp [twist_mul_pow_six]⟩

/-- An automorphism moves the conjugations. -/
theorem mul_conj_eq_conj_mul (φ : MulAut (FreeGroup (Fin 2))) (g : FreeGroup (Fin 2)) :
    φ * MulAut.conj g = MulAut.conj (φ g) * φ := by
  refine MulEquiv.ext fun x => ?_
  simp [MulAut.mul_apply, MulAut.conj_apply]

/-- An automorphism is an inner one times a product of twists, possibly times the exchange. -/
theorem exists_eq_conj_mul_twistAction (φ : MulAut (FreeGroup (Fin 2))) :
    ∃ (g w : FreeGroup (Fin 2)) (e : Bool),
      φ = MulAut.conj g * (twistAction w * cond e exchange 1) := by
  -- the exchange interchanges the twists up to inversion
  have hswap : ∀ w, ∃ w', exchange * twistAction w = twistAction w' * exchange := by
    intro w
    induction w using FreeGroup.induction_on with
    | C1 => exact ⟨1, by simp⟩
    | of i =>
      fin_cases i
      · exact ⟨(of 1)⁻¹, aut_ext (by simp [twistAction]; decide)⟩
      · exact ⟨(of 0)⁻¹, aut_ext (by simp [twistAction]; decide)⟩
    | inv_of i h =>
      obtain ⟨w', hw'⟩ := h
      refine ⟨w'⁻¹, ?_⟩
      rw [_root_.map_inv twistAction, _root_.map_inv twistAction, eq_inv_mul_iff_mul_eq,
        ← mul_assoc, ← hw', mul_assoc, mul_inv_cancel, mul_one]
    | mul u v hu hv =>
      obtain ⟨u', hu'⟩ := hu
      obtain ⟨v', hv'⟩ := hv
      exact ⟨u' * v', by rw [_root_.map_mul twistAction, _root_.map_mul twistAction, ← mul_assoc,
        hu', mul_assoc, hv', ← mul_assoc]⟩
  have hexsq : exchange * exchange = 1 := aut_ext (by decide)
  let S : Subgroup (MulAut (FreeGroup (Fin 2))) :=
    { carrier := {φ | ∃ (g w : FreeGroup (Fin 2)) (e : Bool),
        φ = MulAut.conj g * (twistAction w * cond e exchange 1)}
      one_mem' := ⟨1, 1, false, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨g, w, e, rfl⟩ ⟨g', w', e', rfl⟩
        set σ := twistAction w * cond e exchange 1 with hσ
        obtain ⟨w'', hw''⟩ : ∃ w'', cond e exchange 1 * twistAction w' =
            twistAction w'' * cond e exchange 1 := by
          cases e
          · exact ⟨w', by simp⟩
          · exact hswap w'
        refine ⟨g * σ g', w * w'', xor e e', ?_⟩
        have he : cond e exchange 1 * cond e' exchange 1 =
            cond (xor e e') exchange (1 : MulAut (FreeGroup (Fin 2))) := by
          cases e <;> cases e' <;> simp [hexsq]
        rw [show MulAut.conj g * σ * (MulAut.conj g' * (twistAction w' * cond e' exchange 1)) =
          MulAut.conj g * (σ * MulAut.conj g') * (twistAction w' * cond e' exchange 1) by group,
          mul_conj_eq_conj_mul, _root_.map_mul MulAut.conj, _root_.map_mul twistAction, ← he, hσ]
        simp only [mul_assoc]
        rw [← mul_assoc (cond e exchange 1) (twistAction w'), hw'', mul_assoc]
      inv_mem' := by
        rintro _ ⟨g, w, e, rfl⟩
        set σ := twistAction w * cond e exchange 1 with hσ
        obtain ⟨w'', hw''⟩ : ∃ w'', cond e exchange 1 * twistAction w⁻¹ =
            twistAction w'' * cond e exchange 1 := by
          cases e
          · exact ⟨w⁻¹, by simp⟩
          · exact hswap w⁻¹
        refine ⟨σ⁻¹ g⁻¹, w'', e, ?_⟩
        rw [mul_inv_rev, ← _root_.map_inv, mul_conj_eq_conj_mul, ← hw'', _root_.map_inv, hσ, mul_inv_rev]
        cases e
        · simp
        · rw [cond_true, inv_eq_of_mul_eq_one_right hexsq, _root_.map_inv twistAction] }
  suffices h : S = ⊤ from show φ ∈ S from h ▸ Subgroup.mem_top φ
  rw [eq_top_iff, ← closure_isElementaryNielsen_eq_top, Subgroup.closure_le]
  rintro ψ hψ
  -- an elementary automorphism is determined by its values on the two generators
  have hmem : ∀ A B : FreeGroup (Fin 2), ψ (of 0) = A → ψ (of 1) = B →
      ∀ (g w : FreeGroup (Fin 2)) (e : Bool),
        (MulAut.conj g * (twistAction w * cond e exchange 1)) (of 0) = A →
        (MulAut.conj g * (twistAction w * cond e exchange 1)) (of 1) = B → ψ ∈ S :=
    fun A B hA hB g w e ha hb => ⟨g, w, e, aut_ext (fun i => by
      fin_cases i
      · exact hA.trans ha.symm
      · exact hB.trans hb.symm)⟩
  rcases hψ with ⟨σ, hσ⟩ | ⟨i, j, hij, hi, hx⟩
  · have h0 : ψ (of 0) = letterVal (σ (0, true)) := hσ (0, true)
    have h1 : ψ (of 1) = letterVal (σ (1, true)) := hσ (1, true)
    -- the images of the two generators lie on different generators
    have hne : (σ (0, true)).1 ≠ (σ (1, true)).1 := by
      intro h
      rcases fst_eq_fst_iff.1 h with h' | h'
      · rw [h', ← h1] at h0
        exact absurd (ψ.injective h0) (by decide)
      · rw [h', letterVal_flipLetter, ← h1, ← _root_.map_inv] at h0
        exact absurd (ψ.injective h0) (by decide)
    generalize σ (0, true) = l at h0 hne
    generalize σ (1, true) = m at h1 hne
    obtain ⟨l₁, l₂⟩ := l
    obtain ⟨m₁, m₂⟩ := m
    fin_cases l₁ <;> fin_cases m₁ <;> (first | exact absurd rfl hne | skip) <;>
      cases l₂ <;> cases m₂
    -- the eight signed permutations of the two letters
    all_goals
      first
        | exact hmem _ _ h0 h1 1 1 false (by decide) (by decide)
        | exact hmem _ _ h0 h1 1 1 true (by decide) (by decide)
        | exact hmem _ _ h0 h1 (of 1)⁻¹ (of 0 * of 1 * of 0) false (by decide) (by decide)
        | exact hmem _ _ h0 h1 (of 1)⁻¹ (of 0 * of 1 * of 0) true (by decide) (by decide)
        | exact hmem _ _ h0 h1 (of 0)⁻¹ (of 0 * of 1 * of 0)⁻¹ false (by decide) (by decide)
        | exact hmem _ _ h0 h1 (of 0)⁻¹ (of 0 * of 1 * of 0)⁻¹ true (by decide) (by decide)
        | exact hmem _ _ h0 h1 ((of 0)⁻¹ * (of 1)⁻¹) ((of 0 * of 1 * of 0) ^ 2) false
            (by decide) (by decide)
        | exact hmem _ _ h0 h1 ((of 0)⁻¹ * (of 1)⁻¹) ((of 0 * of 1 * of 0) ^ 2) true
            (by decide) (by decide)
  · fin_cases i <;> fin_cases j <;> (first | exact absurd rfl hij | skip)
    · exact hmem _ _ hi (hx 1 (by decide)) 1 (of 1)⁻¹ false (by decide) (by decide)
    · exact hmem _ _ (hx 0 (by decide)) hi 1 (of 0) false (by decide) (by decide)

end FurtherProofs.DInvariant.Knot.GenusOneFibred
