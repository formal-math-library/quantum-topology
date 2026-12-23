import Canon.FockGoncharov.HigherTeichmuller.Hitchin
import Mathlib.RingTheory.Artinian.Module

/-!
# Reductive homomorphisms

## Main results

* `FockGoncharov.isAdReductive_iff_exists_supIndep`: a homomorphism to `PGL_m(ℝ)` is reductive if
  and only if `sl_m(ℝ)` is a direct sum of irreducible representations.
-/

namespace FockGoncharov

/-- Complements and direct sums of irreducible subspaces, for a sublattice of the subspaces. -/
theorem exists_complement_iff_exists_supIndep {K E : Type*} [DivisionRing K] [AddCommGroup E]
    [Module K E] [FiniteDimensional K E] {P : Submodule K E → Prop} (h0 : P ⊥)
    (hinf : ∀ {U V}, P U → P V → P (U ⊓ V)) (hsup : ∀ {U V}, P U → P V → P (U ⊔ V))
    {V : Submodule K E} (hV : P V) :
    (∀ W ≤ V, P W → ∃ W', P W' ∧ Disjoint W W' ∧ W ⊔ W' = V) ↔
      ∃ S : Finset (Submodule K E), S.SupIndep id ∧ S.sup id = V ∧
        ∀ U ∈ S, P U ∧ U ≠ ⊥ ∧ ∀ W ≤ U, P W → W = ⊥ ∨ W = U := by
  classical
  constructor
  · intro h
    suffices H : ∀ V' ≤ V, P V' → ∃ S : Finset (Submodule K E), S.SupIndep id ∧ S.sup id = V' ∧
        ∀ U ∈ S, P U ∧ U ≠ ⊥ ∧ ∀ W ≤ U, P W → W = ⊥ ∨ W = U from H V le_rfl hV
    intro V'
    induction V' using WellFoundedLT.induction with
    | ind V' ih =>
      intro hle hV'
      rcases eq_or_ne V' ⊥ with rfl | hne
      · exact ⟨∅, Finset.supIndep_empty _, Finset.sup_empty, fun _ h => absurd h (by simp)⟩
      obtain ⟨U, ⟨hU, hU0, hUV⟩, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Submodule K E))
        {U | P U ∧ U ≠ ⊥ ∧ U ≤ V'} ⟨V', hV', hne, le_rfl⟩
      obtain ⟨U', hU', hd, hs⟩ := h U (hUV.trans hle) hU
      have hlt : U' ⊓ V' < V' := inf_le_right.lt_of_ne fun e =>
        hU0 (disjoint_self.1 (hd.mono_right (hUV.trans (inf_eq_right.1 e))))
      obtain ⟨S, hS, hS', hirr⟩ := ih _ hlt (hlt.le.trans hle) (hinf hU' hV')
      refine ⟨insert U S, hS.insert (hd.mono_right (hS'.trans_le inf_le_left)), ?_, fun W hW => ?_⟩
      · rw [Finset.sup_insert, hS', id, ← sup_inf_assoc_of_le _ hUV, hs, inf_eq_right.2 hle]
      · rcases Finset.mem_insert.1 hW with rfl | hW
        · refine ⟨hU, hU0, fun W' hW' hP => or_iff_not_imp_left.2 fun h0 => ?_⟩
          exact hW'.eq_of_not_lt (hmin _ ⟨hP, h0, hW'.trans hUV⟩)
        · exact hirr W hW
  · rintro ⟨S, -, rfl, hS⟩ W hW hPW
    obtain ⟨W', ⟨hW', hle, hd⟩, hmax⟩ := WellFounded.has_min (wellFounded_gt (α := Submodule K E))
      {W' | P W' ∧ W' ≤ S.sup id ∧ Disjoint W W'} ⟨⊥, h0, bot_le, disjoint_bot_right⟩
    refine ⟨W', hW', hd, (sup_le hW hle).antisymm (Finset.sup_le fun U hU => ?_)⟩
    obtain ⟨hPU, hU0, hirr⟩ := hS U hU
    rcases hirr _ inf_le_left (hinf hPU (hsup hPW hW')) with h | h
    · have h' : ¬ W' < W' ⊔ U := hmax _ ⟨hsup hW' hPU, sup_le hle (Finset.le_sup (f := id) hU),
        hd.disjoint_sup_right_of_disjoint_sup_left (disjoint_iff.2 h).symm⟩
      exact (le_sup_right.trans_eq (le_sup_left.eq_of_not_lt h').symm).trans le_sup_right
    · exact inf_eq_left.1 h

variable {Γ : Type*} [Group Γ] {m : ℕ}

/-- **Reductive homomorphisms.**  A homomorphism to `PGL_m(ℝ)` is reductive if and only if
`sl_m(ℝ)` is a direct sum of irreducible representations of `Γ`. -/
theorem isAdReductive_iff_exists_supIndep (ρ : Γ →* RealPGL m) :
    IsAdReductive ρ ↔ ∃ S : Finset (Submodule ℝ (Matrix (Fin m) (Fin m) ℝ)), S.SupIndep id ∧
      S.sup id = traceZero m ∧ ∀ U ∈ S, IsAdStable ρ U ∧ U ≠ ⊥ ∧
        ∀ W ≤ U, IsAdStable ρ W → W = ⊥ ∨ W = U := by
  refine exists_complement_iff_exists_supIndep ?_ (fun hU hV γ A hA X hX =>
    ⟨hU γ A hA X hX.1, hV γ A hA X hX.2⟩) (fun {U V} hU hV γ A hA X hX => ?_) fun γ A _ X hX => ?_
  · rintro γ A - X (rfl : X = 0)
    simp
  · obtain ⟨Y, hY, Z, hZ, rfl⟩ := Submodule.mem_sup.1 hX
    rw [Matrix.mul_add, Matrix.add_mul]
    exact Submodule.add_mem_sup (hU γ A hA Y hY) (hV γ A hA Z hZ)
  · have hX' : X.trace = 0 := hX
    show ((A : Matrix (Fin m) (Fin m) ℝ) * X * (A⁻¹ : GL (Fin m) ℝ)).trace = 0
    rw [Matrix.trace_mul_cycle, Units.inv_mul, Matrix.one_mul, hX']

end FockGoncharov
