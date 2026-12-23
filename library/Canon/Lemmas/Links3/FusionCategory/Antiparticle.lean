import Canon.Lemmas.FSymbol.Dual
import Canon.Lemmas.FSymbol.Multiplicity
import Canon.Lemmas.FSymbol.Normalized
import Canon.Published3.FusionCategory.StandardBases

/-!
# Antiparticles in a system of F-symbols

By the duality axiom of a system of F-symbols the objects of its category have duals: the object of
an antiparticle is a dual object. Over a field each label has exactly one antiparticle, and it is
the only label whose product with the given one contains the vacuum.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Published3.FSymbolSystem

section Ring

variable {k : Type v} [CommRing k] {S : Type u} [Fintype S] [DecidableEq S] (T : FSymbolSystem k S)

/-- For two labels `a` and `b` whose products contain the vacuum, the entry of the inverse of the
matrix `F_b^{bab}` at the vacuum is the entry of the matrix `F_a^{aba}`. -/
theorem FInv_vacuum_vacuum {a b : S} (hab : T.N a b T.vacuum) (hba : T.N b a T.vacuum) :
    T.FInv b a b b T.vacuum T.vacuum = T.F a b a a T.vacuum T.vacuum := by
  obtain ⟨hs, hp, hi, hn, hl, hr⟩ := T.coherent
  have h := Finset.sum_congr (rfl : (Finset.univ : Finset S) = Finset.univ) fun l _ =>
    congrArg (· * T.FInv b a b b l T.vacuum) (T.pentagon a b a b T.vacuum T.vacuum a l b)
  simp only [Finset.sum_mul, mul_assoc] at h
  rw [Finset.sum_comm, Finset.sum_eq_single T.vacuum (fun l _ hne => by
    have h0 : T.F T.vacuum a b T.vacuum a l = 0 := hs.eq_zero fun h => hne ((hl _ _).1 h.2.2.2)
    rw [h0, zero_mul]) fun h => absurd (Finset.mem_univ _) h, hn.left_unit hp hs hi hl hab,
    hn.right_unit hp hs hi hr hab, one_mul, one_mul] at h
  rw [h, Finset.sum_eq_single T.vacuum (fun l _ hne => by
    rw [← Finset.mul_sum, ← Finset.mul_sum, T.F_mul_FInv, if_neg fun h => hne h.1, mul_zero,
      mul_zero]) fun h => absurd (Finset.mem_univ _) h, ← Finset.mul_sum, ← Finset.mul_sum,
    T.F_mul_FInv, if_pos ⟨rfl, hba, (hl b b).2 rfl⟩, mul_one, hn a b T.vacuum hab, mul_one]

/-- The object of an antiparticle is a dual object. -/
theorem nonempty_exactPairing {a b : S} (h : IsUnit (T.F a b a a T.vacuum T.vacuum)) :
    Nonempty (ExactPairing (T.standardBases.X a) (T.standardBases.X b)) := by
  obtain ⟨u, hu⟩ := h
  let R := T.standardBases.toRealization
  have hF : R.fSymbol = T.F := FusionMat.realization_fSymbol T.coherent
  refine ⟨R.exactPairing T.standardBases.isUnital a b ↑u⁻¹ (by rw [hF, ← hu, u.inv_mul]) ?_⟩
  cases subsingleton_or_nontrivial k
  · exact Subsingleton.elim _ _
  obtain ⟨hab, -, hba, -⟩ := T.F_support _ _ _ _ _ _ (hu ▸ u.ne_zero)
  have hG : R.fSymbolInv b a b b T.vacuum T.vacuum = T.FInv b a b b T.vacuum T.vacuum :=
    FSymbol.IsInverse.eq_of_isInverse (hF ▸ R.fSymbol_isInverse) T.coherent.2.2.1 hba
      ((T.vacuum_left b b).2 rfl) hab ((T.vacuum_right b b).2 rfl)
  rw [hG, T.FInv_vacuum_vacuum hab hba, ← hu, u.inv_mul]

/-- The object of every label has a dual object among these objects. -/
theorem exists_exactPairing (a : S) :
    ∃ b, Nonempty (ExactPairing (T.standardBases.X a) (T.standardBases.X b)) :=
  (T.exists_antiparticle a).imp fun _ => T.nonempty_exactPairing

end Ring

variable {k : Type v} [Field k] {S : Type u} [Fintype S] [DecidableEq S] (T : FSymbolSystem k S)

/-- Every label has exactly one antiparticle, and it is the only label whose product with the given
one contains the vacuum. The antiparticle of the antiparticle is the label. -/
theorem exists_dual : ∃ dual : S → S, (∀ a b, T.N a b T.vacuum ↔ b = dual a) ∧
    (∀ a, dual (dual a) = a) ∧ ∀ a, T.F a (dual a) a a T.vacuum T.vacuum ≠ 0 := by
  choose dual hd using T.exists_antiparticle
  have hN : ∀ a b, T.N a b T.vacuum ↔ b = dual a := by
    intro a b
    refine ⟨fun h => ?_, fun h => h ▸ (T.F_support _ _ _ _ _ _ (hd a).ne_zero).1⟩
    obtain ⟨p⟩ := T.nonempty_exactPairing (hd a)
    by_contra hne
    let R := T.standardBases.toRealization
    have h1 : ∀ f : R.X (dual a) ⊗ R.X T.vacuum ⟶ R.X b, f = 0 := fun f => by
      have h2 := R.hom_eq_zero (dual a) b (Ne.symm hne)
        ((ρ_ (R.X (dual a))).inv ≫ R.X (dual a) ◁ T.standardBases.unitIso.hom ≫ f)
      rwa [← cancel_epi ((ρ_ (R.X (dual a))).inv ≫ R.X (dual a) ◁ T.standardBases.unitIso.hom),
        Limits.comp_zero, Category.assoc]
    exact R.v_ne_zero h ((tensorLeftHomEquiv (R.X T.vacuum) (R.X a) (R.X (dual a))
      (R.X b)).symm.injective ((h1 _).trans (h1 _).symm))
  exact ⟨dual, hN, fun a => ((hN _ _).1 (T.F_support _ _ _ _ _ _ (hd a).ne_zero).2.2.1).symm,
    fun a => (hd a).ne_zero⟩

end Published3.FSymbolSystem
