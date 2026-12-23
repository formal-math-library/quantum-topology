/-
The trace on the powers of the generator of a Kauffman quotient is nondegenerate.
-/
import Canon.Lemmas.FurtherTheory.AssociatedFusion.QuotientTower
import Canon.Lemmas.FurtherTheory.AssociatedFusion.TraceComm

/-!
# The trace of a Kauffman quotient

Let an object `V` make a linear braided category a quotient of the Kauffman skein category by its
negligible morphisms. Neither semisimplicity nor an abelian structure is assumed.

* `FurtherNotions.KauffmanQuotient.exists_trace_comp_ne_zero`: a nonzero morphism out of a power of `V`
  has a composite back to this power with nonzero trace.
* `FurtherNotions.KauffmanQuotient.exists_nondegenerateTower`: the endomorphisms of the powers of `V`
  form a nondegenerate power tower, reached by its generators.
-/

namespace FurtherNotions.KauffmanQuotient

open CategoryTheory KazhdanWenzl MonoidalCategory TubaWenzl FurtherTheory.AssociatedFusion

universe w v u

variable {k : Type w} [Field k] {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D] [BraidedCategory D]

/-- If a nonzero morphism out of the unit object has a nonzero composite back to it, then a
nonzero morphism out of a power of a self-dual object has a composite back to this power with
nonzero trace. -/
theorem exists_trace_comp_ne_zero {X : D} [ExactPairing X X] {a b μ δ : k}
    (h : SelfDual.CrossingData X a b μ δ) (hδ : δ ≠ 0) {γ : kˣ} (hγ : (γ : k) ^ 2 = -(a * b))
    (hnd : ∀ {Y : D} (f : 𝟙_ D ⟶ Y), f ≠ 0 → ∃ g : Y ⟶ 𝟙_ D, f ≫ g ≠ 0) :
    ∀ (n : ℕ) {Z : D} (f : lpow X n ⟶ Z), f ≠ 0 →
      ∃ g : Z ⟶ lpow X n, (h.tower hδ hγ).trace n (f ≫ g) ≠ 0
  | 0, _, f, hf => hnd f hf
  | n + 1, Z, f, hf => by
    obtain ⟨g, hg⟩ := exists_trace_comp_ne_zero h hδ hγ hnd n _
      (tensorRightHomEquiv_ne_zero (Y' := X) hf)
    refine ⟨tensorRightHomEquiv Z X X (lpow X n) g, ?_⟩
    change (h.tower hδ hγ).trace n ((γ : k) ^ 2 •
      partialTrace k (η_ X X) (ε_ X X) (lpow X n) (f ≫ tensorRightHomEquiv Z X X (lpow X n) g)) ≠ 0
    rw [partialTrace_comp_eq, Equiv.symm_apply_apply, map_smul]
    exact smul_ne_zero (pow_ne_zero 2 γ.ne_zero) hg

variable {V : D} {q r d : k}

/-- **The tower of a quotient.** Its parameters are those of the quotient times a sign `γ`, its
generators reach every level, and its trace is nondegenerate, also between different powers. -/
theorem exists_nondegenerateTower (h : IsKauffmanQuotient k V (q - q⁻¹) r d) (hq : q ≠ 0)
    (hd : d ≠ 0) {γ : k} (hγ : γ ^ 2 = 1) :
    ∃ (P : Param k) (p : ExactPairing V V) (T : Tower P fun n => End (lpow V n)),
      (P.q : k) = γ * q ∧ (P.r : k) = γ * r ∧ P.d = d ∧ T.IsPowerTower p γ ∧
      (∀ n m, Submodule.span k {f | IsTangleValue p n m f} = ⊤) ∧
      (∀ n, Function.Surjective (T.genHom n)) ∧ T.IsNondegenerate ∧
      ∀ (n : ℕ) {Z : D} (f : lpow V n ⟶ Z), f ≠ 0 →
        ∃ g : Z ⟶ lpow V n, T.trace n (f ≫ g) ≠ 0 := by
  obtain ⟨p, hsk, hk1, hk2, hloop, hspan⟩ := h.exists_pairing_span
  let := p
  have cd : SelfDual.CrossingData (k := k) V q (-q⁻¹) r⁻¹ d :=
    crossingData_of_skein p hq h.kink_ne_zero h.loop_relation hsk hk1 hk2 hloop
  have hγ0 : γ ≠ 0 := fun h0 => by simp [h0] at hγ
  have hγi : γ⁻¹ = γ := inv_eq_of_mul_eq_one_right (by rw [← sq, hγ])
  obtain ⟨γ, rfl⟩ : ∃ u : kˣ, (u : k) = γ := ⟨Units.mk0 γ hγ0, rfl⟩
  have hsq : (γ : k) ^ 2 = -(q * -q⁻¹) := by
    rw [mul_neg, neg_neg, mul_inv_cancel₀ hq, hγ]
  have hT := cd.isPowerTower_tower hd hsq
  have hgen := genHom_surjective_of_span hT γ.ne_zero fun n => hspan n n
  have hnd := fun n {Z : D} (f : lpow V n ⟶ Z) hf =>
    exists_trace_comp_ne_zero cd hd hsq h.nondegenerate n f hf
  have hbot : Function.Bijective (algebraMap k (End (lpow V 0))) := by
    have h1 : Module.finrank k (End (𝟙_ D)) = 1 := h.finrank_unit
    have : Nontrivial (End (𝟙_ D)) := Module.nontrivial_of_finrank_eq_succ h1
    refine ⟨(algebraMap k (End (𝟙_ D))).injective, fun x => ?_⟩
    obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' (1 : End (𝟙_ D)) one_ne_zero).1 h1 x
    exact ⟨a, by rw [Algebra.algebraMap_eq_smul_one]; exact ha⟩
  have hcomm := trace_comm (cd.tower hd hsq) ((cd.tower hd hsq).isGenerated_of_surjective hgen)
    fun a b => by
      obtain ⟨a, rfl⟩ := hbot.2 a
      exact Algebra.commutes a b
  refine ⟨cd.param hd hsq, p, cd.tower hd hsq, ?_, ?_, ?_, hT, hspan, hgen,
    ⟨hbot, hcomm, fun n a ha => ?_⟩, hnd⟩
  · simp [SelfDual.CrossingData.param, hγi, mul_comm]
  · simp [SelfDual.CrossingData.param, SelfDual.CrossingData.coe_rParam]
  · simp [SelfDual.CrossingData.param, hγ]
  · by_contra hne
    obtain ⟨g, hg⟩ := hnd n a hne
    exact hg ((hcomm n g a).trans (ha g))

end FurtherNotions.KauffmanQuotient
