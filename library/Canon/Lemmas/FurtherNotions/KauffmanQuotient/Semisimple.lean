/-
Kauffman quotients at the parameters of the classical groups are semisimple.
-/
import Canon.Lemmas.FurtherTheory.AssociatedFusionRanks
import Canon.Lemmas.KazhdanWenzl.BCD.Completion.Regular
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.QuotientExistence
import Canon.Lemmas.FurtherNotions.KauffmanQuotient.Nondegenerate

/-!
# Semisimplicity of the Kauffman quotients

The quotient of the completed Kauffman skein category by its negligible morphisms is semisimple
when its parameters are those of an orthogonal or a symplectic group at a root of unity. Nothing
is assumed but that an object makes a linear braided category this quotient.

* `FurtherNotions.KauffmanQuotient.exists_mul_mul_eq`: two nondegenerate towers with the same
  parameters, reached by their generators, are regular together.
* `FurtherNotions.KauffmanQuotient.isTensor_isSemisimple_of_hasPowerCategory`: a quotient is semisimple
  as soon as there is a semisimple category with a nondegenerate tower at its parameters.
* `FurtherNotions.KauffmanQuotient.isTensor_isSemisimple`: it is semisimple at the parameters of a
  group.
-/

namespace FurtherNotions.KauffmanQuotient

open CategoryTheory CategoryTheory.Limits KazhdanWenzl MonoidalCategory TensorCat TubaWenzl
open FurtherTheory.AssociatedFusion

universe w v u v₁ u₁

/-- Two nondegenerate towers with the same parameters, reached by their generators, have the same
regular elements: if every element of a level of the one has a quasi-inverse, so has every element
of this level of the other. -/
theorem exists_mul_mul_eq {k : Type w} [Field k] {P : Param k} {A : ℕ → Type v} [∀ n, Ring (A n)]
    [∀ n, Algebra k (A n)] {A' : ℕ → Type u} [∀ n, Ring (A' n)] [∀ n, Algebra k (A' n)]
    (T : Tower P A) (T' : Tower P A') (hT : T.IsNondegenerate) (hT' : T'.IsNondegenerate)
    (hs : ∀ n, Function.Surjective (T.genHom n)) (hs' : ∀ n, Function.Surjective (T'.genHom n))
    {n : ℕ} (hreg : ∀ a : A' n, ∃ b, a * b * a = a) (a : A n) : ∃ b, a * b * a = a := by
  have key : ∀ x, T'.genHom n x = 0 → T.genHom n x = 0 := fun x hx => by
    refine hT.2.2 n _ fun b => ?_
    obtain ⟨y, rfl⟩ := hs n b
    obtain ⟨c, hc, hc'⟩ := T.exists_trace_genHom T' n (x * y)
    rw [map_mul (T'.genHom n), hx, zero_mul, map_zero, eq_comm,
      map_eq_zero_iff _ hT'.1.injective] at hc'
    rw [← map_mul, hc, hc', map_zero]
  obtain ⟨x, rfl⟩ := hs n a
  obtain ⟨b, hb⟩ := hreg (T'.genHom n x)
  obtain ⟨y, rfl⟩ := hs' n b
  refine ⟨T.genHom n y, ?_⟩
  rw [← sub_eq_zero, ← map_mul, ← map_mul, ← map_sub]
  exact key _ (by rw [map_sub, map_mul, map_mul, hb, sub_self])

/-- The spaces of morphisms of a linear category are finite dimensional when those between the
members of a generating family are. -/
theorem finite_hom_of_generatesSummands {k : Type w} [Field k] {E : Type u} [Category.{v} E]
    [Preadditive E] [Linear k E] {J : Type u₁} {G : J → E} (hG : GeneratesSummands G)
    (hfin : ∀ i j, Module.Finite k (G i ⟶ G j)) (Y Z : E) : Module.Finite k (Y ⟶ Z) := by
  obtain ⟨n, j, p, s, hps⟩ := hG Y
  obtain ⟨m, j', p', s', hps'⟩ := hG Z
  refine Module.Finite.of_surjective (∑ a : Fin n, ∑ b : Fin m,
    ((Linear.leftComp k Z (p a)).comp (Linear.rightComp k (G (j a)) (s' b))).comp
      ((LinearMap.proj b).comp (LinearMap.proj (R := k)
        (φ := fun a => ∀ b, G (j a) ⟶ G (j' b)) a))) fun f => ⟨fun a b => s a ≫ f ≫ p' b, ?_⟩
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    Linear.leftComp_apply, Linear.rightComp_apply, Category.assoc]
  simp only [← Preadditive.comp_sum, hps', Category.comp_id]
  simp only [← Category.assoc, ← Preadditive.sum_comp, hps, Category.id_comp]

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear ℂ D] [BraidedCategory D] {V : D} {q r d : ℂ}

/-- A quotient is a semisimple tensor category as soon as some semisimple tensor category has a
nondegenerate tower at its parameters, up to a common sign. -/
theorem isTensor_isSemisimple_of_hasPowerCategory (h : IsKauffmanQuotient ℂ V (q - q⁻¹) r d)
    (hq : q ≠ 0) (hd : d ≠ 0) {γ : ℂ} (hγ : γ ^ 2 = 1) {P : Param ℂ} (hPq : (P.q : ℂ) = γ * q)
    (hPr : (P.r : ℂ) = γ * r) (hPd : P.d = d) (hP : HasPowerCategory.{v₁, u₁} P) :
    IsTensor ℂ D ∧ IsSemisimple D := by
  obtain ⟨P', p, T, hq', hr', hd', hT, hspan, hs, hnd, hne⟩ := exists_nondegenerateTower h hq hd hγ
  obtain rfl : P' = P := Param.eq_of_values (Units.ext (hq'.trans hPq.symm))
    (Units.ext (hr'.trans hPr.symm)) (hd'.trans hPd.symm)
  obtain ⟨C, _, _, _, _, _, X, p₀, T₀, hC, hC', -, hnd₀, hs₀, -, -⟩ := hP
  have hγ0 : γ ≠ 0 := fun h0 => by simp [h0] at hγ
  have := h.hasFiniteBiproducts
  have := h.isIdempotentComplete
  have : HasBinaryBiproducts D := hasBinaryBiproducts_of_finite_biproducts _
  have hG : GeneratesSummands fun n : ℕ => lpow V n := fun Z => by
    obtain ⟨l, e, ι, π, hZ⟩ := h.exists_retract Z
    exact ⟨l, e, fun i => ι i ≫ (KazhdanWenzl.lpowTensorPowIso V (e i)).inv,
      fun i => (KazhdanWenzl.lpowTensorPowIso V (e i)).hom ≫ π i, by simpa using hZ⟩
  have hfin := finite_hom_of_generatesSummands hG (finite_hom_of_span hT hγ0 hspan)
  have hreg : ∀ (n : ℕ) (a : lpow V n ⟶ lpow V n), ∃ b, a ≫ b ≫ a = a := fun n a => by
    obtain ⟨m, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := IsSemisimple.isSemisimpleObject (lpow X n)
    have := isSemisimpleRing_end_of_bicone b hb hS
    obtain ⟨c, hc⟩ := exists_mul_mul_eq T T₀ hnd hnd₀ hs hs₀ (fun f : End (lpow X n) => by
      obtain ⟨g, hg⟩ := exists_mul_mul_eq_of_isSemisimpleRing (R := End b.pt)
        (e.inv ≫ (f : lpow X n ⟶ lpow X n) ≫ e.hom)
      refine ⟨e.hom ≫ (g : b.pt ⟶ b.pt) ≫ e.inv, ?_⟩
      simpa [End.mul_def] using congrArg (fun t : b.pt ⟶ b.pt => e.hom ≫ t ≫ e.inv) hg) a
    exact ⟨c, by simpa [End.mul_def] using hc⟩
  have hreg' := fun {Y Z : D} (f : Y ⟶ Z) => hG.exists_comp_comp_eq ℂ hfin hreg
    (fun {i j} f hf => (hne i f hf).imp fun g hg h0 => hg (by rw [h0, map_zero])) f
  have hss : IsSemisimple D := SemisimpleAbelian.isSemisimple_of_regular ℂ hreg' fun Z => hfin Z Z
  have hlf : IsLocallyFinite ℂ D := SemisimpleAbelian.isLocallyFinite_of_regular ℂ hreg' hfin
  obtain ⟨a, rfl⟩ := hlf.abelian
  exact ⟨isTensor_of_quotient h hq hd, hss⟩

/-- **The quotients at the parameters of the classical groups are semisimple.** Let `q ^ 2 ≠ 1` be a
root of unity, and let `r` be the kink value of `O(N)` or of `Sp(N)` at `q`, with nonzero loop
value. The completed Kauffman category divided by the negligible morphisms is a semisimple tensor
category. -/
theorem isTensor_isSemisimple {symplectic : Bool} {N l : ℕ} (hN : 1 ≤ N) (hq2 : q ^ 2 ≠ 1)
    (hl : IsPrimitiveRoot (q ^ 2) l) (hl0 : 0 < l)
    (hr : if symplectic then r = -q ^ (2 * N + 1)
      else r = q ^ (N - 1) ∨ Odd N ∧ r = -q ^ (N - 1))
    (hd : 1 + (r - r⁻¹) / (q - q⁻¹) ≠ 0)
    (h : IsKauffmanQuotient ℂ V (q - q⁻¹) r (1 + (r - r⁻¹) / (q - q⁻¹))) :
    IsTensor ℂ D ∧ IsSemisimple D := by
  have hq : q ≠ 0 := fun h0 => by
    have := hl.ne_zero hl0.ne'
    simp [h0] at this
  obtain ⟨γ, hγ, hγr⟩ : ∃ γ : ℂ, γ ^ 2 = 1 ∧ familyValue (!symplectic) N (γ * q) = γ * r := by
    cases symplectic
    · rcases hr with rfl | ⟨⟨j, rfl⟩, rfl⟩
      · exact ⟨1, one_pow 2, by simp [familyValue]⟩
      · exact ⟨-1, by norm_num, by simp [familyValue]⟩
    · exact ⟨1, one_pow 2, by simp only [if_true] at hr; simp [familyValue, hr]⟩
  have hγ0 : γ ≠ 0 := fun h0 => by simp [h0] at hγ
  have hγi : γ⁻¹ = γ := inv_eq_of_mul_eq_one_right (by rw [← sq, hγ])
  have hdγ : 1 + (γ * r - (γ * r)⁻¹) / (γ * q - (γ * q)⁻¹) = 1 + (r - r⁻¹) / (q - q⁻¹) := by
    rw [mul_inv, mul_inv, hγi, ← mul_sub, ← mul_sub, mul_div_mul_left _ _ hγ0]
  obtain ⟨P, hPq, hPr, hη, hP⟩ := exists_familyParam.{0, 0} (o := !symplectic) (N := N)
    (q := γ * q) (by rwa [mul_pow, hγ, one_mul])
    (lt_of_le_of_ne hl0 fun e => hq2 (by simpa [← e] using hl.pow_eq_one)) hN
    (by rwa [hγr, hdγ])
  have hPd : P.d = 1 + ((P.r : ℂ) - (P.r : ℂ)⁻¹) / ((P.q : ℂ) - (P.q : ℂ)⁻¹) := by
    rw [P.skein, mul_div_cancel_left₀ _ (show (P.q : ℂ) - (P.q : ℂ)⁻¹ ≠ 0 from hη), add_sub_cancel]
  exact isTensor_isSemisimple_of_hasPowerCategory h hq hd hγ hPq (hPr.trans hγr)
    (by rw [hPd, hPq, hPr, hγr, hdγ]) hP

/-- **The quotients at the parameters of the classical groups have finitely many simple objects**,
apart from `O(2)`, whose kink values are `q` and `-q⁻¹`. -/
theorem finite_simpleClasses {D : Type u} [Category.{v} D] [Abelian D] [Linear ℂ D]
    [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear ℂ D] [BraidedCategory D]
    [IsSemisimple D] {V : D} {symplectic : Bool} {N l : ℕ} (hN : 1 ≤ N)
    (hl : IsPrimitiveRoot (q ^ 2) l)
    (hG : if symplectic then 2 * N + 1 < l ∧ r = -q ^ (2 * N + 1)
      else N ≤ l ∧ (r = q ^ (N - 1) ∨ Odd N ∧ r = -q ^ (N - 1)))
    (hne : symplectic = false → N ≠ 1 → r ≠ q ∧ r ≠ -q⁻¹)
    (hd : 1 + (r - r⁻¹) / (q - q⁻¹) ≠ 0)
    (h : IsKauffmanQuotient ℂ V (q - q⁻¹) r (1 + (r - r⁻¹) / (q - q⁻¹))) :
    (GrothendieckRing.simpleClasses D).Finite := by
  have key : ∀ (a b : ℕ) (S : Set YoungDiagram), (∀ μ ∈ S, μ.colLen 0 ≤ a ∧ μ.rowLen 0 ≤ b) →
      S.Finite := fun a b S hS =>
    (YoungDiagram.finite_setOf_cells_subset (Finset.range a ×ˢ Finset.range b)).subset
      fun μ hμ => YoungDiagram.cells_subset_of_colLen_le_of_rowLen_le (hS μ hμ).1 (hS μ hμ).2
  cases symplectic
  · obtain ⟨M, S, hS, hV⟩ := exists_labels_orthogonal_of_ne hN hl hd hG.1 hG.2 (hne rfl) h
    refine hV.finite_simpleClasses ?_
    rcases hS with rfl | rfl
    · exact key N M _ fun μ hμ => hμ.elim
        (fun h => ⟨(Nat.le_add_right _ _).trans h.1, (Nat.le_add_right _ _).trans h.2⟩)
        fun h => ⟨h.1.trans_le (Nat.sub_le _ _), h.2.2.1.trans_le (Nat.sub_le _ _)⟩
    · exact key N M _ fun μ hμ => ⟨(Nat.le_add_right _ _).trans hμ.1, hμ.2⟩
  · obtain ⟨M, S, hS, hV⟩ := exists_labels_symplectic hN hl hd (Nat.lt_of_succ_lt hG.1) hG.2 h
    refine hV.finite_simpleClasses ?_
    rcases hS with rfl | rfl
    · exact key N M _ fun μ hμ => hμ
    · exact key M N _ fun μ hμ => ⟨(Nat.le_add_right _ _).trans hμ.1, hμ.2⟩

end FurtherNotions.KauffmanQuotient
