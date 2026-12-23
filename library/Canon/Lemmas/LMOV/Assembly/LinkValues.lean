/-
The values of the word of a link: their denominators and their signs.
-/
import Canon.Lemmas.LMOV.Assembly.ColouredUnique
import Canon.Lemmas.LMOV.Assembly.CopiesBounds
import Canon.Lemmas.LMOV.Assembly.Invariance
import Canon.Lemmas.LMOV.Assembly.Stretch
import Canon.Lemmas.LMOV.Assembly.Symmetry
import Canon.Lemmas.LMOV.Assembly.TwistedDecoration
import Canon.Lemmas.LMOV.Configuration.Kink
import Canon.Lemmas.SymmetricFunction.PowerSumDual

/-!
# The coloured invariants of a link as values of one word

The family of values of a word of self-writhe zero at the idempotents of the shapes has its values
in `intDenomRing`, and its coefficient at a monomial of total size `E` with `l` parts has the sign
`(-1) ^ E` under `q ↦ -q` and `(-1) ^ (E - l)` under `q ↦ -q⁻¹`, since it is the value of parallel
copies with decorations at long cycles.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `LMOV.Assembly.exists_word_isShapeValue`: the word of a link.
* `LMOV.Assembly.cycleDeco`: a decoration at the long cycle.
* `LMOV.Assembly.mem_intDenomRing_of_isShapeValue`, `LMOV.Assembly.map_partitionFunction_of_neg`,
  `LMOV.Assembly.map_partitionFunction_of_neg_inv`: the properties.
-/

noncomputable section

namespace LMOV.Assembly

open Finset Homfly Cumulant Congruence SymmetricFunction HeckeAlgebraB HeckeAlgebraB.ContentRep
  YoungDiagram LMOV.Configuration LMOV.Cable
open scoped Manifold

variable {k : ℕ}

/-- The coloured invariants of a link are the values of one word of self-writhe zero. -/
theorem exists_word_isShapeValue {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
    {W : (Fin k → YoungDiagram) → AQField} (hW : IsColouredHomfly L W) :
    ∃ B : Bundled, B.IsValid ∧ B.classes = range k ∧
      (∀ c < k, classWrithe c c B.word B.lab = 0) ∧
      IsShapeValue B admissible_q_sq (circleValue AQField.a⁻¹ AQField.q)
        (heckeParam AQField.a⁻¹ AQField.q) W := by
  obtain ⟨m, word, lab, hvalid, hlt, hsurj, hwr, hW'⟩ := exists_isColouredHomfly_colouredValue L
  refine ⟨colouredBundled m word lab (fun _ : Fin k => (⊥ : YoungDiagram)), hvalid _, ?_, hwr,
    fun A N hN => ?_⟩
  · ext c
    simp only [Bundled.classes, mem_image, Finset.mem_range]
    exact ⟨fun ⟨p, hp, e⟩ => e ▸ hlt p hp, fun hc => hsurj c hc⟩
  · rw [isColouredHomfly_eq hW hW']
    exact (Bundled.value_eq_value_of_le _ _ (hvalid A).isWordOn hN _ le_rfl _).symm

/-- The decoration with the block traces of the long cycle. -/
def cycleDeco {K : Type} [Field K] [CharZero K] {u : Kˣ} (ht : Admissible (u ^ 2)) (n : ℕ) :
    Hk u n :=
  ∑ ν ∈ diagramsOfSize n, (cycleCharacter n ν : K) • shapeIdem ht n ν

/-- The block traces of the decoration. -/
theorem blockTrace_cycleDeco [DecidableEq YoungDiagram] {K : Type} [Field K] [CharZero K] {u : Kˣ}
    (ht : Admissible (u ^ 2)) (n : ℕ) {ν : YoungDiagram} (hν : ν.card = n) :
    Matrix.blockTrace (seminormalRep ht n (cycleDeco ht n)) Std.shape ν =
      (cycleCharacter n ν : K) := by
  rw [cycleDeco, ← sum_coe_sort (diagramsOfSize n)]
  exact blockTrace_components_powerSum (RingHom.id K) u ht (fun _ => n) 0 hν

/-- The image of the decoration under a homomorphism of fields. -/
theorem mapHk_cycleDeco {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] (σ : K →+* L)
    {u : Kˣ} (ht : Admissible (u ^ 2)) (ht' : Admissible (Units.map (σ : K →* L) u ^ 2)) (n : ℕ) :
    mapHk σ u n (cycleDeco ht n) = cycleDeco ht' n := by
  rw [cycleDeco, cycleDeco, map_sum]
  refine sum_congr rfl fun ν _ => ?_
  rw [mapHk_smul, Cable.mapHk_shapeIdem σ u ht ht', map_ratCast]

variable {B : Bundled} {W : (Fin k → YoungDiagram) → AQField}

/-- **The values have cyclotomic denominators and integral numerators.** -/
theorem mem_intDenomRing_of_isShapeValue
    (hW : IsShapeValue B admissible_q_sq (circleValue AQField.a⁻¹ AQField.q)
      (heckeParam AQField.a⁻¹ AQField.q) W) (A : Fin k → YoungDiagram) :
    W A ∈ intDenomRing := by
  rw [hW A _ le_rfl]
  refine value_mem _ ?_ ?_ _ rfl _ fun c => shapeIdem_mem_integralHk _ _ _
  · simpa [circleValue, skeinZ] using circle_mem
  · simpa [circleValue, heckeParam, skeinZ] using param_mul_circle_mem

/-- The values of the characters are integers. -/
theorem exists_intCast_symmetricCharacter (A : YoungDiagram) (μ : ℕ →₀ ℕ) :
    ∃ z : ℤ, symmetricCharacter A μ = (z : ℚ) := by
  classical
  rw [← schurBasis_repr_prod_powerSum μ A]
  set x : MvPolynomial ℕ ℤ := μ.prod fun j e => powerSum ℤ (j + 1) ^ e
  refine ⟨(schurBasis ℤ).repr x A, ?_⟩
  have h : (μ.prod fun j e => powerSum ℚ (j + 1) ^ e) =
      MvPolynomial.map (Int.castRingHom ℚ) x := by
    rw [map_finsuppProd]
    simp only [map_pow, map_powerSum_intCast]
  rw [h]
  conv_lhs => rw [← (schurBasis ℤ).linearCombination_repr x]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_sum, Finsupp.finsetSum_apply,
    sum_congr rfl fun ν _ => show _ =
      (if ν = A then (((schurBasis ℤ).repr x ν : ℤ) : ℚ) else 0) by
      rw [map_zsmul, schurBasis_apply, map_schur_intCast, ← schurBasis_apply, map_zsmul,
        Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply, zsmul_eq_mul,
        mul_ite, mul_one, mul_zero],
    sum_ite_eq']
  split_ifs with hA
  · rfl
  · rw [Finsupp.notMem_support_iff.1 hA, Int.cast_zero]

/-- The moments of `W` are integral combinations of its values. -/
theorem symmetryFactor_mul_partitionFunction_mem (hW : ∀ A, W A ∈ intDenomRing)
    (n : Fin k × ℕ →₀ ℕ) :
    symmetryFactor partSize n * partitionFunction W n ∈ intDenomRing := by
  rw [symmetryFactor_mul_partitionFunction_eq_sum]
  refine sum_mem fun A _ => mul_mem (prod_mem fun i _ => ?_) (hW A)
  obtain ⟨z, hz⟩ := exists_intCast_symmetricCharacter (A i) (n.curry i)
  rw [hz, Rat.cast_intCast]
  exact intCast_mem intDenomRing z

/-- A weighted number of parts of a labelled set. -/
theorem sum_exponentOf {ι : Type*} (w : Fin k × ℕ → ℕ) (g : ι → Fin k × ℕ) (S : Finset ι) :
    ((exponentOf g S).sum fun p e => e * w p) = ∑ x ∈ S, w (g x) := by
  classical
  rw [exponentOf, ← Finsupp.sum_finsetSum_index (by simp) (by simp [add_mul])]
  simp

/-- An endomorphism that multiplies values by signs multiplies the moments by them. -/
theorem map_partitionFunction_of_value (hk : 0 < k) (hB : B.IsValid) (hcl : B.classes = range k)
    (hwr : ∀ c < k, classWrithe c c B.word B.lab = 0)
    (hW : IsShapeValue B admissible_q_sq (circleValue AQField.a⁻¹ AQField.q)
      (heckeParam AQField.a⁻¹ AQField.q) W) (σ : AQField →+* AQField) (w : ℕ → ℕ)
    (hσ : ∀ (Q : Bundled), Q.IsValid → (∀ c ∈ Q.classes, classWrithe c c Q.word Q.lab = 0) →
      σ (Q.value AQField.q (circleValue AQField.a⁻¹ AQField.q)
          (heckeParam AQField.a⁻¹ AQField.q) (Q.strands Q.classes)
          (fun c => cycleDeco admissible_q_sq (Q.size c)) Q.classes) =
        (-1) ^ (∑ c ∈ Q.classes, w (Q.size c)) *
          Q.value AQField.q (circleValue AQField.a⁻¹ AQField.q) (heckeParam AQField.a⁻¹ AQField.q)
            (Q.strands Q.classes) (fun c => cycleDeco admissible_q_sq (Q.size c)) Q.classes)
    (n : Fin k × ℕ →₀ ℕ) :
    σ (partitionFunction W n) =
      (-1) ^ (n.sum fun p e => e * w (p.2 + 1)) * partitionFunction W n := by
  classical
  obtain ⟨l, comp, b, hb, rfl⟩ := exists_comp_eq hk n
  set Q := partCopies comp B l b
  have hcls : Q.classes = (range l).image (copyClass comp) := classes_partCopies comp hcl b
  have h := hσ Q hB.copies fun d hd => by
    rw [hcls, mem_image] at hd
    obtain ⟨x, hx, rfl⟩ := hd
    have hrank : Nat.count (fun i => (comp i : ℕ) = comp x) x < copyCount comp l (comp x) :=
      Nat.count_strict_mono rfl (mem_range.1 hx)
    rw [copyClass, Bundled.classWrithe_copies hB hrank hrank, if_neg (fun h => h.2 rfl), one_mul,
      hwr _ (comp x).2]
  have hv := value_partCopies comp hB hcl hW (fun x _ => hb x) le_rfl
    (fun d => cycleDeco admissible_q_sq (Q.size d)) (fun d _ ν hν => blockTrace_cycleDeco _ _ hν)
    (T := range l) Subset.rfl
  rw [← hcls] at hv
  rw [hv, hcls, sum_image fun x _ y _ e => copyClass_injective comp e,
    sum_congr rfl fun x hx => congrArg w (size_partCopies comp B b (mem_range.1 hx)),
    labelledMoment, map_mul, symmetryFactor_eq_natCast, map_natCast, ← symmetryFactor_eq_natCast,
    mul_left_comm] at h
  rw [sum_exponentOf (fun p => w (p.2 + 1)), sum_congr rfl fun x _ => show _ = w (b x) by
    simp [partOf, Nat.sub_add_cancel (hb x)]]
  exact mul_left_cancel₀ (symmetryFactor_partSize_ne_zero _) h

/-- **The signs under `q ↦ -q`.** -/
theorem map_partitionFunction_of_neg (hk : 0 < k) (hB : B.IsValid) (hcl : B.classes = range k)
    (hwr : ∀ c < k, classWrithe c c B.word B.lab = 0)
    (hW : IsShapeValue B admissible_q_sq (circleValue AQField.a⁻¹ AQField.q)
      (heckeParam AQField.a⁻¹ AQField.q) W) {τ : AQField →+* AQField}
    (ha : τ (AQField.a : AQField) = AQField.a)
    (hq : τ (AQField.q : AQField) = -(AQField.q : AQField)) (n : Fin k × ℕ →₀ ℕ) :
    τ (partitionFunction W n) =
      (-1) ^ (n.sum fun p e => e * (p.2 + 1)) * partitionFunction W n := by
  classical
  refine map_partitionFunction_of_value hk hB hcl hwr hW τ id (fun Q hQ hQw => ?_) n
  have h := map_value_of_neg ha hq admissible_q_sq (v := ((AQField.a⁻¹ : AQFieldˣ) : AQField))
    (by rw [Units.val_inv_eq_inv_val, map_inv₀, ha]) hQ le_rfl subset_rfl hQw
    (fun c _ ν hν => blockTrace_cycleDeco _ _ hν)
  simpa [circleValue, heckeParam, skeinZ] using h

/-- **The signs under `q ↦ -q⁻¹`.** -/
theorem map_partitionFunction_of_neg_inv (hk : 0 < k) (hB : B.IsValid) (hcl : B.classes = range k)
    (hwr : ∀ c < k, classWrithe c c B.word B.lab = 0)
    (hW : IsShapeValue B admissible_q_sq (circleValue AQField.a⁻¹ AQField.q)
      (heckeParam AQField.a⁻¹ AQField.q) W) {σ : AQField →+* AQField}
    (ha : σ (AQField.a : AQField) = AQField.a)
    (hq : σ (AQField.q : AQField) = -((AQField.q⁻¹ : AQFieldˣ) : AQField))
    (n : Fin k × ℕ →₀ ℕ) :
    σ (partitionFunction W n) = (-1) ^ (n.sum fun p e => e * p.2) * partitionFunction W n := by
  classical
  have h := map_partitionFunction_of_value hk hB hcl hwr hW σ (fun b => b - 1)
    (fun Q hQ hQw => ?_) n
  · simpa using h
  have h := map_value_of_neg_inv ha hq admissible_q_sq
    (v := ((AQField.a⁻¹ : AQFieldˣ) : AQField))
    (by rw [Units.val_inv_eq_inv_val, map_inv₀, ha]) hQ le_rfl subset_rfl hQw
    (fun c _ ν hν => blockTrace_cycleDeco _ _ hν)
  simpa [circleValue, heckeParam, skeinZ] using h

end LMOV.Assembly
