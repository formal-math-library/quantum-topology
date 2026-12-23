import Canon.Lemmas.FurtherTheory.Webster.PolynomialPassing
import Canon.Lemmas.FurtherTheory.Webster.Sandwich

/-!
# The diagrams with a cap as operators on polynomials

For `𝔰𝔩₂` the operators of `FurtherTheory.Webster.capRow` satisfy the relations of Webster's
bimodule `K̃`, for a cap of any weight among any strands.

## Main definitions

* `FurtherTheory.Webster.capForm`: the diagrams with a cap as matrices of operators.
-/

universe v

namespace FurtherTheory.Webster

open FoamCat.Webster KLR MvPolynomial
open FloerLinks.Webster.InsertDescent
open scoped TensorProduct

variable {k : Type v} [Field k] (Q : Fin 1 → Fin 1 → MvPolynomial (Fin 2) k) {l : ℕ}
  {lamPlus : Fin (l + 2) → Fin 1 → ℕ} {j : Fin (l + 1)} {ν g : Multiset (Fin 1)}

attribute [local instance] cutFintype

section Form

variable (lamPlus j ν)

/-- The diagrams above a cap on polynomials, with dots on the strands that cross to the right. -/
noncomputable abbrev aboveRep : StendhalAlgebra Q (lamPlus ∘ gapSkip j) ν →ₐ[k]
    Matrix (Cut l ν) (Cut l ν) (PolOp k) :=
  cutRep Q (lamPlus ∘ gapSkip j) fun _ => False

variable (g) in
/-- The sum of all caps, with the longest crossing of the strands of the box. -/
noncomputable def capSum : Matrix (Cut l ν) (Cut (l + 2) (ν + g)) (PolOp k) :=
  ∑ᶠ x : CapPlace lamPlus j ν, capRow Q x (KLRAlgebra.longCross Q g)

variable (g) in
/-- The diagrams with a cap as matrices of operators on polynomials. -/
noncomputable def capForm : StendhalAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
    StendhalAlgebra Q lamPlus (ν + g) →ₗ[k] Matrix (Cut l ν) (Cut (l + 2) (ν + g)) (PolOp k) :=
  sandwich (aboveRep Q lamPlus j ν)
    ((AlgHom.op (belowRep Q lamPlus j)).comp (StendhalAlgebra.flipHom Q lamPlus))
    (capSum Q lamPlus j ν g)

/-- A diagram above all caps and one below them. -/
theorem capForm_tmul_flip (a : StendhalAlgebra Q (lamPlus ∘ gapSkip j) ν)
    (b : StendhalAlgebra Q lamPlus (ν + g)) :
    capForm Q lamPlus j ν g (a ⊗ₜ StendhalAlgebra.flip Q lamPlus b) =
      aboveRep Q lamPlus j ν a * capSum Q lamPlus j ν g * belowRep Q lamPlus j b := by
  refine (sandwich_tmul _ _ _ _ _).trans (congrArg (fun b => _ * belowRep Q lamPlus j b) ?_)
  exact StendhalAlgebra.flip_flip Q lamPlus b

/-- Relations that hold for the operators hold for all that they span. -/
theorem capForm_eq_zero_of_mem_span {S : Set (StendhalAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
    StendhalAlgebra Q lamPlus (ν + g))} (hS : ∀ t ∈ S, capForm Q lamPlus j ν g t = 0)
    {t : StendhalAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k] StendhalAlgebra Q lamPlus (ν + g)}
    (ht : t ∈ Ideal.span S) : capForm Q lamPlus j ν g t = 0 :=
  (Ideal.span_le.2 hS : Ideal.span S ≤ sandwichKernel _ _ _) ht

end Form

section Values

open KLR.CupCap QuantumGroup

/-- Between the arrangements at one place only the cap there is left. -/
theorem single_mul_capSum_mul_single (x : CapPlace lamPlus j ν) :
    Matrix.single x.triple.kappa x.triple.kappa (1 : PolOp k) * capSum Q lamPlus j ν g *
        Matrix.single (belowCut g x) (belowCut g x) (1 : PolOp k) =
      capRow Q x (KLRAlgebra.longCross Q g) := by
  classical
  have : Finite (CapPlace lamPlus j ν) := by unfold CapPlace; infer_instance
  have : Fintype (CapPlace lamPlus j ν) := Fintype.ofFinite _
  rw [capSum, finsum_eq_sum_of_fintype, Matrix.mul_sum, Matrix.sum_mul,
    Finset.sum_eq_single x (fun y _ hy => ?_) fun h => absurd (Finset.mem_univ x) h]
  · rw [capRow_apply, Matrix.single_mul_single_same, Matrix.single_mul_single_same, one_mul,
      mul_one]
  · rw [capRow_apply]
    by_cases h : x.triple.kappa = y.triple.kappa
    · have h1 : belowCut g y ≠ belowCut g x := fun e =>
        insertTriple_between_ne (triple_eq_of_kappa h).symm hy _ _ (triple_eq_of_kappa e)
      rw [Matrix.mul_assoc, Matrix.single_mul_single_of_ne _ _ _ _ h1, Matrix.mul_zero]
    · rw [Matrix.single_mul_single_of_ne _ _ _ _ h, Matrix.zero_mul]

/-- With one label there is one arrangement between the red ends. -/
theorem capIdem_eq (C : CartanDatum (Fin 1)) (w : List (Fin 1)) (x : CapPlace lamPlus j ν) :
    Stendhal.capIdem C Q w x = StendhalAlgebra.idem Q lamPlus
      (insertTriple x (boxTriple (capContent C w lamPlus j) lamPlus j)) := by
  let s₀ : {s : StendhalTriple (capPair lamPlus j) (capContent C w lamPlus j) //
      (s.kappa 0 : ℕ) = 0 ∧ (s.kappa 1 : ℕ) = Multiset.card (capContent C w lamPlus j)} :=
    ⟨boxTriple (capContent C w lamPlus j) lamPlus j, rfl, rfl⟩
  have h : ∀ s, s ≠ s₀ → StendhalAlgebra.idem Q lamPlus (insertTriple x s.1) = 0 := fun s hs =>
    absurd (Subtype.ext (eq_boxTriple s.2.1 s.2.2)) hs
  exact finsum_eq_single _ s₀ h

/-- The value of a diagram with a cap. -/
theorem capForm_capTensor (C : CartanDatum (Fin 1)) (w : List (Fin 1))
    (a : StendhalAlgebra Q (lamPlus ∘ gapSkip j) ν) (x : CapPlace lamPlus j ν)
    (z : StendhalAlgebra Q lamPlus (ν + capContent C w lamPlus j)) :
    capForm Q lamPlus j ν _ (Stendhal.capTensor C Q w a x z) =
      aboveRep Q lamPlus j ν a * capRow Q x (KLRAlgebra.longCross Q _) *
        belowRep Q lamPlus j z := by
  rw [Stendhal.capTensor, capForm_tmul_flip, map_mul, map_mul, capIdem_eq, cutRep_idem, cutRep_idem,
    ← single_mul_capSum_mul_single]
  simp only [← Matrix.mul_assoc]

end Values

section Outer

open KLR.CupCap QuantumGroup

variable (C : CartanDatum (Fin 1)) (w : List (Fin 1))

/-- A dot outside the cap passes its maximum. -/
theorem capForm_dot (x : CapPlace lamPlus j ν) (b : Fin (Multiset.card ν)) :
    capForm Q lamPlus j ν _
        (Stendhal.capTensor C Q w (StendhalAlgebra.dot Q _ b x.triple) x 1) =
      capForm Q lamPlus j ν _ (Stendhal.capTensor C Q w 1 x
        (Stendhal.dotAt Q lamPlus (outerPlace x (capContent C w lamPlus j) b) *
          Stendhal.capIdem C Q w x)) := by
  rw [capForm_capTensor, capForm_capTensor, map_one, map_one, Matrix.one_mul, Matrix.mul_one,
    cutRep_dot, capIdem_eq]
  have h := Stendhal.dotAt_mul_idem Q (lam := lamPlus)
    (s := insertTriple x (boxTriple (capContent C w lamPlus j) lamPlus j)) (outer x b)
  rw [show (outer x b : ℕ) = outerPlace x (capContent C w lamPlus j) b from rfl] at h
  rw [h, cutRep_dot, capRow_apply, Matrix.single_mul_single_same]
  refine .trans ?_ (Matrix.single_mul_single_same _ _ _ _ _).symm
  rw [show ((outer x b : Fin (Multiset.card (ν + capContent C w lamPlus j))) : ℕ) =
    outerPlace x (capContent C w lamPlus j) b from rfl, capOp_mul_polDot]

/-- A crossing on one side of the cap passes its maximum. -/
theorem capForm_cross {x y : CapPlace lamPlus j ν} {b : Fin (Multiset.card ν - 1)}
    (h : x.triple.Adjacent b) (hy : y.triple = x.triple.swap b) (hpos : y.pos = x.pos)
    (hb : x.SameSide b) :
    capForm Q lamPlus j ν _
        (Stendhal.capTensor C Q w (StendhalAlgebra.cross Q _ b x.triple h) x 1) =
      capForm Q lamPlus j ν _ (Stendhal.capTensor C Q w 1 y
        (Stendhal.crossAt Q lamPlus (outerPlace x (capContent C w lamPlus j) b) *
          Stendhal.capIdem C Q w x)) := by
  have h0 : y.triple = x.triple := triple_eq_of_kappa (congrArg StendhalTriple.kappa hy :)
  obtain rfl : y = x := Subtype.ext (Prod.ext h0 (Fin.ext hpos))
  rw [capForm_capTensor, capForm_capTensor, map_one, map_one, Matrix.one_mul, Matrix.mul_one,
    cutRep_cross, capIdem_eq]
  have h1 := Stendhal.crossAt_mul_idem Q (adjacent_outerPair hb h
    (boxTriple (capContent C w lamPlus j) lamPlus j))
  rw [show (outerPair y b : ℕ) = outerPlace y (capContent C w lamPlus j) b from rfl] at h1
  rw [h1, cutRep_cross, capRow_apply, Matrix.single_mul_single_same]
  refine .trans ?_ (Matrix.single_mul_single_same _ _ _ _ _).symm
  rw [show ((outerPair y b : Fin (Multiset.card (ν + capContent C w lamPlus j) - 1)) : ℕ) =
    outerPlace y (capContent C w lamPlus j) b from rfl, capOp_mul_polCross Q y _ hb]

/-- A crossing of a red strand outside the cap passes its maximum to the left. -/
theorem capForm_up {x y : CapPlace lamPlus j ν} {m : Fin l} (h : x.triple.Step m y.triple)
    (hpos : y.pos = x.pos) :
    capForm Q lamPlus j ν _ (Stendhal.capTensor C Q w (StendhalAlgebra.up Q _ h) x 1) =
      capForm Q lamPlus j ν _ (Stendhal.capTensor C Q w 1 y
        (Stendhal.redAt Q lamPlus (gapSkip j m) * Stendhal.capIdem C Q w x)) := by
  have hm : gapSkip j m ≠ j.succ := fun e => by
    have h1 := congrArg Fin.val e
    rw [gapSkip_val, Fin.val_succ] at h1
    split_ifs at h1 <;> omega
  rw [capForm_capTensor, capForm_capTensor, map_one, map_one, Matrix.one_mul, Matrix.mul_one,
    cutRep_up, capIdem_eq, ← capRow_mul_idem (x := y), Matrix.mul_assoc, ← map_mul, ← mul_assoc,
    (Stendhal.idem_mul_redAt_mul_idem Q (step_gapSkip h hpos _)).1, cutRep_up, if_neg hm, pow_zero,
    if_neg id, pow_zero, capRow_apply, capRow_apply, Matrix.single_mul_single_same, hpos]
  refine .trans ?_ (Matrix.single_mul_single_same _ _ _ _ _).symm
  rw [one_mul, mul_one]

/-- A crossing of a red strand outside the cap passes its maximum to the right. -/
theorem capForm_down {x y : CapPlace lamPlus j ν} {m : Fin l} (h : x.triple.Step m y.triple)
    (hpos : y.pos = x.pos) :
    capForm Q lamPlus j ν _ (Stendhal.capTensor C Q w (StendhalAlgebra.down Q _ h) y 1) =
      capForm Q lamPlus j ν _ (Stendhal.capTensor C Q w 1 x
        (Stendhal.redAt Q lamPlus (gapSkip j m) * Stendhal.capIdem C Q w y)) := by
  have hm : gapSkip j m ≠ j.succ := fun e => by
    have h1 := congrArg Fin.val e
    rw [gapSkip_val, Fin.val_succ] at h1
    split_ifs at h1 <;> omega
  have h2 : ((insertTriple x (boxTriple (capContent C w lamPlus j) lamPlus j)).kappa
      (gapSkip j m) : ℕ) = outerPlace x (capContent C w lamPlus j) (x.triple.kappa m) := by
    have h3 := gapSkip_val j m
    have h4 : (y.triple.kappa m : ℕ) = x.triple.kappa m + 1 := h.2.1
    have h5 : (m : ℕ) < j → (y.triple.kappa m : ℕ) ≤ y.pos := (y.2 m).1
    have h6 : (j : ℕ) ≤ m → x.pos ≤ (x.triple.kappa m : ℕ) := (x.2 m).2
    show insertKappa x _ (gapSkip j m) = _
    unfold insertKappa outerPlace
    split_ifs at h3 with hj
    · rw [dif_pos (by omega), if_pos (by have := h5 hj; omega)]
      simp only [h3, Fin.eta]
    · rw [dif_neg (by omega), dif_neg (by omega), if_neg (by have := h6 (by omega); omega)]
      simp only [h3, Nat.add_sub_cancel, Fin.eta]
  rw [capForm_capTensor, capForm_capTensor, map_one, map_one, Matrix.one_mul, Matrix.mul_one,
    cutRep_down, capIdem_eq, ← capRow_mul_idem (x := x), Matrix.mul_assoc, ← map_mul, ← mul_assoc,
    (Stendhal.idem_mul_redAt_mul_idem Q (step_gapSkip h hpos _)).2, cutRep_down, if_neg hm,
    if_neg id, h2, capRow_apply, capRow_apply, Matrix.single_mul_single_same, hpos]
  refine .trans ?_ (Matrix.single_mul_single_same _ _ _ _ _).symm
  rw [(SemiconjBy.pow_right (capOp_mul_polDot Q x _ _) _ :)]
  rfl

end Outer

section Relations

open KLR.CupCap QuantumGroup

/-- The number of strands of a cap. -/
theorem card_capContent (lamPlus : Fin (l + 2) → Fin 1 → ℕ) (j : Fin (l + 1)) :
    Multiset.card (capContent (CartanDatum.typeA 1) [0] lamPlus j) = lamPlus j.castSucc 0 := by
  simp [capContent, content_eq_divContent, extremalSequence, KLRAlgebra.divContent]

/-- The scalar of a strand that passes under the cap. -/
theorem capScalar_eq (lamPlus : Fin (l + 2) → Fin 1 → ℕ) (j : Fin (l + 1)) (i : Fin 1) :
    capScalar (CartanDatum.typeA 1) Q [0] lamPlus j i =
      (-1) ^ Multiset.card (capContent (CartanDatum.typeA 1) [0] lamPlus j) := by
  rw [capScalar, Multiset.map_congr rfl fun m _ => if_pos (Subsingleton.elim m i),
    Multiset.map_const', Multiset.prod_replicate]

variable [Fact (IsParameterPolynomials (CartanDatum.typeA 1) Q)] {D : ℕ}

end Relations

section Above

open KLR.CupCap QuantumGroup

/-- The product with a power of a variable is injective. -/
theorem polDot_pow_mul_ne_zero (b n : ℕ) {E : PolOp k} (hE : E ≠ 0) : polDot k b ^ n * E ≠ 0 :=
  fun h => hE (LinearMap.ext fun f => by
    have h1 := LinearMap.congr_fun h f
    rw [Module.End.mul_apply, polDot_pow_apply] at h1
    exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ (X_ne_zero b)))

/-- The crossing over a cap does not vanish. -/
theorem polCross_mul_capOp_ne_zero (x : CapPlace lamPlus j ν) (b : ℕ) {a : KLRAlgebra Q g}
    (ha : capOp Q x.pos a ≠ 0) : polCross k b * capOp Q x.pos a ≠ 0 := fun h => ha <| by
  have h1 : polCross k b * polDot k b * capOp Q x.pos a = 0 := by
    rw [mul_assoc, ← capOp_mul_polDot, ← mul_assoc, h, zero_mul]
  rwa [polCross_mul_polDot_lo, add_mul, mul_assoc, h, mul_zero, zero_add, one_mul] at h1

variable [Fact (IsParameterPolynomials (CartanDatum.typeA 1) Q)] {D : ℕ}

variable (hj : lamPlus j.succ = lamPlus j.castSucc) (x : CapPlace lamPlus j ν)
include hj

end Above

end FurtherTheory.Webster
