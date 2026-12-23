import Canon.Lemmas.FurtherTheory.Webster.PolynomialStrands
import Canon.Lemmas.FurtherTheory.Webster.BoxExchange
import Canon.Lemmas.FurtherTheory.Webster.StendhalInsert
import Canon.Lemmas.FurtherTheory.Webster.BoxIdempotent
import Canon.Lemmas.KLR.OneBlackStrand
import Canon.Lemmas.KLR.StrandAdditionFlip

/-!
# Caps of any weight as operators on polynomials

For `𝔰𝔩₂` let a cap act on polynomials by a diagram of its strands, the longest crossing, followed
by the value at zero of their variables. What leaves the strands between the red ends, or enters
them from outside, is then zero.

## Main definitions

* `FurtherTheory.Webster.capRow`: a cap and a diagram of its strands.
* `FurtherTheory.Webster.belowRep`: the diagrams below it.
-/

universe v

namespace FurtherTheory.Webster

open FoamCat.Webster KLR MvPolynomial
open FloerLinks.Webster.InsertDescent
open KLRAlgebra (Seq lo hi)

variable {k : Type v} [Field k] (Q : Fin 1 → Fin 1 → MvPolynomial (Fin 2) k) {l : ℕ}
  {lamPlus : Fin (l + 2) → Fin 1 → ℕ} {j : Fin (l + 1)} {ν g : Multiset (Fin 1)}

attribute [local instance] cutFintype

/-- Arrangements with the same cut are equal, as there is only one label. -/
theorem triple_eq_of_kappa {r : ℕ} {lam : Fin r → Fin 1 → ℕ} {s t : StendhalTriple lam ν}
    (h : s.kappa = t.kappa) : s = t :=
  have : Subsingleton (Seq ν) :=
    KLRAlgebra.Seq.subsingleton_of_forall_eq fun _ _ _ _ => Subsingleton.elim _ _
  StendhalTriple.ext (Subsingleton.elim _ _) h

variable (g) in
/-- The strands of the box between the red ends. -/
noncomputable def boxTriple (lamPlus : Fin (l + 2) → Fin 1 → ℕ) (j : Fin (l + 1)) :
    StendhalTriple (capPair lamPlus j) g :=
  between lamPlus j (KLRAlgebra.Seq.nonempty g).some

variable (g) in
/-- The cut below a cap, its strands between the red ends. -/
noncomputable abbrev belowCut (x : CapPlace lamPlus j ν) : Cut (l + 2) (ν + g) :=
  (insertTriple x (boxTriple g lamPlus j)).kappa

variable (lamPlus j) in
/-- The diagrams below a cap on polynomials, the right red end giving dots to the strands that cross
it to the left. -/
noncomputable abbrev belowRep : StendhalAlgebra Q lamPlus (ν + g) →ₐ[k]
    Matrix (Cut (l + 2) (ν + g)) (Cut (l + 2) (ν + g)) (PolOp k) :=
  cutRep Q lamPlus (· = j.succ)

/-- A cap with `p` strands on the left of its maximum and a diagram of the strands of its box, as an
operator on polynomials: the variables of the strands of the box go to zero. -/
noncomputable def capOp (p : ℕ) : KLRAlgebra Q g →ₗ[k] PolOp k :=
  LinearMap.mulLeft k (boxEval k p (Multiset.card g)).toLinearMap ∘ₗ (polRep Q p).toLinearMap

/-- Its values. -/
theorem capOp_apply (p : ℕ) (a : KLRAlgebra Q g) (f : MvPolynomial ℕ k) :
    capOp Q p a f = boxEval k p (Multiset.card g) (polRep Q p a f) :=
  rfl

/-- A further diagram of the strands of the box acts first. -/
theorem capOp_mul (p : ℕ) (a b : KLRAlgebra Q g) :
    capOp Q p (a * b) = capOp Q p a * polRep Q p b :=
  LinearMap.ext fun f => congrArg (boxEval k p (Multiset.card g))
    (LinearMap.congr_fun (map_mul (polRep Q p) a b) f)

/-- A cap with its maximum at `x` and a diagram of the strands of its box. -/
noncomputable def capRow (x : CapPlace lamPlus j ν) :
    KLRAlgebra Q g →ₗ[k] Matrix (Cut l ν) (Cut (l + 2) (ν + g)) (PolOp k) :=
  Matrix.singleLinearMap k x.triple.kappa (belowCut g x) ∘ₗ capOp Q x.pos

/-- It has one entry. -/
theorem capRow_apply (x : CapPlace lamPlus j ν) (a : KLRAlgebra Q g) :
    capRow Q x a = Matrix.single x.triple.kappa (belowCut g x) (capOp Q x.pos a) :=
  rfl

/-- With one label there is one arrangement with all strands between the red ends. -/
theorem eq_boxTriple {s : StendhalTriple (capPair lamPlus j) g} (h0 : (s.kappa 0 : ℕ) = 0)
    (h1 : (s.kappa 1 : ℕ) = Multiset.card g) : s = boxTriple g lamPlus j :=
  triple_eq_of_kappa ((congrArg StendhalTriple.kappa (eq_between h0 h1)).trans rfl)

/-- The other arrangements have other cuts below the cap. -/
theorem belowCut_ne {x : CapPlace lamPlus j ν} {s : StendhalTriple (capPair lamPlus j) g}
    (h : ¬((s.kappa 0 : ℕ) = 0 ∧ (s.kappa 1 : ℕ) = Multiset.card g)) :
    belowCut g x ≠ (insertTriple x s).kappa := fun e => by
  obtain rfl : s = boxTriple g lamPlus j :=
    insertTriple_injective x (triple_eq_of_kappa e.symm)
  exact h ⟨rfl, rfl⟩

variable (lamPlus j) in
/-- The diagram of the strands of the box that a generating diagram gives between the red ends: zero
if one of its arrangements has a strand outside. -/
noncomputable def boxLetter : StendhalAlgebra.Gen (capPair lamPlus j) g → KLRAlgebra Q g :=
  StendhalAlgebra.genMap
    (fun s => if (s.kappa 0 : ℕ) = 0 ∧ (s.kappa 1 : ℕ) = Multiset.card g then 1 else 0)
    (fun a s => if (s.kappa 0 : ℕ) = 0 ∧ (s.kappa 1 : ℕ) = Multiset.card g then
      KLRAlgebra.dotSum Q a else 0)
    (fun a s _ => if (s.kappa 0 : ℕ) = 0 ∧ (s.kappa 1 : ℕ) = Multiset.card g then
      KLRAlgebra.crossSum Q a else 0)
    (fun _ _ _ _ => 0) fun _ _ _ _ => 0

/-- As many dots on a strand of the box as it has strands give zero. -/
theorem capRow_mul_of_pow (x : CapPlace lamPlus j ν) (a : KLRAlgebra Q g) {i n : ℕ}
    (hi : i < Multiset.card g) (hn : n = Multiset.card g) (c : Cut (l + 2) (ν + g)) :
    capRow Q x a * Matrix.single (belowCut g x) c (polDot k (x.pos + i) ^ n) = 0 := by
  subst hn
  rw [capRow_apply, Matrix.single_mul_single_same]
  refine (congrArg _ (LinearMap.ext fun f => ?_)).trans (Matrix.single_zero _ _)
  rw [Module.End.mul_apply, capOp_apply, polDot_pow_apply]
  exact eval_pow_eq_zero _ (fun i hi => boxEval_X_add hi)
    (fun c hc => polRep_mul_of_isSymmAt Q a hc) hi f

/-- A diagram between the red ends acts on the row of a cap. -/
theorem capRow_mul_single (x : CapPlace lamPlus j ν) (a b : KLRAlgebra Q g) {D : PolOp k}
    (h : polRep Q x.pos b = D) :
    capRow Q x a * Matrix.single (belowCut g x) (belowCut g x) D = capRow Q x (a * b) := by
  rw [capRow_apply, Matrix.single_mul_single_same, capRow_apply, capOp_mul, h]

/-- A diagram of the strands of the box acts if they are between the red ends. -/
theorem capRow_mul_single_ite (x : CapPlace lamPlus j ν) (a b : KLRAlgebra Q g)
    (s : StendhalTriple (capPair lamPlus j) g) {D : PolOp k} (h : polRep Q x.pos b = D) :
    capRow Q x a * Matrix.single (insertTriple x s).kappa (insertTriple x s).kappa D =
      capRow Q x (a *
        if (s.kappa 0 : ℕ) = 0 ∧ (s.kappa 1 : ℕ) = Multiset.card g then b else 0) := by
  split_ifs with hs
  · obtain rfl := eq_boxTriple hs.1 hs.2
    exact capRow_mul_single Q x a b h
  · rw [mul_zero, map_zero]
    exact Matrix.single_mul_single_of_ne _ _ _ _ (belowCut_ne hs) _

/-- A strand that enters the box from outside gives zero. -/
theorem capRow_mul_single_enter (x : CapPlace lamPlus j ν) (a : KLRAlgebra Q g)
    (s : StendhalTriple (capPair lamPlus j) g) (c : Cut (l + 2) (ν + g)) {b n : ℕ}
    (h : (s.kappa 0 : ℕ) = 0 ∧ (s.kappa 1 : ℕ) = Multiset.card g →
      ∃ i < Multiset.card g, b = x.pos + i ∧ n = Multiset.card g) :
    capRow Q x a * Matrix.single (insertTriple x s).kappa c (polDot k b ^ n) = 0 := by
  by_cases hs : (s.kappa 0 : ℕ) = 0 ∧ (s.kappa 1 : ℕ) = Multiset.card g
  · obtain ⟨i, hi, rfl, hn⟩ := h hs
    obtain rfl := eq_boxTriple hs.1 hs.2
    exact capRow_mul_of_pow Q x a hi hn c
  · exact Matrix.single_mul_single_of_ne _ _ _ _ (belowCut_ne hs) _

/-- A generating diagram below the cap acts on its row as a diagram of the strands of the box. -/
theorem capRow_mul_cutGen (hl : lamPlus j.castSucc 0 = Multiset.card g)
    (hr : lamPlus j.succ 0 = Multiset.card g) (x : CapPlace lamPlus j ν) (a : KLRAlgebra Q g)
    (y : StendhalAlgebra.Gen (capPair lamPlus j) g) :
    capRow Q x a * cutGen k lamPlus (ν + g) (· = j.succ) (frameGen x y) =
      capRow Q x (a * boxLetter Q lamPlus j y) := by
  have h0 : redEnd j 0 = j.castSucc := rfl
  have h1 : redEnd j 1 = j.succ := rfl
  have hne : j.castSucc ≠ j.succ := (Fin.castSucc_lt_succ).ne
  rcases y with s | ⟨b, s⟩ | ⟨⟨b, s⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩
  · exact capRow_mul_single_ite Q x a 1 s (map_one _)
  · exact capRow_mul_single_ite Q x a _ s (polRep_dotSum Q _ _)
  · exact capRow_mul_single_ite Q x a _ s (polRep_crossSum Q _ _)
  · refine (capRow_mul_single_enter Q x a t _ fun ht => ?_).trans
      (by rw [show boxLetter Q lamPlus j (.inr (.inr (.inr (.inl ⟨(m, s, t), h⟩)))) = 0 from rfl,
        mul_zero, map_zero])
    have h2 : (t.kappa m : ℕ) = s.kappa m + 1 := h.2.1
    obtain rfl : m = 1 := by
      fin_cases m
      · change (t.kappa 0 : ℕ) = s.kappa 0 + 1 at h2
        omega
      · rfl
    exact ⟨s.kappa 1, by omega, kappa_redEnd x s 1, by rw [h1, if_pos rfl, hr]⟩
  · refine (capRow_mul_single_enter Q x a s _ fun hs => ?_).trans
      (by rw [show boxLetter Q lamPlus j (.inr (.inr (.inr (.inr ⟨(m, s, t), h⟩)))) = 0 from rfl,
        mul_zero, map_zero])
    have h2 : (t.kappa m : ℕ) = s.kappa m + 1 := h.2.1
    have h3 := (t.kappa m).isLt
    obtain rfl : m = 0 := by
      fin_cases m
      · rfl
      · change (t.kappa 1 : ℕ) = s.kappa 1 + 1 at h2
        change (t.kappa 1 : ℕ) < _ at h3
        omega
    exact ⟨s.kappa 0, by omega, kappa_redEnd x s 0, by rw [h0, if_neg hne, hl]⟩

/-- A diagram of the strands of the box is one between the red ends. -/
theorem exists_lift_boxLetter (E : KLRAlgebra Q g) :
    ∃ v : FreeAlgebra k (StendhalAlgebra.Gen (capPair lamPlus j) g),
      StendhalAlgebra.mk Q _ v = betweenHom lamPlus j g Q E ∧
        FreeAlgebra.lift k (boxLetter Q lamPlus j) v = E := by
  have hin : ∀ s : Seq g, ((between lamPlus j s).kappa 0 : ℕ) = 0 ∧
      ((between lamPlus j s).kappa 1 : ℕ) = Multiset.card g := fun s => ⟨rfl, rfl⟩
  have h1 : ∀ s : Seq g, KLRAlgebra.idem Q s = 1 := fun s =>
    KLRAlgebra.idem_eq_one_of_forall_eq Q (fun _ _ _ _ => Subsingleton.elim _ _) s
  obtain ⟨s₀⟩ := Seq.nonempty g
  let S : Subalgebra k (KLRAlgebra Q g) :=
    { carrier := {E | ∃ v : FreeAlgebra k (StendhalAlgebra.Gen (capPair lamPlus j) g),
        StendhalAlgebra.mk Q _ v = betweenHom lamPlus j g Q E ∧
          FreeAlgebra.lift k (boxLetter Q lamPlus j) v = E}
      mul_mem' := by
        rintro a b ⟨v, hv, rfl⟩ ⟨v', hv', rfl⟩
        exact ⟨v * v', by rw [map_mul, map_mul, hv, hv'], map_mul _ _ _⟩
      add_mem' := by
        rintro a b ⟨v, hv, rfl⟩ ⟨v', hv', rfl⟩
        exact ⟨v + v', by rw [map_add, map_add, hv, hv'], map_add _ _ _⟩
      algebraMap_mem' := fun c => by
        refine ⟨c • FreeAlgebra.ι k (.inl (between lamPlus j s₀)), ?_, ?_⟩
        · rw [map_smul, Algebra.algebraMap_eq_smul_one, ← h1 s₀, map_smul, betweenHom_idem]
          rfl
        · rw [map_smul, FreeAlgebra.lift_ι_apply, Algebra.algebraMap_eq_smul_one]
          exact congrArg (c • ·) (if_pos (hin s₀)) }
  refine KLRAlgebra.mem_of_generators Q S (fun s => ?_) (fun a s => ?_) (fun b s => ?_) E
  · exact ⟨FreeAlgebra.ι k (.inl (between lamPlus j s)), (betweenHom_idem s).symm,
      (FreeAlgebra.lift_ι_apply _ _).trans ((if_pos (hin s)).trans (h1 s).symm)⟩
  · exact ⟨FreeAlgebra.ι k (.inr (.inl (a, between lamPlus j s))), (betweenHom_dot a s).symm,
      (FreeAlgebra.lift_ι_apply _ _).trans ((if_pos (hin s)).trans (dotSum_eq Q a s))⟩
  · exact ⟨FreeAlgebra.ι k (.inr (.inr (.inl ⟨(b, between lamPlus j s), adjacent_between s b⟩))),
      (betweenHom_cross b s).symm,
      (FreeAlgebra.lift_ι_apply _ _).trans ((if_pos (hin s)).trans (crossSum_eq Q b s))⟩

/-- The row of a cap is one of the arrangement with its strands between the red ends. -/
theorem capRow_mul_idem (x : CapPlace lamPlus j ν) (a : KLRAlgebra Q g) :
    capRow Q x a * belowRep Q lamPlus j
      (StendhalAlgebra.idem Q lamPlus (insertTriple x (boxTriple g lamPlus j))) =
        capRow Q x a := by
  rw [cutRep_idem]
  exact (capRow_mul_single Q x a 1 (map_one _)).trans (congrArg (capRow Q x) (mul_one a))

/-- The arrangements below the maximum fix the row of a cap. -/
theorem capRow_mul_frameIdem (x : CapPlace lamPlus j ν) (a : KLRAlgebra Q g) :
    capRow Q x a * belowRep Q lamPlus j (Stendhal.frameIdem g Q x) = capRow Q x a := by
  rw [← capRow_mul_idem, Matrix.mul_assoc, ← map_mul, (Stendhal.frameIdem_mul_idem Q x _).2]

section Box

open KLR.CupCap QuantumGroup KhovanovStudies.WebsterCupWord

/-- The longest crossing of strands of one label absorbs their idempotent. -/
theorem longCross_mul_nilIdem (i : Fin 1) (m : ℕ) :
    KLRAlgebra.longCross Q (m • ({i} : Multiset (Fin 1))) * KLRAlgebra.nilIdem Q i m =
      KLRAlgebra.longCross Q (m • ({i} : Multiset (Fin 1))) := by
  have hcol := KLRAlgebra.forall_eq_nsmul_singleton i m
  have h1 := (KLRAlgebra.isNilHecke Q hcol).mul_nilStair_mul_nilLong le_rfl
    (KLRAlgebra.nilLong (KLRAlgebra.crossAt Q (m • ({i} : Multiset (Fin 1))))
      (Multiset.card (m • ({i} : Multiset (Fin 1)))))
    fun a ha => (KLRAlgebra.isNilHecke Q hcol).nilLong_mul_cross ha le_rfl
  rwa [← KLRAlgebra.stairDots_eq, ← KLRAlgebra.longCross_eq, mul_assoc] at h1

/-- For `𝔰𝔩₂` the box of a cap is an idempotent of its strands that the longest crossing absorbs. -/
theorem exists_boxIdem_eq (lamPlus : Fin (l + 2) → Fin 1 → ℕ) (j : Fin (l + 1)) :
    ∃ E : KLRAlgebra Q (capContent (CartanDatum.typeA 1) [0] lamPlus j),
      boxIdem (CartanDatum.typeA 1) Q [0] (lamPlus j.castSucc) (lamPlus j.succ) =
          TensorProductAlgebra.flip Q _ (boxHom lamPlus j _ Q E) ∧
        KLRAlgebra.longCross Q _ * E = KLRAlgebra.longCross Q _ := by
  let P : (Σ' g : Multiset (Fin 1), TensorProductAlgebra Q (capPair lamPlus j) g) → Prop := fun q =>
    ∃ E : KLRAlgebra Q q.1, q.2 = TensorProductAlgebra.flip Q _ (boxHom lamPlus j q.1 Q E) ∧
      KLRAlgebra.longCross Q q.1 * E = KLRAlgebra.longCross Q q.1
  suffices h : P (capBox (CartanDatum.typeA 1) Q lamPlus j [0]) from h
  rw [capBox_eq_boxHom]
  refine ⟨_, rfl, ?_⟩
  have hc : ∀ {μ μ' : Multiset (Fin 1)} (h : μ = μ') (a : KLRAlgebra Q μ),
      KLRAlgebra.longCross Q μ * a = KLRAlgebra.longCross Q μ →
        KLRAlgebra.longCross Q μ' * KLRAlgebra.congr Q h a = KLRAlgebra.longCross Q μ' := by
    rintro μ _ rfl a h
    exact h
  have := hc (add_zero _).symm _ (longCross_mul_nilIdem Q 0 (lamPlus j.castSucc 0))
  rw [← KLRAlgebra.dividedSeqIdem_singleton Q (0, lamPlus j.castSucc 0)] at this
  exact this

end Box

end FurtherTheory.Webster
