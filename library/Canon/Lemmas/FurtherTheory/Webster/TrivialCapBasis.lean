import Canon.Lemmas.FurtherTheory.Webster.StendhalInsert
import Canon.Lemmas.FoamCategories.Webster.TrivialCap
import Canon.Lemmas.KLR.OneBlackStrand

/-!
# A black strand beside a cap of weight `0`, before violated diagrams are killed

For one letter and the labels `0`, `0` at the two ends of a cap there is no red strand above it, so
a black strand there is violated and the bimodule `K` is zero. In `K̃` it is not: modulo the
relations each diagram is a unique combination of the three diagrams in which the strand crosses
both ends of the cap, one or none, with polynomials in its dot above the cap as coefficients.

## Main results

* `FurtherTheory.WebsterTrivialCap.existsUnique_combination`: the coefficients exist and are unique.
-/

universe u v

open scoped TensorProduct

namespace FurtherTheory.WebsterTrivialCap

open FoamCat.Webster KLR KLR.CupCap QuantumGroup Polynomial
open KLR.StendhalAlgebra (RedPos polyRep idemAt upAt downAt path word)

section Algebra

variable {I : Type u} {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)

/-- The only crossings of one black strand with the `m`-th red strand. -/
theorem redAt_eq {l : ℕ} (lam : Fin l → I → ℕ) (i : I) (m : Fin l) :
    (Stendhal.redAt Q lam m : StendhalAlgebra Q lam ({i} : Multiset I)) =
      upAt Q lam i m + downAt Q lam i m := by
  let s₀ : {s : StendhalTriple lam ({i} : Multiset I) × StendhalTriple lam ({i} : Multiset I) //
    s.1.Step m s.2} := ⟨(_, _), StendhalTriple.onePos_step (lam := lam) (i := i) m.isLt⟩
  refine (finsum_eq_single _ s₀ fun s hs => absurd (Subtype.ext (Prod.ext ?_ ?_)) hs).trans ?_
  · rw [s.1.1.eq_onePos, s.2.pos_eq.1]
    rfl
  · rw [s.1.2.eq_onePos, s.2.pos_eq.2]
    rfl
  · rw [StendhalAlgebra.up_eq_upAt, StendhalAlgebra.down_eq_downAt]

variable (i : I)

/-- The algebra above the cap, with one black strand and no red strand. -/
abbrev Above : Type _ :=
  StendhalAlgebra Q (trivialEnds (I := I) ∘ gapSkip (0 : Fin 1)) ({i} : Multiset I)

/-- The algebra below the cap, with the black strand and the two ends of the cap. -/
abbrev Below : Type _ := StendhalAlgebra Q (trivialEnds (I := I)) ({i} : Multiset I)

/-- The dot on the black strand above the cap. -/
noncomputable abbrev topDot : Above Q i :=
  StendhalAlgebra.dotAt Q (trivialEnds (I := I) ∘ gapSkip (0 : Fin 1)) i 0

/-- There is only one arrangement above the cap. -/
theorem subsingleton_above :
    Subsingleton (StendhalTriple (trivialEnds (I := I) ∘ gapSkip (0 : Fin 1)) ({i} : Multiset I)) :=
  ⟨fun s t => by
    rw [s.eq_onePos, t.eq_onePos, Nat.le_zero.1 s.pos_le, Nat.le_zero.1 t.pos_le]⟩

/-- The straight diagram above the cap is `1`. -/
theorem idem_above (s : StendhalTriple (trivialEnds (I := I) ∘ gapSkip (0 : Fin 1)) {i}) :
    StendhalAlgebra.idem Q _ s = 1 := by
  have := subsingleton_above i
  rw [← StendhalAlgebra.sum_idem Q (trivialEnds (I := I) ∘ gapSkip (0 : Fin 1)),
    Fintype.sum_subsingleton _ s]

/-- The only dot above the cap. -/
theorem dot_above (b : Fin (Multiset.card ({i} : Multiset I)))
    (s : StendhalTriple (trivialEnds (I := I) ∘ gapSkip (0 : Fin 1)) {i}) :
    StendhalAlgebra.dot Q _ b s = topDot Q i := by
  rw [StendhalAlgebra.dot_eq_dotAt, Nat.le_zero.1 s.pos_le]

/-- A red crossing and the places of the black strand before and after it. -/
theorem redAt_idemAt (m : Fin 2) :
    (idemAt Q trivialEnds i m * (Stendhal.redAt Q trivialEnds m : Below Q i) =
        upAt Q trivialEnds i m ∧
      idemAt Q trivialEnds i (m + 1) * (Stendhal.redAt Q trivialEnds m : Below Q i) =
        downAt Q trivialEnds i m) ∧
      (Stendhal.redAt Q trivialEnds m : Below Q i) * idemAt Q trivialEnds i m =
          downAt Q trivialEnds i m ∧
        (Stendhal.redAt Q trivialEnds m : Below Q i) * idemAt Q trivialEnds i (m + 1) =
          upAt Q trivialEnds i m := by
  have hm := m.isLt
  have h : (idemAt Q trivialEnds i (m + 1) * idemAt Q trivialEnds i m : Below Q i) = 0 :=
    StendhalAlgebra.idemAt_mul_idemAt_of_ne Q _ i (by omega) (by omega) (by omega)
  have h' : (idemAt Q trivialEnds i m * idemAt Q trivialEnds i (m + 1) : Below Q i) = 0 :=
    StendhalAlgebra.idemAt_mul_idemAt_of_ne Q _ i (by omega) (by omega) (by omega)
  rw [redAt_eq]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [mul_add, StendhalAlgebra.idemAt_mul_upAt, ← StendhalAlgebra.idemAt_mul_downAt, ← mul_assoc,
      h', zero_mul, add_zero]
  · rw [mul_add, StendhalAlgebra.idemAt_mul_downAt, ← StendhalAlgebra.idemAt_mul_upAt, ← mul_assoc,
      h, zero_mul, zero_add]
  · rw [add_mul, StendhalAlgebra.downAt_mul_idemAt, ← StendhalAlgebra.upAt_mul_idemAt, mul_assoc, h,
      mul_zero, zero_add]
  · rw [add_mul, StendhalAlgebra.upAt_mul_idemAt, ← StendhalAlgebra.downAt_mul_idemAt, mul_assoc,
      h', mul_zero, add_zero]

/-- The reflection of the diagram in which the black strand crosses both ends. -/
theorem flip_redAt_mul_redAt :
    StendhalAlgebra.flip Q trivialEnds (idemAt Q trivialEnds i 0 *
        (Stendhal.redAt Q trivialEnds (0 : Fin 2) * (Stendhal.redAt Q trivialEnds (1 : Fin 2) *
          idemAt Q trivialEnds i 2))) = path Q (trivialEnds (I := I)) i 0 2 ∧
      StendhalAlgebra.flip Q trivialEnds (idemAt Q trivialEnds i 2 *
        (Stendhal.redAt Q trivialEnds (1 : Fin 2) * (Stendhal.redAt Q trivialEnds (0 : Fin 2) *
          idemAt Q trivialEnds i 0))) = path Q (trivialEnds (I := I)) i 2 0 := by
  have h : ∀ m : Fin 2, StendhalAlgebra.flip Q trivialEnds (upAt Q (trivialEnds (I := I)) i m) =
      downAt Q trivialEnds i m ∧ StendhalAlgebra.flip Q trivialEnds
        (downAt Q (trivialEnds (I := I)) i m) = upAt Q trivialEnds i m := fun m => by
    rw [upAt, downAt, dif_pos m.isLt, dif_pos m.isLt]
    exact ⟨StendhalAlgebra.flip_up Q _ _, StendhalAlgebra.flip_down Q _ _⟩
  have h0 := redAt_idemAt Q i 0
  have h1 := redAt_idemAt Q i 1
  constructor
  · refine (congrArg (StendhalAlgebra.flip Q trivialEnds) ((mul_assoc _ _ _).symm.trans
      (congrArg₂ (· * ·) h0.1.1 h1.2.2))).trans ((StendhalAlgebra.flip_mul Q _ _ _).trans
        ((congrArg₂ (· * ·) (h 1).1 (h 0).1).trans ?_))
    refine Eq.symm ((StendhalAlgebra.path_eq_pathRight Q _ i (Nat.zero_le 2)).trans ?_)
    exact congrArg (_ * ·) (StendhalAlgebra.downAt_mul_idemAt Q _ i 0)
  · refine (congrArg (StendhalAlgebra.flip Q trivialEnds) ((mul_assoc _ _ _).symm.trans
      (congrArg₂ (· * ·) h1.1.2 h0.2.1))).trans ((StendhalAlgebra.flip_mul Q _ _ _).trans
        ((congrArg₂ (· * ·) (h 0).2 (h 1).2).trans ?_))
    refine Eq.symm ((StendhalAlgebra.path_eq_pathLeft Q _ i (Nat.zero_le 2)).trans ?_)
    exact congrArg (_ * ·) (StendhalAlgebra.upAt_mul_idemAt Q _ i 1)

/-- A strand that has crossed both ends crosses back. -/
theorem path_mul_path {q : ℕ} (hq : q ≤ 2) :
    path Q (trivialEnds (I := I)) i 2 q * path Q trivialEnds i 0 2 = path Q trivialEnds i 0 q := by
  have h2 : path Q (trivialEnds (I := I)) i 2 2 * path Q trivialEnds i 0 2 =
      path Q trivialEnds i 0 2 := by
    rw [StendhalAlgebra.path_self, StendhalAlgebra.idemAt_mul_path]
  have key : ∀ r < 2, path Q (trivialEnds (I := I)) i 2 (r + 1) * path Q trivialEnds i 0 2 =
      path Q trivialEnds i 0 (r + 1) → path Q (trivialEnds (I := I)) i 2 r *
        path Q trivialEnds i 0 2 = path Q trivialEnds i 0 r := fun r hr h => by
    have h0 : trivialEnds (I := I) ⟨r, hr⟩ i = 0 := by
      interval_cases r <;> rfl
    rw [← StendhalAlgebra.upAt_mul_path_of_lt Q _ i hr, mul_assoc, h,
      StendhalAlgebra.upAt_mul_path_of_le Q _ i hr r.zero_le, h0, pow_zero, one_mul]
  interval_cases q
  · exact key 0 (by omega) (key 1 (by omega) h2)
  · exact key 1 (by omega) h2
  · exact h2

variable {Q i} in
/-- The product, factor by factor. -/
theorem tmul_mul_tmul (a a' : Above Q i) (b b' : Below Q i) :
    (a ⊗ₜ b * a' ⊗ₜ b' : Above Q i ⊗[k] Below Q i) = (a * a') ⊗ₜ (b * b') := by
  have e : ∀ {A B : Type max u v} [Ring A] [Ring B] [Algebra k A] [Algebra k B] (a a' : A)
      (b b' : B), (a ⊗ₜ[k] b) * (a' ⊗ₜ[k] b') = (a * a') ⊗ₜ[k] (b * b') :=
    fun a a' b b' => Algebra.TensorProduct.tmul_mul_tmul a a' b b'
  exact e _ _ _ _

/-- What is left of `1` when the strand stands beside the cap. -/
theorem one_sub_eq :
    (1 : Above Q i ⊗[k] Below Q i) - ((1 : Above Q i) ⊗ₜ[k] idemAt Q trivialEnds i 2 +
        (1 : Above Q i) ⊗ₜ[k] idemAt Q trivialEnds i 0) =
      (1 : Above Q i) ⊗ₜ[k] path Q trivialEnds i 1 1 := by
  have h := (TensorProductAlgebra.onePos_bijective (trivialEnds (I := I)) i).sum_comp
    fun s => StendhalAlgebra.idem Q trivialEnds s
  rw [StendhalAlgebra.sum_idem, Fin.sum_univ_three] at h
  have h1 : (1 : Above Q i ⊗[k] Below Q i) = (1 : Above Q i) ⊗ₜ[k] (idemAt Q trivialEnds i 0 +
      idemAt Q trivialEnds i 1 + idemAt Q trivialEnds i 2) :=
    congrArg (fun z : Below Q i => (1 : Above Q i) ⊗ₜ[k] z) h.symm
  rw [h1, TensorProduct.tmul_add, TensorProduct.tmul_add, StendhalAlgebra.path_self]
  abel

end Algebra

section Value

attribute [local instance] KLR.StendhalAlgebra.redPosFintype

variable {I : Type u} {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k) (i : I)

/-- There is only one place for the red strands above the cap. -/
local instance : Unique (RedPos 0 i) where
  default := ⟨Fin.elim0, fun a => a.elim0⟩
  uniq _ := OrderHom.ext _ _ (funext fun b => b.elim0)

/-- The value of a diagram above the cap: the dot is `X`. -/
noncomputable def aboveValue : Above Q i →ₐ[k] k[X] :=
  StendhalAlgebra.liftKLR Q _ (KLRAlgebra.toPolynomial Q i) (fun _ _ => 1)
    (fun _ _ _ => one_mul 1) (fun _ b b' _ h => absurd (Subsingleton.elim b b') h)
    (finsum_unique _) fun _ _ _ => mul_comm _ _

/-- The dot is `X`. -/
theorem aboveValue_topDot : aboveValue Q i (topDot Q i) = X := by
  rw [topDot, StendhalAlgebra.dotAt, aboveValue, StendhalAlgebra.liftKLR_dot]
  simp [KLRAlgebra.toPolynomial]

/-- Different diagrams above the cap have different values. -/
theorem aboveValue_injective : Function.Injective (aboveValue Q i) := by
  have h : (aeval (topDot Q i)).comp (aboveValue Q i) = AlgHom.id k (Above Q i) := by
    refine AlgHom.ext fun x => StendhalAlgebra.mem_of_generators Q _
      (AlgHom.equalizer ((aeval (topDot Q i)).comp (aboveValue Q i)) (AlgHom.id k _)) (fun s => ?_)
      (fun b s => ?_) (fun a _ _ => (KLRAlgebra.not_fin_singleton i a).elim)
      (fun m => m.elim0) (fun m => m.elim0) x
    · rw [idem_above]
      exact one_mem _
    · rw [dot_above]
      exact (congrArg (aeval (topDot Q i)) (aboveValue_topDot Q i)).trans (aeval_X _)
  exact fun x y hxy => (AlgHom.congr_fun h x).symm.trans
    ((congrArg (aeval (topDot Q i)) hxy).trans (AlgHom.congr_fun h y))

/-- The two algebras act on polynomial vectors. -/
noncomputable def rep : Above Q i ⊗[k] Below Q i →ₐ[k] Matrix (RedPos 2 i) (RedPos 2 i) k[X] :=
  Algebra.TensorProduct.lift ((Matrix.scalarAlgHom (RedPos 2 i) k).comp (aboveValue Q i))
    (polyRep Q trivialEnds i) fun _ _ => Matrix.scalar_commute _ (fun _ => Commute.all _ _) _

/-- The vector of the arrangement with `p` red strands on the left of the black strand. -/
noncomputable def vec (p : ℕ) : RedPos 2 i → k[X] :=
  Pi.single (StendhalTriple.onePos (trivialEnds (I := I)) i p).kappa 1

/-- The vectors of different arrangements are different. -/
theorem vec_apply {p q : ℕ} (hp : p ≤ 2) (hq : q ≤ 2) :
    (vec i p (StendhalTriple.onePos (trivialEnds (I := I)) i q).kappa : k[X]) =
      if p = q then 1 else 0 := by
  split_ifs with h
  · rw [h, vec, Pi.single_eq_same]
  · refine Pi.single_eq_of_ne (fun h' => h ?_) _
    have := KLRAlgebra.Seq.subsingleton_of_forall_eq (KLRAlgebra.forall_eq_singleton i)
    exact StendhalTriple.onePos_injective hp hq (StendhalTriple.ext (Subsingleton.elim _ _) h'.symm)

/-- The vector of the generator: both ends of the cap are on one side of the black strand. -/
noncomputable def generatorVec : RedPos 2 i → k[X] := vec i 0 + vec i 2

/-- The value of what an element takes the generator to. -/
noncomputable def value : Above Q i ⊗[k] Below Q i →ₗ[k] RedPos 2 i → k[X] where
  toFun y := (rep Q i y).mulVec (generatorVec i)
  map_add' x y := by rw [map_add, Matrix.add_mulVec]
  map_smul' r x := by rw [map_smul, Matrix.smul_mulVec, RingHom.id_apply]

/-- What kills the generator does so after another element. -/
theorem value_mul_eq_zero {y : Above Q i ⊗[k] Below Q i} (h : value Q i y = 0)
    (z : Above Q i ⊗[k] Below Q i) : value Q i (z * y) = 0 := by
  show (rep Q i (z * y)).mulVec (generatorVec i) = 0
  rw [map_mul, ← Matrix.mulVec_mulVec]
  exact (congrArg _ h).trans (Matrix.mulVec_zero _)

/-- The value of a diagram in which the black strand moves and has `n` dots. -/
theorem value_tmul_word (a : Above Q i) (n : ℕ) {p q : ℕ} (hp : p ≤ 2) (hq : q ≤ 2) :
    value Q i (a ⊗ₜ word Q trivialEnds i n p q) =
      (if p = 1 then 0 else aboveValue Q i a * X ^ n) • vec i q := by
  have h : rep Q i (a ⊗ₜ word Q trivialEnds i n p q) = Matrix.scalar _ (aboveValue Q i a) *
      polyRep Q trivialEnds i (word Q trivialEnds i n p q) :=
    Algebra.TensorProduct.lift_tmul _ _ _ _ _
  have h0 : ∀ n, TensorProductAlgebra.lamSum (trivialEnds (I := I)) i n = 0 := fun n =>
    Finset.sum_eq_zero fun m _ => by fin_cases m <;> simp [trivialEnds]
  show (rep Q i _).mulVec (generatorVec i) = _
  rw [h, StendhalAlgebra.polyRep_word Q _ i n hp hq, h0, h0, Nat.sub_zero, add_zero,
    Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul, Matrix.smul_mulVec, Matrix.single_mulVec_eq,
    smul_smul]
  refine congrArg (· • _) ?_
  rw [generatorVec, Pi.add_apply, vec_apply i (Nat.zero_le 2) hp, vec_apply i le_rfl hp]
  interval_cases p <;> simp

/-- Without dots below the cap. -/
theorem value_tmul_path (a : Above Q i) {p q : ℕ} (hp : p ≤ 2) (hq : q ≤ 2) :
    value Q i (a ⊗ₜ path Q trivialEnds i p q) =
      (if p = 1 then 0 else aboveValue Q i a) • vec i q := by
  have h := value_tmul_word Q i a 0 hp hq
  rwa [word, pow_zero, one_mul, pow_zero, mul_one] at h

/-- The coefficients of a combination of the three diagrams are seen in its value. -/
theorem value_sum (a : Fin 3 → Above Q i) (q : Fin 3) :
    value Q i (∑ q : Fin 3, a q ⊗ₜ path Q trivialEnds i 2 q)
      (StendhalTriple.onePos (trivialEnds (I := I)) i q).kappa = aboveValue Q i (a q) := by
  rw [map_sum, Finset.sum_apply, Finset.sum_eq_single q (fun c _ hc => ?_)
    (fun h => absurd (Finset.mem_univ q) h),
    value_tmul_path Q i _ le_rfl (Nat.le_of_lt_succ q.isLt), if_neg (by omega), Pi.smul_apply,
    vec_apply i (by omega) (by omega), if_pos rfl, smul_eq_mul, mul_one]
  rw [value_tmul_path Q i _ le_rfl (Nat.le_of_lt_succ c.isLt), Pi.smul_apply,
    vec_apply i (by omega) (by omega), if_neg (fun h => hc (Fin.ext h)), smul_zero]

end Value

section Relations

variable {I : Type u} (C : CartanDatum I) (D : ℕ) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (i : I)

/-- The number of red strands on the left of the black strand below a cap with its maximum at
`x`. -/
def redLeft (x : CapPlace (trivialEnds (I := I)) (0 : Fin 1) {i}) : ℕ := if x.pos = 0 then 2 else 0

/-- The only arrangement below the maximum. -/
theorem insertTriple_eq (x : CapPlace (trivialEnds (I := I)) (0 : Fin 1) {i})
    (s : StendhalTriple (capPair (trivialEnds (I := I)) (0 : Fin 1)) (0 : Multiset I)) :
    (insertTriple x s : StendhalTriple (trivialEnds (I := I)) ({i} : Multiset I)) =
      StendhalTriple.onePos _ i (redLeft i x) := by
  have := KLRAlgebra.Seq.subsingleton_of_forall_eq (KLRAlgebra.forall_eq_singleton i)
  refine StendhalTriple.ext (Subsingleton.elim (α := KLRAlgebra.Seq ({i} : Multiset I)) _ _)
    (OrderHom.ext _ _ (funext fun r => Fin.ext ?_))
  refine Eq.trans ?_ (StendhalTriple.onePos_kappa _ r).symm
  have hx : x.pos < 2 := x.1.2.isLt
  have hs : ∀ m, (s.kappa m : ℕ) = 0 := fun m => Nat.lt_one_iff.1 (s.kappa m).isLt
  have h0 : ¬(r : ℕ) < (0 : Fin 1) := Nat.not_lt_zero _
  have h1 : (r : ℕ) ≤ (0 : Fin 1) + 1 := Nat.le_of_lt_succ r.isLt
  show insertKappa x s r = _
  rw [insertKappa, dif_neg h0, dif_pos h1, hs, redLeft]
  split_ifs <;> omega

/-- The idempotent of the cap is that of this arrangement. -/
theorem capIdem_eq (x : CapPlace (trivialEnds (I := I)) (0 : Fin 1) {i}) :
    (Stendhal.capIdem C Q [i] x : Below Q i) = idemAt Q trivialEnds i (redLeft i x) := by
  let s₀ : StendhalTriple (capPair (trivialEnds (I := I)) (0 : Fin 1)) (0 : Multiset I) :=
    ⟨⟨Fin.elim0, rfl⟩, ⟨fun _ => 0, fun _ _ _ => le_rfl⟩⟩
  have := StendhalTriple.subsingleton_zero (lam := capPair (trivialEnds (I := I)) (0 : Fin 1))
  exact (finsum_eq_single _ ⟨s₀, rfl, rfl⟩ fun s hs => absurd
    (Subtype.ext (Subsingleton.elim (α := StendhalTriple (capPair (trivialEnds (I := I))
      (0 : Fin 1)) (0 : Multiset I)) s.1 s₀)) hs).trans
    (congrArg (StendhalAlgebra.idem Q trivialEnds) (insertTriple_eq i x s₀))

variable {Q i} in
/-- The element that takes the generator to `a G z`. -/
theorem capTensor_eq (a : Above Q i) (x : CapPlace (trivialEnds (I := I)) (0 : Fin 1) {i})
    (z : Below Q i) :
    (Stendhal.capTensor C Q [i] a x z : Above Q i ⊗[k] Below Q i) =
      a ⊗ₜ StendhalAlgebra.flip Q trivialEnds (idemAt Q trivialEnds i (redLeft i x) * z) := by
  refine (congrArg₂ (fun b (y : Below Q i) => (a * b) ⊗ₜ[k]
    (StendhalAlgebra.flip Q trivialEnds (y * z) : Below Q i))
      (idem_above Q i x.triple) (capIdem_eq C Q i x)).trans ?_
  rw [mul_one]
  rfl

/-- The scalar that a combination of diagrams of the cap is. -/
noncomputable def boxValue :
    FreeAlgebra k (StendhalAlgebra.Gen (capPair (trivialEnds (I := I)) (0 : Fin 1))
      (capContent C [i] trivialEnds (0 : Fin 1))) →ₐ[k] k :=
  FreeAlgebra.lift k fun _ => 1

/-- Below the maximum it is that scalar. -/
theorem capIdem_mul_insertDiagram (x : CapPlace (trivialEnds (I := I)) (0 : Fin 1) {i}) (v) :
    Stendhal.capIdem C Q [i] x * Stendhal.insertDiagram x v =
      boxValue C i v • Stendhal.capIdem C Q [i] x := by
  induction v using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes, ← Algebra.commutes, ← Algebra.smul_def]
    rfl
  | grade1 y =>
    rw [boxValue, FreeAlgebra.lift_ι_apply, one_smul, Stendhal.insertDiagram,
      FreeAlgebra.lift_ι_apply]
    rcases y with s | ⟨b, s⟩ | ⟨y, hy⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩
    · have key : ∀ (a : Below Q i) (t : StendhalTriple (trivialEnds (I := I)) {i}),
          a = idemAt Q trivialEnds i (redLeft i x) →
          t = StendhalTriple.onePos _ i (redLeft i x) →
            a * StendhalAlgebra.idem Q trivialEnds t = a := by
        rintro _ _ rfl rfl
        exact StendhalAlgebra.idemAt_mul_idemAt Q _ i _
      exact key _ _ (capIdem_eq C Q i x) (insertTriple_eq i x s)
    · exact b.elim0
    · exact y.1.elim0
    all_goals
      have h1 : (t.kappa m : ℕ) < 1 := (t.kappa m).isLt
      have h2 : (t.kappa m : ℕ) = Nat.succ (s.kappa m) := h.2.1
      omega
  | mul a b ha hb => rw [map_mul, map_mul, ← mul_assoc, ha, smul_mul_assoc, hb, smul_smul]
  | add a b ha hb => rw [map_add, map_add, mul_add, ha, hb, add_smul]

/-- The element that takes the generator to a diagram below the cap with this scalar. -/
theorem capTensor_insertDiagram_mul (x : CapPlace (trivialEnds (I := I)) (0 : Fin 1) {i}) (v)
    (z : Below Q i) :
    (Stendhal.capTensor C Q [i] 1 x (Stendhal.insertDiagram x v * z) : Above Q i ⊗[k] Below Q i) =
      boxValue C i v • ((1 : Above Q i) ⊗ₜ[k] StendhalAlgebra.flip Q trivialEnds
        (idemAt Q trivialEnds i (redLeft i x) * z)) := by
  let b : Below Q i := Stendhal.insertDiagram (g := capContent C [i] trivialEnds (0 : Fin 1)) x v
  have h : idemAt Q trivialEnds i (redLeft i x) * b =
      boxValue C i v • idemAt Q trivialEnds i (redLeft i x) :=
    (congrArg (· * b) (capIdem_eq C Q i x)).symm.trans ((capIdem_mul_insertDiagram C Q i x v).trans
      (congrArg (fun a : Below Q i => boxValue C i v • a) (capIdem_eq C Q i x)))
  have h' : StendhalAlgebra.flip Q trivialEnds (idemAt Q trivialEnds i (redLeft i x) * (b * z)) =
      boxValue C i v • StendhalAlgebra.flip Q trivialEnds
        (idemAt Q trivialEnds i (redLeft i x) * z) := by
    rw [← mul_assoc, h, smul_mul_assoc, map_smul]
  exact (capTensor_eq C 1 x (b * z)).trans ((congrArg (fun y : Below Q i => (1 : Above Q i) ⊗ₜ[k] y)
    h').trans (TensorProduct.tmul_smul _ _ _))

/-- A combination of diagrams of the cap that is zero in `L_0` is the scalar `0`. -/
theorem boxValue_eq_zero [Fact (IsParameterPolynomials C Q)] {v}
    (hv : boxElement C Q D [i] (lamPlus := trivialEnds) (j := (0 : Fin 1)) v = 0) :
    boxValue (k := k) C i v = 0 := by
  let lam : Fin 2 → I → ℕ := capPair (trivialEnds (I := I)) (0 : Fin 1)
  let μ : FreeAlgebra k (StendhalAlgebra.Gen lam (0 : Multiset I)) →ₐ[k]
      TensorProductAlgebra Q lam (0 : Multiset I) :=
    (TensorProductAlgebra.mk Q _).comp (StendhalAlgebra.mk Q _)
  have hμ : μ = (Algebra.ofId k _).comp (boxValue C i) := by
    refine FreeAlgebra.hom_ext (funext fun g => ?_)
    refine Eq.trans ?_ (((congrArg (Algebra.ofId k (TensorProductAlgebra Q lam (0 : Multiset I)))
      (FreeAlgebra.lift_ι_apply (fun _ => (1 : k)) g)).trans (map_one _)).symm)
    rcases g with s | ⟨b, s⟩ | ⟨y, hy⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩
    · exact idem_eq_one Q s
    · exact b.elim0
    · exact y.1.elim0
    all_goals
      have h1 : (t.kappa m : ℕ) < 1 := (t.kappa m).isLt
      have h2 : (t.kappa m : ℕ) = Nat.succ (s.kappa m) := h.2.1
      omega
  have hbox : (boxIdem C Q [i] ((trivialEnds (I := I)) (Fin.castSucc (0 : Fin 1)))
      (trivialEnds (Fin.succ (0 : Fin 1))) :
        TensorProductAlgebra Q (trivialEnds (I := I)) (0 : Multiset I)) = 1 :=
    boxIdem_trivialEnds C Q i _
  have hzero : ∀ y ∈ (killed C Q D [i] ((trivialEnds (I := I)) (Fin.castSucc (0 : Fin 1)))
      (trivialEnds (Fin.succ (0 : Fin 1))) : Set (Block C Q [i]
        ((trivialEnds (I := I)) (Fin.castSucc (0 : Fin 1)))
        (trivialEnds (Fin.succ (0 : Fin 1))))), y = 0 := by
    rintro y (rfl | ⟨s, hs, -⟩)
    · exact sub_eq_zero.2 hbox.symm
    · exact absurd hs (Nat.not_lt_zero _)
  have h := Submodule.span_mono (t := {0}) (fun y hy => hzero y hy)
    ((boxElement_eq_zero_iff v).1 hv)
  rw [Submodule.span_singleton_eq_bot.2 rfl] at h
  have h' := (Submodule.mem_bot _).1 h
  have hv0 : TensorProductAlgebra.flip Q lam (μ v) = 0 := h'
  have h0 : μ v = 0 := (TensorProductAlgebra.flip_flip Q lam _).symm.trans
    ((congrArg (TensorProductAlgebra.flip Q lam) hv0).trans (map_zero _))
  rw [hμ] at h0
  exact (TensorProductAlgebra.algebraMap_zero_bijective Q lam).1 (h0.trans (map_zero _).symm)

/-- The two places of the maximum. -/
def places : Fin 2 ≃ CapPlace (trivialEnds (I := I)) (0 : Fin 1) {i} where
  toFun p := ⟨(StendhalTriple.onePos _ i 0, p), fun m => m.elim0⟩
  invFun x := x.1.2
  left_inv _ := rfl
  right_inv _ := Subtype.ext (Prod.ext ((subsingleton_above i).elim _ _) rfl)

/-- The element that takes the generator to a diagram of the cap. -/
theorem capTensor_insertDiagram (x : CapPlace (trivialEnds (I := I)) (0 : Fin 1) {i}) (v) :
    (Stendhal.capTensor C Q [i] 1 x (Stendhal.insertDiagram x v) : Above Q i ⊗[k] Below Q i) =
      boxValue C i v • ((1 : Above Q i) ⊗ₜ[k] idemAt Q trivialEnds i (redLeft i x)) := by
  have h := capTensor_insertDiagram_mul C Q i x v 1
  refine (congrArg (Stendhal.capTensor C Q [i] 1 x) (mul_one _)).symm.trans (h.trans ?_)
  rw [mul_one, idemAt, StendhalAlgebra.flip_idem]
  rfl

/-- The sum of the caps with their maximum at the two places. -/
theorem finsum_capTensor :
    (∑ᶠ x : CapPlace (trivialEnds (I := I)) (0 : Fin 1) {i}, Stendhal.capTensor C Q [i] 1 x 1 :
      Above Q i ⊗[k] Below Q i) = (1 : Above Q i) ⊗ₜ[k] idemAt Q trivialEnds i 2 +
        (1 : Above Q i) ⊗ₜ[k] idemAt Q trivialEnds i 0 := by
  have h : ∀ x : CapPlace (trivialEnds (I := I)) (0 : Fin 1) {i},
      (Stendhal.capTensor C Q [i] 1 x 1 : Above Q i ⊗[k] Below Q i) =
        (1 : Above Q i) ⊗ₜ[k] idemAt Q trivialEnds i (redLeft i x) := fun x => by
    refine (capTensor_eq C 1 x (1 : Below Q i)).trans ?_
    rw [mul_one, idemAt, StendhalAlgebra.flip_idem]
    rfl
  exact (finsum_comp_equiv (places i)).symm.trans ((finsum_eq_sum_of_fintype _).trans
    ((Fin.sum_univ_two _).trans (congrArg₂ (· + ·) (h _) (h _))))

/-- The dot above the cap. -/
theorem capTensor_dot (x : CapPlace (trivialEnds (I := I)) (0 : Fin 1) {i}) (b) :
    (Stendhal.capTensor C Q [i] (StendhalAlgebra.dot Q _ b x.triple) x 1 :
      Above Q i ⊗[k] Below Q i) = topDot Q i ⊗ₜ[k] idemAt Q trivialEnds i (redLeft i x) := by
  refine (capTensor_eq C _ x (1 : Below Q i)).trans ?_
  rw [dot_above, mul_one, idemAt, StendhalAlgebra.flip_idem]
  rfl

/-- The dot below the cap. -/
theorem capTensor_dotAt (x : CapPlace (trivialEnds (I := I)) (0 : Fin 1) {i})
    (b : Fin (Multiset.card ({i} : Multiset I))) :
    (Stendhal.capTensor C Q [i] 1 x (Stendhal.dotAt Q trivialEnds
        (outerPlace x (capContent C [i] trivialEnds (0 : Fin 1)) b) * Stendhal.capIdem C Q [i] x) :
      Above Q i ⊗[k] Below Q i) =
        (1 : Above Q i) ⊗ₜ[k] StendhalAlgebra.dotAt Q trivialEnds i (redLeft i x) := by
  have hb : outerPlace x (0 : Multiset I) b = b := by
    unfold outerPlace
    split_ifs <;> rfl
  have key : ∀ (c : ℕ) (e : Below Q i), c = b → e = idemAt Q trivialEnds i (redLeft i x) →
      StendhalAlgebra.flip Q trivialEnds (idemAt Q trivialEnds i (redLeft i x) *
        (Stendhal.dotAt Q trivialEnds c * e)) =
          StendhalAlgebra.dotAt Q trivialEnds i (redLeft i x) := by
    rintro _ _ rfl rfl
    rw [idemAt, Stendhal.dotAt_mul_idem, StendhalAlgebra.idem_mul_dot, StendhalAlgebra.flip_dot,
      StendhalAlgebra.dotAt, StendhalAlgebra.strand_eq i b]
  exact (capTensor_eq C 1 x _).trans (congrArg (fun z : Below Q i => (1 : Above Q i) ⊗ₜ[k] z)
    (key _ _ hb (capIdem_eq C Q i x)))

/-- The strand passes under the cap. -/
theorem capTensor_redAt {x y : CapPlace (trivialEnds (I := I)) (0 : Fin 1) {i}}
    {m m' : Fin 2} {p q : ℕ} (hx : redLeft i x = p) (hy : redLeft i y = q)
    {z : Below Q i} (hz : StendhalAlgebra.flip Q trivialEnds (idemAt Q trivialEnds i p *
      (Stendhal.redAt Q trivialEnds m * (Stendhal.redAt Q trivialEnds m' *
        idemAt Q trivialEnds i q))) = z) (v) :
    (Stendhal.capTensor C Q [i] 1 x (Stendhal.insertDiagram x v * (Stendhal.redAt Q trivialEnds m *
      1 * Stendhal.redAt Q trivialEnds m' * Stendhal.capIdem C Q [i] y)) :
        Above Q i ⊗[k] Below Q i) = boxValue C i v • ((1 : Above Q i) ⊗ₜ[k] z) := by
  subst hx hy hz
  have key : ∀ e : Below Q i, e = idemAt Q trivialEnds i (redLeft i y) →
      (Stendhal.redAt Q trivialEnds m * 1 * Stendhal.redAt Q trivialEnds m' * e : Below Q i) =
        Stendhal.redAt Q trivialEnds m * (Stendhal.redAt Q trivialEnds m' *
          idemAt Q trivialEnds i (redLeft i y)) := by
    rintro _ rfl
    rw [mul_one, mul_assoc]
  exact (capTensor_insertDiagram_mul C Q i x v _).trans (congrArg (fun z : Below Q i =>
    boxValue C i v • ((1 : Above Q i) ⊗ₜ[k] StendhalAlgebra.flip Q trivialEnds
      (idemAt Q trivialEnds i (redLeft i x) * z))) (key _ (capIdem_eq C Q i y)))

variable [DecidableEq I] [Fact (IsParameterPolynomials C Q)]

/-- The relations have the value `0`. -/
theorem value_eq_zero {y}
    (h : IsStendhalCapRelation C Q D [i] (lamPlus := trivialEnds) (j := (0 : Fin 1)) (ν := {i}) y) :
    value Q i y = 0 := by
  have hsub : ∀ {a b c d : Above Q i ⊗[k] Below Q i}, a = c → b = d → value Q i (c - d) = 0 →
      value Q i (a - b) = 0 := by
    rintro _ _ _ _ rfl rfl h
    exact h
  have hpass : ∀ (r : k) {p q q' : ℕ}, p ≤ 2 → p ≠ 1 → q ≤ 2 → q ≠ 1 → q' = q → value Q i
      (r • ((1 : Above Q i) ⊗ₜ[k] path Q trivialEnds i p q') -
        r • ((1 : Above Q i) ⊗ₜ[k] idemAt Q trivialEnds i q)) = 0 := by
    rintro r p q _ hp hp' hq hq' rfl
    rw [← smul_sub, map_smul, map_sub, ← StendhalAlgebra.path_self, value_tmul_path Q i _ hp hq,
      value_tmul_path Q i _ hq hq, if_neg hp', if_neg hq', sub_self, smul_zero]
  cases h with
  | unit =>
    refine hsub rfl (finsum_capTensor C Q i) ((congrArg (value Q i) (one_sub_eq Q i)).trans ?_)
    rw [value_tmul_path Q i _ (by omega) (by omega), if_pos rfl, zero_smul]
  | box x v hv =>
    refine (congrArg (value Q i) (capTensor_insertDiagram C Q i x v)).trans ?_
    rw [boxValue_eq_zero C D Q i hv, zero_smul, map_zero]
  | dot x b =>
    refine hsub (capTensor_dot C Q i x b) (capTensor_dotAt C Q i x b) ?_
    have hq : redLeft i x ≤ 2 ∧ redLeft i x ≠ 1 := by
      unfold redLeft
      split_ifs <;> omega
    have h1 := value_tmul_word Q i (topDot Q i) 0 hq.1 hq.1
    have h2 := value_tmul_word Q i 1 1 hq.1 hq.1
    rw [word, StendhalAlgebra.path_self, if_neg hq.2, pow_zero, one_mul, pow_zero, mul_one,
      aboveValue_topDot] at h1
    rw [word, StendhalAlgebra.path_self, if_neg hq.2, pow_one, StendhalAlgebra.dotAt_mul_idemAt,
      pow_one, map_one, one_mul] at h2
    rw [map_sub, h1, h2, sub_self]
  | cross x y b h hy hpos hb => exact b.elim0
  | up x y m h hpos => exact m.elim0
  | down x y m h hpos => exact m.elim0
  | fromLeft x y b hy hp v =>
    have hx : redLeft i x = 0 := if_neg (hp.2 ▸ Nat.succ_ne_zero _)
    have hy : redLeft i y = 2 := if_pos (hp.1.trans (Nat.lt_one_iff.1 b.isLt))
    exact hsub (capTensor_redAt C Q i hx hy (flip_redAt_mul_redAt Q i).1 v)
      ((one_smul k _).trans (capTensor_insertDiagram C Q i y v))
      (hpass _ (Nat.zero_le 2) (by omega) (hy ▸ le_rfl) (by omega) hy.symm)
  | fromRight x y b hy hp v =>
    have hx : redLeft i x = 2 := if_pos (hp.1.trans (Nat.lt_one_iff.1 b.isLt))
    have hy : redLeft i y = 0 := if_neg (hp.2 ▸ Nat.succ_ne_zero _)
    exact hsub (capTensor_redAt C Q i hx hy (flip_redAt_mul_redAt Q i).2 v)
      (capTensor_insertDiagram C Q i y v)
      (hpass _ le_rfl (by omega) (hy ▸ Nat.zero_le 2) (by omega) hy.symm)

/-- What kills the generator of `K̃`. -/
def relationIdeal : Ideal (Above Q i ⊗[k] Below Q i) :=
  Ideal.span {y : Above Q i ⊗[k] Below Q i |
    IsStendhalCapRelation C Q D [i] (lamPlus := trivialEnds) (j := (0 : Fin 1)) (ν := {i}) y}

variable {C D Q i} in
/-- A difference of elements that a relation equates. -/
theorem sub_mem_relationIdeal {a b c d : Above Q i ⊗[k] Below Q i} (ha : a = c) (hb : b = d)
    (h : IsStendhalCapRelation C Q D [i] (lamPlus := trivialEnds) (j := (0 : Fin 1)) (ν := {i})
      (a - b : Above Q i ⊗[k] Below Q i)) : c - d ∈ relationIdeal C D Q i := by
  subst ha hb
  exact Ideal.subset_span h

/-- No strand stands under the cap. -/
theorem one_tmul_path_one_one_mem :
    (1 : Above Q i) ⊗ₜ[k] path Q trivialEnds i 1 1 ∈ relationIdeal C D Q i :=
  one_sub_eq Q i ▸ sub_mem_relationIdeal rfl (finsum_capTensor C Q i) .unit

/-- A dot moves past the height of the maximum. -/
theorem dot_sub_mem (x : CapPlace (trivialEnds (I := I)) (0 : Fin 1) {i}) :
    topDot Q i ⊗ₜ[k] idemAt Q trivialEnds i (redLeft i x) -
      1 ⊗ₜ StendhalAlgebra.dotAt Q trivialEnds i (redLeft i x) ∈ relationIdeal C D Q i :=
  sub_mem_relationIdeal (capTensor_dot C Q i x (0 : Fin 1)) (capTensor_dotAt C Q i x (0 : Fin 1))
    (.dot x _)

/-- The strand passes under the cap to its right. -/
theorem path_sub_mem : (1 : Above Q i) ⊗ₜ[k] path Q trivialEnds i 0 2 -
    1 ⊗ₜ idemAt Q trivialEnds i 2 ∈ relationIdeal C D Q i := by
  have h1 : ∀ z : Above Q i ⊗[k] Below Q i, boxValue C i (1 : FreeAlgebra k _) • z = z := by
    intro z
    rw [map_one, one_smul]
  exact sub_mem_relationIdeal ((capTensor_redAt C Q i (x := places i 1) (y := places i 0) rfl rfl
      (flip_redAt_mul_redAt Q i).1 1).trans (h1 _))
    ((one_smul k _).trans ((capTensor_insertDiagram C Q i (places i 0) 1).trans (h1 _)))
    (.fromLeft (places i 1) (places i 0) (0 : Fin 1) rfl ⟨rfl, rfl⟩ 1)

/-- Dots move past the height of the maximum. -/
theorem dot_pow_sub_mem (x : CapPlace (trivialEnds (I := I)) (0 : Fin 1) {i}) (n : ℕ) :
    (topDot Q i ^ n) ⊗ₜ[k] idemAt Q trivialEnds i (redLeft i x) -
      1 ⊗ₜ (StendhalAlgebra.dotAt Q trivialEnds i (redLeft i x) ^ n *
        idemAt Q trivialEnds i (redLeft i x)) ∈ relationIdeal C D Q i := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, one_mul, sub_self]
    exact Ideal.zero_mem _
  | succ n ih =>
    have h1 := Ideal.mul_mem_left (relationIdeal C D Q i) ((topDot Q i ^ n) ⊗ₜ[k] 1)
      (dot_sub_mem C D Q i x)
    have h2 := Ideal.mul_mem_left (relationIdeal C D Q i)
      (1 ⊗ₜ[k] StendhalAlgebra.dotAt Q trivialEnds i (redLeft i x)) ih
    refine (congrArg (· ∈ relationIdeal C D Q i) ?_).mp (add_mem h1 h2)
    rw [mul_sub, mul_sub, tmul_mul_tmul, tmul_mul_tmul, tmul_mul_tmul, tmul_mul_tmul, one_mul,
      one_mul, one_mul, one_mul, mul_one, ← pow_succ, StendhalAlgebra.dotAt_mul_idemAt, ← mul_assoc,
      ← pow_succ']
    abel

/-- Modulo the relations each diagram is one with its dots above the cap. -/
theorem exists_tmul_word_sub_mem (a : Above Q i) (n : ℕ) {p q : ℕ} (hp : p ≤ 2) (hq : q ≤ 2) :
    ∃ c : Above Q i, a ⊗ₜ[k] word Q trivialEnds i n p q - c ⊗ₜ path Q trivialEnds i 2 q ∈
      relationIdeal C D Q i := by
  have hdots : ∀ x : CapPlace (trivialEnds (I := I)) (0 : Fin 1) {i},
      a ⊗ₜ[k] word Q trivialEnds i n (redLeft i x) q -
        (a * topDot Q i ^ n) ⊗ₜ path Q trivialEnds i (redLeft i x) q ∈ relationIdeal C D Q i :=
    fun x => by
      have h := Ideal.mul_mem_left (relationIdeal C D Q i)
        (a ⊗ₜ path Q trivialEnds i (redLeft i x) q) (dot_pow_sub_mem C D Q i x n)
      rw [mul_sub, tmul_mul_tmul, tmul_mul_tmul, mul_one, StendhalAlgebra.path_mul_idemAt,
        ← mul_assoc, ← StendhalAlgebra.dotAt_pow_mul_path, mul_assoc,
        StendhalAlgebra.path_mul_idemAt] at h
      exact (congrArg (· ∈ relationIdeal C D Q i) (neg_sub _ _)).mp (neg_mem h)
  interval_cases p
  · refine ⟨a * topDot Q i ^ n, ?_⟩
    have h := Ideal.mul_mem_left (relationIdeal C D Q i)
      ((a * topDot Q i ^ n) ⊗ₜ path Q trivialEnds i 2 q) (path_sub_mem C D Q i)
    rw [mul_sub, tmul_mul_tmul, tmul_mul_tmul, mul_one, StendhalAlgebra.path_mul_idemAt,
      path_mul_path Q i hq] at h
    exact (congrArg (· ∈ relationIdeal C D Q i) (sub_add_sub_cancel _ _ _)).mp
      (add_mem (hdots (places i 1)) h)
  · refine ⟨0, ?_⟩
    have h := Ideal.mul_mem_left (relationIdeal C D Q i)
      (a ⊗ₜ word Q trivialEnds i n 1 q) (one_tmul_path_one_one_mem C D Q i)
    rw [tmul_mul_tmul, mul_one, StendhalAlgebra.path_self, StendhalAlgebra.word_mul_idemAt] at h
    rwa [TensorProduct.zero_tmul, sub_zero]
  · exact ⟨_, hdots (places i 0)⟩

/-- Modulo the relations the three diagrams below the cap generate. -/
theorem exists_combination (z : Above Q i ⊗[k] Below Q i) :
    ∃ a : Fin 3 → Above Q i, z - ∑ q : Fin 3, a q ⊗ₜ path Q trivialEnds i 2 q ∈
      relationIdeal C D Q i := by
  let P : Above Q i ⊗[k] Below Q i → Prop := fun z => ∃ a : Fin 3 → Above Q i,
    z - ∑ q : Fin 3, a q ⊗ₜ path Q trivialEnds i 2 q ∈ relationIdeal C D Q i
  have h0 : P 0 := ⟨0, by simp⟩
  have hadd : ∀ {x y}, P x → P y → P (x + y) := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a + b, (congrArg (· ∈ relationIdeal C D Q i) ?_).mp (add_mem ha hb)⟩
    simp only [Pi.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib]
    abel
  change P z
  induction z using TensorProduct.induction_on with
  | zero => exact h0
  | add x y hx hy => exact hadd hx hy
  | tmul a b =>
    induction StendhalAlgebra.mem_wordSpan Q trivialEnds i b using Submodule.span_induction
      generalizing a with
    | mem b hb =>
      obtain ⟨n, p, q, hp, hq, rfl⟩ := hb
      obtain ⟨c, hc⟩ := exists_tmul_word_sub_mem C D Q i a n hp hq
      refine ⟨Pi.single ⟨q, Nat.lt_succ_of_le hq⟩ c, ?_⟩
      rwa [Finset.sum_eq_single ⟨q, Nat.lt_succ_of_le hq⟩
        (fun m _ hm => by rw [Pi.single_eq_of_ne hm, TensorProduct.zero_tmul])
        (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]
    | zero => rwa [TensorProduct.tmul_zero]
    | add x y _ _ hx hy => rw [TensorProduct.tmul_add]; exact hadd (hx a) (hy a)
    | smul r x _ hx => rw [← TensorProduct.smul_tmul]; exact hx (r • a)

/-- What kills the generator has the value `0`. -/
theorem value_eq_zero_of_mem {z : Above Q i ⊗[k] Below Q i} (h : z ∈ relationIdeal C D Q i) :
    value Q i z = 0 := by
  induction h using Submodule.span_induction with
  | mem z hz => exact value_eq_zero C D Q i hz
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul a x _ hx => exact value_mul_eq_zero Q i hx a

/-- Modulo the relations of `K̃` each element is a unique combination of the three diagrams below
the cap. -/
theorem existsUnique_combination (z : Above Q i ⊗[k] Below Q i) :
    ∃! a : Fin 3 → Above Q i, z - ∑ q : Fin 3, a q ⊗ₜ path Q trivialEnds i 2 q ∈
      relationIdeal C D Q i := by
  have h : ∀ a : Fin 3 → Above Q i, z - ∑ q : Fin 3, a q ⊗ₜ path Q trivialEnds i 2 q ∈
      relationIdeal C D Q i → ∀ q : Fin 3, aboveValue Q i (a q) =
        value Q i z (StendhalTriple.onePos (trivialEnds (I := I)) i q).kappa := fun a ha q => by
    rw [← value_sum, sub_eq_zero.1 ((map_sub _ _ _).symm.trans (value_eq_zero_of_mem C D Q i ha))]
  obtain ⟨a, ha⟩ := exists_combination C D Q i z
  exact ⟨a, ha, fun b hb => funext fun q =>
    aboveValue_injective Q i ((h b hb q).trans (h a ha q).symm)⟩

end Relations

end FurtherTheory.WebsterTrivialCap
