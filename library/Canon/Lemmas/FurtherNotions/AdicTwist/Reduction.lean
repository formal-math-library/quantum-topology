/-
Twists in a completed tensor product as compatible families of algebraic twists.
-/
import Canon.Hopf.TwistedQuasiBialgebra
import Canon.Lemmas.FurtherNotions.AdicTwist.Scalars

/-!
# Twists in a completed tensor product

Let `I` be an ideal of a commutative ring `k`, for example `(ℏ)` in `K⟦ℏ⟧`, and let `Q` be a
quasi-bialgebra structure on a `k`-algebra `H` for the `I`-adically completed tensor product.
Modulo `Iⁿ` completed tensor products are algebraic ones, so that `Q` reduces to a quasi-bialgebra
on `(k ⧸ Iⁿ) ⊗ H` over `k ⧸ Iⁿ` (`FurtherNotions.AdicTwist.reduction`).

This file shows that the twists of `Q` in the completed tensor product and the twists of
quasi-bialgebras for the algebraic tensor product determine each other:

* `FurtherNotions.AdicTwist.isTwist_iff`: an invertible element `J` of the completion of `H ⊗ H`
  is a twist for `Q` exactly when its reduction modulo `Iⁿ` is a twist for the reduction of `Q`
  modulo `Iⁿ`, for every `n`;
* `FurtherNotions.AdicTwist.isTwistedBy_iff`: `Q'` is the twist of `Q` by `J` exactly when this
  holds modulo `Iⁿ` for every `n`.
-/

open scoped TensorProduct

open AdicAlgebra Hopf

set_option maxSynthPendingDepth 3

namespace FurtherNotions.AdicTwist

noncomputable section

variable {k : Type*} [CommRing k] {I : Ideal k}

section Reduction

variable {n : ℕ} (R : Type*) [CommRing R] [Algebra k R] (hR : ∀ r ∈ I ^ n, algebraMap k R r = 0)
  {H : Type*} [Ring H] [Algebra k H]

/-- The counit of `R ⊗ H` over `R` that a counit of `H` gives by extension of scalars. -/
def counitScalars (ε : H →ₐ[k] k) : R ⊗[k] H →ₐ[R] R :=
  Algebra.TensorProduct.lift (AlgHom.id R R) ((Algebra.ofId k R).comp ε) fun _ _ => Commute.all _ _

/-- The value of `counitScalars` at `r ⊗ h`. -/
theorem counitScalars_tmul (ε : H →ₐ[k] k) (r : R) (h : H) :
    counitScalars R ε (r ⊗ₜ[k] h) = r * algebraMap k R (ε h) :=
  Algebra.TensorProduct.lift_tmul _ _ _ r h

/-- The counit applied to the first factor commutes with extension of scalars. -/
theorem lid_counitScalars (ε : H →ₐ[k] k) (y : R ⊗[k] (H ⊗[k] H)) :
    Algebra.TensorProduct.lid R (R ⊗[k] H)
      (Algebra.TensorProduct.map (counitScalars R ε) (AlgHom.id R _) (split R H H y)) =
    Algebra.TensorProduct.map (AlgHom.id R R) ((Algebra.TensorProduct.lid k H).toAlgHom.comp
      (Algebra.TensorProduct.map ε (AlgHom.id k H))) y := by
  induction y with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r y =>
    induction y with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul a b =>
      rw [split_tmul, Algebra.TensorProduct.map_tmul, counitScalars_tmul,
        Algebra.TensorProduct.lid_tmul, AlgHom.id_apply, Algebra.TensorProduct.map_tmul,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      change _ = r ⊗ₜ[k] Algebra.TensorProduct.lid k H (ε a ⊗ₜ[k] b)
      rw [Algebra.TensorProduct.lid_tmul, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm]

/-- The counit applied to the last factor commutes with extension of scalars. -/
theorem rid_counitScalars (ε : H →ₐ[k] k) (y : R ⊗[k] (H ⊗[k] H)) :
    Algebra.TensorProduct.rid R R (R ⊗[k] H)
      (Algebra.TensorProduct.map (AlgHom.id R _) (counitScalars R ε) (split R H H y)) =
    Algebra.TensorProduct.map (AlgHom.id R R) ((Algebra.TensorProduct.rid k k H).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k H) ε)) y := by
  induction y with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r y =>
    induction y with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul a b =>
      rw [split_tmul, Algebra.TensorProduct.map_tmul, counitScalars_tmul,
        Algebra.TensorProduct.rid_tmul, AlgHom.id_apply, Algebra.TensorProduct.map_tmul, one_mul,
        TensorProduct.smul_tmul', smul_eq_mul]
      change _ = r ⊗ₜ[k] Algebra.TensorProduct.rid k k H (a ⊗ₜ[k] ε b)
      rw [Algebra.TensorProduct.rid_tmul, ← TensorProduct.smul_tmul, Algebra.smul_def]

/-- The counit applied to the middle factor commutes with extension of scalars. -/
theorem map_rid_counitScalars (ε : H →ₐ[k] k) (y : R ⊗[k] ((H ⊗[k] H) ⊗[k] H)) :
    Algebra.TensorProduct.map ((Algebra.TensorProduct.rid R R (R ⊗[k] H)).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id R _) (counitScalars R ε))) (AlgHom.id R _)
        (splitThree R H H y) =
    split R H H (Algebra.TensorProduct.map (AlgHom.id R R) (Algebra.TensorProduct.map
      ((Algebra.TensorProduct.rid k k H).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id k H) ε)) (AlgHom.id k H)) y) := by
  induction y with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r y =>
    induction y with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul y c =>
      rw [splitThree_apply, split_tmul, Algebra.TensorProduct.map_tmul,
        Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
        Algebra.TensorProduct.map_tmul, split_tmul]
      exact congrArg (· ⊗ₜ[R] ((1 : R) ⊗ₜ[k] c)) (rid_counitScalars R ε (r ⊗ₜ[k] y))

variable (H) in
/-- The reduction of the completion of `H ⊗ H` to the tensor square of `R ⊗ H` over `R`. -/
def reduceTwo : completion I (H ⊗[k] H) →* (R ⊗[k] H) ⊗[R] (R ⊗[k] H) where
  toFun x := split R H H (reduce R hR x)
  map_one' := by rw [map_one, map_one]
  map_mul' x y := by rw [map_mul, map_mul]

variable (H) in
/-- The reduction of the completion of `(H ⊗ H) ⊗ H` to the tensor cube of `R ⊗ H` over `R`. -/
def reduceThree : completion I ((H ⊗[k] H) ⊗[k] H) →*
    ((R ⊗[k] H) ⊗[R] (R ⊗[k] H)) ⊗[R] (R ⊗[k] H) where
  toFun x := splitThree R H H (reduce R hR x)
  map_one' := by rw [map_one, map_one]
  map_mul' x y := by rw [map_mul, map_mul]

variable (H) in
/-- The reduction of the completion of the fourth tensor power of `H` to the fourth tensor power
of `R ⊗ H` over `R`. -/
def reduceFour : completion I (((H ⊗[k] H) ⊗[k] H) ⊗[k] H) →*
    (((R ⊗[k] H) ⊗[R] (R ⊗[k] H)) ⊗[R] (R ⊗[k] H)) ⊗[R] (R ⊗[k] H) where
  toFun x := splitFour R H (reduce R hR x)
  map_one' := by rw [map_one, map_one]
  map_mul' x y := by rw [map_mul, map_mul]

/-- The pentagon relation holds after extension of scalars. -/
theorem pentagon_scalars (Q : AdicQuasiBialgebra I H) :
    comulLast ((R ⊗[k] H) ⊗[R] (R ⊗[k] H)) (comulScalars R hR Q.comul)
        (reduceThree R hR H Q.associator.val) *
      Algebra.TensorProduct.map (Algebra.TensorProduct.map (comulScalars R hR Q.comul)
        (AlgHom.id R _)) (AlgHom.id R _) (reduceThree R hR H Q.associator.val) =
    Algebra.TensorProduct.map (Algebra.TensorProduct.map
        (Algebra.TensorProduct.includeRight : R ⊗[k] H →ₐ[R] (R ⊗[k] H) ⊗[R] (R ⊗[k] H))
          (AlgHom.id R _)) (AlgHom.id R _) (reduceThree R hR H Q.associator.val) *
      Algebra.TensorProduct.map (comulLast (R ⊗[k] H) (comulScalars R hR Q.comul)) (AlgHom.id R _)
        (reduceThree R hR H Q.associator.val) *
      reduceThree R hR H Q.associator.val ⊗ₜ[R] (1 : R ⊗[k] H) := by
  have e := congrArg (reduceFour R hR H) Q.pentagon
  rw [map_mul, map_mul, map_mul] at e
  have e₁ := splitFour_includeLeft R (reduce R hR Q.associator.val)
  have e₂ := splitFour_includeRight R (reduce R hR Q.associator.val)
  rw [← reduce_map] at e₁ e₂
  exact (congrArg₂ (· * ·) (splitFour_comulRight R hR Q.comul _)
    (splitFour_comulLeft R hR Q.comul _)).symm.trans (e.trans (congrArg₂ (· * ·)
      (congrArg₂ (· * ·) e₂ (splitFour_comulMiddle R hR Q.comul _)) e₁))

/-- The quasi-bialgebra over `R` on `R ⊗ H` that a quasi-bialgebra structure on `H` for the
`I`-adically completed tensor product gives by extension of scalars, for a `k`-algebra `R` in
which `Iⁿ` becomes zero. For `R = k ⧸ Iⁿ` it is the reduction modulo `Iⁿ`. -/
def reduction (Q : AdicQuasiBialgebra I H) : QuasiBialgebra R (R ⊗[k] H) where
  comul := comulScalars R hR Q.comul
  counit := counitScalars R Q.counit
  associator := Units.map (reduceThree R hR H) Q.associator
  comul_associator a := by
    induction a with
    | zero => simp
    | add x y hx hy => simp only [map_add, add_mul, mul_add, hx, hy]
    | tmul r h =>
      rw [comulScalars_tmul, map_smul, map_smul, smul_mul_assoc, mul_smul_comm,
        ← splitThree_comulRight, ← splitThree_comulLeft]
      exact congrArg (r • ·) (((reduceThree R hR H).map_mul _ _).symm.trans
        ((congrArg (reduceThree R hR H) (Q.comul_associator h)).trans
          ((reduceThree R hR H).map_mul _ _)))
  pentagon := pentagon_scalars R hR Q
  counit_comul a := by
    induction a with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul r h =>
      rw [comulScalars_tmul, map_smul, map_smul, lid_counitScalars, ← reduce_map, Q.counit_comul,
        reduce_of, tmul_eq_smul R r h]
  comul_counit a := by
    induction a with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul r h =>
      rw [comulScalars_tmul, map_smul, map_smul, rid_counitScalars, ← reduce_map, Q.comul_counit,
        reduce_of, tmul_eq_smul R r h]
  counit_associator := by
    change Algebra.TensorProduct.map _ _ (splitThree R H H (reduce R hR Q.associator.val)) = 1
    rw [map_rid_counitScalars, ← reduce_map, Q.counit_associator, map_one, map_one]

/-- The reduction of `Δ x` is the comultiplication of the reduction at `1 ⊗ x`. -/
theorem reduceTwo_comul (Q : AdicQuasiBialgebra I H) (x : H) :
    reduceTwo R hR H (Q.comul x) = (reduction R hR Q).comul (1 ⊗ₜ[k] x) :=
  ((comulScalars_tmul R hR Q.comul 1 x).trans (one_smul R _)).symm

/-- The associator of the twist of `Q` by `J`, as an invertible element of the completed tensor
cube. -/
def twistedAssociator (Q : AdicQuasiBialgebra I H) (J : (completion I (H ⊗[k] H))ˣ) :
    (completion I ((H ⊗[k] H) ⊗[k] H))ˣ :=
  (Units.map (oneTensor I H).toMonoidHom J)⁻¹ *
    (Units.map (comulRight I H Q.comul).toMonoidHom J)⁻¹ * Q.associator *
    Units.map (comulLeft I Q.comul).toMonoidHom J * Units.map (tensorOne I H).toMonoidHom J

/-- The associator of the twist reduces to the associator of the twist of the reduction. -/
theorem twistAssociator_reduction (Q : AdicQuasiBialgebra I H)
    (J : (completion I (H ⊗[k] H))ˣ) :
    (reduction R hR Q).twistAssociator (Units.map (reduceTwo R hR H) J) =
      Units.map (reduceThree R hR H) (twistedAssociator Q J) := by
  rw [twistedAssociator, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv,
    QuasiBialgebra.twistAssociator]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·)
    (congrArg (·⁻¹) (Units.ext ?_)) (congrArg (·⁻¹) (Units.ext ?_))) rfl) (Units.ext ?_))
    (Units.ext ?_)
  · exact ((congrArg (splitThree R H H) (reduce_map R hR _ J.val)).trans
      (splitThree_includeRight R _)).symm
  · exact (splitThree_comulRight R hR Q.comul J.val).symm
  · exact (splitThree_comulLeft R hR Q.comul J.val).symm
  · exact ((congrArg (splitThree R H H) (reduce_map R hR _ J.val)).trans
      (splitThree_includeLeft R _)).symm

end Reduction

section Twist

variable {H : Type*} [Ring H] [Algebra k H]

/-- Elements of the completion of `H ⊗ H` are equal if their reductions modulo `Iⁿ` are equal for
all `n`. -/
theorem eq_of_reduceTwo {x y : completion I (H ⊗[k] H)}
    (h : ∀ n, reduceTwo (k ⧸ I ^ n) (quotient_eq_zero I n) H x =
      reduceTwo (k ⧸ I ^ n) (quotient_eq_zero I n) H y) : x = y :=
  reduce_ext fun n => (split (k ⧸ I ^ n) H H).injective (h n)

/-- Elements of the completion of `(H ⊗ H) ⊗ H` are equal if their reductions modulo `Iⁿ` are
equal for all `n`. -/
theorem eq_of_reduceThree {x y : completion I ((H ⊗[k] H) ⊗[k] H)}
    (h : ∀ n, reduceThree (k ⧸ I ^ n) (quotient_eq_zero I n) H x =
      reduceThree (k ⧸ I ^ n) (quotient_eq_zero I n) H y) : x = y :=
  reduce_ext fun n => (splitThree (k ⧸ I ^ n) H H).injective (h n)

/-- **Twists in the completed tensor product.** An invertible element `J` of the completion of
`H ⊗ H` satisfies `(ε ⊗ id)(J) = 1 = (id ⊗ ε)(J)`, for the counit `ε` of a quasi-bialgebra `Q` for
the completed tensor product, exactly when its reduction modulo `Iⁿ` is a twist for the
quasi-bialgebra `Q` modulo `Iⁿ`, for every `n`. -/
theorem isTwist_iff (Q : AdicQuasiBialgebra I H) (J : (completion I (H ⊗[k] H))ˣ) :
    (map I ((Algebra.TensorProduct.lid k H).toAlgHom.comp
        (Algebra.TensorProduct.map Q.counit (AlgHom.id k H))) J.val = 1 ∧
      map I ((Algebra.TensorProduct.rid k k H).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id k H) Q.counit)) J.val = 1) ↔
    ∀ n, (reduction (k ⧸ I ^ n) (quotient_eq_zero I n) Q).IsTwist
      (Units.map (reduceTwo (k ⧸ I ^ n) (quotient_eq_zero I n) H) J) := by
  constructor
  · rintro ⟨h₁, h₂⟩ n
    refine ⟨(lid_counitScalars _ Q.counit _).trans ?_, (rid_counitScalars _ Q.counit _).trans ?_⟩
    · rw [← reduce_map, h₁, map_one]
    · rw [← reduce_map, h₂, map_one]
  · intro h
    refine ⟨reduce_ext fun n => ?_, reduce_ext fun n => ?_⟩
    · rw [reduce_map, ← lid_counitScalars, map_one]
      exact (h n).1
    · rw [reduce_map, ← rid_counitScalars, map_one]
      exact (h n).2

/-- **Twisted quasi-bialgebras for the completed tensor product.** Let `Q` and `Q'` be
quasi-bialgebras for the completed tensor product, on the same algebra and with the same counit.
Then `Q'` is the twist of `Q` by `J` exactly when, for every `n`, the quasi-bialgebra `Q'` modulo
`Iⁿ` is the twist of `Q` modulo `Iⁿ` by the reduction of `J`. -/
theorem isTwistedBy_iff (Q Q' : AdicQuasiBialgebra I H) (hε : Q'.counit = Q.counit)
    (J : (completion I (H ⊗[k] H))ˣ) :
    Q.IsTwistedBy J Q'.comul Q'.associator.val ↔
    ∀ n, (reduction (k ⧸ I ^ n) (quotient_eq_zero I n) Q).IsTwistBy
      (Units.map (reduceTwo (k ⧸ I ^ n) (quotient_eq_zero I n) H) J)
      (reduction (k ⧸ I ^ n) (quotient_eq_zero I n) Q') := by
  constructor
  · intro h n
    refine ⟨(isTwist_iff Q J).1 ⟨h.counit_left, h.counit_right⟩ n,
      congrArg (counitScalars (k ⧸ I ^ n)) hε, fun x => ?_, ?_⟩
    · induction x with
      | zero => simp
      | add x y hx hy => simp only [map_add, mul_add, add_mul, hx, hy]
      | tmul r x =>
        refine (comulScalars_tmul _ _ Q'.comul r x).trans
          (.trans ?_ (congrArg (fun y => _ * y * _) (comulScalars_tmul _ _ Q.comul r x)).symm)
        rw [mul_smul_comm, smul_mul_assoc]
        refine congrArg (r • ·)
          ((congrArg (reduceTwo (k ⧸ I ^ n) (quotient_eq_zero I n) H) (h.comul x)).trans ?_)
        rw [map_mul, map_mul]
        rfl
    · refine (Units.ext ?_ : _ = Units.map _ (twistedAssociator Q J)).trans
        (twistAssociator_reduction _ _ Q J).symm
      exact congrArg (reduceThree (k ⧸ I ^ n) (quotient_eq_zero I n) H) h.associator
  · intro h
    have hJ := (isTwist_iff Q J).2 fun n => (h n).1
    refine ⟨hJ.1, hJ.2, fun x => eq_of_reduceTwo fun n => ?_, eq_of_reduceThree fun n => ?_⟩
    · refine (reduceTwo_comul _ _ Q' x).trans (((h n).2.2.1 (1 ⊗ₜ[k] x)).trans ?_)
      rw [map_mul, map_mul, reduceTwo_comul _ _ Q x]
      rfl
    · exact congrArg Units.val ((h n).2.2.2.trans (twistAssociator_reduction _ _ Q J))

end Twist

end

end FurtherNotions.AdicTwist
