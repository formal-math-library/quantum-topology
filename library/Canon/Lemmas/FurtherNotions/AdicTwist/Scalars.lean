/-
Completed tensor powers of an algebra, reduced modulo a power of the ideal.
-/
import Canon.Lemmas.Hopf.AdicQuasiBialgebra
import Mathlib.LinearAlgebra.TensorProduct.Quotient

/-!
# Completed tensor powers modulo a power of the ideal

Let `I` be an ideal of a commutative ring `k`, and let `R` be a commutative `k`-algebra in which
`Iⁿ` becomes zero, such as `k ⧸ Iⁿ`. The `I`-adic completion of a `k`-algebra `S` has a reduction
to the `R`-algebra `R ⊗ S` (`FurtherNotions.AdicTwist.reduce`), and an element of the completion is
determined by its reductions to the algebras `(k ⧸ Iⁿ) ⊗ S` (`FurtherNotions.AdicTwist.reduce_ext`).

For an algebra `H`, the reductions of the completed tensor powers of `H` are the tensor powers of
`R ⊗ H` over `R`: this file gives the isomorphisms for two, three and four factors and shows that
they carry the operations `1 ⊗ x`, `x ⊗ 1`, `(Δ ⊗ id) x` and `(id ⊗ Δ) x` of the completed tensor
powers to those over `R`.
-/

open scoped TensorProduct

open AdicAlgebra

set_option maxSynthPendingDepth 3

namespace FurtherNotions.AdicTwist

noncomputable section

variable {k : Type*} [CommRing k] {I : Ideal k} {n : ℕ} (R : Type*) [CommRing R] [Algebra k R]
  (hR : ∀ r ∈ I ^ n, algebraMap k R r = 0)

section Reduce

variable {S T : Type*} [Ring S] [Algebra k S] [Ring T] [Algebra k T]

include hR in
/-- The elements of `Iⁿ S` become zero in `R ⊗ S`. -/
theorem includeRight_eq_zero : ∀ a ∈ powIdeal I S n,
    (Algebra.TensorProduct.includeRight : S →ₐ[k] R ⊗[k] S) a = 0 := by
  intro a ha
  refine Submodule.span_induction (p := fun x _ =>
    (Algebra.TensorProduct.includeRight : S →ₐ[k] R ⊗[k] S) x = 0) ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨r, hr, rfl⟩
    rw [AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply, hR r hr, TensorProduct.zero_tmul]
  · exact map_zero _
  · intro x y _ _ hx hy
    rw [map_add, hx, hy, add_zero]
  · intro c x _ hx
    rw [smul_eq_mul, map_mul, hx, mul_zero]

/-- The reduction of the `I`-adic completion of `S` to `R ⊗ S`, for a `k`-algebra `R` in which
`Iⁿ` becomes zero: an element of the completion has a class modulo `Iⁿ S`, which goes to
`R ⊗ S`. -/
def reduce : completion I S →ₐ[k] R ⊗[k] S :=
  (Ideal.Quotient.liftₐ (powIdeal I S n) Algebra.TensorProduct.includeRight
    (includeRight_eq_zero R hR)).comp
      ((Pi.evalAlgHom k (fun n => S ⧸ powIdeal I S n) n).comp (completion I S).val)

/-- The reduction of an element of the completion whose class modulo `Iⁿ S` is the class of `s`
is `1 ⊗ s`. -/
theorem reduce_apply_mk (x : completion I S) (s : S) (h : x.1 n = Ideal.Quotient.mk _ s) :
    reduce R hR x = 1 ⊗ₜ s :=
  congrArg (Ideal.Quotient.liftₐ (powIdeal I S n) Algebra.TensorProduct.includeRight
    (includeRight_eq_zero R hR)) h

/-- The reduction of an element `s` of `S` is `1 ⊗ s`. -/
@[simp]
theorem reduce_of (s : S) : reduce R hR (of I S s) = 1 ⊗ₜ s :=
  reduce_apply_mk R hR _ s rfl

/-- The extension of scalars to `R` of an algebra map from `S` to the completion of `T`. -/
def extendScalars (g : S →ₐ[k] completion I T) : R ⊗[k] S →ₐ[R] R ⊗[k] T :=
  Algebra.TensorProduct.lift (Algebra.ofId R (R ⊗[k] T)) ((reduce R hR).comp g)
    fun r s => Algebra.commute_algebraMap_left r ((reduce R hR).comp g s)

/-- The extension of scalars of `g` sends `r ⊗ s` to `r` times the reduction of `g s`. -/
@[simp]
theorem extendScalars_tmul (g : S →ₐ[k] completion I T) (r : R) (s : S) :
    extendScalars R hR g (r ⊗ₜ s) = r • reduce R hR (g s) := by
  rw [Algebra.smul_def]
  exact Algebra.TensorProduct.lift_tmul _ _ _ _ _

/-- The reduction carries the extension of `g` to the completion of `S` to the extension of
scalars of `g`. -/
theorem reduce_extend (g : S →ₐ[k] completion I T) (x : completion I S) :
    reduce R hR (extend I g x) = extendScalars R hR g (reduce R hR x) := by
  obtain ⟨s, hs⟩ := exists_apply_eq_mk I S x n
  obtain ⟨t, ht⟩ := exists_apply_eq_mk I T (g s) n
  rw [reduce_apply_mk R hR x s hs, extendScalars_tmul, one_smul, reduce_apply_mk R hR (g s) t ht]
  exact reduce_apply_mk R hR _ t ((extend_apply_mk I g x n s hs).trans ht)

/-- The extension of scalars of a map of algebras, followed by the map to the completion, is the
usual one. -/
theorem extendScalars_of (f : S →ₐ[k] T) : extendScalars R hR ((of I T).comp f) =
    Algebra.TensorProduct.map (AlgHom.id R R) f := by
  ext s
  simp

/-- The extension of scalars of the map from `S` to its completion is the identity. -/
theorem extendScalars_of_self : extendScalars R hR (of I S) = AlgHom.id R (R ⊗[k] S) := by
  ext s
  simp

/-- The reduction is natural for the maps between completions that come from algebra maps. -/
theorem reduce_map (f : S →ₐ[k] T) (x : completion I S) :
    reduce R hR (map I f x) = Algebra.TensorProduct.map (AlgHom.id R R) f (reduce R hR x) := by
  rw [map, reduce_extend, extendScalars_of]

end Reduce

section Quotient

variable {S : Type*} [Ring S] [Algebra k S]

/-- The ideal `Iⁿ` becomes zero in `k ⧸ Iⁿ`. -/
theorem quotient_eq_zero (I : Ideal k) (n : ℕ) : ∀ r ∈ I ^ n, algebraMap k (k ⧸ I ^ n) r = 0 :=
  fun _ hr => Ideal.Quotient.eq_zero_iff_mem.2 hr

/-- Elements of the completion of `S` are equal if their reductions to `(k ⧸ Iⁿ) ⊗ S` are equal
for all `n`. -/
theorem reduce_ext {x y : completion I S}
    (h : ∀ n, reduce (k ⧸ I ^ n) (quotient_eq_zero I n) x =
      reduce (k ⧸ I ^ n) (quotient_eq_zero I n) y) : x = y := by
  refine completion_ext I S fun n => ?_
  obtain ⟨s, hs⟩ := exists_apply_eq_mk I S x n
  obtain ⟨t, ht⟩ := exists_apply_eq_mk I S y n
  have e := h n
  rw [reduce_apply_mk _ _ x s hs, reduce_apply_mk _ _ y t ht] at e
  have e' := congrArg (TensorProduct.quotTensorEquivQuotSMul S (I ^ n)) e
  rw [TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul,
    TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, Submodule.Quotient.eq,
    ← restrictScalars_powIdeal] at e'
  rw [hs, ht, Ideal.Quotient.eq]
  exact e'

end Quotient

section Split

variable (S T : Type*) [Ring S] [Algebra k S] [Ring T] [Algebra k T]

/-- The algebra map from `S ⊗ T` to `(R ⊗ S) ⊗ (R ⊗ T)`, over `R`, that sends `s ⊗ t` to
`(1 ⊗ s) ⊗ (1 ⊗ t)`. -/
def splitHom : S ⊗[k] T →ₐ[k] (R ⊗[k] S) ⊗[R] (R ⊗[k] T) :=
  Algebra.TensorProduct.lift
    (((Algebra.TensorProduct.includeLeft :
      R ⊗[k] S →ₐ[R] (R ⊗[k] S) ⊗[R] (R ⊗[k] T)).restrictScalars k).comp
        Algebra.TensorProduct.includeRight)
    (((Algebra.TensorProduct.includeRight :
      R ⊗[k] T →ₐ[R] (R ⊗[k] S) ⊗[R] (R ⊗[k] T)).restrictScalars k).comp
        Algebra.TensorProduct.includeRight)
    fun s t => by
      change _ * _ = _ * _
      simp

/-- The value of `splitHom` at `s ⊗ t`. -/
theorem splitHom_tmul (s : S) (t : T) :
    splitHom R S T (s ⊗ₜ[k] t) = ((1 : R) ⊗ₜ[k] s) ⊗ₜ[R] ((1 : R) ⊗ₜ[k] t) := by
  refine (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans ?_
  simp

/-- The extension of `splitHom` to `R ⊗ (S ⊗ T)`, linear over `R`. -/
def splitLift : R ⊗[k] (S ⊗[k] T) →ₐ[R] (R ⊗[k] S) ⊗[R] (R ⊗[k] T) :=
  Algebra.TensorProduct.lift (Algebra.ofId R _) (splitHom R S T)
    fun r s => Algebra.commute_algebraMap_left r (splitHom R S T s)

/-- The value of `splitLift` at `r ⊗ x`. -/
theorem splitLift_tmul (r : R) (x : S ⊗[k] T) :
    splitLift R S T (r ⊗ₜ[k] x) = r • splitHom R S T x :=
  (Algebra.TensorProduct.lift_tmul (Algebra.ofId R ((R ⊗[k] S) ⊗[R] (R ⊗[k] T))) (splitHom R S T)
    (fun r s => Algebra.commute_algebraMap_left r (splitHom R S T s)) r x).trans
    (Algebra.smul_def r (splitHom R S T x)).symm

/-- The map `splitLift` is Mathlib's isomorphism of modules. -/
theorem splitLift_eq (x : R ⊗[k] (S ⊗[k] T)) :
    splitLift R S T x = TensorProduct.AlgebraTensorModule.distribBaseChange k R S T x := by
  induction x with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy, map_add]
  | tmul r x =>
    induction x with
    | zero => simp
    | add x y hx hy => rw [TensorProduct.tmul_add, map_add, hx, hy, map_add]
    | tmul s t =>
      rw [splitLift_tmul, splitHom_tmul,
        TensorProduct.AlgebraTensorModule.distribBaseChange_tmul, TensorProduct.smul_tmul',
        TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- Extension of scalars commutes with the tensor product of two algebras:
`R ⊗ (S ⊗ T)` is `(R ⊗ S) ⊗ (R ⊗ T)`, over `R`. -/
def split : R ⊗[k] (S ⊗[k] T) ≃ₐ[R] (R ⊗[k] S) ⊗[R] (R ⊗[k] T) :=
  AlgEquiv.ofBijective (splitLift R S T) <| by
    rw [funext (splitLift_eq R S T)]
    exact (TensorProduct.AlgebraTensorModule.distribBaseChange k R S T).bijective

/-- The isomorphism `split` sends `r ⊗ (s ⊗ t)` to `(r ⊗ s) ⊗ (1 ⊗ t)`. -/
@[simp]
theorem split_tmul (r : R) (s : S) (t : T) :
    split R S T (r ⊗ₜ[k] (s ⊗ₜ[k] t)) = (r ⊗ₜ[k] s) ⊗ₜ[R] ((1 : R) ⊗ₜ[k] t) :=
  splitLift_eq R S T (r ⊗ₜ[k] (s ⊗ₜ[k] t))

end Split

section Naturality

variable {S T S' T' : Type*} [Ring S] [Algebra k S] [Ring T] [Algebra k T] [Ring S'] [Algebra k S']
  [Ring T'] [Algebra k T']

/-- In `R ⊗ S` the scalar `r` can be taken out of `r ⊗ s`. -/
theorem tmul_eq_smul (r : R) (s : S) : (r ⊗ₜ[k] s : R ⊗[k] S) = r • (1 : R) ⊗ₜ[k] s := by
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- The isomorphism `split` carries the extension of scalars of `s ↦ s ⊗ 1` to
`u ↦ u ⊗ 1`. -/
theorem split_map_includeLeft (u : R ⊗[k] S) :
    split R S T (Algebra.TensorProduct.map (AlgHom.id R R) Algebra.TensorProduct.includeLeft u) =
      u ⊗ₜ[R] (1 : R ⊗[k] T) := by
  induction u with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add, hu, hv, TensorProduct.add_tmul]
  | tmul r s => simp [Algebra.TensorProduct.one_def]

/-- The isomorphism `split` carries the extension of scalars of `t ↦ 1 ⊗ t` to
`v ↦ 1 ⊗ v`. -/
theorem split_map_includeRight (v : R ⊗[k] T) :
    split R S T (Algebra.TensorProduct.map (AlgHom.id R R) Algebra.TensorProduct.includeRight v) =
      (1 : R ⊗[k] S) ⊗ₜ[R] v := by
  induction v with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add, hu, hv, TensorProduct.tmul_add]
  | tmul r t =>
    rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.includeRight_apply, split_tmul,
      Algebra.TensorProduct.one_def, AlgHom.id_apply, tmul_eq_smul R r (1 : S),
      TensorProduct.smul_tmul, ← tmul_eq_smul]

/-- The reduction of a tensor product of two maps, taken between completions, is the tensor
product of their extensions of scalars. -/
theorem split_reduce_tensorMap (f : S →ₐ[k] completion I S') (g : T →ₐ[k] completion I T')
    (x : completion I (S ⊗[k] T)) :
    split R S' T' (reduce R hR (tensorMap I f g x)) =
      Algebra.TensorProduct.map (extendScalars R hR f) (extendScalars R hR g)
        (split R S T (reduce R hR x)) := by
  obtain ⟨y, hy⟩ := exists_apply_eq_mk I _ x n
  rw [reduce_apply_mk R hR x y hy, tensorMap, reduce_extend, reduce_apply_mk R hR x y hy,
    extendScalars_tmul, one_smul]
  clear hy
  induction y with
  | zero => simp
  | add y z hy hz => rw [map_add, map_add, map_add, hy, hz, TensorProduct.tmul_add, map_add,
      map_add]
  | tmul s t =>
    rw [Algebra.TensorProduct.lift_tmul, map_mul, map_mul, AlgHom.comp_apply, AlgHom.comp_apply,
      reduce_map, reduce_map, split_map_includeLeft, split_map_includeRight,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, split_tmul,
      Algebra.TensorProduct.map_tmul, extendScalars_tmul, extendScalars_tmul, one_smul, one_smul]

end Naturality

section Cube

variable {S H : Type*} [Ring S] [Algebra k S] [Ring H] [Algebra k H]

variable (S H) in
/-- Extension of scalars commutes with the tensor product of three algebras, the last two of
which are `H`. -/
def splitThree : R ⊗[k] ((S ⊗[k] H) ⊗[k] H) ≃ₐ[R]
    ((R ⊗[k] S) ⊗[R] (R ⊗[k] H)) ⊗[R] (R ⊗[k] H) :=
  (split R (S ⊗[k] H) H).trans (Algebra.TensorProduct.congr (split R S H) AlgEquiv.refl)

/-- The isomorphism `splitThree` splits off the last factor first. -/
theorem splitThree_apply (y : R ⊗[k] ((S ⊗[k] H) ⊗[k] H)) :
    splitThree R S H y = Algebra.TensorProduct.map (split (k := k) R S H).toAlgHom
      (AlgHom.id R (R ⊗[k] H)) (split R (S ⊗[k] H) H y) :=
  rfl

/-- The isomorphism `splitThree` sends `r ⊗ ((s ⊗ a) ⊗ b)` to
`((r ⊗ s) ⊗ (1 ⊗ a)) ⊗ (1 ⊗ b)`. -/
theorem splitThree_tmul (r : R) (s : S) (a b : H) :
    splitThree R S H (r ⊗ₜ[k] ((s ⊗ₜ[k] a) ⊗ₜ[k] b)) =
      ((r ⊗ₜ[k] s) ⊗ₜ[R] ((1 : R) ⊗ₜ[k] a)) ⊗ₜ[R] ((1 : R) ⊗ₜ[k] b) := by
  simp [splitThree]

/-- The isomorphism `splitThree` is compatible with the change of brackets. -/
theorem splitThree_assoc (y : R ⊗[k] (S ⊗[k] (H ⊗[k] H))) :
    splitThree R S H (Algebra.TensorProduct.map (AlgHom.id R R)
      (Algebra.TensorProduct.assoc k k k S H H).symm.toAlgHom y) =
    (Algebra.TensorProduct.assoc R R R (R ⊗[k] S) (R ⊗[k] H) (R ⊗[k] H)).symm
      (Algebra.TensorProduct.map (AlgHom.id R _) (split (k := k) R H H).toAlgHom
        (split R S (H ⊗[k] H) y)) := by
  induction y with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r y =>
    induction y with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul s y =>
      induction y with
      | zero => simp
      | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
      | tmul a b =>
        rw [split_tmul, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]
        refine (splitThree_tmul R r s a b).trans ?_
        have h : (split (k := k) R H H).toAlgHom ((1 : R) ⊗ₜ[k] (a ⊗ₜ[k] b)) =
          ((1 : R) ⊗ₜ[k] a) ⊗ₜ[R] ((1 : R) ⊗ₜ[k] b) := split_tmul R H H 1 a b
        rw [h]
        rfl

/-- The isomorphism `splitThree` carries the extension of scalars of `y ↦ y ⊗ 1` to
`z ↦ z ⊗ 1`. -/
theorem splitThree_includeLeft (y : R ⊗[k] (H ⊗[k] H)) :
    splitThree R H H (Algebra.TensorProduct.map (AlgHom.id R R) Algebra.TensorProduct.includeLeft
      y) = split R H H y ⊗ₜ[R] (1 : R ⊗[k] H) := by
  rw [splitThree_apply, split_map_includeLeft]
  rfl

/-- The isomorphism `splitThree` carries the extension of scalars of `y ↦ 1 ⊗ y` to
`z ↦ 1 ⊗ z`. -/
theorem splitThree_includeRight (y : R ⊗[k] (H ⊗[k] H)) :
    splitThree R H H (Algebra.TensorProduct.map (AlgHom.id R R) (Algebra.TensorProduct.map
      (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H)) y) =
      Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight :
        R ⊗[k] H →ₐ[R] (R ⊗[k] H) ⊗[R] (R ⊗[k] H)) (AlgHom.id R _) (split R H H y) := by
  induction y with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r y =>
    induction y with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul a b =>
      refine (splitThree_tmul R r (1 : H) a b).trans ?_
      rw [split_tmul, Algebra.TensorProduct.map_tmul, tmul_eq_smul R r (1 : H),
        tmul_eq_smul R r a, TensorProduct.smul_tmul]
      rfl

end Cube

section Comultiplication

variable {S H : Type*} [Ring S] [Algebra k S] [Ring H] [Algebra k H]
  (Δ : H →ₐ[k] completion I (H ⊗[k] H))

/-- The comultiplication of `R ⊗ H` over `R` that a comultiplication `Δ` of `H` with values in
the completion of `H ⊗ H` gives by extension of scalars. -/
def comulScalars : R ⊗[k] H →ₐ[R] (R ⊗[k] H) ⊗[R] (R ⊗[k] H) :=
  (split (k := k) R H H).toAlgHom.comp (extendScalars R hR Δ)

/-- The value of `comulScalars` at `r ⊗ h` is `r` times the reduction of `Δ h`. -/
theorem comulScalars_tmul (r : R) (h : H) :
    comulScalars R hR Δ (r ⊗ₜ[k] h) = r • split R H H (reduce R hR (Δ h)) := by
  change split R H H (extendScalars R hR Δ (r ⊗ₜ[k] h)) = _
  rw [extendScalars_tmul, map_smul]

/-- The reduction of `(id ⊗ Δ) x`, for `x` in the completion of `S ⊗ H`. -/
theorem splitThree_comulRight (x : completion I (S ⊗[k] H)) :
    splitThree R S H (reduce R hR (comulRight I S Δ x)) =
      Hopf.comulLast (R ⊗[k] S) (comulScalars R hR Δ) (split R S H (reduce R hR x)) := by
  rw [comulRight, AlgHom.comp_apply, reduce_map, splitThree_assoc, split_reduce_tensorMap,
    extendScalars_of_self]
  generalize split R S H (reduce R hR x) = z
  refine congrArg (Algebra.TensorProduct.assoc R R R (R ⊗[k] S) (R ⊗[k] H) (R ⊗[k] H)).symm ?_
  induction z with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  | tmul a b => rfl

/-- The reduction of `(Δ ⊗ id) x`, for `x` in the completion of `H ⊗ H`. -/
theorem splitThree_comulLeft (x : completion I (H ⊗[k] H)) :
    splitThree R H H (reduce R hR (comulLeft I Δ x)) =
      Algebra.TensorProduct.map (comulScalars R hR Δ) (AlgHom.id R _)
        (split R H H (reduce R hR x)) := by
  rw [comulLeft, splitThree_apply, split_reduce_tensorMap, extendScalars_of_self]
  generalize split R H H (reduce R hR x) = z
  induction z with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  | tmul a b => rfl

end Comultiplication

section FourthPower

variable {H : Type*} [Ring H] [Algebra k H]

variable (H) in
/-- Extension of scalars commutes with the fourth tensor power. -/
def splitFour : R ⊗[k] (((H ⊗[k] H) ⊗[k] H) ⊗[k] H) ≃ₐ[R]
    (((R ⊗[k] H) ⊗[R] (R ⊗[k] H)) ⊗[R] (R ⊗[k] H)) ⊗[R] (R ⊗[k] H) :=
  (splitThree R (H ⊗[k] H) H).trans (Algebra.TensorProduct.congr
    (Algebra.TensorProduct.congr (split R H H) AlgEquiv.refl) AlgEquiv.refl)

/-- The isomorphism `splitFour` splits off the last two factors first. -/
theorem splitFour_apply (y : R ⊗[k] (((H ⊗[k] H) ⊗[k] H) ⊗[k] H)) :
    splitFour R H y = Algebra.TensorProduct.map (Algebra.TensorProduct.map
      (split (k := k) R H H).toAlgHom (AlgHom.id R (R ⊗[k] H))) (AlgHom.id R (R ⊗[k] H))
      (splitThree R (H ⊗[k] H) H y) :=
  rfl

/-- The isomorphism `splitFour`, with the last factor split off alone. -/
theorem splitFour_eq (y : R ⊗[k] (((H ⊗[k] H) ⊗[k] H) ⊗[k] H)) :
    splitFour R H y = Algebra.TensorProduct.map (splitThree (k := k) R H H).toAlgHom
      (AlgHom.id R (R ⊗[k] H)) (split R ((H ⊗[k] H) ⊗[k] H) H y) := by
  rw [splitFour_apply, splitThree_apply]
  generalize split R ((H ⊗[k] H) ⊗[k] H) H y = z
  induction z with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  | tmul a b => rfl

/-- The isomorphism `splitFour` carries the extension of scalars of `y ↦ y ⊗ 1` to
`z ↦ z ⊗ 1`. -/
theorem splitFour_includeLeft (y : R ⊗[k] ((H ⊗[k] H) ⊗[k] H)) :
    splitFour R H (Algebra.TensorProduct.map (AlgHom.id R R) Algebra.TensorProduct.includeLeft y) =
      splitThree R H H y ⊗ₜ[R] (1 : R ⊗[k] H) := by
  rw [splitFour_eq, split_map_includeLeft]
  rfl

/-- The isomorphism `splitFour` carries the extension of scalars of `y ↦ 1 ⊗ y` to
`z ↦ 1 ⊗ z`. -/
theorem splitFour_includeRight (y : R ⊗[k] ((H ⊗[k] H) ⊗[k] H)) :
    splitFour R H (Algebra.TensorProduct.map (AlgHom.id R R)
      (Algebra.TensorProduct.map (Algebra.TensorProduct.map
        (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H))
        (AlgHom.id k H)) y) =
      Algebra.TensorProduct.map (Algebra.TensorProduct.map
        (Algebra.TensorProduct.includeRight : R ⊗[k] H →ₐ[R] (R ⊗[k] H) ⊗[R] (R ⊗[k] H))
          (AlgHom.id R _)) (AlgHom.id R _) (splitThree R H H y) := by
  induction y with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r y =>
    induction y with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul y c =>
      rw [splitFour_eq, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
        split_tmul, splitThree_apply, split_tmul]
      exact congrArg (· ⊗ₜ[R] ((1 : R) ⊗ₜ[k] c)) (splitThree_includeRight R (r ⊗ₜ[k] y))

variable (Δ : H →ₐ[k] completion I (H ⊗[k] H))

/-- The reduction of `(id ⊗ id ⊗ Δ) x`, for `x` in the completed tensor cube. -/
theorem splitFour_comulRight (x : completion I ((H ⊗[k] H) ⊗[k] H)) :
    splitFour R H (reduce R hR (comulRight I (H ⊗[k] H) Δ x)) =
      Hopf.comulLast ((R ⊗[k] H) ⊗[R] (R ⊗[k] H)) (comulScalars R hR Δ)
        (splitThree R H H (reduce R hR x)) := by
  rw [splitFour_apply, splitThree_comulRight]
  exact Hopf.map_map_comulLast (comulScalars R hR Δ) (split (k := k) R H H).toAlgHom _

/-- The reduction of `(f ⊗ id) x`, for `x` in the completed tensor cube and a map `f` from the
tensor square to the completed tensor cube whose reduction is `F`. -/
theorem splitFour_tensorMap (f : H ⊗[k] H →ₐ[k] completion I ((H ⊗[k] H) ⊗[k] H))
    (F : (R ⊗[k] H) ⊗[R] (R ⊗[k] H) →ₐ[R] ((R ⊗[k] H) ⊗[R] (R ⊗[k] H)) ⊗[R] (R ⊗[k] H))
    (h : ∀ y, splitThree R H H (reduce R hR (f y)) = F (split R H H (1 ⊗ₜ y)))
    (x : completion I ((H ⊗[k] H) ⊗[k] H)) :
    splitFour R H (reduce R hR (tensorMap I f (of I H) x)) =
      Algebra.TensorProduct.map F (AlgHom.id R _) (splitThree R H H (reduce R hR x)) := by
  rw [splitFour_eq, split_reduce_tensorMap, extendScalars_of_self, splitThree_apply]
  generalize split R (H ⊗[k] H) H (reduce R hR x) = z
  induction z with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    refine congrArg (· ⊗ₜ[R] b) ?_
    induction a with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul r y =>
      have e : extendScalars R hR f (1 ⊗ₜ[k] y) = reduce R hR (f y) := by
        rw [extendScalars_tmul, one_smul]
      rw [tmul_eq_smul R r y]
      simp only [map_smul]
      exact congrArg (r • ·) ((congrArg (splitThree R H H) e).trans (h y))

/-- The reduction of `(Δ ⊗ id ⊗ id) x`, for `x` in the completed tensor cube. -/
theorem splitFour_comulLeft (x : completion I ((H ⊗[k] H) ⊗[k] H)) :
    splitFour R H (reduce R hR (tensorMap I ((comulLeft I Δ).comp (of I (H ⊗[k] H))) (of I H) x)) =
      Algebra.TensorProduct.map (Algebra.TensorProduct.map (comulScalars R hR Δ) (AlgHom.id R _))
        (AlgHom.id R _) (splitThree R H H (reduce R hR x)) :=
  splitFour_tensorMap R hR ((comulLeft I Δ).comp (of I (H ⊗[k] H)))
    (Algebra.TensorProduct.map (comulScalars R hR Δ) (AlgHom.id R _)) (fun y => by
      rw [AlgHom.comp_apply, splitThree_comulLeft, reduce_of]) x

/-- The reduction of `(id ⊗ Δ ⊗ id) x`, for `x` in the completed tensor cube. -/
theorem splitFour_comulMiddle (x : completion I ((H ⊗[k] H) ⊗[k] H)) :
    splitFour R H (reduce R hR (tensorMap I ((comulRight I H Δ).comp (of I (H ⊗[k] H)))
      (of I H) x)) =
      Algebra.TensorProduct.map (Hopf.comulLast (R ⊗[k] H) (comulScalars R hR Δ)) (AlgHom.id R _)
        (splitThree R H H (reduce R hR x)) :=
  splitFour_tensorMap R hR ((comulRight I H Δ).comp (of I (H ⊗[k] H)))
    (Hopf.comulLast (R ⊗[k] H) (comulScalars R hR Δ)) (fun y => by
      rw [AlgHom.comp_apply, splitThree_comulRight, reduce_of]) x

end FourthPower

end

end FurtherNotions.AdicTwist
