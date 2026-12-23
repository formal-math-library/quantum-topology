/-
The operator of two diagrams side by side is the juxtaposition of their operators.
-/
import Canon.KLR.ParabolicInclusion
import Canon.Lemmas.KLR.Positivity.OperatorsIso
import Canon.Lemmas.LinearAlgebra.TensorGrading
import Canon.Lemmas.QuantumGroup.Positivity.Objects.Laws

/-!
# Juxtapositions of operators and the parabolic inclusion

`R(ν)` acts on families of polynomials in the variables of the strands.  Two diagrams side by side
act on a product of two families by acting on the factors.
-/

open MvPolynomial
open scoped TensorProduct

noncomputable section

universe u v w

namespace Published3.Links.OperatorJuxtaposition

open KLRAlgebra

section Rep

variable {I : Type u} {k : Type v} [CommRing k]

/-- Divided differences are kept by injective renamings of the variables. -/
theorem rename_demazure {σ τ : Type*} [DecidableEq σ] [DecidableEq τ] {e : σ → τ}
    (he : Function.Injective e) {x y : σ} (h : x ≠ y) (p : MvPolynomial σ k) :
    rename e (Soergel.demazure x y p) = Soergel.demazure (e x) (e y) (rename e p) := by
  refine (Soergel.demazure_eq_of_mul_eq (he.ne h) ?_).symm
  have hsw : ⇑(Equiv.swap (e x) (e y)) ∘ e = e ∘ ⇑(Equiv.swap x y) :=
    funext fun z => he.swap_apply x y z
  have h := congrArg (rename e) (Soergel.demazure_spec x y p)
  rw [map_mul, map_sub, map_sub, rename_X, rename_X, rename_rename, ← hsw] at h
  rw [rename_rename]
  exact h

/-- A crossing of two of the variables of a factor acts on the factor. -/
theorem factorOp_rename_mul (F : I → I → MvPolynomial (Fin 2) k) {σ τ : Type*} [DecidableEq σ]
    [DecidableEq τ] {e : σ → τ} (he : Function.Injective e) {x y : σ} (h : x ≠ y) (c d : I)
    (p : MvPolynomial σ k) {q : MvPolynomial τ k}
    (hq : rename (Equiv.swap (e x) (e y)) q = q) :
    factorOp F c d (e x) (e y) (rename e p * q) = rename e (factorOp F c d x y p) * q := by
  by_cases hcd : c = d
  · subst hcd
    rw [factorOp_self, factorOp_self, mul_comm, Soergel.demazure_invariant_mul (he.ne h) hq,
      rename_demazure he h, mul_comm]
  · have hsw : ⇑(Equiv.swap (e x) (e y)) ∘ e = e ∘ ⇑(Equiv.swap x y) :=
      funext fun z => he.swap_apply x y z
    have hF : rename e (crossFactor F c d (X x) (X y) : MvPolynomial σ k) =
        crossFactor F c d (X (e x)) (X (e y)) := by
      rw [crossFactor, ← AlgHom.comp_apply, comp_aeval, crossFactor]
      congr 2
      funext i
      fin_cases i <;> simp
    rw [factorOp_of_ne F hcd, factorOp_of_ne F hcd, map_mul, map_mul, hq, rename_rename,
      rename_rename, hsw, hF, mul_assoc]

/-- Polynomials in other variables are invariant under an exchange. -/
theorem rename_swap_rename {σ τ : Type*} [DecidableEq τ] {e : σ → τ} {x y : τ}
    (hx : ∀ z, e z ≠ x) (hy : ∀ z, e z ≠ y) (p : MvPolynomial σ k) :
    rename (Equiv.swap x y) (rename e p) = rename e p := by
  rw [rename_rename]
  congr 2
  exact funext fun z => Equiv.swap_apply_of_ne_of_ne (hx z) (hy z)

variable {ν ν' : Multiset I}

open Classical in
/-- The products of the members of two families of polynomials. -/
def outer : (Seq ν → MvPolynomial (Fin (Multiset.card ν)) k) →ₗ[k]
    (Seq ν' → MvPolynomial (Fin (Multiset.card ν')) k) →ₗ[k]
      (Seq (ν + ν') → MvPolynomial (Fin (Multiset.card (ν + ν'))) k) :=
  LinearMap.mk₂ k (fun f g => ∑ i, ∑ j, Pi.single (i.append j)
      (rename (posLeft ν ν') (f i) * rename (posRight ν ν') (g j)))
    (fun f f' g => by simp [add_mul, Pi.single_add, Finset.sum_add_distrib])
    (fun r f g => by simp [Pi.single_smul, Finset.smul_sum])
    (fun f g g' => by simp [mul_add, Pi.single_add, Finset.sum_add_distrib])
    (fun r f g => by simp [Pi.single_smul, Finset.smul_sum])

open Classical in
theorem outer_apply (f : Seq ν → MvPolynomial (Fin (Multiset.card ν)) k)
    (g : Seq ν' → MvPolynomial (Fin (Multiset.card ν')) k) :
    outer f g = ∑ i, ∑ j, Pi.single (i.append j)
      (rename (posLeft ν ν') (f i) * rename (posRight ν ν') (g j)) := rfl

/-- The products stand at the concatenations. -/
theorem outer_append (f : Seq ν → MvPolynomial (Fin (Multiset.card ν)) k)
    (g : Seq ν' → MvPolynomial (Fin (Multiset.card ν')) k) (i : Seq ν) (j : Seq ν') :
    outer f g (i.append j) = rename (posLeft ν ν') (f i) * rename (posRight ν ν') (g j) := by
  classical
  rw [outer_apply, Finset.sum_apply, Finset.sum_eq_single i, Finset.sum_apply,
    Finset.sum_eq_single j, Pi.single_eq_same]
  · exact fun j' _ h => Pi.single_eq_of_ne (fun e => h (Seq.append_inj e).2.symm) _
  · exact fun h => absurd (Finset.mem_univ j) h
  · intro i' _ h
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun j' _ =>
      Pi.single_eq_of_ne (fun e => h (Seq.append_inj e).1.symm) _
  · exact fun h => absurd (Finset.mem_univ i) h

open Classical in
/-- A family with one member on the left. -/
theorem outer_single_left (i : Seq ν) (p : MvPolynomial (Fin (Multiset.card ν)) k)
    (g : Seq ν' → MvPolynomial (Fin (Multiset.card ν')) k) :
    outer (Pi.single i p) g = ∑ j, Pi.single (i.append j)
      (rename (posLeft ν ν') p * rename (posRight ν ν') (g j)) := by
  rw [outer_apply, Finset.sum_eq_single i (fun i' _ h => ?_) fun h => absurd (Finset.mem_univ i) h]
  · simp
  · exact Finset.sum_eq_zero fun j _ => by
      rw [Pi.single_eq_of_ne h, map_zero, zero_mul, Pi.single_zero]

open Classical in
/-- A family with one member on the right. -/
theorem outer_single_right (f : Seq ν → MvPolynomial (Fin (Multiset.card ν)) k) (j : Seq ν')
    (q : MvPolynomial (Fin (Multiset.card ν')) k) :
    outer f (Pi.single j q) = ∑ i, Pi.single (i.append j)
      (rename (posLeft ν ν') (f i) * rename (posRight ν ν') q) := by
  rw [outer_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single j (fun j' _ h => ?_) fun h => absurd (Finset.mem_univ j) h]
  · simp
  · rw [Pi.single_eq_of_ne h, map_zero, mul_zero, Pi.single_zero]

open Classical in
/-- Two families with one member. -/
theorem outer_single_single (i : Seq ν) (p : MvPolynomial (Fin (Multiset.card ν)) k) (j : Seq ν')
    (q : MvPolynomial (Fin (Multiset.card ν')) k) :
    outer (Pi.single i p) (Pi.single j q) =
      Pi.single (i.append j) (rename (posLeft ν ν') p * rename (posRight ν ν') q) := by
  rw [outer_single_left, Finset.sum_eq_single j (fun j' _ h => ?_)
    fun h => absurd (Finset.mem_univ j) h]
  · rw [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, map_zero, mul_zero, Pi.single_zero]

variable {Q F : I → I → MvPolynomial (Fin 2) k} (hF : IsFactorisation Q F)

/-- A diagram on the left acts on the left factor. -/
theorem factorRep_juxtFirst (a : KLRAlgebra Q ν)
    (f : Seq ν → MvPolynomial (Fin (Multiset.card ν)) k)
    (g : Seq ν' → MvPolynomial (Fin (Multiset.card ν')) k) :
    factorRep hF (juxtFirst Q ν ν' a) (outer f g) = outer (factorRep hF a f) g := by
  classical
  have hidem : ∀ (i : Seq ν) f, factorRep hF (juxtFirst Q ν ν' (idem Q i)) (outer f g) =
      outer (factorRep hF (idem Q i) f) g := fun i f => by
    rw [juxtFirst_idem, map_sum, LinearMap.sum_apply, factorRep_idem_apply, outer_single_left]
    exact Finset.sum_congr rfl fun j _ => by rw [factorRep_idem_apply, outer_append]
  obtain ⟨p, rfl⟩ := mk_surjective Q a
  induction p using FreeAlgebra.induction generalizing f with
  | grade0 r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, ← sum_idem Q]
    simp only [map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply, hidem]
  | grade1 y =>
    rcases y with i | ⟨b, i⟩ | ⟨b, i⟩
    · exact hidem i f
    · change factorRep hF (juxtFirst Q ν ν' (dot Q b i)) _ = outer (factorRep hF (dot Q b i) f) g
      rw [juxtFirst_dot, map_sum, LinearMap.sum_apply, factorRep_dot_apply, outer_single_left]
      exact Finset.sum_congr rfl fun j _ => by
        rw [factorRep_dot_apply, outer_append, map_mul, rename_X, mul_assoc]
    · change factorRep hF (juxtFirst Q ν ν' (cross Q b i)) _ =
        outer (factorRep hF (cross Q b i) f) g
      rw [juxtFirst_cross, map_sum, LinearMap.sum_apply, factorRep_cross_apply, outer_single_left]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [factorRep_cross_apply, outer_append, Seq.swap_crossLeft_append, factorCrossOp,
        factorCrossOp, lo_crossLeft, hi_crossLeft, Seq.append_posLeft, Seq.append_posLeft,
        factorOp_rename_mul F posLeft_injective (lo_ne_hi b) _ _ _ (rename_swap_rename
          (fun z => (posLeft_ne_posRight _ _).symm) (fun z => (posLeft_ne_posRight _ _).symm) _)]
  | mul x y hx hy => rw [map_mul, map_mul, map_mul, map_mul, Module.End.mul_apply,
      Module.End.mul_apply, hy, hx]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, LinearMap.add_apply,
      LinearMap.add_apply, map_add, LinearMap.add_apply, hx, hy]

/-- A diagram on the right acts on the right factor. -/
theorem factorRep_juxtSecond (b : KLRAlgebra Q ν')
    (f : Seq ν → MvPolynomial (Fin (Multiset.card ν)) k)
    (g : Seq ν' → MvPolynomial (Fin (Multiset.card ν')) k) :
    factorRep hF (juxtSecond Q ν ν' b) (outer f g) = outer f (factorRep hF b g) := by
  classical
  have hidem : ∀ (j : Seq ν') g, factorRep hF (juxtSecond Q ν ν' (idem Q j)) (outer f g) =
      outer f (factorRep hF (idem Q j) g) := fun j g => by
    rw [juxtSecond_idem, map_sum, LinearMap.sum_apply, factorRep_idem_apply, outer_single_right]
    exact Finset.sum_congr rfl fun i _ => by rw [factorRep_idem_apply, outer_append]
  obtain ⟨p, rfl⟩ := mk_surjective Q b
  induction p using FreeAlgebra.induction generalizing g with
  | grade0 r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, ← sum_idem Q]
    simp only [map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply, hidem]
  | grade1 y =>
    rcases y with j | ⟨b, j⟩ | ⟨b, j⟩
    · exact hidem j g
    · change factorRep hF (juxtSecond Q ν ν' (dot Q b j)) _ = outer f (factorRep hF (dot Q b j) g)
      rw [juxtSecond_dot, map_sum, LinearMap.sum_apply, factorRep_dot_apply, outer_single_right]
      exact Finset.sum_congr rfl fun i _ => by
        rw [factorRep_dot_apply, outer_append, map_mul, rename_X, mul_left_comm]
    · change factorRep hF (juxtSecond Q ν ν' (cross Q b j)) _ =
        outer f (factorRep hF (cross Q b j) g)
      rw [juxtSecond_cross, map_sum, LinearMap.sum_apply, factorRep_cross_apply,
        outer_single_right]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [factorRep_cross_apply, outer_append, Seq.swap_crossRight_append, factorCrossOp,
        factorCrossOp, lo_crossRight, hi_crossRight, Seq.append_posRight, Seq.append_posRight,
        mul_comm, factorOp_rename_mul F posRight_injective (lo_ne_hi b) _ _ _ (rename_swap_rename
          (fun z => posLeft_ne_posRight _ _) (fun z => posLeft_ne_posRight _ _) _), mul_comm]
  | mul x y hx hy => rw [map_mul, map_mul, map_mul, map_mul, Module.End.mul_apply,
      Module.End.mul_apply, hy, hx]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, LinearMap.add_apply,
      LinearMap.add_apply, map_add, hx, hy]

/-- **Two diagrams side by side act on the factors.** -/
theorem factorRep_parabolicInclusion (a : KLRAlgebra Q ν) (b : KLRAlgebra Q ν')
    (f : Seq ν → MvPolynomial (Fin (Multiset.card ν)) k)
    (g : Seq ν' → MvPolynomial (Fin (Multiset.card ν')) k) :
    factorRep hF (parabolicInclusion Q ν ν' (a ⊗ₜ[k] b)) (outer f g) =
      outer (factorRep hF a f) (factorRep hF b g) := by
  rw [parabolicInclusion, juxt_tmul, map_mul, Module.End.mul_apply, factorRep_juxtSecond,
    factorRep_juxtFirst]

end Rep

section Operators

open QuantumGroup QuantumGroup.PositivityRoute

variable {I : Type} [Fintype I] [LinearOrder I] (ν ν' : Multiset I)

omit [Fintype I] in
/-- The weight of a sum. -/
theorem seqWeight_add : seqWeight (ν + ν') = seqWeight ν + seqWeight ν' :=
  funext fun x => Multiset.count_add x ν ν'

/-- The variables of a sum: the levels are counted in both ways. -/
def sumVar : Var (seqWeight (ν + ν')) ≃ Var (seqWeight ν + seqWeight ν') :=
  Equiv.sigmaCongrRight fun x => finCongr (Multiset.count_add x ν ν')

/-- The polynomials in the variables of a sum. -/
def sumPol : Pol (seqWeight (ν + ν')) ≃ₐ[ℝ] Pol (seqWeight ν + seqWeight ν') :=
  renameEquiv ℝ (sumVar ν ν')

variable {ν ν'}

/-- The strand of a variable in a concatenation. -/
def sumPlace (i : Seq ν) (i' : Seq ν') (x : Var (seqWeight (ν + ν'))) :
    Fin (Multiset.card (ν + ν')) :=
  Sum.elim (fun y => posLeft ν ν' (seqPlace i y)) (fun y => posRight ν ν' (seqPlace i' y))
    ((levelEquiv (seqWeight ν) (seqWeight ν')).symm (sumVar ν ν' x))

/-- The levels of a vertex in a concatenation are those of the first and of the second part. -/
theorem sumPlace_cases (i : Seq ν) (i' : Seq ν') (c : I) (r : Fin (seqWeight (ν + ν') c)) :
    (∃ a : Fin (seqWeight ν c), (r : ℕ) = a ∧
      sumPlace i i' ⟨c, r⟩ = posLeft ν ν' (seqPlace i ⟨c, a⟩)) ∨
    ∃ b : Fin (seqWeight ν' c), (r : ℕ) = seqWeight ν c + b ∧
      sumPlace i i' ⟨c, r⟩ = posRight ν ν' (seqPlace i' ⟨c, b⟩) := by
  have h : sumVar ν ν' ⟨c, r⟩ = ⟨c, finCongr (Multiset.count_add c ν ν') r⟩ := rfl
  rw [sumPlace, h]
  obtain ⟨s, hs⟩ : ∃ s : Fin (seqWeight ν c + seqWeight ν' c),
      s = finCongr (Multiset.count_add c ν ν') r := ⟨_, rfl⟩
  have hr : (r : ℕ) = s := by rw [hs]; rfl
  rw [← hs, hr]
  induction s using Fin.addCases with
  | left a =>
    refine Or.inl ⟨a, rfl, ?_⟩
    rw [← levelEquiv_inl, Equiv.symm_apply_apply]
    rfl
  | right b =>
    refine Or.inr ⟨b, rfl, ?_⟩
    rw [← levelEquiv_inr, Equiv.symm_apply_apply]
    rfl

theorem sumPlace_eq_seqPlace (i : Seq ν) (i' : Seq ν') :
    sumPlace i i' = seqPlace (i.append i') := by
  refine eq_seqPlace _ _ (fun ⟨c, r⟩ => ?_) fun c r r' h => ?_
  · rcases sumPlace_cases i i' c r with ⟨a, -, h⟩ | ⟨b, -, h⟩
    · rw [h, Seq.append_posLeft, seq_seqPlace]
    · rw [h, Seq.append_posRight, seq_seqPlace]
  · rw [Fin.lt_def] at h
    rcases sumPlace_cases i i' c r with ⟨a, ha, h1⟩ | ⟨b, hb, h1⟩ <;>
      rcases sumPlace_cases i i' c r' with ⟨a', ha', h2⟩ | ⟨b', hb', h2⟩ <;>
      rw [h1, h2, Fin.lt_def]
    · have := seqPlace_lt_seqPlace i (c := c) (r := a) (r' := a') (by rw [Fin.lt_def]; omega)
      simpa using this
    · simp only [posLeft_val, posRight_val]
      omega
    · omega
    · have := seqPlace_lt_seqPlace i' (c := c) (r := b) (r' := b') (by rw [Fin.lt_def]; omega)
      simpa using this

/-- A polynomial of the first part, in the variables of the strands. -/
theorem rename_seqPlace_leftInj (i : Seq ν) (i' : Seq ν') (p : Pol (seqWeight ν)) :
    rename (seqPlace (i.append i')) ((sumPol ν ν').symm (leftInj (seqWeight ν) (seqWeight ν') p)) =
      rename (posLeft ν ν') (rename (seqPlace i) p) := by
  rw [← sumPlace_eq_seqPlace, sumPol, renameEquiv_symm, renameEquiv_apply, leftInj, rename_rename,
    rename_rename, rename_rename]
  congr 2
  funext x
  simp [sumPlace]

/-- A polynomial of the second part, in the variables of the strands. -/
theorem rename_seqPlace_rightInj (i : Seq ν) (i' : Seq ν') (q : Pol (seqWeight ν')) :
    rename (seqPlace (i.append i'))
        ((sumPol ν ν').symm (rightInj (seqWeight ν) (seqWeight ν') q)) =
      rename (posRight ν ν') (rename (seqPlace i') q) := by
  rw [← sumPlace_eq_seqPlace, sumPol, renameEquiv_symm, renameEquiv_apply, rightInj, rename_rename,
    rename_rename, rename_rename]
  congr 2
  funext x
  simp [sumPlace]

variable (Γ : Quiver.{w} I)

/-- **The operator of two diagrams side by side is the juxtaposition of their operators.** -/
theorem operatorEntry_parabolicInclusion (j i : Seq ν) (j' i' : Seq ν')
    (a : KLRAlgebra (orientedDatum (k := ℝ) Γ) ν) (b : KLRAlgebra (orientedDatum (k := ℝ) Γ) ν') :
    (sumPol ν ν').toLinearEquiv.conj (operatorEntry Γ (j.append j') (i.append i')
        (parabolicInclusion (orientedDatum Γ) ν ν' (a ⊗ₜ[ℝ] b))) =
      PositivityRoute.juxt (seqWeight ν) (seqWeight ν') (operatorEntry Γ j i a)
        (operatorEntry Γ j' i' b) := by
  classical
  refine split_ext _ _ fun p q => ?_
  rw [juxt_apply_mul, operatorEntry_apply, operatorEntry_apply, LinearEquiv.conj_apply_apply,
    operatorEntry_apply]
  have h1 : rename (seqPlace (i.append i')) ((sumPol ν ν').toLinearEquiv.symm
      (leftInj (seqWeight ν) (seqWeight ν') p * rightInj (seqWeight ν) (seqWeight ν') q)) =
        rename (posLeft ν ν') (rename (seqPlace i) p) *
          rename (posRight ν ν') (rename (seqPlace i') q) := by
    rw [← rename_seqPlace_leftInj, ← rename_seqPlace_rightInj, ← map_mul, ← map_mul]
    rfl
  rw [h1, ← outer_single_single, quiverRep, factorRep_parabolicInclusion, outer_append]
  refine ((AlgEquiv.symm_apply_eq (sumPol ν ν')).1 (rename_injective _
    (seqPlace (j.append j')).injective ?_)).symm
  rw [map_mul, map_mul, rename_seqPlace_leftInj, rename_seqPlace_rightInj]
  simp only [rename_rename (seqPlace j).symm, rename_rename (seqPlace j').symm,
    rename_rename (seqPlace (j.append j')).symm, Equiv.self_comp_symm, rename_id_apply]
  rfl

variable (C : CartanDatum I) (hΓ : ∀ x y, x ≠ y → Nat.card (Γ.Hom x y) = arrows C x y)
  (hC : ∀ x, C.pairing x x = 2)

include hΓ hC in
/-- **The graded homomorphisms between pairs of words are the parabolic inclusion**: the operators
of degree `N` from the pair `(i, i')` to the pair `(j, j')` are the entries, from the concatenation
of `i` and `i'` to that of `j` and `j'`, of the images in `R(ν + ν')` of the elements of degree `N`
of `R(ν) ⊗ R(ν')`. -/
theorem pairHoms_eq (L : OperatorLaws C) (j i : Seq ν) (j' i' : Seq ν') (N : ℤ) :
    (L.pairHoms (seqWeight ν) (seqWeight ν')).hom (seqWord i, seqWord i')
        (seqWord j, seqWord j') N =
      (Submodule.tensorGrading (grading C.pairing (orientedDatum (k := ℝ) Γ) ν)
        (grading C.pairing (orientedDatum Γ) ν') N).map
          ((sumPol ν ν').toLinearEquiv.conj.toLinearMap ∘ₗ
            operatorEntry Γ (j.append j') (i.append i') ∘ₗ
              ((parabolicInclusion (orientedDatum (k := ℝ) Γ) ν ν') : _ →ₗ[ℝ] _)) := by
  have : Fact (IsHomogeneous C.pairing (orientedDatum (k := ℝ) Γ)) :=
    ⟨isHomogeneous_orientedDatum_pairing Γ C.pairing C hΓ hC fun _ _ => rfl⟩
  have key : ∀ (a : KLRAlgebra (orientedDatum (k := ℝ) Γ) ν)
      (b : KLRAlgebra (orientedDatum (k := ℝ) Γ) ν'),
      ((sumPol ν ν').toLinearEquiv.conj.toLinearMap ∘ₗ
        operatorEntry Γ (j.append j') (i.append i') ∘ₗ
          ((parabolicInclusion (orientedDatum (k := ℝ) Γ) ν ν') : _ →ₗ[ℝ] _)) (a ⊗ₜ[ℝ] b) =
        PositivityRoute.juxt (seqWeight ν) (seqWeight ν') (operatorEntry Γ j i a)
          (operatorEntry Γ j' i' b) :=
    operatorEntry_parabolicInclusion Γ j i j' i'
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.map_le_iff_le_comap.2
    (Submodule.span_le.2 ?_))
  · rintro _ ⟨m, m', f, g, rfl, hf, hg, rfl⟩
    rw [← range_operatorEntry Γ C.pairing C hΓ hC (fun _ _ => rfl)] at hf hg
    obtain ⟨⟨a, ha⟩, rfl⟩ := hf
    obtain ⟨⟨b, hb⟩, rfl⟩ := hg
    exact ⟨a ⊗ₜ b, Submodule.tmul_mem_tensorGrading ha.2 hb.2, key a b⟩
  · rintro _ ⟨m, m', rfl, a, ha, b, hb, rfl⟩
    refine Submodule.subset_span ⟨m, m', _, _, rfl,
      operatorEntry_mem_gradedOperators Γ C hΓ hC C.pairing (fun _ _ => rfl) ha j i,
      operatorEntry_mem_gradedOperators Γ C hΓ hC C.pairing (fun _ _ => rfl) hb j' i', key a b⟩

end Operators

end Published3.Links.OperatorJuxtaposition

end
