/-
The presentation of the Birman–Murakami–Wenzl algebras in the proofs and the official one.
-/
import Canon.Lemmas.Links2.BMW.Presentation
import Canon.Other.Proofs.DiagramAlgebra.BMWAlgebra
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-!
# The presentation of the Birman–Murakami–Wenzl algebras

The proofs about links and braids present the Birman–Murakami–Wenzl algebras by the same parameters,
generating symbols and relations as the official version.  Only the braid relation is written once
for two neighbouring crossings in the proofs, and twice, with its sides exchanged, in the official
version.

## Main results

* `parametersEquiv`, `generatorEquiv`: the parameters and the generating symbols correspond.
* `rel_or_rel_iff`: the relations agree up to the order of their two sides.
* `presentationEquiv`, `lift_eq`: the presented algebras agree, with their universal properties.
* `exists_ringEquiv_generic`: the generic parameters over the rational numbers agree.
-/

noncomputable section

namespace Published2.Links.BMWPresentation

open Published2.BMWPresentation FreeAlgebra

universe u v

variable {R : Type u} [CommRing R]

/-- The parameters of the proofs are the official parameters, over every commutative ring. -/
def parametersEquiv (R : Type u) [CommRing R] : Canon.BMWParameters R ≃ Parameters R where
  toFun p := ⟨p.a, p.z, p.δ, p.a_add_inv⟩
  invFun P := ⟨P.a, P.z, P.δ, P.a_add_inv⟩

/-- The generating symbols of the proofs are the official ones, on every number of strands. -/
def generatorEquiv (n : ℕ) : Canon.BMWGenerator n ≃ Generator n where
  toFun
    | .g i => .g i
    | .gInv i => .gInv i
    | .e i => .e i
  invFun
    | .g i => .g i
    | .gInv i => .gInv i
    | .e i => .e i
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

/-- The free algebras on the two sets of generating symbols. -/
def freeEquiv (R : Type u) [CommRing R] (n : ℕ) :
    FreeAlgebra R (Canon.BMWGenerator n) ≃ₐ[R] FreeAlgebra R (Generator n) :=
  .ofAlgHom (lift R fun x => ι R (generatorEquiv n x))
    (lift R fun x => ι R ((generatorEquiv n).symm x)) (by ext; simp) (by ext; simp)

variable (p : Canon.BMWParameters R) {n : ℕ}

/-- The symbols of the free algebras correspond. -/
@[simp] theorem freeEquiv_ι (x : Canon.BMWGenerator n) :
    freeEquiv R n (ι R x) = ι R (generatorEquiv n x) :=
  lift_ι_apply _ _

/-- The symbols of the free algebras correspond, in the other direction. -/
@[simp] theorem freeEquiv_symm_ι (x : Generator n) :
    (freeEquiv R n).symm (ι R x) = ι R ((generatorEquiv n).symm x) :=
  lift_ι_apply _ _

/-- The relations of the proofs are official relations. -/
theorem rel_of_rel {x y : FreeAlgebra R (Canon.BMWGenerator n)} (h : Canon.BMWRel p n x y) :
    Rel (parametersEquiv R p) n (freeEquiv R n x) (freeEquiv R n y) := by
  cases h <;> simp only [map_mul, map_add, map_smul, map_one, freeEquiv_ι]
  case g_mul_inv i => exact .g_mul_gInv i
  case inv_mul_g i => exact .gInv_mul_g i
  case e_mul_self i => exact .e_mul_e i
  case braid i j h => exact .braid i j (by rw [Nat.dist]; omega)
  case g_comm i j h => exact .g_comm i j (by rw [Nat.dist]; omega)
  case g_e_comm i j h => exact .g_e_comm i j (by rw [Nat.dist]; omega)
  case e_comm i j h => exact .e_comm i j (by rw [Nat.dist]; omega)
  case e_mul_e_mul_e i j h => exact .e_e_e i j (by rw [Nat.dist]; omega)
  case g_mul_g_mul_e i j h => exact .g_g_e i j (by rw [Nat.dist]; omega)
  case e_mul_g_mul_g i j h => exact .e_g_g i j (by rw [Nat.dist]; omega)
  case skein i => exact .skein i
  case g_mul_e i => exact .g_mul_e i
  case e_mul_g i => exact .e_mul_g i
  case e_mul_g_mul_e i j h => exact .e_g_e i j (by rw [Nat.dist]; omega)

/-- The official relations are relations of the proofs, up to the order of the two sides. -/
private theorem rel_or_rel_of_rel {x y : FreeAlgebra R (Generator n)}
    (h : Rel (parametersEquiv R p) n x y) :
    Canon.BMWRel p n ((freeEquiv R n).symm x) ((freeEquiv R n).symm y) ∨
      Canon.BMWRel p n ((freeEquiv R n).symm y) ((freeEquiv R n).symm x) := by
  have hd {i j : ℕ} (h : Nat.dist i j = 1) : i + 1 = j ∨ j + 1 = i := by rw [Nat.dist] at h; omega
  have hd' {i j : ℕ} (h : 2 ≤ Nat.dist i j) : i + 2 ≤ j ∨ j + 2 ≤ i := by
    rw [Nat.dist] at h; omega
  cases h <;> simp only [map_mul, map_add, map_smul, map_one, freeEquiv_symm_ι]
  case g_mul_gInv i => exact .inl (.g_mul_inv i)
  case gInv_mul_g i => exact .inl (.inv_mul_g i)
  case e_mul_e i => exact .inl (.e_mul_self i)
  case braid i j h => exact (hd h).imp (.braid i j) (.braid j i)
  case g_comm i j h => exact .inl (.g_comm i j (hd' h))
  case g_e_comm i j h => exact .inl (.g_e_comm i j (hd' h))
  case e_comm i j h => exact .inl (.e_comm i j (hd' h))
  case e_e_e i j h => exact .inl (.e_mul_e_mul_e i j (hd h))
  case g_g_e i j h => exact .inl (.g_mul_g_mul_e i j (hd h))
  case e_g_g i j h => exact .inl (.e_mul_g_mul_g i j (hd h))
  case skein i => exact .inl (.skein i)
  case g_mul_e i => exact .inl (.g_mul_e i)
  case e_mul_g i => exact .inl (.e_mul_g i)
  case e_g_e i j h => exact .inl (.e_mul_g_mul_e i j (hd h))

/-- **The relations of the proofs are the official relations**, up to the order of the two sides,
for all parameters and every number of strands. -/
theorem rel_or_rel_iff {x y : FreeAlgebra R (Canon.BMWGenerator n)} :
    Canon.BMWRel p n x y ∨ Canon.BMWRel p n y x ↔
      Rel (parametersEquiv R p) n (freeEquiv R n x) (freeEquiv R n y) ∨
        Rel (parametersEquiv R p) n (freeEquiv R n y) (freeEquiv R n x) := by
  refine ⟨.imp (rel_of_rel p) (rel_of_rel p), ?_⟩
  rintro (h | h)
  · simpa using rel_or_rel_of_rel p h
  · simpa using (rel_or_rel_of_rel p h).symm

/-- Values of the generating symbols respect the relations of the proofs exactly when they respect
the official ones. -/
theorem respects_iff {A : Type v} [Ring A] [Algebra R A] (f : Canon.BMWGenerator n → A) :
    (∀ ⦃x y⦄, Canon.BMWRel p n x y → FreeAlgebra.lift R f x = FreeAlgebra.lift R f y) ↔
      ∀ x y, Rel (parametersEquiv R p) n x y →
        FreeAlgebra.lift R (f ∘ (generatorEquiv n).symm) x =
          FreeAlgebra.lift R (f ∘ (generatorEquiv n).symm) y := by
  have hf (x) : FreeAlgebra.lift R (f ∘ (generatorEquiv n).symm) x =
      FreeAlgebra.lift R f ((freeEquiv R n).symm x) := by
    have h : FreeAlgebra.lift R (f ∘ (generatorEquiv n).symm) =
        (FreeAlgebra.lift R f).comp ((freeEquiv R n).symm : _ →ₐ[R] _) := by
      ext; simp
    exact DFunLike.congr_fun h x
  simp only [hf]
  refine ⟨fun h x y hxy => (rel_or_rel_of_rel p hxy).elim (fun h' => h h') fun h' => (h h').symm,
    fun h x y hxy => ?_⟩
  simpa using h _ _ (rel_of_rel p hxy)

/-- The homomorphism from the algebra of the proofs to the official algebra that keeps the names of
the generating symbols. -/
private def toPresented (n : ℕ) : Canon.BMWAlgebra p n →ₐ[R] BMWAlgebra (parametersEquiv R p) n :=
  RingQuot.liftAlgHom R ⟨(BMWAlgebra.mk _ n).comp (freeEquiv R n).toAlgHom,
    fun _ _ h => BMWAlgebra.mk_eq_mk (rel_of_rel p h)⟩

/-- The homomorphism keeps the names of the generating symbols. -/
private theorem toPresented_of (x : Canon.BMWGenerator n) :
    toPresented p n (Canon.BMWAlgebra.of p x) = BMWAlgebra.mk _ n (ι R (generatorEquiv n x)) :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (by simp)

/-- The homomorphism in the other direction. -/
private def ofPresented (n : ℕ) : BMWAlgebra (parametersEquiv R p) n →ₐ[R] Canon.BMWAlgebra p n :=
  BMWPresentation.lift _ n ⟨Canon.BMWAlgebra.of p ∘ (generatorEquiv n).symm,
    (respects_iff p _).1 fun x y h => by
      have h0 : FreeAlgebra.lift R (Canon.BMWAlgebra.of p (n := n)) = RingQuot.mkAlgHom R _ :=
        FreeAlgebra.hom_ext (funext fun x => lift_ι_apply _ _)
      rw [h0]
      exact RingQuot.mkAlgHom_rel R h⟩

/-- The Birman–Murakami–Wenzl algebras of the proofs are the official ones. -/
def presentationEquiv (n : ℕ) :
    Canon.BMWAlgebra p n ≃ₐ[R] BMWAlgebra (parametersEquiv R p) n :=
  .ofAlgHom (toPresented p n) (ofPresented p n)
    (BMWAlgebra.algHom_ext fun x => (congrArg (toPresented p n) (lift_mk_ι _ x)).trans
      ((toPresented_of p _).trans (by simp)))
    (RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun x =>
      (congrArg (ofPresented p n) (toPresented_of p x)).trans
        ((lift_mk_ι _ _).trans (by simp; rfl)))))

/-- The generating symbols of the two presented algebras correspond. -/
theorem presentationEquiv_of (x : Canon.BMWGenerator n) :
    presentationEquiv p n (Canon.BMWAlgebra.of p x) =
      BMWAlgebra.mk _ n (ι R (generatorEquiv n x)) :=
  toPresented_of p x

/-- **The universal property** of the algebras of the proofs is the official one: values of the
generating symbols in any algebra define the same homomorphism. -/
theorem lift_eq {A : Type v} [Ring A] [Algebra R A] (f : Canon.BMWGenerator n → A)
    (hf : ∀ ⦃x y⦄, Canon.BMWRel p n x y → FreeAlgebra.lift R f x = FreeAlgebra.lift R f y) :
    Canon.BMWAlgebra.lift f hf =
      (BMWPresentation.lift (parametersEquiv R p) n
        ⟨f ∘ (generatorEquiv n).symm, (respects_iff p f).1 hf⟩).comp
          (presentationEquiv p n : _ →ₐ[R] _) := by
  refine RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun x => ?_))
  refine (Canon.BMWAlgebra.lift_of f hf x).trans ?_
  change _ = BMWPresentation.lift _ n _ (presentationEquiv p n (Canon.BMWAlgebra.of p x))
  rw [presentationEquiv_of]
  refine Eq.symm ((RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans ?_)
  simp

/-- The field of rational functions in two variables is the field of rational functions in the
second variable over that in the first. -/
private theorem exists_ringEquiv (K : Type*) [Field K] :
    ∃ e : FractionRing (MvPolynomial (Fin 2) K) ≃+* RatFunc (RatFunc K),
      e (algebraMap (MvPolynomial (Fin 2) K) _ (MvPolynomial.X 0)) =
        (RatFunc.C (RatFunc.X : RatFunc K) : RatFunc (RatFunc K)) ∧
      e (algebraMap (MvPolynomial (Fin 2) K) _ (MvPolynomial.X 1)) = RatFunc.X := by
  have h1 : AlgebraicIndependent K ![(RatFunc.X : RatFunc K)] :=
    algebraicIndependent_iff_transcendental.2 RatFunc.transcendental_X
  have h2 : AlgebraicIndependent (RatFunc K) ![(RatFunc.X : RatFunc (RatFunc K))] :=
    algebraicIndependent_iff_transcendental.2 RatFunc.transcendental_X
  have h := (h1.sumElim_comp h2).comp ![Sum.inr 0, Sum.inl 0] (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all)
  set x := Sum.elim ![(RatFunc.X : RatFunc (RatFunc K))]
    (algebraMap (RatFunc K) (RatFunc (RatFunc K)) ∘ ![(RatFunc.X : RatFunc K)]) ∘
      ![Sum.inr 0, Sum.inl 0]
  have hx0 : x 0 = algebraMap _ _ (RatFunc.X : RatFunc K) := rfl
  have hx1 : x 1 = RatFunc.X := rfl
  have hC (r : RatFunc K) :
      algebraMap _ (RatFunc (RatFunc K)) r ∈ IntermediateField.adjoin K (Set.range x) := by
    have ht : (⊤ : IntermediateField K (RatFunc K)) ≤
        (IntermediateField.adjoin K (Set.range x)).comap
          (IsScalarTower.toAlgHom K (RatFunc K) (RatFunc (RatFunc K))) := by
      rw [← RatFunc.adjoin_X, IntermediateField.adjoin_simple_le_iff]
      exact IntermediateField.subset_adjoin K _ ⟨0, hx0⟩
    exact ht (x := r) trivial
  have htop : IntermediateField.adjoin K (Set.range x) = ⊤ := by
    refine top_le_iff.1 fun f _ => ?_
    have hf : f ∈ IntermediateField.adjoin (RatFunc K) {(RatFunc.X : RatFunc (RatFunc K))} := by
      rw [RatFunc.adjoin_X]
      trivial
    induction hf using IntermediateField.adjoin_induction with
    | mem y hy => exact IntermediateField.subset_adjoin K _ ⟨1, hx1.trans hy.symm⟩
    | algebraMap r => exact hC r
    | add y z _ _ hy hz => exact add_mem (hy trivial) (hz trivial)
    | inv y _ hy => exact inv_mem (hy trivial)
    | mul y z _ _ hy hz => exact mul_mem (hy trivial) (hz trivial)
  let e := h.aevalEquivField.trans
    ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv)
  have he (i : Fin 2) : e (algebraMap (MvPolynomial (Fin 2) K) _ (MvPolynomial.X i)) = x i :=
    (h.aevalEquivField_algebraMap_apply_coe _).trans (MvPolynomial.aeval_X _ _)
  exact ⟨e.toRingEquiv, he 0, he 1⟩

/-- **The generic parameters** of the proofs, over the rational functions in `z` over the rational
functions in `a`, are the official ones over the rational numbers. -/
theorem exists_ringEquiv_generic :
    ∃ e : FractionRing (MvPolynomial (Fin 2) ℚ) ≃+* RatFunc (RatFunc ℚ),
      e (Parameters.generic ℚ).a = Canon.BMWParameters.rationalFunctions.a ∧
      e (Parameters.generic ℚ).z = Canon.BMWParameters.rationalFunctions.z ∧
      e (Parameters.generic ℚ).δ = Canon.BMWParameters.rationalFunctions.δ := by
  obtain ⟨e, ha, hz⟩ := exists_ringEquiv ℚ
  refine ⟨e, ha, hz, ?_⟩
  simp [Parameters.generic, Canon.BMWParameters.rationalFunctions, ha, hz]

end Published2.Links.BMWPresentation
