import Canon.Lemmas.KLR.Duality
import Canon.Lemmas.KLR.GrothendieckRing
import Canon.Lemmas.KLR.K0.Ring
import Canon.Lemmas.KLR.NilIdempotent

/-!
# Indecomposable graded projective modules: lemmas

* `CategoryTheory.indecomposable_of_idem`: an object that is not zero and whose only idempotent
  endomorphisms are `0` and `1` is indecomposable.
* For graded modules: zero objects, indecomposability in terms of products, shifts of
  indecomposable modules, and the regular module: `GradedModuleCatB.indecomposable_regular` for
  a graded ring without zero divisors, and `GradedModuleCatB.indecomposable_regular_iff`: the
  regular module is indecomposable exactly when the ring is not zero and its idempotents of
  degree `0` are `0` and `1`.
* For the algebras `R(ν)`: over a domain the modules `R(0) = k` and `R(i) = k[x]` are
  indecomposable (`KLRAlgebra.indecomposable_regular_zero`,
  `KLRAlgebra.indecomposable_regular_singleton`); over a nonzero ring the module `R(2i)` is
  decomposable, by the idempotent `e_{i,2}`; the class `[P_i]` of a vertex `i` is the class of
  `R(i)`; over a field every indecomposable finitely generated graded module over `R(0)` is a
  shift of `R(0)`.
-/

universe u v w

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]

/-- An object that is not zero and whose only idempotent endomorphisms are `0` and `1` is
indecomposable. -/
theorem indecomposable_of_idem {X : C} (h0 : ¬ IsZero X)
    (h : ∀ p : X ⟶ X, p ≫ p = p → p = 0 ∨ p = 𝟙 X) : Indecomposable X := by
  refine ⟨h0, fun Y Z e => ?_⟩
  rcases h (e.hom ≫ biprod.fst ≫ biprod.inl ≫ e.inv) (by simp) with hp | hp
  · left
    rw [IsZero.iff_id_eq_zero]
    have h1 : 𝟙 Y = biprod.inl ≫ e.inv ≫ (e.hom ≫ biprod.fst ≫ biprod.inl ≫ e.inv) ≫
        e.hom ≫ biprod.fst := by simp
    rw [h1, hp]
    simp
  · right
    rw [IsZero.iff_id_eq_zero]
    have htot : e.hom ≫ biprod.fst ≫ biprod.inl ≫ e.inv +
        e.hom ≫ biprod.snd ≫ biprod.inr ≫ e.inv = 𝟙 X := by
      rw [← Preadditive.comp_add, ← Category.assoc biprod.fst, ← Category.assoc biprod.snd,
        ← Preadditive.add_comp, biprod.total]
      simp
    rw [hp] at htot
    have hq : e.hom ≫ biprod.snd ≫ biprod.inr ≫ e.inv = 0 := by
      simpa using htot
    have h1 : 𝟙 Z = biprod.inr ≫ e.inv ≫ (e.hom ≫ biprod.snd ≫ biprod.inr ≫ e.inv) ≫
        e.hom ≫ biprod.snd := by simp
    rw [h1, hq]
    simp

/-- An object isomorphic to an indecomposable object is indecomposable. -/
theorem Indecomposable.of_iso {X Y : C} (hX : Indecomposable X) (e : X ≅ Y) : Indecomposable Y :=
  ⟨fun h => hX.1 (h.of_iso e), fun Y' Z i => hX.2 Y' Z (e ≪≫ i)⟩

end CategoryTheory

namespace GradedModuleCatB

variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℤ → σ} [GradedRing 𝒜]

/-- A graded module whose underlying module is free of rank one over a ring that is not zero
and has no zero divisors is indecomposable: an idempotent endomorphism is the right
multiplication by an idempotent of the ring, which is `0` or `1`. -/
theorem indecomposable_of_linearEquiv [Nontrivial A] [NoZeroDivisors A] {M : GradedModuleCatB 𝒜}
    (e : M ≃ₗ[A] A) : Indecomposable M := by
  have key : ∀ g : A →ₗ[A] A, ∀ x : A, g x = x * g 1 := fun g x => by
    have h := g.map_smul x 1
    rwa [smul_eq_mul, mul_one, smul_eq_mul] at h
  refine indecomposable_of_idem (fun h => ?_) fun p hp => ?_
  · have h1 := congrArg (fun f : M ⟶ M => f.1 (e.symm 1)) ((IsZero.iff_id_eq_zero _).1 h)
    simp only [id_val, zero_val, LinearMap.id_apply, LinearMap.zero_apply] at h1
    exact one_ne_zero (α := A) (by simpa using congrArg e h1)
  · have hg : ∀ x : A, e (p.1 (e.symm x)) = x * e (p.1 (e.symm 1)) := fun x =>
      key ((e.toLinearMap.comp p.1).comp e.symm.toLinearMap) x
    have h1 : e (p.1 (e.symm 1)) * e (p.1 (e.symm 1)) = e (p.1 (e.symm 1)) := by
      have h2 := congrArg (fun f : M ⟶ M => e (f.1 (e.symm 1))) hp
      simp only [comp_apply] at h2
      have h5 := hg (e (p.1 (e.symm 1)))
      rw [e.symm_apply_apply] at h5
      rw [← h5, h2]
    have h3 : e (p.1 (e.symm 1)) * (e (p.1 (e.symm 1)) - 1) = 0 := by
      rw [mul_sub, h1, mul_one, sub_self]
    have hx : ∀ x : M, p.1 x = e.symm (e x * e (p.1 (e.symm 1))) := fun x => by
      rw [← hg, e.symm_apply_apply, e.symm_apply_apply]
    rcases mul_eq_zero.1 h3 with h4 | h4
    · left
      refine hom_ext_apply fun x => ?_
      rw [hx, h4, mul_zero, map_zero, zero_val, LinearMap.zero_apply]
    · right
      refine hom_ext_apply fun x => ?_
      rw [hx, sub_eq_zero.1 h4, mul_one, e.symm_apply_apply, id_val, LinearMap.id_apply]

/-- Every grading shift of a graded ring that is not zero and has no zero divisors is
indecomposable as a graded module over the ring. -/
theorem indecomposable_regular_shift [Nontrivial A] [NoZeroDivisors A] (a : ℤ) :
    Indecomposable ((regular 𝒜).shift a) :=
  indecomposable_of_linearEquiv (M := (regular 𝒜).shift a) (LinearEquiv.refl A A)

/-- A graded ring that is not zero and has no zero divisors is indecomposable as a graded
module over itself. -/
theorem indecomposable_regular [Nontrivial A] [NoZeroDivisors A] :
    Indecomposable (regular 𝒜) :=
  indecomposable_of_linearEquiv (M := regular 𝒜) (LinearEquiv.refl A A)

/-- A graded ring that is not zero is not a zero object as a graded module over itself. -/
theorem not_isZero_regular [Nontrivial A] : ¬ IsZero (regular 𝒜) := fun h => by
  have h1 := congrArg (fun f : regular 𝒜 ⟶ regular 𝒜 => (show A →ₗ[A] A from f.1) 1)
    ((IsZero.iff_id_eq_zero _).1 h)
  exact one_ne_zero (α := A) h1

/-- The product of two graded modules that are not zero is not indecomposable. -/
theorem not_indecomposable_prod {M N : GradedModuleCatB 𝒜} (hM : ¬ IsZero M) (hN : ¬ IsZero N) :
    ¬ Indecomposable (M.prod N) :=
  fun h => (h.2 M N (biprodIsoProd M N).symm).elim hM hN

/-- The zero module is not indecomposable. -/
theorem not_indecomposable_zeroObj : ¬ Indecomposable (zeroObj 𝒜) :=
  fun h => h.1 isZero_zeroObj

/-- A graded module is a zero object exactly when all its elements are zero. -/
theorem isZero_iff_forall_eq_zero (M : GradedModuleCatB 𝒜) : IsZero M ↔ ∀ x : M, x = 0 := by
  rw [IsZero.iff_id_eq_zero]
  constructor
  · intro h x
    exact congrArg (fun f : M ⟶ M => f.1 x) h
  · intro h
    exact hom_ext_apply fun x => (h x).trans (h _).symm

/-- A shift of a graded module is a zero object exactly when the module is. -/
theorem isZero_shift_iff (M : GradedModuleCatB 𝒜) (s : ℤ) : IsZero (M.shift s) ↔ IsZero M := by
  rw [isZero_iff_forall_eq_zero, isZero_iff_forall_eq_zero]
  rfl

/-- A graded module is indecomposable exactly when it is not zero and in every decomposition
as a product of two graded modules one of the factors is zero. -/
theorem indecomposable_iff_prod (M : GradedModuleCatB 𝒜) :
    Indecomposable M ↔ ¬IsZero M ∧ ∀ Y Z : GradedModuleCatB 𝒜,
      Nonempty (M ≅ Y.prod Z) → IsZero Y ∨ IsZero Z :=
  ⟨fun h => ⟨h.1, fun Y Z ⟨e⟩ => h.2 Y Z (e ≪≫ (biprodIsoProd Y Z).symm)⟩,
    fun h => ⟨h.1, fun Y Z e => h.2 Y Z ⟨e ≪≫ biprodIsoProd Y Z⟩⟩⟩

/-- Shifting the grading up by `s` and then down by `s` gives the module back, by the identity
map. -/
def shiftShiftNegIso (M : GradedModuleCatB 𝒜) (s : ℤ) : (M.shift s).shift (-s) ≅ M :=
  isoOfLinearEquiv (M := (M.shift s).shift (-s)) (N := M) (LinearEquiv.refl A M) fun n x => by
    change x ∈ M.deg (n - -s - s) ↔ x ∈ M.deg n
    rw [sub_neg_eq_add, add_sub_cancel_right]

/-- A shift of an indecomposable graded module is indecomposable. -/
theorem indecomposable_shift {M : GradedModuleCatB 𝒜} (hM : Indecomposable M) (s : ℤ) :
    Indecomposable (M.shift s) := by
  refine ⟨fun h => hM.1 ((isZero_shift_iff M s).1 h), fun Y Z i => ?_⟩
  have := preservesBinaryBiproducts_of_preservesBiproducts
    (CategoryTheory.shiftFunctor (GradedModuleCatB 𝒜) (-s))
  have j : M ≅ Y.shift (-s) ⊞ Z.shift (-s) :=
    (shiftShiftNegIso M s).symm ≪≫
      (CategoryTheory.shiftFunctor (GradedModuleCatB 𝒜) (-s)).mapIso i ≪≫
      (CategoryTheory.shiftFunctor (GradedModuleCatB 𝒜) (-s)).mapBiprod Y Z
  rcases hM.2 _ _ j with h | h
  · exact Or.inl ((isZero_shift_iff Y (-s)).1 h)
  · exact Or.inr ((isZero_shift_iff Z (-s)).1 h)

section Idempotent

/-- An endomorphism of the regular module is the right multiplication by its value at `1`. -/
theorem regular_hom_apply (f : regular 𝒜 ⟶ regular 𝒜) (a : A) :
    (show A →ₗ[A] A from f.1) a = a * (show A →ₗ[A] A from f.1) 1 := by
  have h := (show A →ₗ[A] A from f.1).map_smul a (1 : A)
  rwa [smul_eq_mul, mul_one] at h

/-- The regular module of a nonzero graded ring whose idempotents of degree `0` are `0` and `1`
is indecomposable. -/
theorem indecomposable_regular_of_idempotent (h1 : (1 : A) ≠ 0)
    (h : ∀ e ∈ 𝒜 0, e * e = e → e = 0 ∨ e = 1) : Indecomposable (regular 𝒜) := by
  refine indecomposable_of_idem
    (fun hz => h1 ((isZero_iff_forall_eq_zero _).1 hz (show regular 𝒜 from (1 : A))))
    fun f hf => ?_
  have hmem : (show A →ₗ[A] A from f.1) 1 ∈ 𝒜 0 :=
    f.2 0 _ (show (1 : A) ∈ 𝒜 0 from SetLike.GradedOne.one_mem)
  have hidem : (show A →ₗ[A] A from f.1) 1 * (show A →ₗ[A] A from f.1) 1 =
      (show A →ₗ[A] A from f.1) 1 := by
    have h2 : (show A →ₗ[A] A from f.1) ((show A →ₗ[A] A from f.1) 1) =
        (show A →ₗ[A] A from f.1) 1 :=
      congrArg (fun g : regular 𝒜 ⟶ regular 𝒜 => (show A →ₗ[A] A from g.1) 1) hf
    have h3 := regular_hom_apply f ((show A →ₗ[A] A from f.1) 1)
    exact h3.symm.trans h2
  rcases h _ hmem hidem with h0 | h0
  · left
    refine hom_ext_apply fun a => ?_
    have h4 := regular_hom_apply f (show A from a)
    rw [h0, mul_zero] at h4
    exact h4
  · right
    refine hom_ext_apply fun a => ?_
    have h4 := regular_hom_apply f (show A from a)
    rw [h0, mul_one] at h4
    exact h4

/-- The regular module of a graded ring with an idempotent `e` of degree `0` other than `0`
and `1` is decomposable: it is the direct sum of `A e` and `A (1 - e)`. -/
theorem not_indecomposable_regular {e : A} (he0 : e ∈ 𝒜 0) (he : e * e = e) (hne0 : e ≠ 0)
    (hne1 : e ≠ 1) : ¬Indecomposable (regular 𝒜) := by
  intro hind
  have he' : (1 - e) * (1 - e) = 1 - e := by
    rw [mul_sub, sub_mul, sub_mul, he]
    simp
  have he0' : (1 - e) ∈ 𝒜 0 := sub_mem SetLike.GradedOne.one_mem he0
  let P := IdemModule.Datum.single (𝒜 := 𝒜) e he he0 0
  let P' := IdemModule.Datum.single (𝒜 := 𝒜) (1 - e) he' he0' 0
  obtain ⟨i1⟩ := IdemModule.Datum.nonempty_regular_iso_single (𝒜 := 𝒜)
  have hequiv : IdemModule.Equivalent 𝒜
      (IdemModule.Datum.single (𝒜 := 𝒜) (1 : A) (one_mul 1) SetLike.GradedOne.one_mem 0).shift
      (IdemModule.Datum.single (𝒜 := 𝒜) (1 : A) (one_mul 1) SetLike.GradedOne.one_mem 0).matrix
      (P.sum P').shift (P.sum P').matrix := by
    refine ⟨Matrix.of fun _ j => Sum.elim (fun _ => e) (fun _ => 1 - e) j,
      Matrix.of fun j _ => Sum.elim (fun _ => e) (fun _ => 1 - e) j, ?_, ?_, ?_, ?_⟩
    · rintro i (j | j)
      · change e ∈ 𝒜 (0 - 0)
        rwa [sub_self]
      · change 1 - e ∈ 𝒜 (0 - 0)
        rwa [sub_self]
    · rintro (j | j) i
      · change e ∈ 𝒜 (0 - 0)
        rwa [sub_self]
      · change 1 - e ∈ 𝒜 (0 - 0)
        rwa [sub_self]
    · ext i j
      simp [Matrix.mul_apply, IdemModule.Datum.single, he, he']
    · ext (i | i) (j | j) <;>
        simp [Matrix.mul_apply, IdemModule.Datum.single, IdemModule.Datum.sum, he, he', P, P',
          mul_sub, sub_mul]
  obtain ⟨i2⟩ := (IdemModule.Datum.nonempty_iso_iff _ (P.sum P')).2 hequiv
  obtain ⟨i3⟩ := IdemModule.Datum.nonempty_sum_iso P P'
  classical
  rcases hind.2 _ _ (i1 ≪≫ i2 ≪≫ i3 ≪≫ (biprodIsoProd _ _).symm) with hz | hz
  · have h0 := (isZero_iff_forall_eq_zero _).1 hz (IdemModule.row P.idem ())
    have h1 := congrArg (fun v : IdemModule.carrier P.matrix => (v : Unit → A) ()) h0
    simp only [IdemModule.coe_row] at h1
    exact hne0 h1
  · have h0 := (isZero_iff_forall_eq_zero _).1 hz (IdemModule.row P'.idem ())
    have h1 := congrArg (fun v : IdemModule.carrier P'.matrix => (v : Unit → A) ()) h0
    simp only [IdemModule.coe_row] at h1
    exact hne1 (sub_eq_zero.1 h1).symm

/-- The regular module of a graded ring is indecomposable exactly when the ring is not zero and
its idempotents of degree `0` are `0` and `1`. -/
theorem indecomposable_regular_iff :
    Indecomposable (regular 𝒜) ↔
      (1 : A) ≠ 0 ∧ ∀ e ∈ 𝒜 0, e * e = e → e = 0 ∨ e = 1 := by
  refine ⟨fun h => ⟨fun h1 => h.1 ((isZero_iff_forall_eq_zero _).2 fun x => ?_),
    fun e he0 he => ?_⟩, fun h => indecomposable_regular_of_idempotent h.1 h.2⟩
  · have h2 : (show A from x) = (show A from x) * 1 := (mul_one _).symm
    rw [h1, mul_zero] at h2
    exact h2
  · by_contra hcon
    rw [not_or] at hcon
    exact not_indecomposable_regular he0 he hcon.1 hcon.2 h

end Idempotent

end GradedModuleCatB

namespace KTheory.GradedK0

open GradedModuleCatB

variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℤ → σ} [GradedRing 𝒜]

/-- The class of the regular module is the class of the matrix of size one with entry `1` and
shift `0`. -/
theorem of_regular_eq_ofMatrix
    (h₁ : (Matrix.of fun _ _ : Unit => (1 : A)) * (Matrix.of fun _ _ : Unit => (1 : A)) =
      Matrix.of fun _ _ : Unit => (1 : A))
    (h₂ : IdemModule.IsHomog 𝒜 (fun _ : Unit => (0 : ℤ)) (fun _ : Unit => (0 : ℤ))
      (Matrix.of fun _ _ : Unit => (1 : A))) :
    GradedK0.of (regular 𝒜) isFGProjective_regular =
      ofMatrix (fun _ : Unit => (0 : ℤ)) (Matrix.of fun _ _ : Unit => (1 : A)) h₁ h₂ := by
  obtain ⟨e⟩ := IdemModule.Datum.nonempty_regular_iso_single (𝒜 := 𝒜)
  exact of_eq_of_iso e _ _

/-- The class of a graded module isomorphic to the shift `N{s}` is `q ^ s` times the class of
`N`. -/
theorem of_eq_T_smul_of_iso_shift {M N : GradedModuleCatB 𝒜} (hM : isFGProjective 𝒜 M)
    (hN : isFGProjective 𝒜 N) {s : ℤ} (e : M ≅ N.shift s) :
    GradedK0.of M hM = (LaurentPolynomial.T s : LaurentPolynomial ℤ) • GradedK0.of N hN :=
  (of_eq_of_iso e hM ((isFGProjective_shift_iff s N).2 hN)).trans (T_smul_of_eq s hN).symm

end KTheory.GradedK0

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k)

/-- The homomorphism `R(i) → k[x]` sending the dot to `x` is injective. -/
theorem toPolynomial_injective (i : I) : Function.Injective (toPolynomial Q i) := by
  obtain ⟨s⟩ := Seq.nonempty ({i} : Multiset I)
  have a : Fin (Multiset.card ({i} : Multiset I)) := ⟨0, by simp⟩
  have hb := aeval_dot_bijective Q i a s
  intro x y hxy
  obtain ⟨p, rfl⟩ := hb.2 x
  obtain ⟨q, rfl⟩ := hb.2 y
  have hp : ∀ r : Polynomial k, toPolynomial Q i (Polynomial.aeval (dot Q a s) r) = r := by
    intro r
    rw [← Polynomial.aeval_algHom_apply]
    simp [toPolynomial]
  rw [hp, hp] at hxy
  rw [hxy]

/-- The algebra `R(i) = k[x]` over a domain has no zero divisors. -/
theorem noZeroDivisors_singleton [IsDomain k] (i : I) :
    NoZeroDivisors (KLRAlgebra Q ({i} : Multiset I)) :=
  (toPolynomial_injective Q i).noZeroDivisors _ (map_zero _) (map_mul _)

/-- The algebra `R(i)` over a nonzero ring is not zero. -/
theorem nontrivial_singleton [Nontrivial k] (i : I) :
    Nontrivial (KLRAlgebra Q ({i} : Multiset I)) :=
  ⟨⟨1, 0, one_ne_zero_singleton Q i⟩⟩

/-- The image in `k[x]` of a homogeneous element of `R(i)` of degree `d ≠ 0` has constant
coefficient zero: a product of generators of nonzero degree contains a dot. -/
theorem coeff_zero_toPolynomial_of_mem_grading (i : I) {d : ℤ} (hd : d ≠ 0)
    {x : KLRAlgebra Q ({i} : Multiset I)} (hx : x ∈ grading c Q ({i} : Multiset I) d) :
    (toPolynomial Q i x).coeff 0 = 0 := by
  have key : ∀ l : List (Gen ({i} : Multiset I)), (l.map (genDegree c)).sum ≠ 0 →
      (toPolynomial Q i (l.map fun g => mk Q (FreeAlgebra.ι k g)).prod).coeff 0 = 0 := by
    intro l
    induction l with
    | nil => exact fun h => absurd rfl h
    | cons g l ih =>
      intro h
      rw [List.map_cons, List.prod_cons, map_mul, Polynomial.mul_coeff_zero]
      rcases g with s | ⟨a, s⟩ | ⟨a, s⟩
      · have h' : (l.map (genDegree c)).sum ≠ 0 := by
          rw [List.map_cons, List.sum_cons] at h
          have h0 : genDegree c (Sum.inl s : Gen ({i} : Multiset I)) = 0 := rfl
          rwa [h0, zero_add] at h
        rw [ih h', mul_zero]
      · have h1 : toPolynomial Q i (mk Q (FreeAlgebra.ι k (Sum.inr (Sum.inl (a, s))))) =
            Polynomial.X := liftNil_dot Q _ _ _ _ _ _ _ _ _ _ a s
        rw [h1, Polynomial.coeff_X_zero, zero_mul]
      · exact (not_fin_singleton i a).elim
  rw [grading] at hx
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro y ⟨l, hl, rfl⟩
    exact key l (hl ▸ hd)
  · simp
  · intro a b _ _ ha hb
    rw [map_add, Polynomial.coeff_add, ha, hb, add_zero]
  · intro r a _ ha
    rw [map_smul, Polynomial.coeff_smul, ha, smul_zero]

variable [Fact (IsHomogeneous c Q)]

/-- The algebra `R(i) = k[x]` over a domain is indecomposable as a graded module over
itself. -/
theorem indecomposable_regular_singleton [IsDomain k] (i : I) :
    Indecomposable (GradedModuleCatB.regular (grading c Q ({i} : Multiset I))) :=
  haveI := noZeroDivisors_singleton Q i
  haveI := nontrivial_singleton Q i
  GradedModuleCatB.indecomposable_regular

/-- Every grading shift of the algebra `R(i) = k[x]` over a domain is indecomposable as a
graded module over `R(i)`. -/
theorem indecomposable_regular_singleton_shift [IsDomain k] (i : I) (s : ℤ) :
    Indecomposable ((GradedModuleCatB.regular (grading c Q ({i} : Multiset I))).shift s) :=
  haveI := noZeroDivisors_singleton Q i
  haveI := nontrivial_singleton Q i
  GradedModuleCatB.indecomposable_regular_shift s

end KLRAlgebra

namespace KLRAlgebra

open GradedModuleCatB

section Ring

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k)

/-- Over a domain, the idempotents of `R(0) = k` are `0` and `1`. -/
theorem eq_zero_or_eq_one_of_idempotent_zero [IsDomain k] {e : KLRAlgebra Q (0 : Multiset I)}
    (he : e * e = e) : e = 0 ∨ e = 1 := by
  obtain ⟨r, rfl⟩ := (algebraMap_zero_bijective Q).2 e
  rw [← map_mul] at he
  have h : r * (r - 1) = 0 := by
    rw [mul_sub, mul_one, (algebraMap_zero_bijective Q).1 he, sub_self]
  rcases mul_eq_zero.1 h with h | h
  · left
    rw [h, map_zero]
  · right
    rw [sub_eq_zero.1 h, map_one]

/-- Over a nonzero ring, the idempotent `e_{i,2}` of `R(2i)` is neither `0` nor `1`. -/
theorem nilIdem_two_ne [Nontrivial k] (i : I) : nilIdem Q i 2 ≠ 0 ∧ nilIdem Q i 2 ≠ 1 := by
  have aux : ∀ (ν : Multiset I) (_ : ν = {i, i}) (a : Fin (Multiset.card ν - 1)),
      ∃ ρ : KLRAlgebra Q ν →ₐ[k] Matrix (Fin 2) (Fin 2) k,
        ρ (dotSum Q (lo a)) = nilX ∧ ρ (crossSum Q a) = nilT := by
    intro ν hν a
    subst hν
    obtain ⟨s⟩ := Seq.nonempty ({i, i} : Multiset I)
    have h1 : idem Q s = 1 := idem_eq_one_of_forall_eq Q (forall_eq_pair i) s
    have ha : (lo a : Fin (Multiset.card ({i, i} : Multiset I))).1 = 0 := by
      have h2 := a.2
      have h3 := card_pair i
      simp only [lo_val]
      omega
    refine ⟨nilRep Q i, ?_, ?_⟩
    · rw [← mul_one (dotSum Q (lo a)), ← h1, dotSum_mul_idem, nilRep_dot, if_pos ha]
    · rw [← mul_one (crossSum Q a), ← h1, crossSum_mul_idem, nilRep_cross]
  have a : Fin (Multiset.card (2 • ({i} : Multiset I)) - 1) := ⟨0, by simp⟩
  obtain ⟨ρ, h1, h2⟩ := aux (2 • {i}) (by simp [two_nsmul]) a
  have key : ρ (nilIdem Q i 2) = nilX * nilT := by
    have h3 : nilIdem Q i 2 = dotSum Q (lo a) * crossSum Q a := by
      have ha : a.1 = 0 := by
        have h1 := a.2
        have h2 := card_nsmul_singleton i 2
        omega
      have h1 : dotAt Q (2 • ({i} : Multiset I)) 0 = dotSum Q (lo a) := by
        rw [← dotAt_val]
        simp only [lo_val, ha]
      have h2 : crossAt Q (2 • ({i} : Multiset I)) 0 = crossSum Q a := by
        rw [← crossAt_val, ha]
      rw [nilIdem_eq]
      simp only [nilStair_succ, nilStair_zero, nilDots_succ, nilDots_zero, nilLong_succ,
        nilLong_zero, nilCyc_succ, nilCyc_zero, one_mul, mul_one, h1, h2]
    rw [h3, map_mul, h1, h2]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h3 := congrArg ρ h
    rw [key, map_zero] at h3
    have h4 := congrFun (congrFun h3 1) 1
    simp [nilT, nilX, Matrix.mul_apply, Fin.sum_univ_two] at h4
  · have h3 := congrArg ρ h
    rw [key, map_one] at h3
    have h4 := congrFun (congrFun h3 0) 0
    simp [nilT, nilX, Matrix.mul_apply, Fin.sum_univ_two] at h4

variable [Fact (IsHomogeneous c Q)]

/-- Over a domain, `R(0) = k` is indecomposable as a graded module over itself. -/
theorem indecomposable_regular_zero [IsDomain k] :
    Indecomposable (regular (grading c Q (0 : Multiset I))) :=
  indecomposable_regular_of_idempotent (one_ne_zero_zero Q)
    fun _ _ he => eq_zero_or_eq_one_of_idempotent_zero Q he

/-- Over a nonzero ring, `R(2i)` is decomposable as a graded module over itself: it is the
direct sum of `R(2i) e_{i,2}` and `R(2i) (1 - e_{i,2})`. -/
theorem not_indecomposable_regular_two [Nontrivial k] (i : I) :
    ¬Indecomposable (regular (grading c Q (2 • ({i} : Multiset I)))) :=
  not_indecomposable_regular (nilIdem_mem_grading Q c i 2) (nilIdem_mul_self Q i 2)
    (nilIdem_two_ne Q i).1 (nilIdem_two_ne Q i).2

end Ring

section Divided

open KTheory

open scoped DirectSum TensorProduct

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]
  [hc : Fact (∀ i j, c i j = c j i)]

/-- For a single vertex `i` the class `[P_i]` is the class of `R(i)` as a module over
itself. -/
theorem K0.divClass_single_eq_of_regular [DecidableEq I] [Fact (∀ i, c i i = 2)] (i : I) :
    K0.divClass c Q [(i, 1)] = DirectSum.of (K₀ c Q) {i}
      (GradedK0.of (regular (grading c Q ({i} : Multiset I))) isFGProjective_regular) := by
  have hidem : divIdem Q [(i, 1)] = 1 := by
    have h := juxt_tmul_one Q (ν := (1 : ℕ) • ({i} : Multiset I)) 1
    change juxt Q _ _ (nilIdem Q i 1 ⊗ₜ[k] (1 : KLRAlgebra Q 0)) = 1
    rw [nilIdem_one]
    exact (congr Q (add_zero _)).injective (h.trans (map_one _).symm)
  have key : ∀ (ν : Multiset I) (_ : ν = {i}),
      DirectSum.of (K₀ c Q) ν (GradedK0.of (regular (grading c Q ν)) isFGProjective_regular) =
        DirectSum.of (K₀ c Q) {i}
          (GradedK0.of (regular (grading c Q ({i} : Multiset I))) isFGProjective_regular) := by
    intro ν hν
    subst hν
    rfl
  rw [← key (divContent [(i, 1)]) (by simp [divContent])]
  refine congrArg (DirectSum.of (K₀ c Q) (divContent [(i, 1)])) ?_
  rw [GradedK0.of_regular_eq_ofMatrix (Matrix.ext fun _ _ => by simp [Matrix.mul_apply])
    (fun _ _ => by simpa using SetLike.GradedOne.one_mem)]
  refine GradedK0.ofMatrix_congr ?_ ?_ _ _ _ _
  · funext _
    simp [divShift]
  · ext
    rw [Matrix.of_apply, Matrix.of_apply, hidem, psi_one]

end Divided

section Field

open KTheory LaurentPolynomial

variable {I : Type u} {k : Type v} [Field k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]

/-- The graded dimension of `R(0) = k` as a module over itself is `1`. -/
theorem gdim_regular :
    gdim c Q (regular (grading c Q (0 : Multiset I))) isFGProjective_regular = 1 := by
  rw [← K0.gdim_of, ← K0.one_eq_of_regular, K0.gdim_one]

/-- Over a field, the classes of the shifts `R(0){s}` of `R(0) = k` are pairwise distinct. -/
theorem K0.T_smul_one_injective {s t : ℤ}
    (h : (T s : ℤ[T;T⁻¹]) • K0.one c Q (I := I) = (T t : ℤ[T;T⁻¹]) • K0.one c Q) : s = t := by
  have h1 := congrArg (K0.gdim c Q) h
  rw [map_smul, map_smul, K0.gdim_one, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h1
  have h2 := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff t) h1
  simp only [T_apply, if_true] at h2
  by_contra hst
  rw [if_neg hst] at h2
  exact zero_ne_one h2

/-- The graded dimension of a zero module over `R(0) = k` is `0`. -/
theorem gdim_eq_zero_of_isZero {M : GradedModuleCatB (grading c Q (0 : Multiset I))}
    (hM : isFGProjective (grading c Q 0) M) (hz : IsZero M) : gdim c Q M hM = 0 := by
  let _ := moduleBase c Q M
  have : Subsingleton M := ⟨fun x y =>
    ((isZero_iff_forall_eq_zero M).1 hz x).trans ((isZero_iff_forall_eq_zero M).1 hz y).symm⟩
  rw [gdim_eq_sum_T c Q hM (Module.Basis.empty M : Module.Basis (Fin 0) k M)
    (δ := fun _ => 0) fun j => j.elim0]
  simp

/-- Every sum of powers of `q` is the graded dimension of a finitely generated graded module
over `R(0) = k`. -/
theorem exists_gdim_eq_sum {J : Type} (s : Finset J) (δ : J → ℤ) :
    ∃ (N : GradedModuleCatB (grading c Q (0 : Multiset I)))
      (hN : isFGProjective (grading c Q 0) N), gdim c Q N hN = ∑ j ∈ s, (T (δ j) : ℤ[T;T⁻¹]) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨zeroObj _, isFGProjective_zeroObj, by
      rw [gdim_eq_zero_of_isZero c Q _ isZero_zeroObj, Finset.sum_empty]⟩
  | insert j s hj ih =>
    obtain ⟨N, hN, h⟩ := ih
    refine ⟨((regular (grading c Q (0 : Multiset I))).shift (δ j)).prod N,
      isFGProjective_prod ((isFGProjective_shift_iff _ _).2 isFGProjective_regular) hN, ?_⟩
    rw [gdim_prod c Q ((isFGProjective_shift_iff _ _).2 isFGProjective_regular) hN,
      gdim_shift c Q (δ j) isFGProjective_regular, gdim_regular, mul_one, h,
      Finset.sum_insert hj]

/-- Over a field, an indecomposable finitely generated graded module over `R(0) = k` is a
shift of `R(0)`. -/
theorem exists_iso_shift_regular_zero {M : GradedModuleCatB (grading c Q (0 : Multiset I))}
    (hM : isFGProjective (grading c Q 0) M) (hind : Indecomposable M) :
    ∃ s : ℤ, Nonempty (M ≅ (regular (grading c Q (0 : Multiset I))).shift s) := by
  classical
  let _ := moduleBase c Q M
  have := finite_base_of_isFGProjective c Q hM
  obtain ⟨J, _, b, δ, hb⟩ := exists_homogeneous_basis c Q M
  have hJ : Nonempty J := by
    by_contra hJ
    rw [not_nonempty_iff] at hJ
    refine hind.1 ((isZero_iff_forall_eq_zero M).2 fun x => ?_)
    rw [← b.sum_repr x]
    exact Finset.sum_eq_zero fun j _ => (hJ.false j).elim
  obtain ⟨j₀⟩ := hJ
  obtain ⟨N, hN, hNdim⟩ := exists_gdim_eq_sum c Q (Finset.univ.erase j₀) δ
  have hR : isFGProjective (grading c Q (0 : Multiset I))
      ((regular (grading c Q (0 : Multiset I))).shift (δ j₀)) :=
    (isFGProjective_shift_iff _ _).2 isFGProjective_regular
  have hRdim : gdim c Q _ hR = T (δ j₀) := by
    rw [gdim_shift c Q (δ j₀) isFGProjective_regular, gdim_regular, mul_one]
  have hMdim : gdim c Q M hM = T (δ j₀) + gdim c Q N hN := by
    rw [gdim_eq_sum_T c Q hM b hb, hNdim]
    exact (Finset.add_sum_erase _ (fun j => (T (δ j) : ℤ[T;T⁻¹])) (Finset.mem_univ j₀)).symm
  obtain ⟨e⟩ := nonempty_iso_of_gdim_eq c Q hM (isFGProjective_prod hR hN)
    (by rw [gdim_prod c Q hR hN, hRdim, hMdim])
  rcases ((indecomposable_iff_prod M).1 hind).2 _ _ ⟨e⟩ with hz | hz
  · exfalso
    have h1 := (isZero_iff_forall_eq_zero _).1 hz
      (show (regular (grading c Q (0 : Multiset I))).shift (δ j₀) from
        (1 : KLRAlgebra Q (0 : Multiset I)))
    exact one_ne_zero_zero Q h1
  · exact ⟨δ j₀, nonempty_iso_of_gdim_eq c Q hM hR
      (by rw [hMdim, gdim_eq_zero_of_isZero c Q hN hz, add_zero, hRdim])⟩

end Field

end KLRAlgebra
