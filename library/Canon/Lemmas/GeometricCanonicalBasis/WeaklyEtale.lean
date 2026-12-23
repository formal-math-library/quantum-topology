import Canon.Lemmas.StatementNotions.EtaleCohomology.Covers.StrictLocalization
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Ideal.Pure

/-!
# Weakly étale algebras

Basic facts on weakly étale algebras and morphisms: filtered colimits of étale algebras are weakly
étale, and every ring has a faithfully flat algebra of this kind over which all étale covers split.
-/

universe u

open CategoryTheory Limits TensorProduct StatementNotions StatementNotions.EtaleCohomology

namespace ComparisonTheorems.GeometricCanonicalBasis

section

variable {R : Type u} [CommRing R] {C : Type u} [CommRing C] [Algebra R C]

/-- A solution of a polynomial equation in a filtered colimit of étale algebras comes from a
solution in an étale algebra. -/
theorem exists_etale_aeval_eq_zero (hC : ObjectProperty.ind.{u} (etaleAlgebras R) (.of R C))
    {ι : Type} [Finite ι] {x : ι → C} {p : MvPolynomial ι R} (hp : MvPolynomial.aeval x p = 0) :
    ∃ (E : Type u) (_ : CommRing E) (_ : Algebra R E) (_ : Algebra.Etale R E) (φ : E →ₐ[R] C)
      (y : ι → E), (∀ i, φ (y i) = x i) ∧ MvPolynomial.aeval y p = 0 := by
  obtain ⟨J, _, _, D, hD⟩ := hC
  let I : Ideal (MvPolynomial ι R) := .span {p}
  have : Algebra.FinitePresentation R (MvPolynomial ι R ⧸ I) :=
    .quotient (by exact ⟨{p}, by simp [I]⟩)
  obtain ⟨j, f, hf⟩ := exists_comp_eq_of_isColimit D.isColimit
    (Ideal.Quotient.liftₐ I (MvPolynomial.aeval x) fun a ha ↦ by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ha
      simp [hp])
  refine ⟨D.diag.obj j, inferInstance, inferInstance, hD j, (D.ι.app j).hom,
    fun i ↦ f (Ideal.Quotient.mk I (.X i)), fun i ↦ ?_, ?_⟩
  · exact (DFunLike.congr_fun hf (Ideal.Quotient.mk I (.X i))).trans (MvPolynomial.aeval_X x i)
  · have h : MvPolynomial.aeval (fun i ↦ f (Ideal.Quotient.mk I (.X i))) =
        f.comp (Ideal.Quotient.mkₐ R I) := by ext; simp
    rw [h, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self p), map_zero]

/-- A filtered colimit of étale algebras is flat. -/
theorem flat_of_ind_etaleAlgebras (hC : ObjectProperty.ind.{u} (etaleAlgebras R) (.of R C)) :
    Module.Flat R C := by
  refine Module.Flat.iff_forall_isTrivialRelation.2 fun {l f x} h ↦ ?_
  obtain ⟨E, _, _, _, φ, y, hy, h⟩ := exists_etale_aeval_eq_zero hC (x := x)
    (p := ∑ i, MvPolynomial.C (f i) * .X i) (by simpa [Algebra.smul_def] using h)
  obtain ⟨k, a, z, hz, ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (f := f) (x := y)
    (by simpa [Algebra.smul_def] using h)
  exact ⟨k, a, φ ∘ z, fun i ↦ by simp [← hy, hz], ha⟩

/-- A surjective ring homomorphism is flat if its kernel is killed by elements that lift one. -/
theorem flat_of_surjective {A B : Type*} [CommRing A] [CommRing B] {f : A →+* B}
    (hf : Function.Surjective f) (h : ∀ a, f a = 0 → ∃ e, f e = 1 ∧ a * e = 0) : f.Flat := by
  have : (RingHom.ker f).Pure := .of_inf_eq_mul _ fun J _ ↦ by
    refine le_antisymm (fun a ha ↦ ?_) Ideal.mul_le_inf
    obtain ⟨e, he, hae⟩ := h a ha.1
    rw [mul_comm, show a = a * (1 - e) by rw [mul_sub, mul_one, hae, sub_zero]]
    exact Ideal.mul_mem_mul ha.2 (by simp [RingHom.mem_ker, he])
  have h₁ : (Ideal.Quotient.mk (RingHom.ker f)).Flat := RingHom.flat_algebraMap_iff.2 this
  exact h₁.comp (.of_bijective (f.quotientKerEquivOfSurjective hf).bijective)

/-- In the square of an étale algebra the kernel of the multiplication is killed by an element that
is mapped to one. -/
theorem exists_mul_eq_zero_of_lmul_eq_zero {E : Type*} [CommRing E] [Algebra R E]
    [Algebra.Etale R E] : ∃ e : E ⊗[R] E, Algebra.TensorProduct.lmul' R e = 1 ∧
      ∀ z, Algebra.TensorProduct.lmul' R z = 0 → z * e = 0 := by
  refine ⟨Algebra.FormallyUnramified.elem R E, Algebra.FormallyUnramified.lmul_elem, fun z hz ↦ ?_⟩
  have h (z : E ⊗[R] E) : z * Algebra.FormallyUnramified.elem R E =
      (Algebra.TensorProduct.lmul' R z ⊗ₜ 1) * Algebra.FormallyUnramified.elem R E := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [add_mul, hx, hy, map_add, TensorProduct.add_tmul, add_mul]
    | tmul a b =>
      rw [show a ⊗ₜ[R] b = (a ⊗ₜ 1) * (1 ⊗ₜ b) by simp, mul_assoc,
        Algebra.FormallyUnramified.one_tmul_mul_elem, ← mul_assoc]
      simp
  rw [h, hz, TensorProduct.zero_tmul, zero_mul]

/-- A filtered colimit of étale algebras is weakly étale. -/
theorem weaklyEtale_of_ind_etaleAlgebras
    (hC : ObjectProperty.ind.{u} (etaleAlgebras R) (.of R C)) : Algebra.WeaklyEtale R C where
  flat := flat_of_ind_etaleAlgebras hC
  flat_lmul' := by
    refine flat_of_surjective (fun c ↦ ⟨c ⊗ₜ 1, by simp⟩) fun z hz ↦ ?_
    obtain ⟨n, a, b, rfl⟩ := TensorProduct.exists_sum_tmul_eq z
    obtain ⟨E, _, _, _, φ, y, hy, h⟩ := exists_etale_aeval_eq_zero hC (x := Sum.elim a b)
      (p := ∑ i, .X (.inl i) * .X (.inr i)) (by simpa using hz)
    obtain ⟨e, he, h'⟩ := exists_mul_eq_zero_of_lmul_eq_zero (R := R) (E := E)
    let ψ := Algebra.TensorProduct.map φ φ
    have hψ : (Algebra.TensorProduct.lmul' R).comp ψ = φ.comp (Algebra.TensorProduct.lmul' R) := by
      ext <;> simp [ψ]
    refine ⟨ψ e, ?_, ?_⟩
    · exact (DFunLike.congr_fun hψ e).trans (by simp [he])
    · have := congrArg ψ (h' (∑ i, y (.inl i) ⊗ₜ y (.inr i)) (by simpa using h))
      simpa [ψ, hy] using this

end

section

open AlgebraicGeometry

set_option backward.isDefEq.respectTransparency.types false in
/-- An algebra is weakly étale if and only if the morphism of affine schemes is. -/
theorem weaklyEtale_SpecMap_iff (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    WeaklyEtale (Spec.map (CommRingCat.ofHom (algebraMap R S))) ↔ Algebra.WeaklyEtale R S := by
  rw [weaklyEtale_iff, Algebra.weaklyEtale_iff, Flat.SpecMap_iff, diagonal_SpecMap,
    MorphismProperty.cancel_right_of_respectsIso (P := @Flat), Flat.SpecMap_iff]
  exact and_congr RingHom.flat_algebraMap_iff .rfl

/-- Homomorphisms between weakly étale algebras are weakly étale. -/
theorem weaklyEtale_of_isScalarTower (R S T : Type u) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T] [Algebra.WeaklyEtale R S]
    [Algebra.WeaklyEtale R T] : Algebra.WeaklyEtale S T := by
  rw [← weaklyEtale_SpecMap_iff]
  have := (weaklyEtale_SpecMap_iff R S).2 inferInstance
  have : WeaklyEtale (Spec.map (CommRingCat.ofHom (algebraMap S T)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
    exact (weaklyEtale_SpecMap_iff R T).2 inferInstance
  exact .of_comp _ (Spec.map (CommRingCat.ofHom (algebraMap R S)))

end

section

/-- A product of rings over which all étale covers split is a ring of this kind. -/
instance hasEtaleSections_pi {ι : Type u} (K : ι → Type u) [∀ i, CommRing (K i)]
    [∀ i, HasEtaleSections (K i)] : HasEtaleSections (∀ i, K i) where
  nonempty_algHom E _ _ _ _ := by
    let (i : ι) : Algebra (∀ i, K i) (K i) := (Pi.evalRingHom K i).toAlgebra
    let s (i : ι) : K i ⊗[∀ i, K i] E →ₐ[K i] K i :=
      (HasEtaleSections.nonempty_algHom (C := K i) _).some
    refine ⟨⟨RingHom.pi fun i ↦ (s i).toRingHom.comp
      (Algebra.TensorProduct.includeRight : E →ₐ[∀ i, K i] K i ⊗[∀ i, K i] E).toRingHom,
      fun k ↦ funext fun i ↦ ?_⟩⟩
    refine (congrArg (s i) (AlgHom.commutes _ k)).trans ?_
    exact (s i).commutes (k i)

/-- Every ring has a faithfully flat algebra that is a filtered colimit of étale algebras and over
which all étale covers split. -/
theorem exists_hasEtaleSections (B : Type u) [CommRing B] : ∃ (C : Type u) (_ : CommRing C)
    (_ : Algebra B C), HasEtaleSections C ∧ Module.FaithfullyFlat B C ∧
      ObjectProperty.ind.{u} (etaleAlgebras B) (.of B C) := by
  let X := CommAlgCat.of B (∀ p : PrimeSpectrum B, AlgebraicClosure p.asIdeal.ResidueField)
  have : HasEtaleSections X := hasEtaleSections_pi _
  have h : ObjectProperty.ind.{u} (etaleAlgebras B) (.of B (germs X)) :=
    ObjectProperty.of_essentiallySmall_index
      ⟨_, _, colimit.isColimit (Neighbourhood.diagram X)⟩ fun N ↦ N.left.2
  have := flat_of_ind_etaleAlgebras h
  refine ⟨germs X, inferInstance, inferInstance, inferInstance, ?_, h⟩
  refine Module.FaithfullyFlat.of_comap_surjective fun p ↦ ?_
  let φ : germs X →ₐ[B] AlgebraicClosure p.asIdeal.ResidueField :=
    (Pi.evalAlgHom B (fun p : PrimeSpectrum B ↦ AlgebraicClosure p.asIdeal.ResidueField) p).comp
      (germs.eval X)
  refine ⟨⟨RingHom.ker φ, RingHom.ker_isPrime _⟩, PrimeSpectrum.ext (Ideal.ext fun b ↦ ?_)⟩
  change φ (algebraMap B _ b) = 0 ↔ _
  rw [φ.commutes, IsScalarTower.algebraMap_apply B p.asIdeal.ResidueField, map_eq_zero,
    Ideal.algebraMap_residueField_eq_zero]

end

end ComparisonTheorems.GeometricCanonicalBasis
