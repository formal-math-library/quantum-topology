import Canon.Lemmas.GeometricCanonicalBasis.WeaklyEtale
import Mathlib.Algebra.Category.CommAlgCat.Monoidal
import Mathlib.CategoryTheory.Limits.Constructions.Filtered
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
# Filtered colimits of weakly étale algebras

Filtered colimits of weakly étale algebras are weakly étale, and the same holds for faithfully flat
algebras. So the tensor product of any family of faithfully flat weakly étale algebras, finite or
infinite, is again faithfully flat and weakly étale.

## Main results

* `weaklyEtale_of_isColimit`, `faithfullyFlat_of_isColimit`: filtered colimits.
* `exists_weaklyEtale_forall_algHom`: a common refinement of a family of covers.
-/

universe u

open CategoryTheory Limits TensorProduct StatementNotions.EtaleCohomology

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {R : Type u} [CommRing R]

/-- The elements of the kernel of a surjective flat ring homomorphism are killed by elements that
lift one. -/
lemma exists_eq_one_of_flat {A B : Type*} [CommRing A] [CommRing B] {f : A →+* B} (hf : f.Flat)
    (hf' : Function.Surjective f) {a : A} (ha : f a = 0) : ∃ e, f e = 1 ∧ a * e = 0 := by
  let g := RingHom.quotientKerEquivOfSurjective hf'
  have h : (Ideal.Quotient.mk (RingHom.ker f)).Flat := by
    rw [← show g.symm.toRingHom.comp f = Ideal.Quotient.mk (RingHom.ker f) from
      RingHom.ext fun a ↦ g.symm_apply_eq.2 rfl]
    exact hf.comp (.of_bijective g.symm.bijective)
  have : (RingHom.ker f).Pure := RingHom.flat_algebraMap_iff.1 h
  obtain ⟨e, he, h⟩ := Ideal.exists_eq_mul_of_pure (I := RingHom.ker f) ha
  exact ⟨1 - e, by simp [RingHom.mem_ker.1 he], by rw [mul_sub, mul_one, ← h, sub_self]⟩

section Filtered

variable {J : Type u} [Category.{u} J] [IsFiltered J] {D : J ⥤ CommAlgCat.{u} R} {c : Cocone D}
  (hc : IsColimit c)

include hc

/-- A solution of a polynomial equation in a filtered colimit of algebras comes from a solution in
one of them. -/
theorem exists_aeval_eq_zero_of_isColimit {ι : Type} [Finite ι] {x : ι → c.pt}
    {p : MvPolynomial ι R} (hp : MvPolynomial.aeval x p = 0) :
    ∃ (j : J) (y : ι → D.obj j), (∀ i, (c.ι.app j).hom (y i) = x i) ∧
      MvPolynomial.aeval y p = 0 := by
  let I : Ideal (MvPolynomial ι R) := .span {p}
  have : Algebra.FinitePresentation R (MvPolynomial ι R ⧸ I) :=
    .quotient (by exact ⟨{p}, by simp [I]⟩)
  obtain ⟨j, f, hf⟩ := exists_comp_eq_of_isColimit hc
    (Ideal.Quotient.liftₐ I (MvPolynomial.aeval x) fun a ha ↦ by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ha
      simp [hp])
  refine ⟨j, fun i ↦ f (Ideal.Quotient.mk I (.X i)), fun i ↦ ?_, ?_⟩
  · exact (DFunLike.congr_fun hf (Ideal.Quotient.mk I (.X i))).trans (MvPolynomial.aeval_X x i)
  · have h : MvPolynomial.aeval (fun i ↦ f (Ideal.Quotient.mk I (.X i))) =
        f.comp (Ideal.Quotient.mkₐ R I) := by ext; simp
    rw [h, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self p), map_zero]

/-- A filtered colimit of flat algebras is flat. -/
theorem flat_of_isColimit (h : ∀ j, Module.Flat R (D.obj j)) : Module.Flat R c.pt := by
  refine Module.Flat.iff_forall_isTrivialRelation.2 fun {l f x} hx ↦ ?_
  obtain ⟨j, y, hy, hj⟩ := exists_aeval_eq_zero_of_isColimit hc (x := x)
    (p := ∑ i, MvPolynomial.C (f i) * .X i) (by simpa [Algebra.smul_def] using hx)
  obtain ⟨k, a, z, hz, ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (f := f) (x := y)
    (by simpa [Algebra.smul_def] using hj)
  exact ⟨k, a, (c.ι.app j).hom ∘ z, fun i ↦ by simp [← hy, hz], ha⟩

/-- A filtered colimit of faithfully flat algebras is faithfully flat. -/
theorem faithfullyFlat_of_isColimit (h : ∀ j, Module.FaithfullyFlat R (D.obj j)) :
    Module.FaithfullyFlat R c.pt := by
  refine (Module.FaithfullyFlat.iff_flat_and_proper_ideal _ _).2
    ⟨flat_of_isColimit hc fun _ ↦ inferInstance, fun I hI hI' ↦ ?_⟩
  obtain ⟨a, ha, h1⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum I id (1 : c.pt)).1
    (by simp [hI'])
  let e := a.support.equivFin
  obtain ⟨j, y, -, hj⟩ := exists_aeval_eq_zero_of_isColimit hc (x := fun i ↦ (e.symm i).1)
    (p := ∑ i, MvPolynomial.C (a (e.symm i)) * .X i - 1) (by
      rw [Finsupp.sum, ← Finset.sum_coe_sort, ← e.symm.sum_comp] at h1
      simpa [Algebra.smul_def, sub_eq_zero] using h1)
  refine ((Module.FaithfullyFlat.iff_flat_and_proper_ideal R (D.obj j)).1 (h j)).2 I hI
    (eq_top_iff.2 fun z _ ↦ ?_)
  have hz : ∑ i, a (e.symm i) • (y i * z) = z := by
    simp_rw [← smul_mul_assoc, ← Finset.sum_mul]
    rw [show ∑ i, a (e.symm i) • y i = 1 by simpa [Algebra.smul_def, sub_eq_zero] using hj, one_mul]
  rw [← hz]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem_smul (ha _) trivial

/-- A filtered colimit of weakly étale algebras is weakly étale. -/
theorem weaklyEtale_of_isColimit (h : ∀ j, Algebra.WeaklyEtale R (D.obj j)) :
    Algebra.WeaklyEtale R c.pt where
  flat := flat_of_isColimit hc fun _ ↦ inferInstance
  flat_lmul' := by
    refine flat_of_surjective (fun c ↦ ⟨c ⊗ₜ 1, by simp⟩) fun z hz ↦ ?_
    obtain ⟨n, a, b, rfl⟩ := TensorProduct.exists_sum_tmul_eq z
    obtain ⟨j, y, hy, hj⟩ := exists_aeval_eq_zero_of_isColimit hc (x := Sum.elim a b)
      (p := ∑ i, .X (.inl i) * .X (.inr i)) (by simpa using hz)
    let φ := (c.ι.app j).hom
    let ψ := Algebra.TensorProduct.map φ φ
    have hψ : (Algebra.TensorProduct.lmul' R).comp ψ = φ.comp (Algebra.TensorProduct.lmul' R) := by
      ext <;> simp [ψ]
    obtain ⟨e, he, h'⟩ := exists_eq_one_of_flat (h j).flat_lmul' (fun c ↦ ⟨c ⊗ₜ 1, by simp⟩)
      (a := ∑ i, y (.inl i) ⊗ₜ y (.inr i)) (by simpa using hj)
    refine ⟨ψ e, ?_, ?_⟩
    · exact (DFunLike.congr_fun hψ e).trans ((congrArg φ he).trans (map_one φ))
    · have := congrArg ψ h'
      simpa [ψ, φ, hy] using this

end Filtered

variable (R) in
/-- The faithfully flat weakly étale algebras. -/
def weaklyEtaleCovers : ObjectProperty (CommAlgCat.{u} R) := fun B ↦
  Algebra.WeaklyEtale R B ∧ Module.FaithfullyFlat R B

instance : (weaklyEtaleCovers R).IsClosedUnderIsomorphisms where
  of_iso {A B} e h := by
    have := h.1
    have := h.2
    let e' := CommAlgCat.algEquivOfIso e
    let : Algebra A B := e'.toRingHom.toAlgebra
    have : IsScalarTower R A B := .of_algebraMap_eq fun r ↦ (e'.commutes r).symm
    have : Algebra.Etale A B := .of_equiv (A := A) (AlgEquiv.ofRingEquiv (f := e'.toRingEquiv)
      fun _ ↦ rfl)
    exact ⟨.trans R A B, .of_linearEquiv _ _ e'.symm.toLinearEquiv⟩

instance : (weaklyEtaleCovers R).IsClosedUnderFiniteCoproducts := by
  have : (weaklyEtaleCovers R).IsClosedUnderColimitsOfShape (Discrete.{0} PEmpty) := ⟨by
    rintro B ⟨p⟩
    refine (weaklyEtaleCovers R).prop_of_iso ((CommAlgCat.isInitialSelf (R := R)).uniqueUpToIso
      (IsColimit.equivOfNatIsoOfIso p.diag.uniqueFromEmpty _ _ (by
        exact Cocone.ext (Iso.refl _) (by rintro ⟨⟨⟩⟩)) p.isColimit)) ⟨?_, ?_⟩
    · exact inferInstanceAs (Algebra.WeaklyEtale R R)
    · exact inferInstanceAs (Module.FaithfullyFlat R R)⟩
  have : (weaklyEtaleCovers R).IsClosedUnderBinaryCoproducts := ⟨by
    rintro B ⟨p⟩
    obtain ⟨h₁, h₂⟩ := p.prop_diag_obj ⟨.left⟩
    obtain ⟨h₃, h₄⟩ := p.prop_diag_obj ⟨.right⟩
    refine (weaklyEtaleCovers R).prop_of_iso (IsColimit.coconePointsIsoOfNatIso
      (CommAlgCat.binaryCofanIsColimit _ _) p.isColimit (diagramIsoPair _).symm) ⟨?_, ?_⟩
    · exact .trans R (p.diag.obj ⟨.left⟩) (p.diag.obj ⟨.left⟩ ⊗[R] p.diag.obj ⟨.right⟩)
    · exact .trans R (p.diag.obj ⟨.left⟩) (p.diag.obj ⟨.left⟩ ⊗[R] p.diag.obj ⟨.right⟩)⟩
  exact .mk'

/-- Any family of faithfully flat weakly étale algebras, finite or infinite, has a common
refinement. -/
theorem exists_weaklyEtale_forall_algHom {ι : Type u} (B : ι → Type u) [∀ i, CommRing (B i)]
    [∀ i, Algebra R (B i)] [∀ i, Algebra.WeaklyEtale R (B i)] [∀ i, Module.FaithfullyFlat R (B i)] :
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra R C), Algebra.WeaklyEtale R C ∧
      Module.FaithfullyFlat R C ∧ ∀ i, Nonempty (B i →ₐ[R] C) := by
  classical
  let F (i : ι) : CommAlgCat.{u} R := .of R (B i)
  have h (s : Finset (Discrete ι)) : weaklyEtaleCovers R
      ((CoproductsFromFiniteFiltered.liftToFinsetObj (Discrete.functor F)).obj s) :=
    ObjectProperty.prop_coproduct _ fun i ↦ ⟨inferInstanceAs (Algebra.WeaklyEtale R (B _)),
      inferInstanceAs (Module.FaithfullyFlat R (B _))⟩
  let c := CoproductsFromFiniteFiltered.isColimitFiniteSubproductsCocone F
  exact ⟨(CoproductsFromFiniteFiltered.finiteSubcoproductsCocone F).pt, inferInstance,
    inferInstance, weaklyEtale_of_isColimit c fun s ↦ (h s).1,
    faithfullyFlat_of_isColimit c fun s ↦ (h s).2, fun i ↦ ⟨(Sigma.ι F i).hom⟩⟩

end ComparisonTheorems.GeometricCanonicalBasis
