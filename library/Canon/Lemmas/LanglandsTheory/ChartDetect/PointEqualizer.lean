import Canon.Lemmas.LanglandsTheory.UnitLocus.Extension
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.RingTheory.FiniteType

/-!
# The locus where two points of a separated scheme agree

Two points of a separated scheme over an algebra agree after exactly the changes of algebras that
kill one ideal.  So the pairs of maps out of an algebra that pull given points back to the same
points are the maps out of one algebra, of finite type if the first is.

## Main results

* `LanglandsTheory.exists_ideal_testHom_comp_eq_iff`: the ideal.
* `LanglandsTheory.exists_pairAlgebra`: the algebra of the pairs.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement
open scoped TensorProduct

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [CommRing k]

/-- **Two points of a separated scheme agree on a closed subscheme.** -/
theorem exists_ideal_testHom_comp_eq_iff {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
    {R : CommAlgCat.{u} k} (p p' : testScheme R ⟶ X) :
    ∃ J : Ideal R, ∀ (S : CommAlgCat.{u} k) (h : R ⟶ S),
      testHom h ≫ p = testHom h ≫ p' ↔ J ≤ RingHom.ker h.hom := by
  have hι : IsClosedImmersion (equalizer.ι p p').left := inferInstance
  have : IsAffine (equalizer p p').left := isAffine_of_isAffineHom (equalizer.ι p p').left
  obtain ⟨A, ⟨e⟩⟩ := UnitLocus.exists_iso_testScheme (equalizer p p')
  let F := algSpec.fullyFaithful (R := CommRingCat.of k)
  let π : R ⟶ A := (F.preimage (e.inv ≫ equalizer.ι p p')).unop
  have hπ : testHom π = e.inv ≫ equalizer.ι p p' := F.map_preimage _
  have hsurj : Function.Surjective π.hom := by
    have : IsClosedImmersion (Spec.map (CommRingCat.ofHom π.hom.toRingHom)) := by
      show IsClosedImmersion (testHom π).left
      rw [hπ, Over.comp_left]
      have : IsIso e.inv.left := inferInstanceAs (IsIso ((Over.forget _).map e.inv))
      infer_instance
    have h := (IsClosedImmersion.isAffine_surjective_of_isAffine
      (f := Spec.map (CommRingCat.ofHom π.hom.toRingHom))).2
    have hn := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom π.hom.toRingHom)
    rw [← Iso.eq_comp_inv] at hn
    rw [hn] at h
    intro a
    obtain ⟨b, hb⟩ := h ((Scheme.ΓSpecIso _).inv.hom a)
    exact ⟨(Scheme.ΓSpecIso _).hom.hom b,
      (Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv.symm.injective hb⟩
  refine ⟨RingHom.ker π.hom, fun S h => ⟨fun hh => ?_, fun hle => ?_⟩⟩
  · let h' : A ⟶ S := (F.preimage (equalizer.lift (testHom h) hh ≫ e.hom)).unop
    have hh' : h = π ≫ h' := congrArg Quiver.Hom.unop (F.map_injective
      (show testHom h = testHom (π ≫ h') by
        rw [PuncturedDiscData.testHom_comp, hπ, show testHom h' = _ from F.map_preimage _,
          Category.assoc, e.hom_inv_id_assoc, equalizer.lift_ι]) :)
    intro x hx
    rw [RingHom.mem_ker, hh', CommAlgCat.hom_comp, AlgHom.comp_apply, RingHom.mem_ker.1 hx,
      map_zero]
  · have hh : h = π ≫ CommAlgCat.ofHom ((Ideal.Quotient.liftₐ (RingHom.ker π.hom) h.hom hle).comp
        (Ideal.quotientKerAlgEquivOfSurjective hsurj).symm.toAlgHom) :=
      CommAlgCat.hom_ext (AlgHom.ext fun x => by
        show h.hom x = Ideal.Quotient.liftₐ _ _ hle
          ((Ideal.quotientKerAlgEquivOfSurjective hsurj).symm (π.hom x))
        rw [(AlgEquiv.symm_apply_eq _).2
          (show π.hom x = Ideal.quotientKerAlgEquivOfSurjective hsurj
            (Ideal.Quotient.mk _ x) from rfl)]
        rfl)
    rw [hh, PuncturedDiscData.testHom_comp, hπ, Category.assoc, Category.assoc, Category.assoc,
      Category.assoc, equalizer.condition]

/-- **The algebra of the pairs of maps under which given points agree.** -/
theorem exists_pairAlgebra {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
    (A : CommAlgCat.{u} k) [Algebra.FiniteType k A] {ι : Type*} (p : ι → (testScheme A ⟶ X)) :
    ∃ (R : CommAlgCat.{u} k) (l₁ l₂ : A ⟶ R), Algebra.FiniteType k R ∧
      (∀ (S : CommAlgCat.{u} k) (h : R ⟶ S) i, testHom (l₁ ≫ h) ≫ p i = testHom (l₂ ≫ h) ≫ p i) ∧
      ∀ (S : CommAlgCat.{u} k) (u v : A ⟶ S), (∀ i, testHom u ≫ p i = testHom v ≫ p i) →
        ∃ w : R ⟶ S, l₁ ≫ w = u ∧ l₂ ≫ w = v := by
  let m₁ : A ⟶ CommAlgCat.of k (A ⊗[k] A) := CommAlgCat.ofHom Algebra.TensorProduct.includeLeft
  let m₂ : A ⟶ CommAlgCat.of k (A ⊗[k] A) := CommAlgCat.ofHom Algebra.TensorProduct.includeRight
  choose J hJ using fun i =>
    exists_ideal_testHom_comp_eq_iff (testHom m₁ ≫ p i) (testHom m₂ ≫ p i)
  let π : CommAlgCat.of k (A ⊗[k] A) ⟶ CommAlgCat.of k ((A ⊗[k] A) ⧸ ⨆ i, J i) :=
    CommAlgCat.ofHom (Ideal.Quotient.mkₐ k _)
  refine ⟨_, m₁ ≫ π, m₂ ≫ π, ?_, fun S h i => ?_, fun S u v huv => ?_⟩
  · exact (Algebra.FiniteType.trans (S := A) (inferInstance : Algebra.FiniteType k A)
      inferInstance).of_surjective π.hom Ideal.Quotient.mk_surjective
  · rw [Category.assoc, Category.assoc, PuncturedDiscData.testHom_comp m₁,
      PuncturedDiscData.testHom_comp m₂, Category.assoc, Category.assoc]
    refine (hJ i S (π ≫ h)).2 fun x hx => ?_
    rw [RingHom.mem_ker, CommAlgCat.hom_comp, AlgHom.comp_apply,
      show π.hom x = 0 from Ideal.Quotient.eq_zero_iff_mem.2 (le_iSup J _ hx), map_zero]
  · let w : CommAlgCat.of k (A ⊗[k] A) ⟶ S := CommAlgCat.ofHom
      (Algebra.TensorProduct.lift u.hom v.hom fun _ _ => Commute.all _ _)
    have hw₁ : m₁ ≫ w = u :=
      CommAlgCat.hom_ext
        (Algebra.TensorProduct.lift_comp_includeLeft u.hom v.hom fun _ _ => Commute.all _ _)
    have hw₂ : m₂ ≫ w = v :=
      CommAlgCat.hom_ext
        (Algebra.TensorProduct.lift_comp_includeRight u.hom v.hom fun _ _ => Commute.all _ _)
    have hw : ⨆ i, J i ≤ RingHom.ker w.hom := iSup_le fun i => (hJ i S w).1 (by
      rw [← Category.assoc, ← PuncturedDiscData.testHom_comp, hw₁, huv i, ← hw₂,
        PuncturedDiscData.testHom_comp, Category.assoc])
    refine ⟨CommAlgCat.ofHom (Ideal.Quotient.liftₐ _ w.hom hw), ?_, ?_⟩
    · exact CommAlgCat.hom_ext (AlgHom.ext fun x => AlgHom.congr_fun
        (congrArg CommAlgCat.Hom.hom hw₁) x)
    · exact CommAlgCat.hom_ext (AlgHom.ext fun x => AlgHom.congr_fun
        (congrArg CommAlgCat.Hom.hom hw₂) x)

end LanglandsTheory
