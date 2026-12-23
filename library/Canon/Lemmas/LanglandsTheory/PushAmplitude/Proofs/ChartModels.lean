import Canon.Lemmas.AlgebraicGeometry.SubalgebraPoints
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.DetectChart
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Charts bound crystals on separated schemes of finite type

For a separated scheme over a field two pullbacks of a point in an algebra of finite type agree
on a closed subscheme of the product of two copies of that algebra, so its functor of points has
isomorphism algebras, and for a scheme locally of finite presentation every point in a field
comes from a subalgebra of finite type.  So vanishing of a crystal above a degree at all smooth
quasi-finite charts bounds it at field points.

## Main results

* `LanglandsTheory.hasIsomorphismAlgebras_schemePoints`;
* `LanglandsTheory.fieldBound_schemePoints_of_charts`.
-/

universe u

open CategoryTheory Limits Opposite Simplicial AlgebraicGeometry DerivedGeometry LanglandsStatement
  ReducedPoints
open scoped TensorProduct

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k]

/-- A functor in which agreement of two pullbacks is given by algebras of finite type has
isomorphism algebras. -/
theorem hasIsomorphismAlgebras_ofFunctor (G : CommAlgCat.{u} k ⥤ Type u)
    (h : ∀ (A : CommAlgCat.{u} k), Algebra.FiniteType k A → ∀ c : G.obj A,
      ∃ (B : Type u) (_ : CommRing B) (_ : Algebra k B) (q₁ q₂ : A →ₐ[k] B),
        Algebra.FiniteType k B ∧
          G.map (CommAlgCat.ofHom q₁) c = G.map (CommAlgCat.ofHom q₂) c ∧
          ∀ (L : Type u) [Field L] [Algebra k L] (f g : A →ₐ[k] L),
            G.map (CommAlgCat.ofHom f) c = G.map (CommAlgCat.ofHom g) c →
              ∃ r : B →ₐ[k] L, r.comp q₁ = f ∧ r.comp q₂ = g) :
    HasIsomorphismAlgebras (ClassicalPrestack.ofFunctor G) := by
  intro a hd hft
  obtain ⟨B, _, _, q₁, q₂, hB, hq, hu⟩ := h _ hft a.2
  refine ⟨a, 𝟙 a, hd, hft, fun _ _ e => e, fun x hx => ⟨x, hx, dvd_rfl⟩, B, inferInstance, inferInstance, q₁, q₂, hB, fun b φ ψ e => ?_, fun L _ _ r => ?_⟩
  · obtain ⟨r, h₁, h₂⟩ := hu k (φ.1 ≫ e.hom).hom (ψ.1 ≫ e.hom).hom
      ((Functor.map_comp_apply G φ.1 e.hom a.2).trans
        ((congrArg (G.map e.hom) (φ.2.trans ψ.2.symm)).trans
          (Functor.map_comp_apply G ψ.1 e.hom a.2).symm))
    exact ⟨k, inferInstance, inferInstance, r,
      h₁.trans (AlgHom.ext fun _ => rfl), h₂.trans (AlgHom.ext fun _ => rfl)⟩
  · refine ⟨L, inferInstance, inferInstance, AlgHom.id k L,
      G.elementsMk (CommAlgCat.of k L) (G.map (CommAlgCat.ofHom (r.comp q₁)) a.2),
      CategoryOfElements.homMk a _ (CommAlgCat.ofHom (r.comp q₁)) rfl,
      CategoryOfElements.homMk a _ (CommAlgCat.ofHom (r.comp q₂)) ?_, rfl, ?_, ?_⟩
    · refine (Functor.map_comp_apply G (CommAlgCat.ofHom q₂) (CommAlgCat.ofHom r) a.2).trans
        ((congrArg (G.map _) hq.symm).trans ?_)
      exact (Functor.map_comp_apply G (CommAlgCat.ofHom q₁) (CommAlgCat.ofHom r) a.2).symm
    · rfl
    · rfl

variable (X : Over (Spec (CommRingCat.of k))) [IsSeparated X.hom]

/-- **A separated scheme has isomorphism algebras.** -/
theorem hasIsomorphismAlgebras_schemePoints :
    HasIsomorphismAlgebras
      (ClassicalPrestack.ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj X)) := by
  refine hasIsomorphismAlgebras_ofFunctor _ fun A hA c => ?_
  let P := (A : Type u) ⊗[k] (A : Type u)
  let i₁ : (A : Type u) →ₐ[k] P := Algebra.TensorProduct.includeLeft
  let i₂ : (A : Type u) →ₐ[k] P := Algebra.TensorProduct.includeRight
  let S₁ : Spec (CommRingCat.of P) ⟶ X.left :=
    Spec.map (CommRingCat.ofHom i₁.toRingHom) ≫ c.left
  let S₂ : Spec (CommRingCat.of P) ⟶ X.left :=
    Spec.map (CommRingCat.ofHom i₂.toRingHom) ≫ c.left
  have hstr : ∀ {C : CommAlgCat.{u} k} (f : A ⟶ C),
      (((Scheme.schemePoints (CommRingCat.of k)).obj X).map f c).left =
        Spec.map (CommRingCat.ofHom f.hom.toRingHom) ≫ c.left := fun f => rfl
  have hw : S₁ ≫ X.hom = S₂ ≫ X.hom := by
    simp only [S₁, S₂]
    exact (Over.w (((Scheme.schemePoints (CommRingCat.of k)).obj X).map
      (CommAlgCat.ofHom i₁) c)).trans (Over.w (((Scheme.schemePoints (CommRingCat.of k)).obj X).map
      (CommAlgCat.ofHom i₂) c)).symm
  obtain ⟨I, e, he⟩ := IsClosedImmersion.Spec_iff.1
    (inferInstance : IsClosedImmersion
      (pullback.snd (pullback.diagonal X.hom) (pullback.lift S₁ S₂ hw)))
  let mk : P →ₐ[k] P ⧸ I := Ideal.Quotient.mkₐ k I
  have hmk : Spec.map (CommRingCat.ofHom mk.toRingHom) =
      e.inv ≫ pullback.snd (pullback.diagonal X.hom) (pullback.lift S₁ S₂ hw) :=
    (Iso.eq_inv_comp e).2 he.symm
  have hA' : Algebra.FiniteType k (A : Type u) := hA
  have hP : Algebra.FiniteType k P := Algebra.FiniteType.trans hA' inferInstance
  refine ⟨P ⧸ I, inferInstance, inferInstance, mk.comp i₁, mk.comp i₂,
    hP.of_surjective mk Ideal.Quotient.mk_surjective, ?_, fun L _ _ f g hfg => ?_⟩
  · refine Over.OverMorphism.ext ?_
    rw [hstr, hstr]
    show Spec.map (CommRingCat.ofHom i₁.toRingHom ≫ CommRingCat.ofHom mk.toRingHom) ≫ c.left =
      Spec.map (CommRingCat.ofHom i₂.toRingHom ≫ CommRingCat.ofHom mk.toRingHom) ≫ c.left
    simp only [Spec.map_comp, Category.assoc, hmk]
    show e.inv ≫ pullback.snd _ _ ≫ S₁ = e.inv ≫ pullback.snd _ _ ≫ S₂
    refine congrArg (e.inv ≫ ·) ?_
    exact ((congrArg (_ ≫ ·) (pullback.lift_fst S₁ S₂ hw)).symm.trans
      ((pullback.condition_assoc _).symm.trans ((congrArg (_ ≫ ·) (pullback.diagonal_fst _)).trans
        (congrArg (_ ≫ ·) (pullback.diagonal_snd X.hom)).symm))).trans
      ((pullback.condition_assoc _).trans (congrArg (_ ≫ ·) (pullback.lift_snd S₁ S₂ hw)))
  · let h : P →ₐ[k] L := Algebra.TensorProduct.productMap f g
    have h₁ : h.comp i₁ = f := Algebra.TensorProduct.productMap_left f g
    have h₂ : h.comp i₂ = g := Algebra.TensorProduct.productMap_right f g
    have hS : Spec.map (CommRingCat.ofHom h.toRingHom) ≫ S₁ =
        Spec.map (CommRingCat.ofHom h.toRingHom) ≫ S₂ := by
      refine ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ c.left) (Spec.map_comp _ _).symm)).trans (Eq.trans ?_
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ c.left) (Spec.map_comp _ _).symm)).symm)
      show Spec.map (CommRingCat.ofHom (h.comp i₁).toRingHom) ≫ c.left =
        Spec.map (CommRingCat.ofHom (h.comp i₂).toRingHom) ≫ c.left
      rw [h₁, h₂]
      exact congrArg CommaMorphism.left hfg
    let t := pullback.lift (f := pullback.diagonal X.hom) (g := pullback.lift S₁ S₂ hw)
      (Spec.map (CommRingCat.ofHom h.toRingHom) ≫ S₁) (Spec.map (CommRingCat.ofHom h.toRingHom))
      (pullback.hom_ext
        (((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.diagonal_fst _)).trans
          (Category.comp_id _))).trans ((congrArg (_ ≫ ·) (pullback.lift_fst S₁ S₂ hw)).symm.trans
            (Category.assoc _ _ _).symm))
        ((((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.diagonal_snd _)).trans
          (Category.comp_id _))).trans hS).trans
            ((congrArg (_ ≫ ·) (pullback.lift_snd S₁ S₂ hw)).symm.trans
              (Category.assoc _ _ _).symm)))
    obtain ⟨ρ, hρ⟩ : ∃ ρ, Spec.map ρ = t ≫ e.hom := ⟨_, Spec.map_preimage _⟩
    have hρh : CommRingCat.ofHom mk.toRingHom ≫ ρ = CommRingCat.ofHom h.toRingHom := by
      apply Spec.map_injective
      rw [Spec.map_comp, hρ, hmk, Category.assoc, e.hom_inv_id_assoc]
      exact pullback.lift_snd _ _ _
    have hI : ∀ x ∈ I, h x = 0 := fun x hx => by
      refine (congrArg (fun φ : CommRingCat.of P ⟶ CommRingCat.of L => φ.hom x) hρh).symm.trans ?_
      show ρ.hom (Ideal.Quotient.mk I x) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.2 hx, map_zero]
    exact ⟨Ideal.Quotient.liftₐ I h hI, h₁, h₂⟩

variable [CharZero k] [IsAlgClosed k] [LocallyOfFinitePresentation X.hom]

/-- **Charts bound crystals on separated schemes of finite type at field points.** -/
theorem fieldBound_schemePoints_of_charts
    (F : (Prestack.QCoh (ClassicalPrestack.ofFunctor
      ((Scheme.schemePoints (CommRingCat.of k)).obj X)).deRham : SSet.{u + 1}) _⦋0⦌) {m : ℤ}
    (hF : ∀ d z, IsSmoothQuasiFiniteChart (ClassicalPrestack.ofFunctor
        ((Scheme.schemePoints (CommRingCat.of k)).obj X)) d z →
      ∀ n, m < n → ValueVanishes _ F z n) :
    fieldBound _ m (SSet.hoObj F) := by
  refine fieldBound_of_charts (hasIsomorphismAlgebras_schemePoints X) (fun y hy => ?_) F hF
  obtain ⟨S, c, hc⟩ := Scheme.exists_subalgebra_point (X := X) y.2
  refine ⟨Functor.elementsMk _ (CommAlgCat.of k S.1) c, y,
    CategoryOfElements.homMk _ y (CommAlgCat.ofHom S.1.val) hc, 𝟙 y,
    S.1.fg_iff_finiteType.1 S.2, hy⟩

end LanglandsTheory

end
