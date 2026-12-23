import Canon.Lemmas.DerivedGeometry.EtaleLift.StandardPresentation
import Canon.Lemmas.DerivedGeometry.SchemeStackCover.OpenPoints
import Canon.Lemmas.LanglandsSpectral.SL.EtaleNilLift
import Canon.RingTheory.ReducedQuotient
import Mathlib.RingTheory.Polynomial.Nilpotent

/-!
# The open over a point in the reduction

The part of an affine open of a separated scheme over a point in the reduction of an algebra is the
spectrum of an algebra étale over the reduction; it lifts to an algebra étale over the algebra
itself, and that is universal among the algebras under it in whose reductions the point lies in
the open.

## Main results

* `LanglandsTheory.CrystalPoint.exists_etale_liftAlgebra`: étale algebras lift to thickenings.
* `LanglandsTheory.CrystalPoint.exists_etale_openLift`: the universal étale algebra.
-/

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace LanglandsTheory.CrystalPoint

variable {k : Type u} [CommRing k]

/-- An algebra étale over the reduction of an algebra is the image of one étale over it, by a map
with nilpotent kernel. -/
theorem exists_etale_liftAlgebra {a E₀ : CommAlgCat.{u} k}
    (f₀ : (CommAlgCat.nilradicalReduction k).obj a ⟶ E₀) (hf₀ : f₀.hom.toRingHom.Etale) :
    ∃ (E : CommAlgCat.{u} k) (f : a ⟶ E) (p : E ⟶ E₀), f.hom.toRingHom.Etale ∧
      Function.Surjective p.hom ∧ (∀ e, p.hom e = 0 → IsNilpotent e) ∧
        f ≫ p = (CommAlgCat.toReduction k).app a ≫ f₀ := by
  let π : a →+* (a ⧸ nilradical a) := Ideal.Quotient.mk _
  let φ : (a ⧸ nilradical a) →+* E₀ := f₀.hom.toRingHom
  let := φ.toAlgebra
  have : Algebra.Etale (a ⧸ nilradical a) E₀ := hf₀
  obtain ⟨n, F, φ₀, hsurj, hker, -, hdet⟩ := DerivedGeometry.exists_etale_lift
    (R₀ := a ⧸ nilradical a) (T₀ := E₀) π Ideal.Quotient.mk_surjective
  let P : Type u := MvPolynomial (Fin n) a
  let I : Ideal P := Ideal.span (Set.range F)
  let m : P →+* MvPolynomial (Fin n) (a ⧸ nilradical a) := MvPolynomial.map π
  have hm : Function.Surjective m :=
    MvPolynomial.map_surjective π Ideal.Quotient.mk_surjective
  let q : P →+* E₀ := φ₀.toRingHom.comp m
  have hC : ∀ r : a, q (MvPolynomial.C r) = φ (π r) := fun r =>
    (congrArg φ₀ (MvPolynomial.map_C π r)).trans (φ₀.commutes (π r))
  have hqI : ∀ y ∈ I, q y = 0 := fun y hy => by
    refine RingHom.mem_ker.1 ((hker.symm ▸ ?_ : m y ∈ RingHom.ker φ₀))
    have := Ideal.mem_map_of_mem m hy
    rwa [Ideal.map_span, ← Set.range_comp] at this
  have : Algebra.Etale a (P ⧸ I) :=
    DerivedGeometry.etale_of_square_presentation (φ := Ideal.Quotient.mkₐ a I)
      Ideal.Quotient.mk_surjective Ideal.mk_ker hdet
  let p₁ : P ⧸ I →ₐ[k] E₀ :=
    { Ideal.Quotient.lift I q hqI with
      commutes' := fun c =>
        (hC (algebraMap k a c)).trans (f₀.hom.commutes c) }
  refine ⟨CommAlgCat.of k (P ⧸ I), CommAlgCat.ofHom (IsScalarTower.toAlgHom k a (P ⧸ I)),
    CommAlgCat.ofHom p₁, ?_, fun t => ?_, fun e he => ?_, ?_⟩
  · exact RingHom.etale_algebraMap.2 ‹Algebra.Etale a (P ⧸ I)›
  · obtain ⟨y, rfl⟩ := hsurj t
    obtain ⟨y, rfl⟩ := hm y
    exact ⟨Ideal.Quotient.mk I y, rfl⟩
  · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective e
    have hy : m y ∈ Ideal.map m I := by
      rw [Ideal.map_span, ← Set.range_comp]
      exact hker ▸ (show m y ∈ RingHom.ker φ₀ from he)
    obtain ⟨z, hz, hzy⟩ := (Ideal.mem_map_iff_of_surjective m hm).1 hy
    rw [← sub_zero (Ideal.Quotient.mk I y), ← Ideal.Quotient.eq_zero_iff_mem.2 hz, ← map_sub]
    refine IsNilpotent.map (MvPolynomial.isNilpotent_iff.2 fun i => mem_nilradical.1 ?_) _
    have hi : π (MvPolynomial.coeff i (y - z)) = 0 :=
      (MvPolynomial.coeff_map π (y - z) i).symm.trans
        (by rw [show MvPolynomial.map π (y - z) = 0 from (map_sub m y z).trans (sub_eq_zero.2 hzy.symm),
          MvPolynomial.coeff_zero])
    exact Ideal.Quotient.eq_zero_iff_mem.1 hi
  · exact CommAlgCat.hom_ext (AlgHom.ext fun r => hC r)

variable {X : Over (Spec (CommRingCat.of k))}

/-- **The open over a point in the reduction**: an algebra étale over that of the point, universal
among those in whose reductions the point lies in the open. -/
theorem exists_etale_openLift [IsSeparated X.hom] {W : X.left.Opens} (hW : IsAffineOpen W)
    (a : CommAlgCat.{u} k)
    (x : ((Scheme.schemePoints (CommRingCat.of k)).obj X).obj
      ((CommAlgCat.nilradicalReduction k).obj a)) :
    ∃ (E : CommAlgCat.{u} k) (f : a ⟶ E), f.hom.toRingHom.Etale ∧
      ((Scheme.schemePoints (CommRingCat.of k)).obj X).map
          ((CommAlgCat.nilradicalReduction k).map f) x ∈ (Scheme.pointsIn X W).obj _ ∧
      ∀ {C : CommAlgCat.{u} k} (g : a ⟶ C),
        ((Scheme.schemePoints (CommRingCat.of k)).obj X).map
            ((CommAlgCat.nilradicalReduction k).map g) x ∈ (Scheme.pointsIn X W).obj _ →
          ∃! h : E ⟶ C, f ≫ h = g := by
  obtain ⟨E₀, f₀, hf₀, hx₀, huniv⟩ := Scheme.hasEtaleLocalisations_pointsIn X W hW ⟨_, x⟩
  obtain ⟨E, f, p, hf, hp, hnil, hfp⟩ := exists_etale_liftAlgebra f₀ hf₀
  have hred : ∀ {B C : CommAlgCat.{u} k} (g : B ⟶ C) (r : B),
      ((CommAlgCat.nilradicalReduction k).map g).hom (((CommAlgCat.toReduction k).app B).hom r) =
        ((CommAlgCat.toReduction k).app C).hom (g.hom r) := fun _ _ => rfl
  have hfac : ∀ {C : CommAlgCat.{u} k} (l : E ⟶ (CommAlgCat.nilradicalReduction k).obj C),
      ∃ l₀ : E₀ ⟶ (CommAlgCat.nilradicalReduction k).obj C, p ≫ l₀ = l := fun {C} l => by
    have : IsReduced ((CommAlgCat.nilradicalReduction k).obj C) :=
      (Ideal.isRadical_iff_quotient_reduced (nilradical C)).1 (Ideal.radical_isRadical 0)
    have hker : RingHom.ker p.hom.toRingHom ≤ RingHom.ker l.hom.toRingHom :=
      fun e he => ((hnil e he).map l.hom).eq_zero
    exact ⟨CommAlgCat.ofHom (AlgHom.liftOfSurjective p.hom hp l.hom hker),
      CommAlgCat.hom_ext (AlgHom.ext fun e =>
        AlgHom.liftOfSurjective_apply p.hom hp l.hom hker e)⟩
  refine ⟨E, f, hf, ?_, @fun C g hg => ?_⟩
  · obtain ⟨r, hr⟩ := hfac ((CommAlgCat.toReduction k).app E)
    have hfr : f₀ ≫ r = (CommAlgCat.nilradicalReduction k).map f := by
      refine CommAlgCat.hom_ext (AlgHom.ext fun t => ?_)
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
      exact ((congrArg r.hom (ConcreteCategory.congr_hom hfp t)).symm.trans
        (ConcreteCategory.congr_hom hr (f.hom t))).trans (hred f t).symm
    rw [← hfr, Functor.map_comp_apply]
    exact (Scheme.pointsIn X W).map r hx₀
  obtain ⟨h₀, hh₀, hu₀⟩ := huniv _ _ hg
  let := f.hom.toRingHom.toAlgebra
  let := g.hom.toRingHom.toAlgebra
  have : Algebra.Etale a E := hf
  let l : E →ₐ[a] C ⧸ nilradical C :=
    { (p ≫ h₀).hom.toRingHom with
      commutes' := fun r => (congrArg h₀.hom (ConcreteCategory.congr_hom hfp r)).trans
        ((ConcreteCategory.congr_hom hh₀ (((CommAlgCat.toReduction k).app a).hom r)).trans
          (hred g r)) }
  obtain ⟨h, hh, hu⟩ := LanglandsSpectral.existsUnique_etaleLift_of_ker_le_nilradical
    (Ideal.Quotient.mkₐ a (nilradical C)) Ideal.Quotient.mk_surjective
    (fun y hy => Ideal.Quotient.eq_zero_iff_mem.1 hy) l
  have hk : ∀ c : k, h (algebraMap k E c) = algebraMap k C c := fun c => by
    rw [← f.hom.commutes c]
    exact (h.commutes (algebraMap k a c)).trans (g.hom.commutes c)
  refine ⟨CommAlgCat.ofHom { h.toRingHom with commutes' := hk },
    CommAlgCat.hom_ext (AlgHom.ext fun r => h.commutes r), fun h' hh' => ?_⟩
  obtain ⟨h₁, hh₁⟩ := hfac (h' ≫ (CommAlgCat.toReduction k).app C)
  have he : h₁ = h₀ := hu₀ h₁ (CommAlgCat.hom_ext (AlgHom.ext fun t => by
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
    exact ((congrArg h₁.hom (ConcreteCategory.congr_hom hfp t)).symm.trans
      (ConcreteCategory.congr_hom hh₁ (f.hom t))).trans ((congrArg
        ((CommAlgCat.toReduction k).app C).hom (ConcreteCategory.congr_hom hh' t)).trans
          (hred g t).symm)))
  subst he
  let h'' : E →ₐ[a] C :=
    { h'.hom.toRingHom with commutes' := fun r => ConcreteCategory.congr_hom hh' r }
  have := hu h'' (AlgHom.ext fun e => (ConcreteCategory.congr_hom hh₁ e).symm)
  exact CommAlgCat.hom_ext (AlgHom.ext fun e => DFunLike.congr_fun this e)

end LanglandsTheory.CrystalPoint

end
