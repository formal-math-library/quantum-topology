import Canon.Lemmas.DerivedGeometry.ReducedPoints.FiniteTypeSubalgebras
import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.RingTheory.FinitePresentation

/-!
# Algebras whose maps preserve filtered colimits

If the functor of maps out of a `k`-algebra preserves filtered colimits, the algebra is of finite
presentation: it is the colimit of its subalgebras of finite type, so it is one of them, and then
the colimit of quotients of a polynomial ring by finitely generated ideals, so it is a retract of
one of these.

## Main results

* `FurtherNotions.DerivedAlgebras.finitePresentation_of_retract`
* `FurtherNotions.DerivedAlgebras.nonempty_isColimit_kernelCocone`
* `FurtherNotions.DerivedAlgebras.finitePresentation_of_preservesFilteredColimits`
-/

universe u

open CategoryTheory Limits Opposite

noncomputable section

namespace FurtherNotions.DerivedAlgebras

variable {k : Type u} [CommRing k]

/-- A retract of an algebra of finite presentation is of finite presentation. -/
theorem finitePresentation_of_retract {A R : Type u} [CommRing A] [Algebra k A] [CommRing R]
    [Algebra k R] [Algebra.FinitePresentation k A] (s : R →ₐ[k] A) (π : A →ₐ[k] R)
    (h : π.comp s = AlgHom.id k R) : Algebra.FinitePresentation k R := by
  have hπ : Function.Surjective π := fun x => ⟨s x, DFunLike.congr_fun h x⟩
  obtain ⟨n, q, hq, -⟩ := Algebra.FinitePresentation.out (R := k) (A := A)
  let K : Ideal A := Ideal.span
    (Set.range fun i : Fin n => q (MvPolynomial.X i) - s (π (q (MvPolynomial.X i))))
  have hK : RingHom.ker π = K := by
    refine le_antisymm (fun a ha => ?_) (Ideal.span_le.2 ?_)
    · obtain ⟨p, rfl⟩ := hq a
      have e : (Ideal.Quotient.mkₐ k K).comp q =
          ((Ideal.Quotient.mkₐ k K).comp (s.comp π)).comp q :=
        MvPolynomial.algHom_ext fun i => Ideal.Quotient.eq.2 (Ideal.subset_span ⟨i, rfl⟩)
      refine Ideal.Quotient.eq_zero_iff_mem.1 ((DFunLike.congr_fun e p).trans ?_)
      change Ideal.Quotient.mk K (s (π (q p))) = 0
      rw [RingHom.mem_ker.1 ha, map_zero, map_zero]
    · rintro _ ⟨i, rfl⟩
      change π _ = 0
      rw [map_sub, sub_eq_zero]
      exact (DFunLike.congr_fun h _).symm
  have : Algebra.FinitePresentation k (A ⧸ RingHom.ker π) :=
    Algebra.FinitePresentation.quotient (hK ▸ Submodule.fg_span (Set.finite_range _))
  exact Algebra.FinitePresentation.equiv (Ideal.quotientKerAlgEquivOfSurjective hπ)

section Quotients

variable {P R : Type u} [CommRing P] [Algebra k P] [CommRing R] [Algebra k R] (f : P →ₐ[k] R)

/-- The finitely generated ideals in the kernel of a map. -/
abbrev FGKernelIdeal : Type u := {I : Ideal P // I.FG ∧ I ≤ RingHom.ker f}

instance : IsDirectedOrder (FGKernelIdeal f) :=
  ⟨fun I J => ⟨⟨I.1 ⊔ J.1, Submodule.FG.sup I.2.1 J.2.1, sup_le I.2.2 J.2.2⟩,
    (le_sup_left : I.1 ≤ I.1 ⊔ J.1), (le_sup_right : J.1 ≤ I.1 ⊔ J.1)⟩⟩

instance : Nonempty (FGKernelIdeal f) := ⟨⟨⊥, Submodule.fg_bot, bot_le⟩⟩

/-- The diagram of the quotients by these ideals. -/
def kernelQuotients : FGKernelIdeal f ⥤ CommAlgCat.{u} k where
  obj I := CommAlgCat.of k (P ⧸ I.1)
  map h := CommAlgCat.ofHom (Ideal.Quotient.factorₐ k (Subtype.coe_le_coe.mpr h.le))

/-- The maps from the quotients to the target. -/
def kernelCocone : Cocone (kernelQuotients f) where
  pt := CommAlgCat.of k R
  ι :=
    { app := fun I => CommAlgCat.ofHom (Ideal.Quotient.liftₐ I.1 f fun _ ha => I.2.2 ha)
      naturality := fun _ _ _ => CommAlgCat.hom_ext (Ideal.Quotient.algHom_ext _ rfl) }

/-- A surjective map exhibits its target as the colimit of the quotients by the finitely generated
ideals in its kernel. -/
theorem nonempty_isColimit_kernelCocone (hf : Function.Surjective f) :
    Nonempty (IsColimit (kernelCocone f)) := by
  let g (c : Cocone (kernelQuotients f)) : P →ₐ[k] c.pt :=
    (c.ι.app ⟨⊥, Submodule.fg_bot, bot_le⟩).hom.comp (Ideal.Quotient.mkₐ k ⊥)
  have hg : ∀ c I a, (c.ι.app I).hom (Ideal.Quotient.mk I.1 a) = g c a := fun c I a =>
    congrArg (fun φ => φ.hom (Ideal.Quotient.mk ⊥ a))
      (c.w (homOfLE (show (⟨⊥, Submodule.fg_bot, bot_le⟩ : FGKernelIdeal f) ≤ I from
        (bot_le : (⊥ : Ideal P) ≤ I.1))))
  have hk : ∀ c, RingHom.ker f ≤ RingHom.ker (g c) := fun c a ha => by
    have h := hg c ⟨Ideal.span {a}, ⟨{a}, by simp⟩, (Ideal.span_singleton_le_iff_mem _).2 ha⟩ a
    rw [RingHom.mem_ker]
    exact h.symm.trans ((congrArg _ (Ideal.Quotient.eq_zero_iff_mem.2
      (Ideal.mem_span_singleton_self a))).trans (map_zero _))
  have hl : ∀ c a, AlgHom.liftOfSurjective f hf (g c) (hk c) (f a) = g c a := fun c a =>
    AlgHom.liftOfSurjective_apply f hf (g c) (hk c) a
  exact ⟨{
    desc := fun c => CommAlgCat.ofHom (AlgHom.liftOfSurjective f hf (g c) (hk c))
    fac := fun c I => CommAlgCat.hom_ext (Ideal.Quotient.algHom_ext _
      (AlgHom.ext fun a => (hl c a).trans (hg c I a).symm))
    uniq := fun c m hm => CommAlgCat.hom_ext (AlgHom.ext fun x => by
      obtain ⟨a, rfl⟩ := hf x
      refine Eq.trans ?_ (hl c a).symm
      exact congrArg (fun φ => φ.hom (Ideal.Quotient.mk ⊥ a)) (hm ⟨⊥, Submodule.fg_bot, bot_le⟩)) }⟩

end Quotients

/-- **An algebra whose maps preserve filtered colimits is of finite presentation.** -/
theorem finitePresentation_of_preservesFilteredColimits (R : CommAlgCat.{u} k)
    [PreservesFilteredColimits (coyoneda.obj (op R))] : Algebra.FinitePresentation k R := by
  obtain ⟨S, s, hs⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (coyoneda.obj (op R)) (ReducedPoints.isColimitCocone R)) (𝟙 R)
  have hS : Function.Surjective S.1.val := fun x =>
    ⟨s.hom x, congrArg (fun φ : R ⟶ R => φ.hom x) hs⟩
  have : Algebra.FiniteType k R := ((Subalgebra.fg_iff_finiteType _).1 S.2).of_surjective _ hS
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 this
  obtain ⟨hc⟩ := nonempty_isColimit_kernelCocone f hf
  obtain ⟨I, t, ht⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (coyoneda.obj (op R)) hc) (𝟙 R)
  have : Algebra.FinitePresentation k ((kernelQuotients f).obj I) :=
    Algebra.FinitePresentation.quotient I.2.1
  exact finitePresentation_of_retract t.hom ((kernelCocone f).ι.app I).hom
    (congrArg CommAlgCat.Hom.hom ht)

end FurtherNotions.DerivedAlgebras

end
