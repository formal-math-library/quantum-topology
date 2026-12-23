import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Noetherian.Nilpotent
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Étale algebras lift uniquely through nil ideals

An étale algebra is finitely presented, so a map out of it to the quotient by a nil ideal lifts
uniquely: only finitely many elements of the ideal are involved and they span a nilpotent ideal.
Consequently an extension of scalars of an étale algebra is determined among the algebras under
the new base by its points modulo nilpotents.

## Main results

* `LanglandsSpectral.existsUnique_etaleLift_of_ker_le_nilradical`: the lifting;
* `LanglandsSpectral.existsUnique_etale_tensorProduct_lift`: the consequence for extensions of
  scalars.
-/

open TensorProduct MvPolynomial

namespace LanglandsSpectral

open Algebra

variable {R A B C : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing C] [Algebra R A]
  [Algebra R B] [Algebra R C]

/-- Maps out of an unramified algebra of finite type that agree modulo a nil ideal are equal. -/
theorem unramified_ext_of_isNilpotent_sub [FiniteType R A] [FormallyUnramified R A]
    {g g' : A →ₐ[R] B} (h : ∀ a, IsNilpotent (g a - g' a)) : g = g' := by
  obtain ⟨s, hs⟩ := ‹FiniteType R A›.out
  let I : Ideal B := Ideal.span ((fun a => g a - g' a) '' s)
  have hI : IsNilpotent I := (Ideal.FG.isNilpotent_iff_le_nilradical
    (Submodule.fg_span ((s : Set A).toFinite.image _))).2 <| Ideal.span_le.2 <| by
      rintro _ ⟨a, -, rfl⟩
      exact h a
  refine FormallyUnramified.ext I hI fun a => Ideal.Quotient.eq.2 ?_
  have ha : a ∈ Algebra.adjoin R (s : Set A) := by rw [hs]; trivial
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact Ideal.subset_span ⟨x, hx, rfl⟩
  | algebraMap r => simp
  | add x y _ _ hx hy => rw [map_add, map_add, add_sub_add_comm]; exact I.add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul, map_mul]; exact I.mul_sub_mul_mem hx hy

/-- **An étale algebra lifts uniquely through a nil ideal.** -/
theorem existsUnique_etaleLift_of_ker_le_nilradical [Etale R A] (q : B →ₐ[R] C)
    (hq : Function.Surjective q) (hker : RingHom.ker q ≤ nilradical B) (f : A →ₐ[R] C) :
    ∃! g : A →ₐ[R] B, q.comp g = f := by
  obtain ⟨n, π, hπ, hfg⟩ := FinitePresentation.out (R := R) (A := A)
  choose b hb using fun i => hq (f (π (X i)))
  let h : MvPolynomial (Fin n) R →ₐ[R] B := aeval b
  have hh : q.comp h = f.comp π := MvPolynomial.algHom_ext fun i => by simp [h, hb]
  let I : Ideal B := (RingHom.ker π.toRingHom).map h.toRingHom
  have hIq : I ≤ RingHom.ker q := Ideal.map_le_iff_le_comap.2 fun p hp => by
    have hp' : π p = 0 := hp
    simp only [Ideal.mem_comap, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← AlgHom.comp_apply, hh, AlgHom.comp_apply, hp', map_zero]
  have hI : IsNilpotent I :=
    (Ideal.FG.isNilpotent_iff_le_nilradical (hfg.map _)).2 (hIq.trans hker)
  let f' : A →ₐ[R] B ⧸ I := AlgHom.liftOfSurjective π hπ ((Ideal.Quotient.mkₐ R I).comp h)
    fun p hp => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ hp)
  let g := FormallySmooth.lift I hI f'
  have hg : ∀ p, q (g (π p)) = f (π p) := fun p => by
    have h₁ : Ideal.Quotient.mkₐ R I (g (π p)) = Ideal.Quotient.mkₐ R I (h p) :=
      (FormallySmooth.mk_lift I hI f' (π p)).trans
        (AlgHom.liftOfSurjective_apply π hπ _ _ p)
    rw [← AlgHom.comp_apply f, ← hh, AlgHom.comp_apply, ← sub_eq_zero, ← map_sub]
    exact hIq (Ideal.Quotient.eq.1 h₁)
  have hgf : q.comp g = f := AlgHom.ext fun a => by
    obtain ⟨p, rfl⟩ := hπ a
    exact hg p
  refine ⟨g, hgf, fun g' hg' => unramified_ext_of_isNilpotent_sub fun a =>
    mem_nilradical.1 (hker ?_)⟩
  rw [RingHom.mem_ker, map_sub, sub_eq_zero, ← AlgHom.comp_apply, hg', ← AlgHom.comp_apply, hgf]

/-- **Extensions of scalars of étale algebras are seen modulo nilpotents**: an algebra map out
of `A ⊗[R] O` is its restriction to `A` and the reduction of its restriction to `O`. -/
theorem existsUnique_etale_tensorProduct_lift {k R A O Y : Type*} [CommRing k] [CommRing R]
    [CommRing A] [CommRing O] [CommRing Y] [Algebra k R] [Algebra k A] [Algebra k O]
    [Algebra k Y] [Algebra R A] [Algebra R O] [IsScalarTower k R A] [IsScalarTower k R O]
    [Etale R O] (h : A →ₐ[k] Y) (f : O →ₐ[k] Y ⧸ nilradical Y)
    (hf : ∀ r, f (algebraMap R O r) = Ideal.Quotient.mk _ (h (algebraMap R A r))) :
    ∃! g : A ⊗[R] O →ₐ[k] Y, g.comp TensorProduct.includeLeft = h ∧
      ∀ x, Ideal.Quotient.mk _ (g (1 ⊗ₜ x)) = f x := by
  let := (h.toRingHom.comp (algebraMap R A)).toAlgebra
  have : IsScalarTower k R Y := IsScalarTower.of_algebraMap_eq fun c =>
    ((congrArg h (IsScalarTower.algebraMap_apply k R A c).symm).trans (h.commutes c)).symm
  let h' : A →ₐ[R] Y := { h.toRingHom with commutes' := fun _ => rfl }
  let f' : O →ₐ[R] Y ⧸ nilradical Y := { f.toRingHom with commutes' := hf }
  obtain ⟨l, hl, huniq⟩ := existsUnique_etaleLift_of_ker_le_nilradical
    (Ideal.Quotient.mkₐ R (nilradical Y)) Ideal.Quotient.mk_surjective
    (fun y hy => Ideal.Quotient.eq_zero_iff_mem.1 hy) f'
  refine ⟨(Algebra.TensorProduct.lift h' l fun _ _ => Commute.all _ _).restrictScalars k,
    ⟨AlgHom.ext fun a => ?_, fun x => ?_⟩, fun g hg => ?_⟩
  · simp [h']
  · simpa [f'] using DFunLike.congr_fun hl x
  · have hg₁ : ∀ a, g (a ⊗ₜ 1) = h a := fun a => DFunLike.congr_fun hg.1 a
    let g' : A ⊗[R] O →ₐ[R] Y :=
      { g.toRingHom with
        commutes' := fun r => (congrArg g (TensorProduct.algebraMap_apply r)).trans (hg₁ _) }
    have hl' : g'.comp TensorProduct.includeRight = l := huniq _ (AlgHom.ext hg.2)
    have e : g' = Algebra.TensorProduct.lift h' l fun _ _ => Commute.all _ _ := by
      refine Algebra.TensorProduct.ext (AlgHom.ext fun a => ?_) ?_
      · simp [g', h', hg₁]
      · rw [TensorProduct.lift_comp_includeRight]
        exact hl'
    exact AlgHom.ext fun z => DFunLike.congr_fun e z

end LanglandsSpectral
