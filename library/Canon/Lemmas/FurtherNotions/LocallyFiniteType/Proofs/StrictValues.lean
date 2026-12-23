import Canon.Lemmas.DerivedGeometry.DGModule.QuasiIsoHomology
import Canon.Lemmas.DerivedGeometry.Postnikov.ConerveImage
import Canon.Lemmas.DerivedGeometry.ProperPushforward.AlmostFiniteTypeModels
import Canon.Lemmas.DerivedGeometry.ProperPushforward.FiniteHomologyTransfer
import Canon.Lemmas.DerivedGeometry.ProperPushforward.TorAlgebra
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Fibre.Presentation
import Canon.Lemmas.FurtherNotions.LocallyFiniteType.Proofs.StrictColimits

/-!
# The animated algebras of connective dg algebras

The animated algebra of a connective commutative dg algebra is that of its semifree resolution.  So
it is almost of finite type when `H₀` is of finite type and the homology finitely generated over it,
and `n`-truncated when the algebra is zero above degree `n`.

## Main results

* `FurtherNotions.LocallyFiniteType.exists_isInvertibleEdge_ofDGAlgebras`: maps bijective on homology
  give equivalent animated algebras.
* `FurtherNotions.LocallyFiniteType.isAlmostFiniteType_ofDGAlgebras`: finite type.
* `FurtherNotions.LocallyFiniteType.isTruncated_ofDGAlgebras`: truncatedness.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat CommDGAlgCat
open DerivedGeometry DerivedGeometry.animatedAlgebras InfinityCat.FunctorNerve

noncomputable section

namespace FurtherNotions.LocallyFiniteType

variable {k : Type u} [CommRing k] {A B : CommDGAlgCat.{u} k} {f : A ⟶ B}

/-- Finitely generated homology passes back along a map bijective on homology. -/
theorem hasFiniteHomology_of_isHomologyBijective (hf : IsHomologyBijective f) {n : ℤ}
    (h : (DGModule.self B.obj).HasFiniteHomology n) :
    (DGModule.self A.obj).HasFiniteHomology n := by
  let φ : DGModule.self A.obj ⟶ (DGModule.self B.obj).restrictScalars f.hom :=
    { toLinearMap :=
        { toFun := f.hom.toAlgHom
          map_add' := map_add f.hom.toAlgHom
          map_smul' := map_mul f.hom.toAlgHom }
      map_mem := f.hom.map_mem
      map_d := f.hom.map_d }
  refine (DGModule.hasFiniteHomology_restrictScalars f.hom _ (fun b hb hdb => ?_) h).of_bijOn φ
    (fun y hy => ?_) fun x hx hfx => ?_
  · obtain ⟨a, ha, hda, c, hc, e⟩ := hf.exists_deg_preimage 0 b hb hdb
    exact ⟨a, ha, hda, c, hc, e.symm⟩
  · obtain ⟨a, ha, hda, c, hc, e⟩ := hf.exists_deg_preimage n y hy.1 hy.2
    refine ⟨a, ⟨ha, hda⟩, -c, neg_mem hc, (map_neg B.obj.d c).trans ?_⟩
    exact neg_eq_of_add_eq_zero_right ((add_sub_assoc _ _ _).symm.trans
      (sub_eq_zero.2 ((add_comm _ _).trans e.symm)))
  · obtain ⟨c, hc, e⟩ := hfx
    exact hf.exists_deg_primitive n x hx.1 hx.2 c hc e.symm

/-- A map bijective on homology is bijective on `H₀`. -/
theorem bijective_zeroHomologyMap_of_isHomologyBijective (hf : IsHomologyBijective f) :
    Function.Bijective (zeroHomologyMap f) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨c, hc, e⟩ := Ideal.Quotient.eq_zero_iff_mem.1 hx
    exact Ideal.Quotient.eq_zero_iff_mem.2
      (hf.exists_deg_primitive 0 a.1 a.2.1 a.2.2 c hc e.symm)
  · obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, ha, hda, c, hc, e⟩ := hf.exists_deg_preimage 0 b.1 b.2.1 b.2.2
    refine ⟨toZeroHomology A ⟨a, ha, hda⟩, toZeroHomology_eq_iff.2 ⟨-c, neg_mem hc, ?_⟩⟩
    show B.obj.d (-c) = f.hom.toAlgHom a - b.1
    rw [map_neg, e]
    abel

variable [Algebra ℚ k]

/-- **A map of connective algebras bijective on homology gives equivalent animated algebras.** -/
theorem exists_isInvertibleEdge_ofDGAlgebras (hA : ∀ i < 0, A.obj.deg i = ⊥)
    (hB : ∀ i < 0, B.obj.deg i = ⊥) (hf : IsHomologyBijective f) :
    ∃ e : SSet.Edge ((ofDGAlgebras k).app (op ⦋0⦌) (nerveEquiv.symm B))
      ((ofDGAlgebras k).app (op ⦋0⦌) (nerveEquiv.symm A)), IsInvertibleEdge e := by
  have := animatedAlgebras.quasicategory k
  have h := areNaturallyEquivalent_formsDiagram
    (G := (CategoryTheory.Functor.const (CommDGAlgCat.{u} k)).obj A)
    (G' := (CategoryTheory.Functor.const (CommDGAlgCat.{u} k)).obj B) (fun _ => hA) (fun _ => hB)
    ((CategoryTheory.Functor.const _).map f) fun _ => hf
  exact h.symm.exists_edge (nerveEquiv.symm A)

omit [Algebra ℚ k] in
/-- The animated algebra of a semifree algebra. -/
theorem toAnimated_algebraVertex (R : (semifreeAlgebras k).Obj) :
    (toAnimated k).app _ (algebraVertex R) =
      (ofDGAlgebras k).app (op ⦋0⦌) (nerveEquiv.symm R.1) := by
  rw [← semifreeToFormsNerve_formsToAnimated]
  refine congrArg ((formsToAnimated k).app (op ⦋0⦌)) ((CoherentNerve.eq_ofNerve_zero
    ((semifreeToFormsNerve k).app (op ⦋0⦌) (algebraVertex R))).trans ?_)
  exact congrArg ((CoherentNerve.ofNerve (FormsObj k)).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

/-- The animated algebra of a connective algebra is that of its resolution. -/
theorem exists_isInvertibleEdge_resolvedAlgebra (hB : ∀ i < 0, B.obj.deg i = ⊥) :
    ∃ e : SSet.Edge ((ofDGAlgebras k).app (op ⦋0⦌) (nerveEquiv.symm B))
      ((toAnimated k).app _ (algebraVertex (resolvedAlgebra B))), IsInvertibleEdge e := by
  rw [toAnimated_algebraVertex]
  exact exists_isInvertibleEdge_ofDGAlgebras ((resolvedAlgebra B).2.deg_eq_bot) hB
    (isHomologyBijective_resolutionProj hB)

/-- **A connective algebra with `H₀` of finite type and finitely generated homology is almost of
finite type.** -/
theorem isAlmostFiniteType_ofDGAlgebras (hB : ∀ i < 0, B.obj.deg i = ⊥)
    (h₀ : Algebra.FiniteType k B.zeroHomology)
    (h : ∀ n, (DGModule.self B.obj).HasFiniteHomology n) :
    IsAlmostFiniteType ((ofDGAlgebras k).app (op ⦋0⦌) (nerveEquiv.symm B)) := by
  have hq := isHomologyBijective_resolutionProj hB
  obtain ⟨e, he⟩ := exists_isInvertibleEdge_resolvedAlgebra hB
  exact (isAlmostFiniteType_iff_of_isInvertibleEdge e he).2
    ((isAlmostFiniteType_toAnimated_iff _).2 ⟨h₀.equiv (AlgEquiv.ofBijective _
      (bijective_zeroHomologyMap_of_isHomologyBijective hq)).symm,
        fun n => hasFiniteHomology_of_isHomologyBijective hq (h n)⟩)

/-- **A connective algebra that is zero above degree `n` is `n`-truncated.** -/
theorem isTruncated_ofDGAlgebras (hB : ∀ i < 0, B.obj.deg i = ⊥) {n : ℕ}
    (h : ∀ i : ℤ, n < i → B.obj.deg i = ⊥) :
    IsTruncated n ((ofDGAlgebras k).app (op ⦋0⦌) (nerveEquiv.symm B)) := by
  obtain ⟨e, he⟩ := exists_isInvertibleEdge_resolvedAlgebra hB
  refine (isTruncated_iff_of_isInvertibleEdge e he).2 fun m hm => ?_
  have : Subsingleton (B.homologyModule (m : ℤ)) := CommDGAlgCat.subsingleton_homologyModule
    fun a ha => (Submodule.mem_bot k).1 ((h m (by exact_mod_cast hm)).le ha)
  exact (homotopyGroupEquiv (algebraVertex (resolvedAlgebra B) : (DGAlgebra k).obj (op ⦋0⦌))
    (0 : Fin 1) m).toEquiv.subsingleton_congr.1
      ((isHomologyBijective_resolutionProj hB).bijective_homologyModuleMap m).1.subsingleton

end FurtherNotions.LocallyFiniteType
