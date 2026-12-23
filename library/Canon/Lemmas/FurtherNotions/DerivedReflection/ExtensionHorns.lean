import Canon.Lemmas.InfinityCat.DerivedCategory.Edges
import Canon.Lemmas.InfinityCat.DifferentialGradedNerve.InitialHorn
import Canon.Lemmas.FurtherNotions.DerivedReflection.InitialHorns

/-!
# Initial horns on edges of extension

In a differential graded nerve let `P` be a set of objects and `s` an edge along which morphisms
of every degree into the objects of `P` extend, with an acyclic complex of extensions of zero.
Then all horns at the vertex `0` on `s` with the other vertices in `P` have fillers.

## Main results

* `FurtherNotions.DerivedReflection.fillsInitialHorns_of_isExtensionEdge`
-/

universe w v u

open CategoryTheory SSet Simplicial Opposite InfinityCat InfinityCat.DGNerve
open InfinityCat.DerivedRectification (isChain_zero_one)

noncomputable section

namespace FurtherNotions.DerivedReflection

variable {k : Type w} [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C]

/-- An edge of extension may be read between equal objects. -/
theorem isExtensionEdge_of_heq {X₀ X₁ Y₀ Y₁ V : C} (h₀ : X₀ = Y₀) (h₁ : X₁ = Y₁)
    {e : (EnrichedDGCategory.hom (k := k) X₀ X₁).X 0}
    {e' : (EnrichedDGCategory.hom (k := k) Y₀ Y₁).X 0} (he : HEq e e')
    (h : IsExtensionEdge e V) : IsExtensionEdge e' V := by
  subst h₀ h₁
  obtain rfl := eq_of_heq he
  exact h

/-- **Horns on an edge of extension fill.** -/
theorem fillsInitialHorns_of_isExtensionEdge {P : Set C} {s : Simplex k C 1}
    (h : ∀ V ∈ P, IsExtensionEdge (s.f 0 0 1 Fin.elim0 isChain_zero_one) V) :
    FillsInitialHorns (X := dgNerve k C) {x | Simplex.obj x 0 ∈ P} s := by
  intro n σ hσ hP
  let α : Fin (1 + 1) →o Fin (n + 3) := ⟨![0, Horn.innerVertices n 0], fun a b hab => by
    match a, b, hab with
    | 0, _, _ => exact Fin.zero_le _
    | 1, 1, _ => exact le_rfl⟩
  have hcov : Horn.Covered (0 : Fin (n + 3)) α := ⟨Fin.last (n + 2), Fin.last_pos.ne', fun a => by
    match a with
    | 0 => exact Fin.last_pos.ne
    | 1 => exact (Horn.innerVertices_lt_last _ _).ne⟩
  have hval : Horn.value σ α hcov = s := by
    rw [← hσ]
    refine congrArg (σ.app (op ⦋1⦌)) (Subtype.ext (stdSimplex.objEquiv.injective
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_)))))
    match a with
    | 0 => rfl
    | 1 => rfl
  have hobj := (Horn.value_obj σ α hcov).symm.trans (congrArg Simplex.obj hval)
  have hedge : HEq (s.f 0 0 1 Fin.elim0 isChain_zero_one) (Horn.initialEdge σ) := by
    have h₁ := Horn.chainValue_map σ α hcov 0 1 Fin.elim0 isChain_zero_one
    rw [show α ∘ Fin.elim0 = Fin.elim0 from funext fun t => t.elim0] at h₁
    refine (Simplex.f_heq ?_ rfl rfl rfl _ _).trans (heq_of_eq h₁.symm)
    rw [Horn.simplex, Simplex.castObj_eq, hval]
  obtain ⟨y, hy⟩ := Horn.exists_initial_filler σ (isExtensionEdge_of_heq (congrFun hobj 0).symm
    (congrFun hobj 1).symm hedge (h _ (hP ⟨stdSimplex.obj₀Equiv.symm (Fin.last (n + 2)), by
      simp [horn_obj_eq_univ]⟩ (by
        intro h
        exact Fin.last_pos.ne' (stdSimplex.obj₀Equiv.symm.injective h)))))
  refine ⟨SSet.yonedaEquiv.symm y, NatTrans.ext (funext fun ⟨⟨l⟩⟩ => ?_)⟩
  ext ⟨g, hg⟩
  obtain ⟨g, rfl⟩ := stdSimplex.objEquiv.symm.surjective g
  obtain ⟨p, hp, hp'⟩ := (mem_horn_iff_notMem_range _ _).1 hg
  exact hy g.toOrderHom ⟨p, hp, fun a ha => hp' ⟨a, ha⟩⟩

end FurtherNotions.DerivedReflection
