/-
Families of objects with a property and the official full suboperad.
-/
import Canon.HomologyTheories.Proofs.Monoidal.FamilyDiscs
import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.InnerFibrationInverse
import Canon.Lemmas.Links2.InfinityCat.OperadicNerveMembers

/-!
# Families of objects with a property

In the operadic nerve of a topological category the proofs take, for a property `P` of its objects,
the families all of whose members have the property `P`
(`HomologyTheories.OperadPart.IsPartVertex`).  The official full suboperad spanned by the objects
with the property `P` also contains the families of objects equivalent to these.  So both have the
same objects if `P` is closed under equivalence, and the same up to equivalence in general.

## Main results

* `Published2.Links.InfinityCat.mem_fullSuboperad_iff`: the objects of the full suboperad.
* `Published2.Links.InfinityCat.isPartVertex_iff`: the case of a property closed under equivalence.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat InfinityCat.OperadicNerve
open SSet hiding fullSubcomplex IsInvertibleEdge
open HomologyTheories.OperadPart (IsPartVertex)

namespace Published2.Links.InfinityCat

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  (P : C → Prop)

/-- Two objects of a topological category are equivalent in the underlying ∞-category of its
operadic nerve. -/
def AreEquivalent (U : C ⥤ Type u)
    (hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2) (M N : C) : Prop :=
  ∃ g : Edge (X := (underlying (proj U hC) : SSet.{u + 1})) (objectColor U hC M)
    (objectColor U hC N), IsInvertibleEdge g

/-- Every colour of an operadic nerve is an object. -/
theorem exists_eq_objectColor (c : Color (proj U hC)) : ∃ M, c = objectColor U hC M := by
  have h1 : (proj U hC).app _ (vertex (family c.1)) = NFin.pt 1 := by
    rw [vertex_family]
    exact (vertex_mem_fibre_iff _ _ _).1 c.2
  have h2 : (family c.1).1 = 1 := congrArg ULift.down
    ((nerveEquiv (C := FinPtd.{u + 1})).symm.injective ((proj_app_vertex _).symm.trans h1) :
      FinPtd.of (family c.1).1 = FinPtd.of 1)
  have h3 : ∀ X : Fam U hC, X.1 = 1 → ∃ M, X = Fam.singleObj U hC M := by
    rintro ⟨k, X⟩ rfl
    exact ⟨X 0, Sigma.ext rfl (heq_of_eq (funext fun i => congrArg X (Subsingleton.elim _ _)))⟩
  obtain ⟨M, hM⟩ := h3 _ h2
  exact ⟨M, Subtype.ext ((vertex_family c.1).symm.trans (congrArg vertex hM))⟩

/-- For every property `P`, a family of objects belongs to the official full suboperad spanned by
the objects with the property `P` if and only if each of its members is equivalent to such an
object. -/
theorem mem_fullSuboperad_iff (v : (OperadicNerve U hC) _⦋0⦌) :
    v ∈ (fullSuboperad (proj U hC) {c | ∀ i, P ((family c.1).2 i)}).obj (op ⦋0⦌) ↔
      ∀ i, ∃ M, P M ∧ AreEquivalent U hC ((family v).2 i) M := by
  have hv := vertex_family v
  rw [vertex_mem_fullSuboperad_iff]
  constructor
  · rintro ⟨m, hm, h⟩ i
    have h2 : m = (family v).1 := congrArg ULift.down
      ((nerveEquiv (C := FinPtd.{u + 1})).symm.injective
        (hm.symm.trans ((congrArg _ hv.symm).trans (proj_app_vertex _))) :
        FinPtd.of m = FinPtd.of (family v).1)
    subst h2
    obtain ⟨c, hc, f, hf₁, hf₀, hpf, hf⟩ := h i
    obtain ⟨h₁, h₀, hpe, hce⟩ := memberHom_spec U hC (family v) i
    obtain ⟨g, hg⟩ := exists_isInvertibleEdge_of_rho (hf₁.trans (hv.symm.trans h₁.symm)) h₀ hf₀
      hpe hpf hce hf
    obtain ⟨M, rfl⟩ := exists_eq_objectColor c
    exact ⟨M, hc (0 : Fin 1), g, hg⟩
  · intro h
    refine ⟨(family v).1, (congrArg _ hv.symm).trans (proj_app_vertex _), fun i => ?_⟩
    obtain ⟨M, hM, g, hg⟩ := h i
    obtain ⟨h₁, h₀, hpe, hce⟩ := memberHom_spec U hC (family v) i
    have hq : InnerFibration (proj U hC) := innerFibration_of_quasicategory_nerve (D := FinPtd) _
    have := quasicategory_fibre (proj U hC) (NFin.pt 1)
    have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
    obtain ⟨I⟩ := hg.nonempty_invStruct
    have hg' : IsCoCartesianEdge (proj U hC) g.edge.1 :=
      isCoCartesianEdge_of_isInvertibleEdge hq (g.map (underlying (proj U hC)).ι)
        ⟨(I.map (underlying (proj U hC)).ι).ofEq rfl⟩
    have hgp : (proj U hC).app _ g.edge.1 = NFin.σ 0 (NFin.pt 1) := by
      obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 g.edge.2
      rw [← hf, Subsingleton.elim f (SimplexCategory.σ 0)]
      rfl
    obtain ⟨σ, hσ₂, hσ₀, hσ⟩ := exists_triangle_over (proj U hC) (edge (Fam.memberHom (family v) i))
      g.edge.1 (h₀.trans (congrArg Subtype.val g.src_eq).symm) (NFin.σ 1 (NFin.rho _ i).edge)
      ((δ_comp_σ_succ_apply (1 : Fin 2) _).trans hpe.symm)
      ((δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _).trans
        ((congrArg (NFin.σ 0) (NFin.rho _ i).tgt_eq).trans hgp.symm))
    refine ⟨objectColor U hC M, fun _ => hM, (OperadicNerve U hC).δ 1 σ, ?_, ?_, ?_, ?_⟩
    · exact (δ_comp_δ_apply (S := OperadicNerve U hC) (i := (1 : Fin 2)) (j := (1 : Fin 2))
        le_rfl σ).symm.trans ((congrArg ((OperadicNerve U hC).δ 1) hσ₂).trans (h₁.trans hv))
    · exact (δ_comp_δ_apply (S := OperadicNerve U hC) (i := (0 : Fin 2)) (j := (0 : Fin 2))
        le_rfl σ).trans ((congrArg ((OperadicNerve U hC).δ 0) hσ₀).trans
          (congrArg Subtype.val g.tgt_eq))
    · rw [δ_naturality_apply, hσ]
      exact δ_comp_σ_self_apply (1 : Fin 2) _
    · exact IsCoCartesianEdge.comp_triangle (D := FinPtd) hq σ (hσ₂.symm ▸ hce) (hσ₀.symm ▸ hg')

/-- For every property `P`, the families all of whose members have the property belong to the
official full suboperad. -/
theorem mem_fullSuboperad_of_isPartVertex {v : (OperadicNerve U hC) _⦋0⦌}
    (hv : IsPartVertex P v) :
    v ∈ (fullSuboperad (proj U hC) {c | ∀ i, P ((family c.1).2 i)}).obj (op ⦋0⦌) :=
  (mem_fullSuboperad_iff P v).2 fun i => ⟨_, hv i, Edge.id _, isInvertibleEdge_id _⟩

/-- **Families with a property.**  If the property `P` is closed under equivalence, the vertices
that the proofs take for `P` are the objects of the official full suboperad spanned by the objects
with the property `P`. -/
theorem isPartVertex_iff (hP : ∀ M N, AreEquivalent U hC M N → P N → P M)
    (v : (OperadicNerve U hC) _⦋0⦌) :
    IsPartVertex P v ↔
      v ∈ (fullSuboperad (proj U hC) {c | ∀ i, P ((family c.1).2 i)}).obj (op ⦋0⦌) := by
  refine ⟨mem_fullSuboperad_of_isPartVertex P, fun h i => ?_⟩
  obtain ⟨N, hN, he⟩ := (mem_fullSuboperad_iff P v).1 h i
  exact hP _ N he hN

end Published2.Links.InfinityCat
