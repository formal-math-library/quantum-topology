import Canon.Lemmas.InfinityCat.ColimitInterchange
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues
import Canon.Lemmas.LanglandsSpectral.LS.Laft.ConvergentOfPostnikovLocal
import Canon.Lemmas.FurtherNotions.LocallyFiniteType.Proofs.AffineFiniteType
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence

/-!
# Affine schemes locally almost of finite type

Over a field of characteristic zero every animated algebra has truncations. So an algebra `A` whose
affine prestack `Spec A` is locally almost of finite type is itself almost of finite type: in each
degree the map to a truncation, a filtered colimit of algebras almost of finite type, factors
through one of these.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry I*, Chapter 2,
Lemma 1.6.6 and 1.7.

## Main results

* `FurtherNotions.LocallyFiniteType.exists_edge_truncated`: truncations exist.
* `FurtherNotions.LocallyFiniteType.isAlmostFiniteType_of_isLocallyAlmostOfFiniteType`: the theorem.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet
open DerivedGeometry DerivedGeometry.animatedAlgebras DerivedGeometry.Prestack LanglandsSpectral

noncomputable section

namespace FurtherNotions.LocallyFiniteType

/-- The maps of homotopy groups along a composite of arrows that are bijective on them. -/
theorem bijective_homotopyGroupMap_of_compStruct {k : Type u} [CommRing k] (i : ℕ)
    {A B C : (animatedAlgebras k) _⦋0⦌} {a : Edge A B} {b : Edge B C} {c : Edge A C}
    (s : Edge.CompStruct a b c)
    (ha : Function.Bijective (homotopyGroupMap i a.edge (Fin.zero_le (1 : Fin 2))))
    (hb : Function.Bijective (homotopyGroupMap i b.edge (Fin.zero_le (1 : Fin 2)))) :
    Function.Bijective (homotopyGroupMap i c.edge (Fin.zero_le (1 : Fin 2))) := by
  have ha' := (bijective_homotopyGroupMap_iff i (SimplexCategory.δ (2 : Fin 3)).op s.d₂
    (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le _) (i' := (0 : Fin 3)) (j' := (1 : Fin 3))
    rfl rfl (Fin.zero_le _)).1 ha
  have hb' := (bijective_homotopyGroupMap_iff i (SimplexCategory.δ (0 : Fin 3)).op s.d₀
    (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le _) (i' := (1 : Fin 3)) (j' := (2 : Fin 3))
    rfl rfl (by decide)).1 hb
  refine (bijective_homotopyGroupMap_iff i (SimplexCategory.δ (1 : Fin 3)).op s.d₁
    (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le _) (i' := (0 : Fin 3)) (j' := (2 : Fin 3))
    rfl rfl (Fin.zero_le _)).2 ?_
  rw [← funext (homotopyGroupMap_trans s.simplex i (Fin.zero_le (1 : Fin 3)) _)]
  exact hb'.comp ha'

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
/-- The apex of a strict tower is the algebra itself. -/
theorem strictDiagram_towerCones_apexVertex (R : (semifreeAlgebras k).Obj) :
    (strictDiagram (towerCones.obj (toStrictSemifree R))).app _ apexVertex =
      (toAnimated k).app _ (algebraVertex R) := by
  let T : towerShape.{u} ⟶ DGAlgebra k := SSet.const (algebraVertex R)
  have hT : T.app _ apexVertex = algebraVertex R := InfinityCat.const_app_vertex _ _
  rw [← row_truncationPlane_vertex T hT.symm, ← hT]
  refine Eq.trans ?_ (congrArg (fun f : towerShape.{u} ⟶ animatedAlgebras k => f.app _ apexVertex)
    (col_truncationPlane T))
  exact congrArg (fun v => (truncationPlane T).app (op ⦋0⦌) (apexVertex, v))
    (InfinityCat.const_app_vertex (X := towerShape.{u}) apexVertex apexVertex).symm

/-- **Truncations.** Every animated algebra has a map to an `n`-truncated one that is bijective on
the homotopy groups up to `n`. -/
theorem exists_edge_truncated (A : (animatedAlgebras k) _⦋0⦌) (n : ℕ) :
    ∃ (x : (truncated (k := k) n : SSet.{u + 1}) _⦋0⦌) (e : Edge A x.1), ∀ i ≤ n,
      Function.Bijective (homotopyGroupMap i e.edge (Fin.zero_le (1 : Fin 2))) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨-, -, G, -, hG⟩ := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  obtain ⟨R, hR⟩ : ∃ R : (semifreeAlgebras k).Obj, algebraVertex R = G.app _ A :=
    ⟨_, (CoherentNerve.eq_ofNerve_zero _).symm⟩
  obtain ⟨ε, hε⟩ : ∃ ε : Edge A ((toAnimated k).app _ (algebraVertex R)),
      InfinityCat.IsInvertibleEdge ε := by
    rw [hR]
    exact hG.symm.exists_edge A
  obtain ⟨x, τ, hτ⟩ : ∃ (x : (truncated (k := k) n : SSet.{u + 1}) _⦋0⦌)
      (τ : Edge ((toAnimated k).app _ (algebraVertex R)) x.1), ∀ i ≤ n, ClassesIso i τ.edge := by
    refine ⟨⟨_, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 fun i hi =>
      subsingleton_homotopyGroup_stage R hi⟩, Edge.mk _ ?_ ?_, fun i hi =>
        classesIso_towerCones R n i fun h => absurd h (by omega)⟩
    · exact ((SSet.δ_naturality_apply _ _ _).symm.trans (congrArg _ (δ_one_towerEdge n))).trans
        (strictDiagram_towerCones_apexVertex R)
    · exact (SSet.δ_naturality_apply _ _ _).symm.trans (congrArg _ (δ_zero_towerEdge n))
  obtain ⟨c, ⟨s⟩⟩ := InfinityCat.exists_compStruct ε τ
  exact ⟨x, c, fun i hi => bijective_homotopyGroupMap_of_compStruct i s
    (bijective_homotopyGroupMap_of_isInvertibleEdge i ε hε rfl _)
    (bijective_homotopyGroupMap_of_bijective_sphereClasses i (m := op ⦋1⦌) τ.edge
      (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le _) (hτ i hi).bijective)⟩

/-- **Algebras of prestacks locally almost of finite type.** If an affine prestack is locally almost
of finite type, its algebra is almost of finite type, provided that truncated algebras are filtered
colimits of algebras almost of finite type. -/
theorem isAlmostFiniteType_of_isLocallyAlmostOfFiniteType {A : (animatedAlgebras k) _⦋0⦌}
    (hA : IsLocallyAlmostOfFiniteType (Spec A))
    (hgen : ∀ (n : ℕ) (x : (truncated (k := k) n : SSet.{u + 1}) _⦋0⦌),
      IsFilteredColimitOfFinite x) : IsAlmostFiniteType A := by
  have key N : Algebra.FiniteType k ((piZeroChain A).obj (0 : Fin 1)) ∧
      Module.Finite ((piZeroChain A).obj (0 : Fin 1)) (homotopyGroup N A (0 : Fin 1)) := by
    obtain ⟨x, e, he⟩ := exists_edge_truncated A N
    exact (finite_of_preservesFilteredColimits (hA.2 N) (hgen N x) e (he 0 N.zero_le)).imp_right
      fun h => h N (he N le_rfl)
  exact ⟨(key 0).1, fun N => (key N).2⟩

end FurtherNotions.LocallyFiniteType

end
