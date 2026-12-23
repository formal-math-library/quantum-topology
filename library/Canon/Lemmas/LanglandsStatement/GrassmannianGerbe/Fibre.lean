import Canon.LanglandsStatement.SatakeFunctor.GrassmannianValue
import Canon.Lemmas.LanglandsStatement.GrassmannianGerbe.Position

/-!
# Schubert cells in the gerbe on the affine Grassmannian

The points of the gerbe of roots over a Schubert cell are the rational points whose position is the
cocharacter of the cell, and those over a Schubert variety the ones whose position is at most it.

## Main results

* `LanglandsStatement.mem_pointsOver_orbitPoints`,
  `LanglandsStatement.mem_pointsOver_orbitClosurePoints`.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry

namespace LanglandsStatement

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {x : testScheme (CommAlgCat.of k k) ⟶ X}

/-- The inclusion of the gerbe at a rational point. -/
noncomputable abbrev grassmannianGerbeAt.inclusion (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    (grassmannianGerbeAt (H := H) x).toBasedCategory ⥤ᵇ
      (grassmannianGerbe k H X 0).toBasedCategory :=
  ClassicalPrestack.restrictPointsι _ _ _

/-- The algebra of a rational point is the field. -/
theorem nonempty_iso_of_mem_pointsOver {A : (grassmannianGerbeAt (H := H) x).obj}
    {S : Set (GrassmannianPoint X (hopfGroup k H) (Fin 1) (CommAlgCat.of k k))}
    (h : A ∈ pointsOver x S) : Nonempty (A.obj.obj.point.chain.algebra ≅ CommAlgCat.of k k) :=
  h.elim fun e _ => ⟨e⟩

theorem pointsOver_sdiff
    (S T : Set (GrassmannianPoint X (hopfGroup k H) (Fin 1) (CommAlgCat.of k k))) :
    pointsOver x (S \ T) = pointsOver x S \ pointsOver x T := by
  refine Set.ext fun A => ⟨fun ⟨e, h⟩ => ⟨⟨e, h.1⟩, fun ⟨e', h'⟩ => h.2 ?_⟩,
    fun ⟨⟨e, h⟩, hn⟩ => ⟨e, h, fun h' => hn ⟨e, h'⟩⟩⟩
  rwa [show e.hom = e'.hom from (cancel_epi e'.inv).1
    (CommAlgCat.hom_ext (Subsingleton.elim _ _))]

variable [IsAlgClosed k] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {P : HopfAlgebra.BorelTorus k H Λ} {l : Λ →+ ℤ}
  {A : (grassmannianGerbeAt (H := H) x).obj}

/-- **The points of the gerbe over a Schubert cell.** -/
theorem mem_pointsOver_orbitPoints :
    A ∈ pointsOver x (orbitPoints P x l) ↔ P.IsDominant l ∧ A.obj.obj.HasPosition P l := by
  refine ⟨fun ⟨e, h⟩ => ⟨h.2.1, e, h.2.2⟩, fun ⟨h, e, h'⟩ => ⟨e, ?_, h, h'⟩⟩
  obtain ⟨f, hf⟩ : ∃ f : CommAlgCat.of k k ⟶ A.obj.obj.point.chain.algebra,
      ∀ i, A.obj.obj.toGrassmannianPoint.points i = testHom f ≫ x := by
    clear h' e
    obtain ⟨⟨B⟩, hA⟩ := A
    have hop := B.operation_eq
    obtain ⟨⟨⟨⟩⟩⟩ := B
    subst hop
    exact ⟨_, fun i => hA i⟩
  refine (congrArg (testHom e.hom ≫ ·) (hf 0)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ x) ?_).trans (Category.id_comp x))
  refine (PuncturedDiscData.testHom_comp _ _).symm.trans ?_
  exact (congrArg testHom (CommAlgCat.hom_ext (Subsingleton.elim _ _))).trans
    (PuncturedDiscData.testHom_id _)

/-- **The points of the gerbe over a Schubert variety.** -/
theorem mem_pointsOver_orbitClosurePoints [CharZero k] :
    A ∈ pointsOver x (orbitClosurePoints P x l) ↔
      P.IsDominant l ∧ ∃ μ, P.DominanceLE μ l ∧ A ∈ pointsOver x (orbitPoints P x μ) :=
  ⟨fun ⟨e, h, μ, hμ, hA⟩ => ⟨h, μ, hμ, e, hA⟩, fun ⟨h, μ, hμ, e, hA⟩ => ⟨e, h, μ, hμ, hA⟩⟩

end LanglandsStatement
