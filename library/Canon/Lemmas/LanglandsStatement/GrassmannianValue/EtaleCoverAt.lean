import Canon.LanglandsStatement.SatakeFunctor.GrassmannianValue
import Canon.Lemmas.LanglandsStatement.GrassmannianValue.EtaleCover

/-!
# The étale cover of the affine Grassmannian of the trivial group

For the trivial group a point covers the gerbe of roots on the affine Grassmannian at a point of the
curve, as the root has a generator of square one over an étale double cover.

## Main results

* `LanglandsStatement.TrivialGroupChain.exists_etaleCover_grassmannianGerbeAt`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands InfinityCat DerivedGeometry

namespace LanglandsStatement.TrivialGroupChain

attribute [local instance] subsingleton_sectionsOn

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- **The gerbe of the trivial group at a point of the curve has an étale cover by a point.** -/
theorem exists_etaleCover_grassmannianGerbeAt [CharZero k]
    (x : testScheme (CommAlgCat.of k k) ⟶ X) : ∃ a : (grassmannianGerbeAt (H := k) x).obj,
      (grassmannianGerbeAt (H := k) x).p.obj a = CommAlgCat.of k k ∧
      (grassmannianGerbeAt (H := k) x).IsEtaleCover a := by
  have he {R : CommAlgCat.{u} k} (f g : CommAlgCat.of k k ⟶ R) : f = g :=
    CommAlgCat.hom_ext (Subsingleton.elim _ _)
  refine ⟨⟨⟨grassmannianPoint fun _ => x, hasBaseChanges_grassmannianPoint _⟩, fun i => ?_⟩, rfl,
    fun y => ?_⟩
  · exact ((congrArg (· ≫ x) ((congrArg testHom (he _ (𝟙 _))).trans
      (PuncturedDiscData.testHom_id _))).trans (Category.id_comp x)).symm
  have hx i : testHom (CommAlgCat.ofHom (Algebra.ofId k y.obj.obj.point.chain.algebra)) ≫ x =
      testHom (𝟙 _) ≫ tuple y.obj.obj i := by
    rw [PuncturedDiscData.testHom_id, Category.id_comp]
    exact (y.property _).symm
  obtain ⟨Z, i, j, hj, hs, hu⟩ := exists_coproduct (isUnit_iff_ne_zero.2 two_ne_zero)
    (isGenerator_grassmannianPoint fun _ => x) y.obj.property _ (𝟙 _) hx
    (fun f g _ => ⟨g, ⟨he _ _, Category.id_comp g⟩,
      fun t ht => (Category.id_comp t).symm.trans ht.2⟩)
    (RingHom.Etale.of_bijective Function.bijective_id) fun p => ⟨p, rfl⟩
  refine ⟨⟨⟨Z, ClassicalPrestack.hasBaseChanges_of_hom y.obj.property j⟩,
    RootedGrassmannianPoint.IsAt.of_hom (ObjectProperty.homMk j) y.property⟩,
    ObjectProperty.homMk (ObjectProperty.homMk i), ObjectProperty.homMk (ObjectProperty.homMk j),
    nonempty_isColimit fun w f g => ?_, hj, hs⟩
  obtain ⟨h, hh, hu⟩ := hu w.obj.obj f.hom.hom g.hom.hom
  exact ⟨ObjectProperty.homMk (ObjectProperty.homMk h), ⟨ObjectProperty.hom_ext _
    (ObjectProperty.hom_ext _ hh.1), ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ hh.2)⟩,
    fun h' hh' => ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _
      (hu h'.hom.hom ⟨congrArg (·.hom.hom) hh'.1, congrArg (·.hom.hom) hh'.2⟩))⟩

end LanglandsStatement.TrivialGroupChain

end
