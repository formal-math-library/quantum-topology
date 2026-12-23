import Canon.LanglandsStatement.SatakeFunctor.GrassmannianValue
import Canon.Lemmas.LanglandsTheory.Grassmannian.BaseChange
import Canon.Lemmas.LanglandsTheory.LoopFamilies.Discs
import Canon.Lemmas.LanglandsTheory.Spherical.Shapes
import Canon.Lemmas.SatakeTheory.PointFibre.ToGrassmannian

/-!
# Arcs act transitively on an orbit

Two rational points of the fibre of the Grassmannian in one orbit differ by an arc: the first with
another frame, which is a translate of its frame by an arc, is isomorphic to the second.  So a
condition on rational points that reads only the chain with roots and is invariant under
isomorphisms holds on all of an orbit as soon as it holds at one point.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Proposition 2.1.5.

## Main results

* `LanglandsTheory.Grassmannian.isIso_functionsTestHom`: maps of discs over isomorphisms are
  isomorphisms.
* `LanglandsTheory.Grassmannian.exists_point_eq_and_iso_of_mem_orbitPoints`: transitivity.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands InfinityCat LanglandsStatement LanglandsStatement.FactorisationOperation
open SatakeTheory.PointFibre

namespace LanglandsTheory.Grassmannian

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- A map of the discs of two points at one rational point over an isomorphism of algebras is an
isomorphism. -/
theorem isIso_functionsTestHom {A B : RootedGrassmannianPoint k H X 0}
    {x : testScheme (CommAlgCat.of k k) ⟶ X}
    (hA : ∀ i, A.point.chain.points i =
      testHom (CommAlgCat.ofHom (Algebra.ofId k A.point.chain.algebra)) ≫ x)
    (hB : ∀ i, B.point.chain.points i =
      testHom (CommAlgCat.ofHom (Algebra.ofId k B.point.chain.algebra)) ≫ x)
    (d : A.point.chain.discOn Set.univ ⟶ B.point.chain.discOn Set.univ) [IsIso d.map] :
    IsIso (functionsTestHom X d) := by
  obtain ⟨t, ht⟩ := LoopFamilies.exists_uniformizer (ratPoint x)
  let := uniquePoint A hA
  let := uniquePoint B hB
  have : IsIso (chartOn A ht hA) := isIso_algHomEquivSpec _
  have : IsIso (chartOn B ht hB) := isIso_algHomEquivSpec _
  have : IsIso (discOverMap d.map) :=
    ⟨discOverMap (inv d.map),
      (discOverMap_comp _ _).symm.trans
        ((congrArg discOverMap (IsIso.inv_hom_id d.map)).trans (discOverMap_id _)),
      (discOverMap_comp _ _).symm.trans
        ((congrArg discOverMap (IsIso.hom_inv_id d.map)).trans (discOverMap_id _))⟩
  have h : chartOn B ht hB ≫ functionsTestHom X d = discOverMap d.map ≫ chartOn A ht hA :=
    discChart_naturality (D := A.point.chain.discOn Set.univ)
      (E := B.point.chain.discOn Set.univ) ht rfl (discOn_punctured _) rfl (discOn_punctured _) d
  have : IsIso (chartOn B ht hB ≫ functionsTestHom X d) := h ▸ inferInstance
  exact IsIso.of_isIso_comp_left (chartOn B ht hB) _

variable {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {x : testScheme (CommAlgCat.of k k) ⟶ X} {l : Λ →+ ℤ}

/-- **Arcs act transitively on an orbit**: of two rational points in one orbit, the first with a
translate of its frame is isomorphic to the second. -/
theorem exists_point_eq_and_iso_of_mem_orbitPoints (hH : HopfAlgebra.IsReductive k H)
    {a b : (grassmannianGerbeAt (H := H) x).obj} (ha : a ∈ pointsOver x (orbitPoints P x l))
    (hb : b ∈ pointsOver x (orbitPoints P x l)) :
    ∃ c : (grassmannianGerbeAt (H := H) x).obj,
      c.obj.obj.point = a.obj.obj.point ∧ Nonempty (c ≅ b) := by
  let A : RootedGrassmannianPoint k H X 0 := a.obj.obj
  let B : RootedGrassmannianPoint k H X 0 := b.obj.obj
  rw [mem_pointsOver_orbitPoints] at ha hb
  obtain ⟨ea, -⟩ := ha.2
  obtain ⟨eb, -⟩ := hb.2
  let ra : k ≃+* A.point.chain.algebra := (CommAlgCat.algEquivOfIso ea.symm).toRingEquiv
  let rb : k ≃+* B.point.chain.algebra := (CommAlgCat.algEquivOfIso eb.symm).toRingEquiv
  have : IsLocalRing A.point.chain.algebra := ra.isLocalRing
  have : IsLocalRing B.point.chain.algebra := rb.isLocalRing
  have hsq : ∀ c : B.point.chain.algebra, IsUnit c → IsSquare c := fun c _ => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_eq_mul_self (rb.symm c)
    exact ⟨rb z, by rw [← map_mul, ← hz, RingEquiv.apply_symm_apply]⟩
  have hA : ∀ i, A.point.chain.points i =
      testHom (CommAlgCat.ofHom (Algebra.ofId k A.point.chain.algebra)) ≫ x := a.property
  have hB : ∀ i, B.point.chain.points i =
      testHom (CommAlgCat.ofHom (Algebra.ofId k B.point.chain.algebra)) ≫ x := b.property
  have hp : ∀ i, B.point.chain.points i = testHom (ea ≪≫ eb.symm).hom ≫ A.point.chain.points
      (labelMap (eqToHom (A.operation_eq.trans B.operation_eq.symm)) i) := fun i => by
    rw [hA, hB, ← Category.assoc, ← PuncturedDiscData.testHom_comp]
    exact congrArg (fun g => testHom g ≫ x)
      (CommAlgCat.hom_ext (AlgHom.ext fun r => ((ea ≪≫ eb.symm).hom.hom.commutes r).symm))
  obtain ⟨φ, ho, hm⟩ := exists_rootedHom_of_hasPositionShape hH hsq _ hp
    (hasPosition_iff_shape.1 ha.2).2 (hasPosition_iff_shape.1 hb.2).2
  -- the frame of the first point which the morphism takes to that of the second
  let d := ChainPoint.pushDiscHom φ.chain (L := Set.univ) (L' := Set.univ) (Set.subset_univ _)
  have : IsIso φ.chain.map := hm ▸ inferInstance
  have : IsIso d.map := inferInstanceAs (IsIso φ.chain.map)
  have := isIso_functionsTestHom hA hB d
  let M := RootedGrassmannianPoint.startMap (A := A) (B := B) φ
  let A' : RootedGrassmannianPoint k H X 0 :=
    { point := A.point
      operation_eq := A.operation_eq
      frame := inv (functionsTestHom X d) ≫ B.frame ≫ M.hom
      frame_proj := by
        rw [Category.assoc, Category.assoc, M.isPullback.w]
        refine (congrArg (inv (functionsTestHom X d) ≫ ·) ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ functionsTestHom X d) B.frame_proj).trans (Category.id_comp _)))).trans ?_
        exact IsIso.inv_hom_id _ }
  let c : (grassmannianGerbeAt (H := H) x).obj := ⟨⟨A', hasBaseChanges_point hH A'⟩, hA⟩
  let f : A' ⟶ B := ⟨φ, ho, (IsIso.hom_inv_id_assoc _ _).symm⟩
  let ψ : c ⟶ b := ObjectProperty.homMk (ObjectProperty.homMk f)
  refine ⟨c, rfl, ?_⟩
  have := (grassmannianGerbeAt (H := H) x).isStronglyCocartesian ψ
  have hψ : (grassmannianGerbeAt (H := H) x).p.map ψ = (ea ≪≫ eb.symm).hom := hm
  have : IsIso ((grassmannianGerbeAt (H := H) x).p.map ψ) := hψ ▸ Iso.isIso_hom _
  have := Functor.IsStronglyCocartesian.isIso_of_base_isIso (grassmannianGerbeAt (H := H) x).p
    ((grassmannianGerbeAt (H := H) x).p.map ψ) ψ
  exact ⟨asIso ψ⟩

end LanglandsTheory.Grassmannian

end
