import Canon.DerivedGeometry.SimplicialQCoh
import Canon.Lemmas.DerivedGeometry.InvertingLocusStack
import Canon.Lemmas.DerivedGeometry.PointStack
import Canon.Lemmas.DerivedGeometry.SimplicialAlgebra.ConstantAlgebras
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues

/-!
# Loci of algebras and their simplicial points

A locus of the animated algebras whose components have a property has affine diagonal; it is a
derived stack when the property passes to finite products and is reflected by faithfully flat maps.
It has a simplicial point over every algebra with the property, and at each of its simplicial points
the vertices up to homotopy of the algebra have it.

## Main results

* `DerivedGeometry.FurtherTheory.hasAffineDiagonal_of_mono`.
* `DerivedGeometry.FurtherTheory.isDerivedStack_algebraLocus`.
* `DerivedGeometry.FurtherTheory.exists_simplicialPoint_algebraLocus`.
* `DerivedGeometry.FurtherTheory.algebraLocus_components`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry.FurtherTheory

variable {k : Type u} [CommRing k]

/-- A prestack whose points are some of the animated algebras has affine diagonal: its diagonal
is an isomorphism. -/
theorem hasAffineDiagonal_of_mono (Y : Prestack k) [Mono Y.obj.hom] :
    HasAffineDiagonal Y.proj := by
  have hinj : ∀ n, Function.Injective (Y.proj.app n) := fun n => by
    have : Mono (Y.obj.hom.app n) := inferInstance
    exact (mono_iff_injective (Y.obj.hom.app n)).1 this
  have : Quasicategory (animatedAlgebras k) := by
    have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
    unfold animatedAlgebras
    infer_instance
  have : Quasicategory Y.points := by
    have := leftFibrations.innerFibration (q := Y.proj) Y.property
    exact quasicategory_of_innerFibration Y.proj
  intro y
  let D := diagonal Y.proj
  have hD : ∀ n, Function.Bijective (D.app n) := fun n =>
    ⟨fun a b h => congrArg (fun p => p.1.1) h,
      fun p => ⟨p.1.1, Subtype.ext (Prod.ext rfl (hinj n p.2))⟩⟩
  have : ∀ n, IsIso (D.app n) := fun n => (isIso_iff_bijective _).2 (hD n)
  have : IsIso D := NatIso.isIso_of_isIso_app _
  have : Quasicategory (fibreProduct Y.proj Y.proj : SSet.{u + 1}) :=
    quasicategory_of_iso (Y := (fibreProduct Y.proj Y.proj : SSet.{u + 1})) (asIso D)
  let pr := (pointFibreProduct D y).ι ≫ snd _ _
  have : ∀ n, IsIso (pr.app n) := fun n => by
    have hDn := hD n
    refine (isIso_iff_bijective _).2 ⟨fun a b h => ?_, fun s => ?_⟩
    · change a.1.2 = b.1.2 at h
      exact Subtype.ext (Prod.ext (hDn.1 (a.2.trans ((congrArg _ h).trans b.2.symm))) h)
    · obtain ⟨x, hx⟩ := hDn.2 ((altSlice.forget _).app n s)
      exact ⟨⟨(x, s), hx⟩, rfl⟩
  have : IsIso pr := NatIso.isIso_of_isIso_app _
  obtain ⟨c, hc⟩ := ((isIso_iff_bijective (pr.app (op ⦋0⦌))).1 inferInstance).2
    (altSlice.coconeVertexOf
      (p := (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ (fibreProduct Y.proj Y.proj : SSet.{u + 1})))
      (SSet.const y) y (comp_const _ _) (comp_const _ _))
  refine ⟨c, (isStronglyInitial_app_iff_of_isIso pr c).1 ?_⟩
  rw [hc]
  exact HomInitial.isStronglyInitial_identity y

section Stack

variable {P : CommAlgCat.{u} k → Prop} (hP : ∀ ⦃R S : CommAlgCat.{u} k⦄, (R ⟶ S) → P R → P S)

/-- A locus is a derived stack when its property passes to finite products and is reflected by
faithfully flat maps. -/
theorem isDerivedStack_algebraLocus
    (hprod : ∀ (n : ℕ) (A : CommAlgCat.{u} k) (B : Fin n → CommAlgCat.{u} k) (g : ∀ i, A ⟶ B i),
      (Function.Bijective fun (a : A) i => (g i).hom a) → (∀ i, P (B i)) → P A)
    (hflat : ∀ ⦃R S : CommAlgCat.{u} k⦄ (g : R ⟶ S), g.hom.toRingHom.FaithfullyFlat → P S → P R) :
    IsDerivedStack (algebraLocus P hP).obj := by
  refine ⟨(algebraLocus P hP).property, fun n F hF => ?_, fun A B f _ hff X hX => ?_⟩
  · refine isLocalAlong_of_mono _ (algebraLocus P hP).property fun φ =>
      nonempty_hom_algebraLocus_iff.2 ?_
    have hφ := nonempty_hom_algebraLocus_iff.1 ⟨φ⟩
    have hfactor : ∀ i : ULift.{u + 1} (Fin n), P (piZeroObj
        (F.app (op ⦋0⦌) (nerveEquiv.symm (op (WithTerminal.incl.obj (Discrete.mk i) :
          ProductShape.{u} n))))) := fun i =>
      (congrArg (fun t => P (piZeroObj (F.app (op ⦋0⦌) t))) (ComposableArrows.ext₀ rfl)).mp
        (hφ (nerveEquiv.symm (op (Discrete.mk i))))
    intro v
    obtain ⟨⟨a⟩, rfl⟩ := nerveEquiv.symm.surjective v
    obtain ⟨⟨i⟩⟩ | _ := a
    · exact hfactor i
    exact hprod n _ _
      (fun i : Fin n => nerve.homEquiv ((productLeg F ⟨i⟩).map (animatedAlgebras.piZero k)))
      (animatedAlgebras.bijective_piZero_productLeg hF) fun i => hfactor ⟨i⟩
  · refine isLocalAlong_of_mono _ (algebraLocus P hP).property fun φ =>
      nonempty_hom_algebraLocus_iff.2 ?_
    refine hX.forall_vertex (P := fun C => P (piZeroObj C))
      (fun e h => (nonempty_hom_piZero e).elim fun g => hP g h) (fun h => ?_) fun a => ?_
    · obtain ⟨e₀, e₁⟩ := InfinityCat.obj_app_edge (animatedAlgebras.piZero k) f
      exact (congrArg P e₀).mp (hflat
        ((animatedAlgebras.piZeroChain f.edge).map (homOfLE (Fin.zero_le (1 : Fin 2))))
        hff.2 ((congrArg P e₁).mpr h))
    · exact (congrArg (fun t => P (piZeroObj (X.app (op ⦋0⦌) t))) (ComposableArrows.ext₀ rfl)).mp
        (nonempty_hom_algebraLocus_iff.1 ⟨φ⟩ (nerveEquiv.symm (AsSmall.up.obj a)))

end Stack

variable (k) in
/-- The constant simplicial algebras. -/
abbrev constAlgebras : CommAlgCat.{u} k ⥤ SimplicialObject (CommAlgCat.{u} k) :=
  Functor.const SimplexCategoryᵒᵖ

/-- The animated algebra of a constant simplicial algebra has the algebra as its components. -/
theorem nonempty_hom_piZero_const (R : CommAlgCat.{u} k) :
    Nonempty (R ⟶ piZeroObj ((animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋0⦌)
        (nerveEquiv.symm ((constAlgebras k).obj R)))) ∧
      Nonempty (piZeroObj ((animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋0⦌)
        (nerveEquiv.symm ((constAlgebras k).obj R))) ⟶ R) := by
  obtain ⟨e, hinv⟩ := (areNaturallyEquivalent_ofAlgebraFunctor_const k).exists_edge
    (algebraNerveVertex R)
  obtain ⟨e', -, -⟩ := id hinv
  have hv : (nerveMap (constAlgebras k) ≫
      animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋0⦌) (algebraNerveVertex R) =
      (animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋0⦌)
        (nerveEquiv.symm ((constAlgebras k).obj R)) :=
    congrArg ((animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋0⦌))
      (ComposableArrows.ext₀ rfl)
  rw [← hv]
  exact ⟨(nonempty_hom_piZero e).elim fun g => ⟨(piZeroOfAlgebraIso R).inv ≫ g⟩,
    (nonempty_hom_piZero e').elim fun g => ⟨g ≫ (piZeroOfAlgebraIso R).hom⟩⟩

variable {P : CommAlgCat.{u} k → Prop}
  {hP : ∀ ⦃R S : CommAlgCat.{u} k⦄, (R ⟶ S) → P R → P S}

/-- A locus has a simplicial point over every algebra with its property. -/
theorem exists_simplicialPoint_algebraLocus {R : CommAlgCat.{u} k} (h : P R) :
    ∃ y : (Prestack.simplicialPointsOf (algebraLocus P hP) : SSet.{u + 1}) _⦋0⦌,
      (Prestack.simplicialPointsOf.algebra (algebraLocus P hP)).app _ y =
        nerveEquiv.symm ((constAlgebras k).obj R) := by
  obtain ⟨g⟩ := (nonempty_hom_piZero_const R).1
  exact ⟨⟨(⟨_, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 (hP g h)⟩, _), rfl⟩, rfl⟩

section Components

variable (B : SimplicialObject (CommAlgCat.{u} k))

/-- The vertices homotopic to zero, an ideal. -/
def homotopicToZero : Ideal (B.obj (op ⦋0⦌)) where
  carrier := {x | ∃ h : B.obj (op ⦋1⦌), (B.map (SimplexCategory.δ 1).op).hom h = x ∧
    (B.map (SimplexCategory.δ 0).op).hom h = 0}
  add_mem' := by
    rintro x y ⟨h, h₁, h₀⟩ ⟨h', h₁', h₀'⟩
    exact ⟨h + h', by rw [map_add, h₁, h₁'], by rw [map_add, h₀, h₀', add_zero]⟩
  zero_mem' := ⟨0, map_zero _, map_zero _⟩
  smul_mem' := by
    rintro r x ⟨h, h₁, h₀⟩
    refine ⟨(B.map (SimplexCategory.σ 0).op).hom r * h, ?_, by rw [map_mul, h₀, mul_zero]⟩
    have hσ : (B.map (SimplexCategory.δ 1).op).hom ((B.map (SimplexCategory.σ 0).op).hom r) = r :=
      (ConcreteCategory.congr_hom (B.map_comp (SimplexCategory.σ 0).op
        (SimplexCategory.δ 1).op) r).symm.trans (by
          rw [← op_comp, Subsingleton.elim (SimplexCategory.δ 1 ≫ SimplexCategory.σ 0) (𝟙 ⦋0⦌)]
          exact ConcreteCategory.congr_hom (B.map_id _) r)
    rw [map_mul, h₁, hσ, smul_eq_mul]

/-- The vertices of a simplex are homotopic. -/
theorem vertex_sub_mem (q : SimplexCategoryᵒᵖ) (i j : Fin (q.unop.len + 1)) (x : B.obj q) :
    (B.map (SimplexCategory.const ⦋0⦌ q.unop i).op).hom x -
      (B.map (SimplexCategory.const ⦋0⦌ q.unop j).op).hom x ∈ homotopicToZero B := by
  wlog hij : i ≤ j generalizing i j
  · exact neg_sub ((B.map (SimplexCategory.const ⦋0⦌ q.unop j).op).hom x)
      ((B.map (SimplexCategory.const ⦋0⦌ q.unop i).op).hom x) ▸
        Ideal.neg_mem_iff _ |>.2 (this j i (le_of_not_ge hij))
  have key : ∀ (v : ⦋0⦌ ⟶ ⦋1⦌) (w : ⦋0⦌ ⟶ q.unop) (f : ⦋1⦌ ⟶ q.unop), v ≫ f = w →
      (B.map v.op).hom ((B.map f.op).hom x) = (B.map w.op).hom x := fun v w f h => by
    rw [← h, op_comp, B.map_comp]; rfl
  refine ⟨(B.map (SimplexCategory.mkOfLe i j hij).op).hom x -
    (B.map (SimplexCategory.σ 0).op).hom ((B.map (SimplexCategory.const ⦋0⦌ q.unop j).op).hom x),
    ?_, ?_⟩
  · rw [map_sub]
    refine congrArg₂ (· - ·) (key _ _ _ ?_) ?_
    · ext a
      fin_cases a
      rfl
    · exact (ConcreteCategory.congr_hom (B.map_comp (SimplexCategory.σ 0).op
        (SimplexCategory.δ 1).op) _).symm.trans (by
          rw [← op_comp, Subsingleton.elim (SimplexCategory.δ 1 ≫ SimplexCategory.σ 0) (𝟙 ⦋0⦌)]
          exact ConcreteCategory.congr_hom (B.map_id _) _)
  · rw [map_sub, sub_eq_zero]
    refine (key _ (SimplexCategory.const ⦋0⦌ q.unop j) _ ?_).trans ?_
    · ext a
      fin_cases a
      rfl
    · exact ((ConcreteCategory.congr_hom (B.map_comp (SimplexCategory.σ 0).op
        (SimplexCategory.δ 0).op) _).symm.trans (by
          rw [← op_comp, Subsingleton.elim (SimplexCategory.δ 0 ≫ SimplexCategory.σ 0) (𝟙 ⦋0⦌)]
          exact ConcreteCategory.congr_hom (B.map_id _) _)).symm

/-- The map of a simplicial algebra to the constant one on its vertices up to homotopy. -/
def toComponents : B ⟶ (Functor.const SimplexCategoryᵒᵖ).obj
    (CommAlgCat.of k (B.obj (op ⦋0⦌) ⧸ homotopicToZero B)) where
  app q := CommAlgCat.ofHom ((Ideal.Quotient.mkₐ k (homotopicToZero B)).comp
    (B.map (SimplexCategory.const ⦋0⦌ q.unop 0).op).hom)
  naturality q q' f := CommAlgCat.hom_ext (AlgHom.ext fun x => by
    refine (congrArg (Ideal.Quotient.mk (homotopicToZero B))
      (ConcreteCategory.congr_hom (B.map_comp f
        (SimplexCategory.const ⦋0⦌ q'.unop 0).op) x).symm).trans ?_
    refine Ideal.Quotient.eq.2 ?_
    convert vertex_sub_mem B q (f.unop.toOrderHom 0) 0 x using 3 <;> rfl)

/-- **Over the algebra of a simplicial point of a locus the vertices up to homotopy have the
property.** -/
theorem algebraLocus_components
    (y : (Prestack.simplicialPointsOf (algebraLocus P hP) : SSet.{u + 1}) _⦋0⦌)
    (hy : (Prestack.simplicialPointsOf.algebra (algebraLocus P hP)).app _ y = nerveEquiv.symm B) :
    P (CommAlgCat.of k (B.obj (op ⦋0⦌) ⧸ homotopicToZero B)) := by
  obtain ⟨⟨⟨A, hA⟩, b⟩, hAb⟩ := y
  obtain rfl : b = nerveEquiv.symm B := hy
  obtain rfl : A = (animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋0⦌)
      (nerveEquiv.symm B) := hAb
  obtain ⟨g⟩ := nonempty_hom_piZero ((nerve.edgeMk (toComponents B)).map
    (animatedAlgebras.ofSimplicialAlgebraFunctor k))
  obtain ⟨g'⟩ := (nonempty_hom_piZero_const
    (CommAlgCat.of k (B.obj (op ⦋0⦌) ⧸ homotopicToZero B))).2
  exact hP (g ≫ g') ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 hA)

end Components

end DerivedGeometry.FurtherTheory

end
