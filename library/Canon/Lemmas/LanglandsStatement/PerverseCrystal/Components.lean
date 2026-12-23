import Canon.DerivedGeometry.ClassicalDeRham
import Canon.DerivedGeometry.SupportedCoherent
import Canon.Lemmas.DerivedGeometry.EtaleLift.HomologyClass
import Canon.Lemmas.DerivedGeometry.FreeFamilySheaf
import Canon.Lemmas.DerivedGeometry.FreeSheaf

/-!
# The shifted structure crystal of some components

Let `S` be a union of components of a prestack in groupoids `X`.  The free modules on one generator
of degree `l` at the points in `S`, and zero at the other points, form a crystal on `X`: the shifted
structure crystal of `S`, extended by zero.

## Main definitions and results

* `DerivedGeometry.componentCrystal X hS l`: the crystal;
* `DerivedGeometry.tupleOf_sectionValue_componentCrystal`: its values;
* `DerivedGeometry.homologyVanishes_componentCrystal_iff`: their homology.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry

/-- Over an algebra with homology in degree zero alone, not zero, a free module has homology exactly
in the degrees of its generators. -/
theorem homologyVanishes_free_iff {k : Type u} [CommRing k] {A : CommDGAlgCat.{u} k}
    [Nontrivial A.zeroHomology] (hA : ∀ n : ℤ, n ≠ 0 → Subsingleton (A.homologyModule n))
    {ι : Type u} (deg : ι → ℤ) (n : ℤ) :
    (SemifreeModule.free A.obj deg).toDGModule.HomologyVanishes n ↔ ∀ i, deg i ≠ n := by
  refine ⟨fun h i hi => ?_, fun h => homologyVanishes_free_of_acyclic deg fun i a ha hd => ?_⟩
  · have h1 : (Finsupp.single i (1 : A.obj.carrier) : ι →₀ A.obj.carrier) ∈
        (SemifreeModule.free A.obj deg).toDGModule.cycles n := by
      refine ⟨single_mem_deg_free deg ?_, (free_d_single deg i 1).trans
        ((congrArg _ (DGAlgCat.d_unit A.obj)).trans (Finsupp.single_zero _))⟩
      rw [hi, sub_self]
      exact SetLike.one_mem_graded A.obj.deg
    obtain ⟨y, hy, hd⟩ := h h1
    change ι →₀ A.obj.carrier at y
    have hy1 : A.obj.d (y i) = 1 := (free_d_apply deg y i).symm.trans
      ((congrArg (fun z : ι →₀ A.obj.carrier => z i) hd).trans Finsupp.single_eq_same)
    have hy0 : y i ∈ A.obj.deg (n + 1 - deg i) := hy i
    rw [hi, add_sub_cancel_left] at hy0
    have : CommDGAlgCat.toZeroHomology A 1 = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 ⟨_, hy0, hy1⟩
    exact one_ne_zero ((map_one _).symm.trans this)
  · have := hA (n - deg i) (sub_ne_zero.2 (h i).symm)
    exact (CommDGAlgCat.toHomologyModule_eq_zero_iff (A := A) ⟨a, ha, hd⟩).1
      (Subsingleton.elim _ _)

/-- Where the algebra of a dg point is discrete and not zero, the sheaf `O[l]` has homology exactly
in degree `l`. -/
theorem Prestack.homologyVanishes_freeSheaf_iff {k : Type u} [CommRing k] [Algebra ℚ k]
    (Y : Prestack k) (l : ℤ) {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    [Nontrivial (algebraOf ((dgPoints.algebra Y).app _ y)).1.zeroHomology]
    (hy : ∀ n : ℤ, n ≠ 0 →
      Subsingleton ((algebraOf ((dgPoints.algebra Y).app _ y)).1.homologyModule n)) (n : ℤ) :
    (∀ a, ((tupleOf (sectionValue Y (freeSheaf Y l) y)).obj a).toDGModule.HomologyVanishes n) ↔
      n ≠ l := by
  have h : tupleOf (sectionValue Y (freeSheaf Y l) y) =
      freeSectionTuple (fun _ : PUnit.{u + 1} => l) (algebraOf ((dgPoints.algebra Y).app _ y)) :=
    congrArg tupleOf (congrArg (fun s : (dgPoints Y : SSet.{u + 1}) ⟶ moduleFamily k =>
      s.app (op ⦋0⦌) y) ((homVertexEquiv _ _).symm_apply_apply
        (dgPoints.algebra Y ≫ freeSection fun _ : PUnit.{u + 1} => l)))
  rw [h]
  exact ⟨fun h => ((homologyVanishes_free_iff hy _ n).1 (h (0 : Fin 1)) ⟨⟩).symm,
    fun h _ => (homologyVanishes_free_iff hy _ n).2 fun _ => h.symm⟩

variable {k : Type u} [CommRing k] [Algebra ℚ k] (X : ClassicalPrestack k) {S : Set X.obj}
  (hS : ∀ {a b : X.obj}, (a ⟶ b) → (a ∈ S ↔ b ∈ S)) (l : ℤ)

/-- The chain of points of `X` of a chain of points of the de Rham prestack. -/
abbrev pointChain {d : SimplexCategoryᵒᵖ} (σ : (Prestack.dgPoints X.deRham : SSet.{u + 1}).obj d) :
    ComposableArrows X.obj d.unop.len :=
  σ.1.1.1.1

/-- One generator of degree `l` if `P` holds, and none otherwise. -/
abbrev generator (P : Prop) : {_x : PUnit.{u + 1} // P} → ℤ := fun _ => l

/-- The family of modules of the crystal. -/
def componentSection : (Prestack.dgPoints X.deRham : SSet.{u + 1}) ⟶ moduleFamily k where
  app d := ↾fun σ => (freeSection (generator l ((pointChain X σ).obj 0 ∈ S))).app d
    ((Prestack.dgPoints.algebra X.deRham).app d σ)
  naturality d d' g := by
    ext σ
    have h : ((pointChain X σ).obj 0 ∈ S) =
        ((pointChain X ((Prestack.dgPoints X.deRham : SSet.{u + 1}).map g σ)).obj 0 ∈ S) :=
      propext (hS ((pointChain X σ).map (homOfLE (Fin.zero_le (g.unop.toOrderHom 0)))))
    refine (congrArg (fun P : Prop => (freeSection (generator l P)).app d'
      ((Prestack.dgPoints.algebra X.deRham).app d'
        ((Prestack.dgPoints X.deRham : SSet.{u + 1}).map g σ))) h.symm).trans ?_
    exact (congrArg ((freeSection (generator l ((pointChain X σ).obj 0 ∈ S))).app d')
      (NatTrans.naturality_apply (Prestack.dgPoints.algebra X.deRham) g σ)).trans
      (NatTrans.naturality_apply (freeSection (generator l ((pointChain X σ).obj 0 ∈ S))) g _)

theorem componentSection_mem :
    ((homVertexEquiv _ _ (componentSection X hS l), NFin.pt.{u + 1} 1) :
      ((ihom (Prestack.dgPoints X.deRham : SSet.{u + 1})).obj (moduleFamily k) ⊗
        NFin.{u + 1}) _⦋0⦌) ∈ (Prestack.QCohTensor X.deRham).obj (op ⦋0⦌) :=
  Prestack.vertex_mem_QCohTensor X.deRham _ _ rfl
    (by
      ext d σ
      exact ConcreteCategory.congr_hom (NatTrans.congr_app
        (freeSection_toNFin (generator l ((pointChain X σ).obj 0 ∈ S))) d) _)
    (fun _ => isCoCartesianEdge_freeSection _ _)

/-- **The shifted structure crystal of a union of components**, extended by zero. -/
def componentCrystal : (Prestack.QCoh X.deRham : SSet.{u + 1}) _⦋0⦌ :=
  ⟨⟨_, componentSection_mem X hS l⟩, (vertex_mem_fibre_iff _ _ _).2 rfl⟩

/-- The value of the crystal at a dg point: free on a generator of degree `l` if the point is in one
of the components, and zero otherwise. -/
theorem tupleOf_sectionValue_componentCrystal
    (y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌) :
    tupleOf (Prestack.sectionValue X.deRham (componentCrystal X hS l) y) =
      freeSectionTuple (generator l ((pointChain X y).obj 0 ∈ S))
        (algebraOf ((Prestack.dgPoints.algebra X.deRham).app _ y)) :=
  congrArg tupleOf (congrArg
    (fun s : (Prestack.dgPoints X.deRham : SSet.{u + 1}) ⟶ moduleFamily k => s.app (op ⦋0⦌) y)
    ((homVertexEquiv _ _).symm_apply_apply (componentSection X hS l)))

/-- Where the algebra is discrete and not zero, the crystal has homology exactly at the points in
the components and there exactly in degree `l`. -/
theorem homologyVanishes_componentCrystal_iff
    {y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌}
    [Nontrivial (algebraOf ((Prestack.dgPoints.algebra X.deRham).app _ y)).1.zeroHomology]
    (hy : ∀ n : ℤ, n ≠ 0 → Subsingleton
      ((algebraOf ((Prestack.dgPoints.algebra X.deRham).app _ y)).1.homologyModule n)) (n : ℤ) :
    (∀ a, ((tupleOf (Prestack.sectionValue X.deRham (componentCrystal X hS l) y)).obj
      a).toDGModule.HomologyVanishes n) ↔ ((pointChain X y).obj 0 ∈ S → l ≠ n) := by
  rw [tupleOf_sectionValue_componentCrystal]
  refine ⟨fun h hs => (homologyVanishes_free_iff hy _ n).1 (h (0 : Fin 1)) ⟨⟨⟩, hs⟩,
    fun h a => (homologyVanishes_free_iff hy _ n).2 fun i => h i.2⟩

end DerivedGeometry

end
