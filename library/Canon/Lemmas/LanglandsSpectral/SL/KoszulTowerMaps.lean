import Canon.Lemmas.DerivedGeometry.ReducedPoints.ClassComponents
import Canon.Lemmas.DerivedGeometry.ReducedPoints.StageSemifree
import Canon.Lemmas.DerivedGeometry.AnimatedDG.JointResolution

/-!
# Maps out of the Koszul algebras of the powers of one cycle

Let `f` be a cycle of degree zero of a semifree algebra `R`.  Its Koszul algebras `R[eₙ]`,
`d eₙ = fⁿ`, form a tower of semifree algebras under `R`.  The maps out of `R` into `S` at which
`f` is nilpotent in homology form a union of components, every map out of a stage restricts to
one, and the colimit over the stages maps to it by a trivial fibration.

## Main definitions and results

* `LanglandsSpectral.nilpotentMaps R S f`: the components.
* `LanglandsSpectral.koszulCone R f`: the tower under `R`, in semifree algebras.
* `LanglandsSpectral.rlp_monomorphisms_koszulMaps`: the trivial fibration.
-/

universe u

open CategoryTheory Limits Opposite Simplicial SimplicialCategory HomotopicalAlgebra
  DerivedGeometry CommDGAlgCat

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] [Algebra ℚ k]

omit [Algebra ℚ k] in
/-- The maps out of `R` at which the cycle `f` is nilpotent in homology. -/
def nilpotentMaps (R S : CommDGAlgCat.{u} k) (f : zeroCycles R) :
    (mapsUnderForms R S : SSet.{u}).Subcomplex where
  obj d := {φ | ∀ θ : d ⟶ op ⦋0⦌, IsNilpotent (ReducedPoints.mapsClass φ θ f)}
  map g φ hφ θ := by
    rw [ReducedPoints.mapsClass_map]
    exact hφ (g ≫ θ)

/-- They form a union of components. -/
theorem isComponentwise_nilpotentMaps (R S : CommDGAlgCat.{u} k) (f : zeroCycles R) :
    (nilpotentMaps R S f).IsComponentwise := fun d φ θ h θ' => by
  have h' := h (𝟙 _)
  rw [ReducedPoints.mapsClass_map, Category.comp_id] at h'
  rwa [ReducedPoints.mapsClass_eq φ θ' θ]

omit [Algebra ℚ k] in
/-- Composition of mapping spaces of semifree algebras with a map is composition of maps. -/
theorem sPrecomp_homOfMap_eq_mapsPrecomp {X Y : (semifreeAlgebras k).Obj} (g : X.1 ⟶ Y.1)
    (Z : (semifreeAlgebras k).Obj) :
    CoherentNerve.sPrecomp (homOfMap g) Z = mapsPrecomp Z.1 g := by
  ext d φ
  exact ((mapsUnderFormsEquiv X.1 Z.1 d).symm_apply_apply _).symm.trans
    (congrArg (mapsUnderFormsEquiv X.1 Z.1 d).symm (mapsUnderFormsEquiv_sPrecomp g d φ))

variable (R : (semifreeAlgebras k).Obj) (f : zeroCycles R.1)

/-- The Koszul algebra of the power `fⁿ`, in semifree algebras. -/
def koszulObj (n : ℕᵒᵖ) : (semifreeAlgebras k).Obj :=
  ⟨(koszulStage [f]).tower.obj n, isSemifree_koszulStage [f] R.2 n⟩

/-- The tower of the Koszul algebras of the powers of `f`, in semifree algebras. -/
def koszulTower : ℕᵒᵖ ⥤ (semifreeAlgebras k).Obj where
  obj := koszulObj R f
  map {n m} g :=
    homOfMap (X := koszulObj R f n) (Y := koszulObj R f m) ((koszulStage [f]).tower.map g)
  map_id n :=
    (congrArg (fun g : (koszulObj R f n).1 ⟶ (koszulObj R f n).1 => homOfMap g)
      ((koszulStage [f]).tower.map_id n)).trans homOfMap_id
  map_comp {n m l} g h :=
    (congrArg (fun g : (koszulObj R f n).1 ⟶ (koszulObj R f l).1 => homOfMap g)
      ((koszulStage [f]).tower.map_comp g h)).trans
      (homOfMap_comp (X := koszulObj R f n) (Y := koszulObj R f m) (Z := koszulObj R f l) _ _)

/-- The map of `R` to a stage. -/
def koszulBase (n : ℕᵒᵖ) : R.1 ⟶ (koszulObj R f n).1 :=
  (koszulStage [f]).base.app n

/-- The tower of the Koszul algebras of the powers of `f` with `R` in front. -/
def koszulCone : WithInitial ℕᵒᵖ ⥤ (semifreeAlgebras k).Obj :=
  WithInitial.lift (koszulTower R f) (fun n => homOfMap (koszulBase R f n)) fun n m g => by
    refine (homOfMap_comp (X := R) (Y := koszulObj R f n) (Z := koszulObj R f m) _ _).symm.trans
      (congrArg (fun h : R.1 ⟶ (koszulObj R f m).1 => homOfMap h) ?_)
    exact ((koszulStage [f]).base.naturality g).symm.trans (Category.id_comp _)

variable (S : CommDGAlgCat.{u} k)

/-- A map out of a stage makes the cycle nilpotent in homology. -/
theorem mem_nilpotentMaps_base (n : ℕ) {d : SimplexCategoryᵒᵖ}
    (φ : (mapsUnderForms ((koszulStage [f]).tower.obj (op n)) S : SSet.{u}).obj d) :
    (mapsPrecomp S ((koszulStage [f]).base.app (op n))).app d φ ∈
      (nilpotentMaps R.1 S f).obj d := fun θ => by
  let u := mapsUnderFormsEquiv _ S d φ ≫ (tensorForms S).map θ
  refine ⟨n, ?_⟩
  unfold ReducedPoints.mapsClass
  rw [mapsUnderFormsEquiv_mapsPrecomp, Category.assoc, ← map_pow]
  refine (Ideal.Quotient.eq_zero_iff_mem (I := zeroBoundaries _)).2
    ⟨u.hom.toAlgHom (oddGenerator (zeroCyclesMap ((koszulStage []).base.app (op n)) f ^ n)),
      u.hom.map_mem (oddGenerator_mem _), ?_⟩
  refine (u.hom.map_d _).symm.trans ((congrArg u.hom.toAlgHom (d_oddGenerator _)).trans ?_)
  exact congrArg (fun z => u.hom.toAlgHom ((toAdjoinOdd _).hom.toAlgHom z))
    (congrArg Subtype.val (map_pow (zeroCyclesMap ((koszulStage []).base.app (op n))) f n).symm)

/-- The maps out of the stages. -/
def koszulMaps : ℕ ⥤ SSet.{u} where
  obj n := (mapsUnderForms ((koszulStage [f]).tower.obj (op n)) S : SSet.{u})
  map g := mapsPrecomp S ((koszulStage [f]).tower.map g.op)
  map_id n := by
    rw [op_id, (koszulStage [f]).tower.map_id, mapsPrecomp_id]
  map_comp g h := by
    rw [op_comp, (koszulStage [f]).tower.map_comp, mapsPrecomp_comp]

/-- Restriction to `R`, on all stages. -/
def koszulMapsCocone : Cocone (koszulMaps R f S) where
  pt := nilpotentMaps R.1 S f
  ι :=
    { app := fun n => SSet.Subcomplex.lift (mapsPrecomp S ((koszulStage [f]).base.app (op n)))
        (by rintro d _ ⟨φ, rfl⟩; exact mem_nilpotentMaps_base R f S n φ)
      naturality := fun n m g => by
        ext d φ
        refine Subtype.ext ?_
        exact mapsPrecomp_comp_apply S _ _
          (((koszulStage [f]).base.naturality g.op).symm.trans (Category.id_comp _)) d φ }

/-- **The maps out of the stages have as colimit the components where the cycle is nilpotent**:
the colimit maps to them by a trivial fibration. -/
theorem rlp_monomorphisms_koszulMaps {c : Cocone (koszulMaps R f S)} (hc : IsColimit c) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (hc.desc (koszulMapsCocone R f S)) := by
  let T := koszulStage [f]
  let C := nilpotentMaps R.1 S f
  let e : towerMaps T.base C ≅ koszulMaps R f S := NatIso.ofComponents
    (fun n =>
      { hom := (C.preimage _).ι
        inv := SSet.Subcomplex.lift (𝟙 _)
          (fun d φ _ => mem_nilpotentMaps_base R f S n φ)
        hom_inv_id := rfl
        inv_hom_id := rfl })
    fun g => rfl
  let c' : Cocone (towerMaps T.base C) := (Cocone.precompose e.hom).obj c
  have hc' : IsColimit c' := (IsColimit.precomposeHomEquiv e c).symm hc
  have key : hc.desc (koszulMapsCocone R f S) = hc'.desc (towerMapsCocone T.base C) :=
    hc'.hom_ext fun n => by
      refine (Category.assoc _ _ _).trans ((congrArg (e.hom.app n ≫ ·) (hc.fac _ n)).trans ?_)
      exact Eq.trans rfl (hc'.fac (towerMapsCocone T.base C) n).symm
  rw [key, SSet.rlp_monomorphisms]
  refine rlp_boundary_towerMaps (fun t ht j => ?_) (fun {p j} s hs t ht hst => ?_) hc'
  · refine exists_vertex_fill_koszulStage t (fun g hg => ?_) j
    obtain rfl := List.mem_singleton.1 hg
    have h := ht (𝟙 _)
    unfold ReducedPoints.mapsClass at h
    rw [Equiv.apply_symm_apply] at h
    exact h
  · let θ : op ⦋p + 1⦌ ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ ⦋p + 1⦌ 0).op
    refine exists_fill_koszulStage s hs t hst θ fun g hg => ?_
    obtain rfl := List.mem_singleton.1 hg
    have h := ht θ
    unfold ReducedPoints.mapsClass at h
    rw [Equiv.apply_symm_apply] at h
    exact h

end LanglandsSpectral

end
