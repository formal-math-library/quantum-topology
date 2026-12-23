import Canon.Lemmas.AlgebraicTopology.KanRealization.Maps
import Canon.Lemmas.HigherCat.PartContraction
import Canon.Lemmas.HigherCat.PartitionPoint
import Mathlib.Topology.Homotopy.Contractible

/-!
# The nerve theorem for good covers

Let `O` be an open cover of a paracompact normal space `U` whose finite nonempty intersections
are contractible, indexed by a linear order, and let `C` be a small category with a nonempty
subset `R c` of `U` for every object, inside some member of the cover, such that for every finite
nonempty intersection `W` the objects with `R c ⊆ W` have an initial one among them. If `U` is
contractible, the nerve of `C` is weakly contractible.

Three bisimplicial sets of pairs compare the spaces. Chains of `C` paired with simplices of the
nerve `K` of the cover show that the nerve of `C` is weakly equivalent to `K`. Singular
simplices of the intersections form pairs `D` weakly equivalent to `K`, and the map of a
partition of unity makes the composite of `D ⟶ K` with the unit of `|K|` homotopic to a map
through the singular simplices of `U`, which contract to a point.

## Main results

* `CoverNerve.isWeakEquivalence_toUnit_nerve`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

namespace CoverNerve

variable {U : Type u} {I : Type u} [LinearOrder I] (O : I → Set U)

/-- The nerve of the cover. -/
abbrev complex : SSet.{u} := (part O Set.univ : SSet.{u})

/-- A simplex of the nerve of the cover has a common point. -/
theorem inter_nonempty {k : SimplexCategoryᵒᵖ} (s : (complex O).obj k) :
    (inter O s.1).Nonempty := by
  obtain ⟨x, -, hx⟩ := s.2
  exact ⟨x, hx⟩

/-- The parts of the common points of a simplex contract to a point. -/
theorem contractsToPoint_part_inter {k : SimplexCategoryᵒᵖ} (s : (complex O).obj k) :
    ContractsToPoint (part O (inter O s.1) : SSet.{u}) := by
  let v : I := (s.1 : ComposableArrows I k.unop.len).obj 0
  obtain ⟨x, hx⟩ := inter_nonempty O s
  refine contractsToPoint_of_addVertex _ v (fun l => ⟨x, hx, fun _ => hx 0⟩) ?_
  rintro l l' t t' ⟨y, hy, hy'⟩ h
  refine ⟨y, hy, fun j => ?_⟩
  rcases h j with e | ⟨i, e⟩
  · rw [e]
    exact hy 0
  · rw [e]
    exact hy' i

section Category

variable {C : Type u} [SmallCategory C] (R : C → Set U)

/-- A chain and a simplex of the cover are related when the sets of the objects of the chain lie
in the common points of the simplex. -/
def covers (a l : SimplexCategoryᵒᵖ) (c : (nerve C).obj a) (s : (complex O).obj l) : Prop :=
  ∀ j, R ((c : ComposableArrows C a.unop.len).obj j) ⊆ inter O s.1

/-- The relation is kept by the operators on the chains. -/
theorem covers_map_left {a a' l : SimplexCategoryᵒᵖ} (θ : a ⟶ a') (c : (nerve C).obj a)
    (s : (complex O).obj l) (h : covers O R a l c s) : covers O R a' l ((nerve C).map θ c) s :=
  fun j => h (θ.unop.toOrderHom j)

/-- The relation is kept by the operators on the simplices of the cover. -/
theorem covers_map_right {a l l' : SimplexCategoryᵒᵖ} (η : l ⟶ l') (c : (nerve C).obj a)
    (s : (complex O).obj l) (h : covers O R a l c s) :
    covers O R a l' c ((complex O).map η s) :=
  fun j => (h j).trans (inter_subset_inter_map O η s.1)

/-- The nerve of the category is weakly contractible when the nerve of the cover is. -/
theorem isWeakEquivalence_toUnit_nerve_of_complex
    (hne : ∀ c, (R c).Nonempty)
    (hle : ∀ (a : SimplexCategoryᵒᵖ) (c : (nerve C).obj a),
      ∃ i, ∀ j, R ((c : ComposableArrows C a.unop.len).obj j) ⊆ O i)
    (hcore : ∀ (l : SimplexCategoryᵒᵖ) (s : (complex O).obj l), ∃ z : C, R z ⊆ inter O s.1 ∧
      ∀ c, R c ⊆ inter O s.1 → ∃ f : z ⟶ c, ∀ g : z ⟶ c, g = f)
    (hK : IsWeakEquivalence (toUnit (complex O))) :
    IsWeakEquivalence (toUnit (nerve C)) := by
  let P := simplexPairs (covers O R) (covers_map_left O R) (covers_map_right O R)
  have hfst : IsWeakEquivalence (P.ι ≫ fst _ _) := by
    refine isWeakEquivalence_simplexPairs_fst _ _ _ fun a c => ?_
    let F := relatedPart (covers O R) (covers_map_right O R) c
    let L : (nerve I).Subcomplex :=
      { obj := fun l => {t | ∀ j, R ((c : ComposableArrows C a.unop.len).obj j) ⊆ inter O t}
        map := fun η t ht j => (ht j).trans (inter_subset_inter_map O η t) }
    obtain ⟨i, hi⟩ := hle a c
    have hL : ContractsToPoint (L : SSet.{u}) := by
      refine contractsToPoint_of_addVertex L i (fun l j x hx _ => hi j hx) ?_
      intro l l' t t' ht h j x hx j'
      rcases h j' with e | ⟨i', e⟩
      · rw [e]
        exact hi j hx
      · rw [e]
        exact ht j hx i'
    refine hL.of_retract (Subfunctor.lift (F.ι ≫ (part O Set.univ).ι) ?_)
      (Subfunctor.lift (Subfunctor.lift L.ι ?_) ?_) ?_
    · rintro l _ ⟨⟨t, ht⟩, rfl⟩
      exact ht
    · rintro l _ ⟨⟨t, ht⟩, rfl⟩
      obtain ⟨x, hx⟩ := hne ((c : ComposableArrows C a.unop.len).obj 0)
      exact ⟨x, Set.mem_univ x, ht 0 hx⟩
    · rintro l _ ⟨⟨t, ht⟩, rfl⟩
      exact ht
    · rfl
  have hsnd : IsWeakEquivalence (P.ι ≫ snd _ _) := by
    refine isWeakEquivalence_simplexPairs_snd _ _ _ fun l s => ?_
    obtain ⟨z, hz, hu⟩ := hcore l s
    refine (contractsToPoint_nervePart (fun c => R c ⊆ inter O s.1) hz hu).of_retract
      (Subfunctor.lift (Subfunctor.ι _) ?_) (Subfunctor.lift (Subfunctor.ι _) ?_) ?_
    · rintro a _ ⟨⟨c, hc⟩, rfl⟩
      exact hc
    · rintro a _ ⟨⟨c, hc⟩, rfl⟩
      exact hc
    · rfl
  have hP : IsWeakEquivalence (toUnit (P : SSet.{u})) := by
    rw [← toUnit_unique ((P.ι ≫ snd _ _) ≫ toUnit _) (toUnit (P : SSet.{u}))]
    exact hsnd.comp hK
  refine hfst.of_comp_left ?_
  rw [toUnit_unique ((P.ι ≫ fst _ _) ≫ toUnit _) (toUnit (P : SSet.{u}))]
  exact hP

end Category

section Space

/-- The singular simplices of the realisation that come from the part of the common points of a
simplex. -/
def nearby (a l : SimplexCategoryᵒᵖ) (s : (complex O).obj a)
    (τ : (TopCat.toSSet.obj (SSet.toTop.obj (complex O))).obj l) : Prop :=
  τ ∈ (SSet.Subcomplex.range (TopCat.toSSet.map (SSet.toTop.map
    (SSet.Subcomplex.homOfLE (part_mono O (Set.subset_univ (inter O s.1))))))).obj l

/-- The relation is kept by the operators on the simplices of the cover. -/
theorem nearby_map_left {a a' l : SimplexCategoryᵒᵖ} (θ : a ⟶ a') (s : (complex O).obj a)
    (τ : (TopCat.toSSet.obj (SSet.toTop.obj (complex O))).obj l) (h : nearby O a l s τ) :
    nearby O a' l ((complex O).map θ s) τ := by
  obtain ⟨x, rfl⟩ := h
  refine ⟨(TopCat.toSSet.map (SSet.toTop.map (SSet.Subcomplex.homOfLE
    (part_mono O (inter_subset_inter_map O θ s.1))))).app l x, ?_⟩
  have e := congrArg (fun f => (TopCat.toSSet.map (SSet.toTop.map f)).app l x)
    (SSet.Subcomplex.homOfLE_comp (part_mono O (inter_subset_inter_map O θ s.1))
      (part_mono O (Set.subset_univ (inter O ((nerve I).map θ s.1)))))
  simp only [Functor.map_comp] at e
  exact e

/-- The relation is kept by the operators on the singular simplices. -/
theorem nearby_map_right {a l l' : SimplexCategoryᵒᵖ} (η : l ⟶ l') (s : (complex O).obj a)
    (τ : (TopCat.toSSet.obj (SSet.toTop.obj (complex O))).obj l) (h : nearby O a l s τ) :
    nearby O a l' s ((TopCat.toSSet.obj (SSet.toTop.obj (complex O))).map η τ) :=
  Subfunctor.map _ η h

/-- The pairs of a simplex of the cover and a simplex near it in the realisation. -/
abbrev nearbyPairs :=
  simplexPairs (nearby O) (nearby_map_left O) (nearby_map_right O)

/-- The pairs with the simplices of the realisation near them are the cover, up to weak
equivalence. -/
theorem isWeakEquivalence_nearbyPairs_fst :
    IsWeakEquivalence ((nearbyPairs O).ι ≫ fst _ _) := by
  refine isWeakEquivalence_simplexPairs_fst _ _ _ fun a s => ?_
  let f := TopCat.toSSet.map (SSet.toTop.map
    (SSet.Subcomplex.homOfLE (part_mono O (Set.subset_univ (inter O s.1)))))
  have : Mono f := by
    rw [NatTrans.mono_iff_mono_app]
    intro l
    refine (mono_iff_injective _).2 fun x y hxy => ?_
    refine (TopCat.toSSetObjEquiv _ l).injective (ContinuousMap.ext fun z =>
      SSet.toTop_map_injective
        (SSet.Subcomplex.homOfLE (part_mono O (Set.subset_univ (inter O s.1)))) ?_)
    exact congrArg (fun w => TopCat.toSSetObjEquiv _ l w z) hxy
  let F := relatedPart (nearby O) (nearby_map_right O) s
  have e : F = SSet.Subcomplex.range f := rfl
  refine (contractsToPoint_toSSet_toTop (contractsToPoint_part_inter O s)).of_retract
    ((SSet.Subcomplex.homOfLE e.le) ≫ inv (SSet.Subcomplex.toRange f))
    (SSet.Subcomplex.toRange f ≫ SSet.Subcomplex.homOfLE e.ge) ?_
  simp only [Category.assoc, IsIso.inv_hom_id_assoc, SSet.Subcomplex.homOfLE_comp]
  rfl

omit [LinearOrder I] in
/-- The unit of realisation and singular complex is natural on simplices. -/
theorem toSSet_toTop_map_unit {X Y : SSet.{u}} (φ : X ⟶ Y) {k : SimplexCategoryᵒᵖ} (x : X.obj k) :
    (TopCat.toSSet.map (SSet.toTop.map φ)).app k ((sSetTopAdj.unit.app X).app k x) =
      (sSetTopAdj.unit.app Y).app k (φ.app k x) := by
  have e : φ ≫ sSetTopAdj.unit.app Y =
      sSetTopAdj.unit.app X ≫ TopCat.toSSet.map (SSet.toTop.map φ) := sSetTopAdj.unit.naturality φ
  exact (congrArg
    (fun m : X ⟶ TopCat.toSSet.obj (SSet.toTop.obj Y) => m.app k x) e).symm

/-- A simplex of the cover with its image in the realisation is a pair of a simplex and one near
it. -/
theorem unit_mem_nearbyPairs {k : SimplexCategoryᵒᵖ} (s : (complex O).obj k) :
    nearby O k k s ((sSetTopAdj.unit.app (complex O)).app k s) := by
  obtain ⟨x, hx⟩ := inter_nonempty O s
  let s' : (part O (inter O s.1) : SSet.{u}).obj k := ⟨s.1, x, hx, hx⟩
  exact ⟨(sSetTopAdj.unit.app (part O (inter O s.1) : SSet.{u})).app k s',
    toSSet_toTop_map_unit
      (SSet.Subcomplex.homOfLE (part_mono O (Set.subset_univ (inter O s.1)))) s'⟩

variable [TopologicalSpace U]

/-- A simplex of the cover and a singular simplex of the space are related when the second lies
in the common points of the first. -/
def lands (a l : SimplexCategoryᵒᵖ) (s : (complex O).obj a)
    (σ : (TopCat.toSSet.obj (TopCat.of U)).obj l) : Prop :=
  ∀ p, TopCat.toSSetObjEquiv (TopCat.of U) l σ p ∈ inter O s.1

/-- The relation is kept by the operators on the simplices of the cover. -/
theorem lands_map_left {a a' l : SimplexCategoryᵒᵖ} (θ : a ⟶ a') (s : (complex O).obj a)
    (σ : (TopCat.toSSet.obj (TopCat.of U)).obj l) (h : lands O a l s σ) :
    lands O a' l ((complex O).map θ s) σ :=
  fun p => inter_subset_inter_map O θ s.1 (h p)

/-- The relation is kept by the operators on the singular simplices. -/
theorem lands_map_right {a l l' : SimplexCategoryᵒᵖ} (η : l ⟶ l') (s : (complex O).obj a)
    (σ : (TopCat.toSSet.obj (TopCat.of U)).obj l) (h : lands O a l s σ) :
    lands O a l' s ((TopCat.toSSet.obj (TopCat.of U)).map η σ) :=
  fun p => h (_root_.stdSimplex.map η.unop p)

/-- The singular simplicial set of a contractible space contracts to a point. -/
theorem contractsToPoint_toSSet_of_contractibleSpace (X : TopCat.{u}) [ContractibleSpace X] :
    ContractsToPoint (TopCat.toSSet.obj X) := by
  obtain ⟨x₀, hx₀⟩ := id_nullhomotopic X
  exact contractsToPoint_toSSet (P := TopCat.of PUnit.{u + 1}) PUnit.unit
    ⟨fun _ => PUnit.unit, continuous_const⟩ ⟨fun _ => x₀, continuous_const⟩ hx₀.symm

/-- The singular simplices in the intersections, with the simplices of the cover. -/
abbrev landsPairs :=
  simplexPairs (lands O) (lands_map_left O) (lands_map_right O)

/-- The pairs with the singular simplices in the intersections are the cover, up to weak
equivalence. -/
theorem isWeakEquivalence_landsPairs_fst
    (hcontr : ∀ (l : SimplexCategoryᵒᵖ) (s : (complex O).obj l),
      ContractibleSpace (inter O s.1)) :
    IsWeakEquivalence ((landsPairs O).ι ≫ fst _ _) := by
  refine isWeakEquivalence_simplexPairs_fst _ _ _ fun a s => ?_
  have := hcontr a s
  refine (contractsToPoint_toSSet_of_contractibleSpace (TopCat.of (inter O s.1))).of_retract
    { app := fun l => ↾fun σ => (TopCat.toSSetObjEquiv (TopCat.of (inter O s.1)) l).symm
        ⟨fun z => ⟨TopCat.toSSetObjEquiv (TopCat.of U) l σ.1 z, σ.2 z⟩,
          (TopCat.toSSetObjEquiv (TopCat.of U) l σ.1).continuous.subtype_mk _⟩
      naturality := fun _ _ _ => rfl }
    (Subfunctor.lift (TopCat.toSSet.map
      (TopCat.ofHom (X := inter O s.1) ⟨Subtype.val, continuous_subtype_val⟩)) ?_) ?_
  · rintro l _ ⟨σ, rfl⟩ z
    exact (TopCat.toSSetObjEquiv (TopCat.of (inter O s.1)) l σ z).2
  · rfl

section Partition

variable (ρ : PartitionOfUnity I U) (hρ : ρ.IsSubordinate O)

/-- The map of a partition of unity to the realisation of the nerve of the cover. -/
def coverMap : TopCat.of U ⟶ SSet.toTop.obj (complex O) :=
  TopCat.ofHom ((partitionMap O ρ hρ Set.univ).comp
    ⟨fun x => ⟨x, trivial⟩, continuous_id.subtype_mk _⟩)

/-- A singular simplex in an intersection goes near its simplex. -/
theorem coverMap_mem_nearby {k : SimplexCategoryᵒᵖ} (s : (complex O).obj k)
    (σ : (TopCat.toSSet.obj (TopCat.of U)).obj k) (hσ : lands O k k s σ) :
    nearby O k k s ((TopCat.toSSet.map (coverMap O ρ hρ)).app k σ) := by
  refine ⟨(TopCat.toSSetObjEquiv _ k).symm ((partitionMap O ρ hρ (inter O s.1)).comp
    ⟨fun z => ⟨TopCat.toSSetObjEquiv (TopCat.of U) k σ z, hσ z⟩,
      (TopCat.toSSetObjEquiv (TopCat.of U) k σ).continuous.subtype_mk _⟩), ?_⟩
  refine (TopCat.toSSetObjEquiv _ k).injective (ContinuousMap.ext fun z => ?_)
  exact toTop_map_partitionMap O ρ hρ (Set.subset_univ (inter O s.1))
    ⟨TopCat.toSSetObjEquiv (TopCat.of U) k σ z, hσ z⟩

end Partition

/-- The nerve of the cover is weakly contractible. -/
theorem isWeakEquivalence_toUnit_complex [NormalSpace U] [ParacompactSpace U] [ContractibleSpace U]
    (hO : ∀ i, IsOpen (O i)) (hcov : ∀ x, ∃ i, x ∈ O i)
    (hcontr : ∀ (l : SimplexCategoryᵒᵖ) (s : (complex O).obj l),
      ContractibleSpace (inter O s.1)) :
    IsWeakEquivalence (toUnit (complex O)) := by
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ O hO
    fun x _ => Set.mem_iUnion.2 (hcov x)
  let p : (landsPairs O : SSet.{u}) ⟶ complex O := (landsPairs O).ι ≫ fst _ _
  let q : (landsPairs O : SSet.{u}) ⟶ TopCat.toSSet.obj (TopCat.of U) :=
    (landsPairs O).ι ≫ snd _ _
  let p' : (nearbyPairs O : SSet.{u}) ⟶ complex O := (nearbyPairs O).ι ≫ fst _ _
  let ev : (nearbyPairs O : SSet.{u}) ⟶ TopCat.toSSet.obj (SSet.toTop.obj (complex O)) :=
    (nearbyPairs O).ι ≫ snd _ _
  let unit : complex O ⟶ TopCat.toSSet.obj (SSet.toTop.obj (complex O)) :=
    sSetTopAdj.unit.app (complex O)
  let a : complex O ⟶ (nearbyPairs O : SSet.{u}) := Subfunctor.lift (lift (𝟙 _) unit) (by
    rintro k _ ⟨s, rfl⟩
    exact unit_mem_nearbyPairs O s)
  let b : (landsPairs O : SSet.{u}) ⟶ (nearbyPairs O : SSet.{u}) :=
    Subfunctor.lift ((landsPairs O).ι ≫ (complex O) ◁ TopCat.toSSet.map (coverMap O ρ hρ)) (by
      rintro k _ ⟨z, rfl⟩
      exact coverMap_mem_nearby O ρ hρ z.1.1 z.1.2 z.2)
  have hp : IsWeakEquivalence p := isWeakEquivalence_landsPairs_fst O hcontr
  have hp' : IsWeakEquivalence p' := isWeakEquivalence_nearbyPairs_fst O
  have hap : a ≫ p' = 𝟙 _ := rfl
  have hae : a ≫ ev = unit := rfl
  have e₁ : b ≫ ev = q ≫ TopCat.toSSet.map (coverMap O ρ hρ) := rfl
  have e₂ : b ≫ p' = p := rfl
  have ha : IsWeakEquivalence a := hp'.of_comp_right (by rw [hap]; exact isWeakEquivalence_id _)
  have hev : HomotopyClass.mk ev = HomotopyClass.mk (p' ≫ unit) := by
    refine (ha _).1 ?_
    rw [HomotopyClass.precomp_mk, HomotopyClass.precomp_mk, reassoc_of% hap, hae]
  have hclass : HomotopyClass.mk (p ≫ unit) =
      HomotopyClass.mk (q ≫ TopCat.toSSet.map (coverMap O ρ hρ)) := by
    rw [← e₁, HomotopyClass.mk_comp_congr_right b hev, reassoc_of% e₂]
  have hu : IsWeakEquivalence (p ≫ unit) :=
    hp.comp (CobordismProgram.Realization.isWeakEquivalence_sSetTopAdj_unit _)
  obtain ⟨x₀⟩ : Nonempty U := inferInstance
  obtain ⟨i, hi⟩ := hcov x₀
  let d : 𝟙_ SSet.{u} ⟶ (landsPairs O : SSet.{u}) :=
    { app := fun k => ↾fun _ =>
        ⟨(⟨(Functor.const _).obj i, x₀, trivial, fun _ => hi⟩,
          (TopCat.toSSetObjEquiv (TopCat.of U) k).symm (ContinuousMap.const _ x₀)),
          fun z => fun _ => hi⟩
      naturality := fun k k' θ => by
        ext x
        rfl }
  have hD : IsWeakEquivalence (toUnit (landsPairs O : SSet.{u})) :=
    isWeakEquivalence_toUnit_of_factor hu d q _
      (contractsToPoint_toSSet_of_contractibleSpace (TopCat.of U)) hclass
  refine hp.of_comp_left ?_
  rw [toUnit_unique (p ≫ toUnit _) (toUnit (landsPairs O : SSet.{u}))]
  exact hD

end Space

/-- **The nerve theorem for good covers.** -/
theorem isWeakEquivalence_toUnit_nerve [TopologicalSpace U] [NormalSpace U] [ParacompactSpace U]
    [ContractibleSpace U]
    (hO : ∀ i, IsOpen (O i)) (hcov : ∀ x, ∃ i, x ∈ O i)
    (hcontr : ∀ (l : SimplexCategoryᵒᵖ) (s : (complex O).obj l),
      ContractibleSpace (inter O s.1))
    {C : Type u} [SmallCategory C] (R : C → Set U) (hne : ∀ c, (R c).Nonempty)
    (hle : ∀ (a : SimplexCategoryᵒᵖ) (c : (nerve C).obj a),
      ∃ i, ∀ j, R ((c : ComposableArrows C a.unop.len).obj j) ⊆ O i)
    (hcore : ∀ (l : SimplexCategoryᵒᵖ) (s : (complex O).obj l), ∃ z : C, R z ⊆ inter O s.1 ∧
      ∀ c, R c ⊆ inter O s.1 → ∃ f : z ⟶ c, ∀ g : z ⟶ c, g = f) :
    IsWeakEquivalence (toUnit (nerve C)) :=
  isWeakEquivalence_toUnit_nerve_of_complex O R hne hle hcore
    (isWeakEquivalence_toUnit_complex O hO hcov hcontr)

end CoverNerve
