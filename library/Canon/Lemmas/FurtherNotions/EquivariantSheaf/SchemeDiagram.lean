/-
Smooth projective schemes are glued from the rings of functions on their charts.
-/
import Canon.Lemmas.SharedLemmasB.ProjectiveSchemes
import Canon.Lemmas.ClassicalLanglands.Coherent.Projective.ProjectiveSpaceChart
import Canon.Lemmas.FurtherTheory.EquivariantSheaf.TrivialAction
import Canon.Lemmas.FurtherNotions.EquivariantSheaf.ProjectiveMorphism
import Mathlib.AlgebraicGeometry.Cover.Directed

/-!
# Smooth projective schemes are glued from the rings of functions on their charts

The functions on the intersections of the standard charts of a closed subscheme of a projective
space form a diagram of rings, with the trivial action of the torus.  If the subscheme is smooth,
this is a smooth projective variety in the sense of
`FurtherTheory.EquivariantSheaf.IsSmoothProjective`, and the subscheme is glued from it.

## Main definitions and results

* `FurtherNotions.EquivariantSheaf.schemeDiagram`: the diagram.
* `FurtherNotions.EquivariantSheaf.exists_iso_coverScheme`: it glues to the scheme.
* `FurtherNotions.EquivariantSheaf.exists_isSmoothProjective_iff`: the schemes of smooth projective
  varieties are the smooth projective schemes.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open FurtherTheory.EquivariantSheaf

noncomputable section

namespace FurtherNotions.EquivariantSheaf

variable {Y : Scheme.{0}} {p : Y ⟶ Spec (.of ℂ)} (D : ProjectiveChartData p)

/-- The intersection of some charts. -/
def overlap (S : {s : Finset D.index // s.Nonempty}) : Y.Opens := S.1.inf D.chart

variable {S T : {s : Finset D.index // s.Nonempty}}

theorem overlap_anti (h : S ≤ T) : overlap D T ≤ overlap D S := Finset.inf_mono h

theorem overlap_le {i : D.index} (hi : i ∈ S.1) : overlap D S ≤ D.chart i := Finset.inf_le hi

/-- The functions on an intersection of charts, as an algebra. -/
instance overlapAlgebra : Algebra ℂ Γ(Y, overlap D S) := (baseHom p (overlap D S)).toAlgebra

/-- The restriction to a smaller intersection. -/
def overlapRes (h : S ≤ T) : Γ(Y, overlap D S) →ₐ[ℂ] Γ(Y, overlap D T) :=
  { (Y.presheaf.map (homOfLE (overlap_anti D h)).op).hom with
    commutes' := map_baseHom p (overlap_anti D h) }

/-- The functions on the intersections of the charts, with the trivial action of the torus. -/
def schemeDiagram : GradedRingDiagram {s : Finset D.index // s.Nonempty} where
  ring S := Γ(Y, overlap D S)
  res := overlapRes D
  res_self S f := ConcreteCategory.congr_hom (Y.presheaf.map_id (op (overlap D S))) f
  res_trans h h' f := (ConcreteCategory.congr_hom (Y.presheaf.map_comp
    (homOfLE (overlap_anti D h)).op (homOfLE (overlap_anti D h')).op) f).symm
  coaction S := trivialCoaction Γ(Y, overlap D S)
  isCoaction _ := isCoaction_trivialCoaction
  res_equivariant h := trivialCoaction_equivariant (overlapRes D h)

variable (S) in
/-- The ratio of two coordinates on an intersection of charts. -/
def ratioOn {i : D.index} (hi : i ∈ S.1) (j : D.index) : Γ(Y, overlap D S) :=
  Y.presheaf.map (homOfLE (overlap_le D hi)).op (D.ratio i j)

theorem res_ratioOn (h : S ≤ T) {i : D.index} (hi : i ∈ S.1) (j : D.index) :
    overlapRes D h (ratioOn D S hi j) = ratioOn D T (h hi) j :=
  (ConcreteCategory.congr_hom (Y.presheaf.map_comp (homOfLE (overlap_le D hi)).op
    (homOfLE (overlap_anti D h)).op) (D.ratio i j)).symm

theorem ratioOn_self {i : D.index} (hi : i ∈ S.1) : ratioOn D S hi i = 1 := by
  rw [ratioOn, D.ratio_self, map_one]

theorem ratioOn_mul {i j : D.index} (hi : i ∈ S.1) (hj : j ∈ S.1) (k : D.index) :
    ratioOn D S hi j * ratioOn D S hj k = ratioOn D S hi k := by
  have h := congrArg (Y.presheaf.map (homOfLE (le_inf (overlap_le D hi) (overlap_le D hj))).op)
    (D.ratio_mul i j k)
  rw [map_mul] at h
  simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp] at h
  exact h

theorem basicOpen_prod_ratioOn {i : D.index} (hi : i ∈ S.1) (T : Finset D.index) :
    Y.basicOpen (∏ j ∈ T, ratioOn D S hi j) = overlap D S ⊓ T.inf D.chart := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.inf_empty, inf_top_eq]
    exact Y.basicOpen_of_isUnit isUnit_one
  | insert j T hj ih =>
    rw [Finset.prod_insert hj, Finset.inf_insert]
    refine (Y.basicOpen_mul _ _).trans ?_
    rw [ih]
    have h1 : Y.basicOpen (ratioOn D S hi j) = overlap D S ⊓ D.chart j := by
      refine (Y.basicOpen_res (D.ratio i j) (homOfLE (overlap_le D hi)).op).trans ?_
      rw [D.basicOpen_ratio, ← inf_assoc, inf_eq_left.2 (overlap_le D hi)]
    rw [h1, inf_inf_inf_comm, inf_idem]

theorem isAffineOpen_overlap (S : {s : Finset D.index // s.Nonempty}) :
    IsAffineOpen (overlap D S) := by
  obtain ⟨i, hi⟩ := S.2
  have h1 := basicOpen_prod_ratioOn D (S := chart i) (Finset.mem_singleton_self i) S.1
  have h2 : overlap D (chart i) = D.chart i := Finset.inf_singleton
  have h3 : Y.basicOpen (∏ j ∈ S.1, ratioOn D (chart i) (Finset.mem_singleton_self i) j) =
      overlap D S := by
    rw [h1, h2]
    exact inf_eq_right.2 (overlap_le D hi)
  rw [← h3]
  exact (h2 ▸ D.isAffineOpen_chart i).basicOpen _

/-- A smaller intersection is cut out by the ratios of its coordinates. -/
theorem isLocalization_overlapRes (h : S ≤ T) {i : D.index} (hi : i ∈ S.1) {V : Finset D.index}
    (hV : overlap D T = overlap D S ⊓ V.inf D.chart) :
    letI := (overlapRes D h).toRingHom.toAlgebra
    IsLocalization.Away (∏ j ∈ V, ratioOn D S hi j) Γ(Y, overlap D T) :=
  (isAffineOpen_overlap D S).isLocalization_of_eq_basicOpen _ (homOfLE (overlap_anti D h))
    (hV.trans (basicOpen_prod_ratioOn D hi V).symm)

/-- Joins of sets of charts are intersections. -/
theorem overlap_eq_inf {U V W : {s : Finset D.index // s.Nonempty}} (h : IsLUB {U, V} W) :
    overlap D W = overlap D U ⊓ overlap D V := by
  classical
  have h1 : W = ⟨U.1 ∪ V.1, U.2.mono Finset.subset_union_left⟩ := h.unique ⟨by
    rintro _ (rfl | rfl)
    exacts [Finset.subset_union_left, Finset.subset_union_right], fun T hT =>
      Finset.union_subset (hT (Set.mem_insert U {V})) (hT (Set.mem_insert_of_mem U rfl))⟩
  rw [h1]
  exact Finset.inf_union

/-- The functions on two intersections of charts generate those on their intersection, as the
inverse of a ratio is a ratio on the other chart. -/
theorem range_overlapRes_sup {U V W : {s : Finset D.index // s.Nonempty}} (hU : U ≤ W) (hV : V ≤ W)
    (h : IsLUB {U, V} W) : (overlapRes D hU).range ⊔ (overlapRes D hV).range = ⊤ := by
  obtain ⟨i, hi⟩ := U.2
  let _ := (overlapRes D hU).toRingHom.toAlgebra
  have h1 := isLocalization_overlapRes D hU hi (overlap_eq_inf D h)
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (∏ k ∈ V.1, ratioOn D U hi k) x
  let b : Γ(Y, overlap D V) := ∏ k ∈ V.1.attach, ratioOn D V k.2 i
  have h2 : algebraMap Γ(Y, overlap D U) Γ(Y, overlap D W) (∏ k ∈ V.1, ratioOn D U hi k) *
      overlapRes D hV b = 1 := by
    rw [← Finset.prod_attach V.1, map_prod, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun k _ => ?_
    refine (congrArg₂ (· * ·) (res_ratioOn D hU hi k) (res_ratioOn D hV k.2 i)).trans ?_
    rw [ratioOn_mul, ratioOn_self]
  have h3 : x = overlapRes D hU a * overlapRes D hV (b ^ n) := by
    refine Eq.trans ?_ (congrArg (· * overlapRes D hV (b ^ n)) ha)
    rw [map_pow, mul_assoc, ← mul_pow, h2, one_pow, mul_one]
  rw [h3]
  exact mul_mem (le_sup_left (α := Subalgebra ℂ Γ(Y, overlap D W)) ⟨a, rfl⟩)
    (le_sup_right (α := Subalgebra ℂ Γ(Y, overlap D W)) ⟨b ^ n, rfl⟩)

instance [Smooth p] [Nonempty D.index] : IsSmoothVariety (schemeDiagram D) where
  finite := inferInstance
  nonempty := ⟨chart (Classical.arbitrary D.index)⟩
  exists_isLUB := exists_isLUB_charts
  smooth S := by
    have h1 := p.smooth_appLE (isAffineOpen_top _) (isAffineOpen_overlap D S) le_top
    exact RingHom.smooth_algebraMap.1 (RingHom.Smooth.respectsIso.2 _
      (Scheme.ΓSpecIso (.of ℂ)).symm.commRingCatIsoToRingEquiv h1)
  exists_function {U V} h := by
    obtain ⟨i, hi⟩ := U.2
    refine ⟨∏ k ∈ V.1, ratioOn D U hi k, fun {W T} hW hT hlub => ?_⟩
    have h1 := isLocalization_overlapRes D hT (hW hi) (V := V.1)
      ((overlap_eq_inf D hlub).trans (inf_comm _ _))
    have h2 : overlapRes D hW (∏ k ∈ V.1, ratioOn D U hi k) = ∏ k ∈ V.1, ratioOn D W (hW hi) k :=
      (map_prod _ _ _).trans (Finset.prod_congr rfl fun k _ => res_ratioOn D hW hi k)
    rwa [← h2] at h1
  separated := range_overlapRes_sup D

/-- The functions on a chart are generated by its ratios. -/
theorem finite_adjoin_ratioOn (i : D.index) : Module.Finite (Algebra.adjoin ℂ
    (Set.range (ratioOn D (chart i) (Finset.mem_singleton_self i)))) Γ(Y, overlap D (chart i)) := by
  have h1 : D.chart i = overlap D (chart i) := Finset.inf_singleton.symm
  have h2 : Function.Surjective
      (Y.presheaf.map (homOfLE (overlap_le D (S := chart i) (Finset.mem_singleton_self i))).op) :=
    (ConcreteCategory.bijective_of_isIso (Y.presheaf.map (eqToHom h1.symm).op)).2
  have h3 := Subring.closure_eq_top_of_surjective _ h2 (D.closure_eq_top i)
    (s' := Set.range (algebraMap ℂ Γ(Y, overlap D (chart i))) ∪
      Set.range (ratioOn D (chart i) (Finset.mem_singleton_self i))) <| by
    rintro _ ⟨_, ⟨a, rfl⟩ | ⟨j, rfl⟩, rfl⟩
    · exact Or.inl ⟨a, (map_baseHom p _ a).symm⟩
    · exact Or.inr ⟨j, rfl⟩
  refine .of_surjective (Algebra.linearMap (Algebra.adjoin ℂ (Set.range (ratioOn D (chart i)
    (Finset.mem_singleton_self i)))) Γ(Y, overlap D (chart i))) fun x => ⟨⟨x, ?_⟩, rfl⟩
  exact (Algebra.adjoin_eq_ring_closure ..).ge (h3.ge trivial)

instance [Smooth p] [Nonempty D.index] : IsSmoothProjective (schemeDiagram D) where
  exists_ratio := ⟨fun i => ratioOn D (chart i) (Finset.mem_singleton_self i),
    fun _ => ratioOn_self D _,
    fun _ j k _ hi hj => (congrArg₂ (· * ·) (res_ratioOn D hi _ j) (res_ratioOn D hj _ k)).trans
      ((ratioOn_mul D _ _ k).trans (res_ratioOn D hi _ k).symm),
    fun _ _ hi => isLocalization_overlapRes D hi _ (inf_eq_right.2 (overlap_anti D hi)).symm,
    finite_adjoin_ratioOn D⟩

/-- The inclusion of an intersection of charts. -/
def overlapMap (S : {s : Finset D.index // s.Nonempty}ᵒᵖ) :
    (specDiagram (schemeDiagram D)).obj S ⟶ Y :=
  (isAffineOpen_overlap D S.unop).fromSpec

instance (S : {s : Finset D.index // s.Nonempty}ᵒᵖ) : IsOpenImmersion (overlapMap D S) :=
  (isAffineOpen_overlap D S.unop).isOpenImmersion_fromSpec

theorem range_overlapMap (S : {s : Finset D.index // s.Nonempty}ᵒᵖ) :
    Set.range (overlapMap D S) = overlap D S.unop :=
  (isAffineOpen_overlap D S.unop).range_fromSpec

section

variable {S T : {s : Finset D.index // s.Nonempty}ᵒᵖ}

/-- The inclusions of the intersections are compatible. -/
theorem map_overlapMap (f : S ⟶ T) :
    (specDiagram (schemeDiagram D)).map f ≫ overlapMap D T = overlapMap D S :=
  (isAffineOpen_overlap D T.unop).map_fromSpec (isAffineOpen_overlap D S.unop)
    (homOfLE (overlap_anti D (leOfHom f.unop))).op

theorem isOpenImmersion_map_specDiagram (f : S ⟶ T) :
    IsOpenImmersion ((specDiagram (schemeDiagram D)).map f) := by
  have : IsOpenImmersion ((specDiagram (schemeDiagram D)).map f ≫ overlapMap D T) := by
    rw [map_overlapMap]
    infer_instance
  exact IsOpenImmersion.of_comp _ (overlapMap D T)

/-- Points of two intersections of charts come from an intersection in both. -/
theorem exists_lift_eq (x : (pullback (overlapMap D S) (overlapMap D T) : Scheme)) :
    ∃ (W : {s : Finset D.index // s.Nonempty}ᵒᵖ) (f : W ⟶ S) (g : W ⟶ T)
      (y : (specDiagram (schemeDiagram D)).obj W),
      pullback.lift ((specDiagram (schemeDiagram D)).map f) ((specDiagram (schemeDiagram D)).map g)
        ((map_overlapMap D f).trans (map_overlapMap D g).symm) y = x := by
  obtain ⟨W, hW⟩ := exists_isLUB_charts S.unop T.unop
  let a := overlapMap D S
  let b := overlapMap D T
  have h1 : (pullback.fst a b ≫ a) x ∈ overlap D W := by
    rw [overlap_eq_inf D hW]
    refine ⟨(range_overlapMap D S).le ⟨pullback.fst a b x, rfl⟩, ?_⟩
    rw [pullback.condition]
    exact (range_overlapMap D T).le ⟨pullback.snd a b x, rfl⟩
  obtain ⟨y, hy⟩ := (range_overlapMap D (op W)).ge h1
  refine ⟨op W, (homOfLE (hW.1 (Set.mem_insert _ _))).op,
    (homOfLE (hW.1 (Set.mem_insert_of_mem _ rfl))).op, y, ?_⟩
  apply (pullback.fst a b ≫ a).isOpenEmbedding.injective
  rw [← Scheme.Hom.comp_apply, pullback.lift_fst_assoc, map_overlapMap]
  exact hy

end

/-- The intersections of the charts as an open cover. -/
def overlapCover : Y.OpenCover :=
  Scheme.Cover.mkOfCovers {s : Finset D.index // s.Nonempty}ᵒᵖ (specDiagram (schemeDiagram D)).obj
    (overlapMap D)
    (fun y => by
      obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (D.iSup_chart.ge (Opens.mem_top y))
      have h1 : D.chart i = overlap D (chart i) := Finset.inf_singleton.symm
      exact ⟨op (chart i), (range_overlapMap D (op (chart i))).ge (h1.le hi)⟩)
    fun S => inferInstance

instance : Category (overlapCover D).I₀ :=
  inferInstanceAs (Category {s : Finset D.index // s.Nonempty}ᵒᵖ)

instance : (overlapCover D).LocallyDirected where
  trans f := (specDiagram (schemeDiagram D)).map f
  trans_id := (specDiagram (schemeDiagram D)).map_id
  trans_comp := (specDiagram (schemeDiagram D)).map_comp
  w := map_overlapMap D
  directed := exists_lift_eq D
  property_trans := isOpenImmersion_map_specDiagram D

/-- The intersections of the charts glue to the scheme. -/
def isColimitOverlap : IsColimit (Cocone.mk Y
    { app := overlapMap D
      naturality := fun _ _ f => (map_overlapMap D f).trans (Category.comp_id _).symm } :
    Cocone (specDiagram (schemeDiagram D))) :=
  (overlapCover D).isColimitCoconeOfLocallyDirected

/-- An intersection of charts as a scheme over the base. -/
theorem overlapMap_comp (S : {s : Finset D.index // s.Nonempty}ᵒᵖ) : overlapMap D S ≫ p =
    Spec.map (CommRingCat.ofHom (algebraMap ℂ ((schemeDiagram D).ring S.unop))) := by
  have h1 := IsAffineOpen.SpecMap_appLE_fromSpec p (isAffineOpen_top _)
    (isAffineOpen_overlap D S.unop) le_top
  refine h1.symm.trans ?_
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
  rfl

/-- **A smooth closed subscheme of a projective space is glued from a smooth projective
variety.** -/
theorem exists_iso_coverScheme [Smooth p] [Nonempty D.index] :
    ∃ e : coverScheme (schemeDiagram D) ≅ Y, e.hom ≫ p = toSpecComplex (schemeDiagram D) := by
  let h := colimit.isColimit (specDiagram (schemeDiagram D))
  exact ⟨h.coconePointUniqueUpToIso (isColimitOverlap D), colimit.hom_ext fun S =>
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ p)
      (h.comp_coconePointUniqueUpToIso_hom (isColimitOverlap D) S)).trans
        ((overlapMap_comp D S).trans (memberHom_toSpecComplex (schemeDiagram D) S.unop).symm))⟩

/-- **The schemes of smooth projective varieties are the smooth projective schemes.** -/
theorem exists_isSmoothProjective_iff {Y : Scheme.{0}} (p : Y ⟶ Spec (.of ℂ)) :
    (∃ (ι : Type) (X : GradedRingDiagram {s : Finset ι // s.Nonempty}) (_ : IsSmoothProjective X)
      (e : coverScheme X ≅ Y), e.hom ≫ p = toSpecComplex X) ↔
      Smooth p ∧ IsProjectiveOverComplex p := by
  rw [SharedLemmasB.ProjectiveSchemes.isProjectiveOverComplex_iff]
  constructor
  · rintro ⟨ι, X, _, e, he⟩
    obtain ⟨n, f, hf, h⟩ := exists_isClosedImmersion X
    have hp : p = e.inv ≫ toSpecComplex X := (e.inv_comp_eq.2 he.symm).symm
    refine ⟨hp ▸ inferInstance, n, e.inv ≫ f, inferInstance, ?_⟩
    rw [Category.assoc, h, hp]
  · rintro ⟨_, n, f, _, rfl⟩
    let D := (projectiveSpaceChartData n ℂ).ofIsClosedImmersion f
    have : Nonempty D.index := inferInstanceAs (Nonempty (Fin (n + 1)))
    obtain ⟨e, he⟩ := exists_iso_coverScheme D
    exact ⟨D.index, schemeDiagram D, inferInstance, e, he⟩

end FurtherNotions.EquivariantSheaf
