import Canon.Lemmas.HigherCat.DiscreteWeightedLimit
import Mathlib.AlgebraicTopology.ModelCategory.Basic
import Mathlib.CategoryTheory.MorphismProperty.Retract
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Limits.Lattice

/-!
# Weighted limits of simplicial sets seen as simplicial objects in sets

A simplicial set `K` is a simplicial object in `Type`. Its limit weighted by `W` is the set of
maps `W ⟶ K`, so a condition on a map of weighted limits is a condition on precomposition.

The file also records three elementary model structures used to test notions defined for an
arbitrary model category:

* `SSet.SetValued.isoWeq`: on sets, weak equivalences are the bijections, every map is a
  fibration and a cofibration;
* `SSet.SetValued.surjFib`: on sets, every map is a weak equivalence, the cofibrations are the
  injections and the fibrations the surjections;
* `SSet.SetValued.isoFib`: on propositions, every map is a weak equivalence and a cofibration,
  the fibrations are the isomorphisms.
-/

open CategoryTheory Limits Opposite Simplicial MorphismProperty HomotopicalAlgebra

namespace SSet

namespace SetValued

section Cone

variable (W K : SSet.{0})

/-- The cone on `K` weighted by `W` whose point is the set of maps `W ⟶ K`. -/
def homCone : WeightedCone W K :=
  WeightedCone.mk (W ⟶ K) (fun j x ↦ TypeCat.ofHom fun φ : W ⟶ K ↦ φ.app j x)
    (fun j₁ j₂ x f ↦ by
      ext φ
      exact (NatTrans.naturality_apply φ f x).symm)

/-- The cone `homCone W K` is a limit. -/
def isLimitHomCone : (homCone W K).IsLimit where
  lift s := TypeCat.ofHom fun z ↦
    { app j := TypeCat.ofHom fun x ↦ WeightedCone.π s x z
      naturality j₁ j₂ f := by
        ext x
        exact (ConcreteCategory.congr_hom (WeightedCone.w s x f) z).symm }
  fac s x := rfl
  uniq s m hm := by
    refine ConcreteCategory.hom_ext _ _ fun z ↦ SSet.hom_ext fun j ↦ ?_
    ext x
    exact ConcreteCategory.congr_hom (hm (Functor.elementsMk _ _ x)) z

/-- The limit of `K` weighted by `W` is the set of maps `W ⟶ K`. -/
noncomputable def weightedLimIso [HasWeightedLimit W K] : W.weightedLimObjObj K ≅ (W ⟶ K) :=
  IsLimit.conePointUniqueUpToIso (W.isLimitWeightedLimCone _) (isLimitHomCone W K)

variable {W}

/-- Limits of `K` weighted by simplicial sets exist. -/
theorem hasWeightedLimit : HasWeightedLimit W K :=
  (isLimitHomCone W K).hasWeightedLimit

/-- A class of functions closed under bijections contains the map of weighted limits of `K`
induced by `i` exactly when it contains precomposition with `i`. -/
theorem weightedLimFlipObjMap_iff (T : MorphismProperty Type) [T.RespectsIso]
    {A B : SSet.{0}} (i : A ⟶ B) [HasWeightedLimit A K] [HasWeightedLimit B K] :
    T (Functor.weightedLimFlipObjMap i K) ↔ T (TypeCat.ofHom fun φ : B ⟶ K ↦ i ≫ φ) := by
  have h : Functor.weightedLimFlipObjMap i K ≫ (weightedLimIso A K).hom =
      (weightedLimIso B K).hom ≫ TypeCat.ofHom fun φ : B ⟶ K ↦ i ≫ φ := by
    refine WeightedCone.IsLimit.hom_ext (isLimitHomCone A K) fun {j} x ↦ ?_
    have h1 : (weightedLimIso A K).hom ≫ (homCone A K).π x = A.weightedLimObjObjπ K x :=
      IsLimit.conePointUniqueUpToIso_hom_comp (A.isLimitWeightedLimCone _)
        (isLimitHomCone A K) ⟨j, x⟩
    have h2 : (weightedLimIso B K).hom ≫ (homCone B K).π (i.app j x) =
        B.weightedLimObjObjπ K (i.app j x) :=
      IsLimit.conePointUniqueUpToIso_hom_comp (B.isLimitWeightedLimCone _)
        (isLimitHomCone B K) ⟨j, i.app j x⟩
    change (Functor.weightedLimFlipObjMap i K ≫ (weightedLimIso A K).hom) ≫
        TypeCat.ofHom (fun φ : A ⟶ K ↦ φ.app j x) =
      ((weightedLimIso B K).hom ≫ TypeCat.ofHom fun φ : B ⟶ K ↦ i ≫ φ) ≫
        TypeCat.ofHom fun φ : A ⟶ K ↦ φ.app j x
    change (weightedLimIso A K).hom ≫ TypeCat.ofHom (fun φ : A ⟶ K ↦ φ.app j x) = _ at h1
    rw [Category.assoc, h1, Functor.weightedLimObjObjMap_π, ← h2, Category.assoc]
    rfl
  rw [← T.cancel_right_of_respectsIso _ (weightedLimIso A K).hom, h,
    T.cancel_left_of_respectsIso]

end Cone

section Models

/-- The model structure on sets whose weak equivalences are the bijections and in which every
map is a fibration and a cofibration. -/
@[reducible] def isoWeq : ModelCategory Type where
  categoryWithFibrations := ⟨⊤⟩
  categoryWithCofibrations := ⟨⊤⟩
  categoryWithWeakEquivalences := ⟨isomorphisms _⟩
  cm2 := inferInstanceAs (isomorphisms Type).HasTwoOutOfThreeProperty
  cm3a := inferInstanceAs (isomorphisms Type).IsStableUnderRetracts
  cm3b := ⟨fun _ _ ↦ trivial⟩
  cm3c := ⟨fun _ _ ↦ trivial⟩
  cm4a i _ _ hi _ := by
    have : IsIso i := hi.mem
    infer_instance
  cm4b _ p _ _ hp := by
    have : IsIso p := hp.mem
    infer_instance
  cm5a := ⟨fun f ↦ ⟨⟨_, 𝟙 _, f, Category.id_comp f,
    ⟨trivial, isomorphisms.infer_property _⟩, trivial⟩⟩⟩
  cm5b := ⟨fun f ↦ ⟨⟨_, f, 𝟙 _, Category.comp_id f, trivial,
    ⟨trivial, isomorphisms.infer_property _⟩⟩⟩⟩

/-- An injection of sets lifts against a surjection. -/
theorem hasLiftingProperty_of_mono_of_epi {A B X Y : Type} (i : A ⟶ B) (p : X ⟶ Y) [Mono i]
    [Epi p] : HasLiftingProperty i p := by
  classical
  have hi : Function.Injective i := (mono_iff_injective i).1 inferInstance
  have hp : Function.Surjective p := (epi_iff_surjective p).1 inferInstance
  refine ⟨fun {f g} sq ↦ ⟨⟨CommSq.LiftStruct.mk (TypeCat.ofHom fun b ↦
    if h : ∃ a, i a = b then f h.choose else Function.surjInv hp (g b)) ?_ ?_⟩⟩⟩
  · ext a
    have hfib : ∃ x, i x = i a := Exists.intro a rfl
    simp [hi hfib.choose_spec]
  · ext b
    by_cases hb : ∃ a, i a = b
    · obtain ⟨a, rfl⟩ := hb
      have hfib : ∃ x, i x = i a := Exists.intro a rfl
      have hw := ConcreteCategory.congr_hom sq.w a
      simpa [hi hfib.choose_spec] using hw
    · simp [Function.surjInv_eq, dif_neg hb]

/-- Every function is an injection followed by a surjection, through the disjoint union of its
source and its target. -/
def sumFactorization {X Y : Type} (f : X ⟶ Y) :
    (monomorphisms Type).MapFactorizationData (epimorphisms Type) f where
  Z := X ⊕ Y
  i := TypeCat.ofHom Sum.inl
  p := TypeCat.ofHom (Sum.elim f id)
  fac := rfl
  hi := (mono_iff_injective _).2 Sum.inl_injective
  hp := (epi_iff_surjective _).2 fun y ↦ ⟨Sum.inr y, rfl⟩

/-- The model structure on sets in which every map is a weak equivalence, the cofibrations are
the injections and the fibrations are the surjections. -/
@[reducible] def surjFib : ModelCategory Type where
  categoryWithFibrations := ⟨epimorphisms _⟩
  categoryWithCofibrations := ⟨monomorphisms _⟩
  categoryWithWeakEquivalences := ⟨⊤⟩
  cm2 := inferInstanceAs (⊤ : MorphismProperty Type).HasTwoOutOfThreeProperty
  cm3a := ⟨fun _ _ ↦ trivial⟩
  cm3b := inferInstanceAs (epimorphisms Type).IsStableUnderRetracts
  cm3c := inferInstanceAs (monomorphisms Type).IsStableUnderRetracts
  cm4a i p hi _ hp := by
    have : Mono i := hi.mem
    have : Epi p := hp.mem
    exact hasLiftingProperty_of_mono_of_epi i p
  cm4b i p hi hp _ := by
    have : Mono i := hi.mem
    have : Epi p := hp.mem
    exact hasLiftingProperty_of_mono_of_epi i p
  cm5a := ⟨fun f ↦ ⟨⟨_, (sumFactorization f).i, (sumFactorization f).p,
    (sumFactorization f).fac, ⟨(sumFactorization f).hi, trivial⟩, (sumFactorization f).hp⟩⟩⟩
  cm5b := ⟨fun f ↦ ⟨⟨_, (sumFactorization f).i, (sumFactorization f).p,
    (sumFactorization f).fac, (sumFactorization f).hi, ⟨(sumFactorization f).hp, trivial⟩⟩⟩⟩

/-- The model structure on propositions in which every map is a weak equivalence and a
cofibration and the fibrations are the isomorphisms. -/
@[reducible] def isoFib : ModelCategory Prop where
  categoryWithFibrations := ⟨isomorphisms _⟩
  categoryWithCofibrations := ⟨⊤⟩
  categoryWithWeakEquivalences := ⟨⊤⟩
  cm2 := inferInstanceAs (⊤ : MorphismProperty Prop).HasTwoOutOfThreeProperty
  cm3a := ⟨fun _ _ ↦ trivial⟩
  cm3b := inferInstanceAs (isomorphisms Prop).IsStableUnderRetracts
  cm3c := ⟨fun _ _ ↦ trivial⟩
  cm4a _ p _ _ hp := by
    have : IsIso p := hp.mem
    infer_instance
  cm4b _ p _ hp _ := by
    have : IsIso p := hp.mem
    infer_instance
  cm5a := ⟨fun f ↦ ⟨⟨_, f, 𝟙 _, Category.comp_id f, ⟨trivial, trivial⟩,
    isomorphisms.infer_property _⟩⟩⟩
  cm5b := ⟨fun f ↦ ⟨⟨_, f, 𝟙 _, Category.comp_id f, trivial,
    ⟨isomorphisms.infer_property _, trivial⟩⟩⟩⟩

end Models

section Fillers

/-- The simplicial set with vertex set `S` and exactly one simplex on each tuple of vertices. -/
def indiscrete (S : Type) : SSet.{0} where
  obj p := Fin (p.unop.len + 1) → S
  map f := TypeCat.ofHom fun s ↦ s ∘ f.unop.toOrderHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Every map from a part of a standard simplex to an indiscrete simplicial set on a nonempty
set of vertices extends to the simplex. -/
theorem surjective_subcomplex_comp_indiscrete (S : Type) [Nonempty S] {m : ℕ}
    (A : (Δ[m] : SSet.{0}).Subcomplex) :
    Function.Surjective fun φ : (Δ[m] : SSet.{0}) ⟶ indiscrete S ↦ A.ι ≫ φ := by
  classical
  intro ψ
  let s : (indiscrete S).obj (op ⦋m⦌) := fun v ↦
    if h : stdSimplex.obj₀Equiv.symm v ∈ A.obj (op ⦋0⦌) then
      ψ.app (op ⦋0⦌) ⟨_, h⟩ 0 else Classical.arbitrary S
  refine ⟨yonedaEquiv.symm s, ?_⟩
  ext p x
  funext a
  let c : p ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ p.unop a).op
  have hx : ((A : SSet.{0}).map c x).1 =
      stdSimplex.obj₀Equiv.symm (stdSimplex.asOrderHom x.1 a) :=
    stdSimplex.ext _ _ fun b ↦ by fin_cases b; rfl
  have hm : stdSimplex.obj₀Equiv.symm (stdSimplex.asOrderHom x.1 a) ∈ A.obj (op ⦋0⦌) :=
    hx ▸ ((A : SSet.{0}).map c x).2
  have e := congrFun (NatTrans.naturality_apply ψ c x) 0
  have e' : (⟨_, hm⟩ : (A : SSet.{0}).obj (op ⦋0⦌)) = (A : SSet.{0}).map c x :=
    Subtype.ext hx.symm
  change s (stdSimplex.asOrderHom x.1 a) = ψ.app p x a
  simp only [s, dif_pos hm, e']
  exact e

/-- Every vertex of an indiscrete simplicial set is the source vertex of a map from the coherent
isomorphism, the constant one. -/
theorem surjective_coherentIso_comp_indiscrete (S : Type) :
    Function.Surjective fun φ : coherentIso.{0} ⟶ indiscrete S ↦
      yonedaEquiv.symm coherentIso.x₀ ≫ φ := fun ψ ↦ by
  refine ⟨SSet.const (yonedaEquiv ψ), yonedaEquiv.injective ?_⟩
  change yonedaEquiv (yonedaEquiv.symm coherentIso.x₀ ≫ SSet.const (yonedaEquiv ψ)) = _
  rw [SSet.comp_const]
  exact DiscreteBisimplicial.const_app_zero (X := Δ[0]) (yonedaEquiv ψ)
    (stdSimplex.objEquiv.symm (𝟙 _))

/-- Every vertex of the inner horn `Λ[2, 1]` is the source vertex of exactly one map from the
coherent isomorphism, the horn being a part of the nerve of a partial order. -/
theorem bijective_coherentIso_vertex_comp_horn :
    Function.Bijective fun φ : coherentIso.{0} ⟶ (Λ[2, 1] : SSet.{0}) ↦
      yonedaEquiv.symm coherentIso.x₀ ≫ φ := by
  refine ⟨fun φ φ' h ↦ ?_, fun ψ ↦ ⟨SSet.const (yonedaEquiv ψ), yonedaEquiv.injective ?_⟩⟩
  · rw [← cancel_mono (Λ[2, 1].ι ≫ (stdSimplex.isoNerve 2).hom)]
    apply (DiscreteBisimplicial.bijective_coherentIso_vertex_comp_nerve _).1
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ Λ[2, 1].ι ≫ (stdSimplex.isoNerve 2).hom) h).trans (Category.assoc _ _ _))
  · change yonedaEquiv (yonedaEquiv.symm coherentIso.x₀ ≫ SSet.const (yonedaEquiv ψ)) = _
    rw [SSet.comp_const]
    exact DiscreteBisimplicial.const_app_zero (X := Δ[0]) (yonedaEquiv ψ)
      (stdSimplex.objEquiv.symm (𝟙 _))

/-- The map from the boundary of the standard `1`-simplex to the constant simplicial set on
`Bool` with distinct values at the two vertices does not extend to the simplex. -/
theorem not_surjective_boundary_one_comp_const :
    ¬ Function.Surjective fun φ : (Δ[1] : SSet.{0}) ⟶ (Functor.const _).obj Bool ↦
      (boundary.{0} 1).ι ≫ φ := by
  intro hs
  let t : ((∂Δ[1] : SSet.{0}) : SSet.{0}) ⟶ (Functor.const SimplexCategoryᵒᵖ).obj Bool :=
    { app p := TypeCat.ofHom fun x ↦ decide (stdSimplex.asOrderHom x.1 0 = 0)
      naturality p q f := by
        ext x
        change decide (stdSimplex.asOrderHom x.1 (f.unop.toOrderHom 0) = 0) =
          decide (stdSimplex.asOrderHom x.1 0 = 0)
        rw [DiscreteBisimplicial.boundary_one_apply_eq x (f.unop.toOrderHom 0) 0] }
  obtain ⟨φ, hφ⟩ := hs t
  have hmem : ∀ i : Fin 2,
      stdSimplex.obj₀Equiv.symm i ∈ (boundary.{0} 1).obj (op ⦋0⦌) := fun i ↦ by
    rw [boundary_obj_eq_univ 0 1]
    trivial
  have h : ∀ i, φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) = decide (i = 0) := fun i ↦
    congrArg (fun ψ ↦ ψ.app (op ⦋0⦌) ⟨_, hmem i⟩) hφ
  have := ((DiscreteBisimplicial.app_vertex_eq_yonedaEquiv φ 0).trans
    (DiscreteBisimplicial.app_vertex_eq_yonedaEquiv φ 1).symm)
  rw [h, h] at this
  simp at this

end Fillers

end SetValued

end SSet
