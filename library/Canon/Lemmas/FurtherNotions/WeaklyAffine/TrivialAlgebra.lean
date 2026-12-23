import Canon.Lemmas.InfinityCat.OperadAlgebraVertices
import Canon.Lemmas.InfinityCat.UnitalLifts.LocalTuples
import Canon.Lemmas.InfinityCat.UnitalLifts.Modules

/-!
# Modules over the trivial algebra

A commutative algebra of a symmetric monoidal infinity-category is trivial if it sends all maps of
pointed finite sets to coCartesian edges; its underlying object is then the unit.  There is such an
algebra, as there is an object over the initial pointed set `{*}`.  Every object is a module over it
in an essentially unique way: forgetting the action is a trivial fibration.

See more: Lurie, *Higher algebra*, Proposition 3.4.2.1.

## Main results

* `FurtherNotions.exists_trivialAlgebra`: a trivial algebra exists.
* `FurtherNotions.trivialFibrations_moduleForget`: its modules are the objects.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace FurtherNotions

/-- A section that sends all maps of pointed finite sets to coCartesian edges is a commutative
algebra. -/
theorem exists_algebraSection_eq {X : SSet.{u}} {q : X ⟶ NFin.{u}} {F : NFin.{u} ⟶ X}
    (hF : F ≫ q = 𝟙 _) (h : ∀ e, IsCoCartesianEdge q (F.app _ e)) :
    ∃ A : (commutativeAlgebras q) _⦋0⦌, algebraSection q A = F :=
  have hF' : IsOperadMap (𝟙 NFin.{u}) q F := ⟨hF, fun e he => ⟨(congrArg NFin.IsInertEdge
    (ConcreteCategory.congr_hom (NatTrans.congr_app hF _) e)).mpr he.1, h e⟩⟩
  ⟨⟨_, homVertexEquiv_mem_operadAlgebras.2 hF'⟩, (homVertexEquiv _ _).symm_apply_apply F⟩

variable (C : SymmetricMonoidalInfinityCategory.{u})

/-- A symmetric monoidal infinity-category has a section with coCartesian edges. -/
theorem exists_coCartesianSection : ∃ F : NFin.{u} ⟶ C.total,
    F ≫ C.proj = 𝟙 _ ∧ ∀ e, IsCoCartesianEdge C.proj (F.app _ e) := by
  have hp := C.isSymmetricMonoidal.isCoCartesianFibration
  obtain ⟨x, -⟩ := Operators.exists_extension_fibre_zero C (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
    (Subcomplex.isInitialBot.to _)
  obtain ⟨w, hw, -, -, hwc⟩ := exists_family_of_isInitial (p := C.proj) FinPtd.isInitialZero (𝟙 _)
    ⊥ (x ≫ (fibre C.proj (NFin.pt 0)).ι)
    ((Category.assoc _ _ _).trans ((congrArg (x ≫ ·) (fibre_ι_comp C.proj _)).trans
      (SSet.comp_const _ _)))
    (snd _ _ ≫ Subcomplex.isInitialBot.to _) (by ext _ ⟨_, _, h⟩; exact h.elim)
    (Subcomplex.isInitialBot.hom_ext _ _) (fun _ l => l.2.elim)
    fun y j hy => hp.2 y _ ((nerve.edgeMk (FinPtd.isInitialZero.to j)).src_eq.trans hy.symm)
  let t : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  refine ⟨lift (𝟙 _) (SSet.const t) ≫ w, (Category.assoc _ _ _).trans
    ((congrArg (lift _ _ ≫ ·) (hw.trans (Category.comp_id _))).trans (lift_fst _ _)), fun e => ?_⟩
  exact (congrArg (fun s => IsCoCartesianEdge C.proj (w.app _ (e, s)))
    (SSet.const_app_one_eq_σ t e)).mpr (hwc e t)

/-- A symmetric monoidal infinity-category has a trivial algebra. -/
theorem exists_trivialAlgebra : ∃ A : (commutativeAlgebras C.proj) _⦋0⦌,
    ∀ e, IsCoCartesianEdge C.proj ((algebraSection C.proj A).app _ e) := by
  obtain ⟨F, hF, hFc⟩ := exists_coCartesianSection C
  obtain ⟨A, rfl⟩ := exists_algebraSection_eq hF hFc
  exact ⟨A, hFc⟩

/-- The set of all objects has unital lifts. -/
theorem hasUnitalLifts_univ : HasUnitalLifts C.proj Set.univ where
  inert_lift x _ f _ hf :=
    let ⟨e, h₁, h₂, h₃⟩ := C.isSymmetricMonoidal.isCoCartesianFibration.2 x f hf
    ⟨e, h₁, h₂, h₃, trivial⟩
  lift x _ f _ _ hf _ :=
    let ⟨e, h₁, h₂, h₃⟩ := C.isSymmetricMonoidal.isCoCartesianFibration.2 x.1 f hf
    ⟨⟨e, mem_fullSubcomplex_of_edge (Edge.mk' e) trivial trivial⟩, Subtype.ext h₁, h₂,
      isCoCartesianEdge_fullSubcomplex_ι_comp _ _ _ h₃⟩
  zero_extension i _ f := Operators.exists_extension_fibre_zero C i f
  mem_of_projections _ _ _ _ := trivial
  mem_of_isInvertibleEdge _ _ _ := trivial
  isIso_of_projections n _ _ l hl h := Operators.isIso_of_projections C n l hl h

variable {C}

/-- **The modules over an algebra whose unit map is coCartesian are the objects**: forgetting the
action is a trivial fibration. -/
theorem trivialFibrations_moduleForget {A : (commutativeAlgebras C.proj) _⦋0⦌}
    (hA : IsCoCartesianEdge C.proj ((algebraSection C.proj A).app _ (NFin.fold 0).edge)) :
    trivialFibrations (moduleForget C.proj A) := by
  let F : NFin.{u} ⟶ (InfinityCat.fullSubcomplex C.total Set.univ : SSet.{u}) :=
    Subcomplex.lift (algebraSection C.proj A) (range_le_fullSubcomplex _ fun _ => trivial)
  refine fun _ _ i (_ : Mono i) => ⟨fun {a b} sq => ?_⟩
  obtain ⟨l, hl, hl'⟩ := (hasUnitalLifts_univ C).exists_lift_moduleForget A F
    (Subcomplex.lift_ι _ _) (isCoCartesianEdge_fullSubcomplex_ι_comp _ _ _ hA) i a b
    (fun _ => trivial) sq.w
  exact ⟨⟨⟨l, hl, hl'⟩⟩⟩

end FurtherNotions
