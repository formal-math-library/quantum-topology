import Canon.HigherCat.CompleteSegalSpace
import Canon.Lemmas.CobordismLow.Equivariant.StableSubcomplex
import Canon.Lemmas.FusionFieldTheory.FixedPoints.FixedComparison
import Canon.Lemmas.HigherCat.InvertibleComponent

/-!
# Homotopy fixed points of complete simplicial spaces

Let a simplicial group act on a simplicial space.  The homotopy fixed points of its levels form a
simplicial space.  If the levels are Kan complexes and the simplicial space is complete, then so are
its homotopy fixed points: an arrow of homotopy fixed points is invertible exactly when the
underlying arrow is.

## Main definition

* `HigherCat.fixedPointLevels G X`: the homotopy fixed points of the levels.

## Main results

* `HigherCat.mem_invSpace_fixedPointLevels_iff`: the invertible arrows.
* `HigherCat.isWeakEquivalence_toInvSpace_fixedPointLevels`: completeness.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

noncomputable section

namespace HigherCat

open homotopyFixedPoints (universalSpace)
open FusionFieldTheory (mapFixedPoints)

variable (G : SSet.{u}) [GrpObj G] (X : SimplicialObject SSet.{u}) [∀ m, ModObj G (X.obj m)]
  [∀ {m m'} (σ : m ⟶ m'), IsModHom G (X.map σ)]

/-- The homotopy fixed points of the levels of a simplicial space with an action. -/
def fixedPointLevels : SimplicialObject SSet.{u} where
  obj m := homotopyFixedPoints G (X.obj m)
  map σ := mapFixedPoints (X.map σ)
  map_id m := by
    refine NatTrans.ext <| funext fun n => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
    refine Functor.functorHom_ext fun c b => ConcreteCategory.hom_ext _ _ fun g => ?_
    exact congrArg (fun f => f.app c (x.1.app c b g)) (X.map_id m)
  map_comp σ τ := by
    refine NatTrans.ext <| funext fun n => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
    refine Functor.functorHom_ext fun c b => ConcreteCategory.hom_ext _ _ fun g => ?_
    exact congrArg (fun f => f.app c (x.1.app c b g)) (X.map_comp σ τ)

/-- Evaluation of homotopy fixed points at a vertex of the universal space. -/
def fixedPointLevels.evalAt (x : (universalSpace G) _⦋0⦌) : fixedPointLevels G X ⟶ X where
  app m := homotopyFixedPoints.evalAt G (X.obj m) x
  naturality _ _ _ := rfl

/-- An element of the group moves a simplicial space with an action. -/
def moveLevels (g : G _⦋0⦌) : X ⟶ X where
  app m :=
    { app n := ↾fun x => smulApp G (X.obj m) (G.map (n.unop.const ⦋0⦌ 0).op g) x
      naturality n n' θ := ConcreteCategory.hom_ext _ _ fun x => by
        refine Eq.trans ?_ (map_smulApp G (X.obj m) θ _ x).symm
        exact congrArg (fun a => smulApp G (X.obj m) a _)
          (Functor.map_comp_apply G (n.unop.const ⦋0⦌ 0).op θ g) }
  naturality m m' σ := NatTrans.ext <| funext fun n => ConcreteCategory.hom_ext _ _ fun x =>
    ((isModHom_iff_smulApp G _ _ (X.map σ)).1 inferInstance n _ x).symm

variable {X}

/-- The invertible arrows are stable under the action. -/
theorem isStable_invSpace : CobordismLow.IsStable G (invSpace X) := fun c g s hs i => by
  let g' : G _⦋0⦌ := G.map (SimplexCategory.const ⦋0⦌ c.unop i).op g
  have e : G.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op g' = g' :=
    (congrArg (fun θ => G.map (Quiver.Hom.op θ) g')
      (Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _))).trans (G.map_id_apply _ g')
  refine (congrArg (IsInvertible X) (Eq.trans (map_smulApp G (X.obj (op ⦋1⦌)) _ g s)
    (congrArg (fun a => smulApp G (X.obj (op ⦋1⦌)) a _) e.symm))).mpr ?_
  exact (hs i).map (moveLevels G X g')

/-- The homotopy fixed points of Kan complexes are Kan complexes. -/
theorem kanComplex_fixedPointLevels (hX : ∀ m : ℕ, SSet.KanComplex (X _⦋m⦌)) (m : ℕ) :
    SSet.KanComplex ((fixedPointLevels G X) _⦋m⦌) :=
  have := hX m
  FusionFieldTheory.kanComplex_equivariantHom_of_free fun _ p =>
    smulApp_universalSpace_injective G p

/-- Identity arrows are compatible with the action. -/
theorem isModHom_toInvSpace :
    letI := (isStable_invSpace G (X := X)).modObj
    IsModHom G (toInvSpace X) :=
  letI := (isStable_invSpace G (X := X)).modObj
  (isModHom_iff_smulApp G _ _ _).2 fun c g x => Subtype.ext
    ((isModHom_iff_smulApp G _ _ (X.σ 0)).1 (inferInstanceAs (IsModHom G (X.map _))) c g x)

/-- The homotopy fixed points of a stable subcomplex are those with values in it. -/
theorem exists_mapFixedPoints_ι_eq {Y : SSet.{u}} [ModObj G Y] {A : Y.Subcomplex}
    (hA : CobordismLow.IsStable G A) {n : SimplexCategoryᵒᵖ} (a : (homotopyFixedPoints G Y).obj n)
    (h : ∀ (c : SimplexCategoryᵒᵖ) (b : n ⟶ c) (p : (universalSpace G).obj c),
      a.1.app c b p ∈ A.obj c) :
    letI := hA.modObj
    haveI := hA.isModHom_ι
    ∃ a' : (homotopyFixedPoints G A.toSSet).obj n, (mapFixedPoints (G := G) A.ι).app n a' = a :=
  letI := hA.modObj
  ⟨⟨{ app c b := ↾fun p => ⟨a.1.app c b p, h c b p⟩
      naturality θ b := ConcreteCategory.hom_ext _ _ fun p =>
        Subtype.ext (ihom_app_map a.1 b θ p) },
    fun c b g p => Subtype.ext (a.2 c b g p)⟩, rfl⟩

/-- The homotopy fixed points of the invertible arrows are invertible if identities are the only
invertible arrows, up to weak equivalence. -/
theorem isInvertible_of_forall_mem (hX : ∀ m : ℕ, SSet.KanComplex (X _⦋m⦌))
    (hc : IsWeakEquivalence (toInvSpace X)) (e : ((fixedPointLevels G X) _⦋1⦌) _⦋0⦌)
    (h : ∀ (c : SimplexCategoryᵒᵖ) (b : op ⦋0⦌ ⟶ c) (p : (universalSpace G).obj c),
      e.1.app c b p ∈ (invSpace X).obj c) : IsInvertible (fixedPointLevels G X) e := by
  let _ := (isStable_invSpace G (X := X)).modObj
  have := (isStable_invSpace G (X := X)).isModHom_ι
  have := isModHom_toInvSpace G (X := X)
  have := hX 0
  have := kanComplex_invSpace hX
  have hw : IsWeakEquivalence (mapFixedPoints (G := G) (toInvSpace X)) :=
    CobordismLow.isWeakEquivalence_equivariantPostcomp
      (fun _ p => smulApp_universalSpace_injective G p) _ hc
  obtain ⟨e, rfl⟩ := exists_mapFixedPoints_ι_eq G (isStable_invSpace G) e h
  obtain ⟨c, hc⟩ := hw.bijective_mapπ₀.2 (SSet.π₀.mk e)
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
  refine (isInvertible_congr_of_π₀_mk_eq (kanComplex_fixedPointLevels G hX) ?_).1
    (isInvertible_degenerate (fixedPointLevels G X) y)
  exact congrArg (SSet.mapπ₀ (mapFixedPoints (G := G) (invSpace X).ι)) hc

/-- The invertible arrows of homotopy fixed points are those with invertible underlying arrows. -/
theorem isInvertible_fixedPointLevels_iff (hX : ∀ m : ℕ, SSet.KanComplex (X _⦋m⦌))
    (hc : IsWeakEquivalence (toInvSpace X)) (e : ((fixedPointLevels G X) _⦋1⦌) _⦋0⦌) :
    IsInvertible (fixedPointLevels G X) e ↔
      ∀ (c : SimplexCategoryᵒᵖ) (b : op ⦋0⦌ ⟶ c) (p : (universalSpace G).obj c),
        e.1.app c b p ∈ (invSpace X).obj c := by
  refine ⟨fun h c b p i => ?_, isInvertible_of_forall_mem G hX hc e⟩
  let x := (universalSpace G).map (SimplexCategory.const ⦋0⦌ c.unop i).op p
  refine (congrArg (IsInvertible X) ?_).mp (h.map (fixedPointLevels.evalAt G X x))
  refine Eq.trans ?_ (ihom_app_map e.1 b (SimplexCategory.const ⦋0⦌ c.unop i).op p)
  refine congrArg₂ (fun b p => e.1.app (op ⦋0⦌) b p)
    (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)) ?_
  exact (congrArg (fun θ => (universalSpace G).map (Quiver.Hom.op θ) x) (Subsingleton.elim
    (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _))).trans ((universalSpace G).map_id_apply _ x)

/-- The invertible arrows of homotopy fixed points are the homotopy fixed points of the invertible
arrows. -/
theorem mem_invSpace_fixedPointLevels_iff (hX : ∀ m : ℕ, SSet.KanComplex (X _⦋m⦌))
    (hc : IsWeakEquivalence (toInvSpace X)) {n : SimplexCategoryᵒᵖ}
    (s : ((fixedPointLevels G X) _⦋1⦌).obj n) : s ∈ (invSpace (fixedPointLevels G X)).obj n ↔
      ∀ (c : SimplexCategoryᵒᵖ) (b : n ⟶ c) (p : (universalSpace G).obj c),
        s.1.app c b p ∈ (invSpace X).obj c := by
  refine (forall_congr' fun i => isInvertible_fixedPointLevels_iff G hX hc _).trans
    ⟨fun h c b p i => ?_, fun h i c b p => h c _ p⟩
  have := isInvertible_of_mem_invSpace (h (b.unop.toOrderHom i) (op ⦋0⦌) (𝟙 _)
    ((universalSpace G).map (SimplexCategory.const ⦋0⦌ c.unop i).op p))
  refine (congrArg (IsInvertible X) ?_).mp this
  refine Eq.trans ?_ (ihom_app_map s.1 b (SimplexCategory.const ⦋0⦌ c.unop i).op p)
  exact congrArg (fun b => s.1.app (op ⦋0⦌) b _)
    ((Category.comp_id (SimplexCategory.const ⦋0⦌ n.unop (b.unop.toOrderHom i)).op).trans
      (Quiver.Hom.unop_inj (SimplexCategory.const_comp _ b.unop i).symm))

/-- **Homotopy fixed points of complete simplicial spaces are complete.** -/
theorem isWeakEquivalence_toInvSpace_fixedPointLevels (hX : ∀ m : ℕ, SSet.KanComplex (X _⦋m⦌))
    (hc : IsWeakEquivalence (toInvSpace X)) :
    IsWeakEquivalence (toInvSpace (fixedPointLevels G X)) := by
  let _ := (isStable_invSpace G (X := X)).modObj
  have := (isStable_invSpace G (X := X)).isModHom_ι
  have := isModHom_toInvSpace G (X := X)
  have := hX 0
  have := kanComplex_invSpace hX
  have hw : IsWeakEquivalence (mapFixedPoints (G := G) (toInvSpace X)) :=
    CobordismLow.isWeakEquivalence_equivariantPostcomp
      (fun _ p => smulApp_universalSpace_injective G p) _ hc
  let j : homotopyFixedPoints G (invSpace X : SSet.{u}) ⟶
      (invSpace (fixedPointLevels G X) : SSet.{u}) :=
    SSet.Subcomplex.lift (mapFixedPoints (G := G) (invSpace X).ι) <| by
      rintro n _ ⟨s, rfl⟩
      exact (mem_invSpace_fixedPointLevels_iff G hX hc _).2 fun c b p => (s.1.app c b p).2
  have h (n : SimplexCategoryᵒᵖ) : IsIso (j.app n) := (isIso_iff_bijective _).2 ⟨fun s s' h =>
    Subtype.ext <| Functor.functorHom_ext fun c b => ConcreteCategory.hom_ext _ _ fun p =>
      Subtype.ext (congrArg (fun t => t.1.1.app c b p) h), fun s => by
    obtain ⟨a, ha⟩ := exists_mapFixedPoints_ι_eq G (isStable_invSpace G) s.1
      ((mem_invSpace_fixedPointLevels_iff G hX hc _).1 s.2)
    exact ⟨a, Subtype.ext ha⟩⟩
  have : IsIso j := NatIso.isIso_of_isIso_app _
  exact hw.comp (isWeakEquivalence_of_isIso j)

end HigherCat
