import Canon.Bridge.Proofs.FactorizationHomology.StandardAlgebra.Algebra
import Canon.InfinityCat.CommutativeAlgebraObject

/-!
# Comodules as a commutative algebra object

The proofs record the symmetric monoidal structure of the comodules over a commutative Hopf algebra
by a map `FactorizationHomology.Bridge.stdMap` of simplicial sets, from the nerve of a category of
families of finite sets to the total space of the presentable linear categories. A pointed finite
set `{*, 1, …, n}` is a family of `n` points. Read on the pointed finite sets, the map is a
commutative algebra object in the official sense: its object is the category of comodules, and its
multiplication is their tensor product.

## Main definitions

* `Published2.Links.FactorizationHomology.pointFamilies`: pointed finite sets as families of points.

## Main results

* `Published2.Links.FactorizationHomology.isCommutativeAlgebraObject_stdMap`
* `Published2.Links.FactorizationHomology.stdMap_pointNerve_mul`,
  `Published2.Links.FactorizationHomology.stdMap_pointNerve_unit`: its multiplication and its unit.
-/

universe w

open CategoryTheory Simplicial Opposite PrTensor PrTensor.PrOp.Fam
open _root_.InfinityCat _root_.FactorizationHomology.Bridge

noncomputable section

namespace Published2.Links.FactorizationHomology

/-- The family of `n` points. For `n ≤ 3` it is the standard object, at which the value of the map
of the proofs consists of comodules. -/
def pointTag (n : ℕ) : Tagged.{w} :=
  match n with
  | 0 => stdTag 0
  | 1 => stdTag 1
  | 2 => stdTag 2
  | 3 => stdTag 3
  | n + 4 => Sum.inl (stdComp (n + 4))

/-- The sets of the family of `n` points. -/
theorem tagComp_pointTag (n : ℕ) : tagComp.{w} (pointTag n) = stdComp n :=
  match n with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | _ + 4 => rfl

/-- The morphism of families of points of a pointed map. -/
def pointHom {a b : ℕ} (α : Fin a → Option (Fin b)) : stdComp.{w} a ⟶ stdComp b :=
  ⟨α, fun _ _ _ _ => PUnit.unit⟩

/-- Pointed finite sets as families of points. -/
def pointFamilies : FinPtd.{w + 2} ⥤ Tagged.{w} where
  obj n := pointTag n.card
  map {a b} α := InducedCategory.homMk (eqToHom (tagComp_pointTag a.card) ≫ pointHom α ≫
    eqToHom (tagComp_pointTag b.card).symm)
  map_id a := InducedCategory.hom_ext (by
    have : pointHom.{w} (𝟙 a : a ⟶ a) = 𝟙 _ := CompFam.Hom.ext rfl fun _ _ _ _ _ => rfl
    simp [this])
  map_comp {a b c} α β := InducedCategory.hom_ext (by
    have : pointHom.{w} (α ≫ β) = pointHom α ≫ pointHom β :=
      CompFam.Hom.ext rfl fun _ _ _ _ _ => rfl
    simp [this])

/-- The number of members of a family of points. -/
theorem card_pointTag (n : ℕ) : (tagComp.{w} (pointTag n)).card = n :=
  congrArg CompFam.card (tagComp_pointTag n)

/-- The map of indices of a morphism of families of points. -/
theorem index_pointFamilies {a b : FinPtd.{w + 2}} (α : a ⟶ b)
    (i : Fin (tagComp.{w} (pointTag a.card)).card) :
    (pointFamilies.{w}.map α).hom.index i =
      (α (Fin.cast (card_pointTag a.card) i)).map (Fin.cast (card_pointTag b.card).symm) := by
  have key : ∀ {X Y : CompFam.{w}} (hX : X = stdComp a.card) (hY : Y = stdComp b.card)
      (i : Fin X.card), (eqToHom hX ≫ pointHom α ≫ eqToHom hY.symm).index i =
        (α (Fin.cast (congrArg CompFam.card hX) i)).map
          (Fin.cast (congrArg CompFam.card hY).symm) := by
    rintro _ _ rfl rfl i
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact (Option.map_id_apply (x := α i)).symm
  exact key (tagComp_pointTag a.card) (tagComp_pointTag b.card) i

/-- Pointed finite sets as families of points, on nerves. -/
def pointNerve : NFin.{w + 2} ⟶ nerve Tagged.{w} where
  app _ := ↾fun s => s ⋙ pointFamilies
  naturality _ _ _ := rfl

/-- The edge of families of points of a pointed map. -/
theorem pointNerve_mk₁ {a b : FinPtd.{w + 2}} (α : a ⟶ b) :
    pointNerve.{w}.app (op ⦋1⦌) (ComposableArrows.mk₁ α) =
      ComposableArrows.mk₁ (pointFamilies.map α) :=
  ComposableArrows.ext₁ rfl rfl
    (Eq.trans rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

variable (k : Type w) [Field k] (H : Type w) [CommRing H] [HopfAlgebra k H]

/-- The value of the map from the pointed finite sets at a pointed map. -/
theorem stdMap_pointNerve {a b : FinPtd.{w + 2}} (α : a ⟶ b) :
    (pointNerve.{w} ≫ stdMap k H).app (op ⦋1⦌) (ComposableArrows.mk₁ α) =
      PrOp.edge (stdStrict k H (pointFamilies.map α)).1 :=
  (congrArg ((stdMap k H).app (op ⦋1⦌)) (pointNerve_mk₁ α)).trans
    ((stdPseudo k H).toHom_app_mk₁ (stdChoice k H) (pointFamilies.map α))

/-- The map from the pointed finite sets is a section. -/
theorem pointNerve_comp_stdMap_comp_proj :
    (pointNerve.{w} ≫ stdMap k H) ≫ PrOp.proj k = 𝟙 NFin.{w + 2} := by
  refine nerve_hom_ext_edges fun e => ?_
  obtain ⟨a, b, α, rfl⟩ : ∃ (a b : FinPtd.{w + 2}) (α : a ⟶ b), e = ComposableArrows.mk₁ α :=
    ⟨_, _, ComposableArrows.hom e, (ComposableArrows.mk₁_hom e).symm⟩
  refine ((congrArg ((PrOp.proj k).app _) (stdMap_pointNerve k H α)).trans
    (PrOp.proj_app_edge _)).trans ?_
  refine mk₁_finPtd_eq _ _ ((card_stdValue k H _).trans (card_pointTag a.card))
    ((card_stdValue k H _).trans (card_pointTag b.card)) fun i => ?_
  refine (index_stdStrict k H (pointFamilies.map α) i).trans ?_
  refine (congrArg (Option.map _) (index_pointFamilies α _)).trans ?_
  exact Option.map_map _ _ _

/-- Inert maps go to morphisms of families with bijective fibres. -/
theorem isFibreBijective_pointFamilies {a b : FinPtd.{w + 2}} {α : a ⟶ b}
    (hα : FinPtd.IsInert α) : IsFibreBijective (pointFamilies.{w}.map α).hom := by
  have key : ∀ {X Y : CompFam.{w}} (hX : X = stdComp a.card) (hY : Y = stdComp b.card),
      IsFibreBijective (eqToHom hX ≫ pointHom α ≫ eqToHom hY.symm) := by
    rintro _ _ rfl rfl ⟨j, ⟨⟩⟩
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    obtain ⟨i, hi, hu⟩ := hα j
    refine ⟨⟨i, PUnit.unit⟩, ⟨hi, rfl⟩, ?_⟩
    rintro ⟨i', ⟨⟩⟩ ⟨hi', -⟩
    obtain rfl := hu i' hi'
    rfl
  exact key (tagComp_pointTag a.card) (tagComp_pointTag b.card)

/-- The value at the map from two points to one is the tensor product of comodules. -/
theorem stdMap_pointNerve_mul : (pointNerve.{w} ≫ stdMap k H).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (X₀ := FinPtd.of 2) (X₁ := FinPtd.of 1) fun _ => some 0) =
    PrOp.edge (tensorHom (comodPr k H) (isCocontinuousMultilinear_comodTensor k H)) := by
  have h : pointFamilies.{w}.map (X := FinPtd.of 2) (Y := FinPtd.of 1) (fun _ => some 0) = mulM :=
    (eq_stdMor (n := 2) (m := 1) _).trans
      (congrArg stdMor (funext fun i =>
        index_pointFamilies (a := FinPtd.of 2) (b := FinPtd.of 1) _ i))
  exact (congrArg ((stdMap k H).app (op ⦋1⦌)) ((pointNerve_mk₁ _).trans
    (congrArg ComposableArrows.mk₁ h))).trans
      ((stdPseudo k H).toHom_app_mk₁_of_eq (stdChoice k H) (stdStrict_mulM k H))

/-- The value at the map from no point to one is the unit comodule. -/
theorem stdMap_pointNerve_unit : (pointNerve.{w} ≫ stdMap k H).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (X₀ := FinPtd.of 0) (X₁ := FinPtd.of 1) fun i => i.elim0) =
    PrOp.edge (unitHom (comodPr k H)) := by
  have h : pointFamilies.{w}.map (X := FinPtd.of 0) (Y := FinPtd.of 1) (fun i => i.elim0) = unitM :=
    (eq_stdMor (n := 0) (m := 1) _).trans (congrArg stdMor (funext fun i => i.elim0))
  exact (congrArg ((stdMap k H).app (op ⦋1⦌)) ((pointNerve_mk₁ _).trans
    (congrArg ComposableArrows.mk₁ h))).trans (stdMap_unit k H)

/-- **Comodules are a commutative algebra object**: for every commutative Hopf algebra over a field,
the map of the proofs, read on the pointed finite sets, is a commutative algebra object of the
presentable linear categories with their tensor product. -/
theorem isCommutativeAlgebraObject_stdMap :
    SymmetricMonoidalInfinityCategory.IsCommutativeAlgebraObject
      ⟨PrOp.{w} k, PrOp.proj k, isSymmetricMonoidal_proj k⟩ (pointNerve.{w} ≫ stdMap k H) := by
  refine ⟨pointNerve_comp_stdMap_comp_proj k H, fun e he => ?_⟩
  obtain ⟨a, b, α, rfl⟩ : ∃ (a b : FinPtd.{w + 2}) (α : a ⟶ b), e = ComposableArrows.mk₁ α :=
    ⟨_, _, ComposableArrows.hom e, (ComposableArrows.mk₁_hom e).symm⟩
  rw [stdMap_pointNerve]
  exact (isUniversalHom_stdStrict k H (pointFamilies.map α)
    (isFibreBijective_pointFamilies he)).isCoCartesianEdge

end Published2.Links.FactorizationHomology

end
