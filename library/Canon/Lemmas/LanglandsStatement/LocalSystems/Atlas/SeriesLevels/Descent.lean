import Canon.Lemmas.InfinityCat.TowerDescent
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.SeriesLevels.Index

/-!
# Descent from the levels of the series resolution

Under a point `z` the levels `(z, m)` form a tower that is coreflective among the levels, among
the points and among the points under the chart `t` that receive a map from `z`: a map exists
exactly from the order given by the displacement on, and is then unique.  Hence left fibrations
are local along the nerves of the projection to the points and of the thickenings of each offset,
and along their products with any simplicial set: restriction of sections to the levels is an
equivalence.

## Main results

* `LanglandsStatement.FormalLine.isLocalOver_nerveMap_levelPoint`
* `LanglandsStatement.FormalLine.isLocalOver_nerveMap_levelThickening`
* `LanglandsStatement.FormalLine.isLocalOver_whiskerRight_levelPoint`
* `LanglandsStatement.FormalLine.isLocalOver_whiskerRight_levelThickening`
-/

noncomputable section

open CategoryTheory Opposite MonoidalCategory SSet InfinityCat

namespace LanglandsStatement.FormalLine

open DerivedGeometry.DeRhamLine

universe u

/-- A functor from the orders is a left adjoint as soon as, for every object, maps from its
values are unique and exist exactly from some order on. -/
theorem isLeftAdjoint_of_forall_exists_le {D : Type (u + 1)} [Category.{u + 1} D]
    (F : AsSmall.{u + 1, 0, 0} ℕᵒᵖ ⥤ D) (hsub : ∀ n X, Subsingleton (F.obj n ⟶ X))
    (h : ∀ X, ∃ m₀, ∀ m, Nonempty (F.obj (AsSmall.up.obj (op m)) ⟶ X) ↔ m₀ ≤ m) :
    F.IsLeftAdjoint := by
  suffices ∀ X, Limits.HasTerminal (CostructuredArrow F X) from
    isLeftAdjoint_of_costructuredArrowTerminals F
  intro X
  obtain ⟨m₀, hm₀⟩ := h X
  refine TowerDescent.hasTerminal_costructuredArrow F X (R := AsSmall.up.obj (op m₀))
    (fun n =>
      { toFun := fun g =>
          AsSmall.up.map (homOfLE ((hm₀ (AsSmall.down.obj n).unop).1 ⟨g⟩)).op
        invFun := fun g =>
          ((hm₀ (AsSmall.down.obj n).unop).2 (AsSmall.down.map g).unop.le).some
        left_inv := fun _ => (hsub n X).elim _ _
        right_inv := fun _ => ULift.ext _ _ (Subsingleton.elim _ _) })
    fun _ _ => ULift.ext _ _ (Subsingleton.elim _ _)

variable {k : Type u} [CommRing k] {Q : ObjectProperty (LinePoint k)}
  {J : Q.FullSubcategory ⥤ Type u}

/-- The levels of a point, under it. -/
def levelTower (z : SheetsOf J) :
    AsSmall.{u + 1, 0, 0} ℕᵒᵖ ⥤ StructuredArrow z (levelPoint J) where
  obj n := StructuredArrow.mk (Y := SeriesLevel.mk z (AsSmall.down.obj n).unop) (𝟙 z)
  map f := StructuredArrow.homMk
    ⟨𝟙 z, (AsSmall.down.map f).unop.le,
      (congrArg (· ^ _) ((congrArg shift ((sheetsIncl J).map_id z)).trans (shift_id _))).trans
        (zero_pow (Nat.succ_ne_zero _))⟩
    (Category.id_comp _)
  map_id _ := StructuredArrow.ext _ _ (SeriesLevel.hom_ext rfl)
  map_comp _ _ := StructuredArrow.ext _ _ (SeriesLevel.hom_ext (Category.id_comp _).symm)

/-- The levels of a point are coreflective among the levels under it. -/
theorem isLeftAdjoint_levelTower (z : SheetsOf J) : (levelTower z).IsLeftAdjoint := by
  refine isLeftAdjoint_of_forall_exists_le _ (fun n X => ⟨fun g g' => ?_⟩) fun X => ?_
  · exact StructuredArrow.ext _ _ (SeriesLevel.hom_ext (((Category.id_comp _).symm.trans
      (StructuredArrow.w g)).trans ((StructuredArrow.w g').symm.trans (Category.id_comp _))))
  · refine ⟨X.right.order + (nilpotencyClass (shift ((sheetsIncl J).map
        (X.hom : z ⟶ X.right.point))) - 1), fun m =>
      ⟨fun ⟨g⟩ => ?_, fun hm => ?_⟩⟩
    · have hg : g.right.hom = X.hom := (Category.id_comp _).symm.trans (StructuredArrow.w g)
      have hp : shift ((sheetsIncl J).map X.hom) ^ (m - X.right.order + 1) = 0 := by
        rw [← hg]; exact g.right.pow_eq_zero
      have hle : X.right.order ≤ m := SeriesLevel.Hom.le g.right
      have : nilpotencyClass (shift ((sheetsIncl J).map X.hom)) ≤ m - X.right.order + 1 :=
        Nat.sInf_le hp
      omega
    · exact ⟨StructuredArrow.homMk ⟨X.hom, show X.right.order ≤ m by omega,
        pow_eq_zero_of_le (show nilpotencyClass (shift ((sheetsIncl J).map (X.hom :
          z ⟶ X.right.point))) ≤ m - X.right.order + 1 by omega)
          (pow_nilpotencyClass (isNilpotent_shift _))⟩ (Category.id_comp _)⟩

/-- The levels of a point are coreflective among the points under it. -/
theorem isLeftAdjoint_levelTower_point (z : SheetsOf J) :
    (levelTower z ⋙ TowerDescent.outArrows.{u + 1, u + 1} (levelPoint J) (levelPoint J) (𝟭 _)
      (levelPoint J).rightUnitor.inv z).IsLeftAdjoint := by
  refine isLeftAdjoint_of_forall_exists_le _ (fun n X => ⟨fun g g' => ?_⟩) fun X =>
    ⟨0, fun m => iff_of_true ?_ m.zero_le⟩
  · have hw := (StructuredArrow.w g).trans (StructuredArrow.w g').symm
    exact StructuredArrow.ext _ _ (((cancel_epi (𝟙 z ≫ 𝟙 z)).1 hw))
  · exact ⟨StructuredArrow.homMk X.hom
      ((congrArg (· ≫ X.hom) (Category.id_comp (𝟙 z))).trans (Category.id_comp _))⟩

variable (t : SheetsOf J) (hQ : ∀ z, Q z → ∀ m, Q (z.thickening m))
  {p : ∀ (z : SheetsOf J) (m : ℕ), t ⟶ thickPoint hQ z m}
  (hp : ∀ z m, ((sheetsIncl J).map (p z m)).toAlgHom (coord k ((sheetsIncl J).obj t).alg) =
    coord k (((sheetsIncl J).obj z).thickening m).alg)
  (hext : ∀ {w : SheetsOf J} (f g : t ⟶ w),
    ((sheetsIncl J).map f).toAlgHom (coord k ((sheetsIncl J).obj t).alg) =
      ((sheetsIncl J).map g).toAlgHom (coord k ((sheetsIncl J).obj t).alg) → f = g)

/-- The levels of a point are coreflective among the points under it and the chart. -/
theorem isLeftAdjoint_levelTower_thickening (z : SheetsOf J) (i : ℕ) :
    (levelTower z ⋙ TowerDescent.outArrows.{u + 1, u + 1} (levelThickening t hQ hp hext i) 
      (levelPoint J)
      (Under.forget t) (levelToThick t hQ hp hext i) z).IsLeftAdjoint := by
  refine isLeftAdjoint_of_forall_exists_le _ (fun n X => ⟨fun g g' => ?_⟩) fun X => ?_
  · refine StructuredArrow.ext _ _ (Under.UnderMorphism.ext (thickPoint_hom_ext t hQ hp ?_
      ((Under.w g.right).trans (Under.w g'.right).symm)))
    exact ((congrArg (· ≫ _) (Category.id_comp _)).symm.trans (StructuredArrow.w g)).trans
      ((StructuredArrow.w g').symm.trans (congrArg (· ≫ _) (Category.id_comp _)))
  · let g₀ : t ⟶ X.right.right := X.right.hom
    let f₀ : z ⟶ X.right.right := X.hom
    let δ := sheetAlgHom g₀ (coord k (sheetAlg t)) - sheetAlgHom f₀ (coord k (sheetAlg z))
    have hδ : IsNilpotent δ := by
      rw [show δ = (sheetAlgHom g₀ (coord k (sheetAlg t)) -
          coord k (sheetAlg X.right.right)) - (sheetAlgHom f₀ (coord k (sheetAlg z)) -
          coord k (sheetAlg X.right.right)) from (sub_sub_sub_cancel_right _ _ _).symm]
      exact (Commute.all _ _).isNilpotent_sub ((sheetsIncl J).map g₀).isNilpotent
        ((sheetsIncl J).map f₀).isNilpotent
    refine ⟨nilpotencyClass δ - i, fun m => ⟨fun ⟨g⟩ => ?_, fun hm => ?_⟩⟩
    · let e : thickPoint hQ z (m + i) ⟶ X.right.right := g.right.right
      have h₁ : toThickPoint hQ z (m + i) ≫ e = f₀ :=
        (congrArg (· ≫ e) (Category.id_comp _)).symm.trans (StructuredArrow.w g)
      have h₂ : p z (m + i) ≫ e = g₀ := Under.w g.right
      have hd : δ = sheetAlgHom e (shift (((sheetsIncl J).obj z).toThickening (m + i))) := by
        refine Eq.trans ?_ (map_sub (sheetAlgHom e) _ _).symm
        refine congrArg₂ (· - ·) ?_ ?_
        · exact (AlgHom.congr_fun (congrArg sheetAlgHom h₂.symm) _).trans
            (congrArg (sheetAlgHom e) (hp z (m + i)))
        · exact AlgHom.congr_fun (congrArg sheetAlgHom h₁.symm) _
      have h0 : δ ^ (m + i) = 0 := by
        rw [hd]
        exact (map_pow _ _ _).symm.trans ((congrArg _
          ((congrArg (· ^ (m + i)) (shift_toThickening _ _)).trans Thickening.eps_pow)).trans
            (map_zero _))
      have : nilpotencyClass δ ≤ m + i := Nat.sInf_le h0
      omega
    · obtain ⟨e, h₁, h₂⟩ := exists_thickPoint_hom t hQ hp hext (m := m + i) f₀ g₀
        (pow_eq_zero_of_le (show nilpotencyClass δ ≤ m + i by omega) (pow_nilpotencyClass hδ))
      exact ⟨StructuredArrow.homMk (Under.homMk e h₂)
        ((congrArg (· ≫ e) (Category.id_comp _)).trans h₁)⟩

variable {B : SSet.{u + 1}} [Quasicategory B] {W : Over B} (hW : leftFibrations W.hom)

include hW in
/-- Left fibrations are local along the projection of the levels to the points. -/
theorem isLocalOver_nerveMap_levelPoint (w : nerve (SheetsOf J) ⟶ B) :
    IsLocalOver W (nerveMap (levelPoint J)) w :=
  TowerDescent.isLocalOver_nerveMap.{u + 1, u + 1} _ _ (𝟭 _) (levelPoint J).rightUnitor.inv hW
    (fun z => ⟨_, _, levelTower z, isLeftAdjoint_levelTower z,
      isLeftAdjoint_levelTower_point z⟩) w

include hW in
/-- Left fibrations are local along the products of the projection to the points. -/
theorem isLocalOver_whiskerRight_levelPoint {Y : SSet.{u + 1}}
    (G : nerve (SheetsOf J) ⊗ Y ⟶ B) : IsLocalOver W (nerveMap (levelPoint J) ▷ Y) G :=
  TowerDescent.isLocalOver_whiskerRight_nerveMap.{u + 1, u + 1} _ _ (𝟭 _)
    (levelPoint J).rightUnitor.inv hW
    (fun z => ⟨_, _, levelTower z, isLeftAdjoint_levelTower z,
      isLeftAdjoint_levelTower_point z⟩) G

include hW in
/-- Left fibrations are local along the thickenings of each offset. -/
theorem isLocalOver_nerveMap_levelThickening (i : ℕ) (w : nerve (Under t) ⟶ B) :
    IsLocalOver W (nerveMap (levelThickening t hQ hp hext i)) w :=
  TowerDescent.isLocalOver_nerveMap.{u + 1, u + 1} _ _ (Under.forget t)
    (levelToThick t hQ hp hext i) hW
    (fun z => ⟨_, _, levelTower z, isLeftAdjoint_levelTower z,
      isLeftAdjoint_levelTower_thickening t hQ hp hext z i⟩) w

include hW in
/-- Left fibrations are local along the products of the thickenings of each offset. -/
theorem isLocalOver_whiskerRight_levelThickening (i : ℕ) {Y : SSet.{u + 1}}
    (G : nerve (Under t) ⊗ Y ⟶ B) :
    IsLocalOver W (nerveMap (levelThickening t hQ hp hext i) ▷ Y) G :=
  TowerDescent.isLocalOver_whiskerRight_nerveMap.{u + 1, u + 1} _ _ (Under.forget t)
    (levelToThick t hQ hp hext i) hW
    (fun z => ⟨_, _, levelTower z, isLeftAdjoint_levelTower z,
      isLeftAdjoint_levelTower_thickening t hQ hp hext z i⟩) G

end LanglandsStatement.FormalLine

end
