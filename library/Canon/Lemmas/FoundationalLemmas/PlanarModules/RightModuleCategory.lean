import Canon.AlgebraicTopology.Quasicategory.Enriched.Lurie.Module
import Canon.Lemmas.FoundationalLemmas.PlanarModules.RightModules

/-!
# `RM` as a generalized non-symmetric ∞-operad

The category `RM` of the simplices `(0, 1, …, 1)` and `(1, …, 1)` of `Δ¹` is closed under inert
maps of `Δᵒᵖ`, and a simplex of `Δ¹` is determined by its vertices. Hence its projection to
`Δᵒᵖ` is a generalized non-symmetric ∞-operad.

## Main results

* `FoundationalLemmas.PlanarModules.isGeneralizedNonSymmetricOperad_planarRMProj`.
-/

open CategoryTheory Limits Simplicial Opposite SimplexCategory

noncomputable section

namespace FoundationalLemmas.PlanarModules

/-- The place `i` of `[n]` as an object of `G_{[n]/}`. -/
def placeObj {n : ℕ} (i : Fin (n + 1)) : ElementaryUnder n :=
  StructuredArrow.mk (Y := (⟨⟨op ⦋0⦌⟩, zero_le_one⟩ : ElementaryOp))
    ⟨(SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op, ⟨i, fun j => by fin_cases j; rfl⟩⟩

/-- The morphism of `G_{[n]/}` from the cell `j` to its end `j + e`, for `e` equal to `0` or
`1`. -/
def endHom {n : ℕ} (j : Fin n) (e : Fin 2) (i : Fin (n + 1)) (h : (i : ℕ) = (j : ℕ) + e) :
    cellObj j ⟶ placeObj i :=
  StructuredArrow.homMk
    (ObjectProperty.homMk ⟨(SimplexCategory.const ⦋0⦌ ⦋1⦌ e).op,
      ⟨e, fun l => by fin_cases l; rfl⟩⟩)
    (by
      apply WideSubcategory.hom_ext
      refine Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l =>
        Fin.ext ?_)))
      change ((SimplexCategory.mkOfSucc j).toOrderHom e : ℕ) = i
      rw [h]
      fin_cases e <;> rfl)

/-- A simplex of `Δ¹` moved to an object equal to its own. -/
abbrev simplexOver (X : SSet.PlanarRM) {b : SimplexCategoryᵒᵖ} (h : X.obj.1 = b) :
    (Δ[1] : SSet.{0}).obj b :=
  (Δ[1] : SSet.{0}).map (eqToHom h) X.obj.2

/-- An object of `RM` moved to an object of `Δᵒᵖ` equal to its own is the same object. -/
theorem mk_simplexOver (X : SSet.PlanarRM) {b : SimplexCategoryᵒᵖ} (h : X.obj.1 = b) :
    Functor.elementsMk (Δ[1] : SSet.{0}) b (simplexOver X h) = X.obj := by
  subst h
  rw [simplexOver, eqToHom_refl, Functor.map_id_apply]
  rfl

/-- Along a morphism of `RM` lying over a conjugate of `ψ`, the simplex of the source goes to the
simplex of the target. -/
theorem map_simplexOver {X Y : SSet.PlanarRM} (f : X ⟶ Y) {b b' : SimplexCategoryᵒᵖ}
    (hX : X.obj.1 = b) (hY : Y.obj.1 = b') (ψ : b ⟶ b')
    (h : f.hom.1 = eqToHom hX ≫ ψ ≫ eqToHom hY.symm) :
    (Δ[1] : SSet.{0}).map ψ (simplexOver X hX) = simplexOver Y hY := by
  subst hX hY
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at h
  subst h
  simp only [simplexOver, eqToHom_refl, Functor.map_id_apply]
  exact f.hom.2

/-- Two simplices of `Δ¹` on the point of a cone over `p_{[n]}` agree when their images along all
legs do. -/
theorem simplex_eq_of_legs {n : ℕ} {E : WithInitial (ElementaryUnder n) ⥤ SimplexCategoryᵒᵖ}
    (hE : E = elementaryCone n) (u v : (Δ[1] : SSet.{0}).obj (E.obj WithInitial.star))
    (h : ∀ k, (Δ[1] : SSet.{0}).map (E.map (WithInitial.homTo k)) u =
      (Δ[1] : SSet.{0}).map (E.map (WithInitial.homTo k)) v) : u = v := by
  subst hE
  exact SSet.stdSimplex.ext _ _ fun i => congrArg
    (fun s => (SSet.stdSimplex.objEquiv s).toOrderHom (0 : Fin 1)) (h (placeObj (n := n) i))

/-- The simplices of `RM` are closed under inert maps. -/
theorem isPlanarRMObject_map_of_isInert (X : SSet.PlanarRM) {b : SimplexCategoryᵒᵖ}
    (w : X.obj.1 ⟶ b) (hw : SimplexCategory.IsInert w.unop) :
    SSet.IsPlanarRMObject
      (Functor.elementsMk (Δ[1] : SSet.{0}) b ((Δ[1] : SSet.{0}).map w X.obj.2)) := by
  obtain ⟨c, hc, hwc⟩ := hw
  intro j hj
  change places X.obj (w.unop.toOrderHom j) = 1
  refine X.property _ fun h0 => hj (Fin.ext ?_)
  rw [hwc] at h0
  have h1 : (j : ℕ) + c = 0 := congrArg Fin.val h0
  change (j : ℕ) = 0
  omega

/-- Inert maps have coCartesian lifts in `RM`. -/
theorem hasInertLifts_rmForget : HasInertLifts rmForget := fun X _ w hw =>
  ⟨⟨_, isPlanarRMObject_map_of_isInert X w hw⟩, rfl,
    ObjectProperty.homMk (CategoryOfElements.homMk _ _ w rfl), (Category.comp_id w).symm,
    isCocartesianEdge_edge_planarRM _⟩

/-- A family of objects of `RM` over `G_{[n]/}` comes from a simplex `(0, 1, …, 1)` or
`(1, …, 1)` over `[n]`. -/
theorem extendsToCones_rmForget : ExtendsToCones rmForget := by
  intro n D hD _
  have hb : ∀ k, (D.obj k).obj.1 = (elementaryCone n).obj (WithInitial.of k) :=
    fun k => Functor.congr_obj hD k
  let y : ∀ k, (Δ[1] : SSet.{0}).obj ((elementaryCone n).obj (WithInitial.of k)) :=
    fun k => simplexOver (D.obj k) (hb k)
  have hyRM : ∀ k, SSet.IsPlanarRMObject
      (Functor.elementsMk (Δ[1] : SSet.{0}) _ (y k)) := fun k => by
    rw [show Functor.elementsMk (Δ[1] : SSet.{0}) _ (y k) = (D.obj k).obj from
      mk_simplexOver _ _]
    exact (D.obj k).property
  have hy : ∀ {k k' : ElementaryUnder n} (f : k ⟶ k'),
      (Δ[1] : SSet.{0}).map ((elementaryCone n).map (WithInitial.incl.map f)) (y k) = y k' :=
    fun f => map_simplexOver (D.map f) _ _ _ (Functor.congr_hom hD f)
  let value : Fin (n + 1) → Fin 2 := fun i =>
    (SSet.stdSimplex.objEquiv (y (placeObj i))).toOrderHom (0 : Fin 1)
  have hend : ∀ (j : Fin n) (e : Fin 2) (i : Fin (n + 1)), (i : ℕ) = (j : ℕ) + e →
      (SSet.stdSimplex.objEquiv (y (cellObj j))).toOrderHom e = value i := fun j e i h =>
    congrArg (fun s => (SSet.stdSimplex.objEquiv s).toOrderHom (0 : Fin 1))
      (hy (endHom j e i h))
  have hmono : Monotone value := Fin.monotone_iff_le_succ.2 fun j => by
    rw [← hend j 0 j.castSucc rfl, ← hend j 1 j.succ rfl]
    exact (SSet.stdSimplex.objEquiv (y (cellObj j))).toOrderHom.monotone (Fin.zero_le _)
  let x : (Δ[1] : SSet.{0}) _⦋n⦌ := SSet.stdSimplex.objMk ⟨value, hmono⟩
  have hxRM : SSet.IsPlanarRMObject (Functor.elementsMk (Δ[1] : SSet.{0}) (op ⦋n⦌) x) := by
    intro i hi
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi
    change value j.succ = 1
    rw [← hend j 1 j.succ rfl]
    exact hyRM (cellObj j) (1 : Fin 2) Fin.zero_ne_one.symm
  have hleg : ∀ k, (Δ[1] : SSet.{0}).map (leg k) x = y k := by
    intro k
    refine SSet.stdSimplex.ext _ _ fun i => ?_
    obtain ⟨⟨⟨⟩⟩, ⟨⟨⟨b⟩⟩, hble⟩, ⟨w, hw⟩⟩ := k
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, b = ⦋m⦌ := ⟨b.len, rfl⟩
    obtain ⟨c, hc⟩ := hw
    have hlast : c + m < n + 1 :=
      lt_of_eq_of_lt (hc (Fin.last m)).symm (w.unop.toOrderHom (Fin.last m)).isLt
    change Fin (m + 1) at i
    change value (w.unop.toOrderHom i) = _
    obtain rfl | rfl : m = 0 ∨ m = 1 := by
      have h : m ≤ 1 := hble
      omega
    · obtain rfl : w = (SimplexCategory.const ⦋0⦌ ⦋n⦌ ⟨c, by omega⟩).op :=
        Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l =>
          Fin.ext ((hc l).trans (by fin_cases l; rfl)))))
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      rfl
    · obtain rfl : w = (SimplexCategory.mkOfSucc (⟨c, by omega⟩ : Fin n)).op :=
        Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l =>
          Fin.ext ((hc l).trans (by fin_cases l <;> rfl)))))
      exact (hend ⟨c, by omega⟩ i _ (hc i)).symm
  let val : ∀ w, (Δ[1] : SSet.{0}).obj ((elementaryCone n).obj w) := fun w =>
    match w with
    | .star => x
    | .of k => y k
  have hprop : ∀ w, SSet.IsPlanarRMObject
      (Functor.elementsMk (Δ[1] : SSet.{0}) _ (val w)) := fun w =>
    match w with
    | .star => hxRM
    | .of k => hyRM k
  have hval : ∀ {a b : WithInitial (ElementaryUnder n)} (f : a ⟶ b),
      (Δ[1] : SSet.{0}).map ((elementaryCone n).map f) (val a) = val b := by
    rintro (_ | _) (_ | _) f
    · exact hy f
    · exact f.elim
    · rw [Subsingleton.elim f (WithInitial.homTo _)]
      exact hleg _
    · rw [Subsingleton.elim f (𝟙 _), CategoryTheory.Functor.map_id, Functor.map_id_apply]
  exact ⟨
    { obj := fun w => ⟨Functor.elementsMk _ _ (val w), hprop w⟩
      map := fun f =>
        ObjectProperty.homMk (CategoryOfElements.homMk _ _ ((elementaryCone n).map f) (hval f))
      map_id := fun _ => ObjectProperty.hom_ext _ (Subtype.ext ((elementaryCone n).map_id _))
      map_comp := fun f g =>
        ObjectProperty.hom_ext _ (Subtype.ext ((elementaryCone n).map_comp f g)) },
    rfl, fun k => ObjectProperty.FullSubcategory.ext (mk_simplexOver (D.obj k) (hb k)),
    fun _ _ _ => isCocartesianEdge_edge_planarRM _⟩

/-- In `RM` the legs of a cone over `p_{[n]}` detect the morphisms into its point. -/
theorem detectsLiftsByLegs_rmForget : DetectsLiftsByLegs rmForget := by
  intro n C hC _ X w hlift
  refine ⟨ObjectProperty.homMk (CategoryOfElements.homMk _ _ w
    (simplex_eq_of_legs hC _ _ fun k => ?_)), rfl⟩
  obtain ⟨g, hg⟩ := hlift k
  have h := g.hom.2
  rw [show g.hom.1 = w ≫ (C ⋙ rmForget).map (WithInitial.homTo k) from hg] at h
  exact ((ConcreteCategory.congr_hom ((Δ[1] : SSet.{0}).map_comp w
    ((C ⋙ rmForget).map (WithInitial.homTo k))) X.obj.2).symm.trans h).trans
      (C.map (WithInitial.homTo k)).hom.2.symm

/-- The projection `RM → Δᵒᵖ` is a generalized non-symmetric ∞-operad. -/
theorem isGeneralizedNonSymmetricOperad_planarRMProj :
    SSet.IsGeneralizedNonSymmetricOperad SSet.planarRMProj.{0} :=
  isGeneralizedNonSymmetricOperad_liftedNerveMap (π := rmForget) hasInertLifts_rmForget
    extendsToCones_rmForget detectsLiftsByLegs_rmForget

end FoundationalLemmas.PlanarModules
