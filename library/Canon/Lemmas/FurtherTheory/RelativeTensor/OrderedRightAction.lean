import Canon.Lemmas.FurtherTheory.RelativeTensor.RightTensored
import Canon.Lemmas.FurtherTheory.StableRelativeTensor.OrderedBarEnds
import Canon.Lemmas.InfinityCat.OrderedAction
import Canon.Lemmas.InfinityCat.OrderedActionBar

/-!
# An ordered monoid acting on itself from the right

The right action of an ordered monoid `G` on itself, `(x, a) ↦ x * a`, is a left action of the
reverse of the monoidal category of `G`, and its only action functor is the product.

## Main results

* `FurtherTheory.OrderedRightAction.isLeftTensored`
* `FurtherTheory.OrderedRightAction.app_of_isActionFunctor`: its action functors.
* `FurtherTheory.OrderedRightAction.not_isActionFunctor_rightProj`: it is no action from the left.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace FurtherTheory.OrderedRightAction

open InfinityCat InfinityCat.MonoidBar FurtherTheory.StableRelativeTensor.OrderedBar
open InfinityCat.OrderedAction (level map_eq_of_isIso fibrePt fibreVal fibrePt_fibreVal
  fibreVal_fibrePt fibrePt_val pushMap_fibrePt scalar exists_scalar)

section Isofibration

variable {B : Type u} [Category.{0} B] {F F' : B ⥤ PartOrd.{u}}

/-- The map of ordered elements of a natural transformation is an isofibration. -/
theorem isIsofibration_mapFunctor (α : F ⟶ F') :
    InfinityCat.IsIsofibration (nerveMap (OrderedElements.mapFunctor α)) := by
  refine ⟨inferInstance, inferInstance, innerFibration_nerveMap _, fun x y f hf => ?_⟩
  obtain ⟨⟨b, v⟩, rfl⟩ := ComposableArrows.mk₀_surjective x
  obtain ⟨⟨b', g'⟩, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨w, hfw⟩ : ∃ w : (⟨b, α.app b v⟩ : OrderedElements F') ⟶ ⟨b', g'⟩,
      f.edge = ComposableArrows.mk₁ w := by
    refine ⟨nerve.homEquiv (Edge.mk f.edge (f.src_eq.trans (ComposableArrows.ext₀ rfl))
      f.tgt_eq : (nerve _).Edge (nerveEquiv.symm _) (nerveEquiv.symm _)), ?_⟩
    exact (congrArg Edge.edge (nerve.homEquiv.symm_apply_apply _)).symm
  have : IsIso w := by
    have := (nerve.nonempty_invStruct_iff f).1 hf
    rwa [hfw] at this
  have hg : F'.map w.1 (α.app b v) = g' := map_eq_of_isIso w
  obtain ⟨⟨w', hw'⟩, hid, hid'⟩ := this
  have h1 : w.1 ≫ w' = 𝟙 b := congrArg Subtype.val hid
  have h2 : w' ≫ w.1 = 𝟙 b' := congrArg Subtype.val hid'
  let z : OrderedElements F := ⟨b', F.map w.1 v⟩
  let e : (⟨b, v⟩ : OrderedElements F) ⟶ z := ⟨w.1, le_rfl⟩
  have hback : F.map w' z.val ≤ v := by
    refine le_of_eq ((OrderedElements.map_map_apply _ _ _ _).trans ?_)
    rw [h1, CategoryTheory.Functor.map_id]
    rfl
  have : IsIso e := ⟨⟨w', hback⟩, Subtype.ext h1, Subtype.ext h2⟩
  refine ⟨nerveEquiv.symm z, nerve.edgeMk e, nerve.nonempty_invStruct_edgeMk e, ?_⟩
  rw [hfw]
  refine (nerveMap_app_mk₁ _ _).trans ?_
  have key : ∀ (c : F'.obj b') (_ : c = g')
      (v' : (⟨b, α.app b v⟩ : OrderedElements F') ⟶ ⟨b', c⟩),
      v'.1 = w.1 → ComposableArrows.mk₁ v' = ComposableArrows.mk₁ w := by
    rintro _ rfl v' hv'
    rw [Subtype.ext hv']
  exact key (α.app b' (F.map w.1 v))
    ((congrArg (fun φ : F.obj b ⟶ F'.obj b' => φ v) (α.naturality w.1)).trans hg)
    ((OrderedElements.mapFunctor α).map e) rfl

end Isofibration

variable (G : Type u) [Monoid G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]

/-- Forgetting the marked entry, as a transformation. -/
def forgetTrans : rightFunctor G ⟶ orderedBarFunctor G where
  app _ := PartOrd.ofHom ⟨Prod.fst, fun _ _ h => h.1⟩
  naturality _ _ _ := rfl

/-- The projection of the right action is an isofibration. -/
theorem isIsofibration_rightProj : InfinityCat.IsIsofibration (rightProj G) :=
  isIsofibration_mapFunctor (forgetTrans G)

/-- The inclusion of the first vertex of `[k]`. -/
abbrev firstHom (k : ℕ) : level.{u} k ⟶ level 0 :=
  Quiver.Hom.op (X := DeltaN.of fun _ => ⦋0⦌) (Y := DeltaN.of fun _ => ⦋k⦌)
    fun _ => SimplexCategory.const ⦋0⦌ ⦋k⦌ 0

/-- The functor of the inclusion of the first vertex keeps the marked entry. -/
theorem map_firstHom (k : ℕ) (x : (Fin k → G) × G) :
    ((rightFunctor G).map (firstHom.{u} k) x).2 = x.2 := by
  change x.2 * segProd x.1 0 0 = x.2
  rw [segProd_self, mul_one]

/-- A family and a marked element. -/
def splitFunctor (k : ℕ) : OrderedElements.Fibre (rightFunctor G) (level.{u} k) ⥤
    OrderedElements.Fibre (orderedBarFunctor G) (level.{u} k) ×
      OrderedElements.Fibre (rightFunctor G) (level.{u} 0) :=
  Functor.prod' { obj := fun x => ⟨x.val.1⟩, map := fun h => ⟨h.down.1⟩ }
    (OrderedElements.pushFunctor (rightFunctor G) (firstHom.{u} k))

/-- A family with a marked element. -/
def pairFunctor (k : ℕ) : OrderedElements.Fibre (orderedBarFunctor G) (level.{u} k) ×
      OrderedElements.Fibre (rightFunctor G) (level.{u} 0) ⥤
    OrderedElements.Fibre (rightFunctor G) (level.{u} k) where
  obj x := ⟨(x.1.val, x.2.val.2)⟩
  map h := ⟨⟨h.1.down, h.2.down.2⟩⟩

/-- The fibre of the right action over `[k]`. -/
abbrev rightFibre (k : ℕ) : SSet.{u} :=
  fibre (nerveMap (OrderedElements.π (rightFunctor G))) (nerveEquiv.symm (level.{u} k))

/-- The fibre of the monoidal category over `[k]`. -/
abbrev barFibre (k : ℕ) : SSet.{u} :=
  fibre (orderedBarProj G) (nerveEquiv.symm (level.{u} k))

/-- The family of an object over `[k]`. -/
noncomputable def familyMap (k : ℕ) : rightFibre G k ⟶ barFibre G k :=
  fibreMap (p := nerveMap (OrderedElements.π (rightFunctor G))) (q := orderedBarProj G)
    (rightProj G) rfl _

/-- **The Segal condition**: an object over `[k]` is a family with a marked entry. -/
theorem segal_isIso (k : ℕ) :
    IsIso (lift (familyMap G k)
      (OrderedElements.pushMap (rightFunctor G) (firstHom.{u} k))) := by
  have : Quiver.IsThin (OrderedElements.Fibre (orderedBarFunctor G) (level.{u} k) ×
      OrderedElements.Fibre (rightFunctor G) (level.{u} 0)) := fun _ _ =>
    ⟨fun a b => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
  have h1 : IsIso (nerveMap (splitFunctor G k)) := by
    refine ⟨nerveMap (pairFunctor G k), nerve_hom_ext_of_isThin fun v => ?_,
      nerve_hom_ext_of_isThin fun v => ?_⟩
    · refine ComposableArrows.ext₀ (OrderedElements.Fibre.ext ?_)
      exact Prod.ext rfl (map_firstHom G k _)
    · refine ComposableArrows.ext₀ (Prod.ext rfl (OrderedElements.Fibre.ext ?_))
      exact Prod.ext (funext fun i => i.elim0) (map_firstHom G k _)
  have key : (OrderedElements.fibreIso (rightFunctor G) (level.{u} k)).hom ≫
      lift (familyMap G k) (OrderedElements.pushMap (rightFunctor G) (firstHom.{u} k)) =
      nerveMap (splitFunctor G k) ≫ (nerveProdIso _ _).hom ≫
        ((OrderedElements.fibreIso (orderedBarFunctor G) (level.{u} k)).hom ⊗ₘ
          (OrderedElements.fibreIso (rightFunctor G) (level.{u} 0)).hom) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · refine (cancel_mono (Subcomplex.ι _)).1 ?_
      simp only [Category.assoc, lift_fst]
      rfl
    · simp only [Category.assoc, lift_snd, OrderedElements.pushMap,
        Iso.hom_inv_id_assoc]
      rfl
  have h3 : IsIso ((OrderedElements.fibreIso (rightFunctor G) (level.{u} k)).hom ≫
      lift (familyMap G k) (OrderedElements.pushMap (rightFunctor G) (firstHom.{u} k))) :=
    key ▸ @IsIso.comp_isIso _ _ _ _ _ _ _ h1 (@IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance
      ((tensorIso (OrderedElements.fibreIso (orderedBarFunctor G) (level.{u} k))
        (OrderedElements.fibreIso (rightFunctor G) (level.{u} 0))).isIso_hom))
  exact IsIso.of_isIso_comp_left (OrderedElements.fibreIso (rightFunctor G) (level.{u} k)).hom _

/-- **The right action of an ordered monoid on itself** is a left action of the reverse of its
monoidal category. -/
theorem isLeftTensored : IsLeftTensored (reversedMonoidal (orderedBarProj G)) (rightProj G) := by
  refine RightTensored.isLeftTensored_reversedMonoidal (isDeltaMonoidal_orderedBarProj G)
    (isIsofibration_rightProj G)
    (OrderedElements.isCoCartesianFibration_nerveMap_π (rightFunctor G))
    (isCoCartesianEdge_rightProj G) fun k =>
      ⟨OrderedElements.pushMap (rightFunctor G) (firstHom.{u} k),
        OrderedElements.isAssociatedFunctor_pushMap (rightFunctor G) _, ?_⟩
  have := segal_isIso G k
  exact @isEquivalence_of_isIso _ _ _ this (@quasicategory_fibre _ _ _
    (OrderedElements.isCoCartesianFibration_nerveMap_π (rightFunctor G)).1 _)

/-- The map of a family that is coCartesian over the inclusion of the last vertex multiplies the
marked entry by the scalars. -/
theorem map_lastHom_one (x : (Fin 1 → G) × G) :
    ((rightFunctor G).map (InfinityCat.OrderedAction.endHom.{u} 0) x).2 = x.2 * x.1 0 := by
  change x.2 * segProd x.1 0 1 = x.2 * x.1 0
  rw [segProd_succ _ 0 Nat.one_pos]
  rfl

/-- The functor of the inclusion of the first vertex of `[1]` keeps the marked entry. -/
theorem map_firstHom_one (x : (Fin 1 → G) × G) :
    ((rightFunctor G).map (InfinityCat.OrderedAction.endHom.{u} 1) x).2 = x.2 := by
  change x.2 * segProd x.1 0 0 = x.2
  rw [segProd_self, mul_one]

variable {G} in
/-- **The action functors of the right action** send a scalar `g` and `x` to `x * g`. -/
theorem app_of_isActionFunctor
    {T : (deltaUnderlying 1 (reversedMonoidal (orderedBarProj G)) : SSet.{u}) ⊗
      (tensoredUnderlying (reversedMonoidal (orderedBarProj G)) (rightProj G) : SSet.{u}) ⟶
        tensoredUnderlying (reversedMonoidal (orderedBarProj G)) (rightProj G)}
    (hT : IsActionFunctor (reversedMonoidal (orderedBarProj G)) (rightProj G) T) :
    ∃ (a : (deltaUnderlying 1 (reversedMonoidal (orderedBarProj G)) : SSet.{u}) ≅
        (deltaUnderlying 1 (orderedBarProj G) : SSet.{u}))
      (e : (tensoredUnderlying (reversedMonoidal (orderedBarProj G)) (rightProj G) : SSet.{u}) ≅
        (tensoredUnderlying (orderedBarProj G) (rightProj G) : SSet.{u})),
      ∀ g x : G, ((a.inv ⊗ₘ e.inv) ≫ T ≫ e.hom).app _ (scalar G g, firstPt G x) =
        firstPt G (x * g) := by
  obtain ⟨a, e, H, F, D, -, -, hH, hF, hD, h⟩ :=
    RightTensored.exists_of_isActionFunctor_reversedMonoidal hT
  refine ⟨a, e, fun g x => ?_⟩
  have h' := InfinityCat.OrderedAction.eq_of_areNaturallyEquivalent (F := rightFunctor G)
    (b := level.{u} 0) h
  let v : (rightFunctor G).obj (level.{u} 1) := (fun _ => g, x)
  have h₁ := congrArg (fun φ => φ.app (op ⦋0⦌) (fibrePt (rightFunctor G) (level.{u} 1) v)) h'
  have hD' : D.app _ (fibrePt (rightFunctor G) (level.{u} 1) v) = firstPt G (x * g) :=
    (InfinityCat.OrderedAction.app_fibrePt hD v).trans (congrArg (fibrePt _ _)
      (Prod.ext (funext fun i => i.elim0) (map_lastHom_one G v)))
  have hF' : F.app _ (fibrePt (rightFunctor G) (level.{u} 1) v) = firstPt G x :=
    (InfinityCat.OrderedAction.app_fibrePt hF v).trans (congrArg (fibrePt _ _)
      (Prod.ext (funext fun i => i.elim0) (map_firstHom_one G v)))
  have hH' : H.app _ (fibrePt (rightFunctor G) (level.{u} 1) v) = scalar G g := Subtype.ext <|
    (congrArg (fun φ => φ.app (op ⦋0⦌) (fibrePt (rightFunctor G) (level.{u} 1) v)) hH).trans
      (((congrArg ((rightProj G).app (op ⦋0⦌)) (fibrePt_val v)).trans
        (ComposableArrows.ext₀ rfl)).trans (fibrePt_val (F := orderedBarFunctor G) v.1).symm)
  rw [← hD', ← hF', ← hH']
  exact h₁.symm

variable {G} in
/-- The action from the right is no action from the left: an action functor would recover `x` from
`x * a`. -/
theorem not_isActionFunctor_rightProj {a x x' : G} (hx : x ≠ x') (h : x * a = x' * a)
    (T : (deltaUnderlying 1 (orderedBarProj G) : SSet.{u}) ⊗
      (tensoredUnderlying (orderedBarProj G) (rightProj G) : SSet.{u}) ⟶
        tensoredUnderlying (orderedBarProj G) (rightProj G)) :
    ¬ IsActionFunctor (orderedBarProj G) (rightProj G) T := by
  rintro ⟨F, D, hF, hD, e⟩
  have h' := InfinityCat.OrderedAction.eq_of_areNaturallyEquivalent (F := rightFunctor G)
    (b := level.{u} 0) e
  have key (y : G) : firstPt G y = T.app _ (scalar G a, firstPt G (y * a)) := by
    let v : (rightFunctor G).obj (level.{u} 1) := (fun _ => a, y)
    have h₁ := congrArg (fun φ => φ.app (op ⦋0⦌) (fibrePt (rightFunctor G) (level.{u} 1) v)) h'
    have hD' : D.app _ (fibrePt (rightFunctor G) (level.{u} 1) v) = firstPt G y :=
      (InfinityCat.OrderedAction.app_fibrePt hD v).trans (congrArg (fibrePt _ _)
        (Prod.ext (funext fun i => i.elim0) (map_firstHom_one G v)))
    have hF' : F.app _ (fibrePt (rightFunctor G) (level.{u} 1) v) = firstPt G (y * a) :=
      (InfinityCat.OrderedAction.app_fibrePt hF v).trans (congrArg (fibrePt _ _)
        (Prod.ext (funext fun i => i.elim0) (map_lastHom_one G v)))
    have hH' : (familyMap G 1).app _ (fibrePt (rightFunctor G) (level.{u} 1) v) = scalar G a :=
      Subtype.ext <| (congrArg ((rightProj G).app (op ⦋0⦌)) (fibrePt_val v)).trans
        ((ComposableArrows.ext₀ rfl).trans (fibrePt_val (F := orderedBarFunctor G) v.1).symm)
    rw [← hD', ← hF', ← hH']
    exact h₁
  have hxx : firstPt G x = firstPt G x' := by rw [key x, key x', h]
  exact hx (nerveEquiv.symm.injective ((firstIso_inv_app G x).symm.trans
    ((congrArg ((firstIso G).inv.app (op ⦋0⦌)) hxx).trans (firstIso_inv_app G x'))))

end FurtherTheory.OrderedRightAction
