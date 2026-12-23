import Canon.InfinityCat.PowerFunctor
import Canon.Lemmas.FurtherTheory.AugmentedCechNerve.DiscreteCone
import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.DiscreteCoconeLifting
import Canon.Lemmas.InfinityCat.KanExtension.RightUnique
import Canon.Lemmas.InfinityCat.Monadicity.InvertibleArrows
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.Opposite
import Canon.Lemmas.InfinityCat.Stable.SquareDuality

/-!
# Power functors are unique up to natural equivalence

The objects of finite sets under the point and a given finite set are the points of the set.  So
a power functor in a quasicategory is a right Kan extension from the point, and two power
functors of one object are naturally equivalent: after a replacement they agree at the point
(Lurie, *Higher topos theory*, Proposition 4.3.2.15).

## Main results

* `FurtherTheory.AugmentedCechNerve.isRightKanExtension_of_isPowerFunctor`: power functors are
  right Kan extensions.
* `FurtherTheory.AugmentedCechNerve.areNaturallyEquivalent_of_isPowerFunctor`: their uniqueness.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open CobordismGeneral.Localisation FintypeCat InfinityCat InfinityCat.KanExtension

noncomputable section

namespace FurtherTheory.AugmentedCechNerve

/-- An invertible homotopy, with the interval as the first factor, is a natural equivalence of
its ends. -/
theorem areNaturallyEquivalent_atEnd {Z X : SSet.{u}} (H : Δ[1] ⊗ Z ⟶ X)
    (hH : ∀ z, Nonempty (Edge.mk' (component H z)).InvStruct) :
    AreNaturallyEquivalent (atEnd 0 H) (atEnd 1 H) := by
  refine ⟨lift (snd _ _) (fst _ _) ≫ H, ?_, ?_, fun z => ?_⟩
  · ext d x
    rfl
  · ext d x
    rfl
  · obtain ⟨I⟩ := hH z
    refine isInvertibleEdge_of_edge_eq (f := Edge.mk' (component H z)) ?_
      ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩
    exact congrArg SSet.yonedaEquiv (by ext d x; rfl)

/-- The objects of `Fin` with one element. -/
abbrev IsPoint (a : Skeleton.{u}ᵒᵖ) : Prop := a = op (Skeleton.mk 1)

/-- The objects over the set with `n` elements that lie under the point. -/
abbrev PointsBelow (n : ℕ) : Type u :=
  Below (fun a : Skeleton.{u}ᵒᵖᵒᵖ => IsPoint a.unop) (op (op (Skeleton.mk n)))

instance (n : ℕ) : Quiver.IsThin (PointsBelow.{u} n) := fun k k' => ⟨fun f g => by
  refine CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ ?_)
  obtain ⟨⟨a, ha⟩, _, q⟩ := k
  obtain ⟨⟨a', ha'⟩, _, q'⟩ := k'
  obtain rfl : a = op (op (Skeleton.mk 1)) := congrArg op ha
  obtain rfl : a' = op (op (Skeleton.mk 1)) := congrArg op ha'
  refine Quiver.Hom.unop_inj (Quiver.Hom.unop_inj (funext fun i => ULift.ext _ _ ?_))
  exact Subsingleton.elim (α := Fin 1) _ _⟩

/-- The objects under the point have no arrows but identities. -/
theorem pointsBelow_eq_of_hom {n : ℕ} {k k' : PointsBelow.{u} n} (f : k ⟶ k') : k = k' := by
  obtain ⟨⟨a, ha⟩, ⟨⟨⟩⟩, q⟩ := k
  obtain ⟨⟨a', ha'⟩, ⟨⟨⟩⟩, q'⟩ := k'
  obtain rfl : a = op (op (Skeleton.mk 1)) := congrArg op ha
  obtain rfl : a' = op (op (Skeleton.mk 1)) := congrArg op ha'
  have hf : f.left.hom = 𝟙 (op (op (Skeleton.mk.{u} 1))) :=
    Quiver.Hom.unop_inj (Quiver.Hom.unop_inj (funext fun i => ULift.ext _ _
      (Subsingleton.elim (α := Fin 1) _ _)))
  have hw := CostructuredArrow.w f
  change f.left.hom ≫ q' = q at hw
  rw [hf, Category.id_comp] at hw
  subst hw
  rfl

/-- The point of a finite set as an object under the point. -/
def pointObj (n : ℕ) (i : ULift.{u} (Fin n)) : PointsBelow.{u} n :=
  CostructuredArrow.mk (S := ObjectProperty.ι fun a : Skeleton.{u}ᵒᵖᵒᵖ => IsPoint a.unop)
    (show (ObjectProperty.ι fun a : Skeleton.{u}ᵒᵖᵒᵖ => IsPoint a.unop).obj
      ⟨op (op (Skeleton.mk 1)), rfl⟩ ⟶ op (op (Skeleton.mk n)) from (point n i).op.op)

/-- The point of a finite set given by an object under the point. -/
def pointValue {n : ℕ} (k : PointsBelow.{u} n) : ULift.{u} (Fin n) :=
  (k.hom.unop.unop : ULift.{u} (Fin k.left.obj.unop.unop.len) → ULift.{u} (Fin n))
    ⟨⟨0, (congrArg (fun a : Skeleton.{u}ᵒᵖ => Skeleton.len a.unop) k.left.property).symm ▸
      Nat.one_pos⟩⟩

/-- The objects under the point are the points. -/
theorem pointObj_pointValue {n : ℕ} (k : PointsBelow.{u} n) : pointObj n (pointValue k) = k := by
  obtain ⟨⟨a, ha⟩, ⟨⟨⟩⟩, q⟩ := k
  obtain rfl : a = op (op (Skeleton.mk 1)) := congrArg op ha
  refine congrArg (fun z => CostructuredArrow.mk
    (S := ObjectProperty.ι fun a : Skeleton.{u}ᵒᵖᵒᵖ => IsPoint a.unop)
    (Y := ⟨op (op (Skeleton.mk 1)), rfl⟩) z) ?_
  refine Quiver.Hom.unop_inj (Quiver.Hom.unop_inj (funext fun j => ?_))
  exact congrArg (q.unop.unop : ULift.{u} (Fin 1) → ULift.{u} (Fin n))
    (ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _))

/-- The points of a finite set, as a category. -/
def pointsFunctor (n : ℕ) : Discrete (ULift.{u} (Fin n)) ⥤ PointsBelow.{u} n :=
  Discrete.functor (pointObj n)

/-- The category of the objects under the point is that of the points. -/
def pointsInverse (n : ℕ) : PointsBelow.{u} n ⥤ Discrete (ULift.{u} (Fin n)) where
  obj k := ⟨pointValue k⟩
  map f := eqToHom (congrArg (fun k => (⟨pointValue k⟩ : Discrete (ULift.{u} (Fin n))))
    (pointsBelow_eq_of_hom f))

/-- The nerve of the points. -/
def pointsNerveIso (n : ℕ) : nerve (Discrete (ULift.{u} (Fin n))) ≅ nerve (PointsBelow.{u} n) where
  hom := nerveMap (pointsFunctor n)
  inv := nerveMap (pointsInverse n)
  hom_inv_id := by
    rw [show nerveMap (pointsFunctor n) ≫ nerveMap (pointsInverse n) =
      nerveMap (pointsFunctor n ⋙ pointsInverse n) from rfl,
      show pointsFunctor n ⋙ pointsInverse n = 𝟭 _ from
        CategoryTheory.Functor.ext (fun i => Discrete.ext rfl)
          (fun _ _ _ => Subsingleton.elim _ _)]
    rfl
  inv_hom_id := by
    rw [show nerveMap (pointsInverse n) ≫ nerveMap (pointsFunctor n) =
      nerveMap (pointsInverse n ⋙ pointsFunctor n) from rfl,
      show pointsInverse n ⋙ pointsFunctor n = 𝟭 _ from
        CategoryTheory.Functor.ext
          pointObj_pointValue
          (fun _ _ _ => Subsingleton.elim _ _)]
    rfl

variable {E : SSet.{u}} [Quasicategory E] {c : E _⦋0⦌}
  {F G : nerve Skeleton.{u}ᵒᵖ ⟶ E}

/-- **A power functor is a right Kan extension from the point.** -/
theorem isRightKanExtension_of_isPowerFunctor (hF : IsPowerFunctor c F) :
    IsRightKanExtension (terminal.from E) IsPoint F := by
  rintro ⟨⟨⟨n⟩⟩⟩ -
  have : Quasicategory E.op := SSet.JoyalHorn.quasicategory_op
  refine isColimitOver_of_isColimitCocone_legs pointsBelow_eq_of_hom
    (IsTerminal.isTerminalObj SSet.opFunctor _ terminalIsTerminal) _ ?_
  have hx : ι₁ ≫ legs (K := PointsBelow.{u} n) pointsBelow_eq_of_hom 0 =
      SSet.const apex := by
    ext d x
    refine join_chain_ext fun i => ?_
    rfl
  refine (isColimitCocone_whiskerRight_iff (pointsNerveIso n) _ _ ?_).1 ?_
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hx).trans (const_comp _ _))
  convert hF.2 n using 1
  · refine DiscreteShape.hom_ext fun i => SSet.yonedaEquiv.injective ?_
    refine congrArg (fun z => (opFunctor.map F).app _ z) (opObjEquiv.injective ?_)
    refine ComposableArrows.ext₁ ?_ ?_ ?_
    all_goals rfl
  · exact congrArg (fun z => (opFunctor.map F).app _ z)
      (opObjEquiv.injective (ComposableArrows.ext₀ rfl))

/-- A functor naturally equivalent to a power functor of `c`, with value at the point equivalent
to `c`, is a power functor of `c`. -/
theorem isPowerFunctor_of_areNaturallyEquivalent (hG : IsPowerFunctor c G)
    (h : AreNaturallyEquivalent F G) {e : Edge (F.app (op ⦋0⦌)
      (nerveEquiv.symm (op (Skeleton.mk 1)))) c} (he : IsInvertibleEdge e) :
    IsPowerFunctor c F := by
  refine ⟨⟨e, he⟩, fun n => ?_⟩
  have : Quasicategory E.op := SSet.JoyalHorn.quasicategory_op
  have hx : ι₁ ≫ nerveCocone (pointsCofan.{u} n) ≫ nerveReverse _ =
      SSet.const ((nerveReverse _).app _ (nerveEquiv.symm (Skeleton.mk n))) := by
    exact (ι₁_nerveCocone_assoc _ _).trans (const_comp _ _)
  have key := (IsColimitCocone.comp_iff_of_areNaturallyEquivalent h.op hx).1
  convert key (by
    convert hG.2 n using 1
    · exact Category.assoc _ _ _
    · exact congrArg (fun z => opObjEquiv.symm (G.app (op ⦋0⦌) z)) (ComposableArrows.ext₀ rfl))
    using 1
  · exact (Category.assoc _ _ _).symm
  · exact congrArg (fun z => opObjEquiv.symm (F.app (op ⦋0⦌) z)) (ComposableArrows.ext₀ rfl)

/-- **Two power functors of one object of a quasicategory are naturally equivalent.** -/
theorem areNaturallyEquivalent_of_isPowerFunctor (hF : IsPowerFunctor c F)
    (hG : IsPowerFunctor c G) : AreNaturallyEquivalent F G := by
  obtain ⟨e, he⟩ := hF.1
  obtain ⟨e', he'⟩ := hG.1
  let pt : (nerve Skeleton.{u}ᵒᵖ) _⦋0⦌ := nerveEquiv.symm (op (Skeleton.mk 1))
  have := (isInvertibleEdge_iff_isIso_class e).1 he
  have := (isInvertibleEdge_iff_isIso_class e').1 he'
  obtain ⟨r, hr⟩ := TwoCells.exists_homMk_eq
    (Truncated.HomotopyCategory.homMk e.toTruncated ≫
      inv (Truncated.HomotopyCategory.homMk e'.toTruncated))
  have hri : IsInvertibleEdge r := (isInvertibleEdge_iff_isIso_class r).2 (hr ▸ inferInstance)
  obtain ⟨I⟩ := hri.nonempty_invStruct
  -- move `G` to the value of `F` at the point
  obtain ⟨H, hH, hH₁, hHi⟩ := exists_homotopy_extension (fun _ : PUnit.{1} =>
      SSet.yonedaEquiv.symm pt) (fun _ => fst Δ[1] Δ[0] ≫ SSet.yonedaEquiv.symm r.edge) G
    (fun _ _ l t x y _ => by rfl)
    (fun _ l t x ht => by
      obtain rfl : t = endSimplex l 1 := SSet.stdSimplex.ext _ _ fun m => ht m
      obtain ⟨φ, rfl⟩ : ∃ φ : l.unop ⟶ ⦋0⦌, SSet.stdSimplex.objEquiv.symm φ = x :=
        ⟨SSet.stdSimplex.objEquiv x, Equiv.symm_apply_apply _ _⟩
      obtain rfl : φ = SimplexCategory.const _ ⦋0⦌ 0 := Subsingleton.elim _ _
      refine Eq.trans ?_ (congrArg (G.app l) (yonedaEquiv_symm_app_objEquiv_symm _ _).symm)
      refine Eq.trans ?_ (NatTrans.naturality_apply G _ _).symm
      refine (NatTrans.naturality_apply (SSet.yonedaEquiv.symm r.edge) _ _).trans
        (congrArg (E.map _) ?_)
      exact (congrArg ((SSet.yonedaEquiv.symm r.edge).app (op ⦋0⦌))
        (SSet.stdSimplex.ext _ (SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (0 : Fin 2)))
          fun i => by fin_cases i; rfl)).trans
        ((yonedaEquiv_symm_app_objEquiv_symm _ _).trans r.tgt_eq))
    (fun _ z => ⟨I.ofEq (by
      change r.edge = E.map (𝟙 (op ⦋1⦌)) r.edge
      rw [Functor.map_id_apply])⟩)
  have hG' : AreNaturallyEquivalent (atEnd 0 H) G := by
    have h₁ : atEnd 1 H = G := by
      ext d y
      exact hH₁ d _ y fun _ => rfl
    refine h₁ ▸ areNaturallyEquivalent_atEnd H fun z => ?_
    obtain ⟨J⟩ := hHi z
    exact ⟨J.ofEq rfl⟩
  have hpt : (atEnd 0 H).app _ pt = F.app _ pt := by
    have h := congrArg (fun φ : Δ[1] ⊗ Δ[0] ⟶ E => φ.app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0, SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))) (hH ⟨⟩)
    refine Eq.trans ?_ (h.trans ?_)
    · exact congrArg (H.app _) (Prod.ext rfl (by
        change pt = (SSet.yonedaEquiv.symm pt).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 _))
        exact (Equiv.apply_symm_apply SSet.yonedaEquiv pt).symm))
    · exact (congrArg ((SSet.yonedaEquiv.symm r.edge).app (op ⦋0⦌))
        (SSet.stdSimplex.ext _ (SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (1 : Fin 2)))
          fun i => by fin_cases i; rfl)).trans
        ((yonedaEquiv_symm_app_objEquiv_symm _ _).trans r.src_eq)
  have hF' : IsPowerFunctor c (atEnd 0 H) :=
    isPowerFunctor_of_areNaturallyEquivalent hG hG'
      (e := Edge.mk e.edge (e.src_eq.trans hpt.symm) e.tgt_eq)
      (isInvertibleEdge_of_edge_eq (f := e) rfl he)
  obtain ⟨K, hK₀, hK₁, -, hKi⟩ := exists_invertible_homotopy (P := IsPoint)
    (q := terminal.from E) (v := terminal.from _) (F := F) (F' := atEnd 0 H)
    (terminal.hom_ext _ _) (terminal.hom_ext _ _) (isRightKanExtension_of_isPowerFunctor hF)
    (isRightKanExtension_of_isPowerFunctor hF') fun d x hx => by
      obtain ⟨⟨m⟩⟩ := d
      have e : x = (nerve Skeleton.{u}ᵒᵖ).map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op pt := by
        refine CategoryTheory.Functor.ext (fun i => hx i) fun i j f => ?_
        refine Quiver.Hom.unop_inj (funext fun a => ULift.ext _ _ ?_)
        have hone : Subsingleton (Fin ((x : ComposableArrows _ m).obj i).unop.len) := by
          rw [hx i]
          exact inferInstanceAs (Subsingleton (Fin 1))
        exact hone.elim _ _
      rw [e, NatTrans.naturality_apply, NatTrans.naturality_apply, hpt]
  exact (hK₀ ▸ hK₁ ▸ areNaturallyEquivalent_atEnd K hKi).trans hG'

end FurtherTheory.AugmentedCechNerve
