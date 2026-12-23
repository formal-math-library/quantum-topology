import Canon.Lemmas.InfinityCat.CartesianEdgeDual
import Canon.Lemmas.InfinityCat.CoCartesianSectionsRestriction
import Canon.Lemmas.InfinityCat.LocalObjects.Colimits
import Canon.Lemmas.InfinityCat.MarkedDescent.Restriction
import Canon.Lemmas.InfinityCat.PrLDuality.OppositeFamily

/-!
# Extending families of coCartesian and Cartesian sections

A family `A ⊗ W ⟶ X` of maps with parameters in `W` is coCartesian along `A` if its edges over `A`
are coCartesian.  If coCartesian sections descend along a monomorphism `A ⟶ A'` at every parameter,
such families extend from `A` to `A'`, relative to a part of the parameters.  The parameters may be
any simplicial set, as the universal family is one over an infinity-category.

## Main results

* `InfinityCat.exists_coCartesianAlong_extension`
* `InfinityCat.exists_cartesianAlong_extension`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X S A A' W W₀ : SSet.{u}} {q : X ⟶ S}

/-- The edges of a family of maps `A ⟶ X` with parameters in `W` that lie along `A` are
coCartesian. -/
def IsCoCartesianAlong (q : X ⟶ S) (f : A ⊗ W ⟶ X) : Prop :=
  ∀ (e : A _⦋1⦌) (w : W _⦋0⦌), IsCoCartesianEdge q (f.app _ (e, W.σ 0 w))

/-- The edges of a family of maps `A ⟶ X` with parameters in `W` that lie along `A` are
Cartesian. -/
def IsCartesianAlong (q : X ⟶ S) (f : A ⊗ W ⟶ X) : Prop :=
  ∀ (e : A _⦋1⦌) (w : W _⦋0⦌), SSet.IsCartesianEdge q (f.app _ (e, W.σ 0 w))

/-- The edge along `A` of an opposite family. -/
theorem opFamily_app_σ (f : A ⊗ W ⟶ X) (e : A _⦋1⦌) (w : W _⦋0⦌) :
    (opFamily f).app _ ((opObjEquiv.symm e, W.op.σ 0 (opObjEquiv.symm w)) : (A.op ⊗ W.op) _⦋1⦌) =
      opObjEquiv.symm (f.app _ (e, W.σ 0 w)) := by
  refine congrArg (fun z => opObjEquiv.symm (f.app _ (e, z))) ?_
  rw [op_σ]
  rfl

/-- The edges along `A` are Cartesian exactly when those of the opposite family are
coCartesian. -/
theorem isCoCartesianAlong_opFamily_iff {f : A ⊗ W ⟶ X} :
    IsCoCartesianAlong (opFunctor.map q) (opFamily f) ↔ IsCartesianAlong q f := by
  refine ⟨fun h e w => ?_, fun h e w => ?_⟩
  · rw [isCartesianEdge_iff_isCoCartesianEdge_op, ← opFamily_app_σ]
    exact h _ _
  · obtain ⟨e, rfl⟩ := opObjEquiv.symm.surjective e
    obtain ⟨w, rfl⟩ := opObjEquiv.symm.surjective w
    have := h e w
    rw [isCartesianEdge_iff_isCoCartesianEdge_op, ← opFamily_app_σ] at this
    exact this

/-- **Families of coCartesian sections extend along a monomorphism along which sections descend at
every parameter**, relative to a part of the parameters. -/
theorem exists_coCartesianAlong_extension [Quasicategory S] (hq : IsCoCartesianFibration q)
    (i : A ⟶ A') [Mono i] (j : W₀ ⟶ W) [Mono j] (g : A' ⊗ W ⟶ S)
    (h : ∀ w : W _⦋0⦌, MarkedPair.Descends q (MarkedPair.baseAt g w) i) {u : A ⊗ W ⟶ X}
    {u₀ : A' ⊗ W₀ ⟶ X} (hagree : A ◁ j ≫ u = i ▷ _ ≫ u₀)
    (hu : u ≫ q = i ▷ W ≫ g) (hu₀ : u₀ ≫ q = A' ◁ j ≫ g) (eu : IsCoCartesianAlong q u)
    (eu₀ : IsCoCartesianAlong q u₀) :
    ∃ G : A' ⊗ W ⟶ X, G ≫ q = g ∧ IsCoCartesianAlong q G ∧ i ▷ W ≫ G = u ∧ A' ◁ j ≫ G = u₀ := by
  -- the family over all maps to the base along which sections descend
  let P : Set (((ihom A').obj S) _⦋0⦌) :=
    {v | MarkedPair.Descends q ((homVertexEquiv A' S).symm v) i}
  let D := fullSubcomplex ((ihom A').obj S) P
  have : Quasicategory (D : SSet.{u}) := quasicategory_fullSubcomplex P
  let ev : A' ⊗ (D : SSet.{u}) ⟶ S := MonoidalClosed.uncurry D.ι
  have hev : ∀ z : (D : SSet.{u}) _⦋0⦌, lift (𝟙 A') (SSet.const z) ≫ ev =
      (homVertexEquiv A' S).symm z.1 := fun z =>
    (homVertexEquiv_symm_app_eq_lift_comp_uncurry D.ι z).symm
  let c : W ⟶ (D : SSet.{u}) := Subcomplex.lift (MonoidalClosed.curry g)
    (range_le_fullSubcomplex _ fun w => by
      change MarkedPair.Descends q ((homVertexEquiv A' S).symm _) i
      rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, MonoidalClosed.uncurry_curry]
      exact h w)
  have hc : A' ◁ c ≫ ev = g := by
    rw [← MonoidalClosed.uncurry_natural_left, Subcomplex.lift_ι, MonoidalClosed.uncurry_curry]
  let K := Subcomplex.range i
  have hR := rlp_coCartesianSectionsRestrict (K := K) (g := ev) hq fun z => by
    rw [hev]
    exact MarkedPair.extends_iff_isStablyExtendable.1 ((MarkedPair.descends_iff_extends hq).1
      ((vertex_mem_fullSubcomplex_iff _).1 z.2))
  -- the two given families
  let ρ : (K : SSet.{u}) ⟶ A := inv (Subcomplex.toRange i)
  have hρ : ρ ≫ i = K.ι := by
    rw [← cancel_epi (Subcomplex.toRange i), IsIso.hom_inv_id_assoc]
    exact (Subcomplex.toRange_ι i).symm
  obtain ⟨a, ha, hac⟩ := exists_hom_coCartesianSections (g := ev) u₀ (j ≫ c)
    (by rw [hu₀, MonoidalCategory.whiskerLeft_comp, Category.assoc, hc]) eu₀
  obtain ⟨b, hb, hbc⟩ := exists_hom_coCartesianSections (g := K.ι ▷ _ ≫ ev) (ρ ▷ W ≫ u) c
    (by rw [Category.assoc, hu, ← comp_whiskerRight_assoc, hρ, whisker_exchange_assoc, hc])
    fun e w => eu (ρ.app _ e) w
  have sq : CommSq a j (coCartesianSectionsRestrict q ev K.ι) b := ⟨by
    refine coCartesianSections_hom_ext ?_ ?_
    · rw [uncurry_comp_coCartesianSectionsRestrict, ha, Category.assoc,
        MonoidalClosed.uncurry_natural_left, hb, whisker_exchange_assoc, hagree,
        ← comp_whiskerRight_assoc, hρ]
    · rw [Category.assoc, coCartesianSectionsRestrict_proj, Category.assoc, hbc]
      exact hac⟩
  have := hR j (MorphismProperty.monomorphisms.infer_property j)
  let G := MonoidalClosed.uncurry (sq.lift ≫ (coCartesianSections q ev).ι ≫ fst _ _)
  have hlc : sq.lift ≫ coCartesianSectionsProj q ev = c := by
    rw [← coCartesianSectionsRestrict_proj q ev K.ι, reassoc_of% sq.fac_right]
    exact hbc
  refine ⟨G, ?_, fun e w => isCoCartesianEdge_uncurry_coCartesianSections sq.lift e w, ?_, ?_⟩
  · refine (uncurry_coCartesianSections_comp sq.lift).trans ?_
    rw [← hc]
    exact congrArg (A' ◁ · ≫ ev) hlc
  · have e := uncurry_comp_coCartesianSectionsRestrict K.ι sq.lift
    rw [sq.fac_right, hb] at e
    have e' := congrArg (Subcomplex.toRange i ▷ W ≫ ·) e
    simp only [← comp_whiskerRight_assoc, ρ, IsIso.hom_inv_id, id_whiskerRight,
      Category.id_comp] at e'
    rw [e']
    exact congrArg (· ▷ W ≫ G) (Subcomplex.toRange_ι i).symm
  · rw [← MonoidalClosed.uncurry_natural_left, sq.fac_left_assoc, ha]

/-- **Families of Cartesian sections extend along a monomorphism along which sections descend at
every parameter**, relative to a part of the parameters. -/
theorem exists_cartesianAlong_extension [Quasicategory S]
    (hq : IsCoCartesianFibration (opFunctor.map q))
    (i : A ⟶ A') [Mono i] (j : W₀ ⟶ W) [Mono j] (g : A' ⊗ W ⟶ S)
    (h : ∀ w : W _⦋0⦌, MarkedPair.Descends (opFunctor.map q)
      (opFunctor.map (MarkedPair.baseAt g w)) (opFunctor.map i)) {u : A ⊗ W ⟶ X}
    {u₀ : A' ⊗ W₀ ⟶ X} (hagree : A ◁ j ≫ u = i ▷ _ ≫ u₀)
    (hu : u ≫ q = i ▷ W ≫ g) (hu₀ : u₀ ≫ q = A' ◁ j ≫ g) (eu : IsCartesianAlong q u)
    (eu₀ : IsCartesianAlong q u₀) :
    ∃ G : A' ⊗ W ⟶ X, G ≫ q = g ∧ IsCartesianAlong q G ∧ i ▷ W ≫ G = u ∧ A' ◁ j ≫ G = u₀ := by
  have : Quasicategory S.op := SSet.JoyalHorn.quasicategory_op
  have : Mono (opFunctor.map i) := inferInstanceAs (Mono (opEquivalence.functor.map i))
  have : Mono (opFunctor.map j) := inferInstanceAs (Mono (opEquivalence.functor.map j))
  have hcomp : ∀ {B V Y Z : SSet.{u}} (f : B ⊗ V ⟶ Y) (p : Y ⟶ Z),
      opFamily f ≫ opFunctor.map p = opFamily (f ≫ p) := fun f p => by
    rw [opFamily, opFamily, Functor.map_comp, Category.assoc]
  obtain ⟨G', hG, hGe, hGi, hGj⟩ := exists_coCartesianAlong_extension hq (opFunctor.map i)
    (opFunctor.map j) (opFamily g) (u := opFamily u) (u₀ := opFamily u₀)
    (fun w => by
      obtain ⟨w, rfl⟩ := opObjEquiv.symm.surjective w
      have := h w
      rw [MarkedPair.baseAt, ← memberAt, ← memberAt_opFamily] at this
      exact this)
    (congrArg opFamily hagree) ((hcomp u q).trans (congrArg opFamily hu))
    ((hcomp u₀ q).trans (congrArg opFamily hu₀)) (isCoCartesianAlong_opFamily_iff.2 eu)
    (isCoCartesianAlong_opFamily_iff.2 eu₀)
  obtain ⟨G, rfl⟩ := exists_opFamily_eq G'
  exact ⟨G, opFamily_injective ((hcomp G q).symm.trans hG), isCoCartesianAlong_opFamily_iff.1 hGe,
    opFamily_injective hGi, opFamily_injective hGj⟩

end InfinityCat
