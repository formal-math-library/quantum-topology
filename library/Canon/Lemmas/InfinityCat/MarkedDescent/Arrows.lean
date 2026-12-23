import Canon.Lemmas.InfinityCat.MarkedArrowExtension
import Canon.Lemmas.InfinityCat.MarkedDescent.Simplices

/-!
# Descent of coCartesian sections from the slices under the objects

Let `K` be a quasicategory, `r : B ⟶ K` and `A` a simplicial subset of `B`.  An object of the
arrow family of `r` is an arrow of `K` with an object of `B` over its end.  The family lies over
`K` by the starts of the arrows, and over a simplex of `K` it retracts onto its part over the
first vertex without moving the objects of `B`, by composition.  So coCartesian sections extend
from `A` to `B` as soon as they do in the part over each vertex `x` of `K`, the pullback of
`A ⊆ B` to the objects under `x`.  For `A` the Čech nerve of a cover this is descent from the
affines (Gaitsgory–Rozenblyum, *A study in derived algebraic geometry*, Chapter 3).

## Main definitions and results

* `InfinityCat.MarkedPair.arrowFamily`, `InfinityCat.MarkedPair.arrowFamily.start`.
* `InfinityCat.MarkedPair.Extends.of_retract`
* `InfinityCat.MarkedPair.exists_deformation_arrowFamily`
* `InfinityCat.MarkedPair.Extends.of_forall_under`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.MarkedPair

variable {X S B Z K : SSet.{u}} {p : X ⟶ S} {v : B ⟶ S}

/-- Extendable pairs pass to retracts. -/
theorem Extends.of_retract {A : B.Subcomplex} (j : B ⟶ Z) (q : Z ⟶ B) (hjq : j ≫ q = 𝟙 B)
    (h : Extends p (q ≫ v) (A.preimage q) ⊤) : Extends p v A ⊤ := by
  refine ⟨le_top, fun T T' f hf => ?_⟩
  have hq : ∀ {Δ} (b : B.obj Δ), q.app Δ (j.app Δ b) = b := fun {Δ} b =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hjq Δ) b
  let f' : (rim (A.preimage q) ⊤ T' : SSet.{u}) ⟶ X :=
    Subcomplex.lift ((rim (A.preimage q) ⊤ T').ι ≫ q ▷ T) (by
      rintro Δ _ ⟨x, rfl⟩
      exact mem_rim.2 ⟨Set.mem_univ _, (mem_rim.1 x.2).2⟩) ≫ f
  obtain ⟨F, hF, hFf⟩ := h.2 T T' f'
    ⟨by rw [Category.assoc, hf.comp]; rfl, fun e he => hf.edge _ he⟩
  let r : (over T (⊤ : B.Subcomplex) : SSet.{u}) ⟶ (over T (⊤ : Z.Subcomplex) : SSet.{u}) :=
    Subcomplex.lift ((over T (⊤ : B.Subcomplex)).ι ≫ j ▷ T) fun _ _ _ => Set.mem_univ _
  refine ⟨r ≫ F, ⟨?_, fun e he => hF.edge _ he⟩, fun Δ x hx => ?_⟩
  · ext Δ x
    exact (hF.app_eq (r.app Δ x)).trans (congrArg (v.app Δ) (hq x.1.1))
  · have hmem : ((j ▷ T).app Δ x) ∈ (rim (A.preimage q) ⊤ T').obj Δ :=
      mem_rim.2 ⟨Set.mem_univ _, (mem_rim.1 hx).2.imp id fun h => by
        change q.app Δ (j.app Δ x.1) ∈ A.obj Δ
        rw [hq]
        exact h⟩
    refine (hFf Δ _ hmem).trans ?_
    exact congrArg (fun w => f.app Δ w) (Subtype.ext (Prod.ext (hq x.1) rfl))

/-- The value of a curried map under evaluation. -/
theorem ev_app_curry {L M W : SSet.{u}} (G : L ⊗ M ⟶ W) {Δ : SimplexCategoryᵒᵖ} (t : L.obj Δ)
    (x : M.obj Δ) :
    ((ihom.ev L).app W).app Δ (t, (MonoidalClosed.curry G).app Δ x) = G.app Δ (t, x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app
    ((MonoidalClosed.uncurry_eq _).symm.trans (MonoidalClosed.uncurry_curry G)) Δ)
    ((t, x) : (L ⊗ M).obj Δ)

/-- The arrows of `K` with an object of `B` over their end. -/
noncomputable def arrowFamily (r : B ⟶ K) : ((ihom (Δ[1] : SSet.{u})).obj K ⊗ B).Subcomplex where
  obj Δ := {x | ((ihom.ev (Δ[1] : SSet.{u})).app K).app Δ
    ((const (stdSimplex.obj₀Equiv.symm 1) : (ihom (Δ[1] : SSet.{u})).obj K ⟶ Δ[1]).app Δ x.1,
      x.1) = r.app Δ x.2}
  map {Δ Δ'} θ x hx := by
    refine (NatTrans.naturality_apply (lift (const (stdSimplex.obj₀Equiv.symm 1))
      (𝟙 ((ihom (Δ[1] : SSet.{u})).obj K)) ≫ (ihom.ev (Δ[1] : SSet.{u})).app K) θ x.1).trans ?_
    exact (congrArg (K.map θ) hx).trans (NatTrans.naturality_apply r θ x.2).symm

namespace arrowFamily

/-- The arrows, as maps out of the cylinder on the family. -/
noncomputable def arrow (r : B ⟶ K) : (Δ[1] : SSet.{u}) ⊗ (arrowFamily r : SSet.{u}) ⟶ K :=
  Δ[1] ◁ ((arrowFamily r).ι ≫ fst _ _) ≫ (ihom.ev (Δ[1] : SSet.{u})).app K

/-- The start of the arrow. -/
noncomputable def start (r : B ⟶ K) : (arrowFamily r : SSet.{u}) ⟶ K :=
  lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ arrow r

/-- The object over the end. -/
noncomputable def endObject (r : B ⟶ K) : (arrowFamily r : SSet.{u}) ⟶ B :=
  (arrowFamily r).ι ≫ snd _ _

/-- The end of an arrow lies under the object over it. -/
theorem arrow_one (r : B ⟶ K) :
    lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ arrow r = endObject r ≫ r := by
  ext Δ x
  exact x.2

/-- The identity arrow of the image of an object. -/
theorem exists_section (r : B ⟶ K) :
    ∃ j : B ⟶ (arrowFamily r : SSet.{u}), j ≫ endObject r = 𝟙 B :=
  ⟨Subcomplex.lift (lift (MonoidalClosed.curry (snd Δ[1] B ≫ r)) (𝟙 B)) (by
      rintro Δ _ ⟨b, rfl⟩
      exact ev_app_curry (snd Δ[1] B ≫ r) _ b),
    by ext Δ b; rfl⟩

end arrowFamily

variable [Quasicategory S] [Quasicategory K]

omit [Quasicategory S] in
open arrowFamily in
/-- Over a simplex of `K` the arrow family is deformed onto its part over the first vertex,
keeping the objects over the ends. -/
theorem exists_deformation_arrowFamily (r : B ⟶ K) {n : ℕ} (σ : K _⦋n⦌) :
    ∃ H : (Δ[1] : SSet.{u}) ⊗ (simplexPart (start r) σ : SSet.{u}) ⟶
        (simplexPart (start r) σ : SSet.{u}),
      lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ H = 𝟙 _ ∧
      Subcomplex.range (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ H) ≤
        (Subcomplex.ofSimplex (MappingFamily.firstVertex n)).preimage
          (simplexPartSnd (start r) σ) ∧
      Subcomplex.range (Δ[1] ◁ ((Subcomplex.ofSimplex (MappingFamily.firstVertex n)).preimage
          (simplexPartSnd (start r) σ)).ι ≫ H) ≤
        (Subcomplex.ofSimplex (MappingFamily.firstVertex n)).preimage
          (simplexPartSnd (start r) σ) ∧
      H ≫ simplexPartFst (start r) σ ≫ endObject r =
        snd _ _ ≫ simplexPartFst (start r) σ ≫ endObject r := by
  let W := simplexPart (start r) σ
  let path : (W : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ K :=
    lift (snd _ _) (fst _ _ ≫ simplexPartSnd (start r) σ) ≫ pullToZero n ≫ SSet.yonedaEquiv.symm σ
  let arr : (W : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ K :=
    lift (snd _ _) (fst _ _ ≫ simplexPartFst (start r) σ) ≫ arrow r
  obtain ⟨G, hG₀, hG₁, hG⟩ := arrowsInto.exists_square path arr (by
    ext Δ w
    refine Eq.trans ?_ (w.2 : (start r).app Δ w.1.1 = _).symm
    refine congrArg (fun z => (SSet.yonedaEquiv.symm σ).app Δ z)
      (SSet.stdSimplex.ext _ _ fun l => ?_)
    exact (asOrderHom_pullToZero n _ l).trans (if_neg (show ¬((1 : Fin 2) = 0) by decide)))
  have hG₀' : ∀ (Δ : SimplexCategoryᵒᵖ) (s : (Δ[1] : SSet.{u}).obj Δ) (w : (W : SSet.{u}).obj Δ),
      G.app Δ (endSimplex Δ 0, s, w) =
        (SSet.yonedaEquiv.symm σ).app Δ ((pullToZero n).app Δ (s, w.1.2)) := fun Δ s w =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hG₀ Δ)
      ((s, w) : ((Δ[1] : SSet.{u}) ⊗ (W : SSet.{u})).obj Δ)
  have hG₁' : ∀ (Δ : SimplexCategoryᵒᵖ) (s : (Δ[1] : SSet.{u}).obj Δ) (w : (W : SSet.{u}).obj Δ),
      G.app Δ (endSimplex Δ 1, s, w) = (arrow r).app Δ (endSimplex Δ 1, w.1.1) := fun Δ s w =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hG₁ Δ)
      ((s, w) : ((Δ[1] : SSet.{u}) ⊗ (W : SSet.{u})).obj Δ)
  let arrow' : (Δ[1] : SSet.{u}) ⊗ (W : SSet.{u}) ⟶ (arrowFamily r : SSet.{u}) :=
    Subcomplex.lift (lift (MonoidalClosed.curry G)
      (snd _ _ ≫ simplexPartFst (start r) σ ≫ endObject r)) (by
        rintro Δ _ ⟨⟨s, w⟩, rfl⟩
        refine (ev_app_curry G _ ((s, w) : ((Δ[1] : SSet.{u}) ⊗ (W : SSet.{u})).obj Δ)).trans ?_
        exact (hG₁' Δ s w).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app (arrow_one r) Δ) w.1.1))
  let H : (Δ[1] : SSet.{u}) ⊗ (W : SSet.{u}) ⟶ (W : SSet.{u}) :=
    Subcomplex.lift (lift arrow' ((Δ[1] ◁ simplexPartSnd (start r) σ) ≫ pullToZero n)) (by
      rintro Δ _ ⟨⟨s, w⟩, rfl⟩
      exact (ev_app_curry G _ ((s, w) : ((Δ[1] : SSet.{u}) ⊗ (W : SSet.{u})).obj Δ)).trans
        (hG₀' Δ s w))
  refine ⟨H, ?_, ?_, ?_, rfl⟩
  · ext Δ w
    refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext ?_ rfl)) ?_)
    · refine congrArg (fun φ => φ.app Δ w) (show lift (const (stdSimplex.obj₀Equiv.symm 1))
        (𝟙 (W : SSet.{u})) ≫ MonoidalClosed.curry G =
          simplexPartFst (start r) σ ≫ (arrowFamily r).ι ≫ fst _ _ from ?_)
      refine MonoidalClosed.uncurry_injective ?_
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
        MonoidalClosed.uncurry_eq, MonoidalCategory.whiskerLeft_comp, Category.assoc, hG]
      ext Δ ⟨t, w⟩
      rfl
    · exact SSet.stdSimplex.ext _ _ fun l =>
        (asOrderHom_pullToZero n _ l).trans (if_neg (show ¬((1 : Fin 2) = 0) by decide))
  · rintro Δ _ ⟨w, rfl⟩
    refine (MappingFamily.mem_ofSimplex_firstVertex _).2 fun l => ?_
    exact (asOrderHom_pullToZero n _ l).trans (if_pos rfl)
  · rintro Δ _ ⟨⟨s, w⟩, rfl⟩
    refine (MappingFamily.mem_ofSimplex_firstVertex _).2 fun l => ?_
    refine (asOrderHom_pullToZero n _ l).trans ?_
    split_ifs
    · rfl
    · exact (MappingFamily.mem_ofSimplex_firstVertex _).1 w.2 l

open arrowFamily in
/-- **Descent from the slices.** CoCartesian sections extend from `A` to `B` if, for every vertex
`x` of the quasicategory `K`, they extend from `A` to `B` after pullback to the objects of `B`
with an arrow from `x` to their image. -/
theorem Extends.of_forall_under (hp : IsCoCartesianFibration p) (r : B ⟶ K) (A : B.Subcomplex)
    (h : ∀ x : K _⦋0⦌, Extends p (simplexPartFst (start r) x ≫ endObject r ≫ v)
      (A.preimage (simplexPartFst (start r) x ≫ endObject r)) ⊤) :
    Extends p v A ⊤ := by
  obtain ⟨j, hj⟩ := exists_section r
  refine Extends.of_retract j (endObject r) hj (Extends.of_forall_simplex hp (start r) _ _ ?_)
  intro n σ
  obtain ⟨H, h₁, h₀, hW, hend⟩ := exists_deformation_arrowFamily r σ
  let W₀ : (simplexPart (start r) σ : SSet.{u}).Subcomplex :=
    (Subcomplex.ofSimplex (MappingFamily.firstVertex n)).preimage (simplexPartSnd (start r) σ)
  let Aσ : (simplexPart (start r) σ : SSet.{u}).Subcomplex :=
    A.preimage (simplexPartFst (start r) σ ≫ endObject r)
  let vσ := simplexPartFst (start r) σ ≫ endObject r ≫ v
  change Extends p vσ Aσ ⊤
  have htop : Extends p vσ W₀ ⊤ := Extends.of_deformation hp W₀ H h₁ h₀ hW
  have hA : Extends p vσ (Aσ ⊓ W₀) Aσ := by
    let HA : (Δ[1] : SSet.{u}) ⊗ (Aσ : SSet.{u}) ⟶ (Aσ : SSet.{u}) :=
      Subcomplex.lift (Δ[1] ◁ Aσ.ι ≫ H) (by
        rintro Δ _ ⟨x, rfl⟩
        exact (congrArg (· ∈ A.obj Δ) (ConcreteCategory.congr_hom (C := Type u)
          (NatTrans.congr_app hend Δ)
          ((x.1, x.2.1) : ((Δ[1] : SSet.{u}) ⊗ (simplexPart (start r) σ : SSet.{u})).obj Δ))).mpr
          x.2.2)
    refine Extends.image Aσ.ι (P' := W₀.preimage Aσ.ι) (Q' := ⊤) ?_ (fun _ _ hx => hx.2.2)
      (fun Δ x hx => ⟨x.2, hx⟩) (fun _ _ _ _ _ hxy _ => Subtype.ext hxy)
      (Extends.of_deformation hp _ HA ?_ ?_ ?_)
    · exact le_antisymm (fun Δ x hx => Or.inr ⟨⟨x, hx⟩, Set.mem_univ _, rfl⟩)
        (sup_le inf_le_left (by rintro Δ _ ⟨x, -, rfl⟩; exact x.2))
    · ext Δ x
      exact Subtype.ext (by exact ConcreteCategory.congr_hom (C := Type u) (NatTrans.congr_app h₁ Δ) x.1)
    · rintro Δ _ ⟨x, rfl⟩
      exact h₀ Δ ⟨x.1, rfl⟩
    · rintro Δ _ ⟨x, rfl⟩
      exact hW Δ ⟨(x.1, ⟨x.2.1.1, x.2.2⟩), rfl⟩
  refine hA.cancel hp (Extends.trans ?_ htop) le_top
  -- the part over the first vertex
  let x₀ : K _⦋0⦌ := K.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op σ
  let φ : (simplexPart (start r) x₀ : SSet.{u}) ⟶ (simplexPart (start r) σ : SSet.{u}) :=
    Subcomplex.lift (lift (simplexPartFst (start r) x₀)
      (const (stdSimplex.obj₀Equiv.symm (0 : Fin (n + 1))))) (by
        rintro Δ _ ⟨x, rfl⟩
        refine (show (start r).app Δ x.1.1 = _ from x.2).trans ?_
        change K.map _ (K.map _ σ) = K.map _ σ
        rw [← Functor.map_comp_apply, ← op_comp]
        rfl)
  refine Extends.image φ (P' := A.preimage (simplexPartFst (start r) x₀ ≫ endObject r))
    (Q' := ⊤) ?_ (fun _ _ hx => hx.2.1) (fun Δ x hx => ⟨hx, ?_⟩) ?_ (h x₀)
  · refine le_antisymm (fun Δ w hw => Or.inr ?_) (sup_le inf_le_right ?_)
    · refine ⟨⟨(w.1.1, (const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) :
        (simplexPart (start r) σ : SSet.{u}) ⟶ Δ[0]).app Δ w), ?_⟩, Set.mem_univ _, ?_⟩
      · change (start r).app Δ w.1.1 = K.map _ (K.map _ σ)
        refine (show (start r).app Δ w.1.1 = _ from w.2).trans ?_
        rw [← Functor.map_comp_apply, ← op_comp]
        refine congrArg (fun θ : Δ.unop ⟶ ⦋n⦌ => K.map θ.op σ) ?_
        refine stdSimplex.objEquiv.{u}.symm.injective ?_
        rw [Equiv.symm_apply_apply]
        exact SSet.stdSimplex.ext _ _ fun l =>
          (MappingFamily.mem_ofSimplex_firstVertex _).1 hw l
      · refine Subtype.ext (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun l => ?_))
        exact ((MappingFamily.mem_ofSimplex_firstVertex _).1 hw l).symm
    · rintro Δ _ ⟨x, -, rfl⟩
      exact (MappingFamily.mem_ofSimplex_firstVertex _).2 fun l => rfl
  · exact (MappingFamily.mem_ofSimplex_firstVertex _).2 fun l => rfl
  · intro Δ x y _ _ hxy _
    refine Subtype.ext (Prod.ext (congrArg (fun w : (simplexPart (start r) σ : SSet.{u}).obj Δ =>
      w.1.1) hxy) ?_)
    exact SSet.stdSimplex.ext _ _ fun l => Subsingleton.elim (α := Fin 1) _ _

end InfinityCat.MarkedPair
