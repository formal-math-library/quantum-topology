import Canon.Lemmas.HigherCat.CoherentReindexEval
import Canon.Lemmas.HigherCat.DiscreteHom
import Canon.Lemmas.HigherFusion.GappedBoundary.OrderColimit
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction

/-!
# The space of functors between two categories

Two small categories `J` and `C` give 1-uple simplicial spaces with discrete levels. The space of
homotopy coherent maps from the one to the other is isomorphic to the 1-uple simplicial space of
the category of functors from `J` to `C`: coherent maps into a discrete target are strict, and the
nerve is fully faithful. Restriction along a functor of the shapes is composition with it.

## Main definitions

* `FurtherNotions.FunctorCategorySpace.ofFunctors`: chains of functors, as coherent maps.

## Main results

* `FurtherNotions.FunctorCategorySpace.exists_eq_ofNatTrans`: coherent maps into a diagram of discrete
  simplicial sets are strict.
* `FurtherNotions.FunctorCategorySpace.isIso_ofFunctors`: the isomorphism.
* `FurtherNotions.FunctorCategorySpace.exists_functorMap_eq`: coherent maps are functors.
* `FurtherNotions.FunctorCategorySpace.ofFunctors_restrict`: restriction.
-/

namespace FurtherNotions.FunctorCategorySpace

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace HigherFusion HigherFusion.BoolOrder

noncomputable section

section Strict

variable {D : Type} [SmallCategory D] {F : D ⥤ SSet.{0}} {Q : D ⥤ Type}

/-- A map from a simplex to a discrete simplicial set is constant. -/
theorem app_eq_of_stdSimplex {S : Type} {n : SimplexCategory}
    (h : SSet.stdSimplex.{0}.obj n ⟶ discrete.obj S) (κ κ' : (SSet.stdSimplex.{0}.obj n) _⦋0⦌) :
    h.app (op ⦋0⦌) κ = h.app (op ⦋0⦌) κ' := by
  induction n using SimplexCategory.rec with | _ n
  exact congrArg (discreteHomEquiv h) (Subsingleton.elim (SSet.π₀.mk κ) (SSet.π₀.mk κ'))

/-- A homotopy coherent transformation into a diagram of discrete simplicial sets is strict. -/
theorem exists_eq_ofNatTrans {Δ : SimplexCategoryᵒᵖ} (φ : (coherentNat F (Q ⋙ discrete)).obj Δ) :
    ∃ α : F ⟶ Q ⋙ discrete, φ.1 = CoherentFamily.ofNatTrans α _ := by
  let κ₀ : (SSet.stdSimplex.{0}.obj Δ.unop) _⦋0⦌ :=
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)
  let s₀ : (Δ[0] : SSet.{0}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  let val (d : D) : F.obj d ⟶ discrete.obj (Q.obj d) :=
    lift (𝟙 _) (lift (SSet.const s₀) (SSet.const κ₀)) ≫ φ.1 0 (ComposableArrows.mk₀ d)
  have hval : ∀ (d : D) (x : F.obj d _⦋0⦌) (κ : (SSet.stdSimplex.{0}.obj Δ.unop) _⦋0⦌),
      (φ.1 0 (ComposableArrows.mk₀ d)).app (op ⦋0⦌) (x, s₀, κ) = (val d).app (op ⦋0⦌) x := by
    intro d x κ
    have h : ∀ κ', (φ.1.evalAt d x).app (op ⦋0⦌) κ' =
        (φ.1 0 (ComposableArrows.mk₀ d)).app (op ⦋0⦌) (x, s₀, κ') := fun κ' =>
      congrArg ((φ.1 0 (ComposableArrows.mk₀ d)).app (op ⦋0⦌))
        (Prod.ext (const_app_zero_eq x κ') (Prod.ext (const_app_zero_eq s₀ κ') rfl))
    refine (h κ).symm.trans ((app_eq_of_stdSimplex (φ.1.evalAt d x) κ κ₀).trans ((h κ₀).trans ?_))
    exact congrArg ((φ.1 0 (ComposableArrows.mk₀ d)).app (op ⦋0⦌))
      (Prod.ext rfl (Prod.ext (const_app_zero_eq s₀ x).symm (const_app_zero_eq κ₀ x).symm))
  let α : F ⟶ Q ⋙ discrete :=
    { app := val
      naturality := fun d d' g => discrete_hom_ext fun x =>
        ((hval d' _ κ₀).symm.trans (discrete_app_map φ.2 g x κ₀)).trans
          (congrArg (Q.map g) (hval d x κ₀)) }
  refine ⟨α, ?_⟩
  funext n σ
  refine discrete_hom_ext ?_
  rintro ⟨x, t, κ⟩
  refine (discrete_app (Q := Q) φ.2 σ x t κ).trans ((congrArg (Q.map σ.hom) (hval _ x κ)).trans ?_)
  exact (congrArg (fun θ => θ.app (op ⦋0⦌) x) (α.naturality σ.hom)).symm

/-- A strict transformation into a diagram of discrete simplicial sets is determined by its
coherent family. -/
theorem ofNatTrans_injective {n : SimplexCategory} {α β : F ⟶ Q ⋙ discrete}
    (h : CoherentFamily.ofNatTrans α (SSet.stdSimplex.obj n) = CoherentFamily.ofNatTrans β _) :
    α = β := by
  ext1
  funext d
  refine discrete_hom_ext fun x => ?_
  have e := congrArg (fun φ => (φ.evalAt d x).app (op ⦋0⦌)
    (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))) h
  simp only [CoherentFamily.evalAt_ofNatTrans, const_app_zero_eq] at e
  exact e

end Strict

section Functors

variable {J C : Type} [SmallCategory J] [SmallCategory C]

/-- The diagrams of the shape of the category `J` in the category `C`. -/
abbrev diagrams (J C : Type) [SmallCategory J] [SmallCategory C] : NUpleSimplicialSpace.{0} 1 :=
  coherentHom (𝟭 _) (catSpace J) (catSpace C)

/-- The diagonal of a chain of functors from `J` to `C` and a chain of `J` of the same length. -/
def diagonal {n : ℕ} (c : ComposableArrows (J ⥤ C) n) (x : ComposableArrows J n) :
    ComposableArrows C n :=
  Functor.prod' (𝟭 _) x ⋙ Functor.uncurry.obj c

/-- A chain of functors from `J` to `C`, as a diagram on the product of `J` and a simplex. -/
def trans (K : (Fin 1 → SimplexCategory)ᵒᵖ) (c : (catCells (J ⥤ C)).obj K) :
    catSpace J ⊗ (𝟭 _ ⋙ (NUpleSimplicialSpace.cell.{0} 1).obj K.unop) ⟶ catSpace C where
  app d := (discrete.map (↾fun (z : (catCells J).obj d ×
      ULift.{0} (Quot (CellRel (l := d.unop) (k := K.unop)))) =>
    Quot.lift (fun f => (diagonal ((catCells (J ⥤ C)).map f.op c) z.1 : (catCells C).obj d))
      (fun f f' hh => by
        obtain ⟨k, hk, -⟩ := hh
        have : f = f' := funext fun j => hk j (by omega)
        rw [this]) z.2.down) :
      (catSpace J ⊗ (𝟭 _ ⋙ (NUpleSimplicialSpace.cell.{0} 1).obj K.unop)).obj d ⟶
        (catSpace C).obj d)
  naturality d d' v := by
    ext Δ ⟨u, ⟨c⟩⟩
    induction c using Quot.ind with | _ f
    rfl

/-- Chains of functors from `J` to `C`, as diagrams of the shape of `J` in `C`. -/
def ofFunctors (J C : Type) [SmallCategory J] [SmallCategory C] :
    catSpace (J ⥤ C) ⟶ diagrams J C where
  app K :=
    { app := fun Δ => ↾fun c =>
        ⟨CoherentFamily.ofNatTrans (trans K c) _, CoherentFamily.ofNatTrans_isCoherent _ _⟩
      naturality := fun Δ Δ' f => by
        ext c
        refine Subtype.ext (funext fun n => funext fun σ => ?_)
        exact (whiskerLeft_fst_assoc _ _ _).symm }
  naturality K K' u := by
    ext Δ c
    refine Subtype.ext ((congrArg (fun α => CoherentFamily.ofNatTrans α _) ?_).trans
      (CoherentFamily.precomp_ofNatTrans _ (trans K c) _).symm)
    ext d Δ' ⟨x, ⟨f⟩⟩
    induction f using Quot.ind with | _ f
    rfl

/-- The vertices of the product of `J` and a simplex that a diagram on it is evaluated at. -/
abbrev pair {κ l : SimplexCategory} (f : l ⟶ κ) (x : ComposableArrows J l.len) :
    ((catSpace J ⊗ (𝟭 _ ⋙ (NUpleSimplicialSpace.cell.{0} 1).obj (fun _ : Fin 1 => κ))).obj
      (op fun _ => l)) _⦋0⦌ :=
  (x, ULift.up (Quot.mk _ fun _ => f))

/-- The monotone map of the first components of a chain in a product with an ordinal. -/
def firstMap {κ l : SimplexCategory} (y : ComposableArrows (Fin (κ.len + 1) × J) l.len) : l ⟶ κ :=
  SimplexCategory.Hom.mk ⟨fun i => (y.obj i).1, fun _ _ h => leOfHom (y.map (homOfLE h)).1⟩

/-- The value of the diagram of a chain of functors is the value of the functor on the product. -/
theorem trans_pair {κ l : SimplexCategory} (c : ComposableArrows (J ⥤ C) κ.len)
    (y : ComposableArrows (Fin (κ.len + 1) × J) l.len) :
    ((trans (op fun _ => κ) c).app (op fun _ => l)).app (op ⦋0⦌)
        (pair (firstMap y) (y ⋙ CategoryTheory.Prod.snd _ _)) = y ⋙ Functor.uncurry.obj c :=
  rfl

/-- A diagram on the product of `J` and a simplex comes from a chain of functors. -/
theorem exists_trans_eq {κ : SimplexCategory}
    (α : catSpace J ⊗ (𝟭 _ ⋙ (NUpleSimplicialSpace.cell.{0} 1).obj (fun _ : Fin 1 => κ)) ⟶
      catSpace C) : ∃ c, trans (op fun _ => κ) c = α := by
  let a : nerve (Fin (κ.len + 1) × J) ⟶ nerve C :=
    { app := fun l => ↾fun y => ((α.app (op fun _ => l.unop)).app (op ⦋0⦌)
        (pair (firstMap y) (y ⋙ CategoryTheory.Prod.snd _ _)) : ComposableArrows C l.unop.len)
      naturality := fun l l' u => by
        ext y
        let v : (op fun _ => l.unop : (Fin 1 → SimplexCategory)ᵒᵖ) ⟶ op fun _ => l'.unop :=
          Quiver.Hom.op fun _ => u.unop
        exact congrArg (fun θ => θ.app (op ⦋0⦌)
          (pair (firstMap y) (y ⋙ CategoryTheory.Prod.snd _ _))) (α.naturality v) }
  obtain ⟨G, hG⟩ := nerveFunctor.{0, 0}.map_surjective (X := Cat.of (Fin (κ.len + 1) × J))
    (Y := Cat.of C) a
  refine ⟨(Functor.curry.obj G.toFunctor : Fin (κ.len + 1) ⥤ J ⥤ C), ?_⟩
  ext1
  funext d
  obtain ⟨l, rfl⟩ : ∃ l, d = op fun _ => l := ⟨d.unop 0, Opposite.unop_injective
    (funext fun j => congrArg d.unop (Subsingleton.elim j 0))⟩
  refine discrete_hom_ext ?_
  rintro ⟨x, ⟨f⟩⟩
  induction f using Quot.ind with | _ f
  obtain ⟨g, rfl⟩ : ∃ g : l ⟶ κ, f = fun _ => g :=
    ⟨f 0, funext fun j => by obtain rfl := Subsingleton.elim j 0; rfl⟩
  let y : ComposableArrows (Fin (κ.len + 1) × J) l.len :=
    Functor.prod' (SimplexCategory.toCat.map g).toFunctor x
  refine (trans_pair _ y).trans ?_
  refine (congrArg (y ⋙ ·) (Functor.uncurry_obj_curry_obj G.toFunctor)).trans ?_
  have h₁ : firstMap y = g := SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)
  have h₂ : y ⋙ CategoryTheory.Prod.snd _ _ = x := rfl
  refine (congrArg (fun θ => θ.app (op l) y) hG).trans ?_
  change (α.app _).app _ (pair (firstMap y) (y ⋙ CategoryTheory.Prod.snd _ _)) = _
  rw [h₁, h₂]

/-- A chain of functors is determined by its diagram. -/
theorem trans_injective {κ : SimplexCategory} {c c' : ComposableArrows (J ⥤ C) κ.len}
    (h : trans (op fun _ => κ) c = trans (op fun _ => κ) c') : c = c' := by
  refine Functor.uncurry_obj_injective (congrArg Cat.Hom.toFunctor
    (nerveFunctor.{0, 0}.map_injective (a₁ := (Functor.uncurry.obj c).toCatHom)
      (a₂ := (Functor.uncurry.obj c').toCatHom) ?_))
  ext l y
  exact congrArg (fun θ => (θ.app (op fun _ => l.unop)).app (op ⦋0⦌)
    (pair (firstMap y) (y ⋙ CategoryTheory.Prod.snd _ _))) h

/-- **The space of functors.** The coherent maps between two categories, with their transformations,
are the functors and the natural transformations. -/
theorem isIso_ofFunctors : IsIso (ofFunctors J C) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro K
  obtain ⟨κ, rfl⟩ : ∃ κ, K = op fun _ => κ := ⟨K.unop 0, Opposite.unop_injective
    (funext fun j => congrArg K.unop (Subsingleton.elim j 0))⟩
  rw [NatTrans.isIso_iff_isIso_app]
  intro Δ
  rw [isIso_iff_bijective]
  refine ⟨fun c c' h => trans_injective ?_, fun φ => ?_⟩
  · exact ofNatTrans_injective (Q := catCells C) (congrArg Subtype.val h)
  · obtain ⟨α, hα⟩ := exists_eq_ofNatTrans (Q := catCells C) φ
    obtain ⟨c, rfl⟩ := exists_trans_eq α
    exact ⟨c, Subtype.ext hα.symm⟩

/-- A functor, as a map of shapes. -/
abbrev functorMap {J' : Type} [SmallCategory J'] (i : J ⥤ J') : catSpace J ⟶ catSpace J' :=
  discreteSpace.map (nerveMap i)

/-- Every homotopy coherent map between two categories is a functor. -/
theorem exists_functorMap_eq (c : coherentNat (catSpace J) (catSpace C) _⦋0⦌) :
    ∃ G : J ⥤ C, coherentNat.ofNatTrans (functorMap G) = c := by
  obtain ⟨α, hα⟩ := exists_eq_ofNatTrans (Q := catCells C) c
  let a : nerve J ⟶ nerve C :=
    { app := fun l => ↾fun y => ((α.app (op fun _ => l.unop)).app (op ⦋0⦌) y :
        ComposableArrows C l.unop.len)
      naturality := fun l l' u => by
        ext y
        let v : (op fun _ => l.unop : (Fin 1 → SimplexCategory)ᵒᵖ) ⟶ op fun _ => l'.unop :=
          Quiver.Hom.op fun _ => u.unop
        exact congrArg (fun θ => θ.app (op ⦋0⦌) y) (α.naturality v) }
  obtain ⟨G, hG⟩ := nerveFunctor.{0, 0}.map_surjective (X := Cat.of J) (Y := Cat.of C) a
  refine ⟨G.toFunctor, Subtype.ext ((congrArg (fun β => CoherentFamily.ofNatTrans β _) ?_).trans
    hα.symm)⟩
  ext1
  funext d
  obtain ⟨l, rfl⟩ : ∃ l, d = op fun _ => l := ⟨d.unop 0, Opposite.unop_injective
    (funext fun j => congrArg d.unop (Subsingleton.elim j 0))⟩
  exact discrete_hom_ext fun x => congrArg (fun θ => θ.app (op l) x) hG

/-- Restriction of diagrams along a functor of shapes. -/
abbrev restrict {J' : Type} [SmallCategory J'] (i : J ⥤ J') (C : Type) [SmallCategory C] :
    diagrams J' C ⟶ diagrams J C :=
  coherentHom.map (𝟭 _) rfl (functorMap i) (𝟙 (catSpace C))

/-- Restriction of diagrams is composition of functors. -/
theorem ofFunctors_restrict {J' : Type} [SmallCategory J'] (i : J ⥤ J') :
    ofFunctors J' C ≫ restrict i C =
      functorMap ((Functor.whiskeringLeft J J' C).obj i) ≫ ofFunctors J C := by
  ext K Δ c
  refine Subtype.ext (funext fun n => funext fun σ => discrete_hom_ext ?_)
  rintro ⟨⟨x, ⟨f⟩⟩, t, κ⟩
  induction f using Quot.ind with | _ f
  rfl

end Functors

end

end FurtherNotions.FunctorCategorySpace
