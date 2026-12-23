import Canon.Lemmas.CategoryTheory.Monoidal.UniversalPairing
import Canon.Lemmas.InfinityCat.Operators.ProjectionMap
import Canon.Lemmas.InfinityCat.Operators.TensorOperations

/-!
# Homotopies that exhibit a functor as tensoring with an object

Let `C` be a symmetric monoidal infinity-category with underlying infinity-category `A`.  An
endomorphism `φ` of `A` is tensoring with an object `b` if a map from `A` to the objects over
`{*, 1, 2}` has homotopies with coCartesian components, over the two projections to the identity
and to the constant `b`, and over the fold to `φ`.  They identify, on homotopy categories, the
pairings `z ⊗ b ⟶ w` with the morphisms `φ z ⟶ w`, compatibly with symmetric monoidal functors.

## Main definitions and results

* `InfinityCat.Operators.TensorHomotopies`, with `comparison` and `pairing`.
* `InfinityCat.Operators.TensorHomotopies.isTransposeUniversal_pairing_iff`: universal pairings.
* `InfinityCat.Operators.TensorHomotopies.mapPairing_pairing`: symmetric monoidal functors.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

open SymmetricMonoidalInfinityCategory

namespace Operators

variable (C : SymmetricMonoidalInfinityCategory.{u})

/-- Homotopies that exhibit `φ` as tensoring with `b`. -/
structure TensorHomotopies (φ : C.underlyingQCat ⟶ C.underlyingQCat)
    (b : (underlying C.proj : SSet.{u}) _⦋0⦌) where
  /-- The objects over `{*, 1, 2}`. -/
  start : C.underlyingQCat ⟶ totalQCat C
  /-- The first projection. -/
  first : (underlying C.proj : SSet.{u}) ⊗ Δ[1] ⟶ C.total
  /-- The second projection. -/
  second : (underlying C.proj : SSet.{u}) ⊗ Δ[1] ⟶ C.total
  /-- The product. -/
  product : (underlying C.proj : SSet.{u}) ⊗ Δ[1] ⟶ C.total
  ι₀_first : ι₀ ≫ first = start.hom
  ι₀_second : ι₀ ≫ second = start.hom
  ι₀_product : ι₀ ≫ product = start.hom
  ι₁_first : ι₁ ≫ first = (underlying C.proj).ι
  ι₁_second : ι₁ ≫ second = SSet.const b.1
  ι₁_product : ι₁ ≫ product = φ.hom ≫ (underlying C.proj).ι
  first_proj : first ≫ C.proj = snd _ _ ≫ SSet.yonedaEquiv.symm (NFin.rho.{u} 2 0).edge
  second_proj : second ≫ C.proj = snd _ _ ≫ SSet.yonedaEquiv.symm (NFin.rho.{u} 2 1).edge
  product_proj : product ≫ C.proj = snd _ _ ≫ SSet.yonedaEquiv.symm (NFin.fold.{u} 2).edge
  coCartesian_first : ∀ z, IsCoCartesianEdge C.proj
    (SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ first))
  coCartesian_second : ∀ z, IsCoCartesianEdge C.proj
    (SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ second))
  coCartesian_product : ∀ z, IsCoCartesianEdge C.proj
    (SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ product))

/-- The homotopy category of the underlying infinity-category. -/
abbrev UnderlyingHo : Type u :=
  ((truncation 2).obj (underlying C.proj : SSet.{u})).HomotopyCategory

variable {C}

/-- The vertex of an object of the homotopy category. -/
abbrev vertexOf (X : UnderlyingHo C) : (underlying C.proj : SSet.{u}) _⦋0⦌ :=
  X.as.as

/-- An edge over an edge of pointed finite sets. -/
theorem proj_component {K : SSet.{u}} {v w : NFin.{u} _⦋0⦌} {α : Edge v w}
    {H : K ⊗ Δ[1] ⟶ C.total} (hH : H ≫ C.proj = snd _ _ ≫ SSet.yonedaEquiv.symm α.edge)
    (z : K _⦋0⦌) :
    C.proj.app _ (SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ H)) = α.edge := by
  rw [← SSet.yonedaEquiv_comp, Category.assoc, hH, lift_snd_assoc, Category.id_comp,
    Equiv.apply_symm_apply]

namespace TensorHomotopies

variable {φ : C.underlyingQCat ⟶ C.underlyingQCat} {b : (underlying C.proj : SSet.{u}) _⦋0⦌}
  (T : TensorHomotopies C φ b)

/-- The first edge at an object. -/
def firstEdge (z : (underlying C.proj : SSet.{u}) _⦋0⦌) : Edge (T.start.hom.app _ z) z.1 :=
  Edge.mk (SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ T.first))
    ((δ_one_component _ _).trans (by rw [T.ι₀_first]))
    ((δ_zero_component _ _).trans (by rw [T.ι₁_first]; rfl))

/-- The second edge at an object. -/
def secondEdge (z : (underlying C.proj : SSet.{u}) _⦋0⦌) : Edge (T.start.hom.app _ z) b.1 :=
  Edge.mk (SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ T.second))
    ((δ_one_component _ _).trans (by rw [T.ι₀_second]))
    ((δ_zero_component _ _).trans (by rw [T.ι₁_second]; exact const_app_vertex _ _))

/-- The third edge at an object. -/
def productEdge (z : (underlying C.proj : SSet.{u}) _⦋0⦌) :
    Edge (T.start.hom.app _ z) (φ.hom.app _ z).1 :=
  Edge.mk (SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ T.product))
    ((δ_one_component _ _).trans (by rw [T.ι₀_product]))
    ((δ_zero_component _ _).trans (by rw [T.ι₁_product]; rfl))

variable (X : UnderlyingHo C)

/-- The object over `{*, 1, 2}`. -/
abbrev source : ((truncation 2).obj C.total).HomotopyCategory :=
  (HoCat.functor T.start).obj X

/-- The first operation. -/
def firstOp : T.source X ⟶ ((underlyingToColours C).obj X).1 :=
  edgeClass C (T.firstEdge (vertexOf X))

/-- The second operation. -/
def secondOp : T.source X ⟶ (colourAt C b).1 :=
  edgeClass C (T.secondEdge (vertexOf X))

/-- The product operation. -/
def productOp : T.source X ⟶ ((underlyingToColours C).obj ((HoCat.functor φ).obj X)).1 :=
  edgeClass C (T.productEdge (vertexOf X))

theorem selection_firstOp :
    ∃ h, selection (T.firstOp X) = eqToHom h ≫ FinPtd.rho.{u} 2 0 := by
  obtain ⟨h, e⟩ := selection_edgeClass (a := (vertexOf X)) (T.firstEdge (vertexOf X)) (FinPtd.rho.{u} 2 0)
    (proj_component T.first_proj (vertexOf X))
  exact ⟨h, e⟩

theorem selection_secondOp :
    ∃ h, selection (T.secondOp X) = eqToHom h ≫ FinPtd.rho.{u} 2 1 := by
  obtain ⟨h, e⟩ := selection_edgeClass (a := b) (T.secondEdge (vertexOf X)) (FinPtd.rho.{u} 2 1)
    (proj_component T.second_proj (vertexOf X))
  exact ⟨h, e⟩

theorem selection_productOp :
    ∃ h, selection (T.productOp X) = eqToHom h ≫ FinPtd.fold.{u} 2 := by
  obtain ⟨h, e⟩ := selection_edgeClass (a := φ.hom.app _ (vertexOf X)) (T.productEdge (vertexOf X))
    (FinPtd.fold.{u} 2) (proj_component T.product_proj (vertexOf X))
  exact ⟨h, e⟩

theorem disjoint_ops : Disjoint (selection (T.firstOp X)) (selection (T.secondOp X)) := by
  obtain ⟨h, e⟩ := T.selection_firstOp X
  obtain ⟨_, e'⟩ := T.selection_secondOp X
  exact (congrArg₂ Disjoint e e').mpr ((disjoint_rho (by decide)).comp _)

theorem isUniversalArrow_combine_ops :
    IsUniversalArrow (homotopyIndex C.proj) (combine (isOperatorCategory_homotopyIndex C)
      (T.firstOp X) (T.secondOp X) (T.disjoint_ops X)) :=
  isUniversalArrow_combine _ _ (isUniversalArrow_edgeClass C (T.coCartesian_first (vertexOf X)))
    (isUniversalArrow_edgeClass C (T.coCartesian_second (vertexOf X)))

theorem selection_union :
    selection (T.productOp X) = union (selection (T.firstOp X)) (selection (T.secondOp X)) := by
  obtain ⟨h, e⟩ := T.selection_productOp X
  obtain ⟨_, e₀⟩ := T.selection_firstOp X
  obtain ⟨_, e₁⟩ := T.selection_secondOp X
  rw [e, e₀, e₁, ← comp_union, fold_two]

variable {X}

theorem firstOp_natural {Y : UnderlyingHo C} (f : X ⟶ Y) :
    (HoCat.functor T.start).map f ≫ T.firstOp Y =
      T.firstOp X ≫ ((underlyingToColours C).map f).1 := by
  obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
  obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective Y
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq f
  exact HoCat.square_congr (a' := e.map T.start.hom) (b' := T.firstEdge y) (c' := T.firstEdge x)
    (d' := e.map (underlying C.proj).ι)
    (HoCat.component_natural (f := T.start)
      (g := (ObjectProperty.homMk (underlying C.proj).ι : C.underlyingQCat ⟶ totalQCat C))
      T.first T.ι₀_first T.ι₁_first e) rfl rfl rfl rfl

theorem secondOp_natural {Y : UnderlyingHo C} (f : X ⟶ Y) :
    (HoCat.functor T.start).map f ≫ T.secondOp Y = T.secondOp X := by
  obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
  obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective Y
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq f
  refine Eq.trans ?_ ((congrArg (T.secondOp (Truncated.HomotopyCategory.mk x) ≫ ·)
    (Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj C.total) b.1)).trans
      (Category.comp_id _))
  exact HoCat.square_congr (a' := e.map T.start.hom) (b' := T.secondEdge y)
    (c' := T.secondEdge x) (d' := Edge.id b.1)
    (HoCat.component_natural (f := T.start)
      (g := (ObjectProperty.homMk (SSet.const b.1) : C.underlyingQCat ⟶ totalQCat C))
      T.second T.ι₀_second T.ι₁_second e) rfl rfl rfl (const_app_one b.1 e.edge)

theorem productOp_natural {Y : UnderlyingHo C} (f : X ⟶ Y) :
    (HoCat.functor T.start).map f ≫ T.productOp Y =
      T.productOp X ≫ ((underlyingToColours C).map ((HoCat.functor φ).map f)).1 := by
  obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
  obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective Y
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq f
  exact HoCat.square_congr (a' := e.map T.start.hom) (b' := T.productEdge y)
    (c' := T.productEdge x) (d' := (e.map φ.hom).map (underlying C.proj).ι)
    (HoCat.component_natural (f := T.start)
      (g := (ObjectProperty.homMk (φ.hom ≫ (underlying C.proj).ι) :
        C.underlyingQCat ⟶ totalQCat C))
      T.product T.ι₀_product T.ι₁_product e) rfl rfl rfl rfl

theorem exists_comparison :
    ∃ β : underlyingToColours C ⋙ tensorRight (colourAt C b) ≅
        HoCat.functor φ ⋙ underlyingToColours C,
      ∀ X, combine (isOperatorCategory_homotopyIndex C) (T.firstOp X) (T.secondOp X)
        (T.disjoint_ops X) ≫ (β.hom.app X).1 = T.productOp X :=
  exists_tensorRight_iso (isOperatorCategory_homotopyIndex C)
    (U := underlyingToColours C) (V := HoCat.functor φ ⋙ underlyingToColours C)
    (y := colourAt C b) (a := T.source) T.firstOp T.secondOp T.productOp
    (fun {_ _} f => (HoCat.functor T.start).map f) (fun f => T.firstOp_natural f)
    (fun f => T.secondOp_natural f) (fun f => T.productOp_natural f)
    (fun X => isUniversalArrow_edgeClass C (T.coCartesian_first (vertexOf X)))
    (fun X => isUniversalArrow_edgeClass C (T.coCartesian_second (vertexOf X)))
    (fun X => isUniversalArrow_edgeClass C (T.coCartesian_product (vertexOf X)))
    T.disjoint_ops T.selection_union

/-- The natural isomorphism of tensoring with `b` and `φ`. -/
def comparison : underlyingToColours C ⋙ tensorRight (colourAt C b) ≅
    HoCat.functor φ ⋙ underlyingToColours C :=
  T.exists_comparison.choose

theorem combine_comparison (X : UnderlyingHo C) :
    combine (isOperatorCategory_homotopyIndex C) (T.firstOp X) (T.secondOp X)
      (T.disjoint_ops X) ≫ (T.comparison.hom.app X).1 = T.productOp X :=
  T.exists_comparison.choose_spec X

/-- The pairing of a morphism out of a value of `φ`. -/
def pairing {R W : UnderlyingHo C} (e : (HoCat.functor φ).obj R ⟶ W) :
    (underlyingToColours C).obj R ⊗ colourAt C b ⟶ (underlyingToColours C).obj W :=
  T.comparison.hom.app R ≫ (underlyingToColours C).map e

/-- Every pairing comes from a morphism out of a value of `φ`. -/
theorem exists_pairing_eq {R W : UnderlyingHo C}
    (u : (underlyingToColours C).obj R ⊗ colourAt C b ⟶ (underlyingToColours C).obj W) :
    ∃ e : (HoCat.functor φ).obj R ⟶ W, T.pairing e = u := by
  obtain ⟨e, he⟩ := (underlyingToColours C).map_surjective (T.comparison.inv.app R ≫ u)
  exact ⟨e, by rw [pairing, he, Iso.hom_inv_id_app_assoc]⟩

/-- Transposition along a pairing is transposition along its morphism. -/
theorem transpose_pairing {R W Z : UnderlyingHo C} (e : (HoCat.functor φ).obj R ⟶ W)
    (f : Z ⟶ R) :
    (underlyingToColours C).map f ▷ colourAt C b ≫ T.pairing e =
      T.pairing ((HoCat.functor φ).map f ≫ e) := by
  rw [pairing, pairing, Functor.map_comp]
  exact (T.comparison.hom.naturality_assoc f ((underlyingToColours C).map e))

/-- **A pairing is universal when transposition along its morphism is bijective.** -/
theorem isTransposeUniversal_pairing_iff {R W : UnderlyingHo C}
    (e : (HoCat.functor φ).obj R ⟶ W) :
    IsTransposeUniversal (T.pairing e) ↔
      ∀ Z, Function.Bijective fun f : Z ⟶ R => (HoCat.functor φ).map f ≫ e := by
  let U := underlyingToColours C
  have key : ∀ Z, (Function.Bijective fun f : U.obj Z ⟶ U.obj R => f ▷ colourAt C b ≫ T.pairing e)
      ↔ Function.Bijective fun f : Z ⟶ R => (HoCat.functor φ).map f ≫ e := fun Z => by
    have h₁ : Function.Bijective fun g : (HoCat.functor φ).obj Z ⟶ W => T.pairing g :=
      ⟨fun g g' h => U.map_injective ((cancel_epi (T.comparison.hom.app Z)).1 h),
        fun u => T.exists_pairing_eq u⟩
    have h₂ : Function.Bijective fun f : Z ⟶ R => U.map f :=
      ⟨U.map_injective, U.map_surjective⟩
    rw [← Function.Bijective.of_comp_iff _ h₂, ← Function.Bijective.of_comp_iff' h₁]
    refine iff_of_eq (congrArg Function.Bijective (funext fun f => ?_))
    exact T.transpose_pairing e f
  refine ⟨fun h Z => (key Z).1 (h _), fun h Y => ?_⟩
  obtain ⟨Z, ⟨i⟩⟩ : ∃ Z, Nonempty (U.obj Z ≅ Y) := ⟨_, ⟨U.objObjPreimageIso Y⟩⟩
  have hi : Function.Bijective fun f : Y ⟶ U.obj R => i.hom ≫ f :=
    ⟨fun f g h => (cancel_epi i.hom).1 h, fun f => ⟨i.inv ≫ f, by simp⟩⟩
  have hj : Function.Bijective
      fun g : U.obj Z ⊗ colourAt C b ⟶ U.obj W => i.inv ▷ colourAt C b ≫ g :=
    ⟨fun f g h => (cancel_epi (i.inv ▷ colourAt C b)).1 h,
      fun f => ⟨i.hom ▷ colourAt C b ≫ f, by simp⟩⟩
  have := hj.comp (((key Z).2 (h Z)).comp hi)
  refine (congrArg Function.Bijective (funext fun f => ?_)).mp this
  simp

section Functor

variable {D : SymmetricMonoidalInfinityCategory.{u}}

/-- Classes of edges with one simplex. -/
theorem edgeClass_congr {a a' x : D.total _⦋0⦌} (ha : a = a') (e : Edge a x) (e' : Edge a' x)
    (h : e.edge = e'.edge) :
    eqToHom (congrArg (Truncated.HomotopyCategory.mk (V := (truncation 2).obj D.total)) ha) ≫
      edgeClass D e' = edgeClass D e := by
  subst ha
  rw [Edge.ext h, eqToHom_refl, Category.id_comp]

/-- The product operation, moved along an equality of values. -/
theorem edgeClass_productOp {φ' : D.underlyingQCat ⟶ D.underlyingQCat}
    {b' : (underlying D.proj : SSet.{u}) _⦋0⦌} (T' : TensorHomotopies D φ' b')
    {z v : (underlying D.proj : SSet.{u}) _⦋0⦌}
    (h : (HoCat.functor φ').obj (Truncated.HomotopyCategory.mk z) =
      Truncated.HomotopyCategory.mk v)
    (hv : φ'.hom.app _ z = v) (d : Edge (T'.start.hom.app _ z) v.1)
    (hd : d.edge = (T'.productEdge z).edge) :
    edgeClass D d = T'.productOp (Truncated.HomotopyCategory.mk z) ≫
      (eqToHom (congrArg (underlyingToColours D).obj h)).1 := by
  subst hv
  rw [Edge.ext hd]
  exact (Category.comp_id _).symm

variable {F : C.total ⟶ D.total}
  (hF : IsSymmetricMonoidalFunctor C D F) {φ' : D.underlyingQCat ⟶ D.underlyingQCat}
  (T' : TensorHomotopies D φ' ((underlyingFunctor hF).hom.app _ b))
  (h₀ : (underlyingFunctor hF).hom ▷ Δ[1] ≫ T'.first = T.first ≫ F)
  (h₁ : (underlyingFunctor hF).hom ▷ Δ[1] ≫ T'.second = T.second ≫ F)
  (h₂ : (underlyingFunctor hF).hom ▷ Δ[1] ≫ T'.product = T.product ≫ F)

include h₀ in
theorem start_map : (underlyingFunctor hF).hom ≫ T'.start.hom = T.start.hom ≫ F := by
  rw [← T.ι₀_first, Category.assoc, ← h₀, ← T'.ι₀_first, ← ι₀_comp_assoc]

include h₀ h₁ h₂ in
/-- Symmetric monoidal functors carry pairings to pairings. -/
theorem mapPairing_pairing {R W : UnderlyingHo C} (e : (HoCat.functor φ).obj R ⟶ W)
    (hR : (HoCat.functor φ').obj ((HoCat.functor (underlyingFunctor hF)).obj R) =
      (HoCat.functor (underlyingFunctor hF)).obj ((HoCat.functor φ).obj R)) :
    mapPairing (colourFunctor (isOperatorCategory_homotopyIndex C)
        (isOperatorCategory_homotopyIndex D) (ofSymMon hF)) (T.pairing e) =
      T'.pairing (eqToHom hR ≫ (HoCat.functor (underlyingFunctor hF)).map e) := by
  let G := colourFunctor (isOperatorCategory_homotopyIndex C)
    (isOperatorCategory_homotopyIndex D) (ofSymMon hF)
  let ρ := HoCat.functor (underlyingFunctor hF)
  have hnat : G.map ((underlyingToColours C).map e) = (underlyingToColours D).map (ρ.map e) :=
    (Category.comp_id _).symm.trans
      (((underlyingToColoursIso hF).hom.naturality e).trans (Category.id_comp _))
  obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective R
  let X' : UnderlyingHo D := Truncated.HomotopyCategory.mk ((underlyingFunctor hF).hom.app _ x)
  have hs : T'.start.hom.app _ ((underlyingFunctor hF).hom.app _ x) =
      F.app _ (T.start.hom.app _ x) :=
    congrArg (fun k => k.app _ x) (T.start_map hF T' h₀)
  have hc : ∀ {H : (underlying C.proj : SSet.{u}) ⊗ Δ[1] ⟶ C.total}
      {H' : (underlying D.proj : SSet.{u}) ⊗ Δ[1] ⟶ D.total},
      (underlyingFunctor hF).hom ▷ Δ[1] ≫ H' = H ≫ F →
      SSet.yonedaEquiv (lift (SSet.const ((underlyingFunctor hF).hom.app _ x)) (𝟙 Δ[1]) ≫ H') =
        F.app _ (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H)) := fun {H H'} h => by
    rw [← HoCat.component_whiskerRight H' (underlyingFunctor hF).hom x, h]
    rfl
  have hm := combine_map_tensor (isOperatorCategory_homotopyIndex C)
    (isOperatorCategory_homotopyIndex D) (ofSymMon hF)
    (T.combine_comparison (Truncated.HomotopyCategory.mk x))
  have key := tensor_eq_of_combine (isOperatorCategory_homotopyIndex D)
    (T'.isUniversalArrow_combine_ops X') (T'.combine_comparison X') hm
    (g := eqToHom (congrArg Truncated.HomotopyCategory.mk hs)) (i := 𝟙 _) (j := 𝟙 _)
    (k := eqToHom (congrArg (underlyingToColours D).obj hR))
    ((edgeClass_congr hs (T'.firstEdge _) ((T.firstEdge x).map F) (hc h₀)).trans
      (Category.comp_id _).symm)
    ((edgeClass_congr hs (T'.secondEdge _) ((T.secondEdge x).map F) (hc h₁)).trans
      (Category.comp_id _).symm)
    (by
      have hv : φ'.hom.app _ ((underlyingFunctor hF).hom.app _ x) =
          (underlyingFunctor hF).hom.app _ (φ.hom.app _ x) := congrArg vertexOf hR
      let d : Edge (T'.start.hom.app _ ((underlyingFunctor hF).hom.app _ x))
          ((underlyingFunctor hF).hom.app _ (φ.hom.app _ x)).1 :=
        Edge.mk (T'.productEdge _).edge (T'.productEdge _).src_eq
          ((T'.productEdge _).tgt_eq.trans (congrArg Subtype.val hv))
      refine (edgeClass_congr hs d ((T.productEdge x).map F) (hc h₂)).trans ?_
      exact edgeClass_productOp T' hR hv d rfl)
  replace key := key.trans ((congrArg (· ≫ _) (MonoidalCategory.id_tensorHom_id _ _)).trans
    (Category.id_comp _))
  refine (congrArg (Functor.LaxMonoidal.μ G _ _ ≫ ·) ((G.map_comp _ _).trans
    (congrArg (G.map (T.comparison.hom.app _) ≫ ·) hnat))).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ (underlyingToColours D).map (ρ.map e)) key.symm).trans
    ((Category.assoc _ _ _).trans (congrArg (T'.comparison.hom.app X' ≫ ·) ?_))
  rw [Functor.map_comp, eqToHom_map]
  rfl

end Functor

end TensorHomotopies

end Operators

end InfinityCat
