/-
The linear Gray category of words of free modules over split algebras.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Condensation.AdjointLifts
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Condensation.FullAlgebroids

/-!
# Bilinear 1-morphisms as the 1-morphisms of a linear Gray category

The 2-categories of words of free modules over some split algebras are those of bilinear
1-morphisms.

## Main definitions

* `SplitAlgebra.gray P`: the linear Gray category of words of free modules.
* `SplitAlgebra.values P i j`: the values at the unit, as a strict 2-functor.

## Main results

* `SplitAlgebra.values_full`: 2-morphisms are those between the values.
* `SplitAlgebra.exists_value_iff`: the values are the bilinear 1-morphisms.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification.SplitAlgebra

attribute [local instance 1] StrictBicategory.category

variable {k : Type w} [Field k] {D : LinearGrayCat.{w, u} k (Fin 1)} {ι : Type}
  {S : ι → SplitAlgebra D} (P : ∀ i, (S i).Product)

/-- **The linear Gray category of words** of free modules over some split algebras. -/
noncomputable abbrev gray : LinearGrayCat.{w, u} k ι :=
  Algebroid.wordGray (G := fun _ => PUnit.{u + 1}) (A := fun i => (P i).algebroid)
    (fun i => (P i).isCoherent_algebroid) (fun _ => ⟨PUnit.unit⟩) fun i => (P i).isSplit_algebroid

/-- The value of a word at the unit. -/
noncomputable abbrev wordValue {i j : ι} (U : (gray P).hom i j) : D.hom 0 0 :=
  (P i).algebroid.value (U.1.obj (rankOne P j)) ⟨⟩

/-- **The values at the unit**, as a strict 2-functor. -/
noncomputable def values (i j : ι) :
    LinearTwoFun ((gray P).hom i j) (D.hom 0 0) (wordValue P) :=
  (ActedFamily.FunctorClass.evaluation (rankOne P j)).comp
    (Algebroid.valueFun (P i).isCoherent_algebroid ⟨⟩)

variable {P} {i j : ι} {U V : (gray P).hom i j}

/-- **2-morphisms are those between the values.** -/
theorem values_full : ((values P i j).map U V).Full where
  map_surjective {F G} κ := by
    obtain ⟨Γ, hΓ⟩ := Algebroid.IsFull.exists_modification (P i).isFull_algebroid
      (P j).isFull_algebroid U.2 κ
    exact ⟨Γ, hΓ⟩

/-- 2-morphisms are determined by their values. -/
theorem values_faithful : ((values P i j).map U V).Faithful where
  map_injective {F G} Γ Δ e := by
    have e' : ActedFamily.component Γ (rankOne P j) = ActedFamily.component Δ (rankOne P j) :=
      Algebroid.ModuleHom.maps_ext fun _ => congrArg Cells.cell e
    refine Subtype.ext (funext fun X => Cells.cell_injective ?_)
    have hX : X = (family P).act X.2 (rankOne P j) :=
      congrArg (Prod.mk PUnit.unit) (D.unit_tensor X.2).symm
    refine (ActedFamily.cell_component_congr Γ hX).trans
      ((ActedFamily.cell_modification_act Γ _ _).trans (Eq.trans ?_
        ((ActedFamily.cell_component_congr Δ hX).trans
          (ActedFamily.cell_modification_act Δ _ _)).symm))
    exact congrArg (fun θ => Cells.mapFun _ (Cells.cell θ)) e'

variable (P' : ∀ i, (S i).reverse.Product)

/-- A 1-morphism between the values of two words is linear on the left and on the right. -/
structure IsBilinear (b : wordValue P U ⟶ wordValue P V) : Prop where
  /-- It is linear on the left. -/
  left : (P i).scalars.IsLinear b
  /-- It is linear on the right. -/
  right {c d : D.hom 0 0} (hc : IsCore U.1 c) (hd : IsCore V.1 d) :
    (P' j).IsLinearRight (castArr b (value_eq hc) (value_eq hd))

variable {P'} (hP : ∀ i, (P' i).prod = (P i).prod)

include hP in
/-- **The values are the bilinear 1-morphisms.** -/
theorem exists_value_iff {b : wordValue P U ⟶ wordValue P V} :
    (∃ F : U ⟶ V, ((values P i j).map U V).obj F = b) ↔ IsBilinear P' b := by
  constructor
  · rintro ⟨F, rfl⟩
    exact ⟨Product.isLinear_arrow (ActedFamily.Trans.app F (rankOne P j)),
      fun hc hd => isLinearRight_app P' hP hc hd F⟩
  · intro hb
    obtain ⟨c, hc⟩ := Algebroid.exists_isCore U.2
    obtain ⟨d, hd⟩ := Algebroid.exists_isCore V.2
    obtain ⟨p, rfl⟩ := Product.exists_moduleHom (P := P i) (X := U.1.obj (rankOne P j))
      (Y := V.1.obj (rankOne P j)) hb.left
    obtain ⟨F, hF⟩ := exists_trans P' hP U.2 V.2 hc hd (b := p) (hb.right hc hd)
    exact ⟨F, congrArg (fun q => Algebroid.ModuleHom.app q PUnit.unit) hF⟩

/-- A 1-morphism is bilinear if it has jointly faithful 2-morphisms to bilinear ones. -/
theorem isBilinear_of_forall {J : Type*} {g : wordValue P U ⟶ wordValue P V}
    {b : J → (wordValue P U ⟶ wordValue P V)} (π : ∀ j, g ⟶ b j)
    (hπ : ∀ {p : wordValue P U ⟶ wordValue P V} (θ κ : p ⟶ g),
      (∀ j, θ ≫ π j = κ ≫ π j) → θ = κ) (hb : ∀ j, IsBilinear P' (b j)) : IsBilinear P' g where
  left := Multiplication.Scalars.isLinear_of_forall π hπ fun j => (hb j).left
  right hc hd := Product.isLinearRight_of_forall _ _ π hπ fun j => (hb j).right hc hd

include hP in
/-- **The 2-categories of words are locally finite semisimple** if `D` is. -/
theorem isFiniteSemisimple_gray (hD : ∀ x y : D.hom 0 0, Linear.IsFiniteSemisimple k (x ⟶ y)) :
    Linear.IsFiniteSemisimple k (U ⟶ V) := by
  have := values_full (U := U) (V := V)
  have := values_faithful (U := U) (V := V)
  obtain ⟨_, _⟩ := (values P i j).linear U V
  have hV := hD (wordValue P U) (wordValue P V)
  have := hV.1
  refine Reduction.isFiniteSemisimple_of_closed ((values P i j).map U V) (fun F b r => ?_)
    (fun {n} F => ?_) hV
  · obtain ⟨G, hG⟩ := (exists_value_iff hP).2 (isBilinear_of_forall (fun _ : Unit => r.i)
      (fun θ κ e => (cancel_mono r.i).1 (e ())) fun _ => (exists_value_iff hP).1 ⟨F, rfl⟩)
    exact ⟨G, ⟨eqToIso hG⟩⟩
  · let b := Limits.biproduct.bicone fun l => ((values P i j).map U V).obj (F l)
    obtain ⟨G, hG⟩ := (exists_value_iff hP).2 (isBilinear_of_forall (g := b.pt) b.π
      (fun θ κ e => Limits.biproduct.hom_ext _ _ e) fun l => (exists_value_iff hP).1 ⟨F l, rfl⟩)
    exact ⟨G, b, ⟨Limits.biproduct.isBilimit _⟩, ⟨eqToIso hG⟩⟩

include hP in
/-- **The 1-morphisms of words have adjoints** if those of `D` have. -/
theorem hasAdjoints_gray (hD : ∀ {x y : D.hom 0 0} (f : x ⟶ y), HasAdjoints f) (F : U ⟶ V) :
    HasAdjoints F := by
  have hF := (exists_value_iff hP).1 ⟨F, rfl⟩
  obtain ⟨⟨g, ⟨adj⟩⟩, g', ⟨adj'⟩⟩ := hD (((values P i j).map U V).obj F)
  constructor
  · obtain ⟨G, rfl⟩ := (exists_value_iff hP (b := g)).2
      ⟨Multiplication.Scalars.IsLinear.rightAdjoint hF.left adj, fun hd hc =>
        Product.isLinearRight_rightAdjoint _ _ adj (hF.right hc hd)⟩
    exact ⟨G, nonempty_adjunction_of_map (values P i j) (fun _ _ => values_full)
      (fun _ _ => values_faithful) adj⟩
  · obtain ⟨G, rfl⟩ := (exists_value_iff hP (b := g')).2
      ⟨Multiplication.Scalars.IsLinear.leftAdjoint hF.left adj', fun hd hc =>
        Product.isLinearRight_leftAdjoint _ _ adj' (hF.right hc hd)⟩
    exact ⟨G, nonempty_adjunction_of_map (values P i j) (fun _ _ => values_full)
      (fun _ _ => values_faithful) adj'⟩

end FurtherProofs.MultifusionClassification.SplitAlgebra
