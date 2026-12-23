/-
Balanced functors over the free modules of a central algebra.
-/
import Canon.Lemmas.FurtherNotions.AnnulusCategory.RightAction
import Canon.PrTensor.Bimodule

/-!
# Balanced functors over the free modules of a central algebra

Let `L` be a commutative algebra of the Drinfeld centre of `C`.  It acts on a right module category
`M` and on a left module category `N` over `C`, which so are module categories over its free
modules.  A functor of two variables is balanced over the free modules exactly when it is balanced
over `C` and its balancing carries the one action of `L` to the other.

## Main definitions

* `FurtherNotions.AnnulusCategory.Exchanges r l B`: the balancing of `B` carries the action of `L` on
  `M` to the one on `N`.
* `FurtherNotions.AnnulusCategory.restrict k r l Q`: functors balanced over the free modules, as
  functors balanced over `C`.

## Main results

* `FurtherNotions.AnnulusCategory.exists_isRelativeDeligneKellyProduct_iff`: the relative Deligne–Kelly
  product over the free modules is the universal functor with such a balancing.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction PrTensor
open TensorCat TensorCat.DrinfeldCenter TensorCat.CentralMod
open scoped CategoryTheory.Obj

universe w v u

noncomputable section

namespace FurtherNotions.AnnulusCategory

section Balanced

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {L : DrinfeldCenter C} [MonObj L]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  (r : RightCentralAction L M) (l : CentralAction L N)
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear k Q]

/-- The balancing of `B` is natural for the map `f` of free modules. -/
def IsNatural (B : BalancedFunctor k C M N Q) {V W : FreeMod ((forget C).obj L)} (f : V ⟶ W) :
    Prop :=
  ∀ (m : M) (n : N), (B.functor.map (r.map m f)).app n ≫ (B.balancing m W.obj n).hom =
    (B.balancing m V.obj n).hom ≫ (B.functor.obj m).map (l.map f n)

/-- The balancing of `B` carries the action of the algebra on the first variable to the one on the
second. -/
def Exchanges (B : BalancedFunctor k C M N Q) : Prop :=
  ∀ (m : M) (n : N), (B.functor.map (r.act m)).app n =
    (B.balancing m _ n).hom ≫ (B.functor.obj m).map (l.act n)

variable {r l} {B : BalancedFunctor k C M N Q}

/-- The balancing is natural for a composite. -/
theorem IsNatural.comp {V W U : FreeMod ((forget C).obj L)} {f : V ⟶ W} {g : W ⟶ U}
    (hf : IsNatural r l B f) (hg : IsNatural r l B g) : IsNatural r l B (f ≫ g) := fun m n => by
  rw [r.map_comp, l.map_comp, Functor.map_comp, Functor.map_comp, NatTrans.comp_app, Category.assoc,
    hg, reassoc_of% hf m n]

/-- If the balancing is natural for `f` and for `f ≫ g`, it is natural for `g` after `f`. -/
theorem IsNatural.comp_right {V W U : FreeMod ((forget C).obj L)} {f : V ⟶ W} {g : W ⟶ U}
    (hf : IsNatural r l B f) (hfg : IsNatural r l B (f ≫ g)) (m : M) (n : N) :
    (B.functor.map (r.map m f)).app n ≫ (B.functor.map (r.map m g)).app n ≫
        (B.balancing m U.obj n).hom =
      (B.functor.map (r.map m f)).app n ≫ (B.balancing m W.obj n).hom ≫
        (B.functor.obj m).map (l.map g n) := by
  have e := hfg m n
  rw [r.map_comp, l.map_comp, Functor.map_comp, Functor.map_comp, NatTrans.comp_app,
    Category.assoc] at e
  rw [e, reassoc_of% hf m n]

/-- The balancing is natural for the maps that come from `C`. -/
theorem isNatural_inc {V W : FreeMod ((forget C).obj L)} (f : V.obj ⟶ W.obj) :
    IsNatural r l B (FreeMod.inc f : V ⟶ W) := fun m n => by
  rw [r.map_inc, l.map_inc]
  simpa using B.balancing_naturality (𝟙 m) f (𝟙 n)

/-- The balancing is natural for a map beside an object. -/
theorem IsNatural.whiskerLeft {V W : FreeMod ((forget C).obj L)} {f : V ⟶ W}
    (hf : IsNatural r l B f) (U : FreeMod ((forget C).obj L)) : IsNatural r l B (U ◁ f) :=
  fun m n => by
  have hn : (B.functor.obj (m ⊙ᵣ U.obj)).map (l.map f n) ≫ (B.balancing m U.obj (W.obj ⊙ₗ n)).hom =
      (B.balancing m U.obj (V.obj ⊙ₗ n)).hom ≫ (B.functor.obj m).map (U.obj ⊴ₗ l.map f n) := by
    simpa using B.balancing_naturality (𝟙 m) (𝟙 U.obj) (l.map f n)
  have hp : ((B.functor.mapIso (αᵣ m U.obj W.obj)).app n).hom ≫
        (B.balancing (m ⊙ᵣ U.obj) W.obj n).hom ≫ (B.balancing m U.obj (W.obj ⊙ₗ n)).hom =
      (B.balancing m (U.obj ⊗ W.obj) n).hom ≫
        ((B.functor.obj m).mapIso (αₗ U.obj W.obj n)).hom := B.pentagon m U.obj W.obj n
  rw [r.map_whiskerLeft, l.map_whiskerLeft]
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
  refine (congrArg (_ ≫ _ ≫ ·) (CommSq.mk hp).horiz_inv.w).trans ?_
  rw [Category.assoc, reassoc_of% hf, reassoc_of% hn, reassoc_of% B.pentagon m U.obj V.obj n]
  rfl

/-- Every map of free modules is a map into a product with the algebra, followed by the map of the
algebra to the unit. -/
theorem eq_inc_comp_unitMap {V W : FreeMod ((forget C).obj L)} (f : V ⟶ W) :
    f = (FreeMod.inc f.hom : V ⟶ W ⊗ FreeMod.of ((forget C).obj L)) ≫ W ◁ unitMap L ≫
      (ρ_ W).hom := by
  have h : FreeMod.Hom.hom (W ◁ unitMap L ≫ (ρ_ W).hom) = 𝟙 (W.obj ⊗ (forget C).obj L) := by
    refine (FreeMod.comp_inc_hom (W ◁ unitMap L) (ρ_ W.obj).hom).trans ?_
    change (W.obj ◁ (λ_ ((forget C).obj L)).inv ≫ (α_ W.obj (𝟙_ C) ((forget C).obj L)).inv) ≫
      (ρ_ W.obj).hom ▷ (forget C).obj L = _
    rw [triangle_assoc_comp_left_inv, inv_hom_whiskerRight]
  exact FreeMod.hom_ext ((Category.comp_id _).symm.trans ((congrArg (f.hom ≫ ·) h.symm).trans
    (FreeMod.inc_comp_hom (W := W ⊗ FreeMod.of ((forget C).obj L)) f.hom _).symm))

/-- The balancing is natural for the map of the algebra to the unit exactly when it carries the one
action of the algebra to the other. -/
theorem isNatural_unitMap_iff : IsNatural r l B (unitMap L) ↔ Exchanges r l B := by
  refine forall₂_congr fun m n => ?_
  have h₁ : (B.functor.map (r.map m (unitMap L))).app n ≫ (B.balancing m (𝟙_ C) n).hom ≫
      (B.functor.obj m).map (λₗ n).hom = (B.functor.map (r.act m)).app n := by
    rw [B.triangle, ← NatTrans.comp_app, ← Functor.map_comp]
    exact congrArg (fun t => (B.functor.map t).app n) (r.map_unitMap m)
  have h₂ : (B.functor.obj m).map (l.map (unitMap L) n) ≫ (B.functor.obj m).map (λₗ n).hom =
      (B.functor.obj m).map (l.act n) := by
    rw [← Functor.map_comp]
    exact congrArg (fun t => (B.functor.obj m).map t) (l.map_unitMap n)
  rw [← h₁, ← h₂, ← cancel_mono ((B.functor.obj m).map (λₗ[C] n).hom), Category.assoc,
    Category.assoc]
  rfl

/-- The balancing is natural for all maps of free modules exactly when it carries the one action of
the algebra to the other. -/
theorem forall_isNatural_iff : (∀ (V W : FreeMod ((forget C).obj L)) (f : V ⟶ W),
    IsNatural r l B f) ↔ Exchanges r l B := by
  refine ⟨fun h => isNatural_unitMap_iff.1 (h _ _ _), fun h V W f => ?_⟩
  rw [eq_inc_comp_unitMap f]
  exact (isNatural_inc _).comp (((isNatural_unitMap_iff.2 h).whiskerLeft W).comp (isNatural_inc _))

/-- A balancing that carries the one action of the algebra to the other is natural in the two module
categories and in the free modules. -/
theorem Exchanges.balancing_naturality (hB : Exchanges r l B) {m m' : M}
    {V W : FreeMod ((forget C).obj L)} {n n' : N} (f : m ⟶ m') (g : V ⟶ W) (h : n ⟶ n') :
    (B.functor.map (f ⊵ᵣ V.obj ≫ r.map m' g)).app n ≫ (B.functor.obj (m' ⊙ᵣ W.obj)).map h ≫
        (B.balancing m' W.obj n').hom =
      (B.balancing m V.obj n).hom ≫ (B.functor.map f).app (V.obj ⊙ₗ n) ≫
        (B.functor.obj m').map (l.map g n ≫ W.obj ⊴ₗ h) := by
  have e₁ : (B.functor.map (f ⊵ᵣ V.obj)).app n ≫ (B.balancing m' V.obj n).hom =
      (B.balancing m V.obj n).hom ≫ (B.functor.map f).app (V.obj ⊙ₗ n) := by
    simpa using B.balancing_naturality f (𝟙 V.obj) (𝟙 n)
  have e₂ : (B.functor.obj (m' ⊙ᵣ W.obj)).map h ≫ (B.balancing m' W.obj n').hom =
      (B.balancing m' W.obj n).hom ≫ (B.functor.obj m').map (W.obj ⊴ₗ h) := by
    simpa using B.balancing_naturality (𝟙 m') (𝟙 W.obj) h
  have e₃ := forall_isNatural_iff.2 hB V W g m' n
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
  rw [e₂, reassoc_of% e₃, reassoc_of% e₁]

/-- An isomorphic balanced functor also carries the one action of the algebra to the other. -/
theorem Exchanges.of_iso {B' : BalancedFunctor k C M N Q} (hB : Exchanges r l B) (e : B ≅ B') :
    Exchanges r l B' := fun m n => by
  let ε := BalancedFunctor.functorIso e
  have hε : (B.balancing m ((forget C).obj L) n).hom ≫ (ε.hom.app m).app (_ ⊙ₗ n) =
    (ε.hom.app (m ⊙ᵣ _)).app n ≫ (B'.balancing m ((forget C).obj L) n).hom := e.hom.comm m _ n
  have h := congr_app (ε.hom.naturality (r.act m)) n
  rw [NatTrans.comp_app, NatTrans.comp_app] at h
  rw [← cancel_epi ((ε.hom.app (m ⊙ᵣ _)).app n), ← h, hB, ← reassoc_of% hε, Category.assoc,
    (ε.hom.app m).naturality]

variable [IsCommMonObj L]

variable (k r l Q) in
/-- The functors balanced over the free modules. -/
abbrev FreeBalanced : Type (max u v) :=
  letI := r.action
  letI := l.action
  BalancedFunctor k (FreeMod ((forget C).obj L)) M N Q

variable (k r l Q) in
/-- A functor balanced over the free modules, as one balanced over `C`. -/
def restrict : FreeBalanced k r l Q ⥤ BalancedFunctor k C M N Q :=
  letI := r.action
  letI := l.action
  { obj B :=
      { functor := B.functor
        isRightExactBilinear := B.isRightExactBilinear
        balancing m c n := B.balancing m (FreeMod.of c) n
        balancing_naturality {m m' c c' n n'} f g h := by
          let g' : (FreeMod.of c : FreeMod ((forget C).obj L)) ⟶ FreeMod.of c' := FreeMod.inc g
          have e₁ : f ⊙ᵣₘ g' = f ⊙ᵣₘ g := (congrArg (f ⊵ᵣ c ≫ ·) (r.map_inc m' g)).trans
            (MonoidalRightAction.actionHom_def f g).symm
          have e₂ : g' ⊙ₗₘ h = g ⊙ₗₘ h := (congrArg (· ≫ c' ⊴ₗ h) (l.map_inc g n)).trans
            (MonoidalLeftAction.actionHom_def g h).symm
          have e := B.balancing_naturality f g' h
          rw [e₁, e₂] at e
          exact e
        pentagon m c c' n := B.pentagon m (FreeMod.of c) (FreeMod.of c') n
        triangle m n := B.triangle m n }
    map η := ⟨η.natTrans, fun m c n => η.comm m (FreeMod.of c) n⟩ }

instance full_restrict : (restrict k r l Q).Full where
  map_surjective η :=
    letI := r.action
    letI := l.action
    ⟨⟨η.natTrans, fun m c n => η.comm m c.obj n⟩, rfl⟩

instance faithful_restrict : (restrict k r l Q).Faithful where
  map_injective {_ _} _ _ h := by
    let := r.action
    let := l.action
    exact BalancedFunctor.Hom.ext (congrArg (fun t => t.natTrans) h)

/-- A functor balanced over the free modules carries the one action of the algebra to the other. -/
theorem exchanges_restrict (B : FreeBalanced k r l Q) :
    Exchanges r l ((restrict k r l Q).obj B) := by
  let := r.action
  let := l.action
  refine forall_isNatural_iff.1 fun V W f m n => ?_
  have e := B.balancing_naturality (𝟙 m) f (𝟙 n)
  simp only [MonoidalRightAction.id_actionHom, MonoidalLeftAction.actionHom_id,
    CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at e
  exact e

/-- A functor balanced over `C` that carries the one action of the algebra to the other, as one
balanced over the free modules. -/
def extend (B : BalancedFunctor k C M N Q) (h : Exchanges r l B) : FreeBalanced k r l Q :=
  letI := r.action
  letI := l.action
  { functor := B.functor
    isRightExactBilinear := B.isRightExactBilinear
    balancing m V n := B.balancing m V.obj n
    balancing_naturality := h.balancing_naturality
    pentagon m V W n := B.pentagon m V.obj W.obj n
    triangle m n := B.triangle m n }

end Balanced

/-- A functor is an equivalence exactly when its composite with a fully faithful functor `R` is
fully faithful and has the essential image of `R`. -/
theorem isEquivalence_iff_comp {X Y Z : Type*} [Category* X] [Category* Y] [Category* Z] (P : X ⥤ Y)
    (R : Y ⥤ Z) [R.Full] [R.Faithful] : P.IsEquivalence ↔
      (P ⋙ R).Full ∧ (P ⋙ R).Faithful ∧ ∀ z, (P ⋙ R).essImage z ↔ R.essImage z := by
  refine ⟨fun _ => ⟨inferInstance, inferInstance, fun z => ⟨?_, ?_⟩⟩, fun ⟨_, _, h⟩ => ?_⟩
  · rintro ⟨x, ⟨e⟩⟩
    exact ⟨P.obj x, ⟨e⟩⟩
  · rintro ⟨y, ⟨e⟩⟩
    exact ⟨P.objPreimage y, ⟨R.mapIso (P.objObjPreimageIso y) ≪≫ e⟩⟩
  · exact {
      faithful := Functor.Faithful.of_comp P R
      full := Functor.Full.of_comp_faithful P R
      essSurj := ⟨fun y => by
        obtain ⟨x, ⟨e⟩⟩ := (h (R.obj y)).2 ⟨y, ⟨Iso.refl _⟩⟩
        exact ⟨x, ⟨R.preimageIso e⟩⟩⟩ }

section Relative

variable {k : Type u} [Field k] {C : Type (u + 1)} [Category.{u} C] [MonoidalCategory C]
  {L : DrinfeldCenter C} [MonObj L] [IsCommMonObj L]
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  {r : RightCentralAction L M} {l : CentralAction L N}
  {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]

/-- Composition with `B` is an equivalence onto the functors balanced over the free modules exactly
when it is one onto the functors balanced over `C` that carry the one action of the algebra to the
other. -/
theorem isEquivalence_postcompBalanced_iff (B : FreeBalanced k r l Q)
    (hB : IsCocontinuousBilinear k ((restrict k r l Q).obj B).functor)
    (S : Type (u + 1)) [Category.{u} S] [Preadditive S] [Linear k S] :
    letI := r.action
    letI := l.action
    (postcompBalanced k S B hB).IsEquivalence ↔
      let P := postcompBalanced k S ((restrict k r l Q).obj B) hB
      P.Full ∧ P.Faithful ∧ ∀ G, P.essImage G ↔ Exchanges r l G.obj := by
  let := r.action
  let := l.action
  let ι := (cocontinuousBalanced k C M N S).ι
  let R₀ := (cocontinuousBalanced k (FreeMod ((forget C).obj L)) M N S).ι ⋙ restrict k r l S
  let R := (cocontinuousBalanced k C M N S).lift R₀ fun G => G.property
  have : R.Full := Functor.Full.of_comp_faithful_iso (G := ι) (H := R₀) (Iso.refl _)
  have : R.Faithful := Functor.Faithful.of_comp_iso (G := ι) (H := R₀) (Iso.refl _)
  have h₁ : ∀ G, R.essImage G ↔ Exchanges r l G.obj := fun G =>
    ⟨fun ⟨B', ⟨e⟩⟩ => (exchanges_restrict B'.obj).of_iso (ι.mapIso e),
      fun h => ⟨⟨extend G.obj h, G.property⟩, ⟨Iso.refl _⟩⟩⟩
  have h₂ : postcompBalanced k S B hB ⋙ R = postcompBalanced k S ((restrict k r l Q).obj B) hB :=
    rfl
  rw [isEquivalence_iff_comp _ R, h₂]
  simp only [h₁]

/-- **The relative product over the free modules.**  The functor `T` of two variables is a relative
Deligne–Kelly product over the free modules exactly when it is the universal functor balanced over
`C` whose balancing carries the one action of the algebra to the other. -/
theorem exists_isRelativeDeligneKellyProduct_iff {T : M ⥤ N ⥤ Q} :
    letI := r.action
    letI := l.action
    (∃ B : BalancedFunctor k (FreeMod ((forget C).obj L)) M N Q,
        B.functor = T ∧ IsRelativeDeligneKellyProduct k B) ↔
      IsLocallyPresentable.{u} Q ∧ ∃ (B : BalancedFunctor k C M N Q)
        (hB : IsCocontinuousBilinear k B.functor), B.functor = T ∧
          ∀ (S : Type (u + 1)) [Category.{u} S] [Preadditive S] [Linear k S]
            [IsLocallyPresentable.{u} S],
            (postcompBalanced k S B hB).Full ∧ (postcompBalanced k S B hB).Faithful ∧
              ∀ G, (postcompBalanced k S B hB).essImage G ↔ Exchanges r l G.obj := by
  let := r.action
  let := l.action
  constructor
  · rintro ⟨B, hT, hQ, hB, h⟩
    exact ⟨hQ, (restrict k r l Q).obj B, hB, hT, fun S _ _ _ _ =>
      (isEquivalence_postcompBalanced_iff B hB S).1 (h S)⟩
  · rintro ⟨hQ, B, hB, hT, h⟩
    have he : Exchanges r l B := ((h Q).2.2 ⟨B, hB⟩).1 ⟨⟨𝟭 Q, isCocontinuousLinear_id k⟩,
      ⟨ObjectProperty.isoMk _ (BalancedFunctor.isoMk (Iso.refl B.functor) fun _ _ _ =>
        (Category.comp_id _).trans (Category.id_comp _).symm)⟩⟩
    exact ⟨extend B he, hT, hQ, hB, fun S _ _ _ _ =>
      (isEquivalence_postcompBalanced_iff (extend B he) hB S).2 (h S)⟩

end Relative

end FurtherNotions.AnnulusCategory

end
