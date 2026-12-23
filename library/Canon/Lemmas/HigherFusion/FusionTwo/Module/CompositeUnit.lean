import Canon.Lemmas.HigherFusion.FusionTwo.Module.CompositeModifications

/-!
# The unit equation of a composite of module 2-functors

The cells `compω` and `compγ` of a composite of two module 2-functors satisfy the unit equation,
by the unit equations of the two factors and the naturality of `χ` of the second one at the cell
`γ` of the first.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃ w₄ v₄ u₄

open CategoryTheory Bicategory SymBicatComp
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion.ModuleTwoFunctor

section Generic

variable {B : Type*} [Bicategory B] {C : Type*} [Bicategory C]

/-- The images of two ways to merge three 1-cells agree. -/
theorem map₂_merge (K : B ⥤ᵖ C) {a b c d : B} {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d} {fg : a ⟶ c}
    {gh : b ⟶ d} {w : a ⟶ d} (e₁₂ : f ≫ g ⟶ fg) (e : fg ≫ h ⟶ w) (e₂₃ : g ≫ h ⟶ gh)
    (e' : f ≫ gh ⟶ w) (he : e₁₂ ▷ h ≫ e = (α_ f g h).hom ≫ f ◁ e₂₃ ≫ e') :
    ((K.mapComp f g).inv ≫ K.map₂ e₁₂) ▷ K.map h ≫ (K.mapComp fg h).inv ≫ K.map₂ e =
      (α_ _ _ _).hom ≫ K.map f ◁ ((K.mapComp g h).inv ≫ K.map₂ e₂₃) ≫ (K.mapComp f gh).inv ≫
        K.map₂ e' := by
  have hK := congrArg K.map₂ he
  simp only [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left,
    Pseudofunctor.map₂_whisker_right, Pseudofunctor.map₂_associator, Category.assoc,
    Iso.inv_hom_id_assoc] at hK
  rw [cancel_epi] at hK
  rw [← cancel_epi ((K.mapComp f g).hom ▷ K.map h)]
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, hom_inv_whiskerRight_assoc]
  exact hK

/-- A strong transformation carries the merging of two 1-cells past its naturality cells. -/
theorem naturality_inv_merge {P Q : B ⥤ᵖ C} (θ : P ⟶ Q) {a b c : B} {f : a ⟶ b} {g : b ⟶ c}
    {h : a ⟶ c} (e : f ≫ g ⟶ h) :
    𝟙 ((θ.app a ≫ Q.map f) ≫ Q.map g) ⊗≫ (θ.naturality f).inv ▷ Q.map g ⊗≫
        P.map f ◁ (θ.naturality g).inv ⊗≫ ((P.mapComp f g).inv ≫ P.map₂ e) ▷ θ.app c ⊗≫
        𝟙 (P.map h ≫ θ.app c) =
      𝟙 _ ⊗≫ θ.app a ◁ ((Q.mapComp f g).inv ≫ Q.map₂ e) ⊗≫ (θ.naturality h).inv := by
  rw [← cancel_mono (θ.naturality h).hom]
  have hn := θ.naturality_naturality e
  calc _ = 𝟙 _ ⊗≫ (θ.naturality f).inv ▷ Q.map g ⊗≫ P.map f ◁ (θ.naturality g).inv ⊗≫
          (P.mapComp f g).inv ▷ θ.app c ⊗≫ (P.map₂ e ▷ θ.app c ≫ (θ.naturality h).hom) := by
        bicategory
    _ = 𝟙 _ ⊗≫ (θ.naturality f).inv ▷ Q.map g ⊗≫ P.map f ◁ (θ.naturality g).inv ⊗≫
          (P.mapComp f g).inv ▷ θ.app c ⊗≫
          ((θ.naturality (f ≫ g)).hom ≫ θ.app a ◁ (Q.mapComp f g).hom) ⊗≫
          θ.app a ◁ ((Q.mapComp f g).inv ≫ Q.map₂ e) := by
        have hQ : θ.app a ◁ Q.map₂ e = θ.app a ◁ (Q.mapComp f g).hom ≫
            θ.app a ◁ ((Q.mapComp f g).inv ≫ Q.map₂ e) := by simp
        rw [hn, hQ]
        bicategory
    _ = 𝟙 _ ⊗≫ (θ.naturality f).inv ▷ Q.map g ⊗≫ P.map f ◁ (θ.naturality g).inv ⊗≫
          (((P.mapComp f g).inv ≫ (P.mapComp f g).hom) ▷ θ.app c) ⊗≫
          P.map f ◁ (θ.naturality g).hom ⊗≫ (θ.naturality f).hom ▷ Q.map g ⊗≫
          θ.app a ◁ ((Q.mapComp f g).inv ≫ Q.map₂ e) := by
        rw [θ.naturality_comp]
        bicategory
    _ = 𝟙 _ ⊗≫ (θ.naturality f).inv ▷ Q.map g ⊗≫
          P.map f ◁ ((θ.naturality g).inv ≫ (θ.naturality g).hom) ⊗≫
          (θ.naturality f).hom ▷ Q.map g ⊗≫
          θ.app a ◁ ((Q.mapComp f g).inv ≫ Q.map₂ e) := by
        rw [Iso.inv_hom_id]
        bicategory
    _ = 𝟙 _ ⊗≫ ((θ.naturality f).inv ≫ (θ.naturality f).hom) ▷ Q.map g ⊗≫
          θ.app a ◁ ((Q.mapComp f g).inv ≫ Q.map₂ e) := by
        rw [Iso.inv_hom_id]
        bicategory
    _ = _ := by
        simp [bicategoricalComp]

/-- The pasting behind the unit equation of a composite, over plain cells. -/
theorem core_unit {o₀ o₁ o₂ o₃ o₄ n₁ n₂ n₃ d₁ d₂ d₃ d₄ : C} {x : o₀ ⟶ o₁} {p : o₁ ⟶ o₂}
    {q : o₂ ⟶ o₃} {r : o₃ ⟶ o₄} {αB : o₁ ⟶ n₁} {s : n₁ ⟶ n₂} {t : n₂ ⟶ o₃} {u : n₂ ⟶ n₃}
    {t' : n₃ ⟶ o₄} {w : n₁ ⟶ n₃} {rB : o₁ ⟶ n₃} {αD : o₀ ⟶ d₁} {i : d₁ ⟶ d₂} {y₀ : d₂ ⟶ n₁}
    {s' : d₂ ⟶ d₃} {y₁ : d₃ ⟶ n₂} {u' : d₃ ⟶ d₄} {y : d₄ ⟶ n₃} {w' : d₂ ⟶ d₄}
    {iu : d₁ ⟶ d₄} {rD : o₀ ⟶ d₄}
    (W₁ : p ≫ q ⟶ αB ≫ s ≫ t) (N₁ : t ≫ r ⟶ u ≫ t') (Z : s ≫ u ⟶ w) (MB : αB ≫ w ⟶ rB)
    (V : p ≫ q ≫ r ⟶ rB ≫ t') (WG : x ≫ αB ⟶ αD ≫ i ≫ y₀) (ns : y₀ ≫ s ⟶ s' ≫ y₁)
    (nu : y₁ ≫ u ⟶ u' ≫ y) (nw : y₀ ≫ w ⟶ w' ≫ y) (Z' : s' ≫ u' ⟶ w')
    (E : i ≫ w' ⟶ iu) (MD : αD ≫ iu ⟶ rD) (R : x ≫ rB ⟶ rD ≫ y)
    (hF : 𝟙 (p ≫ q ≫ r) ⊗≫ W₁ ▷ r ⊗≫ αB ◁ s ◁ N₁ ⊗≫ αB ◁ Z ▷ t' ⊗≫ MB ▷ t' ⊗≫
      𝟙 (rB ≫ t') = V)
    (hG : 𝟙 (x ≫ αB ≫ w) ⊗≫ WG ▷ w ⊗≫ (αD ≫ i) ◁ nw ⊗≫ αD ◁ E ▷ y ⊗≫ MD ▷ y ⊗≫ 𝟙 (rD ≫ y) =
      x ◁ MB ≫ R)
    (hZ : 𝟙 (y₀ ≫ s ≫ u) ⊗≫ ns ▷ u ⊗≫ s' ◁ nu ⊗≫ Z' ▷ y ⊗≫ 𝟙 (w' ≫ y) = y₀ ◁ Z ≫ nw) :
    𝟙 (x ≫ p ≫ q ≫ r) ⊗≫ x ◁ W₁ ▷ r ⊗≫ WG ▷ (s ≫ t ≫ r) ⊗≫
        αD ◁ i ◁ ns ▷ (t ≫ r) ⊗≫ (αD ≫ i ≫ s' ≫ y₁) ◁ N₁ ⊗≫
        (αD ≫ i ≫ s') ◁ nu ▷ t' ⊗≫ αD ◁ i ◁ Z' ▷ (y ≫ t') ⊗≫ αD ◁ E ▷ (y ≫ t') ⊗≫
        MD ▷ (y ≫ t') ⊗≫ 𝟙 (rD ≫ y ≫ t') =
      𝟙 _ ⊗≫ x ◁ V ⊗≫ R ▷ t' ⊗≫ 𝟙 (rD ≫ y ≫ t') := by
  calc _ = 𝟙 _ ⊗≫ x ◁ W₁ ▷ r ⊗≫ WG ▷ (s ≫ t ≫ r) ⊗≫
          (αD ≫ i) ◁ (ns ▷ (t ≫ r) ≫ (s' ≫ y₁) ◁ N₁) ⊗≫
          (αD ≫ i ≫ s') ◁ nu ▷ t' ⊗≫ αD ◁ i ◁ Z' ▷ (y ≫ t') ⊗≫ αD ◁ E ▷ (y ≫ t') ⊗≫
          MD ▷ (y ≫ t') ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ x ◁ W₁ ▷ r ⊗≫ (WG ▷ (s ≫ t ≫ r) ≫ (αD ≫ i ≫ y₀) ◁ s ◁ N₁) ⊗≫
          (αD ≫ i) ◁ (𝟙 (y₀ ≫ s ≫ u) ⊗≫ ns ▷ u ⊗≫ s' ◁ nu ⊗≫ Z' ▷ y ⊗≫ 𝟙 (w' ≫ y)) ▷ t' ⊗≫
          αD ◁ E ▷ (y ≫ t') ⊗≫ MD ▷ (y ≫ t') ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange ns]
        bicategory
    _ = 𝟙 _ ⊗≫ x ◁ W₁ ▷ r ⊗≫ x ◁ αB ◁ s ◁ N₁ ⊗≫
          (WG ▷ (s ≫ u) ≫ (αD ≫ i ≫ y₀) ◁ Z) ▷ t' ⊗≫ (αD ≫ i) ◁ nw ▷ t' ⊗≫
          αD ◁ E ▷ (y ≫ t') ⊗≫ MD ▷ (y ≫ t') ⊗≫ 𝟙 _ := by
        rw [hZ, ← whisker_exchange WG]
        bicategory
    _ = 𝟙 _ ⊗≫ x ◁ W₁ ▷ r ⊗≫ x ◁ αB ◁ s ◁ N₁ ⊗≫ x ◁ αB ◁ Z ▷ t' ⊗≫
          (𝟙 (x ≫ αB ≫ w) ⊗≫ WG ▷ w ⊗≫ (αD ≫ i) ◁ nw ⊗≫ αD ◁ E ▷ y ⊗≫ MD ▷ y ⊗≫
            𝟙 (rD ≫ y)) ▷ t' ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange WG]
        bicategory
    _ = 𝟙 _ ⊗≫ x ◁ (𝟙 (p ≫ q ≫ r) ⊗≫ W₁ ▷ r ⊗≫ αB ◁ s ◁ N₁ ⊗≫ αB ◁ Z ▷ t' ⊗≫ MB ▷ t' ⊗≫
            𝟙 (rB ≫ t')) ⊗≫ R ▷ t' ⊗≫ 𝟙 _ := by
        rw [hG]
        bicategory
    _ = _ := by rw [hF]

/-- The pieces of the unit cell of a composite, over plain cells, may be merged in either
order. -/
theorem core_unit_exchange {o₀ o₁ o₂ o₃ o₄ n₁ n₂ n₃ d₁ d₂ d₃ d₄ : C} {x : o₀ ⟶ o₁}
    {p : o₁ ⟶ o₂} {q : o₂ ⟶ o₃} {r : o₃ ⟶ o₄} {αB : o₁ ⟶ n₁} {s : n₁ ⟶ n₂} {t : n₂ ⟶ o₃}
    {u : n₂ ⟶ n₃} {t' : n₃ ⟶ o₄} {αD : o₀ ⟶ d₁} {i : d₁ ⟶ d₂} {y₀ : d₂ ⟶ n₁} {s' : d₂ ⟶ d₃}
    {y₁ : d₃ ⟶ n₂} {u' : d₃ ⟶ d₄} {y : d₄ ⟶ n₃} {is : d₁ ⟶ d₃} {iu : d₁ ⟶ d₄}
    {v : d₂ ⟶ d₄} {rD : o₀ ⟶ d₄}
    (W₁ : p ≫ q ⟶ αB ≫ s ≫ t) (N₁ : t ≫ r ⟶ u ≫ t') (WG : x ≫ αB ⟶ αD ≫ i ≫ y₀)
    (ns : y₀ ≫ s ⟶ s' ≫ y₁) (nu : y₁ ≫ u ⟶ u' ≫ y) (Mg : i ≫ s' ⟶ is) (J : is ≫ u' ⟶ iu)
    (Z' : s' ≫ u' ⟶ v) (E : i ≫ v ⟶ iu) (MD : αD ≫ iu ⟶ rD)
    (hM : Mg ▷ u' ≫ J = (α_ i s' u').hom ≫ i ◁ Z' ≫ E) :
    ((α_ x p q).hom ≫ x ◁ W₁ ≫ (α_ x αB (s ≫ t)).inv ≫ WG ▷ (s ≫ t) ≫
        (α_ αD (i ≫ y₀) (s ≫ t)).hom ≫ αD ◁ ((α_ i y₀ (s ≫ t)).hom ≫
          i ◁ ((α_ y₀ s t).inv ≫ ns ▷ t ≫ (α_ s' y₁ t).hom) ≫ (α_ i s' (y₁ ≫ t)).inv ≫
          Mg ▷ (y₁ ≫ t))) ▷ r ⊗≫
      (αD ≫ is) ◁ ((α_ y₁ t r).hom ≫ y₁ ◁ N₁ ≫ (α_ y₁ u t').inv ≫ nu ▷ t' ≫
        (α_ u' y t').hom) ⊗≫
      αD ◁ J ▷ (y ≫ t') ⊗≫ MD ▷ (y ≫ t') =
    𝟙 (((x ≫ p) ≫ q) ≫ r) ⊗≫ x ◁ W₁ ▷ r ⊗≫ WG ▷ (s ≫ t ≫ r) ⊗≫
      αD ◁ i ◁ ns ▷ (t ≫ r) ⊗≫ (αD ≫ i ≫ s' ≫ y₁) ◁ N₁ ⊗≫
      (αD ≫ i ≫ s') ◁ nu ▷ t' ⊗≫ αD ◁ i ◁ Z' ▷ (y ≫ t') ⊗≫ αD ◁ E ▷ (y ≫ t') ⊗≫
      MD ▷ (y ≫ t') := by
  calc _ = 𝟙 _ ⊗≫ x ◁ W₁ ▷ r ⊗≫ WG ▷ (s ≫ t ≫ r) ⊗≫ αD ◁ i ◁ ns ▷ (t ≫ r) ⊗≫
          αD ◁ (Mg ▷ (y₁ ≫ t ≫ r) ≫ is ◁ y₁ ◁ N₁) ⊗≫
          (αD ≫ is) ◁ nu ▷ t' ⊗≫ αD ◁ J ▷ (y ≫ t') ⊗≫ MD ▷ (y ≫ t') := by bicategory
    _ = 𝟙 _ ⊗≫ x ◁ W₁ ▷ r ⊗≫ WG ▷ (s ≫ t ≫ r) ⊗≫ αD ◁ i ◁ ns ▷ (t ≫ r) ⊗≫
          (αD ≫ i ≫ s' ≫ y₁) ◁ N₁ ⊗≫
          αD ◁ (Mg ▷ (y₁ ≫ u) ≫ is ◁ nu) ▷ t' ⊗≫
          αD ◁ J ▷ (y ≫ t') ⊗≫ MD ▷ (y ≫ t') := by
        rw [← whisker_exchange Mg (y₁ ◁ N₁)]
        bicategory
    _ = 𝟙 _ ⊗≫ x ◁ W₁ ▷ r ⊗≫ WG ▷ (s ≫ t ≫ r) ⊗≫ αD ◁ i ◁ ns ▷ (t ≫ r) ⊗≫
          (αD ≫ i ≫ s' ≫ y₁) ◁ N₁ ⊗≫ (αD ≫ i ≫ s') ◁ nu ▷ t' ⊗≫
          αD ◁ (Mg ▷ u' ≫ J) ▷ (y ≫ t') ⊗≫ MD ▷ (y ≫ t') := by
        rw [← whisker_exchange Mg nu]
        bicategory
    _ = _ := by
        rw [hM]
        bicategory

end Generic

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {P : Type u₄} [Bicategory.{w₄, v₄} P]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {D : ModuleTwoCategory MC P}
  (F : ModuleTwoFunctor A B) (G : ModuleTwoFunctor B D)

/-- The image of the unit equation of a module 2-functor under a pseudofunctor. -/
theorem map_unit_axiom (a : C) (m : M) :
    let K := G.toPseudofunctor
    let αB := B.assocApp a MC.tensorUnit.unit (F.obj m)
    let s := B.actHom (𝟙 a) (F.χApp MC.tensorUnit.unit m)
    let t := F.χApp a (A.actObj MC.tensorUnit.unit m)
    let u := B.actHom (𝟙 a) (F.map (A.unitApp m))
    let w := B.actHom (𝟙 a) (B.unitApp (F.obj m))
    let p := F.χApp (MC.tensorObj a MC.tensorUnit.unit) m
    let q := F.map (A.assocApp a MC.tensorUnit.unit m)
    let r := F.map (A.actHom (𝟙 a) (A.unitApp m))
    let t' := F.χApp a m
    let rB := B.actHom (MC.tensorUnit.rApp a) (𝟙 (F.obj m))
    𝟙 (K.map p ≫ K.map q ≫ K.map r) ⊗≫
        ((K.mapComp p q).inv ≫ K.map₂ (F.ω a MC.tensorUnit.unit m).hom ≫
          (K.mapComp₃ αB s t).hom) ▷ K.map r ⊗≫
        K.map αB ◁ K.map s ◁ (K.mapSquare (F.χNat (𝟙 a) (A.unitApp m))).inv ⊗≫
        K.map αB ◁ ((K.mapComp s u).inv ≫ K.map₂
          (B.actComp (𝟙 a) (𝟙 a) (F.χApp MC.tensorUnit.unit m) (F.map (A.unitApp m)) ≪≫
            B.actHomIso (λ_ (𝟙 a)) (F.γ m).symm).hom) ▷ K.map t' ⊗≫
        ((K.mapComp αB w).inv ≫ K.map₂ (B.mu a (F.obj m)).inv) ▷ K.map t' ⊗≫
        𝟙 (K.map rB ≫ K.map t') =
      K.map p ◁ ((K.mapComp q r).inv ≫
          K.map₂ ((F.mapComp _ _).inv ≫ F.map₂ (A.mu a m).inv)) ≫
        (K.mapSquare (F.χNat (MC.tensorUnit.rApp a) (𝟙 m))).inv ≫
          K.map₂ (B.actHomIso (Iso.refl (MC.tensorUnit.rApp a))
            (F.toPseudofunctor.mapId m)).hom ▷ K.map t' := by
  intro K αB s t u w p q r t' rB
  have h := congrArg (fun z => ((K.mapComp p q).inv ▷ K.map r ≫ (K.mapComp (p ≫ q) r).inv) ≫
    K.map₂ z ≫ (K.mapComp rB t').hom) (F.unit_axiom a m)
  dsimp only [K, αB, s, t, u, w, p, q, r, t', rB] at h ⊢
  simp [bicategoricalComp, core_map₂_associator_inv, Pseudofunctor.mapSquare,
    Pseudofunctor.mapComp₃] at h ⊢
  rw [← cancel_epi (α_ _ _ _).hom, Iso.hom_inv_id_assoc]
  exact h

/-- The inverse naturality cells of a strong transformation commute with 2-cells. -/
theorem naturality_naturality_inv {B C : Type*} [Bicategory B] [Bicategory C] {P Q : B ⥤ᵖ C}
    (θ : P ⟶ Q) {a b : B} {f g : a ⟶ b} (e : f ⟶ g) :
    θ.app a ◁ Q.map₂ e ≫ (θ.naturality g).inv = (θ.naturality f).inv ≫ P.map₂ e ▷ θ.app b := by
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
  exact (θ.naturality_naturality e).symm

/-- The three pieces of the unit cell of a composite, merged in the two orders. -/
theorem unit_merge (a : C) (m : M) :
    (D.actComp (𝟙 a) (𝟙 a) (G.χApp MC.tensorUnit.unit (F.obj m))
          (G.map (F.χApp MC.tensorUnit.unit m)) ≪≫
        D.actHomIso (λ_ (𝟙 a)) (Iso.refl (compχApp F G MC.tensorUnit.unit m))).hom ▷ D.actHom (𝟙 a)
            (G.map (F.map (A.unitApp m))) ≫
      (D.actComp (𝟙 a) (𝟙 a) (compχApp F G MC.tensorUnit.unit m)
          (G.map (F.map (A.unitApp m))) ≪≫
        D.actHomIso (λ_ (𝟙 a)) (compγ F G m).symm).hom =
      (α_ _ _ _).hom ≫ D.actHom (𝟙 a) (G.χApp MC.tensorUnit.unit (F.obj m)) ◁
        ((D.act.mapComp (𝟙 a ×ₘ G.map (F.χApp MC.tensorUnit.unit m))
              (𝟙 a ×ₘ G.map (F.map (A.unitApp m)))).inv ≫
          D.act.map₂ ((λ_ (𝟙 a)).hom ×ₘ ((G.mapComp _ _).inv ≫ G.map₂ (F.γ m).inv))) ≫
        (D.actComp (𝟙 a) (𝟙 a) (G.χApp MC.tensorUnit.unit (F.obj m))
            (G.map (B.unitApp (F.obj m))) ≪≫
          D.actHomIso (λ_ (𝟙 a)) (G.γ (F.obj m)).symm).hom := by
  refine map₂_merge D.act _ _ _ _ (Prod.ext ?_ ?_)
  · change (λ_ (𝟙 a)).hom ▷ 𝟙 a ≫ (λ_ (𝟙 a)).hom =
      (α_ (𝟙 a) (𝟙 a) (𝟙 a)).hom ≫ 𝟙 a ◁ (λ_ (𝟙 a)).hom ≫ (λ_ (𝟙 a)).hom
    bicategory
  · change 𝟙 _ ▷ G.map (F.map (A.unitApp m)) ≫ (compγ F G m).inv =
      (α_ _ _ _).hom ≫ G.χApp MC.tensorUnit.unit (F.obj m) ◁
        ((G.mapComp _ _).inv ≫ G.map₂ (F.γ m).inv) ≫ (G.γ (F.obj m)).inv
    simp [compγ, compχApp]

/-- The unit equation of the second factor, at the image of an object. -/
theorem unit_axiom_eq (a : C) (m : M) :
    𝟙 _ ⊗≫ (G.ω a MC.tensorUnit.unit (F.obj m)).hom ▷
        G.map (B.actHom (𝟙 a) (B.unitApp (F.obj m))) ⊗≫
      (D.assocApp a MC.tensorUnit.unit (G.obj (F.obj m)) ≫
          D.actHom (𝟙 a) (G.χApp MC.tensorUnit.unit (F.obj m))) ◁
        (G.χNat (𝟙 a) (B.unitApp (F.obj m))).inv ⊗≫
      D.assocApp a MC.tensorUnit.unit (G.obj (F.obj m)) ◁
        (D.actComp (𝟙 a) (𝟙 a) (G.χApp MC.tensorUnit.unit (F.obj m))
            (G.map (B.unitApp (F.obj m))) ≪≫
          D.actHomIso (λ_ (𝟙 a)) (G.γ (F.obj m)).symm).hom ▷ G.χApp a (F.obj m) ⊗≫
      (D.mu a (G.obj (F.obj m))).inv ▷ G.χApp a (F.obj m) ⊗≫ 𝟙 _ =
      G.χApp (MC.tensorObj a MC.tensorUnit.unit) (F.obj m) ◁
          ((G.mapComp _ _).inv ≫ G.map₂ (B.mu a (F.obj m)).inv) ≫
        ((G.χNat (MC.tensorUnit.rApp a) (𝟙 (F.obj m))).inv ≫
          (D.actHomIso (Iso.refl (MC.tensorUnit.rApp a)) (G.toPseudofunctor.mapId (F.obj m))).hom ▷
            G.χApp a (F.obj m)) := by
  have h := G.unit_axiom a (F.obj m)
  simp [bicategoricalComp] at h ⊢
  rw [← cancel_epi (α_ _ _ _).hom, Iso.hom_inv_id_assoc]
  exact h

/-- The squares of `χ` of the second factor move past the unit cell of the first. -/
theorem χNat_unit_merge (a : C) (m : M) :
    𝟙 (G.χApp a (B.actObj MC.tensorUnit.unit (F.obj m)) ≫
          G.map (B.actHom (𝟙 a) (F.χApp MC.tensorUnit.unit m)) ≫
          G.map (B.actHom (𝟙 a) (F.map (A.unitApp m)))) ⊗≫
        (G.χNat (𝟙 a) (F.χApp MC.tensorUnit.unit m)).inv ▷
          G.map (B.actHom (𝟙 a) (F.map (A.unitApp m))) ⊗≫
        D.actHom (𝟙 a) (G.map (F.χApp MC.tensorUnit.unit m)) ◁
          (G.χNat (𝟙 a) (F.map (A.unitApp m))).inv ⊗≫
        ((D.act.mapComp (𝟙 a ×ₘ G.map (F.χApp MC.tensorUnit.unit m))
              (𝟙 a ×ₘ G.map (F.map (A.unitApp m)))).inv ≫
            D.act.map₂ ((λ_ (𝟙 a)).hom ×ₘ ((G.mapComp _ _).inv ≫ G.map₂ (F.γ m).inv))) ▷
          G.χApp a (F.obj m) ⊗≫
        𝟙 (D.actHom (𝟙 a) (G.map (B.unitApp (F.obj m))) ≫ G.χApp a (F.obj m)) =
      G.χApp a (B.actObj MC.tensorUnit.unit (F.obj m)) ◁
          ((G.mapComp _ _).inv ≫ G.map₂ (B.actComp (𝟙 a) (𝟙 a) (F.χApp MC.tensorUnit.unit m)
            (F.map (A.unitApp m)) ≪≫ B.actHomIso (λ_ (𝟙 a)) (F.γ m).symm).hom) ≫
        (G.χNat (𝟙 a) (B.unitApp (F.obj m))).inv := by
  have hZ := naturality_inv_merge G.χ (a := (a, B.actObj MC.tensorUnit.unit (F.obj m)))
    (f := 𝟙 a ×ₘ F.χApp MC.tensorUnit.unit m) (g := 𝟙 a ×ₘ F.map (A.unitApp m))
    (h := 𝟙 a ×ₘ B.unitApp (F.obj m)) ((λ_ (𝟙 a)).hom ×ₘ (F.γ m).inv)
  have eZ : ((B.act.comp G.toPseudofunctor).mapComp (𝟙 a ×ₘ F.χApp MC.tensorUnit.unit m)
        (𝟙 a ×ₘ F.map (A.unitApp m))).inv ≫
      (B.act.comp G.toPseudofunctor).map₂ (g := 𝟙 a ×ₘ B.unitApp (F.obj m))
        ((λ_ (𝟙 a)).hom ×ₘ (F.γ m).inv) =
      (G.mapComp _ _).inv ≫ G.map₂ (B.actComp (𝟙 a) (𝟙 a) (F.χApp MC.tensorUnit.unit m)
        (F.map (A.unitApp m)) ≪≫ B.actHomIso (λ_ (𝟙 a)) (F.γ m).symm).hom := by
    change ((G.mapComp _ _).inv ≫ G.map₂ (B.act.mapComp (𝟙 a ×ₘ F.χApp MC.tensorUnit.unit m)
        (𝟙 a ×ₘ F.map (A.unitApp m))).inv) ≫
      G.map₂ (B.act.map₂ (f := (𝟙 a ≫ 𝟙 a) ×ₘ (F.χApp _ m ≫ F.map (A.unitApp m)))
        (g := 𝟙 a ×ₘ B.unitApp (F.obj m)) ((λ_ (𝟙 a)).hom ×ₘ (F.γ m).inv)) =
      (G.mapComp _ _).inv ≫ G.map₂
          ((B.act.mapComp (𝟙 a ×ₘ F.χApp MC.tensorUnit.unit m) (𝟙 a ×ₘ F.map (A.unitApp m))).inv ≫
        B.act.map₂ (f := (𝟙 a ≫ 𝟙 a) ×ₘ (F.χApp _ m ≫ F.map (A.unitApp m)))
        (g := 𝟙 a ×ₘ B.unitApp (F.obj m)) ((λ_ (𝟙 a)).hom ×ₘ (F.γ m).inv))
    simp
  have eZ' : ((((Pseudofunctor.id C).prod G.toPseudofunctor).comp D.act).mapComp
        (𝟙 a ×ₘ F.χApp MC.tensorUnit.unit m) (𝟙 a ×ₘ F.map (A.unitApp m))).inv ≫
      (((Pseudofunctor.id C).prod G.toPseudofunctor).comp D.act).map₂
        (g := 𝟙 a ×ₘ B.unitApp (F.obj m)) ((λ_ (𝟙 a)).hom ×ₘ (F.γ m).inv) =
      (D.act.mapComp (𝟙 a ×ₘ G.map (F.χApp MC.tensorUnit.unit m))
          (𝟙 a ×ₘ G.map (F.map (A.unitApp m)))).inv ≫
        D.act.map₂ ((λ_ (𝟙 a)).hom ×ₘ ((G.mapComp _ _).inv ≫ G.map₂ (F.γ m).inv)) := by
    change ((D.act.mapComp (𝟙 a ×ₘ G.map (F.χApp MC.tensorUnit.unit m))
        (𝟙 a ×ₘ G.map (F.map (A.unitApp m)))).inv ≫ D.act.map₂ (f := (𝟙 a ≫ 𝟙 a) ×ₘ _)
        (g := (𝟙 a ≫ 𝟙 a) ×ₘ _) ((𝟙 (𝟙 a ≫ 𝟙 a)) ×ₘ
          (G.mapComp (F.χApp MC.tensorUnit.unit m) (F.map (A.unitApp m))).inv)) ≫
      D.act.map₂ (f := (𝟙 a ≫ 𝟙 a) ×ₘ G.map (F.χApp _ m ≫ F.map (A.unitApp m)))
        (g := 𝟙 a ×ₘ G.map (B.unitApp (F.obj m))) ((λ_ (𝟙 a)).hom ×ₘ G.map₂ (F.γ m).inv) = _
    rw [Category.assoc, ← PrelaxFunctor.map₂_comp]
    congr 2
    exact Prod.ext (Category.id_comp _) rfl
  rw [eZ, eZ'] at hZ
  simp [bicategoricalComp] at hZ ⊢
  rw [← cancel_epi (α_ _ _ _).hom, Iso.hom_inv_id_assoc]
  simp only [← comp_whiskerRight, ← whiskerLeft_comp_assoc]
  exact hZ

/-- The composite of two module 2-functors satisfies the unit equation. -/
theorem comp_unit_axiom (a : C) (m : M) :
    (compω F G a MC.tensorUnit.unit m).hom ▷ G.map (F.map (A.actHom (𝟙 a) (A.unitApp m))) ⊗≫
      (D.assocApp a MC.tensorUnit.unit (G.obj (F.obj m)) ≫
          D.actHom (𝟙 a) (compχApp F G MC.tensorUnit.unit m)) ◁
        (compχNat F G (𝟙 a) (A.unitApp m)).inv ⊗≫
      D.assocApp a MC.tensorUnit.unit (G.obj (F.obj m)) ◁
        (D.actComp (𝟙 a) (𝟙 a) (compχApp F G MC.tensorUnit.unit m)
            (G.map (F.map (A.unitApp m))) ≪≫
          D.actHomIso (λ_ (𝟙 a)) (compγ F G m).symm).hom ▷ compχApp F G a m ⊗≫
      (D.mu a (G.obj (F.obj m))).inv ▷ compχApp F G a m =
    𝟙 _ ⊗≫
      compχApp F G (MC.tensorObj a MC.tensorUnit.unit) m ◁
        (((G.mapComp (F.map (A.assocApp a MC.tensorUnit.unit m))
              (F.map (A.actHom (𝟙 a) (A.unitApp m)))).inv ≫
            G.map₂ (F.mapComp _ _).inv) ≫ G.map₂ (F.map₂ (A.mu a m).inv)) ⊗≫
      ((compχNat F G (MC.tensorUnit.rApp a) (𝟙 m)).inv ≫
        (D.actHomIso (Iso.refl (MC.tensorUnit.rApp a))
            (G.toPseudofunctor.map₂Iso (F.toPseudofunctor.mapId m) ≪≫
              G.toPseudofunctor.mapId (F.obj m))).hom ▷ compχApp F G a m) := by
  have merge := unit_merge F G a m
  have key := core_unit (hF := map_unit_axiom F G a m) (hG := unit_axiom_eq F G a m)
    (hZ := χNat_unit_merge F G a m)
  have hR := naturality_naturality_inv G.χ
    (f := MC.tensorUnit.rApp a ×ₘ F.map (𝟙 m)) (g := MC.tensorUnit.rApp a ×ₘ 𝟙 (F.obj m))
    ((𝟙 _) ×ₘ (F.mapId m).hom)
  unfold compχApp at merge ⊢
  have hX := core_unit_exchange (hM := merge)
    (t' := G.map (F.χApp a m)) (y := G.χApp a (F.obj m))
    ((G.mapComp (F.χApp (MC.tensorObj a MC.tensorUnit.unit) m)
        (F.map (A.assocApp a MC.tensorUnit.unit m))).inv ≫
      G.map₂ (F.ω a MC.tensorUnit.unit m).hom ≫ (G.toPseudofunctor.mapComp₃ _ _ _).hom)
    (G.toPseudofunctor.mapSquare (F.χNat (𝟙 a) (A.unitApp m))).inv
    (G.ω a MC.tensorUnit.unit (F.obj m)).hom
    (G.χNat (𝟙 a) (F.χApp MC.tensorUnit.unit m)).inv
    (G.χNat (𝟙 a) (F.map (A.unitApp m))).inv
    (MD := (D.mu a (G.obj (F.obj m))).inv)
  refine Eq.trans ?_ (hX.trans ?_)
  · simp only [compω, compχNat, compχApp, pasteNat, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
      Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
      whiskerRightIso_inv, PrelaxFunctor.map₂Iso_hom, Category.assoc]
  have hR' : G.χApp (MC.tensorObj a MC.tensorUnit.unit) (F.obj m) ◁
        G.map₂ (B.actHomIso (Iso.refl (MC.tensorUnit.rApp a)) (F.toPseudofunctor.mapId m)).hom ≫
      (G.χNat (MC.tensorUnit.rApp a) (𝟙 (F.obj m))).inv =
      (G.χNat (MC.tensorUnit.rApp a) (F.map (𝟙 m))).inv ≫
        (D.actHomIso (Iso.refl (MC.tensorUnit.rApp a))
          (G.toPseudofunctor.map₂Iso (F.toPseudofunctor.mapId m))).hom ▷ G.χApp a (F.obj m) := hR
  have hD : (D.actHomIso (Iso.refl (MC.tensorUnit.rApp a))
        (G.toPseudofunctor.map₂Iso (F.toPseudofunctor.mapId m) ≪≫
          G.toPseudofunctor.mapId (F.obj m))).hom =
      (D.actHomIso (Iso.refl (MC.tensorUnit.rApp a))
          (G.toPseudofunctor.map₂Iso (F.toPseudofunctor.mapId m))).hom ≫
        (D.actHomIso (Iso.refl (MC.tensorUnit.rApp a))
            (G.toPseudofunctor.mapId (F.obj m))).hom := by
    simp [ActionData.actHomIso, ← PrelaxFunctor.map₂_comp]
  refine Eq.trans ?_ ((congrArg (fun z => 𝟙 _ ⊗≫ z ⊗≫ 𝟙 _) key).trans ?_)
  · simp [bicategoricalComp]
  calc _ = 𝟙 _ ⊗≫ (G.χApp (MC.tensorObj a MC.tensorUnit.unit) (F.obj m) ≫
            G.map (F.χApp (MC.tensorObj a MC.tensorUnit.unit) m)) ◁
          ((G.mapComp _ _).inv ≫ G.map₂ ((F.mapComp _ _).inv ≫ F.map₂ (A.mu a m).inv)) ⊗≫
          G.χApp (MC.tensorObj a MC.tensorUnit.unit) (F.obj m) ◁
            (G.toPseudofunctor.mapSquare (F.χNat (MC.tensorUnit.rApp a) (𝟙 m))).inv ⊗≫
          ((G.χApp (MC.tensorObj a MC.tensorUnit.unit) (F.obj m) ◁
              G.map₂ (B.actHomIso (Iso.refl (MC.tensorUnit.rApp a))
                (F.toPseudofunctor.mapId m)).hom ≫
            (G.χNat (MC.tensorUnit.rApp a) (𝟙 (F.obj m))).inv) ▷ G.map (F.χApp a m)) ⊗≫
          (D.actHomIso (Iso.refl (MC.tensorUnit.rApp a)) (G.toPseudofunctor.mapId (F.obj m))).hom ▷
            (G.χApp a (F.obj m) ≫ G.map (F.χApp a m)) := by bicategory
    _ = _ := by
      rw [hR', hD]
      simp only [compχNat, pasteNat, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
        whiskerRightIso_inv, PrelaxFunctor.map₂_comp]
      bicategory

end HigherFusion.ModuleTwoFunctor
