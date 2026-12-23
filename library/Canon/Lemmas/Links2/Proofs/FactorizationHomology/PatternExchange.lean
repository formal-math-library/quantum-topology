import Canon.Lemmas.Links2.Proofs.Category.CoendCrossing
import Canon.Lemmas.Links2.Proofs.FactorizationHomology.PatternCrossing
import Canon.Other.Proofs.Lemmas.Category.Pattern.JumpTwoPoints
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternValue
import Canon.Published2.PatternExchange

/-!
# The exchange relations of a gluing pattern

The proofs describe how an object jumps round a handle by a natural automorphism of the functor of
free modules over an algebra, and ask that two jumps can be made in either order.  Officially a
handle gives a map from the coend algebra to the algebra, and these maps satisfy the exchange
relations of the pattern: a cross relation for each two handles and the reflection equation for each
handle.  Natural endomorphisms of the functor of free modules are the same as maps from the coend
algebra, and under this correspondence the two conditions are equivalent.

## Main definition

* `Published2.Links.FactorizationHomology.coendMap`: the map from the coend algebra that belongs to
  a natural endomorphism of the functor of free modules.

## Main results

* `Published2.Links.FactorizationHomology.bijective_coendMap`: this correspondence is one to one.
* `Published2.Links.FactorizationHomology.jumpsExchange_iff`: the two conditions are equivalent.
-/

open CategoryTheory Limits MonoidalCategory MonObj ExactPairing
open Canon (freeModule freeModuleExtend freeModuleValue freeModuleTensorMap passToFront)
open Canon.ListedMove (JumpsCommute)
open Published2.Links.Category (toCoendAlgebra)

universe v u

noncomputable section

namespace Published2.Links.FactorizationHomology

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {a : Mon C}

/-- The values of a natural endomorphism of the free module functor are natural. -/
private theorem value_naturality (J : freeModule a ⟶ freeModule a) {x y : C} (f : x ⟶ y) :
    f ≫ freeModuleValue a (J.app y) = freeModuleValue a (J.app x) ≫ a.X ◁ f := by
  have h := congrArg (freeModuleValue a) (J.naturality f)
  rwa [← Canon.freeModuleExtend_value a (J.app x), ← Canon.freeModuleExtend_value a (J.app y),
    Canon.map_comp_freeModuleExtend, Canon.freeModuleExtend_comp_map,
    Canon.freeModuleValue_extend, Canon.freeModuleValue_extend] at h

/-- The values of a natural endomorphism of the free module functor, as maps out of the pairs of an
object and its dual. -/
private def cowedge (J : freeModule a ⟶ freeModule a) : Canon.CoendCowedge C where
  pt := a.X
  ι V _ := (tensorRightHomEquiv (Vᘁ) V (Vᘁ) a.X).symm (freeModuleValue a (J.app (Vᘁ)))
  dinatural {V W} _ _ f := by
    rw [← tensorRightHomEquiv_symm_naturality, value_naturality]
    simp only [tensorRightHomEquiv, Equiv.coe_fn_symm_mk, comp_whiskerRight, Category.assoc]
    rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
      rightAdjointMate_comp_evaluation, whisker_exchange_assoc, associator_naturality_right_assoc,
      whiskerLeft_comp_assoc]

variable [BraidedCategory C] (F : Canon.CoendAlgebra C)

/-- The map from the coend algebra to an algebra `a` that belongs to a natural endomorphism of the
functor of free modules over `a`. -/
def coendMap (J : freeModule a ⟶ freeModule a) : F.pt ⟶ a.X :=
  (F.isUniversal (cowedge J)).choose

/-- On an object with a left dual the endomorphism is the jump into the coend algebra followed by
this map. -/
theorem app_eq_coendMap (J : freeModule a ⟶ freeModule a) (V x : C) [ExactPairing V x] :
    J.app x = freeModuleExtend a (F.pairJump V x ≫ coendMap F J ▷ x) := by
  have h : F.ιPair V x ≫ coendMap F J =
      (tensorRightHomEquiv x V x a.X).symm (freeModuleValue a (J.app x)) :=
    @(F.isUniversal (cowedge J)).choose_spec.1 V ⟨x⟩
  rw [Canon.CoendCowedge.pairJump, ← tensorRightHomEquiv_naturality, h, Equiv.apply_symm_apply,
    Canon.freeModuleExtend_value]

variable {F}

/-- The jumps of two objects, with an exchange of the objects between them. -/
private def jumps (F : Canon.CoendAlgebra C) (V x W y : C) [ExactPairing V x] [ExactPairing W y]
    (b : x ⊗ y ⟶ y ⊗ x) : x ⊗ y ⟶ (F.pt ⊗ F.pt) ⊗ (y ⊗ x) :=
  F.pairJump V x ▷ y ≫ (α_ _ _ _).hom ≫
    F.pt ◁ (b ≫ F.pairJump W y ▷ x ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv

/-- Two jumps, along maps of the coend and with any exchange of the objects between them. -/
private theorem jump_comp_jump (f g : F.pt ⟶ a.X) (V x W y : C) [ExactPairing V x]
    [ExactPairing W y] (b : x ⊗ y ⟶ y ⊗ x) :
    freeModuleTensorMap a (freeModuleExtend a (F.pairJump V x ≫ f ▷ x)) y ≫ (freeModule a).map b ≫
        freeModuleTensorMap a (freeModuleExtend a (F.pairJump W y ≫ g ▷ y)) x =
      freeModuleExtend a (jumps F V x W y b ≫ ((f ⊗ₘ g) ≫ μ[a.X]) ▷ (y ⊗ x)) := by
  simp only [Canon.freeModuleTensorMap_extend, Canon.map_comp_freeModuleExtend,
    Canon.freeModuleExtend_comp]
  congr 1
  rw [comp_whiskerRight (f ⊗ₘ g), jumps]
  calc
    _ = 𝟙 _ ⊗≫ F.pairJump V x ▷ y ⊗≫ (f ▷ (x ⊗ y) ≫
          a.X ◁ (b ≫ F.pairJump W y ▷ x)) ⊗≫ a.X ◁ g ▷ (y ⊗ x) ⊗≫
            μ[a.X] ▷ (y ⊗ x) := by monoidal
    _ = _ := by
      rw [← whisker_exchange]; simp only [MonoidalCategory.tensorHom_def]; monoidal

/-- A map next to an object that is braided past another one. -/
private theorem braiding_conj (x : C) {y z : C} (f : y ⟶ z ⊗ y) :
    (β_ y x).inv ≫ f ▷ x ≫ (α_ _ _ _).hom ≫ z ◁ (β_ y x).hom =
      x ◁ f ≫ (α_ _ _ _).inv ≫ (β_ z x).inv ▷ y ≫ (α_ _ _ _).hom := by
  rw [← BraidedCategory.braiding_inv_naturality_right_assoc,
    BraidedCategory.braiding_tensor_left_inv]
  simp

private theorem doubleJump_eq (V x W y : C) [ExactPairing V x] [ExactPairing W y] :
    F.doubleJump V x W y = (β_ y x).inv ≫ jumps F W y V x (β_ y x).hom := by
  have h := braiding_conj x (F.pairJump W y)
  simp only [jumps, Canon.CoendCowedge.doubleJump, whiskerLeft_comp, Category.assoc]
  rw [← reassoc_of% h]

private theorem jumpBeforeJump_eq (V x W y : C) [ExactPairing V x] [ExactPairing W y] :
    F.jumpBeforeJump V x W y = jumps F V x W y (β_ y x).inv ≫ (F.pt ⊗ F.pt) ◁ (β_ y x).hom := by
  have h := braiding_conj x (F.pairJump W y)
  simp only [jumps, Canon.CoendCowedge.jumpBeforeJump, ← h]
  monoidal

/-- The jumps of exchanged objects in the two orders differ by a map `X` of the square of the
coend. -/
private def IsExchange (F : Canon.CoendAlgebra C) (X : F.pt ⊗ F.pt ⟶ F.pt ⊗ F.pt) (s₀ s₁ s₃ : Prop)
    [Decidable s₀] [Decidable s₁] [Decidable s₃] : Prop :=
  ∀ (V x W y : C) [ExactPairing V x] [ExactPairing W y],
    jumps F V x W y (passToFront s₁ x y).hom = (passToFront s₀ x y).hom ≫
      jumps F W y V x (β_ y x).hom ≫ X ▷ (x ⊗ y) ≫ (F.pt ⊗ F.pt) ◁ (passToFront s₃ x y).hom

variable {s₀ s₁ s₂ s₃ : Prop} [Decidable s₀] [Decidable s₁] [Decidable s₂] [Decidable s₃]

private theorem isExchange_unlinked (h₀ : s₀) (h₁ : s₁) (h₃ : s₃) :
    IsExchange F (β_ F.pt F.pt).hom s₀ s₁ s₃ := fun V x W y _ _ => by
  rw [Canon.passToFront_pos h₀, Canon.passToFront_pos h₁, Canon.passToFront_pos h₃, Iso.symm_hom,
    ← reassoc_of% doubleJump_eq V x W y, ← Category.assoc, ← Canon.CoendCowedge.jumpBeforeJump_eq,
    jumpBeforeJump_eq]
  simp

private theorem isExchange_nested {N : F.pt ⊗ F.pt ≅ F.pt ⊗ F.pt} (hN : Canon.IsNestedCrossing F N)
    (h₀ : s₀) (h₁ : ¬s₁) (h₃ : ¬s₃) : IsExchange F N.hom s₀ s₁ s₃ := fun V x W y _ _ => by
  rw [Canon.passToFront_pos h₀, Canon.passToFront_neg h₁, Canon.passToFront_neg h₃, Iso.symm_hom,
    ← reassoc_of% doubleJump_eq V x W y]
  exact Canon.CoendAlgebra.nested_eq hN V x W y

private theorem isExchange_linked {L : F.pt ⊗ F.pt ≅ F.pt ⊗ F.pt} (hL : Canon.IsLinkedCrossing F L)
    (h₀ : s₀) (h₁ : ¬s₁) (h₃ : s₃) : IsExchange F L.hom s₀ s₁ s₃ := fun V x W y _ _ => by
  rw [Canon.passToFront_pos h₀, Canon.passToFront_neg h₁, Canon.passToFront_pos h₃, Iso.symm_hom,
    ← reassoc_of% doubleJump_eq V x W y, ← Category.assoc (F.doubleJump V x W y),
    ← Canon.CoendAlgebra.linked_eq hL V x W y, Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
  simp only [Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.comp_id]
  rfl

private theorem isExchange_same {N : F.pt ⊗ F.pt ≅ F.pt ⊗ F.pt} (hN : Canon.IsNestedCrossing F N)
    (h₀ : ¬s₀) (h₁ : ¬s₁) (h₃ : s₃) : IsExchange F N.inv s₀ s₁ s₃ := fun V x W y _ _ => by
  have h : jumps F W y V x (β_ y x).hom = _ := Canon.CoendAlgebra.nested_eq hN W y V x
  rw [Canon.passToFront_neg h₀, Canon.passToFront_neg h₁, Canon.passToFront_pos h₃, Iso.symm_hom, h,
    doubleJump_eq]
  simp only [Category.assoc]
  rw [whisker_exchange_assoc]
  simp

variable [IsLocallyFinitelyPresentable.{v} C]
  (hd : ∀ x : C, IsFinitelyPresentable.{v} x → Nonempty (HasLeftDual x))

include hd in
/-- Natural endomorphisms of the functor of free modules over an algebra are the same as maps from
the coend algebra to it. -/
theorem bijective_coendMap :
    Function.Bijective (coendMap F : (freeModule a ⟶ freeModule a) → (F.pt ⟶ a.X)) := by
  have : PreservesColimitsOfSize.{v, v} (freeModule a) :=
    (Canon.freeModuleAdjunction a).leftAdjoint_preservesColimits
  let j := Canon.smallCompacts (C := C)
  have d (b) : HasLeftDual (j.obj b) := (hd _ (Canon.isFinitelyPresentable_smallCompacts b)).some
  have hj := Canon.whiskerLeft_bijective_of_isDense j (freeModule a) (freeModule a)
  refine ⟨fun J J' h => hj.1 (NatTrans.ext (funext fun b => ?_)), fun f => ?_⟩
  · exact (app_eq_coendMap F J (ᘁ(j.obj b)) _).trans
      (h ▸ (app_eq_coendMap F J' (ᘁ(j.obj b)) _).symm)
  · let t (V x : C) [ExactPairing V x] := freeModuleExtend a (F.pairJump V x ≫ f ▷ x)
    have ht {V x V₁ x₁ : C} [ExactPairing V x] [ExactPairing V₁ x₁] (g : x ⟶ x₁) :
        (freeModule a).map g ≫ t V₁ x₁ = t V x ≫ (freeModule a).map g := by
      simp only [t]
      rw [Canon.map_comp_freeModuleExtend, Canon.freeModuleExtend_comp_map, Category.assoc,
        ← whisker_exchange, ← reassoc_of% F.pairJump_naturality g
          (@leftAdjointMate C _ _ x x₁ ⟨V⟩ ⟨V₁⟩ g)
          (@coevaluation_comp_leftAdjointMate C _ _ x x₁ ⟨V⟩ ⟨V₁⟩ g)
          (@leftAdjointMate_comp_evaluation C _ _ x x₁ ⟨V⟩ ⟨V₁⟩ g).symm]
    obtain ⟨J, hJ⟩ := hj.2
      { app := fun b => t (ᘁ(j.obj b)) (j.obj b)
        naturality := fun _ _ g => ht (j.map g) }
    refine ⟨J, (F.isUniversal (cowedge J)).unique (F.isUniversal (cowedge J)).choose_spec.1
      fun V _ => ?_⟩
    have h : J.app (Vᘁ) = t V (Vᘁ) :=
      (isColimitOfPreserves (freeModule a) (j.denseAt (Vᘁ))).hom_ext fun g => by
        have h0 : ((Functor.LeftExtension.mk (𝟭 C) j.rightUnitor.inv).coconeAt (Vᘁ)).ι.app g =
          g.hom := Category.id_comp g.hom
        simp only [Functor.mapCocone_ι_app, h0]
        exact (J.naturality g.hom).trans ((congrArg (· ≫ _) congr(($hJ).app g.left)).trans
          (ht (V := ᘁ(j.obj g.left)) g.hom).symm)
    refine (Equiv.eq_symm_apply _).2 ((tensorRightHomEquiv_naturality (F.ι V) f).trans ?_)
    rw [h, Canon.freeModuleValue_extend]
    rfl

variable [∀ X : C, (tensorLeft X).IsLeftAdjoint]

include hd in
/-- Two natural endomorphisms of the free module functor can be applied in either order exactly when
their maps out of the coend algebra are exchanged by `X`. -/
private theorem jumpsCommute_iff (h₂ : s₂) {X : F.pt ⊗ F.pt ⟶ F.pt ⊗ F.pt}
    (hX : IsExchange F X s₀ s₁ s₃) (Φ Ψ : freeModule a ≅ freeModule a) :
    JumpsCommute Φ Ψ s₀ s₁ s₂ s₃ ↔ (coendMap F Ψ.hom ⊗ₘ coendMap F Φ.hom) ≫ μ[a.X] =
      X ≫ (coendMap F Φ.hom ⊗ₘ coendMap F Ψ.hom) ≫ μ[a.X] := by
  have hinj (x y : C) : Function.Injective (freeModuleExtend a (x := x) (y := y)) :=
    Function.LeftInverse.injective (Canon.freeModuleValue_extend a)
  let g := (coendMap F Φ.hom ⊗ₘ coendMap F Ψ.hom) ≫ μ[a.X]
  let g' := (coendMap F Ψ.hom ⊗ₘ coendMap F Φ.hom) ≫ μ[a.X]
  have key (V x W y : C) [ExactPairing V x] [ExactPairing W y] :
      (freeModuleTensorMap a (Φ.hom.app x) y ≫ (freeModule a).map (passToFront s₁ x y).hom ≫
        freeModuleTensorMap a (Ψ.hom.app y) x =
      (freeModule a).map (passToFront s₀ x y).hom ≫ freeModuleTensorMap a (Ψ.hom.app y) x ≫
        (freeModule a).map (passToFront s₂ x y).inv ≫ freeModuleTensorMap a (Φ.hom.app x) y ≫
          (freeModule a).map (passToFront s₃ x y).hom) ↔
      F.doubleJump V x W y ≫ g' ▷ (x ⊗ y) = F.doubleJump V x W y ≫ (X ≫ g) ▷ (x ⊗ y) := by
    rw [Canon.passToFront_pos h₂, Iso.symm_inv, app_eq_coendMap F Φ.hom V x,
      app_eq_coendMap F Ψ.hom W y, jump_comp_jump, reassoc_of% jump_comp_jump,
      Canon.freeModuleExtend_comp_map, Canon.map_comp_freeModuleExtend, (hinj _ _).eq_iff,
      hX V x W y, doubleJump_eq, comp_whiskerRight X]
    simp only [Category.assoc, cancel_epi]
    rw [whisker_exchange, eq_comm]
    simp only [← Category.assoc, cancel_mono]
    rfl
  refine ⟨fun h => F.doubleJump_hom_ext fun V x W y _ _ => (key V x W y).1 (h x y),
    fun h x y => Canon.freeModule_tensor_hom_ext fun x' y' f f' hx hy => ?_⟩
  obtain ⟨dx⟩ := hd x' hx
  obtain ⟨dy⟩ := hd y' hy
  have e := (key (ᘁx') x' (ᘁy') y').2 (congrArg (fun k => F.doubleJump _ _ _ _ ≫ k ▷ _) h)
  have hn := @Canon.freeModuleTensorMap_app_natural C _ _ a
  rw [reassoc_of% hn Φ.hom f f', ← Functor.map_comp_assoc, Canon.passToFront_hom_natural,
    Functor.map_comp_assoc, hn Ψ.hom f' f, ← Functor.map_comp_assoc (f := f ⊗ₘ f'),
    Canon.passToFront_hom_natural, Functor.map_comp_assoc, reassoc_of% hn Ψ.hom f' f,
    ← Functor.map_comp_assoc (f := f' ⊗ₘ f), Canon.passToFront_inv_natural, Functor.map_comp_assoc,
    reassoc_of% hn Φ.hom f f', ← Functor.map_comp, Canon.passToFront_hom_natural, Functor.map_comp,
    reassoc_of% e]

variable {n : ℕ} {P : Canon.GluingPattern n} {p q : Fin n}

omit [IsLocallyFinitelyPresentable.{v} C] [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
/-- The law for the jumps round two handles does not depend on their order. -/
private theorem jumpsCommute_symm (hpq : p ≠ q) {Φ Ψ : freeModule a ≅ freeModule a}
    (h : JumpsCommute Φ Ψ (P.fst p < P.fst q) (P.snd p < P.fst q)
      (P.fst p < P.snd q) (P.snd p < P.snd q)) :
    JumpsCommute Ψ Φ (P.fst q < P.fst p) (P.snd q < P.fst p)
      (P.fst q < P.snd p) (P.snd q < P.snd p) := fun y x => by
  have hs : ∀ b b', passToFront (P.place (p, b) < P.place (q, b')) x y =
      (passToFront (P.place (q, b') < P.place (p, b)) y x).symm := fun b b' => by
    have hne : P.place (p, b) ≠ P.place (q, b') := by simp [hpq]
    rcases lt_or_gt_of_ne hne with h | h
    · rw [Canon.passToFront_pos h, Canon.passToFront_neg h.not_gt]
    · rw [Canon.passToFront_pos h, Canon.passToFront_neg h.not_gt, Iso.symm_symm_eq]
  have key := h x y
  rw [hs, hs, hs, hs] at key
  exact Canon.comp_eq_comp_swap (c₀ := (freeModule a).mapIso (passToFront (P.fst q < P.fst p) y x))
    (c₁ := (freeModule a).mapIso (passToFront (P.snd q < P.fst p) y x))
    (c₂ := (freeModule a).mapIso (passToFront (P.fst q < P.snd p) y x))
    (c₃ := (freeModule a).mapIso (passToFront (P.snd q < P.snd p) y x)) key

include hd in
/-- The jumps round two handles can be made in either order exactly when the maps out of the coend
algebra are exchanged by the crossing of the handles. -/
private theorem jumpsCommute_handles (hpq : p ≠ q) {X : F.pt ⊗ F.pt ⟶ F.pt ⊗ F.pt}
    (hX : P.IsCrossing F p q X) (Φ Ψ : freeModule a ≅ freeModule a) :
    JumpsCommute Φ Ψ (P.fst p < P.fst q) (P.snd p < P.fst q)
        (P.fst p < P.snd q) (P.snd p < P.snd q) ↔
      (coendMap F Ψ.hom ⊗ₘ coendMap F Φ.hom) ≫ μ[a.X] =
        X ≫ (coendMap F Φ.hom ⊗ₘ coendMap F Ψ.hom) ≫ μ[a.X] := by
  have hp := P.lt p
  have hq := P.lt q
  have hsymm := Iff.intro (jumpsCommute_symm (P := P) (Φ := Φ) (Ψ := Ψ) hpq)
    (jumpsCommute_symm hpq.symm)
  rcases hX with ⟨h, L, hL, rfl⟩ | ⟨h, L, hL, rfl⟩ | ⟨h, N, hN, rfl⟩ | ⟨h, N, hN, rfl⟩ | ⟨h, rfl⟩ |
    ⟨h, rfl⟩
  · exact jumpsCommute_iff hd (h.1.trans hq) (isExchange_linked hL h.1 h.2.1.not_gt h.2.2) Φ Ψ
  · rw [hsymm, jumpsCommute_iff hd (h.1.trans hp) (isExchange_linked hL h.1 h.2.1.not_gt h.2.2) Ψ Φ,
      Iso.eq_inv_comp, eq_comm]
  · exact jumpsCommute_iff hd (h.1.trans hq)
      (isExchange_nested hN h.1 (hq.trans h.2).not_gt h.2.not_gt) Φ Ψ
  · rw [hsymm, jumpsCommute_iff hd (h.1.trans hp)
      (isExchange_nested hN h.1 (hp.trans h.2).not_gt h.2.not_gt) Ψ Φ, Iso.eq_inv_comp, eq_comm]
  · have h : P.snd p < P.fst q := h
    exact jumpsCommute_iff hd ((hp.trans h).trans hq)
      (isExchange_unlinked (hp.trans h) h (h.trans hq)) Φ Ψ
  · have h : P.snd q < P.fst p := h
    rw [hsymm, jumpsCommute_iff hd ((hq.trans h).trans hp)
      (isExchange_unlinked (hq.trans h) h (h.trans hp)) Ψ Φ, Iso.eq_inv_comp, eq_comm]

include hd in
/-- **The exchange relations of a gluing pattern.**  In a locally finitely presentable braided
category whose compact objects have left duals, natural automorphisms of the functor of free modules
over an algebra satisfy the two laws of the proofs for the jumps round the handles exactly when the
corresponding maps from the coend algebra satisfy the official exchange relations. -/
theorem jumpsExchange_iff (J : Fin n → (freeModule a ≅ freeModule a)) :
    P.JumpsExchange J ↔ PatternExchange.ExchangeRelations (patternEquiv P) (toCoendAlgebra F)
      fun p => coendMap F (J p).hom := by
  have hX {i j} (h : i < j) := jumpsCommute_handles hd h.ne
    ((isCrossing_iff P F i j _).2 (.inl ⟨h, rfl⟩)) (J i) (J j)
  have hN (i) : JumpsCommute (J i) (J i) False False True True ↔ _ :=
    (jumpsCommute_iff hd trivial (isExchange_same ((Links.Category.isNestedCrossing_iff F _).2 rfl)
      not_false not_false trivial) (J i) (J i)).trans ((Iso.eq_inv_comp _).trans eq_comm)
  refine ⟨fun h => ⟨fun i j hij => (hX hij).1 (h.two i j hij.ne), fun i => (hN i).1 (h.one i)⟩,
    fun h => ⟨fun i j hij => ?_, fun i => (hN i).2 (h.reflection i)⟩⟩
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact (hX hlt).2 (h.cross i j hlt)
  · exact jumpsCommute_symm hlt.ne ((hX hlt).2 (h.cross j i hlt))

end Published2.Links.FactorizationHomology
