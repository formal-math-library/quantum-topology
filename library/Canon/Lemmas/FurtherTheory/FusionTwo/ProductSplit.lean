import Canon.Lemmas.HigherFusion.FusionTwo.Module.ActionSquares

/-!
# Splitting the value of a pseudofunctor of two variables

For a pseudofunctor `T` out of a product of two bicategories the value `T (f, g)` splits as
`T (f, 1)` followed by `T (1, g)`. The splittings are natural and compatible with composites.

## Main results

* `FurtherTheory.prodSplit_comp`: the splitting of a composite.
* `FurtherTheory.legsComm_interleave`: squares over split 1-morphisms compose.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherTheory

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {D : Type u₃} [Bicategory.{w₃, v₃} D] (T : A × B ⥤ᵖ D)

/-- The splitting `T (f, 1) ≫ T (1, g) ≅ T (f, g)`. -/
def prodSplit {a a' : A} {b b' : B} (f : a ⟶ a') (g : b ⟶ b') :
    T.map (f ×ₘ 𝟙 b) ≫ T.map (𝟙 a' ×ₘ g) ≅ T.map (f ×ₘ g) :=
  (T.mapComp (f ×ₘ 𝟙 b) (𝟙 a' ×ₘ g)).symm ≪≫ T.map₂Iso (Iso.prod (ρ_ f) (λ_ g))

/-- The exchange `T (1, g) ≫ T (f, 1) ≅ T (f, 1) ≫ T (1, g)`. -/
def prodSwap {a a' : A} {b b' : B} (f : a ⟶ a') (g : b ⟶ b') :
    T.map (𝟙 a ×ₘ g) ≫ T.map (f ×ₘ 𝟙 b') ≅ T.map (f ×ₘ 𝟙 b) ≫ T.map (𝟙 a' ×ₘ g) :=
  (T.mapComp (𝟙 a ×ₘ g) (f ×ₘ 𝟙 b')).symm ≪≫
    T.map₂Iso (Iso.prod (λ_ f ≪≫ (ρ_ f).symm) (ρ_ g ≪≫ (λ_ g).symm)) ≪≫
    T.mapComp (f ×ₘ 𝟙 b) (𝟙 a' ×ₘ g)

/-- The merging `T (f, 1) ≫ T (f', 1) ≅ T (f ≫ f', 1)`. -/
def prodMergeLeft {a a' a'' : A} (b : B) (f : a ⟶ a') (f' : a' ⟶ a'') :
    T.map (f ×ₘ 𝟙 b) ≫ T.map (f' ×ₘ 𝟙 b) ≅ T.map ((f ≫ f') ×ₘ 𝟙 b) :=
  (T.mapComp (f ×ₘ 𝟙 b) (f' ×ₘ 𝟙 b)).symm ≪≫ T.map₂Iso (Iso.prod (Iso.refl _) (λ_ (𝟙 b)))

/-- The merging `T (1, g) ≫ T (1, g') ≅ T (1, g ≫ g')`. -/
def prodMergeRight (a : A) {b b' b'' : B} (g : b ⟶ b') (g' : b' ⟶ b'') :
    T.map (𝟙 a ×ₘ g) ≫ T.map (𝟙 a ×ₘ g') ≅ T.map (𝟙 a ×ₘ (g ≫ g')) :=
  (T.mapComp (𝟙 a ×ₘ g) (𝟙 a ×ₘ g')).symm ≪≫ T.map₂Iso (Iso.prod (λ_ (𝟙 a)) (Iso.refl _))

/-- The splitting is natural. -/
theorem prodSplit_naturality {a a' : A} {b b' : B} {f f₂ : a ⟶ a'} {g g₂ : b ⟶ b'}
    (η : f ⟶ f₂) (θ : g ⟶ g₂) :
    (T.map₂ (f := f ×ₘ 𝟙 b) (g := f₂ ×ₘ 𝟙 b) (η ×ₘ 𝟙 (𝟙 b)) ▷ T.map (𝟙 a' ×ₘ g) ≫
        T.map (f₂ ×ₘ 𝟙 b) ◁
          T.map₂ (f := 𝟙 a' ×ₘ g) (g := 𝟙 a' ×ₘ g₂) (𝟙 (𝟙 a') ×ₘ θ)) ≫ (prodSplit T f₂ g₂).hom =
      (prodSplit T f g).hom ≫ T.map₂ (f := f ×ₘ g) (g := f₂ ×ₘ g₂) (η ×ₘ θ) := by
  let i : (f ×ₘ 𝟙 b : (a, b) ⟶ (a', b)) ⟶ f₂ ×ₘ 𝟙 b := η ×ₘ 𝟙 (𝟙 b)
  let j : (𝟙 a' ×ₘ g : (a', b) ⟶ (a', b')) ⟶ 𝟙 a' ×ₘ g₂ := 𝟙 (𝟙 a') ×ₘ θ
  let k : (f ×ₘ g : (a, b) ⟶ (a', b')) ⟶ f₂ ×ₘ g₂ := η ×ₘ θ
  let e : (f ×ₘ 𝟙 b : (a, b) ⟶ (a', b)) ≫ (𝟙 a' ×ₘ g) ⟶ f ×ₘ g := (ρ_ f).hom ×ₘ (λ_ g).hom
  let e₂ : (f₂ ×ₘ 𝟙 b : (a, b) ⟶ (a', b)) ≫ (𝟙 a' ×ₘ g₂) ⟶ f₂ ×ₘ g₂ :=
    (ρ_ f₂).hom ×ₘ (λ_ g₂).hom
  have h : i ▷ _ ≫ _ ◁ j ≫ e₂ = e ≫ k := by
    refine Prod.ext ?_ ?_
    · change η ▷ 𝟙 a' ≫ f₂ ◁ 𝟙 (𝟙 a') ≫ (ρ_ f₂).hom = (ρ_ f).hom ≫ η
      simp
    · change 𝟙 (𝟙 b) ▷ g ≫ 𝟙 b ◁ θ ≫ (λ_ g₂).hom = (λ_ g).hom ≫ θ
      simp
  change (T.map₂ i ▷ _ ≫ _ ◁ T.map₂ j) ≫ (T.mapComp _ _).inv ≫ T.map₂ e₂ =
    ((T.mapComp _ _).inv ≫ T.map₂ e) ≫ T.map₂ k
  have h' := congrArg T.map₂ h
  simp only [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_right,
    Pseudofunctor.map₂_whisker_left] at h'
  simp only [Category.assoc, Iso.inv_hom_id_assoc] at h' ⊢
  rw [← h']
  simp

/-- The 2-morphism `(p₁ ≫ p₂) ≫ q₁ ≫ q₂ ⟶ m ≫ n` that exchanges the inner 1-morphisms and merges
the pairs that become neighbours. -/
def interleave {x₀ x₁ x₂ x₃ x₄ y : D} {p₁ : x₀ ⟶ x₁} {p₂ : x₁ ⟶ x₂} {q₁ : x₂ ⟶ x₃}
    {q₂ : x₃ ⟶ x₄} {q₁' : x₁ ⟶ y} {p₂' : y ⟶ x₃} {m : x₀ ⟶ y} {n : y ⟶ x₄}
    (σ : p₂ ≫ q₁ ⟶ q₁' ≫ p₂') (μ : p₁ ≫ q₁' ⟶ m) (ν : p₂' ≫ q₂ ⟶ n) :
    (p₁ ≫ p₂) ≫ q₁ ≫ q₂ ⟶ m ≫ n :=
  (α_ p₁ p₂ (q₁ ≫ q₂)).hom ≫ p₁ ◁ (α_ p₂ q₁ q₂).inv ≫ p₁ ◁ σ ▷ q₂ ≫
    p₁ ◁ (α_ q₁' p₂' q₂).hom ≫ (α_ p₁ q₁' (p₂' ≫ q₂)).inv ≫ μ ▷ (p₂' ≫ q₂) ≫ m ◁ ν

/-- The image of an exchange, over a plain pseudofunctor. -/
theorem core_map_interleave {E : Type u₁} [Bicategory.{w₁, v₁} E] (T : E ⥤ᵖ D)
    {x₀ x₁ x₂ x₃ x₄ y : E} {p : x₀ ⟶ x₂} {q : x₂ ⟶ x₄} {p₁ : x₀ ⟶ x₁} {p₂ : x₁ ⟶ x₂}
    {q₁ : x₂ ⟶ x₃} {q₂ : x₃ ⟶ x₄} {q₁' : x₁ ⟶ y} {p₂' : y ⟶ x₃} {m : x₀ ⟶ y} {n : y ⟶ x₄}
    {r : x₀ ⟶ x₄} (e : p₁ ≫ p₂ ≅ p) (e' : q₁ ≫ q₂ ≅ q) (σ : p₂ ≫ q₁ ⟶ q₁' ≫ p₂')
    (μ : p₁ ≫ q₁' ⟶ m) (ν : p₂' ≫ q₂ ⟶ n) (ε : m ≫ n ⟶ r) (ζ : p ≫ q ⟶ r)
    (h : interleave σ μ ν ≫ ε = e.hom ▷ (q₁ ≫ q₂) ≫ p ◁ e'.hom ≫ ζ) :
    interleave ((T.mapComp p₂ q₁).inv ≫ T.map₂ σ ≫ (T.mapComp q₁' p₂').hom)
        ((T.mapComp p₁ q₁').inv ≫ T.map₂ μ) ((T.mapComp p₂' q₂).inv ≫ T.map₂ ν) ≫
        (T.mapComp m n).inv ≫ T.map₂ ε =
      ((T.mapComp p₁ p₂).inv ≫ T.map₂ e.hom) ▷ (T.map q₁ ≫ T.map q₂) ≫
        T.map p ◁ ((T.mapComp q₁ q₂).inv ≫ T.map₂ e'.hom) ≫ (T.mapComp p q).inv ≫ T.map₂ ζ := by
  have ha : ∀ {a b c d : E} (f : a ⟶ b) (g : b ⟶ c) (k : c ⟶ d), T.map₂ (α_ f g k).inv =
      (T.mapComp f (g ≫ k)).hom ≫ T.map f ◁ (T.mapComp g k).hom ≫
        (α_ (T.map f) (T.map g) (T.map k)).inv ≫ (T.mapComp f g).inv ▷ T.map k ≫
        (T.mapComp (f ≫ g) k).inv := fun f g k => by
    rw [← cancel_epi (T.map₂ (α_ f g k).hom), ← PrelaxFunctor.map₂_comp, Iso.hom_inv_id,
      PrelaxFunctor.map₂_id, Pseudofunctor.map₂_associator]
    simp
  have h' := congrArg T.map₂ h
  simp only [interleave, PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_right,
    Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_associator, Category.assoc, ha,
    Iso.inv_hom_id_assoc, cancel_epi] at h'
  simp only [interleave, Bicategory.whiskerLeft_comp, Category.assoc, comp_whiskerRight,
    whiskerLeft_inv_hom_assoc] at h' ⊢
  rw [← whisker_exchange_assoc (T.map₂ e.hom), ← h',
    whisker_exchange_assoc (T.mapComp p₁ p₂).hom, inv_hom_whiskerRight_assoc,
    ← whisker_exchange_assoc (T.map₂ μ), ← whisker_exchange_assoc (T.mapComp p₁ q₁').inv]
  simp

/-- Splitting a composite: the exchange of the inner factors of two splittings, followed by the
splitting of the composite, is the splittings followed by the composition constraint. -/
theorem prodSplit_comp {a a' a'' : A} {b b' b'' : B} (f : a ⟶ a') (g : b ⟶ b') (f' : a' ⟶ a'')
    (g' : b' ⟶ b'') :
    interleave (prodSwap T f' g).hom (prodMergeLeft T b f f').hom
        (prodMergeRight T a'' g g').hom ≫ (prodSplit T (f ≫ f') (g ≫ g')).hom =
      (prodSplit T f g).hom ▷ (T.map (f' ×ₘ 𝟙 b') ≫ T.map (𝟙 a'' ×ₘ g')) ≫
        T.map (f ×ₘ g) ◁ (prodSplit T f' g').hom ≫ (T.mapComp (f ×ₘ g) (f' ×ₘ g')).inv := by
  refine (core_map_interleave T (p := f ×ₘ g) (q := f' ×ₘ g') (p₁ := f ×ₘ 𝟙 b)
    (p₂ := 𝟙 a' ×ₘ g) (q₁ := f' ×ₘ 𝟙 b') (q₂ := 𝟙 a'' ×ₘ g') (q₁' := f' ×ₘ 𝟙 b)
    (p₂' := 𝟙 a'' ×ₘ g) (m := (f ≫ f') ×ₘ 𝟙 b) (n := 𝟙 a'' ×ₘ (g ≫ g'))
    (Iso.prod (ρ_ f) (λ_ g)) (Iso.prod (ρ_ f') (λ_ g'))
    (Iso.prod (λ_ f' ≪≫ (ρ_ f').symm) (ρ_ g ≪≫ (λ_ g).symm)).hom
    (Iso.prod (Iso.refl (f ≫ f')) (λ_ (𝟙 b))).hom
    (Iso.prod (λ_ (𝟙 a'')) (Iso.refl (g ≫ g'))).hom
    (Iso.prod (ρ_ (f ≫ f')) (λ_ (g ≫ g'))).hom (𝟙 _) ?_).trans ?_
  · refine Prod.ext ?_ ?_
    · change interleave (λ_ f' ≪≫ (ρ_ f').symm).hom (𝟙 (f ≫ f')) (λ_ (𝟙 a'')).hom ≫
          (ρ_ (f ≫ f')).hom = (ρ_ f).hom ▷ (f' ≫ 𝟙 a'') ≫ f ◁ (ρ_ f').hom ≫ 𝟙 (f ≫ f')
      simp only [interleave, Iso.trans_hom, Iso.symm_hom]
      bicategory
    · change interleave (ρ_ g ≪≫ (λ_ g).symm).hom (λ_ (𝟙 b)).hom (𝟙 (g ≫ g')) ≫
          (λ_ (g ≫ g')).hom = (λ_ g).hom ▷ (𝟙 b' ≫ g') ≫ g ◁ (λ_ g').hom ≫ 𝟙 (g ≫ g')
      simp only [interleave, Iso.trans_hom, Iso.symm_hom]
      bicategory
  · rw [PrelaxFunctor.map₂_id, Category.comp_id]
    rfl

variable {a b c d e a' b' c' d' e' : D}

/-- Pasting squares along their ends is associative. -/
theorem legsComm_assoc {p : a ⟶ b} {q : b ⟶ c} {r : c ⟶ d} {p' : a' ⟶ b'} {q' : b' ⟶ c'}
    {r' : c' ⟶ d'} {x : a ⟶ a'} {y : b ⟶ b'} {z : c ⟶ c'} {t : d ⟶ d'} (σ : p ≫ y ≅ x ≫ p')
    (τ : q ≫ z ≅ y ≫ q') (υ : r ≫ t ≅ z ≫ r') :
    LegsComm (sqVPaste (sqVPaste σ τ) υ) (sqVPaste σ (sqVPaste τ υ)) (α_ p q r).hom
      (α_ p' q' r').hom := by
  simp only [LegsComm, sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom]
  bicategory

/-- Exchanging and merging 2-morphisms between the legs of squares. -/
theorem legsComm_interleave {y y' : D} {p₁ : a ⟶ b} {p₂ : b ⟶ c} {q₁ : c ⟶ d} {q₂ : d ⟶ e}
    {q₀ : b ⟶ y} {p₀ : y ⟶ d} {m : a ⟶ y} {n : y ⟶ e} {p₁' : a' ⟶ b'} {p₂' : b' ⟶ c'}
    {q₁' : c' ⟶ d'} {q₂' : d' ⟶ e'} {q₀' : b' ⟶ y'} {p₀' : y' ⟶ d'} {m' : a' ⟶ y'}
    {n' : y' ⟶ e'} {ta : a ⟶ a'} {tb : b ⟶ b'} {tc : c ⟶ c'} {td : d ⟶ d'} {te : e ⟶ e'}
    {ty : y ⟶ y'} {P₁ : p₁ ≫ tb ≅ ta ≫ p₁'} {P₂ : p₂ ≫ tc ≅ tb ≫ p₂'}
    {Q₁ : q₁ ≫ td ≅ tc ≫ q₁'} {Q₂ : q₂ ≫ te ≅ td ≫ q₂'} {Q₀ : q₀ ≫ ty ≅ tb ≫ q₀'}
    {P₀ : p₀ ≫ td ≅ ty ≫ p₀'} {M : m ≫ ty ≅ ta ≫ m'} {N : n ≫ te ≅ ty ≫ n'}
    {σ : p₂ ≫ q₁ ⟶ q₀ ≫ p₀} {σ' : p₂' ≫ q₁' ⟶ q₀' ≫ p₀'} {μ : p₁ ≫ q₀ ⟶ m}
    {μ' : p₁' ≫ q₀' ⟶ m'} {ν : p₀ ≫ q₂ ⟶ n} {ν' : p₀' ≫ q₂' ⟶ n'}
    (hσ : LegsComm (sqVPaste P₂ Q₁) (sqVPaste Q₀ P₀) σ σ')
    (hμ : LegsComm (sqVPaste P₁ Q₀) M μ μ') (hν : LegsComm (sqVPaste P₀ Q₂) N ν ν') :
    LegsComm (sqVPaste (sqVPaste P₁ P₂) (sqVPaste Q₁ Q₂)) (sqVPaste M N) (interleave σ μ ν)
      (interleave σ' μ' ν') := by
  have h₁ := legsComm_assoc P₁ P₂ (sqVPaste Q₁ Q₂)
  have h₂ := (LegsComm.refl P₁).sqVPaste
    (LegsComm.inv (α_ _ _ _) (α_ _ _ _) (legsComm_assoc P₂ Q₁ Q₂))
  have h₃ := (LegsComm.refl P₁).sqVPaste (hσ.sqVPaste (LegsComm.refl Q₂))
  have h₄ := (LegsComm.refl P₁).sqVPaste (legsComm_assoc Q₀ P₀ Q₂)
  have h₅ := LegsComm.inv (α_ _ _ _) (α_ _ _ _) (legsComm_assoc P₁ Q₀ (sqVPaste P₀ Q₂))
  have h := ((((h₁.comp h₂).comp h₃).comp h₄).comp h₅).comp (hμ.sqVPaste hν)
  simpa [interleave] using h

section UnitLaw

variable {E : Type u₁} [Bicategory.{w₁, v₁} E]

/-- An invertible square on an identity that is equal to its own composite is the coherent one. -/
theorem core_naturality_id {x y : D} {t : x ⟶ y} (X : 𝟙 x ≫ t ≅ t ≫ 𝟙 y)
    (h : (λ_ (𝟙 x)).hom ▷ t ≫ X.hom = (α_ _ _ _).hom ≫ 𝟙 x ◁ X.hom ≫ (α_ _ _ _).inv ≫
      X.hom ▷ 𝟙 y ≫ (α_ _ _ _).hom ≫ t ◁ (λ_ (𝟙 y)).hom) :
    X.hom = (λ_ t).hom ≫ (ρ_ t).inv := by
  have e : X.hom ▷ 𝟙 y = ((λ_ t).hom ≫ (ρ_ t).inv) ▷ 𝟙 y := by
    rw [← cancel_mono ((α_ t (𝟙 y) (𝟙 y)).hom ≫ t ◁ (λ_ (𝟙 y)).hom),
      ← cancel_epi (α_ (𝟙 x) (𝟙 x) t ≪≫ whiskerLeftIso (𝟙 x) X ≪≫ (α_ (𝟙 x) t (𝟙 y)).symm).hom]
    simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc]
    rw [← h]
    bicategory
  rw [← cancel_mono (ρ_ (t ≫ 𝟙 y)).inv]
  simpa using e

/-- The unit law of a transformation follows from the other two. -/
theorem naturality_id_of_comp {F G : E ⥤ᵖ D} (app : ∀ a, F.obj a ⟶ G.obj a)
    (nat : ∀ {a b : E} (f : a ⟶ b), F.map f ≫ app b ≅ app a ≫ G.map f)
    (h : ∀ {a b : E} {f g : a ⟶ b} (η : f ⟶ g),
      LegsComm (nat f) (nat g) (F.map₂ η) (G.map₂ η))
    (h' : ∀ {a b c : E} (f : a ⟶ b) (g : b ⟶ c),
      LegsComm (sqVPaste (nat f) (nat g)) (nat (f ≫ g)) (F.mapComp f g).inv (G.mapComp f g).inv)
    (a : E) : (nat (𝟙 a)).hom ≫ app a ◁ (G.mapId a).hom =
      (F.mapId a).hom ▷ app a ≫ (λ_ (app a)).hom ≫ (ρ_ (app a)).inv := by
  let X : 𝟙 (F.obj a) ≫ app a ≅ app a ≫ 𝟙 (G.obj a) :=
    whiskerRightIso (F.mapId a).symm (app a) ≪≫ nat (𝟙 a) ≪≫ whiskerLeftIso (app a) (G.mapId a)
  have hX : LegsComm X (nat (𝟙 a)) (F.mapId a).inv (G.mapId a).inv := by
    simp [LegsComm, X]
  have hX' : LegsComm (nat (𝟙 a)) X (F.mapId a).hom (G.mapId a).hom :=
    LegsComm.inv (F.mapId a).symm (G.mapId a).symm hX
  have e := (((hX.sqVPaste hX).comp (h' (𝟙 a) (𝟙 a))).comp (h (λ_ (𝟙 a)).hom)).comp hX'
  have eT : ∀ T : E ⥤ᵖ D, ((((T.mapId a).inv ▷ 𝟙 (T.obj a) ≫ T.map (𝟙 a) ◁ (T.mapId a).inv) ≫
      (T.mapComp (𝟙 a) (𝟙 a)).inv) ≫ T.map₂ (λ_ (𝟙 a)).hom) ≫ (T.mapId a).hom =
        (λ_ (𝟙 (T.obj a))).hom := fun T => by
    rw [Category.assoc, Category.assoc, ← Category.assoc _ _ (T.mapId a).hom, ← Category.assoc,
      HigherFusion.mapId_inv_whisker_mapComp]
    simp
  rw [eT, eT] at e
  have hn : (nat (𝟙 a)).hom = (F.mapId a).hom ▷ app a ≫ X.hom ≫ app a ◁ (G.mapId a).inv := by
    simp [X]
  rw [hn, core_naturality_id X]
  · simp
  · simpa [LegsComm, sqVPaste] using e

/-- A transformation from squares that are natural and compose. -/
def transOfLegs {F G : E ⥤ᵖ D} (app : ∀ a, F.obj a ⟶ G.obj a)
    (nat : ∀ {a b : E} (f : a ⟶ b), F.map f ≫ app b ≅ app a ≫ G.map f)
    (h : ∀ {a b : E} {f g : a ⟶ b} (η : f ⟶ g),
      LegsComm (nat f) (nat g) (F.map₂ η) (G.map₂ η))
    (h' : ∀ {a b c : E} (f : a ⟶ b) (g : b ⟶ c),
      LegsComm (sqVPaste (nat f) (nat g)) (nat (f ≫ g)) (F.mapComp f g).inv (G.mapComp f g).inv) :
    F ⟶ G where
  app := app
  naturality := nat
  naturality_naturality := h
  naturality_id := naturality_id_of_comp app nat h h'
  naturality_comp f g := by
    refine (LegsComm.inv (F.mapComp f g).symm (G.mapComp f g).symm (h' f g)).symm.trans ?_
    simp [sqVPaste]

end UnitLaw

end FurtherTheory
