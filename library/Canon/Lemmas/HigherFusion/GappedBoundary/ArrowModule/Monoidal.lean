/-
An equivalence that acts on an arrow module as the tensor product is monoidal.
-/
import Canon.Lemmas.FusionFieldTheory.Spherical.Coherence.Tensorator
import Canon.Lemmas.HigherFusion.GappedBoundary.ArrowModule.Centre
import Canon.Lemmas.HigherFusion.GappedBoundary.ArrowModule.Rigidity

/-!
# Monoidal structures from arrow modules

Let `X` be a separator of the finite tensor category `C`, `L : C ⥤ E` an equivalence to a monoidal
category with natural isomorphisms `L c ⊗ L d ≅ L (c ⊗ d)`, and `V` a fully faithful functor from
the arrow module of `X` to a right `E`-module category with natural isomorphisms
`V n ⊙ᵣ L c ≅ V (n ⊙ᵣ c)`.  Neither family is asked to be associative.  Then `L` is monoidal, with
a tensorator that makes acting twice the associator at the triples `(0, x, 0)`.

* `HigherFusion.ArrowModule.exists_tensorator`: an associative tensorator of `L`.
* `HigherFusion.ArrowModule.exists_monoidal`: `L` is monoidal.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open FusionFieldTheory.Coherence (Pairs exists_monoidal_of_mixed corrected unitDefect
  unitDefect_naturality)
open scoped MonoidalRightAction

noncomputable section

namespace HigherFusion.ArrowModule

universe w v u v' u'

section General

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] {H : Type u'} [Category.{v'} H]
  [MonoidalRightAction E H] {C : Type (w + 1)} [Category.{w} C] [MonoidalCategory C]
  {N : Type (w + 1)} [Category.{w} N] [MonoidalRightAction C N] (L : C ⥤ E) (V : N ⥤ H)
  (t : ∀ c d, L.obj c ⊗ L.obj d ≅ L.obj (c ⊗ d))
  (s : ∀ n c, V.obj n ⊙ᵣ L.obj c ≅ V.obj (n ⊙ᵣ c))

/-- The comparison of the two ways to act twice, carried to `H`. -/
def twiceHom (n : N) (c d : C) : V.obj ((n ⊙ᵣ c) ⊙ᵣ d) ⟶ V.obj (n ⊙ᵣ (c ⊗ d)) :=
  (s (n ⊙ᵣ c) d).inv ≫ (s n c).inv ⊵ᵣ L.obj d ≫ (αᵣ (V.obj n) (L.obj c) (L.obj d)).inv ≫
    V.obj n ⊴ᵣ (t c d).hom ≫ (s n (c ⊗ d)).hom

variable [L.Full] [L.Faithful] [V.Full] [V.Faithful]

/-- The second associator: that of `E` read through `t`. -/
def secondAssociator (c d e : C) : (c ⊗ d) ⊗ e ⟶ c ⊗ (d ⊗ e) :=
  L.preimage ((t (c ⊗ d) e).inv ≫ (t c d).inv ▷ L.obj e ≫ (α_ _ _ _).hom ≫
    L.obj c ◁ (t d e).hom ≫ (t c (d ⊗ e)).hom)

/-- Acting twice, in the module. -/
def twice (n : N) (c d : C) : (n ⊙ᵣ c) ⊙ᵣ d ⟶ n ⊙ᵣ (c ⊗ d) :=
  V.preimage (twiceHom L V t s n c d)

variable (hs₁ : ∀ {n n' : N} (f : n ⟶ n') (c : C),
  V.map f ⊵ᵣ L.obj c ≫ (s n' c).hom = (s n c).hom ≫ V.map (f ⊵ᵣ c))
  (hs₂ : ∀ (n : N) {c c' : C} (g : c ⟶ c'),
  V.obj n ⊴ᵣ L.map g ≫ (s n c').hom = (s n c).hom ≫ V.map (n ⊴ᵣ g))
  (ht₁ : ∀ {c c' : C} (g : c ⟶ c') (d : C),
  L.map g ▷ L.obj d ≫ (t c' d).hom = (t c d).hom ≫ L.map (g ▷ d))

omit [L.Full] [L.Faithful] in
include hs₁ in
/-- Acting twice is natural in the module. -/
theorem twice_naturality {n n' : N} (f : n ⟶ n') (c d : C) :
    (f ⊵ᵣ c) ⊵ᵣ d ≫ twice L V t s n' c d = twice L V t s n c d ≫ f ⊵ᵣ (c ⊗ d) := by
  apply V.map_injective
  simp only [twice, V.map_comp, Functor.map_preimage, twiceHom, Category.assoc]
  have e₁ : ∀ {n n' : N} (f : n ⟶ n') (c : C),
      V.map (f ⊵ᵣ c) ≫ (s n' c).inv = (s n c).inv ≫ V.map f ⊵ᵣ L.obj c := fun f c => by
    rw [Iso.comp_inv_eq, Category.assoc, hs₁, Iso.inv_hom_id_assoc]
  rw [reassoc_of% (e₁ (f ⊵ᵣ c) d), ← MonoidalRightAction.comp_actionHomLeft_assoc, e₁,
    MonoidalRightAction.comp_actionHomLeft_assoc, ← hs₁]
  congr 2
  rw [MonoidalRightAction.action_exchange_assoc, MonoidalRightAction.actionHomLeft_tensor]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

omit [L.Full] [L.Faithful] in
include hs₁ hs₂ ht₁ in
/-- Acting twice is natural in the first acting object. -/
theorem twice_naturality_first (n : N) {c c' : C} (g : c ⟶ c') (d : C) :
    (n ⊴ᵣ g) ⊵ᵣ d ≫ twice L V t s n c' d = twice L V t s n c d ≫ n ⊴ᵣ (g ▷ d) := by
  apply V.map_injective
  simp only [twice, V.map_comp, Functor.map_preimage, twiceHom, Category.assoc]
  have e₁ : V.map (n ⊴ᵣ g) ≫ (s n c').inv = (s n c).inv ≫ V.obj n ⊴ᵣ L.map g := by
    rw [Iso.comp_inv_eq, Category.assoc, hs₂, Iso.inv_hom_id_assoc]
  have e₂ : V.map ((n ⊴ᵣ g) ⊵ᵣ d) ≫ (s (n ⊙ᵣ c') d).inv =
      (s (n ⊙ᵣ c) d).inv ≫ V.map (n ⊴ᵣ g) ⊵ᵣ L.obj d := by
    rw [Iso.comp_inv_eq, Category.assoc, hs₁, Iso.inv_hom_id_assoc]
  rw [reassoc_of% e₂, ← MonoidalRightAction.comp_actionHomLeft_assoc, e₁,
    MonoidalRightAction.comp_actionHomLeft_assoc, ← hs₂]
  congr 2
  rw [← MonoidalRightAction.actionHomRight_comp_assoc, ← ht₁,
    MonoidalRightAction.actionHomRight_comp_assoc,
    MonoidalRightAction.actionHomRight_whiskerRight_assoc]
  simp only [Iso.inv_hom_id_assoc]

omit [L.Full] [L.Faithful] in
include hs₂ in
/-- Acting twice is natural in the second acting object. -/
theorem twice_naturality_second (ht₂ : ∀ (c : C) {d d' : C} (g : d ⟶ d'),
      L.obj c ◁ L.map g ≫ (t c d').hom = (t c d).hom ≫ L.map (c ◁ g))
    (n : N) (c : C) {d d' : C} (g : d ⟶ d') :
    (n ⊙ᵣ c) ⊴ᵣ g ≫ twice L V t s n c d' = twice L V t s n c d ≫ n ⊴ᵣ (c ◁ g) := by
  apply V.map_injective
  simp only [twice, V.map_comp, Functor.map_preimage, twiceHom, Category.assoc]
  have e₁ : V.map ((n ⊙ᵣ c) ⊴ᵣ g) ≫ (s (n ⊙ᵣ c) d').inv =
      (s (n ⊙ᵣ c) d).inv ≫ V.obj (n ⊙ᵣ c) ⊴ᵣ L.map g := by
    rw [Iso.comp_inv_eq, Category.assoc, hs₂, Iso.inv_hom_id_assoc]
  rw [reassoc_of% e₁, MonoidalRightAction.action_exchange_assoc, ← hs₂]
  congr 2
  rw [← MonoidalRightAction.actionHomRight_comp_assoc, ← ht₂,
    MonoidalRightAction.actionHomRight_comp_assoc,
    MonoidalRightAction.action_actionHomRight_assoc, Iso.hom_inv_id_assoc]

omit [L.Full] [L.Faithful] in
/-- Acting twice is invertible. -/
theorem isIso_twice (n : N) (c d : C) : IsIso (twice L V t s n c d) :=
  haveI : IsIso (V.map (twice L V t s n c d)) := by
    rw [twice, Functor.map_preimage, twiceHom]
    infer_instance
  isIso_of_fully_faithful V _

omit [L.Faithful] in
include hs₁ hs₂ in
/-- Acting three times. -/
theorem twice_pentagon (n : N) (c d e : C) :
    twice L V t s (n ⊙ᵣ c) d e ≫ twice L V t s n c (d ⊗ e) =
      twice L V t s n c d ⊵ᵣ e ≫ twice L V t s n (c ⊗ d) e ≫
        n ⊴ᵣ secondAssociator L t c d e := by
  apply V.map_injective
  have e₁ : V.map (twice L V t s n c d ⊵ᵣ e) =
      (s ((n ⊙ᵣ c) ⊙ᵣ d) e).inv ≫ twiceHom L V t s n c d ⊵ᵣ L.obj e ≫
        (s (n ⊙ᵣ (c ⊗ d)) e).hom := by
    rw [← V.map_preimage (twiceHom L V t s n c d), ← twice]
    rw [hs₁, Iso.inv_hom_id_assoc]
  have e₂ : V.map (n ⊴ᵣ secondAssociator L t c d e) =
      (s n ((c ⊗ d) ⊗ e)).inv ≫ V.obj n ⊴ᵣ L.map (secondAssociator L t c d e) ≫
        (s n (c ⊗ (d ⊗ e))).hom := by
    rw [hs₂, Iso.inv_hom_id_assoc]
  simp only [V.map_comp, e₁, e₂]
  simp only [twice, Functor.map_preimage, secondAssociator, twiceHom, Category.assoc,
    Iso.hom_inv_id_assoc]
  rw [MonoidalRightAction.action_exchange_assoc, MonoidalRightAction.actionHomLeft_tensor]
  simp only [Category.assoc, Iso.inv_hom_id_assoc,
    MonoidalRightAction.comp_actionHomLeft, MonoidalRightAction.actionHomRight_comp]
  rw [MonoidalRightAction.action_actionHomRight_assoc]
  congr 3
  have e₃ : (V.obj n ⊴ᵣ (t c d).hom) ⊵ᵣ L.obj e ≫
      (αᵣ (V.obj n) (L.obj (c ⊗ d)) (L.obj e)).inv =
        (αᵣ (V.obj n) (L.obj c ⊗ L.obj d) (L.obj e)).inv ≫
          V.obj n ⊴ᵣ ((t c d).hom ▷ L.obj e) := by
    rw [MonoidalRightAction.actionHomRight_whiskerRight, Iso.inv_hom_id_assoc]
  simp only [Iso.hom_inv_id_assoc, MonoidalRightAction.hom_inv_actionHomLeft_assoc]
  rw [reassoc_of% e₃]
  simp only [← MonoidalRightAction.actionHomRight_comp_assoc, hom_inv_whiskerRight_assoc,
    Iso.hom_inv_id_assoc]
  simp only [MonoidalRightAction.actionHomRight_comp, Category.assoc]
  have e₄ : (αᵣ (V.obj n) (L.obj c) (L.obj d)).inv ⊵ᵣ L.obj e ≫
      (αᵣ (V.obj n) (L.obj c ⊗ L.obj d) (L.obj e)).inv ≫
        V.obj n ⊴ᵣ (α_ (L.obj c) (L.obj d) (L.obj e)).hom =
      (αᵣ (V.obj n ⊙ᵣ L.obj c) (L.obj d) (L.obj e)).inv ≫
        (αᵣ (V.obj n) (L.obj c) (L.obj d ⊗ L.obj e)).inv := by
    rw [← cancel_mono (αᵣ (V.obj n) (L.obj c) (L.obj d ⊗ L.obj e)).hom,
      ← cancel_mono (αᵣ (V.obj n ⊙ᵣ L.obj c) (L.obj d) (L.obj e)).hom]
    simp only [Category.assoc]
    rw [MonoidalRightAction.actionHom_associator, Iso.inv_hom_id_assoc,
      MonoidalRightAction.inv_hom_actionHomLeft]
    simp
  rw [reassoc_of% e₄]

end General

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {X : C.carrier}
  (hX : IsSeparator X) {E : Type u} [Category.{v} E] [MonoidalCategory E]
  {H : Type u'} [Category.{v'} H] [MonoidalRightAction E H]
  (L : C.carrier ⥤ E) [L.IsEquivalence] (V : Pairs C.carrier X ⥤ H) [V.Full] [V.Faithful]

attribute [local instance] rightAction

variable (t : ∀ c d, L.obj c ⊗ L.obj d ≅ L.obj (c ⊗ d))
  (s : ∀ n c, V.obj n ⊙ᵣ L.obj c ≅ V.obj (n ⊙ᵣ c))
  (hs₁ : ∀ {n n' : Pairs C.carrier X} (f : n ⟶ n') (c : C.carrier),
    V.map f ⊵ᵣ L.obj c ≫ (s n' c).hom = (s n c).hom ≫ V.map (f ⊵ᵣ c))
  (hs₂ : ∀ (n : Pairs C.carrier X) {c c' : C.carrier} (g : c ⟶ c'),
    V.obj n ⊴ᵣ L.map g ≫ (s n c').hom = (s n c).hom ≫ V.map (n ⊴ᵣ g))
  (ht₁ : ∀ {c c' : C.carrier} (g : c ⟶ c') (d : C.carrier),
    L.map g ▷ L.obj d ≫ (t c' d).hom = (t c d).hom ≫ L.map (g ▷ d))
  (ht₂ : ∀ (c : C.carrier) {d d' : C.carrier} (g : d ⟶ d'),
    L.obj c ◁ L.map g ≫ (t c d').hom = (t c d).hom ≫ L.map (c ◁ g))

variable (X) in
/-- The free triple `(𝟙, X, ρ)`. -/
abbrev freeArrow : Pairs C.carrier X :=
  Comma.mk (𝟙_ C.carrier) X (ρ_ X).hom

include hX hs₁ hs₂ ht₁ ht₂ in
/-- The equivalence has an associative tensorator. -/
theorem exists_tensorator :
    ∃ μ : ∀ c d, L.obj c ⊗ L.obj d ≅ L.obj (c ⊗ d),
      (∀ {c c' : C.carrier} (g : c ⟶ c') (d : C.carrier),
        L.map g ▷ L.obj d ≫ (μ c' d).hom = (μ c d).hom ≫ L.map (g ▷ d)) ∧
      (∀ (c : C.carrier) {d d' : C.carrier} (g : d ⟶ d'),
        L.obj c ◁ L.map g ≫ (μ c d').hom = (μ c d).hom ≫ L.map (c ◁ g)) ∧
      (∀ a b c, (μ a b).hom ▷ L.obj c ≫ (μ (a ⊗ b) c).hom ≫ L.map (α_ a b c).hom =
        (α_ (L.obj a) (L.obj b) (L.obj c)).hom ≫ L.obj a ◁ (μ b c).hom ≫
          (μ a (b ⊗ c)).hom) ∧
      ∀ x c d, (twice L V μ s ((incl X).obj x) c d).right = (α_ x c d).hom := by
  obtain ⟨_⟩ := C.rigid
  have hz : HasZeroObject C.carrier := by
    obtain ⟨abC, -⟩ := C.isFiniteAbelian.abelian
    infer_instance
  obtain ⟨Z, hZ⟩ := hz.zero
  let incl₀ : C.carrier → Pairs C.carrier X := fun x => Comma.mk Z x 0
  have hi : ∀ c d, IsIso (twice L V t s (freeArrow X) c d).left := fun c d =>
    haveI := isIso_twice L V t s (freeArrow X) c d
    inferInstanceAs (IsIso (Pairs.fst.map (twice L V t s (freeArrow X) c d)))
  let j : ∀ c d : C.carrier, c ⊗ d ≅ c ⊗ d := fun c d =>
    haveI := hi c d
    whiskerRightIso (λ_ c).symm d ≪≫ asIso (twice L V t s (freeArrow X) c d).left ≪≫ λ_ (c ⊗ d)
  have hj₁ : ∀ {c c' : C.carrier} (g : c ⟶ c') (d : C.carrier),
      g ▷ d ≫ (j c' d).hom = (j c d).hom ≫ g ▷ d := fun {c c'} g d => by
    have h : (𝟙_ C.carrier ◁ g) ▷ d ≫ (twice L V t s (freeArrow X) c' d).left =
        (twice L V t s (freeArrow X) c d).left ≫ 𝟙_ C.carrier ◁ (g ▷ d) :=
      congrArg CommaMorphism.left (twice_naturality_first L V t s hs₁ hs₂ ht₁ (freeArrow X) g d)
    simp only [j, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, asIso_hom, Category.assoc]
    rw [← comp_whiskerRight_assoc, leftUnitor_inv_naturality, comp_whiskerRight_assoc,
      reassoc_of% h, leftUnitor_naturality]
  have hj₂ : ∀ (c : C.carrier) {d d' : C.carrier} (g : d ⟶ d'),
      c ◁ g ≫ (j c d').hom = (j c d).hom ≫ c ◁ g := fun c {d d'} g => by
    have h : (𝟙_ C.carrier ⊗ c) ◁ g ≫ (twice L V t s (freeArrow X) c d').left =
        (twice L V t s (freeArrow X) c d).left ≫ 𝟙_ C.carrier ◁ (c ◁ g) :=
      congrArg CommaMorphism.left (twice_naturality_second L V t s hs₂ ht₂ (freeArrow X) c g)
    simp only [j, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, asIso_hom, Category.assoc]
    rw [whisker_exchange_assoc, reassoc_of% h, leftUnitor_naturality]
  have harrow : ∀ c d, (twice L V t s (incl₀ X) c d).right =
      (α_ X c d).hom ≫ X ◁ (j c d).hom := fun c d => by
    let ι : incl₀ X ⟶ freeArrow X := ⟨0, 𝟙 X, by
      change X ◁ (0 : Z ⟶ 𝟙_ C.carrier) ≫ (ρ_ X).hom = 0 ≫ 𝟙 X
      simp⟩
    have h : ((𝟙 X) ▷ c) ▷ d ≫ (twice L V t s (freeArrow X) c d).right =
        (twice L V t s (incl₀ X) c d).right ≫ (𝟙 X) ▷ (c ⊗ d) :=
      congrArg CommaMorphism.right (twice_naturality L V t s hs₁ ι c d)
    simp only [id_whiskerRight] at h
    replace h := ((Category.id_comp _).symm.trans h).trans (Category.comp_id _)
    have hw : X ◁ (twice L V t s (freeArrow X) c d).left ≫ (α_ X (𝟙_ C.carrier) (c ⊗ d)).inv ≫
          (ρ_ X).hom ▷ (c ⊗ d) =
        ((α_ X (𝟙_ C.carrier ⊗ c) d).inv ≫
            ((α_ X (𝟙_ C.carrier) c).inv ≫ (ρ_ X).hom ▷ c) ▷ d) ≫
          (twice L V t s (freeArrow X) c d).right :=
      (twice L V t s (freeArrow X) c d).w
    rw [← h]
    refine (cancel_epi ((α_ X (𝟙_ C.carrier ⊗ c) d).inv ≫
      ((α_ X (𝟙_ C.carrier) c).inv ≫ (ρ_ X).hom ▷ c) ▷ d)).1 (hw.symm.trans ?_)
    simp only [j, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, asIso_hom]
    monoidal
  have key := associator_eq hX (secondAssociator L t) (fun c d => (j c d).hom)
    (fun x c d => (twice L V t s (incl₀ x) c d).right)
    (fun {x y} f c d => by
      let φ : incl₀ x ⟶ incl₀ y := ⟨𝟙 Z, f, by
        change X ◁ 𝟙 Z ≫ (0 : X ⊗ Z ⟶ y) = (0 : X ⊗ Z ⟶ x) ≫ f
        simp⟩
      exact congrArg CommaMorphism.right (twice_naturality L V t s hs₁ φ c d))
    harrow
    (fun x c d e => by
      let φ : incl₀ (x ⊗ c) ⟶ incl₀ x ⊙ᵣ c := ⟨hZ.to_ _, 𝟙 (x ⊗ c), by
        change X ◁ hZ.to_ (Z ⊗ c) ≫ (α_ X Z c).inv ≫ (0 : X ⊗ Z ⟶ x) ▷ c =
          (0 : X ⊗ Z ⟶ x ⊗ c) ≫ 𝟙 _
        simp⟩
      have h : ((𝟙 (x ⊗ c)) ▷ d) ▷ e ≫ (twice L V t s (incl₀ x ⊙ᵣ c) d e).right =
          (twice L V t s (incl₀ (x ⊗ c)) d e).right ≫ (𝟙 (x ⊗ c)) ▷ (d ⊗ e) :=
        congrArg CommaMorphism.right (twice_naturality L V t s hs₁ φ d e)
      simp only [id_whiskerRight] at h
      replace h := ((Category.id_comp _).symm.trans h).trans (Category.comp_id _)
      rw [← h]
      exact congrArg CommaMorphism.right (twice_pentagon L V t s hs₁ hs₂ (incl₀ x) c d e))
  refine ⟨fun c d => t c d ≪≫ L.mapIso (j c d).symm, fun {c c'} g d => ?_, fun c d d' g => ?_,
    fun a b c => ?_, fun x c d => ?_⟩
  · simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, reassoc_of% (ht₁ g d),
      Category.assoc, ← L.map_comp]
    congr 2
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (hj₁ g d).symm
  · simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, reassoc_of% (ht₂ c g),
      Category.assoc, ← L.map_comp]
    congr 2
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (hj₂ c g).symm
  · have ha : L.map (secondAssociator L t a b c) =
        (t (a ⊗ b) c).inv ≫ (t a b).inv ▷ L.obj c ≫ (α_ _ _ _).hom ≫
          L.obj a ◁ (t b c).hom ≫ (t a (b ⊗ c)).hom := by
      rw [secondAssociator, Functor.map_preimage]
    have hq : (j a b).inv ▷ c ≫ (j (a ⊗ b) c).inv ≫ (α_ a b c).hom =
        secondAssociator L t a b c ≫ a ◁ (j b c).inv ≫ (j a (b ⊗ c)).inv := by
      have h := key a b c
      have hc : (j a b).inv ▷ c ≫ (j (a ⊗ b) c).inv = (j (a ⊗ b) c).inv ≫ (j a b).inv ▷ c := by
        rw [Iso.eq_inv_comp, ← Category.assoc, ← hj₁, Category.assoc, Iso.hom_inv_id,
          Category.comp_id]
      rw [reassoc_of% hc, Iso.inv_comp_eq, ← cancel_epi ((j a b).hom ▷ c),
        hom_inv_whiskerRight_assoc, ← reassoc_of% h]
      -- the two ways to cancel
      rw [reassoc_of% (hj₂ a (j b c).inv).symm]
      simp
    simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, comp_whiskerRight, Category.assoc,
      MonoidalCategory.whiskerLeft_comp]
    rw [reassoc_of% (ht₁ (j a b).inv c), reassoc_of% (ht₂ a (j b c).inv), ← L.map_comp,
      ← L.map_comp, hq, L.map_comp, L.map_comp, ha]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc]
  · have hν : ∀ x, (twice L V t s (incl₀ x) c d).right = (α_ x c d).hom ≫ x ◁ (j c d).hom :=
      fun x => eq_associator_comp hX (j c d).hom (fun x => (twice L V t s (incl₀ x) c d).right)
        (fun {x y} f => by
          let φ : incl₀ x ⟶ incl₀ y := ⟨𝟙 Z, f, by
            change X ◁ 𝟙 Z ≫ (0 : X ⊗ Z ⟶ y) = (0 : X ⊗ Z ⟶ x) ≫ f
            simp⟩
          exact congrArg CommaMorphism.right (twice_naturality L V t s hs₁ φ c d))
        (harrow c d) x
    let φ : incl₀ x ⟶ (incl X).obj x := ⟨hZ.to_ _, 𝟙 x, by
      change X ◁ hZ.to_ _ ≫ (0 : _ ⟶ x) = (0 : X ⊗ Z ⟶ x) ≫ 𝟙 x
      simp⟩
    have h : ((𝟙 x) ▷ c) ▷ d ≫ (twice L V t s ((incl X).obj x) c d).right =
        (twice L V t s (incl₀ x) c d).right ≫ (𝟙 x) ▷ (c ⊗ d) :=
      congrArg CommaMorphism.right (twice_naturality L V t s hs₁ φ c d)
    simp only [id_whiskerRight] at h
    replace h := ((Category.id_comp _).symm.trans h).trans (Category.comp_id _)
    have e : twice L V (fun c d => t c d ≪≫ L.mapIso (j c d).symm) s ((incl X).obj x) c d =
        twice L V t s ((incl X).obj x) c d ≫ (incl X).obj x ⊴ᵣ (j c d).inv := by
      apply V.map_injective
      simp only [twice, V.map_comp, Functor.map_preimage, twiceHom, Category.assoc,
        Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, MonoidalRightAction.actionHomRight_comp]
      rw [hs₂]
    refine (congrArg CommaMorphism.right e).trans ?_
    change (twice L V t s ((incl X).obj x) c d).right ≫ x ◁ (j c d).inv = _
    rw [h, hν]
    exact (Category.assoc _ _ _).trans
      ((congrArg ((α_ x c d).hom ≫ ·) (whiskerLeft_hom_inv x (j c d))).trans (Category.comp_id _))

include hX hs₁ hs₂ ht₁ ht₂ in
/-- The equivalence is monoidal, and acting twice at the triples `(0, x, 0)` is the associator. -/
theorem exists_monoidal :
    ∃ _ : L.Monoidal, ∀ x c d,
      (twice L V (Functor.Monoidal.μIso L) s ((incl X).obj x) c d).right = (α_ x c d).hom := by
  obtain ⟨μ, hμ₁, hμ₂, hμ, hinc⟩ := exists_tensorator hX L V t s hs₁ hs₂ ht₁ ht₂
  let e := L.objObjPreimageIso (𝟙_ E)
  let e' : L.obj (𝟙_ C.carrier) ≅ 𝟙_ E :=
    (e.symm ≪≫ L.mapIso (λ_ _).symm ≪≫ (μ _ _).symm ≪≫ whiskerLeftIso _ e ≪≫ ρ_ _).symm
  -- the unit with no defect
  let φ : L.obj (𝟙_ C.carrier) ⊗ 𝟙_ E ≅ L.obj (𝟙_ C.carrier) ⊗ L.obj (𝟙_ C.carrier) :=
    ρ_ _ ≪≫ L.mapIso (ρ_ _).symm ≪≫ (μ _ _).symm
  let ι : 𝟙_ E ≅ L.obj (𝟙_ C.carrier) :=
    (λ_ _).symm ≪≫ whiskerRightIso e'.symm _ ≪≫ φ ≪≫ whiskerRightIso e' _ ≪≫ λ_ _
  have hι : L.obj (𝟙_ C.carrier) ◁ ι.hom = φ.hom := by
    rw [← cancel_mono (e'.hom ▷ L.obj (𝟙_ C.carrier)), whisker_exchange]
    simp only [ι, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, id_whiskerLeft,
      Category.assoc, Iso.hom_inv_id, Iso.hom_inv_id_assoc, Category.comp_id,
      hom_inv_whiskerRight_assoc]
  obtain ⟨h, hh⟩ := exists_monoidal_of_mixed ι μ μ hμ₂ hμ₁ hμ
  refine ⟨h, fun x c d => ?_⟩
  have hr₁ : unitDefect ι μ (𝟙_ C.carrier) = Iso.refl _ := by
    ext
    simp [unitDefect, hι, φ, ← L.map_comp]
  have key : ∀ a, (unitDefect ι μ a).hom = 𝟙 _ := fun a => by
    have hn := unitDefect_naturality ι μ hμ₁ (ρ_ a).inv
    have hk : (μ a (𝟙_ C.carrier)).hom ≫ (unitDefect ι μ (a ⊗ 𝟙_ C.carrier)).hom =
        L.obj a ◁ (unitDefect ι μ (𝟙_ C.carrier)).hom ≫ (μ a (𝟙_ C.carrier)).hom := by
      -- the associativity at two units
      have h := (L.obj a ⊗ L.obj (𝟙_ C.carrier)) ◁ ι.hom ≫=
        congrArg (· ≫ L.map (a ◁ (ρ_ (𝟙_ C.carrier)).hom)) (hμ a (𝟙_ C.carrier) (𝟙_ C.carrier))
      simp only [Category.assoc] at h
      rw [← L.map_comp, ← rightUnitor_tensor_hom,
        reassoc_of% (whisker_exchange (μ a (𝟙_ C.carrier)).hom ι.hom), ← hμ₂,
        associator_naturality_right_assoc] at h
      simp only [unitDefect, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
        Functor.mapIso_hom, ← cancel_epi (ρ_ (L.obj a ⊗ L.obj (𝟙_ C.carrier))).hom]
      rw [← rightUnitor_naturality_assoc, Iso.hom_inv_id_assoc, h, rightUnitor_tensor_hom,
        Category.assoc, whiskerLeft_comp_assoc, whiskerLeft_comp_assoc, whiskerLeft_comp_assoc,
        whiskerLeft_hom_inv_assoc]
    rw [hr₁, Iso.refl_hom, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      ← Iso.eq_inv_comp, Iso.inv_hom_id] at hk
    rw [hk, Category.comp_id] at hn
    rw [← cancel_mono (L.map (ρ_ a).inv), Category.id_comp]
    exact hn.symm
  have hμ' : ∀ a b, Functor.Monoidal.μIso L a b = μ a b := fun a b => by
    ext
    refine (hh a b).trans ?_
    simp [corrected, show (unitDefect ι μ a).inv = 𝟙 _ by rw [← cancel_epi (unitDefect ι μ a).hom,
      Iso.hom_inv_id, key, Category.id_comp]]
  rw [show Functor.Monoidal.μIso L = μ from funext fun a => funext (hμ' a)]
  exact hinc x c d

end HigherFusion.ArrowModule
