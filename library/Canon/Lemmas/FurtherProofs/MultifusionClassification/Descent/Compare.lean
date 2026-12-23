/-
Strict functors that are compatible with base changes are weak equivalences.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Components
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Along
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Composite
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.HomObject
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Descent.Cover
import Canon.Lemmas.ShortProofs.HigherFusion.WittInvertible
import Canon.Lemmas.TensorCat.VecG.CenterLift

/-!
# Strict functors that are compatible with base changes

Finitely many super fibre functors cover a symmetric multifusion category `E`: its unit is a summand
of the sum of their algebras of functions.  So base changes along them see the 1-morphisms and the
2-morphisms of a linear Gray monoid over `E`.

* `FurtherProofs.MultifusionClassification.exists_not_isZero_map`: the 1-morphisms.
* `FurtherProofs.MultifusionClassification.isWeakEquivalence_of_isBaseChange`: a strict functor
  over `E` that is compatible with base changes is a weak equivalence.
-/

universe v u v₁ u₁

open CategoryTheory MonoidalCategory HigherFusion TensorCat Limits
open ShortProofs.HigherFusion.WittInvertible (detectedBy_of_generates generates_of_detectedBy)

namespace FurtherProofs.MultifusionClassification

/-- An additive functor is bijective on the morphisms to a summand of a finite sum if it is on the
morphisms to the terms. -/
theorem map_bijective_of_sum_eq_id {A : Type u} [Category.{v} A] [Preadditive A] {B : Type u₁}
    [Category.{v₁} B] [Preadditive B] (G : A ⥤ B) [G.Additive] {f g : A} {I : Type*} [Fintype I]
    {p : I → A} {c : ∀ i, g ⟶ p i} {r : ∀ i, p i ⟶ g} (h : ∑ i, c i ≫ r i = 𝟙 g)
    (hp : ∀ i, Function.Bijective fun θ : f ⟶ p i => G.map θ) :
    Function.Bijective fun θ : f ⟶ g => G.map θ := by
  refine ⟨fun θ θ' e => ?_, fun κ => ?_⟩
  · rw [← Category.comp_id θ, ← Category.comp_id θ', ← h, Preadditive.comp_sum,
      Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Category.assoc, ← Category.assoc, (hp i).1 (a₁ := θ ≫ c i) (a₂ := θ' ≫ c i)
      (by simpa using congrArg (· ≫ G.map (c i)) e)]
  · choose μ hμ using fun i => (hp i).2 (κ ≫ G.map (c i))
    refine ⟨∑ i, μ i ≫ r i, ?_⟩
    simp only at hμ
    simp only [Functor.map_sum, Functor.map_comp, hμ, Category.assoc]
    rw [← Preadditive.comp_sum, ← Finset.sum_congr rfl fun i _ => G.map_comp (c i) (r i),
      ← G.map_sum, h, G.map_id, Category.comp_id]

variable {k : Type u} [Field k] {E : Type (u + 1)} [Category.{u} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [SymmetricCategory E] {X X' : CentralCat.{u, u} k (Fin 1) E}

/-- A 1-morphism is a summand of the sum of its multiples by the terms of a covering. -/
theorem exists_sum_multiples_eq_id (X : CentralCat.{u, u} k (Fin 1) E) {I : Type*} [Fintype I]
    {A : I → E} {c : ∀ i, 𝟙_ E ⟶ A i} {r : ∀ i, A i ⟶ 𝟙_ E}
    (hr : ∑ i, c i ≫ r i = 𝟙 (𝟙_ E)) {x y : X.toGrayCat.hom 0 0} (g : x ⟶ y) :
    ∃ (c' : ∀ i, g ⟶ g ≫ (centralAct X y).obj (A i))
      (r' : ∀ i, g ≫ (centralAct X y).obj (A i) ⟶ g), ∑ i, c' i ≫ r' i = 𝟙 g := by
  have : (Bicategory.precomp y g).Additive :=
    ⟨fun {_ _ _ _} => Bicategory.LocallyLinear.whiskerLeft_add (k := k) g _ _⟩
  let P : E ⥤ (x ⟶ y) := centralAct X y ⋙ Bicategory.precomp y g
  let e : g ≅ P.obj (𝟙_ E) := (Bicategory.rightUnitor g).symm ≪≫
    Bicategory.whiskerLeftIso g (centralActUnit X y)
  have : P.Additive := inferInstance
  refine ⟨fun i => e.hom ≫ P.map (c i), fun i => P.map (r i) ≫ e.inv, ?_⟩
  change ∑ i, (e.hom ≫ P.map (c i)) ≫ P.map (r i) ≫ e.inv = 𝟙 g
  have h (i : I) : (e.hom ≫ P.map (c i)) ≫ P.map (r i) ≫ e.inv =
      e.hom ≫ P.map (c i ≫ r i) ≫ e.inv := by
    simp only [Category.assoc, Functor.map_comp]
  rw [Finset.sum_congr rfl fun i _ => h i, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
    ← P.map_sum, hr, P.map_id, Category.id_comp, e.hom_inv_id]

/-- A strict functor that is compatible with a base change is bijective on the 2-morphisms into
multiples by universal arrows. -/
theorem IsBaseChange.map_bijective_of_comp_left {t : SuperFiberFunctor k E}
    {Y : CentralCat.{u, u} k (Fin 1) (SuperVec k).1} {Φ : X' ⟶ restricted t.functor Y}
    (hΦ : IsBaseChange Φ) {Ψ : X ⟶ X'} (h : IsBaseChange (t := t.functor) (Y := Y) (Ψ ≫ Φ))
    {x y : X.toGrayCat.hom 0 0} (f g : x ⟶ y) {a : E} {s : (SuperVec k).1} {ε : t.functor.obj a ⟶ s}
    (hε : IsUniversalArrow t.functor ε) :
    Function.Bijective fun θ : f ⟶ g ≫ (centralAct X y).obj a =>
      ((Ψ.functor.fn 0 0).map x y).map θ := by
  refine (Function.Bijective.of_comp_iff' (multipleIso Ψ g a).homToEquiv.bijective _).1
    ((Function.Bijective.of_comp_iff' (hΦ.bijective _ _ ε hε) _).1 ?_)
  exact (congrArg Function.Bijective (funext (coefficientMap_comp_left Ψ Φ ε))).mp
    (h.bijective f g ε hε)

section Cover

variable {I : Type*} [Fintype I] {t : I → SuperFiberFunctor k E} {A : I → E}
  {ε : ∀ i, (t i).functor.obj (A i) ⟶ 𝟙_ (SuperVec k).1} {c : ∀ i, 𝟙_ E ⟶ A i}
  {r : ∀ i, A i ⟶ 𝟙_ E} (hε : ∀ i, IsUniversalArrow (t i).functor (ε i))
  (hr : ∑ i, c i ≫ r i = 𝟙 (𝟙_ E)) {Y : I → CentralCat.{u, u} k (Fin 1) (SuperVec k).1}
  {Φ : ∀ i, X' ⟶ restricted (t i).functor (Y i)} (hΦ : ∀ i, IsBaseChange (Φ i))

include hε hr hΦ

/-- The base changes along a covering see every 1-morphism. -/
theorem exists_not_isZero_map {x y : X'.toGrayCat.hom 0 0} {f : x ⟶ y} (hf : ¬ IsZero f) :
    ∃ i, ¬ IsZero ((((Φ i).functor.fn 0 0).map x y).obj f) := by
  by_contra! h
  obtain ⟨c', r', h'⟩ := exists_sum_multiples_eq_id X' hr f
  refine hf ((IsZero.iff_id_eq_zero _).2 (h'.symm.trans (Finset.sum_eq_zero fun i _ => ?_)))
  rw [((hΦ i).bijective f f (ε i) (hε i)).1 (a₁ := c' i) (a₂ := 0) ((h i).eq_of_src _ _),
    zero_comp]

variable {Ψ : X ⟶ X'} (h : ∀ i, IsBaseChange (t := (t i).functor) (Y := Y i) (Ψ ≫ Φ i))

include h

/-- A strict functor that is compatible with the base changes along a covering is bijective on
2-morphisms. -/
theorem map_bijective_of_cover {x y : X.toGrayCat.hom 0 0} (f g : x ⟶ y) :
    Function.Bijective fun θ : f ⟶ g => ((Ψ.functor.fn 0 0).map x y).map θ := by
  have := ((Ψ.functor.fn 0 0).linear x y).1
  obtain ⟨c', r', h'⟩ := exists_sum_multiples_eq_id X hr g
  exact map_bijective_of_sum_eq_id _ h' fun i =>
    (hΦ i).map_bijective_of_comp_left (h i) f g (hε i)

/-- The simple 1-morphisms between its values are summands of values. -/
theorem exists_retract_map_of_cover [IsAlgClosed k] [IsMultifusion k E] {x y : X.toGrayCat.hom 0 0}
    [IsPresemisimple (Ψ.functor.obj 0 0 x ⟶ Ψ.functor.obj 0 0 y)]
    (v : Ψ.functor.obj 0 0 x ⟶ Ψ.functor.obj 0 0 y) [Simple v] :
    ∃ f : x ⟶ y, Nonempty (Retract v (((Ψ.functor.fn 0 0).map x y).obj f)) := by
  have : IsFusion k (SuperVec k).1 := VecG.isFusion
  have : ∀ a b : (SuperVec k).1, Module.Finite k (a ⟶ b) := IsLocallyFinite.finite_hom (k := k)
  obtain ⟨i, hi⟩ := exists_not_isZero_map hε hr hΦ (Simple.not_isZero v)
  let F := ((Φ i).functor.fn 0 0).map (Ψ.functor.obj 0 0 x) (Ψ.functor.obj 0 0 y)
  let J := centralAct (Y i) ((Φ i).functor.obj 0 0 (Ψ.functor.obj 0 0 y))
  obtain ⟨f, s, ⟨ρ⟩⟩ : ∃ (f : x ⟶ y) (s : (SuperVec k).1),
    Nonempty (Retract (F.obj v) (F.obj (((Ψ.functor.fn 0 0).map x y).obj f) ≫ J.obj s)) :=
    (h i).exists_retract (F.obj v)
  obtain ⟨a, e, he⟩ := exists_isUniversalArrow (k := k) (t i).functor s
  obtain ⟨η, hη⟩ := ((hΦ i).bijective v (((Ψ.functor.fn 0 0).map x y).obj f) e he).2 ρ.i
  obtain ⟨q, hq⟩ := exists_retraction_of_simple (f := η) fun h₀ => hi <| by
    have : F.Additive := (((Φ i).functor.fn 0 0).linear _ _).1
    have h₁ : ρ.i = 0 := hη.symm.trans ((congrArg (coefficientMap (Φ i) e) h₀).trans
      ((congrArg (· ≫ _) (F.map_zero _ _)).trans zero_comp))
    exact (IsZero.iff_id_eq_zero _).2 (ρ.retract.symm.trans (by rw [h₁, zero_comp]))
  exact ⟨f ≫ (centralAct X y).obj a,
    ⟨(Retract.mk η q hq).trans (Retract.ofIso (multipleIso Ψ f a).symm)⟩⟩

/-- Its values detect 1-morphisms. -/
theorem detectedBy_of_cover :
    (X'.toGrayCat.hom 0 0).DetectedBy fun x : X.toGrayCat.hom 0 0 => Ψ.functor.obj 0 0 x := by
  intro y' y v H
  by_contra hv
  obtain ⟨i, hi⟩ := exists_not_isZero_map hε hr hΦ hv
  refine hi (detectedBy_of_generates ((h i).generates 0 0) _ fun a F => ?_)
  obtain ⟨f, s, ⟨ρ⟩⟩ := (hΦ i).exists_retract (x := y) (y := Ψ.functor.obj 0 0 a) F
  have := (((Φ i).functor.fn 0 0).linear y' (Ψ.functor.obj 0 0 a)).1
  have h₁ := ((((Φ i).functor.fn 0 0).map _ _).map_isZero (H a f)).of_iso
    (eqToIso (((Φ i).functor.fn 0 0).map_comp v f).symm)
  have h₂ := (LinearTwoCat.isZero_comp_right ((centralAct (Y i) _).obj s) h₁).of_iso
    (Bicategory.associator _ _ _).symm
  exact isZero_of_retract
    (ρ.map (Bicategory.precomp _ ((((Φ i).functor.fn 0 0).map _ _).obj v))) h₂

end Cover

/-- **A strict functor over `E` that is compatible with base changes along all super fibre functors
is a weak equivalence.** -/
theorem isWeakEquivalence_of_isBaseChange [IsAlgClosed k] [CharZero k] [IsMultifusion k E]
    (hX : X.toGrayCat.IsMultifusion) (hX' : X'.toGrayCat.IsMultifusion) (Ψ : X ⟶ X')
    (h : ∀ t : SuperFiberFunctor k E, ∃ (Y : SuperMultifusion k)
      (Φ : X' ⟶ restricted t.functor Y.toCentralCat),
      IsBaseChange (t := t.functor) (Y := Y.toCentralCat) Φ ∧
        IsBaseChange (t := t.functor) (Y := Y.toCentralCat) (Ψ ≫ Φ)) :
    LinearGrayCat.Functor.IsWeakEquivalence Ψ.functor := by
  obtain ⟨n, t, A, ε, c, r, hε, -, hr⟩ := exists_cover k E
  choose Y Φ hΦ hΨ using fun i => h (t i)
  have hs := hX.isFiniteSemisimpleTwoCategory
  have hs' := hX'.isFiniteSemisimpleTwoCategory
  refine ⟨fun i j x y => ?_, fun i j => ?_⟩
  · obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    have := ((Ψ.functor.fn 0 0).linear x y).1
    have h₁ := map_bijective_of_cover hε hr hΦ hΨ (x := x) (y := y)
    have h₂ : ((Ψ.functor.fn 0 0).map x y).Full := ⟨fun {f g} => (h₁ f g).2⟩
    have h₃ : ((Ψ.functor.fn 0 0).map x y).Faithful := ⟨fun {f g} _ _ e => (h₁ f g).1 e⟩
    have h₄ := (hs.isFiniteSemisimple x y).1
    have h₅ := (hs'.isFiniteSemisimple (Ψ.functor.obj 0 0 x) (Ψ.functor.obj 0 0 y)).1
    refine { essSurj := Functor.essSurj_of_sum_comp_eq_id _ fun v => ?_ }
    obtain ⟨m, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := IsPresemisimple.isSemisimpleObject v
    choose W hW using fun q => exists_retract_map_of_cover hε hr hΦ hΨ (S q)
    refine ⟨Fin m, inferInstance, W, fun q => e.inv ≫ b.π q ≫ (hW q).some.i,
      fun q => (hW q).some.r ≫ b.ι q ≫ e.hom, ?_⟩
    have h₆ (q : Fin m) : (e.inv ≫ b.π q ≫ (hW q).some.i) ≫ (hW q).some.r ≫ b.ι q ≫ e.hom =
        e.inv ≫ (b.π q ≫ b.ι q) ≫ e.hom := by simp
    rw [Finset.sum_congr rfl fun q _ => h₆ q, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
      IsBilimit.total hb, Category.id_comp, e.inv_hom_id]
  · obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    exact generates_of_detectedBy (fun a b => (hs'.isFiniteSemisimple a b).1)
      (fun f => hs'.hasAdjoints f) (detectedBy_of_cover hε hr hΦ hΨ)

end FurtherProofs.MultifusionClassification
