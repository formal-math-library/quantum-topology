import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.FreeArrowExtension

/-!
# The 1-morphisms of the Morita 4-category

Taking endomorphisms of a 1-morphism of the Morita 4-category has a left adjoint, the free
1-morphism, so it is a weak equivalence to the space of central multifusion categories and their
equivalences.

## Main results

* `FurtherNotions.MugerFibre.isRightAdjoint_endArrow`: the adjunction.
* `FurtherNotions.MugerFibre.isWeakEquivalence_endArrow`: the 1-morphisms of the Morita 4-category are
  the central multifusion categories.
-/

universe w u

open CategoryTheory MonoidalCategory DouglasReutter HigherFusion HigherFusion.LinearTwoCat TensorCat
open ShortProofs.HigherFusion.WittVertices

noncomputable section

namespace FurtherNotions.MugerFibre

section Identifications

variable {D : Type*} [Category D] {a b c a' b' c' : D} {m : a ⟶ b} {n : a' ⟶ b'}

private theorem heq_of_eqToHom_comp (h : ∃ p q, m = eqToHom p ≫ n ≫ eqToHom q) : HEq m n := by
  obtain ⟨p, q, rfl⟩ := h
  exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

private theorem exists_eq_of_comp_eqToHom {m' : a ⟶ c} {n' : a' ⟶ c'} {p : b = c} {q : b' = c'}
    (hp : m' = m ≫ eqToHom p) (hq : n' = n ≫ eqToHom q)
    (h : ∃ r s, m' = eqToHom r ≫ n' ≫ eqToHom s) : ∃ r s, m = eqToHom r ≫ n ≫ eqToHom s := by
  subst p q hp hq
  simpa using h

end Identifications

section StrictFunctor

variable {k : Type w} [Field k] {ι : Type} {D D' : LinearGrayCat.{w, u} k ι} (Φ : D ⟶ D')

/-- A strict functor is strict on the endomorphisms of a unit. -/
theorem isStrictFunctor_endMap (i : ι) : IsStrictFunctor (LinearGrayCat.Functor.endMap Φ i) :=
  ⟨⟨(LinearGrayCat.Functor.endMap_id Φ i).symm, rfl⟩,
    fun _ _ => ⟨(LinearGrayCat.Functor.endMap_comp Φ i _ _).symm, rfl⟩⟩

/-- A strict functor is strict on the endomorphisms of a 1-morphism. -/
theorem isStrictFunctor_onEnd {i j : ι} (x : D.hom i j) {x' : D'.hom i j}
    (h : Φ.obj i j x = x') : IsStrictFunctor (onEnd Φ x h) :=
  ⟨⟨_, ε_onEnd Φ x h⟩, fun _ _ => ⟨_, μ_onEnd Φ x h _ _⟩⟩

end StrictFunctor

namespace CentralMultifusion

variable {k : Type 1} [Field k] {A : CentralMultifusion k} {X : PointedArrow k}

section Actions

variable (Φ : A.words ⟶ X.toGrayCat) (h : Φ.obj 0 1 A.point = X.point)

/-- The action of `B₁` under the restriction of a strict functor. -/
theorem ofSource_trans_app (b : A.source.carrier) :
    ∃ p, ((A.ofSourceIso.comp A.sourceIso).trans (centralLeftIso Φ A.point h)).iso.hom.app b =
      (onEnd Φ A.point h).map (A.pointWords.map (A.ofSourceIso.iso.hom.app b)) ≫ eqToHom p :=
  A.ofSourceIso.comp_trans_app A.sourceIso (centralLeftIso Φ A.point h) (A.sourceIso_app b)
    ⟨_, centralLeftIso_app _ _ _ _⟩

/-- The action of `B₂` under the restriction of a strict functor. -/
theorem ofTarget_trans_app (b : RevBraided A.target.carrier) :
    ∃ p, ((A.ofTargetIso.comp A.targetIso).trans (centralRightIso Φ A.point h)).iso.hom.app b =
      (onEnd Φ A.point h).map (A.pointWords.map (A.ofTargetIso.iso.hom.app b)) ≫ eqToHom p :=
  A.ofTargetIso.comp_trans_app A.targetIso (centralRightIso Φ A.point h) (A.targetIso_app b)
    ⟨_, centralRightIso_app _ _ _ _⟩

end Actions

/-! ### The restriction of an extension -/

section Extension

variable (f : A ⟶ (endArrow k).obj X)

/-- The extension of an equivalence has the given values on `B₁`. -/
theorem toSource_comp_extend :
    A.toSource ≫ onEndUnit (extend f).isWeakEquivalence _ (X.isMultifusion _) = f.source := by
  let P := A.sourceWords ⋙ LinearGrayCat.Functor.endMap (extendFunctor f) 1
  have h : P = (positive A.source.carrier).ι ⋙ eval (onSource f) := rfl
  have := isMonoidal_singleIso h
    (A.isStrictFunctor_sourceWords.comp (isStrictFunctor_endMap (extendFunctor f) 1))
  let θ : (single A.source.carrier ⋙ A.sourceWords) ⋙
    LinearGrayCat.Functor.endMap (extendFunctor f) 1 ≅ onSource f :=
      Functor.associator _ _ _ ≪≫ singleIso h
  have : NatTrans.IsMonoidal θ.hom := by
    simp only [θ, Iso.trans_hom]
    infer_instance
  obtain ⟨h₁, h₂, h₃⟩ := eq_of_monoidalIso θ fun a =>
    let ⟨p, hp⟩ := singleIso_app h a
    ⟨p, (Category.id_comp _).trans hp⟩
  exact BraidedMultifusion.Hom.ext' h₁ h₂ h₃

/-- The extension of an equivalence has the given values on `B₂`. -/
theorem toTarget_comp_extend :
    A.toTarget ≫ onEndUnit (extend f).isWeakEquivalence _ (X.isMultifusion _) = f.target := by
  let P := A.targetWords ⋙ LinearGrayCat.Functor.endMap (extendFunctor f) 0
  have h : P = (positive A.target.carrier).ι ⋙ eval (onTarget f) := rfl
  have := isMonoidal_singleIso h
    (A.isStrictFunctor_targetWords.comp (isStrictFunctor_endMap (extendFunctor f) 0))
  let θ : (single A.target.carrier ⋙ A.targetWords) ⋙
    LinearGrayCat.Functor.endMap (extendFunctor f) 0 ≅ onTarget f :=
      Functor.associator _ _ _ ≪≫ singleIso h
  have : NatTrans.IsMonoidal θ.hom := by
    simp only [θ, Iso.trans_hom]
    infer_instance
  obtain ⟨h₁, h₂, h₃⟩ := eq_of_monoidalIso θ fun a =>
    let ⟨p, hp⟩ := singleIso_app h a
    ⟨p, (Category.id_comp _).trans hp⟩
  exact BraidedMultifusion.Hom.ext' h₁ h₂ h₃

/-- The functor that the extension of an equivalence induces on endomorphisms. -/
abbrev onExtension : (A.point ⟶ A.point) ⥤ (X.point ⟶ X.point) :=
  onEnd (extendFunctor f) A.point (extendFunctor_obj_point f)

/-- It evaluates words. -/
theorem pointWords_comp_onExtension : A.pointWords ⋙ onExtension f = wordEnd (onLetters f) := rfl

/-- The extension of an equivalence has the given values on `C`. -/
def toPointIso : (A.endEquivalence.functor ⋙ A.pointWords) ⋙ onExtension f ≅ onCarrier f :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (eqToIso (pointWords_comp_onExtension f)) ≪≫
    onLettersIso f

instance : NatTrans.IsMonoidal (toPointIso f).hom := by
  have := (A.isStrictFunctor_pointWords.comp (isStrictFunctor_onEnd (extendFunctor f) A.point
    (extendFunctor_obj_point f))).isMonoidal_eqToIso
      (isStrictFunctor_wordEnd (x := A.arrow) (onLetters f)) (pointWords_comp_onExtension f)
  simp only [toPointIso, Iso.trans_hom, Functor.isoWhiskerLeft_hom]
  infer_instance

theorem toPointIso_app (c : A.carrier) : ∃ p, (toPointIso f).hom.app c = eqToHom p := by
  obtain ⟨p, hp⟩ := letterWordIso_app (x := A.arrow) (onCarrier f) (letterValueIso f) c
  exact ⟨p, (Category.id_comp _).trans ((Category.id_comp _).trans hp)⟩

/-- The restriction of the extension of an equivalence is that equivalence. -/
theorem toFreeArrow_comp_extend : A.toFreeArrow ≫ (endArrow k).map (extend f) = f := by
  obtain ⟨h₁, h₂, h₃⟩ := eq_of_monoidalIso (toPointIso f) (toPointIso_app f)
  refine CentralMultifusion.Hom.ext' (toSource_comp_extend f) (toTarget_comp_extend f) h₁ h₂ h₃
    (fun b => ?_) fun b => ?_
  · obtain ⟨p, hp⟩ := ofSource_trans_app (extendFunctor f) (extendFunctor_obj_point f) b
    exact (heq_of_eq hp).trans ((comp_eqToHom_heq _ _).trans (heq_of_eqToHom_comp
      (wordEnd_map_letterIso (x := A.arrow) (onCarrier f) (letterValueIso f) (Sum.inl b))))
  · obtain ⟨p, hp⟩ := ofTarget_trans_app (extendFunctor f) (extendFunctor_obj_point f) b
    exact (heq_of_eq hp).trans ((comp_eqToHom_heq _ _).trans (heq_of_eqToHom_comp
      (wordEnd_map_letterIso (x := A.arrow) (onCarrier f) (letterValueIso f) (Sum.inr b))))

end Extension

/-! ### Uniqueness of extensions -/

/-- A strict functor out of the words is determined by its functors on endomorphisms. -/
theorem functor_eq_of_onEnd_eq {D : LinearGrayCat.{1, 1} k (Fin 2)} {Φ Ψ : A.words ⟶ D}
    (h₀ : LinearGrayCat.Functor.endMap Φ 0 = LinearGrayCat.Functor.endMap Ψ 0)
    (h₁ : LinearGrayCat.Functor.endMap Φ 1 = LinearGrayCat.Functor.endMap Ψ 1) {y : D.hom 0 1}
    (hΦ : Φ.obj 0 1 A.point = y) (hΨ : Ψ.obj 0 1 A.point = y)
    (h : onEnd Φ A.point hΦ = onEnd Ψ A.point hΨ) : Φ = Ψ := by
  obtain ⟨o, F, hu, _, _, _, _⟩ := Φ
  obtain ⟨o', F', hu', _, _, _, _⟩ := Ψ
  obtain rfl : o = o' := funext fun i => funext fun j => funext fun x => match i, j with
    | 0, 0 => (hu 0).trans (hu' 0).symm
    | 0, 1 => hΦ.trans hΨ.symm
    | 1, 0 => (not_nonempty_emptyTwoCat ⟨x⟩).elim
    | 1, 1 => (hu 1).trans (hu' 1).symm
  obtain rfl : F = F' := funext fun i => funext fun j => by
    have e : (F i j).map = (F' i j).map := funext fun x => funext fun _ => match i, j with
      | 0, 0 => eq_of_comp_castEnd_eq (hu 0) h₀
      | 0, 1 => eq_of_comp_castEnd_eq hΦ h
      | 1, 0 => (not_nonempty_emptyTwoCat ⟨x⟩).elim
      | 1, 1 => eq_of_comp_castEnd_eq (hu 1) h₁
    revert e
    generalize F i j = G, F' i j = G'
    intro e
    cases G; cases G'; cases e; rfl
  rfl

/-- Equal equivalences are joined by identifications. -/
theorem exists_iso_of_eq {A B : CentralMultifusion k} {f g : A ⟶ B} (h : f = g) :
    (∃ (θ : f.functor ≅ g.functor) (_ : NatTrans.IsMonoidal θ.hom),
      ∀ a, ∃ p, θ.hom.app a = eqToHom p) ∧
      (∀ b, ∃ p q, f.ofSource.iso.hom.app b = eqToHom p ≫ g.ofSource.iso.hom.app b ≫ eqToHom q) ∧
        ∀ b, ∃ p q, f.ofTarget.iso.hom.app b =
          eqToHom p ≫ g.ofTarget.iso.hom.app b ≫ eqToHom q := by
  subst h
  exact ⟨⟨Iso.refl _, NatTrans.IsMonoidal.id, fun _ => ⟨rfl, rfl⟩⟩, fun _ => ⟨rfl, rfl, by simp⟩,
    fun _ => ⟨rfl, rfl, by simp⟩⟩

section Uniqueness

variable {Φ Ψ : A.freeArrow ⟶ X}
  (h : A.toFreeArrow ≫ (endArrow k).map Φ = A.toFreeArrow ≫ (endArrow k).map Ψ)
include h

/-- A weak equivalence out of the free 1-morphism is determined on the unit of the target by its
restriction. -/
theorem endMap_one_eq :
    LinearGrayCat.Functor.endMap Φ.functor 1 = LinearGrayCat.Functor.endMap Ψ.functor 1 := by
  obtain ⟨θ, hm, hθ⟩ := MugerFibre.exists_iso_of_eq (congrArg Hom.source h)
  let Φ' : A.words ⟶ X.toGrayCat := Φ.functor
  let Ψ' : A.words ⟶ X.toGrayCat := Ψ.functor
  exact @comp_eq_of_single _ _ _ _ _ _ _ _ _ _ A.sourceWords _ A.isStrictFunctor_sourceWords
    (LinearGrayCat.Functor.endMap Φ' 1) (LinearGrayCat.Functor.endMap Ψ' 1) _ _
      (isStrictFunctor_endMap Φ' 1) (isStrictFunctor_endMap Ψ' 1) θ hm hθ

/-- A weak equivalence out of the free 1-morphism is determined on the unit of the source by its
restriction. -/
theorem endMap_zero_eq :
    LinearGrayCat.Functor.endMap Φ.functor 0 = LinearGrayCat.Functor.endMap Ψ.functor 0 := by
  obtain ⟨θ, hm, hθ⟩ := MugerFibre.exists_iso_of_eq (congrArg Hom.target h)
  let Φ' : A.words ⟶ X.toGrayCat := Φ.functor
  let Ψ' : A.words ⟶ X.toGrayCat := Ψ.functor
  exact @comp_eq_of_single _ _ _ _ _ _ _ _ _ _ A.targetWords _ A.isStrictFunctor_targetWords
    (LinearGrayCat.Functor.endMap Φ' 0) (LinearGrayCat.Functor.endMap Ψ' 0) _ _
      (isStrictFunctor_endMap Φ' 0) (isStrictFunctor_endMap Ψ' 0) θ hm hθ

/-- A weak equivalence out of the free 1-morphism is determined on the 1-morphism by its
restriction. -/
theorem onEnd_eq : onEnd (D := A.words) Φ.functor A.point Φ.obj_point =
    onEnd (D := A.words) Ψ.functor A.point Ψ.obj_point := by
  obtain ⟨⟨θ, hm, hθ⟩, h₁, h₀⟩ := exists_iso_of_eq h
  let Φ' : A.words ⟶ X.toGrayCat := Φ.functor
  let Ψ' : A.words ⟶ X.toGrayCat := Ψ.functor
  have hΦ : Φ'.obj 0 1 A.point = X.point := Φ.obj_point
  have hΨ : Ψ'.obj 0 1 A.point = X.point := Ψ.obj_point
  let G := (letters A.value).functor
  let s := single A.Letters ⋙ positiveToEnd A.arrow
  let P := onEnd Φ' A.point hΦ
  let Q := onEnd Ψ' A.point hΨ
  let θ' : ((G ⋙ s) ⋙ A.pointWords) ⋙ P ≅ ((G ⋙ s) ⋙ A.pointWords) ⋙ Q := θ
  have : NatTrans.IsMonoidal θ'.hom := hm
  let θ₀ : G ⋙ s ⋙ A.pointWords ⋙ P ≅ G ⋙ s ⋙ A.pointWords ⋙ Q :=
    (Functor.associator G s _).symm ≪≫ (Functor.associator (G ⋙ s) A.pointWords P).symm ≪≫ θ' ≪≫
      Functor.associator _ _ _ ≪≫ Functor.associator _ _ _
  have : NatTrans.IsMonoidal θ₀.hom := by
    simp only [θ₀, Iso.trans_hom, Iso.symm_hom]
    infer_instance
  have hθ₀ (a) : ∃ p, θ₀.hom.app a = eqToHom p := by
    obtain ⟨p, hp⟩ := hθ a
    exact ⟨p, (Category.id_comp _).trans ((Category.id_comp _).trans
      ((congrArg (_ ≫ ·) (Category.comp_id _)).trans ((Category.comp_id _).trans hp)))⟩
  refine comp_eq_of_single (w := positiveToEnd A.arrow) (P := A.pointWords ⋙ P)
    (Q := A.pointWords ⋙ Q) (isStrictFunctor_positiveToEnd A.arrow)
    (A.isStrictFunctor_pointWords.comp (isStrictFunctor_onEnd Φ' A.point hΦ))
    (A.isStrictFunctor_pointWords.comp (isStrictFunctor_onEnd Ψ' A.point hΨ))
    (ofLettersIso θ₀) (ofLettersIso_app θ₀ hθ₀ fun x => ?_)
  match x with
  | Sum.inl b =>
    obtain ⟨p, hp⟩ := ofSource_trans_app Φ' hΦ b
    obtain ⟨q, hq⟩ := ofSource_trans_app Ψ' hΨ b
    exact exists_eq_of_comp_eqToHom hp hq (h₁ b)
  | Sum.inr b =>
    obtain ⟨p, hp⟩ := ofTarget_trans_app Φ' hΦ b
    obtain ⟨q, hq⟩ := ofTarget_trans_app Ψ' hΨ b
    exact exists_eq_of_comp_eqToHom hp hq (h₀ b)

/-- A weak equivalence out of the free 1-morphism is determined by its restriction. -/
theorem toFreeArrow_comp_injective : Φ = Ψ := by
  have e : Φ.functor = Ψ.functor :=
    functor_eq_of_onEnd_eq (endMap_zero_eq h) (endMap_one_eq h) Φ.obj_point Ψ.obj_point (onEnd_eq h)
  obtain ⟨F, _, _⟩ := Φ
  obtain ⟨F', _, _⟩ := Ψ
  obtain rfl : F = F' := e
  rfl

end Uniqueness

end CentralMultifusion

/-! ### The adjunction -/

variable (k : Type 1) [Field k]

/-- Taking endomorphisms of a 1-morphism has a left adjoint, the free 1-morphism. -/
theorem isRightAdjoint_endArrow : (endArrow k).IsRightAdjoint :=
  (Adjunction.adjunctionOfEquivLeft (G := endArrow k) (F_obj := CentralMultifusion.freeArrow)
    (fun A X => Equiv.ofBijective (fun Φ => A.toFreeArrow ≫ (endArrow k).map Φ)
      ⟨fun _ _ => CentralMultifusion.toFreeArrow_comp_injective,
        fun f => ⟨_, CentralMultifusion.toFreeArrow_comp_extend f⟩⟩)
    fun A X Y g h => by
      change A.toFreeArrow ≫ (endArrow k).map (h ≫ g) =
        (A.toFreeArrow ≫ (endArrow k).map h) ≫ (endArrow k).map g
      rw [Functor.map_comp, Category.assoc]).isRightAdjoint

/-- **The 1-morphisms of the Morita 4-category** are the central multifusion categories, with their
equivalences. -/
theorem isWeakEquivalence_endArrow : HigherCat.IsWeakEquivalence (nerveMap (endArrow k)) :=
  have := isRightAdjoint_endArrow k
  HigherCat.isWeakEquivalence_nerveMap_of_rightAdjoint (Adjunction.ofIsRightAdjoint (endArrow k))

end FurtherNotions.MugerFibre
